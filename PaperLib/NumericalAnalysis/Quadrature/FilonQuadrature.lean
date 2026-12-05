module

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exact Filon Polynomial–Trigonometric Quadrature

Exact integration-by-parts polynomial antiderivatives for `p(t) * cos(ω t)` and `p(t) * sin(ω t)`,
Filon–Lagrange trigonometric subinterval quadrature weights on arbitrary collocation nodes,
shifted-interval cosine and sine addition theorems reducing affine and shifted integrals to
reference-interval weights, frequency-independent `O(ΔT^{M+2})` error bounds for `C^{M+1}`
Banach-valued integrands, and concrete degree-0, degree-1, and 2-node Filon–Lagrange witnesses.

## Main declarations

* `Quadrature.filonEvenPoly`, `Quadrature.filonOddPoly`, `Quadrature.filonCosAntideriv`,
  `Quadrature.filonSinAntideriv`: Filon antiderivative polynomials and exact antiderivatives of
  `p(t) cos(ω t)` and `p(t) sin(ω t)` for `ω ≠ 0`, with differential system
  `derivative_filonEvenPoly`, `C_mul_filonEvenPoly_add_derivative_filonOddPoly`, recursions
  `filonCosAntideriv_eq_recur`, `filonSinAntideriv_eq_recur`, derivatives
  `hasDerivAt_filonCosAntideriv`, `hasDerivAt_filonSinAntideriv`, and FTC identities
  `integral_poly_mul_cos_eq`, `integral_poly_mul_sin_eq` (with constant/linear specializations).
* `Quadrature.filonLagrangeCosWeight`, `Quadrature.filonLagrangeSinWeight`: Filon–Lagrange
  trigonometric subinterval quadrature weights on `τ : Fin (M + 1) → ℝ`, closed-form evaluation,
  magnitude bounds, partition-of-unity sums, and exact integration of `Lagrange.nodalReconstruct`
  (`intervalIntegral_cos_smul_nodalReconstruct`, `intervalIntegral_sin_smul_nodalReconstruct`).
* `Quadrature.intervalIntegral_cos_smul_nodalReconstruct_scaled`,
  `Quadrature.intervalIntegral_sin_smul_nodalReconstruct_scaled`,
  `Quadrature.intervalIntegral_nodalReconstruct_mul_cos_scaled`,
  `Quadrature.intervalIntegral_nodalReconstruct_mul_sin_scaled`,
  `Quadrature.intervalIntegral_shift_cos_smul`, `Quadrature.intervalIntegral_shift_sin_smul`,
  `Quadrature.intervalIntegral_poly_shift_mul_cos`,
  `Quadrature.intervalIntegral_poly_shift_mul_sin`: shifted-interval cosine/sine addition theorems.
* `Quadrature.norm_intervalIntegral_cos_smul_sub_nodalReconstruct_le`,
  `Quadrature.norm_intervalIntegral_sin_smul_sub_nodalReconstruct_le`,
  `Quadrature.norm_intervalIntegral_cos_smul_sub_filon_le`,
  `Quadrature.norm_intervalIntegral_sin_smul_sub_filon_le`,
  `Quadrature.norm_intervalIntegral_Icc_cos_smul_sub_nodalReconstruct_le`,
  `Quadrature.norm_intervalIntegral_Icc_sin_smul_sub_nodalReconstruct_le`:
  frequency-independent `B / (M + 1)! * ΔT^{M + 2}` Filon quadrature error bounds.
* `Quadrature.integral_one_mul_cos_zero_pi`, `Quadrature.integral_one_mul_sin_zero_pi`,
  `Quadrature.integral_X_mul_cos_zero_pi`, `Quadrature.integral_X_mul_sin_zero_pi`,
  `Quadrature.filonLagrangeCosWeight_twoNode_zero`, `Quadrature.filonLagrangeCosWeight_twoNode_one`,
  `Quadrature.filonLagrangeSinWeight_twoNode_zero`, `Quadrature.filonLagrangeSinWeight_twoNode_one`,
  `Quadrature.filonLagrangeCosWeight_twoNode_pi_zero`,
  `Quadrature.filonLagrangeSinWeight_twoNode_pi_zero`: nontrivial concrete witnesses.
-/

@[expose] public section

open scoped Polynomial

namespace Quadrature

/-! ### Exact polynomial–trigonometric antiderivatives -/

section Antiderivative

private theorem iterate_derivative_add (k : ℕ) (p q : ℝ[X]) :
    Polynomial.derivative^[k] (p + q) =
      Polynomial.derivative^[k] p + Polynomial.derivative^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, Polynomial.derivative_add, ih]

private theorem iterate_derivative_C_mul (k : ℕ) (c : ℝ) (p : ℝ[X]) :
    Polynomial.derivative^[k] (Polynomial.C c * p) =
      Polynomial.C c * Polynomial.derivative^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, Polynomial.derivative_C_mul, ih]

/-- The even-derivative Filon antiderivative polynomial
`∑ k ∈ Finset.range (p.natDegree + 1), C ((-1)^k / ω^(2*k+1)) * p^{(2*k)}`. -/
noncomputable def filonEvenPoly (ω : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 1)) * Polynomial.derivative^[2 * k] p

theorem filonEvenPoly_def (ω : ℝ) (p : ℝ[X]) :
    filonEvenPoly ω p = ∑ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 1)) * Polynomial.derivative^[2 * k] p := rfl

/-- The odd-derivative Filon antiderivative polynomial
`∑ k ∈ Finset.range (p.natDegree + 1), C ((-1)^k / ω^(2*k+2)) * p^{(2*k+1)}`. -/
noncomputable def filonOddPoly (ω : ℝ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1),
    Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 2)) * Polynomial.derivative^[2 * k + 1] p

theorem filonOddPoly_def (ω : ℝ) (p : ℝ[X]) :
    filonOddPoly ω p = ∑ k ∈ Finset.range (p.natDegree + 1),
      Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 2)) * Polynomial.derivative^[2 * k + 1] p := rfl

/-- Truncating `filonEvenPoly ω p` at any `N > p.natDegree` yields the same polynomial. -/
theorem filonEvenPoly_eq_sum_of_lt (ω : ℝ) (p : ℝ[X]) {N : ℕ} (hN : p.natDegree < N) :
    filonEvenPoly ω p = ∑ k ∈ Finset.range N,
      Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 1)) * Polynomial.derivative^[2 * k] p := by
  rw [filonEvenPoly_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  have hlt : p.natDegree < 2 * k := by simp only [Finset.mem_range, not_lt] at hk; omega
  rw [Polynomial.iterate_derivative_eq_zero hlt, mul_zero]

/-- Truncating `filonOddPoly ω p` at any `N > p.natDegree` yields the same polynomial. -/
theorem filonOddPoly_eq_sum_of_lt (ω : ℝ) (p : ℝ[X]) {N : ℕ} (hN : p.natDegree < N) :
    filonOddPoly ω p = ∑ k ∈ Finset.range N,
      Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 2)) * Polynomial.derivative^[2 * k + 1] p := by
  rw [filonOddPoly_def]
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk ↦ ?_
  have hlt : p.natDegree < 2 * k + 1 := by simp only [Finset.mem_range, not_lt] at hk; omega
  rw [Polynomial.iterate_derivative_eq_zero hlt, mul_zero]

@[simp] theorem filonEvenPoly_zero (ω : ℝ) : filonEvenPoly ω 0 = 0 := by simp [filonEvenPoly_def]

@[simp] theorem filonOddPoly_zero (ω : ℝ) : filonOddPoly ω 0 = 0 := by simp [filonOddPoly_def]

@[simp] theorem filonEvenPoly_C (ω c : ℝ) :
    filonEvenPoly ω (Polynomial.C c) = Polynomial.C (c / ω) := by
  simp [filonEvenPoly_def, ← map_mul, div_eq_mul_inv, mul_comm]

@[simp] theorem filonOddPoly_C (ω c : ℝ) :
    filonOddPoly ω (Polynomial.C c) = 0 := by simp [filonOddPoly_def]

@[simp] theorem filonEvenPoly_X (ω : ℝ) :
    filonEvenPoly ω Polynomial.X = Polynomial.C ω⁻¹ * Polynomial.X := by
  rw [filonEvenPoly_def, Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Function.iterate_succ_apply]

@[simp] theorem filonOddPoly_X (ω : ℝ) :
    filonOddPoly ω Polynomial.X = Polynomial.C (ω ^ 2)⁻¹ := by
  rw [filonOddPoly_def, Polynomial.natDegree_X, Finset.sum_range_succ, Finset.sum_range_one]
  simp [Function.iterate_succ_apply]

/-- Additivity of `filonEvenPoly ω` in the polynomial argument. -/
theorem filonEvenPoly_add (ω : ℝ) (p q : ℝ[X]) :
    filonEvenPoly ω (p + q) = filonEvenPoly ω p + filonEvenPoly ω q := by
  set N := max p.natDegree q.natDegree + 1
  rw [filonEvenPoly_eq_sum_of_lt ω (p + q) (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)),
    filonEvenPoly_eq_sum_of_lt ω p (Nat.lt_succ_of_le (le_max_left _ _)),
    filonEvenPoly_eq_sum_of_lt ω q (Nat.lt_succ_of_le (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_add, mul_add]

/-- Additivity of `filonOddPoly ω` in the polynomial argument. -/
theorem filonOddPoly_add (ω : ℝ) (p q : ℝ[X]) :
    filonOddPoly ω (p + q) = filonOddPoly ω p + filonOddPoly ω q := by
  set N := max p.natDegree q.natDegree + 1
  rw [filonOddPoly_eq_sum_of_lt ω (p + q) (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)),
    filonOddPoly_eq_sum_of_lt ω p (Nat.lt_succ_of_le (le_max_left _ _)),
    filonOddPoly_eq_sum_of_lt ω q (Nat.lt_succ_of_le (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [iterate_derivative_add, mul_add]

/-- Scalar homogeneity of `filonEvenPoly ω` with respect to constant polynomials `C c`. -/
theorem filonEvenPoly_C_mul (ω c : ℝ) (p : ℝ[X]) :
    filonEvenPoly ω (Polynomial.C c * p) = Polynomial.C c * filonEvenPoly ω p := by
  rw [filonEvenPoly_eq_sum_of_lt ω (Polynomial.C c * p)
      (Nat.lt_succ_of_le (Polynomial.natDegree_C_mul_le c p)),
    filonEvenPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iterate_derivative_C_mul, ← mul_assoc, ← mul_assoc, mul_comm (Polynomial.C c)]

/-- Scalar homogeneity of `filonOddPoly ω` with respect to constant polynomials `C c`. -/
theorem filonOddPoly_C_mul (ω c : ℝ) (p : ℝ[X]) :
    filonOddPoly ω (Polynomial.C c * p) = Polynomial.C c * filonOddPoly ω p := by
  rw [filonOddPoly_eq_sum_of_lt ω (Polynomial.C c * p)
      (Nat.lt_succ_of_le (Polynomial.natDegree_C_mul_le c p)),
    filonOddPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [iterate_derivative_C_mul, ← mul_assoc, ← mul_assoc, mul_comm (Polynomial.C c)]

/-- First differential equation of the Filon polynomial system:
`(filonEvenPoly ω p)' = C ω * filonOddPoly ω p` for `ω ≠ 0`. -/
theorem derivative_filonEvenPoly {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) :
    (filonEvenPoly ω p).derivative = Polynomial.C ω * filonOddPoly ω p := by
  rw [filonEvenPoly_def, filonOddPoly_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative (2 * k) p,
    ← mul_assoc, ← map_mul]
  congr 2; field_simp [hω]; ring

/-- Second differential equation of the Filon polynomial system:
`C ω * filonEvenPoly ω p + (filonOddPoly ω p)' = p` for `ω ≠ 0`. -/
theorem C_mul_filonEvenPoly_add_derivative_filonOddPoly {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) :
    Polynomial.C ω * filonEvenPoly ω p + (filonOddPoly ω p).derivative = p := by
  set d := p.natDegree
  have h1 : Polynomial.C ω * filonEvenPoly ω p = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k)) * Polynomial.derivative^[2 * k] p := by
    rw [filonEvenPoly_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← map_mul]; congr 2; field_simp [hω]; ring
  have h2 : (filonOddPoly ω p).derivative = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 2)) * Polynomial.derivative^[2 * k + 2] p := by
    rw [filonOddPoly_def, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative (2 * k + 1) p]
  rw [h1, h2, Finset.sum_range_succ', Finset.sum_range_succ]
  have htail : Polynomial.C ((-1 : ℝ) ^ d / ω ^ (2 * d + 2)) *
      Polynomial.derivative^[2 * d + 2] p = 0 := by
    rw [Polynomial.iterate_derivative_eq_zero (by omega), mul_zero]
  have h0 : Polynomial.C ((-1 : ℝ) ^ 0 / ω ^ (2 * 0)) * Polynomial.derivative^[2 * 0] p = p := by
    simp
  rw [htail, add_zero, h0, add_right_comm, ← Finset.sum_add_distrib]
  have hcancel : ∑ k ∈ Finset.range d,
      (Polynomial.C ((-1 : ℝ) ^ (k + 1) / ω ^ (2 * (k + 1))) *
          Polynomial.derivative^[2 * (k + 1)] p +
        Polynomial.C ((-1 : ℝ) ^ k / ω ^ (2 * k + 2)) *
          Polynomial.derivative^[2 * k + 2] p) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← add_mul, ← map_add,
      show (-1 : ℝ) ^ (k + 1) / ω ^ (2 * k + 2) + (-1 : ℝ) ^ k / ω ^ (2 * k + 2) = 0 by
        rw [pow_succ]; ring, map_zero, zero_mul]
  rw [hcancel, zero_add]

/-- Relation `filonOddPoly ω p = C ω⁻¹ * filonEvenPoly ω p.derivative` for `ω ≠ 0`. -/
theorem filonOddPoly_eq_C_inv_mul_filonEvenPoly_derivative {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) :
    filonOddPoly ω p = Polynomial.C ω⁻¹ * filonEvenPoly ω p.derivative := by
  have hdeg : p.derivative.natDegree < p.natDegree + 1 :=
    Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))
  rw [filonOddPoly_def, filonEvenPoly_eq_sum_of_lt ω p.derivative hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Function.iterate_succ_apply Polynomial.derivative (2 * k) p, ← mul_assoc, ← map_mul]
  congr 2; field_simp [hω]; ring

/-- Recursive formula `filonEvenPoly ω p = C ω⁻¹ * p - C ω⁻¹ * filonOddPoly ω p.derivative`
for `ω ≠ 0`. -/
theorem filonEvenPoly_eq_recur {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) :
    filonEvenPoly ω p =
      Polynomial.C ω⁻¹ * p - Polynomial.C ω⁻¹ * filonOddPoly ω p.derivative := by
  have hcomm : (filonOddPoly ω p).derivative = filonOddPoly ω p.derivative := by
    have hdeg : p.derivative.natDegree < p.natDegree + 1 :=
      Nat.lt_succ_of_le ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _))
    rw [filonOddPoly_def, filonOddPoly_eq_sum_of_lt ω p.derivative hdeg, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative (2 * k + 1) p,
      Function.iterate_succ_apply Polynomial.derivative (2 * k + 1) p]
  have hsys := C_mul_filonEvenPoly_add_derivative_filonOddPoly hω p
  rw [hcomm] at hsys
  have hmul := congrArg (Polynomial.C ω⁻¹ * ·) hsys
  simp only [mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hω, map_one, one_mul] at hmul
  exact eq_sub_of_add_eq hmul

/-- Exact antiderivative of `t ↦ p.eval t * Real.cos (ω * t)` for `ω ≠ 0`. -/
noncomputable def filonCosAntideriv (ω : ℝ) (p : ℝ[X]) (t : ℝ) : ℝ :=
  (filonEvenPoly ω p).eval t * Real.sin (ω * t) + (filonOddPoly ω p).eval t * Real.cos (ω * t)

theorem filonCosAntideriv_def (ω : ℝ) (p : ℝ[X]) :
    filonCosAntideriv ω p = fun t ↦ (filonEvenPoly ω p).eval t * Real.sin (ω * t) +
      (filonOddPoly ω p).eval t * Real.cos (ω * t) := rfl

@[simp, grind =] theorem filonCosAntideriv_apply (ω : ℝ) (p : ℝ[X]) (t : ℝ) :
    filonCosAntideriv ω p t = (filonEvenPoly ω p).eval t * Real.sin (ω * t) +
      (filonOddPoly ω p).eval t * Real.cos (ω * t) := rfl

/-- Exact antiderivative of `t ↦ p.eval t * Real.sin (ω * t)` for `ω ≠ 0`. -/
noncomputable def filonSinAntideriv (ω : ℝ) (p : ℝ[X]) (t : ℝ) : ℝ :=
  -(filonEvenPoly ω p).eval t * Real.cos (ω * t) + (filonOddPoly ω p).eval t * Real.sin (ω * t)

theorem filonSinAntideriv_def (ω : ℝ) (p : ℝ[X]) :
    filonSinAntideriv ω p = fun t ↦ -(filonEvenPoly ω p).eval t * Real.cos (ω * t) +
      (filonOddPoly ω p).eval t * Real.sin (ω * t) := rfl

@[simp, grind =] theorem filonSinAntideriv_apply (ω : ℝ) (p : ℝ[X]) (t : ℝ) :
    filonSinAntideriv ω p t = -(filonEvenPoly ω p).eval t * Real.cos (ω * t) +
      (filonOddPoly ω p).eval t * Real.sin (ω * t) := rfl

/-- The cosine antiderivative of the zero polynomial vanishes identically. -/
theorem filonCosAntideriv_zero (ω t : ℝ) : filonCosAntideriv ω 0 t = 0 := by simp

/-- The sine antiderivative of the zero polynomial vanishes identically. -/
theorem filonSinAntideriv_zero (ω t : ℝ) : filonSinAntideriv ω 0 t = 0 := by simp

/-- Closed-form cosine antiderivative for a constant polynomial `C c`. -/
theorem filonCosAntideriv_C (ω c t : ℝ) :
    filonCosAntideriv ω (Polynomial.C c) t = (c / ω) * Real.sin (ω * t) := by simp

/-- Closed-form sine antiderivative for a constant polynomial `C c`. -/
theorem filonSinAntideriv_C (ω c t : ℝ) :
    filonSinAntideriv ω (Polynomial.C c) t = -(c / ω) * Real.cos (ω * t) := by simp

/-- Closed-form cosine antiderivative for the linear monomial `X`. -/
theorem filonCosAntideriv_X (ω t : ℝ) :
    filonCosAntideriv ω Polynomial.X t =
      (t / ω) * Real.sin (ω * t) + (1 / ω ^ 2) * Real.cos (ω * t) := by
  simp only [filonCosAntideriv_apply, filonEvenPoly_X, filonOddPoly_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv]; ring

/-- Closed-form sine antiderivative for the linear monomial `X`. -/
theorem filonSinAntideriv_X (ω t : ℝ) :
    filonSinAntideriv ω Polynomial.X t =
      -(t / ω) * Real.cos (ω * t) + (1 / ω ^ 2) * Real.sin (ω * t) := by
  simp only [filonSinAntideriv_apply, filonEvenPoly_X, filonOddPoly_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, div_eq_mul_inv]; ring

/-- Integration-by-parts recursion for `filonCosAntideriv` (`ω ≠ 0`). -/
theorem filonCosAntideriv_eq_recur {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) (t : ℝ) :
    filonCosAntideriv ω p t =
      (p.eval t / ω) * Real.sin (ω * t) - (1 / ω) * filonSinAntideriv ω p.derivative t := by
  rw [filonCosAntideriv_apply, filonSinAntideriv_apply, filonEvenPoly_eq_recur hω p,
    filonOddPoly_eq_C_inv_mul_filonEvenPoly_derivative hω p]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- Integration-by-parts recursion for `filonSinAntideriv` (`ω ≠ 0`). -/
theorem filonSinAntideriv_eq_recur {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) (t : ℝ) :
    filonSinAntideriv ω p t =
      -(p.eval t / ω) * Real.cos (ω * t) + (1 / ω) * filonCosAntideriv ω p.derivative t := by
  rw [filonSinAntideriv_apply, filonCosAntideriv_apply, filonEvenPoly_eq_recur hω p,
    filonOddPoly_eq_C_inv_mul_filonEvenPoly_derivative hω p]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]; ring

/-- Exact derivative of `filonCosAntideriv ω p` for `ω ≠ 0`: `p(t) * cos(ω t)`. -/
theorem hasDerivAt_filonCosAntideriv {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (filonCosAntideriv ω p) (p.eval t * Real.cos (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  have hsum := ((Polynomial.hasDerivAt (filonEvenPoly ω p) t).fun_mul
      ((Real.hasDerivAt_sin (ω * t)).comp t hlin)).fun_add
    ((Polynomial.hasDerivAt (filonOddPoly ω p) t).fun_mul
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin))
  have h1 := congrArg (Polynomial.eval t) (derivative_filonEvenPoly hω p)
  have h2 := congrArg (Polynomial.eval t) (C_mul_filonEvenPoly_add_derivative_filonOddPoly hω p)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C] at h1 h2
  rw [filonCosAntideriv_def]
  exact hsum.congr_deriv (by simp only [Function.comp_apply]; rw [h1, ← h2]; ring)

/-- Exact derivative of `filonSinAntideriv ω p` for `ω ≠ 0`: `p(t) * sin(ω t)`. -/
theorem hasDerivAt_filonSinAntideriv {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) (t : ℝ) :
    HasDerivAt (filonSinAntideriv ω p) (p.eval t * Real.sin (ω * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
  have hsum := ((Polynomial.hasDerivAt (filonEvenPoly ω p) t).fun_neg.fun_mul
      ((Real.hasDerivAt_cos (ω * t)).comp t hlin)).fun_add
    ((Polynomial.hasDerivAt (filonOddPoly ω p) t).fun_mul
      ((Real.hasDerivAt_sin (ω * t)).comp t hlin))
  have h1 := congrArg (Polynomial.eval t) (derivative_filonEvenPoly hω p)
  have h2 := congrArg (Polynomial.eval t) (C_mul_filonEvenPoly_add_derivative_filonOddPoly hω p)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C] at h1 h2
  rw [filonSinAntideriv_def]
  exact hsum.congr_deriv (by simp only [Function.comp_apply]; rw [h1, ← h2]; ring)

/-- **Exact Filon polynomial–cosine FTC identity** (`ω ≠ 0`). -/
theorem integral_poly_mul_cos_eq {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, p.eval t * Real.cos (ω * t) = filonCosAntideriv ω p b - filonCosAntideriv ω p a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_filonCosAntideriv hω p t)
    (((Polynomial.continuous p).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable a b)

/-- **Exact Filon polynomial–sine FTC identity** (`ω ≠ 0`). -/
theorem integral_poly_mul_sin_eq {ω : ℝ} (hω : ω ≠ 0) (p : ℝ[X]) (a b : ℝ) :
    ∫ t in a..b, p.eval t * Real.sin (ω * t) = filonSinAntideriv ω p b - filonSinAntideriv ω p a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_filonSinAntideriv hω p t)
    (((Polynomial.continuous p).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable a b)

/-- Closed-form constant specialization of `integral_poly_mul_cos_eq` (`p = C c`, `ω ≠ 0`). -/
theorem integral_poly_C_mul_cos_eq {ω : ℝ} (hω : ω ≠ 0) (c a b : ℝ) :
    ∫ t in a..b, (Polynomial.C c).eval t * Real.cos (ω * t) =
      (c / ω) * (Real.sin (ω * b) - Real.sin (ω * a)) := by
  rw [integral_poly_mul_cos_eq hω, filonCosAntideriv_C, filonCosAntideriv_C]; ring

/-- Closed-form constant specialization of `integral_poly_mul_sin_eq` (`p = C c`, `ω ≠ 0`). -/
theorem integral_poly_C_mul_sin_eq {ω : ℝ} (hω : ω ≠ 0) (c a b : ℝ) :
    ∫ t in a..b, (Polynomial.C c).eval t * Real.sin (ω * t) =
      -(c / ω) * (Real.cos (ω * b) - Real.cos (ω * a)) := by
  rw [integral_poly_mul_sin_eq hω, filonSinAntideriv_C, filonSinAntideriv_C]; ring

/-- Closed-form linear specialization of `integral_poly_mul_cos_eq` (`p = X`, `ω ≠ 0`). -/
theorem integral_poly_X_mul_cos_eq {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ t in a..b, (Polynomial.X : ℝ[X]).eval t * Real.cos (ω * t) =
      (b * Real.sin (ω * b) - a * Real.sin (ω * a)) / ω +
        (Real.cos (ω * b) - Real.cos (ω * a)) / ω ^ 2 := by
  rw [integral_poly_mul_cos_eq hω, filonCosAntideriv_X, filonCosAntideriv_X]; ring

/-- Closed-form linear specialization of `integral_poly_mul_sin_eq` (`p = X`, `ω ≠ 0`). -/
theorem integral_poly_X_mul_sin_eq {ω : ℝ} (hω : ω ≠ 0) (a b : ℝ) :
    ∫ t in a..b, (Polynomial.X : ℝ[X]).eval t * Real.sin (ω * t) =
      -(b * Real.cos (ω * b) - a * Real.cos (ω * a)) / ω +
        (Real.sin (ω * b) - Real.sin (ω * a)) / ω ^ 2 := by
  rw [integral_poly_mul_sin_eq hω, filonSinAntideriv_X, filonSinAntideriv_X]; ring

end Antiderivative

/-! ### Filon–Lagrange trigonometric subinterval quadrature weights -/

section FilonLagrangeWeights

variable {M : ℕ}

/-- Filon–Lagrange cosine subinterval quadrature weight on reference nodes `τ : Fin (M + 1) → ℝ`. -/
noncomputable def filonLagrangeCosWeight (τ : Fin (M + 1) → ℝ) (ω : ℝ) (m : Fin M)
    (n : Fin (M + 1)) : ℝ :=
  ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s * Real.cos (ω * s)

theorem filonLagrangeCosWeight_def (τ : Fin (M + 1) → ℝ) (ω : ℝ) :
    filonLagrangeCosWeight τ ω = fun m n ↦ ∫ s in τ m.castSucc..τ m.succ,
      (Lagrange.basis Finset.univ τ n).eval s * Real.cos (ω * s) := rfl

@[simp, grind =] theorem filonLagrangeCosWeight_apply (τ : Fin (M + 1) → ℝ) (ω : ℝ) (m : Fin M)
    (n : Fin (M + 1)) : filonLagrangeCosWeight τ ω m n = ∫ s in τ m.castSucc..τ m.succ,
      (Lagrange.basis Finset.univ τ n).eval s * Real.cos (ω * s) := rfl

/-- Filon–Lagrange sine subinterval quadrature weight on reference nodes `τ : Fin (M + 1) → ℝ`. -/
noncomputable def filonLagrangeSinWeight (τ : Fin (M + 1) → ℝ) (ω : ℝ) (m : Fin M)
    (n : Fin (M + 1)) : ℝ :=
  ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s * Real.sin (ω * s)

theorem filonLagrangeSinWeight_def (τ : Fin (M + 1) → ℝ) (ω : ℝ) :
    filonLagrangeSinWeight τ ω = fun m n ↦ ∫ s in τ m.castSucc..τ m.succ,
      (Lagrange.basis Finset.univ τ n).eval s * Real.sin (ω * s) := rfl

@[simp, grind =] theorem filonLagrangeSinWeight_apply (τ : Fin (M + 1) → ℝ) (ω : ℝ) (m : Fin M)
    (n : Fin (M + 1)) : filonLagrangeSinWeight τ ω m n = ∫ s in τ m.castSucc..τ m.succ,
      (Lagrange.basis Finset.univ τ n).eval s * Real.sin (ω * s) := rfl

/-- Closed-form evaluation of `filonLagrangeCosWeight` via `filonCosAntideriv` for `ω ≠ 0`. -/
theorem filonLagrangeCosWeight_eq_sub_antideriv (τ : Fin (M + 1) → ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (m : Fin M) (n : Fin (M + 1)) :
    filonLagrangeCosWeight τ ω m n =
      filonCosAntideriv ω (Lagrange.basis Finset.univ τ n) (τ m.succ) -
        filonCosAntideriv ω (Lagrange.basis Finset.univ τ n) (τ m.castSucc) :=
  integral_poly_mul_cos_eq hω (Lagrange.basis Finset.univ τ n) (τ m.castSucc) (τ m.succ)

/-- Closed-form evaluation of `filonLagrangeSinWeight` via `filonSinAntideriv` for `ω ≠ 0`. -/
theorem filonLagrangeSinWeight_eq_sub_antideriv (τ : Fin (M + 1) → ℝ) {ω : ℝ} (hω : ω ≠ 0)
    (m : Fin M) (n : Fin (M + 1)) :
    filonLagrangeSinWeight τ ω m n =
      filonSinAntideriv ω (Lagrange.basis Finset.univ τ n) (τ m.succ) -
        filonSinAntideriv ω (Lagrange.basis Finset.univ τ n) (τ m.castSucc) :=
  integral_poly_mul_sin_eq hω (Lagrange.basis Finset.univ τ n) (τ m.castSucc) (τ m.succ)

/-- At `ω = 0`, `filonLagrangeCosWeight` reduces to the unweighted Lagrange subinterval weight. -/
theorem filonLagrangeCosWeight_zero (τ : Fin (M + 1) → ℝ) (m : Fin M) (n : Fin (M + 1)) :
    filonLagrangeCosWeight τ 0 m n =
      ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s := by
  simp [filonLagrangeCosWeight_apply]

/-- At `ω = 0`, `filonLagrangeSinWeight` vanishes identically. -/
theorem filonLagrangeSinWeight_zero (τ : Fin (M + 1) → ℝ) (m : Fin M) (n : Fin (M + 1)) :
    filonLagrangeSinWeight τ 0 m n = 0 := by simp [filonLagrangeSinWeight_apply]

private theorem abs_integral_basis_mul_le {τ : Fin (M + 1) → ℝ} {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (n : Fin (M + 1)) {w : ℝ → ℝ} (hwc : Continuous w)
    (hw1 : ∀ s, |w s| ≤ 1) :
    |∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s * w s| ≤
      ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| := by
  calc |∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s * w s|
      ≤ ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s * w s| :=
        intervalIntegral.abs_integral_le_integral_abs hτm
    _ ≤ ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| := by
        refine intervalIntegral.integral_mono_on hτm
          (((Polynomial.continuous _).fun_mul hwc).abs.intervalIntegrable _ _)
          ((Polynomial.continuous _).abs.intervalIntegrable _ _) fun s _ ↦ ?_
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hw1 s)

/-- Frequency-independent bound for `filonLagrangeCosWeight` (`τ m.castSucc ≤ τ m.succ`). -/
theorem abs_filonLagrangeCosWeight_le {τ : Fin (M + 1) → ℝ} (ω : ℝ) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (n : Fin (M + 1)) :
    |filonLagrangeCosWeight τ ω m n| ≤
      ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| :=
  abs_integral_basis_mul_le hτm n (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    (fun s ↦ Real.abs_cos_le_one (ω * s))

/-- Frequency-independent bound for `filonLagrangeSinWeight` (`τ m.castSucc ≤ τ m.succ`). -/
theorem abs_filonLagrangeSinWeight_le {τ : Fin (M + 1) → ℝ} (ω : ℝ) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (n : Fin (M + 1)) :
    |filonLagrangeSinWeight τ ω m n| ≤
      ∫ s in τ m.castSucc..τ m.succ, |(Lagrange.basis Finset.univ τ n).eval s| :=
  abs_integral_basis_mul_le hτm n (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    (fun s ↦ Real.abs_sin_le_one (ω * s))

private theorem sum_integral_basis_mul_eq {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (m : Fin M) {w : ℝ → ℝ} (hwc : Continuous w) :
    ∑ n : Fin (M + 1),
        ∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s * w s =
      ∫ s in τ m.castSucc..τ m.succ, w s := by
  rw [← intervalIntegral.integral_finsetSum
    (f := fun n s ↦ (Lagrange.basis Finset.univ τ n).eval s * w s)
    (fun n _ ↦ ((Polynomial.continuous _).fun_mul hwc).intervalIntegrable _ _)]
  simp_rw [← Finset.sum_mul, ← Polynomial.eval_finsetSum,
    Lagrange.sum_basis hτ.injOn Finset.univ_nonempty, Polynomial.eval_one, one_mul]

/-- Partition of unity for Filon–Lagrange cosine weights on injective nodes `τ`. -/
theorem sum_filonLagrangeCosWeight_eq {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (ω : ℝ) (m : Fin M) :
    ∑ n : Fin (M + 1), filonLagrangeCosWeight τ ω m n =
      ∫ s in τ m.castSucc..τ m.succ, Real.cos (ω * s) :=
  sum_integral_basis_mul_eq hτ m (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Partition of unity for Filon–Lagrange sine weights on injective nodes `τ`. -/
theorem sum_filonLagrangeSinWeight_eq {τ : Fin (M + 1) → ℝ} (hτ : Function.Injective τ)
    (ω : ℝ) (m : Fin M) :
    ∑ n : Fin (M + 1), filonLagrangeSinWeight τ ω m n =
      ∫ s in τ m.castSucc..τ m.succ, Real.sin (ω * s) :=
  sum_integral_basis_mul_eq hτ m (Real.continuous_sin.comp (continuous_const.mul continuous_id))

private theorem intervalIntegral_weight_smul_nodalReconstruct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (τ : Fin (M + 1) → ℝ) {w : ℝ → ℝ} (hwc : Continuous w)
    (v : Fin (M + 1) → E) (m : Fin M) :
    ∫ s in τ m.castSucc..τ m.succ, w s • Lagrange.nodalReconstruct τ v s =
      ∑ n : Fin (M + 1),
        (∫ s in τ m.castSucc..τ m.succ, (Lagrange.basis Finset.univ τ n).eval s * w s) • v n := by
  simp_rw [Lagrange.nodalReconstruct_apply, Finset.smul_sum, smul_smul, mul_comm (w _)]
  rw [intervalIntegral.integral_finsetSum
    (f := fun n s ↦ ((Lagrange.basis Finset.univ τ n).eval s * w s) • v n)
    (fun n _ ↦ (((Polynomial.continuous _).fun_mul hwc).smul continuous_const).intervalIntegrable
      _ _)]
  exact Finset.sum_congr rfl fun n _ ↦ intervalIntegral.integral_smul_const _ _

/-- Exact cosine-weighted integration of a Banach-valued `Lagrange.nodalReconstruct` on
`[τ m.castSucc, τ m.succ]`. -/
theorem intervalIntegral_cos_smul_nodalReconstruct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (τ : Fin (M + 1) → ℝ) (ω : ℝ) (v : Fin (M + 1) → E)
    (m : Fin M) :
    ∫ s in τ m.castSucc..τ m.succ, Real.cos (ω * s) • Lagrange.nodalReconstruct τ v s =
      ∑ n : Fin (M + 1), filonLagrangeCosWeight τ ω m n • v n :=
  intervalIntegral_weight_smul_nodalReconstruct τ
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)) v m

/-- Exact sine-weighted integration of a Banach-valued `Lagrange.nodalReconstruct` on
`[τ m.castSucc, τ m.succ]`. -/
theorem intervalIntegral_sin_smul_nodalReconstruct {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (τ : Fin (M + 1) → ℝ) (ω : ℝ) (v : Fin (M + 1) → E)
    (m : Fin M) :
    ∫ s in τ m.castSucc..τ m.succ, Real.sin (ω * s) • Lagrange.nodalReconstruct τ v s =
      ∑ n : Fin (M + 1), filonLagrangeSinWeight τ ω m n • v n :=
  intervalIntegral_weight_smul_nodalReconstruct τ
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)) v m

end FilonLagrangeWeights

/-! ### Shifted-interval cosine and sine addition theorems -/

section ShiftedAddition

section ShiftedScaled

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem intervalIntegral_trig_smul_nodalReconstruct_scaled {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (τ : Fin (M + 1) → ℝ) (ω c₁ c₂ : ℝ) (w : ℝ → ℝ)
    (hw : ∀ s : ℝ, w (t₀ + dt * s) = c₁ * Real.cos ((ω * dt) * s) + c₂ * Real.sin ((ω * dt) * s))
    (v : Fin (M + 1) → E) (m : Fin M) :
    ∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        w t • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v t =
      dt • (c₁ • ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n • v n +
        c₂ • ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n • v n) := by
  have hcomp := intervalIntegral.integral_comp_mul_add (a := τ m.castSucc) (b := τ m.succ)
    (f := fun t ↦ w t • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v t) hdt t₀
  have hsub : ∀ s : ℝ,
      w (dt * s + t₀) • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v (dt * s + t₀) =
        c₁ • (Real.cos ((ω * dt) * s) • Lagrange.nodalReconstruct τ v s) +
          c₂ • (Real.sin ((ω * dt) * s) • Lagrange.nodalReconstruct τ v s) := fun s ↦ by
    rw [add_comm (dt * s) t₀, Lagrange.nodalReconstruct_affine hdt v s, hw s, add_smul,
      smul_smul, smul_smul]
  simp_rw [hsub] at hcomp
  have hint_cos : IntervalIntegrable
      (fun s ↦ c₁ • (Real.cos ((ω * dt) * s) • Lagrange.nodalReconstruct τ v s))
      MeasureTheory.volume (τ m.castSucc) (τ m.succ) :=
    (continuous_const.smul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
      (Lagrange.contDiff_nodalReconstruct τ v 0).continuous)).intervalIntegrable _ _
  have hint_sin : IntervalIntegrable
      (fun s ↦ c₂ • (Real.sin ((ω * dt) * s) • Lagrange.nodalReconstruct τ v s))
      MeasureTheory.volume (τ m.castSucc) (τ m.succ) :=
    (continuous_const.smul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).smul
      (Lagrange.contDiff_nodalReconstruct τ v 0).continuous)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint_cos hint_sin, intervalIntegral.integral_smul,
    intervalIntegral.integral_smul, intervalIntegral_cos_smul_nodalReconstruct,
    intervalIntegral_sin_smul_nodalReconstruct] at hcomp
  have hmul := congrArg (dt • ·) hcomp
  simp only [smul_smul, mul_inv_cancel₀ hdt, one_smul, add_comm (dt * _)] at hmul
  exact hmul.symm

/-- **Shifted-interval cosine addition theorem for scaled Lagrange reconstructions** (`dt ≠ 0`). -/
theorem intervalIntegral_cos_smul_nodalReconstruct_scaled {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (τ : Fin (M + 1) → ℝ) (ω : ℝ) (v : Fin (M + 1) → E) (m : Fin M) :
    ∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        Real.cos (ω * t) • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v t =
      dt • (Real.cos (ω * t₀) • ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n • v n -
        Real.sin (ω * t₀) • ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n • v n) := by
  have h := intervalIntegral_trig_smul_nodalReconstruct_scaled hdt τ ω (Real.cos (ω * t₀))
    (-Real.sin (ω * t₀)) (fun t ↦ Real.cos (ω * t))
    (fun s ↦ by rw [show ω * (t₀ + dt * s) = ω * t₀ + (ω * dt) * s by ring, Real.cos_add]; ring)
    v m
  simpa only [neg_smul, ← sub_eq_add_neg] using h

/-- **Shifted-interval sine addition theorem for scaled Lagrange reconstructions** (`dt ≠ 0`). -/
theorem intervalIntegral_sin_smul_nodalReconstruct_scaled {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (τ : Fin (M + 1) → ℝ) (ω : ℝ) (v : Fin (M + 1) → E) (m : Fin M) :
    ∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        Real.sin (ω * t) • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v t =
      dt • (Real.sin (ω * t₀) • ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n • v n +
        Real.cos (ω * t₀) • ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n • v n) :=
  intervalIntegral_trig_smul_nodalReconstruct_scaled hdt τ ω (Real.sin (ω * t₀))
    (Real.cos (ω * t₀)) (fun t ↦ Real.sin (ω * t))
    (fun s ↦ by rw [show ω * (t₀ + dt * s) = ω * t₀ + (ω * dt) * s by ring, Real.sin_add]) v m

end ShiftedScaled

/-- Real-valued scalar-product specialization of
`intervalIntegral_cos_smul_nodalReconstruct_scaled`. -/
theorem intervalIntegral_nodalReconstruct_mul_cos_scaled {M : ℕ} {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (τ : Fin (M + 1) → ℝ) (ω : ℝ) (v : Fin (M + 1) → ℝ) (m : Fin M) :
    ∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v t * Real.cos (ω * t) =
      dt * (Real.cos (ω * t₀) * ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n * v n -
        Real.sin (ω * t₀) * ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n * v n) := by
  simpa only [smul_eq_mul, mul_comm (Real.cos _)] using
    intervalIntegral_cos_smul_nodalReconstruct_scaled (E := ℝ) hdt τ ω v m

/-- Real-valued scalar-product specialization of
`intervalIntegral_sin_smul_nodalReconstruct_scaled`. -/
theorem intervalIntegral_nodalReconstruct_mul_sin_scaled {M : ℕ} {t₀ dt : ℝ} (hdt : dt ≠ 0)
    (τ : Fin (M + 1) → ℝ) (ω : ℝ) (v : Fin (M + 1) → ℝ) (m : Fin M) :
    ∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k) v t * Real.sin (ω * t) =
      dt * (Real.sin (ω * t₀) * ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n * v n +
        Real.cos (ω * t₀) * ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n * v n) := by
  simpa only [smul_eq_mul, mul_comm (Real.sin _)] using
    intervalIntegral_sin_smul_nodalReconstruct_scaled (E := ℝ) hdt τ ω v m

private theorem intervalIntegral_shift_trig_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {t_m h : ℝ} (ω c₁ c₂ : ℝ) (w : ℝ → ℝ)
    (hw : ∀ u : ℝ, w (u + t_m) = c₁ * Real.cos (ω * u) + c₂ * Real.sin (ω * u))
    (hf : IntervalIntegrable f MeasureTheory.volume 0 h) :
    ∫ t in t_m..(t_m + h), w t • f (t - t_m) =
      c₁ • (∫ u in (0 : ℝ)..h, Real.cos (ω * u) • f u) +
        c₂ • (∫ u in (0 : ℝ)..h, Real.sin (ω * u) • f u) := by
  have hcomp := intervalIntegral.integral_comp_sub_right
    (a := t_m) (b := t_m + h) (d := t_m) (f := fun u ↦ w (u + t_m) • f u)
  simp only [sub_self, add_sub_cancel_left, sub_add_cancel] at hcomp
  rw [hcomp, show (fun u : ℝ ↦ w (u + t_m) • f u) =
      fun u ↦ c₁ • (Real.cos (ω * u) • f u) + c₂ • (Real.sin (ω * u) • f u) by
    funext u; rw [hw u, add_smul, smul_smul, smul_smul]]
  have hcos : IntervalIntegrable (fun u ↦ Real.cos (ω * u) • f u) MeasureTheory.volume 0 h :=
    hf.continuousOn_smul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
  have hsin : IntervalIntegrable (fun u ↦ Real.sin (ω * u) • f u) MeasureTheory.volume 0 h :=
    hf.continuousOn_smul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
  rw [intervalIntegral.integral_add (f := fun u ↦ c₁ • (Real.cos (ω * u) • f u))
      (g := fun u ↦ c₂ • (Real.sin (ω * u) • f u)) (hcos.smul c₁) (hsin.smul c₂),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]

/-- **Shifted-subinterval cosine addition theorem** on `[t_m, t_m + h]` relative to `[0, h]`. -/
theorem intervalIntegral_shift_cos_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t_m h : ℝ} (ω : ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 h) :
    ∫ t in t_m..(t_m + h), Real.cos (ω * t) • f (t - t_m) =
      Real.cos (ω * t_m) • (∫ u in (0 : ℝ)..h, Real.cos (ω * u) • f u) -
        Real.sin (ω * t_m) • (∫ u in (0 : ℝ)..h, Real.sin (ω * u) • f u) := by
  have hres := intervalIntegral_shift_trig_smul (f := f) (t_m := t_m) (h := h) ω
    (Real.cos (ω * t_m)) (-Real.sin (ω * t_m)) (fun t ↦ Real.cos (ω * t))
    (fun u ↦ by rw [show ω * (u + t_m) = ω * t_m + ω * u by ring, Real.cos_add]; ring) hf
  simpa only [neg_smul, ← sub_eq_add_neg] using hres

/-- **Shifted-subinterval sine addition theorem** on `[t_m, t_m + h]` relative to `[0, h]`. -/
theorem intervalIntegral_shift_sin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t_m h : ℝ} (ω : ℝ) (hf : IntervalIntegrable f MeasureTheory.volume 0 h) :
    ∫ t in t_m..(t_m + h), Real.sin (ω * t) • f (t - t_m) =
      Real.sin (ω * t_m) • (∫ u in (0 : ℝ)..h, Real.cos (ω * u) • f u) +
        Real.cos (ω * t_m) • (∫ u in (0 : ℝ)..h, Real.sin (ω * u) • f u) :=
  intervalIntegral_shift_trig_smul (f := f) (t_m := t_m) (h := h) ω
    (Real.sin (ω * t_m)) (Real.cos (ω * t_m)) (fun t ↦ Real.sin (ω * t))
    (fun u ↦ by rw [show ω * (u + t_m) = ω * t_m + ω * u by ring, Real.sin_add]) hf

/-- **Shifted-subinterval polynomial cosine addition theorem** on `[t_m, t_m + h]`. -/
theorem intervalIntegral_poly_shift_mul_cos (p : ℝ[X]) (t_m h ω : ℝ) :
    ∫ t in t_m..(t_m + h), p.eval (t - t_m) * Real.cos (ω * t) =
      Real.cos (ω * t_m) * (∫ u in (0 : ℝ)..h, p.eval u * Real.cos (ω * u)) -
        Real.sin (ω * t_m) * (∫ u in (0 : ℝ)..h, p.eval u * Real.sin (ω * u)) := by
  simpa only [smul_eq_mul, mul_comm (Real.cos _), mul_comm (Real.sin _)] using
    intervalIntegral_shift_cos_smul (E := ℝ) (f := fun u ↦ p.eval u) (t_m := t_m) (h := h) ω
      ((Polynomial.continuous p).intervalIntegrable 0 h)

/-- **Shifted-subinterval polynomial sine addition theorem** on `[t_m, t_m + h]`. -/
theorem intervalIntegral_poly_shift_mul_sin (p : ℝ[X]) (t_m h ω : ℝ) :
    ∫ t in t_m..(t_m + h), p.eval (t - t_m) * Real.sin (ω * t) =
      Real.sin (ω * t_m) * (∫ u in (0 : ℝ)..h, p.eval u * Real.cos (ω * u)) +
        Real.cos (ω * t_m) * (∫ u in (0 : ℝ)..h, p.eval u * Real.sin (ω * u)) := by
  simpa only [smul_eq_mul, mul_comm (Real.cos _), mul_comm (Real.sin _)] using
    intervalIntegral_shift_sin_smul (E := ℝ) (f := fun u ↦ p.eval u) (t_m := t_m) (h := h) ω
      ((Polynomial.continuous p).intervalIntegrable 0 h)

end ShiftedAddition

/-! ### Frequency-independent Filon quadrature error bounds -/

section ErrorBounds

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_intervalIntegral_weight_smul_sub_nodalReconstruct_le {t₀ dt B : ℝ}
    (hdt : 0 < dt) {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {a b : ℝ} (hab_le : a ≤ b)
    (ha : a ∈ Set.Icc t₀ (t₀ + dt)) (hb : b ∈ Set.Icc t₀ (t₀ + dt)) {w : ℝ → ℝ}
    (hw : ∀ t, |w t| ≤ 1) {g : ℝ → E} (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖∫ t in a..b, w t • (g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
        (fun n ↦ g (t₀ + dt * τ n)) t)‖ ≤
      B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by
  have hdom : t₀ < t₀ + dt := by linarith
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB t₀ (Set.left_mem_Icc.mpr hdom.le))
  have hξ_inj : Function.Injective (fun k ↦ t₀ + dt * τ k) := fun i j hij ↦
    hτ_inj (mul_left_cancel₀ hdt.ne' (add_left_cancel hij))
  have hξ_mem : ∀ n : Fin (M + 1), t₀ + dt * τ n ∈ Set.Icc t₀ (t₀ + dt) := fun n ↦
    ⟨by nlinarith [(hτ_mem n).1], by nlinarith [(hτ_mem n).2]⟩
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖w t • (g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
        (fun n ↦ g (t₀ + dt * τ n)) t)‖ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) := by
    intro t ht
    rw [Set.uIoc_of_le hab_le] at ht
    have ht_Icc : t ∈ Set.Icc t₀ (t₀ + dt) := ⟨ha.1.trans ht.1.le, ht.2.trans hb.2⟩
    rw [norm_smul, Real.norm_eq_abs]
    calc |w t| * ‖g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
            (fun n ↦ g (t₀ + dt * τ n)) t‖
        ≤ 1 * ‖g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
            (fun n ↦ g (t₀ + dt * τ n)) t‖ := mul_le_mul_of_nonneg_right (hw t) (norm_nonneg _)
      _ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) := by
          simpa only [one_mul, add_sub_cancel_left] using
            Lagrange.norm_sub_nodalReconstruct_le_pow hdom hξ_inj hξ_mem hg hB ht_Icc
  have hwidth : |b - a| ≤ dt := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab_le)]; linarith [ha.1, hb.2]
  calc ‖∫ t in a..b, w t • (g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
          (fun n ↦ g (t₀ + dt * τ n)) t)‖
      ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 1) * dt := by gcongr
    _ = B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by ring

/-- **Frequency-independent cosine Filon subinterval error bound**: bounded by
`B / (M + 1)! * dt ^ (M + 2)` independently of the oscillation frequency `ω`. -/
theorem norm_intervalIntegral_cos_smul_sub_nodalReconstruct_le {t₀ dt B : ℝ} (hdt : 0 < dt)
    {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (ω : ℝ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        Real.cos (ω * t) • (g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
          (fun n ↦ g (t₀ + dt * τ n)) t)‖ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) :=
  norm_intervalIntegral_weight_smul_sub_nodalReconstruct_le hdt hτ_inj hτ_mem (by nlinarith)
    ⟨by nlinarith [(hτ_mem m.castSucc).1], by nlinarith [(hτ_mem m.castSucc).2]⟩
    ⟨by nlinarith [(hτ_mem m.succ).1], by nlinarith [(hτ_mem m.succ).2]⟩
    (fun t ↦ Real.abs_cos_le_one (ω * t)) hg hB

/-- **Frequency-independent sine Filon subinterval error bound**: bounded by
`B / (M + 1)! * dt ^ (M + 2)` independently of the oscillation frequency `ω`. -/
theorem norm_intervalIntegral_sin_smul_sub_nodalReconstruct_le {t₀ dt B : ℝ} (hdt : 0 < dt)
    {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (ω : ℝ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
        Real.sin (ω * t) • (g t - Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
          (fun n ↦ g (t₀ + dt * τ n)) t)‖ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) :=
  norm_intervalIntegral_weight_smul_sub_nodalReconstruct_le hdt hτ_inj hτ_mem (by nlinarith)
    ⟨by nlinarith [(hτ_mem m.castSucc).1], by nlinarith [(hτ_mem m.castSucc).2]⟩
    ⟨by nlinarith [(hτ_mem m.succ).1], by nlinarith [(hτ_mem m.succ).2]⟩
    (fun t ↦ Real.abs_sin_le_one (ω * t)) hg hB

private theorem norm_intervalIntegral_sub_nodalReconstruct_of_weight {t₀ dt B : ℝ}
    (hdt : 0 < dt) {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) {w : ℝ → ℝ} (hwc : Continuous w) (hw1 : ∀ t, |w t| ≤ 1)
    {g : ℝ → E} (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖(∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ), w t • g t) -
        ∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ),
          w t • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
            (fun n ↦ g (t₀ + dt * τ n)) t‖ ≤ B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by
  have hsub_Icc :
      Set.uIcc (t₀ + dt * τ m.castSucc) (t₀ + dt * τ m.succ) ⊆ Set.Icc t₀ (t₀ + dt) := by
    rw [Set.uIcc_of_le (by nlinarith)]
    exact Set.Icc_subset_Icc (by nlinarith [(hτ_mem m.castSucc).1])
      (by nlinarith [(hτ_mem m.succ).2])
  have hint_g : IntervalIntegrable (fun t ↦ w t • g t) MeasureTheory.volume
      (t₀ + dt * τ m.castSucc) (t₀ + dt * τ m.succ) :=
    (hwc.continuousOn.smul (hg.continuousOn.mono hsub_Icc)).intervalIntegrable
  have hint_I : IntervalIntegrable (fun t ↦ w t • Lagrange.nodalReconstruct (fun k ↦ t₀ + dt * τ k)
      (fun n ↦ g (t₀ + dt * τ n)) t) MeasureTheory.volume
      (t₀ + dt * τ m.castSucc) (t₀ + dt * τ m.succ) :=
    (hwc.smul (Lagrange.contDiff_nodalReconstruct _ _ 0).continuous).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hint_g hint_I]
  simpa only [smul_sub] using
    norm_intervalIntegral_weight_smul_sub_nodalReconstruct_le hdt hτ_inj hτ_mem (by nlinarith)
      ⟨by nlinarith [(hτ_mem m.castSucc).1], by nlinarith [(hτ_mem m.castSucc).2]⟩
      ⟨by nlinarith [(hτ_mem m.succ).1], by nlinarith [(hτ_mem m.succ).2]⟩ hw1 hg hB

/-- **Frequency-independent cosine Filon–Lagrange quadrature error bound**: in a Banach space,
the error between `∫ cos(ω t) • g(t) dt` and its Filon–Lagrange quadrature sum is at most
`B / (M + 1)! * dt ^ (M + 2)` independently of `ω`. -/
theorem norm_intervalIntegral_cos_smul_sub_filon_le [CompleteSpace E] {t₀ dt B : ℝ}
    (hdt : 0 < dt) {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (ω : ℝ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖(∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ), Real.cos (ω * t) • g t) -
        dt • (Real.cos (ω * t₀) •
            ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n • g (t₀ + dt * τ n) -
          Real.sin (ω * t₀) •
            ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n • g (t₀ + dt * τ n))‖ ≤
      B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by
  rw [← intervalIntegral_cos_smul_nodalReconstruct_scaled hdt.ne' τ ω
    (fun n ↦ g (t₀ + dt * τ n)) m]
  exact norm_intervalIntegral_sub_nodalReconstruct_of_weight hdt hτ_inj hτ_mem hτm
    (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    (fun t ↦ Real.abs_cos_le_one (ω * t)) hg hB

/-- **Frequency-independent sine Filon–Lagrange quadrature error bound**: in a Banach space,
the error between `∫ sin(ω t) • g(t) dt` and its Filon–Lagrange quadrature sum is at most
`B / (M + 1)! * dt ^ (M + 2)` independently of `ω`. -/
theorem norm_intervalIntegral_sin_smul_sub_filon_le [CompleteSpace E] {t₀ dt B : ℝ}
    (hdt : 0 < dt) {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) {m : Fin M}
    (hτm : τ m.castSucc ≤ τ m.succ) (ω : ℝ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖(∫ t in (t₀ + dt * τ m.castSucc)..(t₀ + dt * τ m.succ), Real.sin (ω * t) • g t) -
        dt • (Real.sin (ω * t₀) •
            ∑ n : Fin (M + 1), filonLagrangeCosWeight τ (ω * dt) m n • g (t₀ + dt * τ n) +
          Real.cos (ω * t₀) •
            ∑ n : Fin (M + 1), filonLagrangeSinWeight τ (ω * dt) m n • g (t₀ + dt * τ n))‖ ≤
      B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) := by
  rw [← intervalIntegral_sin_smul_nodalReconstruct_scaled hdt.ne' τ ω
    (fun n ↦ g (t₀ + dt * τ n)) m]
  exact norm_intervalIntegral_sub_nodalReconstruct_of_weight hdt hτ_inj hτ_mem hτm
    (Real.continuous_sin.comp (continuous_const.mul continuous_id))
    (fun t ↦ Real.abs_sin_le_one (ω * t)) hg hB

/-- Full-interval `[t₀, t₀ + dt]` frequency-independent cosine Filon quadrature error bound. -/
theorem norm_intervalIntegral_Icc_cos_smul_sub_nodalReconstruct_le {t₀ dt B : ℝ} (hdt : 0 < dt)
    {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) (ω : ℝ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖∫ t in t₀..(t₀ + dt), Real.cos (ω * t) • (g t - Lagrange.nodalReconstruct
        (fun k ↦ t₀ + dt * τ k) (fun n ↦ g (t₀ + dt * τ n)) t)‖ ≤
      B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) :=
  norm_intervalIntegral_weight_smul_sub_nodalReconstruct_le hdt hτ_inj hτ_mem (by linarith)
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    (fun t ↦ Real.abs_cos_le_one (ω * t)) hg hB

/-- Full-interval `[t₀, t₀ + dt]` frequency-independent sine Filon quadrature error bound. -/
theorem norm_intervalIntegral_Icc_sin_smul_sub_nodalReconstruct_le {t₀ dt B : ℝ} (hdt : 0 < dt)
    {τ : Fin (M + 1) → ℝ} (hτ_inj : Function.Injective τ)
    (hτ_mem : ∀ n : Fin (M + 1), τ n ∈ Set.Icc (0 : ℝ) 1) (ω : ℝ) {g : ℝ → E}
    (hg : ContDiffOn ℝ (M + 1) g (Set.Icc t₀ (t₀ + dt)))
    (hB : ∀ s ∈ Set.Icc t₀ (t₀ + dt),
      ‖iteratedDerivWithin (M + 1) g (Set.Icc t₀ (t₀ + dt)) s‖ ≤ B) :
    ‖∫ t in t₀..(t₀ + dt), Real.sin (ω * t) • (g t - Lagrange.nodalReconstruct
        (fun k ↦ t₀ + dt * τ k) (fun n ↦ g (t₀ + dt * τ n)) t)‖ ≤
      B / ((M + 1).factorial : ℝ) * dt ^ (M + 2) :=
  norm_intervalIntegral_weight_smul_sub_nodalReconstruct_le hdt hτ_inj hτ_mem (by linarith)
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
    (fun t ↦ Real.abs_sin_le_one (ω * t)) hg hB

end ErrorBounds

/-! ### Nontrivial concrete witnesses -/

section Witnesses

private theorem basis_twoNode_zero :
    Lagrange.basis Finset.univ ![(0 : ℝ), 1] 0 = Polynomial.C 1 - Polynomial.X := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp only [Lagrange.basis, herase, Finset.prod_singleton, Lagrange.basisDivisor,
    Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, inv_neg, inv_one, map_neg, map_one,
    neg_mul, one_mul, neg_sub]

private theorem basis_twoNode_one :
    Lagrange.basis Finset.univ ![(0 : ℝ), 1] 1 = Polynomial.X := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [Lagrange.basis, herase, Finset.prod_singleton, Lagrange.basisDivisor,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, inv_one, map_one, one_mul, map_zero]

private theorem filonEvenPoly_one_sub_X (ω : ℝ) :
    filonEvenPoly ω (Polynomial.C 1 - Polynomial.X) =
      Polynomial.C (1 / ω) - Polynomial.C (1 / ω) * Polynomial.X := by
  rw [sub_eq_add_neg, filonEvenPoly_add,
    show -(Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X by simp,
    filonEvenPoly_C_mul, filonEvenPoly_C, filonEvenPoly_X]
  simp [sub_eq_add_neg]

private theorem filonOddPoly_one_sub_X (ω : ℝ) :
    filonOddPoly ω (Polynomial.C 1 - Polynomial.X) = -Polynomial.C (1 / ω ^ 2) := by
  rw [sub_eq_add_neg, filonOddPoly_add,
    show -(Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X by simp,
    filonOddPoly_C_mul, filonOddPoly_C, filonOddPoly_X]
  simp

/-- Degree-0 cosine witness on `[0, π]` with `ω = 1`: `∫_0^π cos t dt = 0`. -/
theorem integral_one_mul_cos_zero_pi :
    ∫ t in (0 : ℝ)..Real.pi, (1 : ℝ[X]).eval t * Real.cos (1 * t) = 0 := by
  rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, integral_poly_C_mul_cos_eq one_ne_zero]
  simp [Real.sin_pi]

/-- Degree-0 sine witness on `[0, π]` with `ω = 1`: `∫_0^π sin t dt = 2`. -/
theorem integral_one_mul_sin_zero_pi :
    ∫ t in (0 : ℝ)..Real.pi, (1 : ℝ[X]).eval t * Real.sin (1 * t) = 2 := by
  rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, integral_poly_C_mul_sin_eq one_ne_zero]
  simp only [div_one, one_mul, mul_zero, Real.cos_pi, Real.cos_zero]; norm_num

/-- Degree-1 cosine witness on `[0, π]` with `ω = 1`: `∫_0^π t cos t dt = -2`. -/
theorem integral_X_mul_cos_zero_pi :
    ∫ t in (0 : ℝ)..Real.pi, (Polynomial.X : ℝ[X]).eval t * Real.cos (1 * t) = -2 := by
  rw [integral_poly_X_mul_cos_eq one_ne_zero]
  simp only [one_mul, mul_zero, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero]; norm_num

/-- Degree-1 sine witness on `[0, π]` with `ω = 1`: `∫_0^π t sin t dt = π`. -/
theorem integral_X_mul_sin_zero_pi :
    ∫ t in (0 : ℝ)..Real.pi, (Polynomial.X : ℝ[X]).eval t * Real.sin (1 * t) = Real.pi := by
  rw [integral_poly_X_mul_sin_eq one_ne_zero]
  simp only [one_mul, mul_zero, Real.sin_pi, Real.sin_zero, Real.cos_pi, Real.cos_zero]; ring

/-- First 2-node Filon–Lagrange cosine weight on `![0, 1]` for `ω ≠ 0`: `(1 - cos ω) / ω ^ 2`. -/
theorem filonLagrangeCosWeight_twoNode_zero {ω : ℝ} (hω : ω ≠ 0) :
    filonLagrangeCosWeight ![(0 : ℝ), 1] ω 0 0 = (1 - Real.cos ω) / ω ^ 2 := by
  rw [filonLagrangeCosWeight_eq_sub_antideriv _ hω, basis_twoNode_zero]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    filonCosAntideriv_apply, filonEvenPoly_one_sub_X, filonOddPoly_one_sub_X,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; ring

/-- Second 2-node Filon–Lagrange cosine weight on `![0, 1]` for `ω ≠ 0`. -/
theorem filonLagrangeCosWeight_twoNode_one {ω : ℝ} (hω : ω ≠ 0) :
    filonLagrangeCosWeight ![(0 : ℝ), 1] ω 0 1 =
      Real.sin ω / ω + (Real.cos ω - 1) / ω ^ 2 := by
  rw [filonLagrangeCosWeight_eq_sub_antideriv _ hω, basis_twoNode_one]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    filonCosAntideriv_X, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; ring

/-- First 2-node Filon–Lagrange sine weight on `![0, 1]` for `ω ≠ 0`: `1 / ω - sin ω / ω ^ 2`. -/
theorem filonLagrangeSinWeight_twoNode_zero {ω : ℝ} (hω : ω ≠ 0) :
    filonLagrangeSinWeight ![(0 : ℝ), 1] ω 0 0 = 1 / ω - Real.sin ω / ω ^ 2 := by
  rw [filonLagrangeSinWeight_eq_sub_antideriv _ hω, basis_twoNode_zero]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    filonSinAntideriv_apply, filonEvenPoly_one_sub_X, filonOddPoly_one_sub_X,
    Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; ring

/-- Second 2-node Filon–Lagrange sine weight on `![0, 1]` for `ω ≠ 0`. -/
theorem filonLagrangeSinWeight_twoNode_one {ω : ℝ} (hω : ω ≠ 0) :
    filonLagrangeSinWeight ![(0 : ℝ), 1] ω 0 1 = -Real.cos ω / ω + Real.sin ω / ω ^ 2 := by
  rw [filonLagrangeSinWeight_eq_sub_antideriv _ hω, basis_twoNode_one]
  simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    filonSinAntideriv_X, mul_one, mul_zero, Real.sin_zero, Real.cos_zero]; ring

/-- Concrete 2-node Filon–Lagrange cosine weight witness at `ω = π`: `2 / π ^ 2`. -/
theorem filonLagrangeCosWeight_twoNode_pi_zero :
    filonLagrangeCosWeight ![(0 : ℝ), 1] Real.pi 0 0 = 2 / Real.pi ^ 2 := by
  rw [filonLagrangeCosWeight_twoNode_zero Real.pi_ne_zero, Real.cos_pi]; ring

/-- Concrete 2-node Filon–Lagrange sine weight witness at `ω = π`: `1 / π`. -/
theorem filonLagrangeSinWeight_twoNode_pi_zero :
    filonLagrangeSinWeight ![(0 : ℝ), 1] Real.pi 0 0 = 1 / Real.pi := by
  rw [filonLagrangeSinWeight_twoNode_zero Real.pi_ne_zero, Real.sin_pi]; ring

end Witnesses

end Quadrature
