module

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Shifted First-Kind Chebyshev Polynomials on `[0, T]`

This module develops the theory of shifted first-kind Chebyshev polynomials on a compact time
horizon `[0, T]` (`0 < T`), defined via the affine map `s ↦ 2 * s / T - 1` sending `[0, T]` onto
`[-1, 1]`:

1. **Algebraic, boundary, symmetry, and analytic API (`shiftedT`, `shiftedTPoly`)**:
   pointwise evaluation, polynomial composition, degree bounds, low-degree formulas (`i = 0, 1, 2`),
   the three-term recurrence, endpoint values at `0` and `T`, reflection symmetry `T - s`,
   product-to-sum and inverse-cosine identities, continuity, uniform `[-1, 1]` bounds on `[0, T]`,
   and strict growth outside `[0, T]`.
2. **Weighted `L²` orthogonality on `(0, T)` and unweighted non-orthogonality**:
   exact change of variables from `(0, T)` with weight `1 / √(s * (T - s))` to
   `Polynomial.Chebyshev.measureT` on `(-1, 1]`, interval integrability, weighted orthogonality for
   `i ≠ j` and squared norms `π` (`i = 0`) and `π / 2` (`i ≥ 1`), together with the unweighted
   inner-product witness `∫ s in 0..T, shiftedT T 0 s * shiftedT T 2 s = -T / 3 ≠ 0`.
3. **Exact polynomial representation and uniform univariate / bivariate tensor-product density**:
   canonical shifted-Chebyshev basis coordinates on `Polynomial.degreeLE ℝ d`, exact representations
   of univariate polynomials of degree `< m`, monomials `s ^ d`, and bivariate polynomials
   `MvPolynomial (Fin 2) ℝ` in tensor products `shiftedT T i s₁ * shiftedT T j s₂`, quantitative
   separable-kernel polynomial-to-shifted-Chebyshev error transfer bounds, and Weierstrass /
   Stone–Weierstrass uniform approximation on `[0, T]` and `[0, T] × [0, T]`.

## Main definitions

* `PaperLib.Polynomial.Chebyshev.shiftedT`: pointwise evaluation of the `i`-th shifted first-kind
  Chebyshev polynomial on `[0, T]`.
* `PaperLib.Polynomial.Chebyshev.shiftedTPoly`: polynomial form of the `i`-th shifted first-kind
  Chebyshev polynomial on `[0, T]`.
* `PaperLib.Polynomial.Chebyshev.shiftedChebyshevReprCoeff`: canonical coordinates of a polynomial
  in `Polynomial.degreeLE ℝ d` in the shifted first-kind Chebyshev basis.

## Main results

* Algebraic, recurrence, endpoint, symmetry, and analytic bounds:
  `PaperLib.Polynomial.Chebyshev.eval_shiftedTPoly`,
  `PaperLib.Polynomial.Chebyshev.natDegree_shiftedTPoly_le`,
  `PaperLib.Polynomial.Chebyshev.degree_shiftedTPoly_le`,
  `PaperLib.Polynomial.Chebyshev.shiftedTPoly_mem_degreeLE`,
  `PaperLib.Polynomial.Chebyshev.degree_shiftedTPoly_eq`,
  `PaperLib.Polynomial.Chebyshev.natDegree_shiftedTPoly_eq`,
  `PaperLib.Polynomial.Chebyshev.leadingCoeff_shiftedTPoly`,
  `PaperLib.Polynomial.Chebyshev.leadingCoeff_shiftedTPoly_ne_zero`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_zero`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_one`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_two`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_add_two`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_at_zero`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_at_right`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_reflect`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_mul_shiftedT`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_eq_cos_arccos`,
  `PaperLib.Polynomial.Chebyshev.continuous_shiftedT`,
  `PaperLib.Polynomial.Chebyshev.shiftedT_mem_Icc`,
  `PaperLib.Polynomial.Chebyshev.abs_shiftedT_le_one`,
  `PaperLib.Polynomial.Chebyshev.one_lt_shiftedT_of_gt`.
* Weighted orthogonality and unweighted non-orthogonality:
  `PaperLib.Polynomial.Chebyshev.integral_comp_affine_div_sqrt_eq_integral_measureT`,
  `PaperLib.Polynomial.Chebyshev.intervalIntegrable_shiftedT_mul_div_sqrt`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_div_sqrt_zero`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_div_sqrt_of_ne_zero`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_mul_div_sqrt_of_ne`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_zero_sq_div_sqrt`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_sq_div_sqrt_of_ne_zero`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_zero_mul_two`,
  `PaperLib.Polynomial.Chebyshev.integral_shiftedT_zero_mul_two_ne_zero`.
* Exact representation, linear independence, span equality, separable error transfer, and uniform
  density:
  `PaperLib.Polynomial.Chebyshev.comp_invAffine_mem_degreeLE`,
  `PaperLib.Polynomial.Chebyshev.eq_sum_shiftedChebyshevReprCoeff_mul_shiftedTPoly`,
  `PaperLib.Polynomial.Chebyshev.eval_eq_sum_shiftedChebyshevReprCoeff_mul_shiftedT`,
  `PaperLib.Polynomial.Chebyshev.linearIndependent_shiftedTPoly`,
  `PaperLib.Polynomial.Chebyshev.linearIndependent_shiftedTPoly_fin`,
  `PaperLib.Polynomial.Chebyshev.linearIndependent_shiftedT_fin`,
  `PaperLib.Polynomial.Chebyshev.linearIndependent_shiftedT_restrict`,
  `PaperLib.Polynomial.Chebyshev.shiftedChebyshevReprCoeff_eq_of_eq_sum`,
  `PaperLib.Polynomial.Chebyshev.span_shiftedTPoly_eq_degreeLE`,
  `PaperLib.Polynomial.Chebyshev.mem_span_shiftedTPoly_fin_iff`,
  `PaperLib.Polynomial.Chebyshev.mem_span_shiftedT_fin_iff`,
  `PaperLib.Polynomial.Chebyshev.exists_shiftedT_eq_eval_of_degreeLE`,
  `PaperLib.Polynomial.Chebyshev.exists_shiftedT_eq_eval_of_natDegree_lt`,
  `PaperLib.Polynomial.Chebyshev.exists_shiftedT_eq_pow`,
  `PaperLib.Polynomial.Chebyshev.exists_tensor_shiftedT_eq_eval_mvPolynomial`,
  `PaperLib.Polynomial.Chebyshev.exists_shiftedT_approx_of_poly_approx`,
  `PaperLib.Polynomial.Chebyshev.exists_shiftedT_approx_of_poly_approx_natDegree_lt`,
  `PaperLib.Polynomial.Chebyshev.exists_tensor_shiftedT_approx_of_mul_poly_approx`,
  `PaperLib.Polynomial.Chebyshev.exists_tensor_shiftedT_approx_of_sum_mul_poly_approx`,
  `PaperLib.Polynomial.Chebyshev.exists_shiftedT_approx_of_continuousOn`,
  `PaperLib.Polynomial.Chebyshev.exists_tensor_shiftedT_approx_of_continuousOn`,
  `PaperLib.Polynomial.Chebyshev.exists_symm_tensor_shiftedT_approx_of_continuousOn`.

## References

* Lloyd N. Trefethen, *Approximation Theory and Approximation Practice, Extended Edition*,
  Society for Industrial and Applied Mathematics, 2019, DOI `10.1137/1.9781611975949`.
* Mourad E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*,
  Cambridge University Press, 2005, DOI `10.1017/cbo9781107325982`.
* A. H. Bhrawy, A. S. Alofi, *The operational matrix of fractional integration for shifted
  Chebyshev polynomials*, Applied Mathematics Letters, 2013, DOI `10.1016/j.aml.2012.01.027`.
* N. H. Sweilam, A. M. Nagy, Adel A. El-Sayed, *Second kind shifted Chebyshev polynomials for
  solving space fractional order diffusion equation*, Chaos, Solitons and Fractals, 2015,
  DOI `10.1016/j.chaos.2015.01.010`.
-/

public section

open Polynomial.Chebyshev
open scoped Polynomial

namespace PaperLib.Polynomial.Chebyshev

/-! ### Section 1: Shifted First-Kind Chebyshev Polynomials on `[0, T]` -/

section BasicAPI

/-- Pointwise evaluation of the `i`-th shifted first-kind Chebyshev polynomial on `[0, T]`,
defined by `shiftedT T i s = T_i(2 * s / T - 1)`. -/
noncomputable def shiftedT (T : ℝ) (i : ℕ) (s : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ i).eval (2 * s / T - 1)

theorem shiftedT_def (T : ℝ) (i : ℕ) (s : ℝ) :
    shiftedT T i s = (Polynomial.Chebyshev.T ℝ i).eval (2 * s / T - 1) := by
  rfl

/-- Polynomial form of the `i`-th shifted first-kind Chebyshev polynomial on `[0, T]`, obtained by
composing `T ℝ i` with the affine polynomial `(2 / T) * X - 1`. -/
noncomputable def shiftedTPoly (T : ℝ) (i : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ i).comp (Polynomial.C (2 / T) * Polynomial.X - 1)

theorem shiftedTPoly_def (T : ℝ) (i : ℕ) :
    shiftedTPoly T i =
      (Polynomial.Chebyshev.T ℝ i).comp (Polynomial.C (2 / T) * Polynomial.X - 1) := by
  rfl

@[simp, grind =]
theorem eval_shiftedTPoly (T : ℝ) (i : ℕ) (s : ℝ) :
    (shiftedTPoly T i).eval s = shiftedT T i s := by
  rw [shiftedTPoly_def, shiftedT_def, Polynomial.eval_comp]
  congr 1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  ring

private lemma degree_affineShift_le (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).degree ≤ 1 := by
  refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.degree_mul_le _ _).trans ?_
    simpa using add_le_add (Polynomial.degree_C_le (a := a)) (Polynomial.degree_X_le (R := ℝ))
  · exact (Polynomial.degree_C_le (a := b)).trans (by decide)

private lemma natDegree_affineShift_le (a b : ℝ) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 :=
  Polynomial.natDegree_le_of_degree_le (degree_affineShift_le a b)

/-- The polynomial degree of `shiftedTPoly T i` is at most `i`. -/
theorem degree_shiftedTPoly_le (T : ℝ) (i : ℕ) : (shiftedTPoly T i).degree ≤ i := by
  rw [shiftedTPoly_def]
  have haff : (Polynomial.C (2 / T) * Polynomial.X - 1 : ℝ[X]).natDegree ≤ 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg]
    exact natDegree_affineShift_le (2 / T) (-1)
  have hnat :
      ((Polynomial.Chebyshev.T ℝ i).comp (Polynomial.C (2 / T) * Polynomial.X - 1)).natDegree ≤
        i := by
    refine Polynomial.natDegree_comp_le.trans ?_
    exact (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le (degree_T_le i)) haff).trans
      (by omega)
  exact Polynomial.degree_le_of_natDegree_le hnat

/-- The natural degree of `shiftedTPoly T i` is at most `i`. -/
theorem natDegree_shiftedTPoly_le (T : ℝ) (i : ℕ) : (shiftedTPoly T i).natDegree ≤ i :=
  Polynomial.natDegree_le_of_degree_le (degree_shiftedTPoly_le T i)

/-- Whenever `i ≤ d`, `shiftedTPoly T i` belongs to `Polynomial.degreeLE ℝ d`. -/
theorem shiftedTPoly_mem_degreeLE (T : ℝ) {i d : ℕ} (hid : i ≤ d) :
    shiftedTPoly T i ∈ Polynomial.degreeLE ℝ d :=
  Polynomial.mem_degreeLE.mpr ((degree_shiftedTPoly_le T i).trans (by exact_mod_cast hid))

/-- For `T ≠ 0`, `shiftedTPoly T i` has exact polynomial degree `i`. -/
theorem degree_shiftedTPoly_eq {T : ℝ} (hT : T ≠ 0) (i : ℕ) :
    (shiftedTPoly T i).degree = i := by
  have h2T : (2 / T : ℝ) ≠ 0 := div_ne_zero two_ne_zero hT
  have haff_deg : (Polynomial.C (2 / T) * Polynomial.X - 1 : ℝ[X]).degree = 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg, Polynomial.degree_add_C
      (by rw [Polynomial.degree_C_mul_X h2T]; exact zero_lt_one),
      Polynomial.degree_C_mul_X h2T]
  rw [shiftedTPoly_def, Polynomial.degree_comp (by rw [haff_deg]; exact zero_lt_one),
    haff_deg, mul_one, degree_T, Int.natAbs_natCast]

/-- For `T ≠ 0`, `shiftedTPoly T i` has exact natural degree `i`. -/
theorem natDegree_shiftedTPoly_eq {T : ℝ} (hT : T ≠ 0) (i : ℕ) :
    (shiftedTPoly T i).natDegree = i :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_shiftedTPoly_eq hT i)

/-- For `T ≠ 0`, `shiftedTPoly T i` has leading coefficient `(2 : ℝ) ^ (i - 1) * (2 / T) ^ i`. -/
theorem leadingCoeff_shiftedTPoly {T : ℝ} (hT : T ≠ 0) (i : ℕ) :
    (shiftedTPoly T i).leadingCoeff = (2 : ℝ) ^ (i - 1) * (2 / T) ^ i := by
  have h2T : (2 / T : ℝ) ≠ 0 := div_ne_zero two_ne_zero hT
  have haff_nat : (Polynomial.C (2 / T) * Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg, Polynomial.natDegree_add_C,
      Polynomial.natDegree_C_mul_X _ h2T]
  have haff_lead : (Polynomial.C (2 / T) * Polynomial.X - 1 : ℝ[X]).leadingCoeff = 2 / T := by
    rw [sub_eq_add_neg, ← Polynomial.C_1, ← map_neg, add_comm,
      Polynomial.leadingCoeff_add_of_degree_lt
        (lt_of_le_of_lt Polynomial.degree_C_le
          (by rw [Polynomial.degree_C_mul_X h2T]; exact zero_lt_one)),
      Polynomial.leadingCoeff_C_mul_X]
  rw [shiftedTPoly_def, Polynomial.leadingCoeff_comp (by omega), leadingCoeff_T,
    natDegree_T, Int.natAbs_natCast, haff_lead]

/-- For `T ≠ 0`, `shiftedTPoly T i` is nonzero and has nonzero leading coefficient. -/
theorem leadingCoeff_shiftedTPoly_ne_zero {T : ℝ} (hT : T ≠ 0) (i : ℕ) :
    (shiftedTPoly T i).leadingCoeff ≠ 0 := by
  rw [leadingCoeff_shiftedTPoly hT i]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (div_ne_zero two_ne_zero hT))

@[simp, grind =]
theorem shiftedTPoly_zero (T : ℝ) : shiftedTPoly T 0 = 1 := by
  simp [shiftedTPoly_def]

@[simp, grind =]
theorem shiftedTPoly_one (T : ℝ) : shiftedTPoly T 1 = Polynomial.C (2 / T) * Polynomial.X - 1 := by
  simp [shiftedTPoly_def]

/-- Explicit quadratic polynomial formula for `shiftedTPoly T 2`. -/
theorem shiftedTPoly_two (T : ℝ) :
    shiftedTPoly T 2 = 2 * (Polynomial.C (2 / T) * Polynomial.X - 1) ^ 2 - 1 := by
  rw [shiftedTPoly_def, show ((2 : ℕ) : ℤ) = 2 from rfl, T_two]
  simp [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp]

/-- Three-term polynomial recurrence for `shiftedTPoly T`. -/
theorem shiftedTPoly_add_two (T : ℝ) (i : ℕ) :
    shiftedTPoly T (i + 2) =
      2 * (Polynomial.C (2 / T) * Polynomial.X - 1) * shiftedTPoly T (i + 1) -
        shiftedTPoly T i := by
  have hrec :
      Polynomial.Chebyshev.T ℝ ((i + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((i + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (i : ℤ) := by
    simp
  rw [shiftedTPoly_def, shiftedTPoly_def, shiftedTPoly_def, hrec]
  simp [Polynomial.sub_comp, Polynomial.mul_comp]

@[simp, grind =]
theorem shiftedT_zero (T : ℝ) (s : ℝ) : shiftedT T 0 s = 1 := by
  simp [shiftedT_def]

@[simp, grind =]
theorem shiftedT_one (T : ℝ) (s : ℝ) : shiftedT T 1 s = 2 * s / T - 1 := by
  simp [shiftedT_def]

/-- Explicit formula for the second shifted Chebyshev polynomial:
`shiftedT T 2 s = 2 * (2 * s / T - 1) ^ 2 - 1`. -/
theorem shiftedT_two (T : ℝ) (s : ℝ) : shiftedT T 2 s = 2 * (2 * s / T - 1) ^ 2 - 1 := by
  rw [shiftedT_def, show ((2 : ℕ) : ℤ) = 2 from rfl, T_two]
  simp

/-- Three-term recurrence for shifted first-kind Chebyshev polynomials:
`shiftedT T (i + 2) s = 2 * (2 * s / T - 1) * shiftedT T (i + 1) s - shiftedT T i s`. -/
theorem shiftedT_add_two (T : ℝ) (i : ℕ) (s : ℝ) :
    shiftedT T (i + 2) s = 2 * (2 * s / T - 1) * shiftedT T (i + 1) s - shiftedT T i s := by
  have hrec :
      Polynomial.Chebyshev.T ℝ ((i + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((i + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (i : ℤ) := by
    simp
  rw [shiftedT_def, shiftedT_def, shiftedT_def, hrec]
  simp

/-- Evaluation of `shiftedT T i` at the left endpoint `s = 0`: `shiftedT T i 0 = (-1) ^ i`. -/
@[simp, grind =]
theorem shiftedT_at_zero (T : ℝ) (i : ℕ) : shiftedT T i 0 = (-1 : ℝ) ^ i := by
  rw [shiftedT_def, mul_zero, zero_div, zero_sub, T_eval_neg_one, Int.cast_negOnePow_natCast]

/-- Evaluation of `shiftedT T i` at the right endpoint `s = T` (`T ≠ 0`): `shiftedT T i T = 1`. -/
theorem shiftedT_at_right {T : ℝ} (hT : T ≠ 0) (i : ℕ) : shiftedT T i T = 1 := by
  rw [shiftedT_def, mul_div_cancel_right₀ 2 hT, show (2 : ℝ) - 1 = 1 by norm_num, T_eval_one]

/-- Reflection symmetry of `shiftedT T i` across the midpoint `T / 2`:
`shiftedT T i (T - s) = (-1) ^ i * shiftedT T i s` whenever `T ≠ 0`. -/
theorem shiftedT_reflect {T : ℝ} (hT : T ≠ 0) (i : ℕ) (s : ℝ) :
    shiftedT T i (T - s) = (-1 : ℝ) ^ i * shiftedT T i s := by
  have harg : 2 * (T - s) / T - 1 = -(2 * s / T - 1) := by
    field_simp [hT]
    ring
  rw [shiftedT_def, shiftedT_def, harg, T_eval_neg, Int.cast_negOnePow_natCast]

/-- Product-to-sum identity for shifted first-kind Chebyshev polynomials:
`shiftedT T i s * shiftedT T j s = (1 / 2) * (shiftedT T (i + j) s + shiftedT T |i - j| s)`. -/
theorem shiftedT_mul_shiftedT (T : ℝ) (i j : ℕ) (s : ℝ) :
    shiftedT T i s * shiftedT T j s =
      (1 / 2 : ℝ) * (shiftedT T (i + j) s + shiftedT T (Int.natAbs ((i : ℤ) - j)) s) := by
  simpa only [shiftedT_def, Int.natCast_add] using eval_T_mul_eval_T_nat_real i j (2 * s / T - 1)

private lemma two_mul_div_sub_one_mem_Icc {T : ℝ} (hT : 0 < T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    2 * s / T - 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  rcases hs with ⟨hs0, hsT⟩
  constructor
  · have hnonneg : 0 ≤ 2 * s / T := div_nonneg (by linarith) hT.le
    linarith
  · have hle : 2 * s / T ≤ 2 := by
      rw [div_le_iff₀ hT]
      linarith
    linarith

/-- Inverse-cosine representation of `shiftedT T i s` on `[0, T]` (`0 < T`):
`shiftedT T i s = cos (i * arccos (2 * s / T - 1))`. -/
theorem shiftedT_eq_cos_arccos {T : ℝ} (hT : 0 < T) (i : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    shiftedT T i s = Real.cos ((i : ℝ) * Real.arccos (2 * s / T - 1)) := by
  rw [shiftedT_def]
  exact eval_T_eq_cos_arccos i (two_mul_div_sub_one_mem_Icc hT hs)

/-- For every `T : ℝ` and `i : ℕ`, `shiftedT T i` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_shiftedT (T : ℝ) (i : ℕ) : Continuous (shiftedT T i) := by
  have hfun : shiftedT T i = fun s ↦ (shiftedTPoly T i).eval s := by
    ext s
    exact (eval_shiftedTPoly T i s).symm
  rw [hfun]
  exact (shiftedTPoly T i).continuous

/-- On `[0, T]` (`0 < T`), `shiftedT T i s` takes values in `[-1, 1]`. -/
theorem shiftedT_mem_Icc {T : ℝ} (hT : 0 < T) (i : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    shiftedT T i s ∈ Set.Icc (-1) 1 := by
  rw [shiftedT_def]
  exact eval_T_real_mem_Icc i (two_mul_div_sub_one_mem_Icc hT hs)

/-- Uniform sup-norm bound on `[0, T]` (`0 < T`): `|shiftedT T i s| ≤ 1` for all `s ∈ [0, T]`. -/
theorem abs_shiftedT_le_one {T : ℝ} (hT : 0 < T) (i : ℕ) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    |shiftedT T i s| ≤ 1 :=
  abs_le.mpr (Set.mem_Icc.mp (shiftedT_mem_Icc hT i hs))

/-- Sharpness witness outside `[0, T]`: for `0 < T`, `i ≠ 0`, and `s > T`, `shiftedT T i s > 1`,
showing that the domain restriction `s ∈ [0, T]` in `abs_shiftedT_le_one` cannot be dropped. -/
theorem one_lt_shiftedT_of_gt {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : i ≠ 0) {s : ℝ} (hs : T < s) :
    1 < shiftedT T i s := by
  rw [shiftedT_def]
  have hgt : 1 < 2 * s / T - 1 := by
    have hdiv : 2 < 2 * s / T := by
      rw [lt_div_iff₀ hT]
      linarith
    linarith
  exact one_lt_eval_T_real (Nat.cast_ne_zero.mpr hi) hgt

end BasicAPI

/-! ### Section 2: Weighted Orthogonality on `(0, T)` and Unweighted Non-Orthogonality -/

section Orthogonality

open MeasureTheory intervalIntegral

private lemma sqrt_one_sub_affine_sq {T : ℝ} (hT : 0 < T) (s : ℝ) :
    Real.sqrt (1 - (2 / T * s - 1) ^ 2) = 2 / T * Real.sqrt (s * (T - s)) := by
  have hsq : 1 - (2 / T * s - 1) ^ 2 = (2 / T) ^ 2 * (s * (T - s)) := by
    have hTne : T ≠ 0 := hT.ne'
    field_simp [hTne]
    ring
  rw [hsq, Real.sqrt_mul (sq_nonneg (2 / T)), Real.sqrt_sq (by positivity)]

private lemma div_sqrt_eq_two_div_mul_sqrt_inv {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) (s : ℝ) :
    g (2 * s / T - 1) / Real.sqrt (s * (T - s)) =
      (2 / T) * (g (2 / T * s - 1) * Real.sqrt ((1 - (2 / T * s - 1) ^ 2)⁻¹)) := by
  have hc : 2 / T ≠ 0 := div_ne_zero two_ne_zero hT.ne'
  have harg : 2 * s / T - 1 = 2 / T * s - 1 := by ring
  rw [harg, Real.sqrt_inv, sqrt_one_sub_affine_sq hT s, mul_inv, div_eq_mul_inv]
  calc
    g (2 / T * s - 1) * (Real.sqrt (s * (T - s)))⁻¹ =
        ((2 / T) * (2 / T)⁻¹) * (g (2 / T * s - 1) * (Real.sqrt (s * (T - s)))⁻¹) := by
      rw [mul_inv_cancel₀ hc, one_mul]
    _ = (2 / T) * (g (2 / T * s - 1) * ((2 / T)⁻¹ * (Real.sqrt (s * (T - s)))⁻¹)) := by ring

/-- Exact affine change-of-variables identity relating weighted integrals on `[0, T]` (`0 < T`)
with respect to `1 / √(s * (T - s))` to integrals against `Polynomial.Chebyshev.measureT` on
`(-1, 1]`. -/
theorem integral_comp_affine_div_sqrt_eq_integral_measureT {T : ℝ} (hT : 0 < T) (g : ℝ → ℝ) :
    (∫ s in 0..T, g (2 * s / T - 1) / Real.sqrt (s * (T - s))) = ∫ x, g x ∂measureT := by
  have hTne : T ≠ 0 := hT.ne'
  simp_rw [div_sqrt_eq_two_div_mul_sqrt_inv hT g]
  rw [intervalIntegral.integral_const_mul,
    mul_integral_comp_mul_sub (f := fun x ↦ g x * Real.sqrt ((1 - x ^ 2)⁻¹)) (2 / T) 1,
    mul_zero, zero_sub, div_mul_cancel₀ 2 hTne, show (2 : ℝ) - 1 = 1 by norm_num,
    ← integral_measureT]

/-- For every `0 < T` and `i, j : ℕ`, the weighted product
`s ↦ shiftedT T i s * shiftedT T j s / √(s * (T - s))` is interval-integrable on `[0, T]`. -/
theorem intervalIntegrable_shiftedT_mul_div_sqrt {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    IntervalIntegrable
      (fun s ↦ shiftedT T i s * shiftedT T j s / Real.sqrt (s * (T - s))) volume 0 T := by
  let g : ℝ → ℝ := fun x ↦
    (Polynomial.Chebyshev.T ℝ i).eval x * (Polynomial.Chebyshev.T ℝ j).eval x
  have hg_cont : ContinuousOn g (Set.uIcc (-1) 1) :=
    ((Polynomial.Chebyshev.T ℝ i).continuous.mul
      (Polynomial.Chebyshev.T ℝ j).continuous).continuousOn
  have hint_u :
      IntervalIntegrable (fun x ↦ g x * Real.sqrt ((1 - x ^ 2)⁻¹)) volume (-1) 1 :=
    intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hg_cont
  have hint_shift :
      IntervalIntegrable (fun y ↦ g (y - 1) * Real.sqrt ((1 - (y - 1) ^ 2)⁻¹)) volume 0 2 := by
    have h := hint_u.comp_add_right (-1)
    rw [show (-1 : ℝ) - -1 = 0 by norm_num, show (1 : ℝ) - -1 = 2 by norm_num] at h
    exact h.congr fun y _ ↦ by simp [sub_eq_add_neg]
  have hint_scale :
      IntervalIntegrable
        (fun s ↦ g (2 / T * s - 1) * Real.sqrt ((1 - (2 / T * s - 1) ^ 2)⁻¹)) volume 0 T := by
    have h := hint_shift.comp_mul_left (c := 2 / T)
    rw [zero_div, show (2 : ℝ) / (2 / T) = T by field_simp [hT.ne']] at h
    exact h
  refine (hint_scale.const_mul (2 / T)).congr fun s _ ↦ ?_
  simpa only [g, shiftedT_def] using (div_sqrt_eq_two_div_mul_sqrt_inv hT g s).symm

/-- Weighted integral of `shiftedT T 0` on `(0, T)` (`0 < T`):
`∫ s in 0..T, shiftedT T 0 s / √(s * (T - s)) = π`. -/
theorem integral_shiftedT_div_sqrt_zero {T : ℝ} (hT : 0 < T) :
    (∫ s in 0..T, shiftedT T 0 s / Real.sqrt (s * (T - s))) = Real.pi :=
  (integral_comp_affine_div_sqrt_eq_integral_measureT hT
    (fun x ↦ (Polynomial.Chebyshev.T ℝ 0).eval x)).trans integral_eval_T_real_measureT_zero

/-- Weighted integral of `shiftedT T i` on `(0, T)` (`0 < T`) vanishes for every `i ≠ 0`. -/
theorem integral_shiftedT_div_sqrt_of_ne_zero {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : i ≠ 0) :
    (∫ s in 0..T, shiftedT T i s / Real.sqrt (s * (T - s))) = 0 :=
  (integral_comp_affine_div_sqrt_eq_integral_measureT hT
    (fun x ↦ (Polynomial.Chebyshev.T ℝ i).eval x)).trans
      (integral_eval_T_real_measureT_of_ne_zero (Nat.cast_ne_zero.mpr hi))

/-- Weighted `L²` orthogonality of shifted first-kind Chebyshev polynomials on `(0, T)` (`0 < T`):
for `i ≠ j`, `∫ s in 0..T, shiftedT T i s * shiftedT T j s / √(s * (T - s)) = 0`. -/
theorem integral_shiftedT_mul_div_sqrt_of_ne {T : ℝ} (hT : 0 < T) {i j : ℕ} (hij : i ≠ j) :
    (∫ s in 0..T, shiftedT T i s * shiftedT T j s / Real.sqrt (s * (T - s))) = 0 :=
  (integral_comp_affine_div_sqrt_eq_integral_measureT hT
    (fun x ↦ (Polynomial.Chebyshev.T ℝ i).eval x * (Polynomial.Chebyshev.T ℝ j).eval x)).trans
      (integral_eval_T_real_mul_eval_T_real_measureT_of_ne hij)

/-- Weighted squared `L²` norm of `shiftedT T 0` on `(0, T)` (`0 < T`):
`∫ s in 0..T, shiftedT T 0 s ^ 2 / √(s * (T - s)) = π`. -/
theorem integral_shiftedT_zero_sq_div_sqrt {T : ℝ} (hT : 0 < T) :
    (∫ s in 0..T, shiftedT T 0 s ^ 2 / Real.sqrt (s * (T - s))) = Real.pi := by
  simp_rw [sq]
  exact (integral_comp_affine_div_sqrt_eq_integral_measureT hT
    (fun x ↦ (Polynomial.Chebyshev.T ℝ 0).eval x * (Polynomial.Chebyshev.T ℝ 0).eval x)).trans
      integral_eval_T_real_mul_self_measureT_zero

/-- Weighted squared `L²` norm of `shiftedT T i` on `(0, T)` (`0 < T`) for `i ≠ 0`:
`∫ s in 0..T, shiftedT T i s ^ 2 / √(s * (T - s)) = π / 2`. -/
theorem integral_shiftedT_sq_div_sqrt_of_ne_zero {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : i ≠ 0) :
    (∫ s in 0..T, shiftedT T i s ^ 2 / Real.sqrt (s * (T - s))) = Real.pi / 2 := by
  simp_rw [sq]
  exact (integral_comp_affine_div_sqrt_eq_integral_measureT hT
    (fun x ↦ (Polynomial.Chebyshev.T ℝ i).eval x * (Polynomial.Chebyshev.T ℝ i).eval x)).trans
      (integral_T_real_mul_self_measureT_of_ne_zero hi)

/-- Unweighted inner product of `shiftedT T 0` and `shiftedT T 2` on `[0, T]` (`T ≠ 0`):
`∫ s in 0..T, shiftedT T 0 s * shiftedT T 2 s = -T / 3`. -/
theorem integral_shiftedT_zero_mul_two {T : ℝ} (hT : T ≠ 0) :
    (∫ s in 0..T, shiftedT T 0 s * shiftedT T 2 s) = -T / 3 := by
  have hc : 2 / T ≠ 0 := div_ne_zero two_ne_zero hT
  have hfun : (fun s ↦ shiftedT T 0 s * shiftedT T 2 s) =
      fun s ↦ (fun x : ℝ ↦ 2 * x ^ 2 - 1) (2 / T * s - 1) := by
    ext s
    rw [shiftedT_zero, one_mul, shiftedT_two]
    ring
  have hscaled :
      (2 / T) * (∫ s in 0..T, (fun x : ℝ ↦ 2 * x ^ 2 - 1) (2 / T * s - 1)) = -2 / 3 := by
    rw [mul_integral_comp_mul_sub (f := fun x : ℝ ↦ 2 * x ^ 2 - 1) (2 / T) 1,
      mul_zero, zero_sub, div_mul_cancel₀ 2 hT, show (2 : ℝ) - 1 = 1 by norm_num]
    have hint_sq : Continuous (fun x : ℝ ↦ 2 * x ^ 2) := by fun_prop
    have hint_one : Continuous (fun _ : ℝ ↦ (1 : ℝ)) := continuous_const
    rw [intervalIntegral.integral_sub (hint_sq.intervalIntegrable _ _)
        (hint_one.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_one]
    norm_num
  rw [hfun]
  apply mul_left_cancel₀ hc
  rw [hscaled]
  field_simp [hT]

/-- Sharpness witness for the weight `1 / √(s * (T - s))`: for `0 < T`, `shiftedT T 0` and
`shiftedT T 2` are not orthogonal with respect to unweighted Lebesgue measure on `[0, T]`. -/
theorem integral_shiftedT_zero_mul_two_ne_zero {T : ℝ} (hT : 0 < T) :
    (∫ s in 0..T, shiftedT T 0 s * shiftedT T 2 s) ≠ 0 := by
  rw [integral_shiftedT_zero_mul_two hT.ne']
  linarith

end Orthogonality

/-! ### Section 3: Exact Polynomial Representation and Uniform Density on `[0, T]` -/

section RepresentationAndDensity

/-- Composing any `p ∈ Polynomial.degreeLE ℝ d` with the inverse affine map
`(T / 2) * X + T / 2` preserves membership in `Polynomial.degreeLE ℝ d`. -/
theorem comp_invAffine_mem_degreeLE (T : ℝ) {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ d) :
    p.comp (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2)) ∈
      Polynomial.degreeLE ℝ d := by
  rw [Polynomial.mem_degreeLE] at hp ⊢
  by_cases hp0 : p = 0
  · subst hp0
    simp
  · have hnat_p : p.natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hp
    have hnat_aff :
        (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2)).natDegree ≤ 1 :=
      natDegree_affineShift_le (T / 2) (T / 2)
    have hnat_comp :
        (p.comp (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2))).natDegree ≤ d := by
      refine Polynomial.natDegree_comp_le.trans ?_
      exact (Nat.mul_le_mul hnat_p hnat_aff).trans (by omega)
    exact Polynomial.degree_le_of_natDegree_le hnat_comp

/-- The `i`-th coordinate of `p ∈ Polynomial.degreeLE ℝ d` in the shifted first-kind Chebyshev
basis `{shiftedTPoly T 0, …, shiftedTPoly T d}` on `[0, T]`, defined by pulling `p` back along
the inverse affine map `u ↦ (T / 2) * u + T / 2` to `[-1, 1]` and extracting its `i`-th Chebyshev
coordinate `chebyshevReprCoeff`. -/
noncomputable def shiftedChebyshevReprCoeff (T : ℝ) (d : ℕ) (p : Polynomial ℝ)
    (hp : p ∈ Polynomial.degreeLE ℝ d) (i : Fin (d + 1)) : ℝ :=
  chebyshevReprCoeff d (p.comp (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2)))
    (comp_invAffine_mem_degreeLE T hp) i

theorem shiftedChebyshevReprCoeff_def (T : ℝ) (d : ℕ) (p : Polynomial ℝ)
    (hp : p ∈ Polynomial.degreeLE ℝ d) (i : Fin (d + 1)) :
    shiftedChebyshevReprCoeff T d p hp i =
      chebyshevReprCoeff d (p.comp (Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2)))
        (comp_invAffine_mem_degreeLE T hp) i := by
  rfl

/-- Exact polynomial expansion of any `p ∈ Polynomial.degreeLE ℝ d` in the shifted Chebyshev
polynomials `shiftedTPoly T i` (`0 ≤ i ≤ d`) when `T ≠ 0`. -/
theorem eq_sum_shiftedChebyshevReprCoeff_mul_shiftedTPoly {T : ℝ} (hT : T ≠ 0) {d : ℕ}
    {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ d) :
    p = ∑ i : Fin (d + 1),
      Polynomial.C (shiftedChebyshevReprCoeff T d p hp i) * shiftedTPoly T i := by
  let invAff : Polynomial ℝ := Polynomial.C (T / 2) * Polynomial.X + Polynomial.C (T / 2)
  let fwdAff : Polynomial ℝ := Polynomial.C (2 / T) * Polynomial.X - 1
  have hcomp_id : invAff.comp fwdAff = Polynomial.X := by
    dsimp [invAff, fwdAff]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp]
    calc
      Polynomial.C (T / 2) * (Polynomial.C (2 / T) * Polynomial.X - 1) + Polynomial.C (T / 2) =
          (Polynomial.C (T / 2) * Polynomial.C (2 / T)) * Polynomial.X -
            Polynomial.C (T / 2) + Polynomial.C (T / 2) := by ring
      _ = Polynomial.X := by
        have hT2 : T / 2 * (2 / T) = 1 := by field_simp [hT]
        rw [← Polynomial.C_mul, hT2, Polynomial.C_1, one_mul, sub_add_cancel]
  have hq := eq_sum_chebyshevReprCoeff_mul_T (comp_invAffine_mem_degreeLE T hp)
  have hcomp := congr_arg (fun r : Polynomial ℝ ↦ r.comp fwdAff) hq
  rw [Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X] at hcomp
  refine hcomp.trans ?_
  rw [Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← shiftedChebyshevReprCoeff_def, ← shiftedTPoly_def]

/-- Exact pointwise expansion of any `p ∈ Polynomial.degreeLE ℝ d` in `shiftedT T i` (`0 ≤ i ≤ d`)
when `T ≠ 0`. -/
theorem eval_eq_sum_shiftedChebyshevReprCoeff_mul_shiftedT {T : ℝ} (hT : T ≠ 0) {d : ℕ}
    {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ d) (s : ℝ) :
    p.eval s =
      ∑ i : Fin (d + 1), shiftedChebyshevReprCoeff T d p hp i * shiftedT T i s := by
  have h := congr_arg (Polynomial.evalRingHom s)
    (eq_sum_shiftedChebyshevReprCoeff_mul_shiftedTPoly hT hp)
  rw [map_sum] at h
  simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    eval_shiftedTPoly] using h

/-- For `T ≠ 0`, the shifted Chebyshev polynomials `{shiftedTPoly T i | i : ℕ}` are
`ℝ`-linearly independent in `ℝ[X]`. -/
theorem linearIndependent_shiftedTPoly {T : ℝ} (hT : T ≠ 0) :
    LinearIndependent ℝ (shiftedTPoly T) := by
  let S : Polynomial.Sequence ℝ :=
    { elems' := shiftedTPoly T
      degree_eq' := fun i ↦ degree_shiftedTPoly_eq hT i }
  exact S.linearIndependent

/-- For `T ≠ 0` and any `m : ℕ`, the first `m` shifted Chebyshev polynomials
`{shiftedTPoly T i | i : Fin m}` are `ℝ`-linearly independent in `ℝ[X]`. -/
theorem linearIndependent_shiftedTPoly_fin {T : ℝ} (hT : T ≠ 0) (m : ℕ) :
    LinearIndependent ℝ (fun i : Fin m ↦ shiftedTPoly T i) :=
  (linearIndependent_shiftedTPoly hT).comp (Fin.val : Fin m → ℕ) Fin.val_injective

private noncomputable def polyEvalLinearMap : ℝ[X] →ₗ[ℝ] ℝ → ℝ where
  toFun p s := p.eval s
  map_add' _ _ := by ext s; exact Polynomial.eval_add
  map_smul' r p := by ext s; exact Polynomial.eval_smul r p s

/-- For `T ≠ 0` and any `m : ℕ`, the pointwise functions `{shiftedT T i | i : Fin m}` on `ℝ` are
`ℝ`-linearly independent. -/
theorem linearIndependent_shiftedT_fin {T : ℝ} (hT : T ≠ 0) (m : ℕ) :
    LinearIndependent ℝ (fun i : Fin m ↦ shiftedT T i) := by
  have hinj : Function.Injective polyEvalLinearMap := fun p q hpq ↦
    Polynomial.funext fun s ↦ congr_fun hpq s
  have hli := (linearIndependent_shiftedTPoly_fin hT m).map' polyEvalLinearMap
    (LinearMap.ker_eq_bot.mpr hinj)
  convert hli using 1
  ext i s
  change shiftedT T i s = (shiftedTPoly T i).eval s
  exact (eval_shiftedTPoly T i s).symm

/-- For `0 < T` and `m : ℕ`, the restrictions `s ↦ shiftedT T i s` (`i : Fin m`) are
`ℝ`-linearly independent as functions on `Set.Icc 0 T`. -/
theorem linearIndependent_shiftedT_restrict {T : ℝ} (hT : 0 < T) (m : ℕ) :
    LinearIndependent ℝ (fun i : Fin m ↦ fun s : Set.Icc (0 : ℝ) T ↦ shiftedT T i s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let P : ℝ[X] := ∑ j : Fin m, Polynomial.C (c j) * shiftedTPoly T j
  have hP_zero : ∀ s ∈ Set.Icc (0 : ℝ) T, P.eval s = 0 := fun s hs ↦ by
    have hs_eq := congr_fun hc ⟨s, hs⟩
    have hlhs : ((∑ j : Fin m, c j • fun u : Set.Icc (0 : ℝ) T ↦ shiftedT T j u) ⟨s, hs⟩) =
        ∑ j : Fin m, c j * shiftedT T j s := by
      simp [Finset.sum_apply]
    have h0 : (0 : Set.Icc (0 : ℝ) T → ℝ) ⟨s, hs⟩ = 0 := rfl
    rw [hlhs, h0] at hs_eq
    have hev : P.eval s = ∑ j : Fin m, c j * shiftedT T j s := by
      change (Polynomial.evalRingHom s) (∑ j : Fin m, Polynomial.C (c j) * shiftedTPoly T j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, eval_shiftedTPoly]
    exact hev.trans hs_eq
  have hP_poly : P = 0 := by
    by_contra hne
    have hinf : (Set.Icc (0 : ℝ) T).Infinite := Set.Icc_infinite hT
    exact hinf.not_finite
      ((Polynomial.finite_setOfPred_isRoot hne).subset fun s hs ↦ hP_zero s hs)
  have hsum : (∑ j : Fin m, c j • shiftedTPoly T j) = 0 := by
    simpa [P, Polynomial.smul_eq_C_mul] using hP_poly
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_shiftedTPoly_fin hT.ne' m)
  exact hli c hsum i

/-- Uniqueness of coordinates in the shifted Chebyshev basis: if
`p = ∑ i, C (c i) * shiftedTPoly T i` with `T ≠ 0`,
then `shiftedChebyshevReprCoeff T d p hp = c`. -/
theorem shiftedChebyshevReprCoeff_eq_of_eq_sum {T : ℝ} (hT : T ≠ 0) {d : ℕ} {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ d) (c : Fin (d + 1) → ℝ)
    (hsum : p = ∑ i : Fin (d + 1), Polynomial.C (c i) * shiftedTPoly T i) (i : Fin (d + 1)) :
    shiftedChebyshevReprCoeff T d p hp i = c i := by
  have hdiff : (∑ j : Fin (d + 1),
      (shiftedChebyshevReprCoeff T d p hp j - c j) • shiftedTPoly T j) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, Polynomial.smul_eq_C_mul, sub_eq_zero]
    exact (eq_sum_shiftedChebyshevReprCoeff_mul_shiftedTPoly hT hp).symm.trans hsum
  exact sub_eq_zero.mp
    ((Fintype.linearIndependent_iff.mp (linearIndependent_shiftedTPoly_fin hT (d + 1))) _ hdiff i)

/-- Exact span equality: for `T ≠ 0` and any `d : ℕ`, the `ℝ`-linear span of
`{shiftedTPoly T 0, …, shiftedTPoly T d}` equals `Polynomial.degreeLE ℝ d`. -/
theorem span_shiftedTPoly_eq_degreeLE {T : ℝ} (hT : T ≠ 0) (d : ℕ) :
    Submodule.span ℝ (Set.range fun i : Fin (d + 1) ↦ shiftedTPoly T i) =
      Polynomial.degreeLE ℝ d := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro p ⟨i, rfl⟩
    exact shiftedTPoly_mem_degreeLE T (Nat.le_of_lt_succ i.isLt)
  · intro p hp
    rw [eq_sum_shiftedChebyshevReprCoeff_mul_shiftedTPoly hT hp]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Exact span equality for all `m : ℕ` (including `m = 0`): for `T ≠ 0`, `p` lies in the
`ℝ`-linear span of `{shiftedTPoly T i | i : Fin m}` iff `p.degree < m`. -/
theorem mem_span_shiftedTPoly_fin_iff {T : ℝ} (hT : T ≠ 0) (m : ℕ) (p : Polynomial ℝ) :
    p ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ shiftedTPoly T i) ↔
      p.degree < (m : WithBot ℕ) := by
  cases m with
  | zero =>
    simp [Set.range_eq_empty]
  | succ d =>
    rw [span_shiftedTPoly_eq_degreeLE hT d, Polynomial.mem_degreeLE, Nat.cast_succ]
    by_cases hp0 : p = 0
    · subst hp0
      simp
    · rw [Polynomial.degree_eq_natDegree hp0]
      norm_cast
      exact Nat.le_iff_lt_add_one

/-- Exact function-space span characterization for all `m : ℕ` (including `m = 0`): for `T ≠ 0`, a
function `f : ℝ → ℝ` lies in `Submodule.span ℝ (Set.range fun i : Fin m ↦ shiftedT T i)` iff
`f = p.eval` for some `p : ℝ[X]` with `p.degree < m`. -/
theorem mem_span_shiftedT_fin_iff {T : ℝ} (hT : T ≠ 0) (m : ℕ) (f : ℝ → ℝ) :
    f ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ shiftedT T i) ↔
      ∃ p : Polynomial ℝ, p.degree < (m : WithBot ℕ) ∧ f = p.eval := by
  have himg : Set.range (fun i : Fin m ↦ shiftedT T i) =
      polyEvalLinearMap '' Set.range (fun i : Fin m ↦ shiftedTPoly T i) := by
    ext g
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      ext s
      exact eval_shiftedTPoly T i s
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      ext s
      exact (eval_shiftedTPoly T i s).symm
  rw [himg, ← Submodule.map_span, Submodule.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, (mem_span_shiftedTPoly_fin_iff hT m p).mp hp, rfl⟩
  · rintro ⟨p, hdeg, rfl⟩
    exact ⟨p, (mem_span_shiftedTPoly_fin_iff hT m p).mpr hdeg, rfl⟩

/-- Every polynomial `p ∈ Polynomial.degreeLE ℝ ↑(m - 1)` (`1 ≤ m`, `T ≠ 0`) admits an exact global
expansion `p.eval s = ∑ i : Fin m, A i * shiftedT T i s`. -/
theorem exists_shiftedT_eq_eval_of_degreeLE {T : ℝ} (hT : T ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ ↑(m - 1)) :
    ∃ A : Fin m → ℝ, ∀ s : ℝ, p.eval s = ∑ i : Fin m, A i * shiftedT T i s := by
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr hm_eq
  refine ⟨fun i ↦ shiftedChebyshevReprCoeff T (m - 1) p hp (e.symm i), fun s ↦ ?_⟩
  rw [eval_eq_sum_shiftedChebyshevReprCoeff_mul_shiftedT hT hp s]
  symm
  refine (e.sum_comp (fun i : Fin m ↦
    shiftedChebyshevReprCoeff T (m - 1) p hp (e.symm i) * shiftedT T i s)).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [e]

/-- Every polynomial `p : Polynomial ℝ` with `p.natDegree < m` (`T ≠ 0`) admits an exact global
expansion `p.eval s = ∑ i : Fin m, A i * shiftedT T i s`. -/
theorem exists_shiftedT_eq_eval_of_natDegree_lt {T : ℝ} (hT : T ≠ 0) {m : ℕ}
    {p : Polynomial ℝ} (hp : p.natDegree < m) :
    ∃ A : Fin m → ℝ, ∀ s : ℝ, p.eval s = ∑ i : Fin m, A i * shiftedT T i s := by
  have hm : 1 ≤ m := by omega
  have hle : p.natDegree ≤ m - 1 := by omega
  have hp_deg : p ∈ Polynomial.degreeLE ℝ ↑(m - 1) :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hle)
  exact exists_shiftedT_eq_eval_of_degreeLE hT hm hp_deg

/-- Every monomial `s ^ d` with `d < m` (`T ≠ 0`) admits an exact global expansion
`s ^ d = ∑ i : Fin m, A i * shiftedT T i s`. -/
theorem exists_shiftedT_eq_pow {T : ℝ} (hT : T ≠ 0) {m d : ℕ} (hd : d < m) :
    ∃ A : Fin m → ℝ, ∀ s : ℝ, s ^ d = ∑ i : Fin m, A i * shiftedT T i s := by
  have hdeg : ((Polynomial.X : Polynomial ℝ) ^ d).natDegree < m := by
    simpa [Polynomial.natDegree_X_pow] using hd
  obtain ⟨A, hA⟩ := exists_shiftedT_eq_eval_of_natDegree_lt hT hdeg
  exact ⟨A, fun s ↦ by simpa using hA s⟩

/-- Every bivariate polynomial `Q : MvPolynomial (Fin 2) ℝ` admits an exact global expansion in
tensor products `shiftedT T i s₁ * shiftedT T j s₂` whenever `T ≠ 0`, `Q.totalDegree + 1 ≤ m₁`,
and `Q.totalDegree + 1 ≤ m₂`. -/
theorem exists_tensor_shiftedT_eq_eval_mvPolynomial {T : ℝ} (hT : T ≠ 0)
    {Q : MvPolynomial (Fin 2) ℝ} {m₁ m₂ : ℕ} (hm₁ : Q.totalDegree + 1 ≤ m₁)
    (hm₂ : Q.totalDegree + 1 ≤ m₂) :
    ∃ C : Fin m₁ → Fin m₂ → ℝ,
      ∀ s₁ s₂ : ℝ,
        MvPolynomial.eval ![s₁, s₂] Q =
          ∑ i : Fin m₁, ∑ j : Fin m₂, C i j * shiftedT T i s₁ * shiftedT T j s₂ := by
  classical
  have hd0_lt : ∀ d ∈ Q.support, d 0 < m₁ := fun d hd ↦ by
    have htot : ∑ k : Fin 2, d k ≤ Q.totalDegree := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hd
    have hle : d 0 ≤ ∑ k : Fin 2, d k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 0)
    omega
  have hd1_lt : ∀ d ∈ Q.support, d 1 < m₂ := fun d hd ↦ by
    have htot : ∑ k : Fin 2, d k ≤ Q.totalDegree := by
      simpa [Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hd
    have hle : d 1 ≤ ∑ k : Fin 2, d k :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ 1)
    omega
  let B₁ : Q.support → Fin m₁ → ℝ := fun d ↦ (exists_shiftedT_eq_pow hT (hd0_lt d.1 d.2)).choose
  let B₂ : Q.support → Fin m₂ → ℝ := fun d ↦ (exists_shiftedT_eq_pow hT (hd1_lt d.1 d.2)).choose
  have hB₁ : ∀ (d : Q.support) (s₁ : ℝ),
      s₁ ^ (d.1 0) = ∑ i : Fin m₁, B₁ d i * shiftedT T i s₁ :=
    fun d ↦ (exists_shiftedT_eq_pow hT (hd0_lt d.1 d.2)).choose_spec
  have hB₂ : ∀ (d : Q.support) (s₂ : ℝ),
      s₂ ^ (d.1 1) = ∑ j : Fin m₂, B₂ d j * shiftedT T j s₂ :=
    fun d ↦ (exists_shiftedT_eq_pow hT (hd1_lt d.1 d.2)).choose_spec
  refine ⟨fun i j ↦ ∑ d : Q.support, Q.coeff d.1 * B₁ d i * B₂ d j, fun s₁ s₂ ↦ ?_⟩
  have heval : MvPolynomial.eval ![s₁, s₂] Q =
      ∑ d : Q.support, Q.coeff d.1 * (s₁ ^ (d.1 0) * s₂ ^ (d.1 1)) := by
    rw [MvPolynomial.eval_eq, ← Finset.sum_attach Q.support]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    have hprod : (∏ k ∈ d.1.support, (![s₁, s₂] k) ^ (d.1 k)) =
        ∏ k : Fin 2, (![s₁, s₂] k) ^ (d.1 k) := by
      simpa [Finsupp.prod] using
        (Finsupp.prod_fintype d.1 (fun k e ↦ (![s₁, s₂] k) ^ e) (by simp))
    rw [hprod, Fin.prod_univ_two]
    simp
  rw [heval]
  calc
    ∑ d : Q.support, Q.coeff d.1 * (s₁ ^ (d.1 0) * s₂ ^ (d.1 1)) =
        ∑ d : Q.support,
          ∑ i : Fin m₁, ∑ j : Fin m₂,
            (Q.coeff d.1 * B₁ d i * B₂ d j) * shiftedT T i s₁ * shiftedT T j s₂ := by
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hB₁ d s₁, hB₂ d s₂, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = ∑ i : Fin m₁, ∑ d : Q.support, ∑ j : Fin m₂,
          (Q.coeff d.1 * B₁ d i * B₂ d j) * shiftedT T i s₁ * shiftedT T j s₂ :=
      Finset.sum_comm
    _ = ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ d : Q.support,
          (Q.coeff d.1 * B₁ d i * B₂ d j) * shiftedT T i s₁ * shiftedT T j s₂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : Fin m₁, ∑ j : Fin m₂,
          (∑ d : Q.support, Q.coeff d.1 * B₁ d i * B₂ d j) *
            shiftedT T i s₁ * shiftedT T j s₂ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]

/-- Univariate polynomial-to-shifted-Chebyshev error transfer on `[0, T]`: any uniform polynomial
approximation `p ∈ Polynomial.degreeLE ℝ ↑(m - 1)` (`1 ≤ m`, `T ≠ 0`) with error `≤ ε` transfers
with identical error bound `ε` to an `m`-term shifted-Chebyshev expansion. -/
theorem exists_shiftedT_approx_of_poly_approx {T : ℝ} (hT : T ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {f : ℝ → ℝ} {p : Polynomial ℝ} (hp : p ∈ Polynomial.degreeLE ℝ ↑(m - 1)) {ε : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 T, |f s - p.eval s| ≤ ε) :
    ∃ A : Fin m → ℝ, ∀ s ∈ Set.Icc 0 T, |f s - ∑ i : Fin m, A i * shiftedT T i s| ≤ ε := by
  obtain ⟨A, hA⟩ := exists_shiftedT_eq_eval_of_degreeLE hT hm hp
  exact ⟨A, fun s hs ↦ by simpa only [← hA s] using hf s hs⟩

/-- Univariate polynomial-to-shifted-Chebyshev error transfer on `[0, T]` phrased via
`p.natDegree < m` (`T ≠ 0`). -/
theorem exists_shiftedT_approx_of_poly_approx_natDegree_lt {T : ℝ} (hT : T ≠ 0) {m : ℕ}
    {f : ℝ → ℝ} {p : Polynomial ℝ} (hp : p.natDegree < m) {ε : ℝ}
    (hf : ∀ s ∈ Set.Icc 0 T, |f s - p.eval s| ≤ ε) :
    ∃ A : Fin m → ℝ, ∀ s ∈ Set.Icc 0 T, |f s - ∑ i : Fin m, A i * shiftedT T i s| ≤ ε := by
  obtain ⟨A, hA⟩ := exists_shiftedT_eq_eval_of_natDegree_lt hT hp
  exact ⟨A, fun s hs ↦ by simpa only [← hA s] using hf s hs⟩

private lemma abs_mul_sub_mul_le {a b pa pb Ma Mb εa εb : ℝ}
    (ha : |a| ≤ Ma) (hb : |b| ≤ Mb) (hpa : |a - pa| ≤ εa) (hpb : |b - pb| ≤ εb) :
    |a * b - pa * pb| ≤ Ma * εb + Mb * εa + εa * εb := by
  have hMa : 0 ≤ Ma := (abs_nonneg a).trans ha
  have hMb : 0 ≤ Mb := (abs_nonneg b).trans hb
  have hεa : 0 ≤ εa := (abs_nonneg (a - pa)).trans hpa
  have hdecomp : a * b - pa * pb = a * (b - pb) + (a - pa) * b - (a - pa) * (b - pb) := by ring
  rw [hdecomp]
  have htri₁ :
      |a * (b - pb) + (a - pa) * b - (a - pa) * (b - pb)| ≤
        |a * (b - pb) + (a - pa) * b| + |(a - pa) * (b - pb)| :=
    abs_sub _ _
  have htri₂ :
      |a * (b - pb) + (a - pa) * b| ≤ |a * (b - pb)| + |(a - pa) * b| :=
    abs_add_le _ _
  have h1 : |a * (b - pb)| ≤ Ma * εb := by
    rw [abs_mul]
    exact mul_le_mul ha hpb (abs_nonneg _) hMa
  have h2 : |(a - pa) * b| ≤ Mb * εa := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hb hpa (abs_nonneg _) hMb
  have h3 : |(a - pa) * (b - pb)| ≤ εa * εb := by
    rw [abs_mul]
    exact mul_le_mul hpa hpb (abs_nonneg _) hεa
  linarith

/-- Rank-one separable bivariate polynomial-to-shifted-Chebyshev error transfer on
`[0, T] × [0, T]` (`T ≠ 0`, `1 ≤ m₁`, `1 ≤ m₂`): if `|g| ≤ Mg`, `|h| ≤ Mh`, `|g - pg| ≤ εg`,
and `|h - ph| ≤ εh` on `[0, T]` with `pg ∈ degreeLE ℝ ↑(m₁ - 1)` and `ph ∈ degreeLE ℝ ↑(m₂ - 1)`,
then `g s₁ * h s₂` is uniformly approximated on `[0, T] × [0, T]` by an `m₁ × m₂` shifted
Chebyshev tensor expansion within `Mg * εh + Mh * εg + εg * εh`. -/
theorem exists_tensor_shiftedT_approx_of_mul_poly_approx {T : ℝ} (hT : T ≠ 0) {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {g h : ℝ → ℝ} {pg ph : Polynomial ℝ}
    (hpg : pg ∈ Polynomial.degreeLE ℝ ↑(m₁ - 1)) (hph : ph ∈ Polynomial.degreeLE ℝ ↑(m₂ - 1))
    {Mg Mh εg εh : ℝ} (hg_bdd : ∀ s₁ ∈ Set.Icc 0 T, |g s₁| ≤ Mg)
    (hh_bdd : ∀ s₂ ∈ Set.Icc 0 T, |h s₂| ≤ Mh)
    (hg_approx : ∀ s₁ ∈ Set.Icc 0 T, |g s₁ - pg.eval s₁| ≤ εg)
    (hh_approx : ∀ s₂ ∈ Set.Icc 0 T, |h s₂ - ph.eval s₂| ≤ εh) :
    ∃ C : Fin m₁ → Fin m₂ → ℝ,
      ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
        |g s₁ * h s₂ - ∑ i : Fin m₁, ∑ j : Fin m₂, C i j * shiftedT T i s₁ * shiftedT T j s₂| ≤
          Mg * εh + Mh * εg + εg * εh := by
  obtain ⟨Ag, hAg⟩ := exists_shiftedT_eq_eval_of_degreeLE hT hm₁ hpg
  obtain ⟨Ah, hAh⟩ := exists_shiftedT_eq_eval_of_degreeLE hT hm₂ hph
  refine ⟨fun i j ↦ Ag i * Ah j, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hprod :
      pg.eval s₁ * ph.eval s₂ =
        ∑ i : Fin m₁, ∑ j : Fin m₂, (Ag i * Ah j) * shiftedT T i s₁ * shiftedT T j s₂ := by
    rw [hAg s₁, hAh s₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← hprod]
  exact abs_mul_sub_mul_le (hg_bdd s₁ hs₁) (hh_bdd s₂ hs₂) (hg_approx s₁ hs₁) (hh_approx s₂ hs₂)

/-- Finite-rank separable bivariate polynomial-to-shifted-Chebyshev error transfer on
`[0, T] × [0, T]` (`T ≠ 0`, `1 ≤ m₁`, `1 ≤ m₂`): if `K₂ s₁ s₂ = ∑ l : Fin r, g l s₁ * h l s₂`
on `[0, T] × [0, T]` and each factor `(g l, h l)` is bounded by `(Mg, Mh)` and approximated within
`(εg, εh)` by polynomials `(pg l, ph l)` of degrees at most `(m₁ - 1, m₂ - 1)`, then `K₂` is
uniformly approximated on `[0, T] × [0, T]` by an `m₁ × m₂` shifted Chebyshev tensor expansion
within `r * (Mg * εh + Mh * εg + εg * εh)`. -/
theorem exists_tensor_shiftedT_approx_of_sum_mul_poly_approx {T : ℝ} (hT : T ≠ 0) {r m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) {K₂ : ℝ → ℝ → ℝ} {g h : Fin r → ℝ → ℝ}
    (hK₂ : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, K₂ s₁ s₂ = ∑ l : Fin r, g l s₁ * h l s₂)
    {pg ph : Fin r → Polynomial ℝ}
    (hpg : ∀ l : Fin r, pg l ∈ Polynomial.degreeLE ℝ ↑(m₁ - 1))
    (hph : ∀ l : Fin r, ph l ∈ Polynomial.degreeLE ℝ ↑(m₂ - 1))
    {Mg Mh εg εh : ℝ}
    (hg_bdd : ∀ l : Fin r, ∀ s₁ ∈ Set.Icc 0 T, |g l s₁| ≤ Mg)
    (hh_bdd : ∀ l : Fin r, ∀ s₂ ∈ Set.Icc 0 T, |h l s₂| ≤ Mh)
    (hg_approx : ∀ l : Fin r, ∀ s₁ ∈ Set.Icc 0 T, |g l s₁ - (pg l).eval s₁| ≤ εg)
    (hh_approx : ∀ l : Fin r, ∀ s₂ ∈ Set.Icc 0 T, |h l s₂ - (ph l).eval s₂| ≤ εh) :
    ∃ C : Fin m₁ → Fin m₂ → ℝ,
      ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
        |K₂ s₁ s₂ - ∑ i : Fin m₁, ∑ j : Fin m₂, C i j * shiftedT T i s₁ * shiftedT T j s₂| ≤
          (r : ℝ) * (Mg * εh + Mh * εg + εg * εh) := by
  let Ag : Fin r → Fin m₁ → ℝ := fun l ↦
    (exists_shiftedT_eq_eval_of_degreeLE hT hm₁ (hpg l)).choose
  let Ah : Fin r → Fin m₂ → ℝ := fun l ↦
    (exists_shiftedT_eq_eval_of_degreeLE hT hm₂ (hph l)).choose
  have hAg : ∀ (l : Fin r) (s₁ : ℝ), (pg l).eval s₁ = ∑ i : Fin m₁, Ag l i * shiftedT T i s₁ :=
    fun l ↦ (exists_shiftedT_eq_eval_of_degreeLE hT hm₁ (hpg l)).choose_spec
  have hAh : ∀ (l : Fin r) (s₂ : ℝ), (ph l).eval s₂ = ∑ j : Fin m₂, Ah l j * shiftedT T j s₂ :=
    fun l ↦ (exists_shiftedT_eq_eval_of_degreeLE hT hm₂ (hph l)).choose_spec
  refine ⟨fun i j ↦ ∑ l : Fin r, Ag l i * Ah l j, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hsum_poly :
      (∑ l : Fin r, (pg l).eval s₁ * (ph l).eval s₂) =
        ∑ i : Fin m₁, ∑ j : Fin m₂,
          (∑ l : Fin r, Ag l i * Ah l j) * shiftedT T i s₁ * shiftedT T j s₂ := by
    calc
      (∑ l : Fin r, (pg l).eval s₁ * (ph l).eval s₂) =
          ∑ l : Fin r, ∑ i : Fin m₁, ∑ j : Fin m₂,
            (Ag l i * Ah l j) * shiftedT T i s₁ * shiftedT T j s₂ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hAg l s₁, hAh l s₂, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = ∑ i : Fin m₁, ∑ l : Fin r, ∑ j : Fin m₂,
            (Ag l i * Ah l j) * shiftedT T i s₁ * shiftedT T j s₂ := Finset.sum_comm
      _ = ∑ i : Fin m₁, ∑ j : Fin m₂, ∑ l : Fin r,
            (Ag l i * Ah l j) * shiftedT T i s₁ * shiftedT T j s₂ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin m₁, ∑ j : Fin m₂,
            (∑ l : Fin r, Ag l i * Ah l j) * shiftedT T i s₁ * shiftedT T j s₂ := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
  rw [hK₂ s₁ hs₁ s₂ hs₂, ← hsum_poly, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    (∑ l : Fin r, |g l s₁ * h l s₂ - (pg l).eval s₁ * (ph l).eval s₂|) ≤
        ∑ _l : Fin r, (Mg * εh + Mh * εg + εg * εh) := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact abs_mul_sub_mul_le (hg_bdd l s₁ hs₁) (hh_bdd l s₂ hs₂)
        (hg_approx l s₁ hs₁) (hh_approx l s₂ hs₂)
    _ = (r : ℝ) * (Mg * εh + Mh * εg + εg * εh) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform univariate shifted-Chebyshev density on `[0, T]` (`0 < T`): for every continuous
function `f` on `[0, T]` and every `ε > 0`, there exists `M ≥ 1` such that for every truncation
order `m ≥ M`, some `m`-term shifted-Chebyshev expansion uniformly approximates `f` on `[0, T]`
within `ε`. -/
theorem exists_shiftedT_approx_of_continuousOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∃ A : Fin m → ℝ,
      ∀ s ∈ Set.Icc 0 T, |f s - ∑ i : Fin m, A i * shiftedT T i s| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T f hf ε hε
  refine ⟨p.natDegree + 1, Nat.le_add_left 1 _, fun m hm ↦ ?_⟩
  have hdeg : p.natDegree < m := by omega
  obtain ⟨A, hA⟩ := exists_shiftedT_eq_eval_of_natDegree_lt hT.ne' hdeg
  refine ⟨A, fun s hs ↦ ?_⟩
  rw [← hA s, abs_sub_comm]
  exact hp s hs

/-- Uniform bivariate tensor-product shifted-Chebyshev density on `[0, T] × [0, T]` (`0 < T`): for
every kernel `K₂ : ℝ → ℝ → ℝ` whose uncurried map is continuous on `[0, T] × [0, T]` and every
`ε > 0`, there exists `M ≥ 1` such that for all truncation orders `m₁ ≥ M` and `m₂ ≥ M`, some
`m₁ × m₂` tensor-product shifted-Chebyshev expansion uniformly approximates `K₂` on
`[0, T] × [0, T]` within `ε`. -/
theorem exists_tensor_shiftedT_approx_of_continuousOn {T : ℝ} (hT : 0 < T) {K₂ : ℝ → ℝ → ℝ}
    (hK₂ : ContinuousOn K₂.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m₁ ≥ M, ∀ m₂ ≥ M, ∃ C : Fin m₁ → Fin m₂ → ℝ,
      ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
        |K₂ s₁ s₂ - ∑ i : Fin m₁, ∑ j : Fin m₂, C i j * shiftedT T i s₁ * shiftedT T j s₂| < ε := by
  let I : Set ℝ := Set.Icc 0 T
  have _ : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let π₁ : C(I × I, ℝ) := ⟨fun p ↦ (p.1 : ℝ), continuous_subtype_val.comp continuous_fst⟩
  let π₂ : C(I × I, ℝ) := ⟨fun p ↦ (p.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let φ : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] C(I × I, ℝ) := MvPolynomial.aeval ![π₁, π₂]
  let A : Subalgebra ℝ C(I × I, ℝ) := φ.range
  have hsep : A.SeparatesPoints := by
    intro p q hpq
    have hcases : (p.1 : ℝ) ≠ (q.1 : ℝ) ∨ (p.2 : ℝ) ≠ (q.2 : ℝ) := by
      by_contra hnot
      push Not at hnot
      exact hpq (Prod.ext (Subtype.ext hnot.1) (Subtype.ext hnot.2))
    rcases hcases with h1 | h2
    · refine ⟨π₁, ⟨φ (MvPolynomial.X 0), ⟨MvPolynomial.X 0, rfl⟩, ?_⟩, h1⟩
      simp [φ]
    · refine ⟨π₂, ⟨φ (MvPolynomial.X 1), ⟨MvPolynomial.X 1, rfl⟩, ?_⟩, h2⟩
      simp [φ]
  let f : C(I × I, ℝ) :=
    ⟨fun p ↦ K₂ p.1.1 p.2.1,
      hK₂.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val)
        (fun p ↦ ⟨p.1.2, p.2.2⟩)⟩
  obtain ⟨g, hg_norm⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep f ε hε
  obtain ⟨Q, hQ⟩ := g.2
  have hφ_apply : ∀ (p : I × I), (φ Q) p = MvPolynomial.eval ![p.1.1, p.2.1] Q := fun p ↦ by
    let ev : C(I × I, ℝ) →ₐ[ℝ] ℝ :=
      { toFun := fun h ↦ h p
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hhom : ev.comp φ = MvPolynomial.aeval ![p.1.1, p.2.1] := by
      apply MvPolynomial.algHom_ext
      intro k
      fin_cases k
      · simp only [Fin.zero_eta, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, φ]
        rfl
      · simp only [Fin.mk_one, Fin.isValue, AlgHom.comp_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, φ]
        rfl
    exact (AlgHom.congr_fun hhom Q).trans (MvPolynomial.aeval_def ![p.1.1, p.2.1] Q)
  refine ⟨Q.totalDegree + 1, Nat.le_add_left 1 _, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩
  obtain ⟨C, hC⟩ := exists_tensor_shiftedT_eq_eval_mvPolynomial hT.ne' hm₁ hm₂
  refine ⟨C, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hpt : |((g : C(I × I, ℝ)) - f) (⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩)| < ε :=
    (ContinuousMap.norm_lt_iff _ hε).mp hg_norm (⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩)
  have hval : (g : C(I × I, ℝ)) (⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩) = MvPolynomial.eval ![s₁, s₂] Q := by
    rw [← hQ]
    exact hφ_apply (⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩)
  rw [← hC s₁ s₂, ← hval, abs_sub_comm]
  exact hpt

/-- Symmetric bivariate tensor-product shifted-Chebyshev density on `[0, T] × [0, T]` (`0 < T`): if
`K₂` is jointly continuous and symmetric on `[0, T] × [0, T]`, then for every `ε > 0` there exists
`M ≥ 1` such that every truncation order `m ≥ M` admits a symmetric coefficient matrix
`C : Matrix (Fin m) (Fin m) ℝ` (`C.IsSymm`) achieving strict uniform error `< ε` on
`[0, T] × [0, T]`. -/
theorem exists_symm_tensor_shiftedT_approx_of_continuousOn {T : ℝ} (hT : 0 < T) {K₂ : ℝ → ℝ → ℝ}
    (hK₂ : ContinuousOn K₂.uncurry (Set.Icc 0 T ×ˢ Set.Icc 0 T))
    (hK₂_symm : ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T, K₂ s₁ s₂ = K₂ s₂ s₁)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∃ C : Matrix (Fin m) (Fin m) ℝ, C.IsSymm ∧
      ∀ s₁ ∈ Set.Icc 0 T, ∀ s₂ ∈ Set.Icc 0 T,
        |K₂ s₁ s₂ - ∑ i : Fin m, ∑ j : Fin m, C i j * shiftedT T i s₁ * shiftedT T j s₂| < ε := by
  obtain ⟨M, hM, happrox⟩ := exists_tensor_shiftedT_approx_of_continuousOn hT hK₂ hε
  refine ⟨M, hM, fun m hm ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := happrox m hm m hm
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ (C₀ i j + C₀ j i) / 2
  have hCsym : C.IsSymm := by
    ext i j
    simp [C, add_comm]
  refine ⟨C, hCsym, fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  have hswap :
      (∑ i : Fin m, ∑ j : Fin m, C₀ j i * shiftedT T i s₁ * shiftedT T j s₂) =
        ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₂ * shiftedT T j s₁ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum :
      (∑ i : Fin m, ∑ j : Fin m, C i j * shiftedT T i s₁ * shiftedT T j s₂) =
        ((∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₁ * shiftedT T j s₂) +
          ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₂ * shiftedT T j s₁) / 2 := by
    rw [← hswap, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [C, Matrix.of_apply]
    ring
  rw [hsum, show K₂ s₁ s₂ - ((∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₁ *
      shiftedT T j s₂) + ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₂ *
      shiftedT T j s₁) / 2 =
      ((K₂ s₁ s₂ - ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₁ * shiftedT T j s₂) +
        (K₂ s₂ s₁ - ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₂ * shiftedT T j s₁)) / 2
      by rw [hK₂_symm s₁ hs₁ s₂ hs₂]; ring,
    abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h1 := hC₀ s₁ hs₁ s₂ hs₂
  have h2 := hC₀ s₂ hs₂ s₁ hs₁
  linarith [abs_add_le
    (K₂ s₁ s₂ - ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₁ * shiftedT T j s₂)
    (K₂ s₂ s₁ - ∑ i : Fin m, ∑ j : Fin m, C₀ i j * shiftedT T i s₂ * shiftedT T j s₁)]

end RepresentationAndDensity

end PaperLib.Polynomial.Chebyshev
