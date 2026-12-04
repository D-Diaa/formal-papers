/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Regularized Gauss–Newton Least-Squares Theory

Finite-dimensional theory of the Tikhonov-regularized (Levenberg–Marquardt) Gauss–Newton update
for nonlinear least-squares problems over arbitrary finite index sets `m` and `n`:

1. **Damped linearized objective and dual step**: `PaperLib.Optimization.dampedLeastSquaresObj`
   (`‖J x + b‖₂² + η ‖x‖₂²`) and `PaperLib.Optimization.gaussNewtonStep` (`-Jᵀ (J Jᵀ + η I)⁻¹ b`),
   with positive definiteness of both `Jᵀ J + η I` and `J Jᵀ + η I` for `η > 0`, the
   push-through equivalence `-(Jᵀ J + η I)⁻¹ Jᵀ b = -Jᵀ (J Jᵀ + η I)⁻¹ b`, strict convexity,
   unique global minimality, and the uniform step-excursion bound `‖x⋆‖₂ ≤ ‖b‖₂ / (2 √η)`.
2. **Second-order nonlinear residual estimate**: exact linearized residual identity
   `b + J x⋆ = η (J Jᵀ + η I)⁻¹ b`, first-order Taylor remainder bound `(β / 2) ‖s‖₂²` for
   maps differentiable along `[θ, θ + s]` with `β`-Lipschitz Fréchet derivative on `[θ, θ + s]`,
   and the combined nonlinear tracking residual bound.
3. **Full-row-rank undamped limit (`η → 0⁺`)**: dimension inequality `|m| ≤ |n|`, convergence
   `gaussNewtonStep J b η → -J.pinv *ᵥ b` as `η → 0⁺`, exact linearized residual cancellation
   `b + J *ᵥ (-J.pinv *ᵥ b) = 0`, and minimum-norm optimality among all solutions of
   `b + J y = 0`.

## Main definitions

* `PaperLib.Optimization.dampedLeastSquaresObj`: damped Gauss–Newton quadratic objective
  `‖J x + b‖₂² + η ‖x‖₂²`.
* `PaperLib.Optimization.gaussNewtonStep`: dual regularized Gauss–Newton step
  `-Jᵀ (J Jᵀ + η I)⁻¹ b`.

## Main results

* `PaperLib.Optimization.posDef_transpose_mul_add_smul_one`,
  `PaperLib.Optimization.posDef_mul_transpose_add_smul_one`,
  `PaperLib.Optimization.inv_transpose_mul_add_smul_one_mul_transpose`,
  `PaperLib.Optimization.gaussNewtonStep_eq_primal`,
  `PaperLib.Optimization.normalEq_mulVec_gaussNewtonStep`.
* `PaperLib.Optimization.dampedLeastSquaresObj_sub_eq`,
  `PaperLib.Optimization.dampedLeastSquaresObj_convex_comb_sub_eq`,
  `PaperLib.Optimization.strictConvexOn_dampedLeastSquaresObj`,
  `PaperLib.Optimization.isMinOn_dampedLeastSquaresObj_iff`,
  `PaperLib.Optimization.existsUnique_isMinOn_dampedLeastSquaresObj`,
  `PaperLib.Optimization.norm_gaussNewtonStep_le`.
* `PaperLib.Optimization.add_mulVec_gaussNewtonStep`,
  `PaperLib.Optimization.norm_sub_fderiv_le_of_lipschitzOn_segment`,
  `PaperLib.Optimization.norm_nonlinear_gaussNewton_le`,
  `PaperLib.Optimization.norm_nonlinear_gaussNewton_le_div`.
* `PaperLib.Optimization.card_le_of_rank_eq_card`,
  `PaperLib.Optimization.posDef_mul_transpose_of_rank_eq_card`,
  `PaperLib.Optimization.pinv_eq_transpose_mul_inv_of_rank_eq_card`,
  `PaperLib.Optimization.tendsto_gaussNewtonStep_nhdsWithin_zero`,
  `PaperLib.Optimization.add_mulVec_neg_pinv_mulVec_eq_zero`,
  `PaperLib.Optimization.tendsto_add_mulVec_gaussNewtonStep_nhdsWithin_zero`,
  `PaperLib.Optimization.norm_neg_pinv_mulVec_le_of_add_mulVec_eq_zero`.

## References

* K. Levenberg, *A method for the solution of certain non-linear problems in least squares*,
  Quart. Appl. Math. **2** (1944), 164–168, `doi:10.1090/qam/10666`.
* D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear parameters*,
  J. Soc. Indust. Appl. Math. **11** (1963), 431–441, `doi:10.1137/0111030`.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  `doi:10.1137/1.9781611971484`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set WithLp
open scoped BigOperators InnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### 1. Damped linearized subproblem and normal equations -/

section SubproblemDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Damped Gauss–Newton (Levenberg–Marquardt) quadratic objective `‖J x + b‖₂² + η ‖x‖₂²`. -/
@[expose]
def dampedLeastSquaresObj (J : Matrix m n ℝ) (b : m → ℝ) (η : ℝ) (x : n → ℝ) : ℝ :=
  ∑ i : m, ((J *ᵥ x + b) i) ^ 2 + η * ∑ j : n, (x j) ^ 2

/-- Entrywise evaluation of `PaperLib.Optimization.dampedLeastSquaresObj`. -/
@[grind =]
theorem dampedLeastSquaresObj_apply (J : Matrix m n ℝ) (b : m → ℝ) (η : ℝ) (x : n → ℝ) :
    dampedLeastSquaresObj J b η x =
      ∑ i : m, ((J *ᵥ x + b) i) ^ 2 + η * ∑ j : n, (x j) ^ 2 := rfl

/-- Expression of `PaperLib.Optimization.dampedLeastSquaresObj` in terms of Euclidean `ℓ²` norms. -/
theorem dampedLeastSquaresObj_eq_norm_sq (J : Matrix m n ℝ) (b : m → ℝ) (η : ℝ) (x : n → ℝ) :
    dampedLeastSquaresObj J b η x =
      ‖WithLp.toLp 2 (J *ᵥ x + b)‖ ^ 2 + η * ‖WithLp.toLp 2 x‖ ^ 2 := by
  simp only [dampedLeastSquaresObj_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `PaperLib.Optimization.dampedLeastSquaresObj` whenever `0 ≤ η`. -/
theorem dampedLeastSquaresObj_nonneg (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 ≤ η)
    (x : n → ℝ) : 0 ≤ dampedLeastSquaresObj J b η x := by
  rw [dampedLeastSquaresObj_apply]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (mul_nonneg hη (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Regularized Gauss–Newton step in dual (row-space) form `-Jᵀ (J Jᵀ + η I)⁻¹ b`. -/
@[expose]
def gaussNewtonStep [DecidableEq m] (J : Matrix m n ℝ) (b : m → ℝ) (η : ℝ) : n → ℝ :=
  -((Jᵀ * (J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹) *ᵥ b)

/-- Definitional unfolding of `PaperLib.Optimization.gaussNewtonStep`. -/
theorem gaussNewtonStep_def [DecidableEq m] (J : Matrix m n ℝ) (b : m → ℝ) (η : ℝ) :
    gaussNewtonStep J b η = -((Jᵀ * (J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹) *ᵥ b) := rfl

/-- The regularized Gauss–Newton step vanishes when `b = 0`. -/
@[simp, grind =]
theorem gaussNewtonStep_zero_rhs [DecidableEq m] (J : Matrix m n ℝ) (η : ℝ) :
    gaussNewtonStep J (0 : m → ℝ) η = 0 := by
  simp [gaussNewtonStep_def]

/-- The regularized Gauss–Newton step vanishes when `J = 0`. -/
@[simp, grind =]
theorem gaussNewtonStep_zero_matrix [DecidableEq m] (b : m → ℝ) (η : ℝ) :
    gaussNewtonStep (0 : Matrix m n ℝ) b η = 0 := by
  simp [gaussNewtonStep_def]

end SubproblemDefs

section PushThroughAndOptimality

/-- For `η > 0`, the primal regularized Gram matrix `Jᵀ * J + η • 1` is positive definite. -/
theorem posDef_transpose_mul_add_smul_one {m n : Type*} [Fintype m] [DecidableEq n]
    (J : Matrix m n ℝ) {η : ℝ} (hη : 0 < η) :
    (Jᵀ * J + η • (1 : Matrix n n ℝ)).PosDef := by
  classical
  rw [add_comm]
  refine ((PosDef.one (n := n) (R := ℝ)).smul hη).add_posSemidef ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self J

/-- For `η > 0`, the dual regularized Gram matrix `J * Jᵀ + η • 1` is positive definite. -/
theorem posDef_mul_transpose_add_smul_one {m n : Type*} [Fintype n] [DecidableEq m]
    (J : Matrix m n ℝ) {η : ℝ} (hη : 0 < η) :
    (J * Jᵀ + η • (1 : Matrix m m ℝ)).PosDef := by
  classical
  rw [add_comm]
  refine ((PosDef.one (n := m) (R := ℝ)).smul hη).add_posSemidef ?_
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose J

/-- Push-through matrix identity `(Jᵀ * J + η • 1)⁻¹ * Jᵀ = Jᵀ * (J * Jᵀ + η • 1)⁻¹`
for `η > 0`. -/
theorem inv_transpose_mul_add_smul_one_mul_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (J : Matrix m n ℝ) {η : ℝ} (hη : 0 < η) :
    (Jᵀ * J + η • (1 : Matrix n n ℝ))⁻¹ * Jᵀ =
      Jᵀ * (J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ := by
  set P : Matrix n n ℝ := Jᵀ * J + η • (1 : Matrix n n ℝ)
  set Q : Matrix m m ℝ := J * Jᵀ + η • (1 : Matrix m m ℝ)
  have hP : IsUnit P.det :=
    (isUnit_iff_isUnit_det P).mp (posDef_transpose_mul_add_smul_one J hη).isUnit
  have hQ : IsUnit Q.det :=
    (isUnit_iff_isUnit_det Q).mp (posDef_mul_transpose_add_smul_one J hη).isUnit
  have hcomm : P * Jᵀ = Jᵀ * Q := by
    simp only [P, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  calc P⁻¹ * Jᵀ
      = P⁻¹ * (Jᵀ * (Q * Q⁻¹)) := by rw [Matrix.mul_nonsing_inv Q hQ, Matrix.mul_one]
    _ = P⁻¹ * (Jᵀ * Q * Q⁻¹) := by rw [Matrix.mul_assoc Jᵀ Q Q⁻¹]
    _ = P⁻¹ * (P * Jᵀ * Q⁻¹) := by rw [← hcomm]
    _ = (P⁻¹ * P) * Jᵀ * Q⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Jᵀ * Q⁻¹ := by rw [Matrix.nonsing_inv_mul P hP, Matrix.one_mul]

/-- Equivalence between the dual regularized Gauss–Newton step `-Jᵀ (J Jᵀ + η I)⁻¹ b` and the
primal normal-equation solution `-(Jᵀ J + η I)⁻¹ Jᵀ b` for `η > 0`. -/
theorem gaussNewtonStep_eq_primal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) :
    gaussNewtonStep J b η =
      -((Jᵀ * J + η • (1 : Matrix n n ℝ))⁻¹ *ᵥ (Jᵀ *ᵥ b)) := by
  rw [gaussNewtonStep_def, ← inv_transpose_mul_add_smul_one_mul_transpose J hη, mulVec_mulVec]

/-- Normal equation `(Jᵀ * J + η • 1) *ᵥ gaussNewtonStep J b η = -(Jᵀ *ᵥ b)` for `η > 0`. -/
theorem normalEq_mulVec_gaussNewtonStep {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) :
    (Jᵀ * J + η • (1 : Matrix n n ℝ)) *ᵥ gaussNewtonStep J b η = -(Jᵀ *ᵥ b) := by
  have hP : IsUnit (Jᵀ * J + η • (1 : Matrix n n ℝ)).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_transpose_mul_add_smul_one J hη).isUnit
  rw [gaussNewtonStep_eq_primal J b hη, mulVec_neg, mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hP, one_mulVec]

/-- Exact quadratic expansion of `PaperLib.Optimization.dampedLeastSquaresObj` around
`x⋆ = gaussNewtonStep J b η` for `η > 0`. -/
theorem dampedLeastSquaresObj_sub_eq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) (x : n → ℝ) :
    dampedLeastSquaresObj J b η x - dampedLeastSquaresObj J b η (gaussNewtonStep J b η) =
      ∑ i : m, (J *ᵥ (x - gaussNewtonStep J b η)) i ^ 2 +
        η * ∑ j : n, (x - gaussNewtonStep J b η) j ^ 2 := by
  classical
  set xStar : n → ℝ := gaussNewtonStep J b η
  set d : n → ℝ := x - xStar
  have hx : x = xStar + d := by ext j; simp [d]
  have hJ : J *ᵥ x + b = (J *ᵥ xStar + b) + J *ᵥ d := by
    ext i; simp only [hx, mulVec_add, Pi.add_apply]; ring
  have hnorm : ((Jᵀ * J + η • (1 : Matrix n n ℝ)) *ᵥ xStar + Jᵀ *ᵥ b) ⬝ᵥ d = 0 := by
    rw [normalEq_mulVec_gaussNewtonStep J b hη, neg_add_cancel, zero_dotProduct]
  have hcross : ∑ i : m, (J *ᵥ xStar + b) i * (J *ᵥ d) i + η * ∑ j : n, xStar j * d j = 0 := by
    have h1 : ∑ i : m, (J *ᵥ xStar + b) i * (J *ᵥ d) i =
        ((Jᵀ * J) *ᵥ xStar + Jᵀ *ᵥ b) ⬝ᵥ d := by
      change (J *ᵥ xStar + b) ⬝ᵥ (J *ᵥ d) = _
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_add, mulVec_mulVec]
    have h2 : η * ∑ j : n, xStar j * d j = ((η • (1 : Matrix n n ℝ)) *ᵥ xStar) ⬝ᵥ d := by
      rw [smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
      rfl
    rw [h1, h2, ← add_dotProduct]
    simpa only [add_mulVec, add_right_comm] using hnorm
  rw [dampedLeastSquaresObj_apply, dampedLeastSquaresObj_apply, hJ]
  have hsum1 : ∑ i : m, ((J *ᵥ xStar + b) + J *ᵥ d) i ^ 2 -
      ∑ i : m, (J *ᵥ xStar + b) i ^ 2 =
      ∑ i : m, (J *ᵥ d) i ^ 2 + 2 * ∑ i : m, (J *ᵥ xStar + b) i * (J *ᵥ d) i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have hsum2 : η * ∑ j : n, (xStar j + d j) ^ 2 - η * ∑ j : n, xStar j ^ 2 =
      η * ∑ j : n, d j ^ 2 + 2 * (η * ∑ j : n, xStar j * d j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hxh : ∀ j, x j = xStar j + d j := fun j ↦ by simp [d]
  simp_rw [hxh]
  linarith

/-- Quantitative affine-combination quadratic identity for
`PaperLib.Optimization.dampedLeastSquaresObj`: for any `a + c = 1` and `η : ℝ`,
`a * Φ(x) + c * Φ(y) - Φ(a x + c y) = a * c * (‖J(x - y)‖₂² + η ‖x - y‖₂²)`. -/
theorem dampedLeastSquaresObj_convex_comb_sub_eq {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (b : m → ℝ) (η : ℝ) (x y : n → ℝ) {a c : ℝ} (hac : a + c = 1) :
    a * dampedLeastSquaresObj J b η x + c * dampedLeastSquaresObj J b η y -
        dampedLeastSquaresObj J b η (a • x + c • y) =
      a * c * (∑ i : m, (J *ᵥ (x - y)) i ^ 2 + η * ∑ j : n, (x j - y j) ^ 2) := by
  have hcomb : ∀ i : m, (J *ᵥ (a • x + c • y) + b) i =
      a * (J *ᵥ x + b) i + c * (J *ᵥ y + b) i := fun i ↦ by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * (J *ᵥ x) i + c * (J *ᵥ y) i + b i
        = a * (J *ᵥ x) i + c * (J *ᵥ y) i + (a + c) * b i := by rw [hac, one_mul]
      _ = a * ((J *ᵥ x) i + b i) + c * ((J *ᵥ y) i + b i) := by ring
  have hsq1 : a * ∑ i : m, ((J *ᵥ x + b) i) ^ 2 +
      c * ∑ i : m, ((J *ᵥ y + b) i) ^ 2 -
      ∑ i : m, ((J *ᵥ (a • x + c • y) + b) i) ^ 2 =
      a * c * ∑ i : m, (J *ᵥ (x - y)) i ^ 2 := by
    simp_rw [hcomb, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : (J *ᵥ (x - y)) i = (J *ᵥ x) i - (J *ᵥ y) i := by
      rw [mulVec_sub, Pi.sub_apply]
    rw [hsub]
    have ha' : a - a ^ 2 = a * c := by
      calc a - a ^ 2 = a * (a + c) - a ^ 2 := by rw [hac, mul_one]
        _ = a * c := by ring
    have hc' : c - c ^ 2 = a * c := by
      calc c - c ^ 2 = c * (a + c) - c ^ 2 := by rw [hac, mul_one]
        _ = a * c := by ring
    calc a * ((J *ᵥ x) i + b i) ^ 2 + c * ((J *ᵥ y) i + b i) ^ 2 -
          (a * ((J *ᵥ x) i + b i) + c * ((J *ᵥ y) i + b i)) ^ 2
        = (a - a ^ 2) * ((J *ᵥ x) i + b i) ^ 2 +
          (c - c ^ 2) * ((J *ᵥ y) i + b i) ^ 2 -
          2 * a * c * ((J *ᵥ x) i + b i) * ((J *ᵥ y) i + b i) := by ring
      _ = a * c * (((J *ᵥ x) i - (J *ᵥ y) i) ^ 2) := by
          rw [ha', hc']; ring
  have hsq2 : a * (η * ∑ j : n, (x j) ^ 2) + c * (η * ∑ j : n, (y j) ^ 2) -
      η * ∑ j : n, ((a • x + c • y) j) ^ 2 =
      a * c * (η * ∑ j : n, (x j - y j) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (a • x + c • y) j = a * x j + c * y j := rfl
    rw [hj]
    have ha' : a - a ^ 2 = a * c := by
      calc a - a ^ 2 = a * (a + c) - a ^ 2 := by rw [hac, mul_one]
        _ = a * c := by ring
    have hc' : c - c ^ 2 = a * c := by
      calc c - c ^ 2 = c * (a + c) - c ^ 2 := by rw [hac, mul_one]
        _ = a * c := by ring
    calc a * (η * x j ^ 2) + c * (η * y j ^ 2) - η * (a * x j + c * y j) ^ 2
        = η * ((a - a ^ 2) * x j ^ 2 + (c - c ^ 2) * y j ^ 2 - 2 * a * c * x j * y j) := by ring
      _ = a * c * (η * (x j - y j) ^ 2) := by rw [ha', hc']; ring
  simp only [dampedLeastSquaresObj_apply]
  linarith [hsq1, hsq2]

/-- Strict convexity of `x ↦ dampedLeastSquaresObj J b η x` on `EuclideanSpace ℝ n` for `η > 0`. -/
theorem strictConvexOn_dampedLeastSquaresObj {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) :
    StrictConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ n ↦ dampedLeastSquaresObj J b η x) := by
  classical
  refine ⟨convex_univ, fun x _ y _ hxy a c ha hc hac ↦ ?_⟩
  have hne : ∃ j : n, x j ≠ y j := by
    by_contra! h
    exact hxy (PiLp.ext h)
  obtain ⟨j₀, hj₀⟩ := hne
  have hj₀_pos : 0 < (x j₀ - y j₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)
  have hsum2_pos : 0 < ∑ j : n, (x j - y j) ^ 2 :=
    Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, hj₀_pos⟩
  have hsum1_nn : 0 ≤ ∑ i : m, (J *ᵥ (x.ofLp - y.ofLp)) i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid := dampedLeastSquaresObj_convex_comb_sub_eq J b η x.ofLp y.ofLp hac
  have hac_lp : (a • x + c • y).ofLp = a • x.ofLp + c • y.ofLp := rfl
  have hdiff_pos : 0 < a * dampedLeastSquaresObj J b η x + c * dampedLeastSquaresObj J b η y -
      dampedLeastSquaresObj J b η (a • x + c • y) := by
    rw [hid]
    have hinner_pos : 0 < ∑ i : m, (J *ᵥ (x.ofLp - y.ofLp)) i ^ 2 +
        η * ∑ j : n, (x.ofLp j - y.ofLp j) ^ 2 :=
      add_pos_of_nonneg_of_pos hsum1_nn (mul_pos hη hsum2_pos)
    exact mul_pos (mul_pos ha hc) hinner_pos
  by_contra! hle
  rw [smul_eq_mul, smul_eq_mul, hac_lp] at hle
  linarith

/-- Global minimizer characterization on `EuclideanSpace ℝ n` for `η > 0`: `x` minimizes
`dampedLeastSquaresObj J b η` globally iff `x = WithLp.toLp 2 (gaussNewtonStep J b η)`. -/
theorem isMinOn_dampedLeastSquaresObj_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) (x : EuclideanSpace ℝ n) :
    IsMinOn (fun y : EuclideanSpace ℝ n ↦ dampedLeastSquaresObj J b η y) Set.univ x ↔
      x = WithLp.toLp 2 (gaussNewtonStep J b η) := by
  classical
  set xStar : EuclideanSpace ℝ n := WithLp.toLp 2 (gaussNewtonStep J b η)
  have hxStar_min : IsMinOn (fun y : EuclideanSpace ℝ n ↦ dampedLeastSquaresObj J b η y)
      Set.univ xStar := by
    intro y _
    have hsub := dampedLeastSquaresObj_sub_eq J b hη y.ofLp
    have h0 : 0 ≤ ∑ i : m, (J *ᵥ (y.ofLp - gaussNewtonStep J b η)) i ^ 2 +
        η * ∑ j : n, (y.ofLp - gaussNewtonStep J b η) j ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg hη.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    exact sub_nonneg.mp (hsub ▸ h0)
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ hxStar_min⟩
  have hle : dampedLeastSquaresObj J b η x ≤ dampedLeastSquaresObj J b η xStar :=
    hx (Set.mem_univ xStar)
  have hsub := dampedLeastSquaresObj_sub_eq J b hη x.ofLp
  have hsum1 : 0 ≤ ∑ i : m, (J *ᵥ (x.ofLp - gaussNewtonStep J b η)) i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum2 : ∑ j : n, (x.ofLp - gaussNewtonStep J b η) j ^ 2 = 0 := by
    have hle0 : η * ∑ j : n, (x.ofLp - gaussNewtonStep J b η) j ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hη)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum2
  exact PiLp.ext fun j ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum2 j (Finset.mem_univ j)))

/-- Existence and uniqueness of the global minimizer of
`PaperLib.Optimization.dampedLeastSquaresObj` for `η > 0`. -/
theorem existsUnique_isMinOn_dampedLeastSquaresObj {m n : Type*} [Fintype m] [Fintype n]
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) :
    ∃! x : EuclideanSpace ℝ n,
      IsMinOn (fun y : EuclideanSpace ℝ n ↦ dampedLeastSquaresObj J b η y) Set.univ x := by
  classical
  exact ⟨WithLp.toLp 2 (gaussNewtonStep J b η),
    (isMinOn_dampedLeastSquaresObj_iff J b hη _).mpr rfl,
    fun x hx ↦ (isMinOn_dampedLeastSquaresObj_iff J b hη x).mp hx⟩

/-- Uniform step-excursion bound `‖gaussNewtonStep J b η‖₂ ≤ ‖b‖₂ / (2 * √η)` for `η > 0`. -/
theorem norm_gaussNewtonStep_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) :
    ‖WithLp.toLp 2 (gaussNewtonStep J b η)‖ ≤ ‖WithLp.toLp 2 b‖ / (2 * Real.sqrt η) := by
  classical
  set xStar : n → ℝ := gaussNewtonStep J b η
  set u : ℝ := ‖WithLp.toLp 2 (J *ᵥ xStar)‖
  set v : ℝ := ‖WithLp.toLp 2 xStar‖
  set r : ℝ := ‖WithLp.toLp 2 b‖
  have hu_nonneg : 0 ≤ u := norm_nonneg _
  have hquad : u ^ 2 + η * v ^ 2 = -⟪WithLp.toLp 2 (J *ᵥ xStar), WithLp.toLp 2 b⟫_ℝ := by
    have hdot : xStar ⬝ᵥ ((Jᵀ * J + η • (1 : Matrix n n ℝ)) *ᵥ xStar) =
        xStar ⬝ᵥ (-(Jᵀ *ᵥ b)) :=
      congrArg (dotProduct xStar) (normalEq_mulVec_gaussNewtonStep J b hη)
    have hlhs : xStar ⬝ᵥ ((Jᵀ * J + η • (1 : Matrix n n ℝ)) *ᵥ xStar) = u ^ 2 + η * v ^ 2 := by
      have hu2 : u ^ 2 = (J *ᵥ xStar) ⬝ᵥ (J *ᵥ xStar) := by
        rw [show u = ‖WithLp.toLp 2 (J *ᵥ xStar)‖ from rfl, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      have hv2 : v ^ 2 = xStar ⬝ᵥ xStar := by
        rw [show v = ‖WithLp.toLp 2 xStar‖ from rfl, EuclideanSpace.norm_sq_eq]
        simp [dotProduct, sq]
      rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec,
        ← mulVec_transpose, transpose_transpose, smul_mulVec, one_mulVec, dotProduct_smul,
        smul_eq_mul, ← hu2, ← hv2]
    have hrhs : xStar ⬝ᵥ (-(Jᵀ *ᵥ b)) = -⟪WithLp.toLp 2 (J *ᵥ xStar), WithLp.toLp 2 b⟫_ℝ := by
      rw [dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    linarith
  have hcs : -⟪WithLp.toLp 2 (J *ᵥ xStar), WithLp.toLp 2 b⟫_ℝ ≤ u * r :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hamgm : 2 * Real.sqrt η * u * v ≤ u ^ 2 + η * v ^ 2 := by
    have hsq : 0 ≤ (u - Real.sqrt η * v) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
    calc 2 * Real.sqrt η * u * v
        = u ^ 2 + Real.sqrt η ^ 2 * v ^ 2 - (u - Real.sqrt η * v) ^ 2 := by ring
      _ ≤ u ^ 2 + Real.sqrt η ^ 2 * v ^ 2 := sub_le_self _ hsq
      _ = u ^ 2 + η * v ^ 2 := by rw [hrt]
  have hprod : 2 * Real.sqrt η * u * v ≤ u * r := hamgm.trans (hquad ▸ hcs)
  have hden_pos : 0 < 2 * Real.sqrt η := mul_pos two_pos (Real.sqrt_pos.mpr hη)
  by_cases hu0 : u = 0
  · have hv0 : v = 0 := by
      have hle0 : η * v ^ 2 ≤ 0 := by
        have hle' : 0 ^ 2 + η * v ^ 2 ≤ 0 * r := by rw [← hu0]; linarith [hquad, hcs]
        linarith
      exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hle0 hη) (sq_nonneg v))
    change v ≤ r / (2 * Real.sqrt η)
    rw [hv0]
    exact div_nonneg (norm_nonneg _) hden_pos.le
  · have hu_pos : 0 < u := lt_of_le_of_ne hu_nonneg (Ne.symm hu0)
    have hmul : (2 * Real.sqrt η * v) * u ≤ r * u := by linarith [hprod]
    have hv_le : 2 * Real.sqrt η * v ≤ r := le_of_mul_le_mul_right hmul hu_pos
    exact (le_div_iff₀' hden_pos).mpr hv_le

end PushThroughAndOptimality

/-! ### 2. Second-order nonlinear residual estimate -/

section NonlinearResidual

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- Exact linearized residual identity `b + J *ᵥ gaussNewtonStep J b η = η • (J Jᵀ + η I)⁻¹ b`
for `η > 0`. -/
theorem add_mulVec_gaussNewtonStep (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η) :
    b + J *ᵥ gaussNewtonStep J b η =
      η • ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b) := by
  classical
  set M : Matrix m m ℝ := J * Jᵀ + η • (1 : Matrix m m ℝ)
  have hM : IsUnit M.det :=
    (isUnit_iff_isUnit_det M).mp (posDef_mul_transpose_add_smul_one J hη).isUnit
  have h1 : (M * M⁻¹) *ᵥ b = b := by rw [Matrix.mul_nonsing_inv M hM, one_mulVec]
  calc b + J *ᵥ gaussNewtonStep J b η
      = (M * M⁻¹) *ᵥ b - (J * Jᵀ * M⁻¹) *ᵥ b := by
        rw [h1, gaussNewtonStep_def, mulVec_neg, mulVec_mulVec, ← Matrix.mul_assoc, sub_eq_add_neg]
    _ = ((M - J * Jᵀ) * M⁻¹) *ᵥ b := by rw [← sub_mulVec, ← Matrix.sub_mul]
    _ = ((η • (1 : Matrix m m ℝ)) * M⁻¹) *ᵥ b := by
        have hsub : M - J * Jᵀ = η • (1 : Matrix m m ℝ) := by simp [M]
        rw [hsub]
    _ = η • (M⁻¹ *ᵥ b) := by rw [Matrix.smul_mul, Matrix.one_mul, smul_mulVec]

/-- First-order Taylor remainder estimate along a segment `[θ, θ + s]`: if `F` is Fréchet
differentiable at `θ + t • s` with derivative `DF (θ + t • s)` for all `t ∈ [0, 1]` and
`‖DF θ₁ - DF θ₂‖ ≤ β ‖θ₁ - θ₂‖` on `segment ℝ θ (θ + s)`, then
`‖F (θ + s) - F θ - DF θ s‖ ≤ (β / 2) ‖s‖²`. -/
theorem norm_sub_fderiv_le_of_lipschitzOn_segment
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {df : E → E →L[ℝ] F} {θ s : E} {β : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasFDerivAt f (df (θ + t • s)) (θ + t • s))
    (hlip : ∀ θ₁ ∈ segment ℝ θ (θ + s), ∀ θ₂ ∈ segment ℝ θ (θ + s),
      ‖df θ₁ - df θ₂‖ ≤ β * ‖θ₁ - θ₂‖) :
    ‖f (θ + s) - f θ - df θ s‖ ≤ (β / 2) * ‖s‖ ^ 2 := by
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, θ + t • s ∈ segment ℝ θ (θ + s) := fun t ht ↦
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩
  let g : ℝ → F := fun t ↦ f (θ + t • s) - f θ - t • (df θ s)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g ((df (θ + t • s) - df θ) s) t := by
    intro t ht
    have hline : HasDerivAt (fun τ : ℝ ↦ θ + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add θ
    have h1 : HasDerivAt (fun τ : ℝ ↦ f (θ + τ • s)) (df (θ + t • s) s) t :=
      (hf t ht).comp_hasDerivAt t hline
    have h2 : HasDerivAt (fun τ : ℝ ↦ f θ + τ • (df θ s)) (df θ s) t := by
      simpa using ((hasDerivAt_id t).smul_const (df θ s)).const_add (f θ)
    have hsub : ((fun τ : ℝ ↦ f (θ + τ • s)) - fun τ : ℝ ↦ f θ + τ • (df θ s)) = g := by
      ext τ
      simp [g, sub_sub]
    have h12 := h1.sub h2
    rwa [hsub, ← sub_apply] at h12
  have hcont : ContinuousOn (fun t : ℝ ↦ (df (θ + t • s) - df θ) s) (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ ε hε
    set L : ℝ := max (β * ‖s‖ ^ 2) 1
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨ε / L, div_pos hε hL_pos, fun t₂ ht₂ hdist ↦ ?_⟩
    have hdiff_eq : (df (θ + t₂ • s) - df θ) s - (df (θ + t₁ • s) - df θ) s =
        (df (θ + t₂ • s) - df (θ + t₁ • s)) s := by
      simp [sub_apply]
    rw [dist_eq_norm, hdiff_eq]
    have hstep : (θ + t₂ • s) - (θ + t₁ • s) = (t₂ - t₁) • s := by module
    calc ‖(df (θ + t₂ • s) - df (θ + t₁ • s)) s‖
        ≤ ‖df (θ + t₂ • s) - df (θ + t₁ • s)‖ * ‖s‖ :=
          ContinuousLinearMap.le_opNorm _ s
      _ ≤ (β * ‖(θ + t₂ • s) - (θ + t₁ • s)‖) * ‖s‖ :=
          mul_le_mul_of_nonneg_right
            (hlip _ (hmem t₂ ht₂) _ (hmem t₁ ht₁)) (norm_nonneg s)
      _ = (β * ‖s‖ ^ 2) * |t₂ - t₁| := by
          rw [hstep, norm_smul, Real.norm_eq_abs]; ring
      _ ≤ L * dist t₂ t₁ := by
          rw [Real.dist_eq]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
      _ = ε := mul_div_cancel₀ ε hL_pos.ne'
  have hint_g : IntervalIntegrable (fun t : ℝ ↦ (df (θ + t • s) - df θ) s) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ t in (0 : ℝ)..1, (df (θ + t • s) - df θ) s = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hg_deriv t (by simpa [Set.uIcc_of_le zero_le_one] using ht)) hint_g
  have hg_sub : g 1 - g 0 = f (θ + s) - f θ - df θ s := by
    simp [g]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(df (θ + t • s) - df θ) s‖ ≤ (β * ‖s‖ ^ 2) * t := by
    intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hsub : (θ + t • s) - θ = t • s := by module
    calc ‖(df (θ + t • s) - df θ) s‖
        ≤ ‖df (θ + t • s) - df θ‖ * ‖s‖ := ContinuousLinearMap.le_opNorm _ s
      _ ≤ (β * ‖(θ + t • s) - θ‖) * ‖s‖ :=
          mul_le_mul_of_nonneg_right
            (hlip _ (hmem t htIcc) _ (by simpa using hmem 0 h0Icc)) (norm_nonneg s)
      _ = (β * ‖s‖ ^ 2) * t := by
          rw [hsub, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
  have hint_b : IntervalIntegrable (fun t : ℝ ↦ (β * ‖s‖ ^ 2) * t) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ (β * ‖s‖ ^ 2) * t).intervalIntegrable 0 1
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hbound) hint_b
  rw [hftc, hg_sub] at hint_le
  have hint_eval : ∫ t in (0 : ℝ)..1, (β * ‖s‖ ^ 2) * t = (β / 2) * ‖s‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  exact hint_le.trans_eq hint_eval

/-- Second-order nonlinear residual bound for `x⋆ = gaussNewtonStep J b η` (`η > 0`): if `F` is
Fréchet differentiable along `[θ, θ + x⋆]` with `DF θ = Matrix.toEuclideanLin J` and
`‖DF θ₁ - DF θ₂‖ ≤ β ‖θ₁ - θ₂‖` on `[θ, θ + x⋆]`, then
`‖F (θ + x⋆) - F θ + b‖ ≤ η ‖(J Jᵀ + η I)⁻¹ b‖ + (β / 2) ‖x⋆‖²`. -/
theorem norm_nonlinear_gaussNewton_le [DecidableEq n]
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {df : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m}
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η)
    (θ : EuclideanSpace ℝ n) {β : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt f (df (θ + t • WithLp.toLp 2 (gaussNewtonStep J b η)))
        (θ + t • WithLp.toLp 2 (gaussNewtonStep J b η)))
    (hdf0 : df θ = (Matrix.toEuclideanLin J).toContinuousLinearMap)
    (hlip : ∀ θ₁ ∈ segment ℝ θ (θ + WithLp.toLp 2 (gaussNewtonStep J b η)),
      ∀ θ₂ ∈ segment ℝ θ (θ + WithLp.toLp 2 (gaussNewtonStep J b η)),
      ‖df θ₁ - df θ₂‖ ≤ β * ‖θ₁ - θ₂‖) :
    ‖f (θ + WithLp.toLp 2 (gaussNewtonStep J b η)) - f θ + WithLp.toLp 2 b‖ ≤
      η * ‖WithLp.toLp 2 ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b)‖ +
        (β / 2) * ‖WithLp.toLp 2 (gaussNewtonStep J b η)‖ ^ 2 := by
  set s : EuclideanSpace ℝ n := WithLp.toLp 2 (gaussNewtonStep J b η)
  have hsplit : f (θ + s) - f θ + WithLp.toLp 2 b =
      WithLp.toLp 2 (b + J *ᵥ gaussNewtonStep J b η) + (f (θ + s) - f θ - df θ s) := by
    rw [hdf0]
    ext i
    simp [s]
    ring
  have hlin : ‖WithLp.toLp 2 (b + J *ᵥ gaussNewtonStep J b η)‖ =
      η * ‖WithLp.toLp 2 ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b)‖ := by
    rw [add_mulVec_gaussNewtonStep J b hη]
    have hsmul : WithLp.toLp 2 (η • ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b)) =
        η • WithLp.toLp 2 ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b) := rfl
    rw [hsmul, norm_smul, Real.norm_of_nonneg hη.le]
  have hrem := norm_sub_fderiv_le_of_lipschitzOn_segment hf hlip
  calc ‖f (θ + s) - f θ + WithLp.toLp 2 b‖
      = ‖WithLp.toLp 2 (b + J *ᵥ gaussNewtonStep J b η) + (f (θ + s) - f θ - df θ s)‖ := by
        rw [hsplit]
    _ ≤ ‖WithLp.toLp 2 (b + J *ᵥ gaussNewtonStep J b η)‖ + ‖f (θ + s) - f θ - df θ s‖ :=
        norm_add_le _ _
    _ ≤ η * ‖WithLp.toLp 2 ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b)‖ + (β / 2) * ‖s‖ ^ 2 := by
        rw [hlin]
        gcongr

/-- Excursion-bounded form of `PaperLib.Optimization.norm_nonlinear_gaussNewton_le`:
when `0 ≤ β` and `0 < η`, `(β / 2) ‖x⋆‖² ≤ β ‖b‖² / (8 η)`. -/
theorem norm_nonlinear_gaussNewton_le_div [DecidableEq n]
    {f : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {df : EuclideanSpace ℝ n → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m}
    (J : Matrix m n ℝ) (b : m → ℝ) {η : ℝ} (hη : 0 < η)
    (θ : EuclideanSpace ℝ n) {β : ℝ} (hβ : 0 ≤ β)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt f (df (θ + t • WithLp.toLp 2 (gaussNewtonStep J b η)))
        (θ + t • WithLp.toLp 2 (gaussNewtonStep J b η)))
    (hdf0 : df θ = (Matrix.toEuclideanLin J).toContinuousLinearMap)
    (hlip : ∀ θ₁ ∈ segment ℝ θ (θ + WithLp.toLp 2 (gaussNewtonStep J b η)),
      ∀ θ₂ ∈ segment ℝ θ (θ + WithLp.toLp 2 (gaussNewtonStep J b η)),
      ‖df θ₁ - df θ₂‖ ≤ β * ‖θ₁ - θ₂‖) :
    ‖f (θ + WithLp.toLp 2 (gaussNewtonStep J b η)) - f θ + WithLp.toLp 2 b‖ ≤
      η * ‖WithLp.toLp 2 ((J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹ *ᵥ b)‖ +
        β * ‖WithLp.toLp 2 b‖ ^ 2 / (8 * η) := by
  have h1 := norm_nonlinear_gaussNewton_le J b hη θ hf hdf0 hlip
  have h2 := norm_gaussNewtonStep_le J b hη
  have hsq : (β / 2) * ‖WithLp.toLp 2 (gaussNewtonStep J b η)‖ ^ 2 ≤
      β * ‖WithLp.toLp 2 b‖ ^ 2 / (8 * η) := by
    calc (β / 2) * ‖WithLp.toLp 2 (gaussNewtonStep J b η)‖ ^ 2
        ≤ (β / 2) * (‖WithLp.toLp 2 b‖ / (2 * Real.sqrt η)) ^ 2 := by
          gcongr
      _ = β * ‖WithLp.toLp 2 b‖ ^ 2 / (8 * Real.sqrt η ^ 2) := by ring
      _ = β * ‖WithLp.toLp 2 b‖ ^ 2 / (8 * η) := by rw [Real.sq_sqrt hη.le]
  linarith

end NonlinearResidual

/-! ### 3. Full-row-rank undamped limit and minimum-norm cancellation -/

section FullRowRankLimit

variable {m n : Type*} [Fintype m] [Fintype n]

/-- A matrix `J : Matrix m n ℝ` with full row rank `J.rank = Fintype.card m` satisfies
`Fintype.card m ≤ Fintype.card n`. -/
theorem card_le_of_rank_eq_card {J : Matrix m n ℝ} (hJ : J.rank = Fintype.card m) :
    Fintype.card m ≤ Fintype.card n :=
  hJ.symm.trans_le J.rank_le_card_width

/-- When `J : Matrix m n ℝ` has full row rank `J.rank = Fintype.card m`, the row-space Gram
matrix `J * Jᵀ` is symmetric positive definite. -/
theorem posDef_mul_transpose_of_rank_eq_card {J : Matrix m n ℝ}
    (hJ : J.rank = Fintype.card m) :
    (J * Jᵀ).PosDef := by
  classical
  have hunit : IsUnit (J * Jᵀ) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isUnit_self_mul_conjTranspose_iff_rank_eq_card J).mpr hJ
  have hpsd : (J * Jᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose J
  exact hpsd.posDef_iff_isUnit.mpr hunit

/-- When `J : Matrix m n ℝ` has full row rank `J.rank = Fintype.card m`, its Moore–Penrose
pseudoinverse equals `Jᵀ * (J * Jᵀ)⁻¹`. -/
theorem pinv_eq_transpose_mul_inv_of_rank_eq_card [DecidableEq m] {J : Matrix m n ℝ}
    (hJ : J.rank = Fintype.card m) :
    J.pinv = Jᵀ * (J * Jᵀ)⁻¹ := by
  have hvec : Function.Injective J.vecMul := (J.rank_eq_card_iff_vecMul_injective).mp hJ
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hvec

/-- As `η → 0⁺`, the regularized Gauss–Newton step `gaussNewtonStep J b η` converges to
`-J.pinv *ᵥ b` whenever `J` has full row rank `J.rank = Fintype.card m`. -/
theorem tendsto_gaussNewtonStep_nhdsWithin_zero [DecidableEq m] {J : Matrix m n ℝ}
    (hJ : J.rank = Fintype.card m) (b : m → ℝ) :
    Filter.Tendsto (fun η : ℝ ↦ gaussNewtonStep J b η) (𝓝[>] 0) (𝓝 (-J.pinv *ᵥ b)) := by
  have hunit : IsUnit (J * Jᵀ) := (posDef_mul_transpose_of_rank_eq_card hJ).isUnit
  have hdet0 : (J * Jᵀ).det ≠ 0 := ((isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hinv_cont : ContinuousAt (Inv.inv : Matrix m m ℝ → Matrix m m ℝ) (J * Jᵀ) :=
    continuousAt_matrix_inv (J * Jᵀ)
      (by simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hdet0)
  have hshift_cont : ContinuousAt (fun η : ℝ ↦ J * Jᵀ + η • (1 : Matrix m m ℝ)) 0 := by
    fun_prop
  have hcomp : Filter.Tendsto (fun η : ℝ ↦ (J * Jᵀ + η • (1 : Matrix m m ℝ))⁻¹)
      (𝓝[>] 0) (𝓝 (J * Jᵀ)⁻¹) := by
    have ht0 : Filter.Tendsto (fun η : ℝ ↦ J * Jᵀ + η • (1 : Matrix m m ℝ))
        (𝓝[>] 0) (𝓝 (J * Jᵀ)) := by
      simpa using hshift_cont.tendsto.mono_left nhdsWithin_le_nhds
    exact hinv_cont.tendsto.comp ht0
  have houter : Continuous (fun Q : Matrix m m ℝ ↦ -((Jᵀ * Q) *ᵥ b)) := by
    fun_prop
  have hpinv : -((Jᵀ * (J * Jᵀ)⁻¹) *ᵥ b) = -J.pinv *ᵥ b := by
    rw [← pinv_eq_transpose_mul_inv_of_rank_eq_card hJ, neg_mulVec]
  simpa only [Function.comp_def, gaussNewtonStep_def, hpinv] using
    houter.continuousAt.tendsto.comp hcomp

/-- When `J : Matrix m n ℝ` has full row rank `J.rank = Fintype.card m`, the undamped step
`-J.pinv *ᵥ b` cancels the linearized residual exactly: `b + J *ᵥ (-J.pinv *ᵥ b) = 0`. -/
theorem add_mulVec_neg_pinv_mulVec_eq_zero {J : Matrix m n ℝ}
    (hJ : J.rank = Fintype.card m) (b : m → ℝ) :
    b + J *ᵥ (-J.pinv *ᵥ b) = 0 := by
  classical
  have hdet : IsUnit (J * Jᵀ).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_mul_transpose_of_rank_eq_card hJ).isUnit
  rw [pinv_eq_transpose_mul_inv_of_rank_eq_card hJ, neg_mulVec, mulVec_neg, mulVec_mulVec,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mulVec, add_neg_cancel]

/-- As `η → 0⁺`, the linearized residual `b + J *ᵥ gaussNewtonStep J b η` converges to `0`
whenever `J` has full row rank `J.rank = Fintype.card m`. -/
theorem tendsto_add_mulVec_gaussNewtonStep_nhdsWithin_zero [DecidableEq m] {J : Matrix m n ℝ}
    (hJ : J.rank = Fintype.card m) (b : m → ℝ) :
    Filter.Tendsto (fun η : ℝ ↦ b + J *ᵥ gaussNewtonStep J b η) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : n → ℝ ↦ b + J *ᵥ x) := by fun_prop
  have h0 : b + J *ᵥ (-J.pinv *ᵥ b) = 0 := add_mulVec_neg_pinv_mulVec_eq_zero hJ b
  simpa only [Function.comp_def, h0] using
    hcont.continuousAt.tendsto.comp (tendsto_gaussNewtonStep_nhdsWithin_zero hJ b)

/-- Minimum-norm optimality of `-J.pinv *ᵥ b`: when `J.rank = Fintype.card m`, any solution
`y` to `b + J *ᵥ y = 0` satisfies `‖WithLp.toLp 2 (-J.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 y‖`. -/
theorem norm_neg_pinv_mulVec_le_of_add_mulVec_eq_zero {J : Matrix m n ℝ}
    (hJ : J.rank = Fintype.card m) {b : m → ℝ} {y : n → ℝ} (hy : b + J *ᵥ y = 0) :
    ‖WithLp.toLp 2 (-J.pinv *ᵥ b)‖ ≤ ‖WithLp.toLp 2 y‖ := by
  classical
  set x₀ : n → ℝ := -J.pinv *ᵥ b
  have hx₀ : b + J *ᵥ x₀ = 0 := add_mulVec_neg_pinv_mulVec_eq_zero hJ b
  have hJdiff : J *ᵥ (y - x₀) = 0 := by
    rw [mulVec_sub]
    ext i
    have hyi := congrFun hy i
    have hx₀i := congrFun hx₀ i
    simp only [Pi.add_apply, Pi.zero_apply] at hyi hx₀i
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith
  have horth : (y - x₀) ⬝ᵥ x₀ = 0 := by
    have hx₀_range : x₀ = Jᵀ *ᵥ (-((J * Jᵀ)⁻¹ *ᵥ b)) := by
      rw [show x₀ = -J.pinv *ᵥ b from rfl, pinv_eq_transpose_mul_inv_of_rank_eq_card hJ,
        neg_mulVec, ← mulVec_mulVec, ← mulVec_neg]
    rw [hx₀_range, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      ← hx₀_range, hJdiff, zero_dotProduct]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hpyth : ‖WithLp.toLp 2 y‖ ^ 2 =
      ‖WithLp.toLp 2 x₀‖ ^ 2 + ‖WithLp.toLp 2 (y - x₀)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hdot : ∑ j : n, (y j - x₀ j) * x₀ j = 0 := horth
    rw [← Finset.sum_add_distrib]
    have hsum : ∑ j : n, (y j ^ 2 - (x₀ j ^ 2 + (y j - x₀ j) ^ 2)) = 0 := by
      calc ∑ j : n, (y j ^ 2 - (x₀ j ^ 2 + (y j - x₀ j) ^ 2))
          = 2 * ∑ j : n, (y j - x₀ j) * x₀ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = 0 := by rw [hdot, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
    rw [Finset.sum_add_distrib]
    simp only [Pi.sub_apply]
    linarith
  exact hpyth ▸ le_add_of_nonneg_right (sq_nonneg _)

end FullRowRankLimit

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Full-row-rank Gauss–Newton witness**: `J = [[1, 2]] : Matrix (Fin 1) (Fin 2) ℝ` and
`b = ![5]` satisfy `J.rank = 1`, `J.pinv = ![![1 / 5], ![2 / 5]]`,
`gaussNewtonStep J b η = ![-(5 / (5 + η)), -(10 / (5 + η))]` for all `η > 0`, and
`gaussNewtonStep J b η → ![-1, -2] = -J.pinv *ᵥ b` as `η → 0⁺`. -/
private theorem gaussNewton_fullRowRank_witness :
    let J : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let b : Fin 1 → ℝ := ![5]
    J.rank = 1 ∧
      J.pinv = Matrix.of ![![1 / 5], ![2 / 5]] ∧
      (∀ η : ℝ, 0 < η →
        gaussNewtonStep J b η = ![-(5 / (5 + η)), -(10 / (5 + η))] ∧
          b + J *ᵥ gaussNewtonStep J b η = ![5 * η / (5 + η)]) ∧
      Filter.Tendsto (fun η : ℝ ↦ gaussNewtonStep J b η) (𝓝[>] 0) (𝓝 ![-1, -2]) := by
  set J : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
  set b : Fin 1 → ℝ := ![5]
  have hJJT : J * Jᵀ = Matrix.of ![![5]] := by
    ext i j; fin_cases i; fin_cases j
    simp [J, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrank : J.rank = 1 := by
    have hunit : IsUnit (J * Jᵀ) := by
      rw [hJJT]
      exact (isUnit_iff_isUnit_det _).mpr (by simp)
    simpa only [conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] using
      (isUnit_self_mul_conjTranspose_iff_rank_eq_card J).mp hunit
  have hJJT_inv : (J * Jᵀ)⁻¹ = Matrix.of ![![1 / 5]] := inv_eq_right_inv <| by
    rw [hJJT]; ext i j; fin_cases i; fin_cases j; simp
  have hpinv : J.pinv = Matrix.of ![![1 / 5], ![2 / 5]] := by
    rw [pinv_eq_transpose_mul_inv_of_rank_eq_card hrank, hJJT_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]; norm_num
  refine ⟨hrank, hpinv, fun η hη ↦ ?_, ?_⟩
  · have hM : J * Jᵀ + η • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of ![![5 + η]] := by
      rw [hJJT]; ext i j; fin_cases i; fin_cases j; simp
    have hMinv : (J * Jᵀ + η • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
        Matrix.of ![![(5 + η)⁻¹]] := inv_eq_right_inv <| by
      rw [hM]; ext i j; fin_cases i; fin_cases j
      simp [mul_inv_cancel₀ (by linarith : (5 + η : ℝ) ≠ 0)]
    have hstep : gaussNewtonStep J b η = ![-(5 / (5 + η)), -(10 / (5 + η))] := by
      have hprod : Jᵀ * Matrix.of ![![(5 + η)⁻¹]] =
          Matrix.of ![![(5 + η)⁻¹], ![2 * (5 + η)⁻¹]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]
      rw [gaussNewtonStep_def, hMinv, hprod]
      ext j; fin_cases j <;> simp [b, div_eq_mul_inv]; ring
    have hres : b + J *ᵥ gaussNewtonStep J b η = ![5 * η / (5 + η)] := by
      rw [hstep]
      ext i; fin_cases i
      simp [J, b]
      field_simp; ring
    exact ⟨hstep, hres⟩
  · have hlim := tendsto_gaussNewtonStep_nhdsWithin_zero hrank b
    have hneg : -J.pinv *ᵥ b = ![-1, -2] := by
      rw [hpinv]
      ext j; fin_cases j <;> simp [b]; norm_num
    rwa [hneg] at hlim

/-- **Rank-deficient sharpness witness**: for `J = ![![1], ![2]] : Matrix (Fin 2) (Fin 1) ℝ` and
`b = ![1, 0]`, `J.rank = 1 < 2`, `J * Jᵀ` is singular (`det = 0`), and no `y` satisfies
`b + J *ᵥ y = 0`, whereas for every `η > 0` the regularized step is well-defined and uniquely
minimizes `dampedLeastSquaresObj J b η` with `gaussNewtonStep J b η = ![-(1 / (5 + η))]`. -/
private theorem gaussNewton_rankDeficient_sharpness_witness :
    let J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
    let b : Fin 2 → ℝ := ![1, 0]
    J.rank < 2 ∧
      (J * Jᵀ).det = 0 ∧
      (∀ y : Fin 1 → ℝ, b + J *ᵥ y ≠ 0) ∧
      (∀ η : ℝ, 0 < η → gaussNewtonStep J b η = ![-(1 / (5 + η))]) := by
  set J : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![2]]
  set b : Fin 2 → ℝ := ![1, 0]
  have hrank : J.rank < 2 :=
    lt_of_le_of_lt J.rank_le_width (by simp)
  have hdet : (J * Jᵀ).det = 0 := by
    have hJJT : J * Jᵀ = Matrix.of ![![1, 2], ![2, 4]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply]; norm_num
    rw [hJJT, Matrix.det_fin_two]
    norm_num
  have hno : ∀ y : Fin 1 → ℝ, b + J *ᵥ y ≠ 0 := by
    intro y hy
    have h0 := congrFun hy 0
    have h1 := congrFun hy 1
    simp [J, b] at h0 h1
    linarith
  refine ⟨hrank, hdet, hno, fun η hη ↦ ?_⟩
  rw [gaussNewtonStep_eq_primal J b hη]
  have hP : Jᵀ * J + η • (1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.of ![![5 + η]] := by
    ext i j; fin_cases i; fin_cases j
    simp [J, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hPinv : (Jᵀ * J + η • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      Matrix.of ![![(5 + η)⁻¹]] := inv_eq_right_inv <| by
    rw [hP]; ext i j; fin_cases i; fin_cases j
    simp [mul_inv_cancel₀ (by linarith : (5 + η : ℝ) ≠ 0)]
  have hprod : Matrix.of ![![(5 + η)⁻¹]] * Jᵀ =
      Matrix.of ![![(5 + η)⁻¹, 2 * (5 + η)⁻¹]] := by
    ext i j; fin_cases i; fin_cases j <;> simp [J, Matrix.mul_apply]; ring
  rw [hPinv, mulVec_mulVec, hprod]
  ext j; fin_cases j
  simp [b, div_eq_mul_inv]

end Witnesses

end PaperLib.Optimization
