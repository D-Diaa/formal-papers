/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.LSQR

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConditionBound
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Logarithmic Iteration Complexity Bounds for Conjugate Gradient and LSQR

For Hermitian positive definite matrices $A > 0$ and full-column-rank rectangular matrices
$A \in M_{m \times n}(\mathbb{K})$ ($A^* A > 0$) over `[RCLike 𝕜]` ($\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$), this module establishes monotone condition-number upper-bound variants and explicit
$\lceil \cdot \rceil \le 1 + \frac{\sqrt{\kappa}}{2} \log(\cdot)$ iteration complexity guarantees
for `Matrix.cgIterate` and `Matrix.lsqrIterate` under standard Lean axioms:

1. **Condition-number upper-bound Chebyshev error bounds**:
   `PaperLib.Matrix.cgIterate_energyNorm_rel_error_le_of_cond_le` (for `A.l2CondNumber ≤ κ`) and
   `PaperLib.Matrix.lsqrIterate_norm_rel_error_le_of_cond_le` (for `(Aᴴ * A).l2CondNumber ≤ κ`).
2. **Explicit logarithmic iteration complexity bounds**:
   - `PaperLib.Matrix.cgIterate_energyNorm_le_of_log_of_cond_le` and
     `PaperLib.Matrix.cgIterate_energyNorm_le_of_log_add_one`: threshold-iteration (`∀ k`) and
     `∃ k` (`(k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 / ε_tol)`) $A$-energy error bounds.
   - `PaperLib.Matrix.lsqrIterate_norm_le_of_log_of_cond_le` and
     `PaperLib.Matrix.lsqrIterate_norm_le_of_log_add_one`: threshold-iteration (`∀ k`) and `∃ k`
     residual-range error bounds `‖A (x_k - x_⋆)‖ ≤ ε_tol * ‖A (x_0 - x_⋆)‖`.
   - `PaperLib.Matrix.cgIterate_zero_l2_rel_error_le_of_log_of_cond_le` and
     `PaperLib.Matrix.cgIterate_zero_l2_rel_error_le_of_log_add_one`: threshold-iteration (`∀ k`)
     and `∃ k` (`(k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 * Real.sqrt κ / ε_tol)`)
     zero-start Euclidean relative error bounds `‖x_k - x_⋆‖ / ‖x_⋆‖ ≤ ε_tol`.
3. **Concrete `Fin 2` example**:
   `PaperLib.Matrix.exists_cgIterate_energyNorm_log_add_one_fin_two` on
   `A = Matrix.diagonal ![4, 1]` and `b = WithLp.toLp 2 ![4, 1]`.

## Main results

- `PaperLib.Matrix.cgIterate_energyNorm_rel_error_le_of_cond_le`
- `PaperLib.Matrix.lsqrIterate_norm_rel_error_le_of_cond_le`
- `PaperLib.Matrix.cgIterate_energyNorm_le_of_log_of_cond_le`
- `PaperLib.Matrix.cgIterate_energyNorm_le_of_log_add_one`
- `PaperLib.Matrix.lsqrIterate_norm_le_of_log_of_cond_le`
- `PaperLib.Matrix.lsqrIterate_norm_le_of_log_add_one`
- `PaperLib.Matrix.cgIterate_zero_l2_rel_error_le_of_log_of_cond_le`
- `PaperLib.Matrix.cgIterate_zero_l2_rel_error_le_of_log_add_one`
- `PaperLib.Matrix.exists_cgIterate_energyNorm_log_add_one_fin_two`

## References

* M. R. Hestenes and E. Stiefel, "Methods of conjugate gradients for solving linear systems",
  *J. Res. Nat. Bur. Standards* **49** (1952), no. 6, 409–436, doi:10.6028/jres.049.044.
* C. C. Paige and M. A. Saunders, "LSQR: An algorithm for sparse linear equations and sparse
  least squares", *ACM Trans. Math. Software* **8** (1982), no. 1, 43–71,
  doi:10.1145/355984.355989.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, Philadelphia, PA, 1996,
  doi:10.1137/1.9781611971484.
* A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics
  17, SIAM, Philadelphia, PA, 1997, doi:10.1137/1.9781611970937, ISBN 978-0-89871-393-0.
* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, Philadelphia, PA, 1997,
  Lecture 38, doi:10.1137/1.9780898719574, ISBN 978-0-89871-361-9.

## Tags

Krylov subspace, conjugate gradient, LSQR, condition number, iteration complexity
-/

public section

open Matrix
open scoped Matrix InnerProductSpace ComplexOrder

namespace PaperLib.Matrix

private lemma sub_one_div_add_one_pow_le_of_sqrt_le {κ₀ κ : ℝ} (hκ₀ : 1 ≤ κ₀) (hκ : κ₀ ≤ κ)
    (k : ℕ) :
    ((Real.sqrt κ₀ - 1) / (Real.sqrt κ₀ + 1)) ^ k ≤
      ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k := by
  have hx : 1 ≤ Real.sqrt κ₀ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hκ₀
  have hxy : Real.sqrt κ₀ ≤ Real.sqrt κ := Real.sqrt_le_sqrt hκ
  have hx0 : 0 ≤ (Real.sqrt κ₀ - 1) / (Real.sqrt κ₀ + 1) :=
    div_nonneg (by linarith) (by linarith)
  have hdiv : (Real.sqrt κ₀ - 1) / (Real.sqrt κ₀ + 1) ≤ (Real.sqrt κ - 1) / (Real.sqrt κ + 1) :=
    (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)
  exact pow_le_pow_left₀ hx0 hdiv k

private lemma two_mul_rat_pow_le_of_log_le {κ ε : ℝ} (hκ : 1 ≤ κ) (hε : 0 < ε) {k : ℕ}
    (hk : (Real.sqrt κ / 2) * Real.log (2 / ε) ≤ k) :
    2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k ≤ ε := by
  set s : ℝ := Real.sqrt κ
  have hs_ge : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hκ
  have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hlog_le : Real.log (2 / ε) ≤ (2 * (k : ℝ)) / s := by
    have hmul := mul_le_mul_of_nonneg_left hk (div_nonneg zero_le_two hs_pos.le)
    calc
      Real.log (2 / ε) = (2 / s) * ((s / 2) * Real.log (2 / ε)) := by field_simp [hs_ne]
      _ ≤ (2 / s) * k := hmul
      _ = (2 * (k : ℝ)) / s := by ring
  have hexp_arg : -(2 * (k : ℝ)) / s ≤ Real.log (ε / 2) := by
    have hneg_log : -Real.log (2 / ε) = Real.log (ε / 2) := by
      rw [← Real.log_inv, inv_div]
    linarith [show -(2 * (k : ℝ)) / s = -((2 * (k : ℝ)) / s) by ring]
  have hexp_le : Real.exp (-(2 * (k : ℝ)) / s) ≤ ε / 2 :=
    (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (half_pos hε))
  calc
    2 * ((s - 1) / (s + 1)) ^ k
        ≤ 2 * Real.exp (-(2 * (k : ℝ)) / s) :=
          mul_le_mul_of_nonneg_left (Real.sub_one_div_add_one_pow_le_exp hs_ge k) zero_le_two
    _ ≤ 2 * (ε / 2) := mul_le_mul_of_nonneg_left hexp_le zero_le_two
    _ = ε := mul_div_cancel₀ ε two_ne_zero

private lemma exists_nat_le_one_add_log_and_rat_pow_le {κ ε_tol : ℝ} (hκ : 1 ≤ κ)
    (hε0 : 0 < ε_tol) (hε1 : ε_tol < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 / ε_tol) ∧
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k ≤ ε_tol := by
  set T : ℝ := (Real.sqrt κ / 2) * Real.log (2 / ε_tol)
  have hlog_pos : 0 < Real.log (2 / ε_tol) :=
    Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hT_nn : 0 ≤ T := mul_nonneg (div_nonneg (Real.sqrt_nonneg κ) zero_le_two) hlog_pos.le
  exact ⟨Nat.ceil T, by linarith [Nat.ceil_lt_add_one hT_nn],
    two_mul_rat_pow_le_of_log_le hκ hε0 (Nat.le_ceil T)⟩

/-- Monotone condition-number upper-bound form of the Conjugate Gradient energy-norm convergence
bound: for `A.PosDef` and `A.l2CondNumber ≤ κ`,
`A.energyNorm (A.cgIterate b x₀ k - x_star) ≤
  2 * ((√κ - 1) / (√κ + 1)) ^ k * A.energyNorm (x₀ - x_star)`. -/
theorem cgIterate_energyNorm_rel_error_le_of_cond_le
    {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I 𝕜} (hA : A.PosDef) {κ : ℝ} (hκ : A.l2CondNumber ≤ κ)
    (b x₀ : EuclideanSpace 𝕜 I) (k : ℕ) :
    let x_star := A⁻¹.toEuclideanLin b
    A.energyNorm (A.cgIterate b x₀ k - x_star) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * A.energyNorm (x₀ - x_star) := by
  intro x_star
  have hpow := sub_one_div_add_one_pow_le_of_sqrt_le hA.one_le_l2CondNumber hκ k
  calc
    A.energyNorm (A.cgIterate b x₀ k - x_star)
        ≤ 2 * ((Real.sqrt A.l2CondNumber - 1) / (Real.sqrt A.l2CondNumber + 1)) ^ k *
            A.energyNorm (x₀ - x_star) :=
          energyNorm_cgIterate_sub_le_l2CondNumber hA b x₀ k
    _ ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * A.energyNorm (x₀ - x_star) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow zero_le_two) (A.energyNorm_nonneg _)

/-- Monotone condition-number upper-bound form of the LSQR normal-range convergence bound: for
`(Aᴴ * A).PosDef` and `(Aᴴ * A).l2CondNumber ≤ κ`,
`‖A (A.lsqrIterate b x₀ k - x_star)‖ ≤ 2 * ((√κ - 1) / (√κ + 1)) ^ k * ‖A (x₀ - x_star)‖`. -/
theorem lsqrIterate_norm_rel_error_le_of_cond_le
    {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef) {κ : ℝ} (hκ : (Aᴴ * A).l2CondNumber ≤ κ)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) (k : ℕ) :
    let x_star := A.pinv.toEuclideanLin b
    ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - x_star)‖ ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * ‖A.toEuclideanLin (x₀ - x_star)‖ := by
  intro x_star
  have hpow := sub_one_div_add_one_pow_le_of_sqrt_le hA.one_le_l2CondNumber hκ k
  calc
    ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - x_star)‖
        ≤ 2 * ((Real.sqrt (Aᴴ * A).l2CondNumber - 1) /
            (Real.sqrt (Aᴴ * A).l2CondNumber + 1)) ^ k * ‖A.toEuclideanLin (x₀ - x_star)‖ :=
          norm_toEuclideanLin_lsqrIterate_sub_le_l2CondNumber hA b x₀ k
    _ ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ k * ‖A.toEuclideanLin (x₀ - x_star)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow zero_le_two) (norm_nonneg _)

/-- Logarithmic iteration complexity bound for Conjugate Gradients in the $A$-energy norm:
for `A.PosDef`, `A.l2CondNumber ≤ κ`, and `0 < ε_tol < 1`, there exists `k : ℕ` with
`(k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 / ε_tol)` such that
`A.energyNorm (A.cgIterate b x₀ k - A⁻¹ b) ≤ ε_tol * A.energyNorm (x₀ - A⁻¹ b)`. -/
theorem cgIterate_energyNorm_le_of_log_add_one
    {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I 𝕜} (hA : A.PosDef) {κ : ℝ} (hκ : A.l2CondNumber ≤ κ)
    (b x₀ : EuclideanSpace 𝕜 I) {ε_tol : ℝ} (hε0 : 0 < ε_tol) (hε1 : ε_tol < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 / ε_tol) ∧
      A.energyNorm (A.cgIterate b x₀ k - A⁻¹.toEuclideanLin b) ≤
        ε_tol * A.energyNorm (x₀ - A⁻¹.toEuclideanLin b) := by
  obtain ⟨k, hk, hrate⟩ :=
    exists_nat_le_one_add_log_and_rat_pow_le (hA.one_le_l2CondNumber.trans hκ) hε0 hε1
  exact ⟨k, hk, (cgIterate_energyNorm_rel_error_le_of_cond_le hA hκ b x₀ k).trans
    (mul_le_mul_of_nonneg_right hrate (A.energyNorm_nonneg _))⟩

/-- Logarithmic iteration complexity bound for LSQR in the range norm `‖A (x_k - x_⋆)‖`:
for `(Aᴴ * A).PosDef`, `(Aᴴ * A).l2CondNumber ≤ κ`, and `0 < ε_tol < 1`, there exists `k : ℕ` with
`(k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 / ε_tol)` such that
`‖A (A.lsqrIterate b x₀ k - A⁺ b)‖ ≤ ε_tol * ‖A (x₀ - A⁺ b)‖`. -/
theorem lsqrIterate_norm_le_of_log_add_one
    {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m n 𝕜} (hA : (Aᴴ * A).PosDef) {κ : ℝ} (hκ : (Aᴴ * A).l2CondNumber ≤ κ)
    (b : EuclideanSpace 𝕜 m) (x₀ : EuclideanSpace 𝕜 n) {ε_tol : ℝ} (hε0 : 0 < ε_tol)
    (hε1 : ε_tol < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 / ε_tol) ∧
      ‖A.toEuclideanLin (A.lsqrIterate b x₀ k - A.pinv.toEuclideanLin b)‖ ≤
        ε_tol * ‖A.toEuclideanLin (x₀ - A.pinv.toEuclideanLin b)‖ := by
  obtain ⟨k, hk, hrate⟩ :=
    exists_nat_le_one_add_log_and_rat_pow_le (hA.one_le_l2CondNumber.trans hκ) hε0 hε1
  exact ⟨k, hk, (lsqrIterate_norm_rel_error_le_of_cond_le hA hκ b x₀ k).trans
    (mul_le_mul_of_nonneg_right hrate (norm_nonneg _))⟩

/-- Logarithmic iteration complexity bound for zero-start Conjugate Gradients in the Euclidean
relative error `‖x_k - x_⋆‖ / ‖x_⋆‖` with condition-number upper bound `A.l2CondNumber ≤ κ`:
for `A.PosDef`, `A⁻¹ b ≠ 0`, and `0 < ε_tol < 1`, there exists `k : ℕ` with
`(k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 * Real.sqrt κ / ε_tol)` such that
`‖A.cgIterate b 0 k - A⁻¹ b‖ / ‖A⁻¹ b‖ ≤ ε_tol`. -/
theorem cgIterate_zero_l2_rel_error_le_of_log_add_one
    {I 𝕜 : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Nonempty I]
    {A : Matrix I I 𝕜} (hA : A.PosDef) {κ : ℝ} (hκ : A.l2CondNumber ≤ κ)
    (b : EuclideanSpace 𝕜 I) (hx : A⁻¹.toEuclideanLin b ≠ 0)
    {ε_tol : ℝ} (hε0 : 0 < ε_tol) (hε1 : ε_tol < 1) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + (Real.sqrt κ / 2) * Real.log (2 * Real.sqrt κ / ε_tol) ∧
      ‖A.cgIterate b 0 k - A⁻¹.toEuclideanLin b‖ / ‖A⁻¹.toEuclideanLin b‖ ≤ ε_tol := by
  set s₀ : ℝ := Real.sqrt A.l2CondNumber
  set s : ℝ := Real.sqrt κ
  have hs₀_ge : 1 ≤ s₀ := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA.one_le_l2CondNumber
  have hs₀_le : s₀ ≤ s := Real.sqrt_le_sqrt hκ
  have hs_ge : 1 ≤ s := hs₀_ge.trans hs₀_le
  have hlog₀_pos : 0 < Real.log (2 * s₀ / ε_tol) :=
    Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  have hlog_pos : 0 < Real.log (2 * s / ε_tol) :=
    Real.log_pos ((one_lt_div hε0).mpr (by linarith))
  set T : ℝ := (s / 2) * Real.log (2 * s / ε_tol)
  have hT_nn : 0 ≤ T :=
    mul_nonneg (div_nonneg (zero_le_one.trans hs_ge) zero_le_two) hlog_pos.le
  refine ⟨Nat.ceil T, ?_, ?_⟩
  · linarith [Nat.ceil_lt_add_one hT_nn]
  · have hlog_le : Real.log (2 * s₀ / ε_tol) ≤ Real.log (2 * s / ε_tol) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hε0.le)
    have hT₀_le : (s₀ / 2) * Real.log (2 * s₀ / ε_tol) ≤ (Nat.ceil T : ℝ) :=
      (mul_le_mul (div_le_div_of_nonneg_right hs₀_le zero_le_two) hlog_le
        hlog₀_pos.le (by positivity)).trans (Nat.le_ceil T)
    exact cgIterate_zero_l2_rel_error_le_of_log hA b hx hε0 hT₀_le

/-- Concrete `[Nontrivial]` non-vacuity witness on `Matrix (Fin 2) (Fin 2) ℝ`: for
`A = Matrix.diagonal ![4, 1]` and `b = WithLp.toLp 2 ![4, 1]`, `A` is positive definite with
`A.l2CondNumber = 4`, the `0`-th CG iterate is not exact, and there exists `k : ℕ` with
`(k : ℝ) ≤ 1 + (Real.sqrt 4 / 2) * Real.log (2 / (1 / 4 : ℝ))` achieving $A$-energy error
reduction by a factor `1 / 4`. -/
theorem exists_cgIterate_energyNorm_log_add_one_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
    A.PosDef ∧ A.l2CondNumber = 4 ∧
      A.cgIterate b 0 0 ≠ A⁻¹.toEuclideanLin b ∧
      ∃ k : ℕ, (k : ℝ) ≤ 1 + (Real.sqrt 4 / 2) * Real.log (2 / (1 / 4 : ℝ)) ∧
        A.energyNorm (A.cgIterate b 0 k - A⁻¹.toEuclideanLin b) ≤
          (1 / 4 : ℝ) * A.energyNorm (0 - A⁻¹.toEuclideanLin b) := by
  dsimp only
  set A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 1]
  set b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 1]
  obtain ⟨hA, _, _, _, _, _, hcond, _⟩ := exists_energyNorm_equiv_and_cg_l2_sharp_fin_two
  have hx0_ne : A.cgIterate b 0 0 ≠ A⁻¹.toEuclideanLin b := by
    rw [cgIterate_zero]
    intro h0
    have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
    have hb0 : b = 0 := by
      have hmul : A.toEuclideanLin (A⁻¹.toEuclideanLin b) = b := by
        apply WithLp.ofLp_injective 2
        change A *ᵥ (A⁻¹ *ᵥ b.ofLp) = b.ofLp
        rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec]
      rw [← hmul, ← h0, map_zero]
    simpa [b] using congrFun (congrArg WithLp.ofLp hb0) 0
  exact ⟨hA, hcond, hx0_ne,
    cgIterate_energyNorm_le_of_log_add_one hA hcond.le b 0 (by norm_num) (by norm_num)⟩

end PaperLib.Matrix
