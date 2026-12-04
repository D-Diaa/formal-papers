/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multivariate Gaussian Integrals of Quadratic Forms

Foundational theory for finite-dimensional multivariate Gaussian integrals of exponentials of
quadratic forms (Jacobson's quadratic lemma and Whittle's risk-sensitive Gaussian expectation):

1. **Joint block quadratic forms**: `PaperLib.ProbabilityTheory.blockQuadraticForm` on
   `EuclideanSpace ℝ ι × EuclideanSpace ℝ κ` and its `(1 + |ι| + |κ|)` homogeneous block-matrix
   representation (`PaperLib.ProbabilityTheory.blockQuadraticForm_eq_fromBlocks`).
2. **Minimizer and completion of the square**:
   `PaperLib.ProbabilityTheory.blockQuadraticFormMinimizer`, completion of the square
   (`PaperLib.ProbabilityTheory.blockQuadraticForm_sub_minimizer`), Schur complement
   (`PaperLib.ProbabilityTheory.blockQuadraticForm_minimizer_eq`), and global minimization and
   maximization uniqueness.
3. **Gaussian Lebesgue integrals**: integrability and exact evaluation for shifted centered
   quadratic forms and general block quadratic forms
   (`PaperLib.ProbabilityTheory.integral_exp_neg_blockQuadraticForm`).
4. **Matrix pencil identities and Gaussian expectations**: determinant, unit, symmetry, and
   Woodbury identities for `1 + σ • V * S` and `(S⁻¹ + σ • V)⁻¹`, Whittle's shifted and
   unshifted Gaussian quadratic expectation under `multivariateGaussian 0 S`, and risk-sensitive
   log-expectation corollaries.
5. **Sharpness**: general dimension-free non-integrability for negative-semidefinite matrices
   (`PaperLib.ProbabilityTheory.not_integrable_exp_neg_half_inner_of_neg_posSemidef`).

## Main definitions

* `PaperLib.ProbabilityTheory.blockQuadraticForm`: joint block quadratic form on
  `EuclideanSpace ℝ ι × EuclideanSpace ℝ κ`.
* `PaperLib.ProbabilityTheory.blockQuadraticFormMinimizer`: unique stationary point
  `-Qxx⁻¹ (Qxy y + qx)`.

## Main results

* `PaperLib.ProbabilityTheory.blockQuadraticForm_eq_fromBlocks`,
  `PaperLib.ProbabilityTheory.toEuclideanLin_blockQuadraticFormMinimizer`,
  `PaperLib.ProbabilityTheory.blockQuadraticForm_sub_minimizer`,
  `PaperLib.ProbabilityTheory.blockQuadraticForm_minimizer_eq`,
  `PaperLib.ProbabilityTheory.isMinOn_blockQuadraticForm`,
  `PaperLib.ProbabilityTheory.eq_blockQuadraticFormMinimizer_of_isMinOn`,
  `PaperLib.ProbabilityTheory.isMaxOn_blockQuadraticForm`,
  `PaperLib.ProbabilityTheory.eq_blockQuadraticFormMinimizer_of_isMaxOn`.
* `PaperLib.ProbabilityTheory.sqrt_det_two_pi_smul_inv`,
  `PaperLib.ProbabilityTheory.integrable_exp_neg_half_inner_posDef`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_half_inner_posDef`,
  `PaperLib.ProbabilityTheory.integrable_exp_neg_blockQuadraticForm`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_blockQuadraticForm`.
* `PaperLib.ProbabilityTheory.det_mul_inv_add_smul`,
  `PaperLib.ProbabilityTheory.det_one_add_smul_mul_pos`,
  `PaperLib.ProbabilityTheory.isUnit_one_add_smul_mul_of_posDef`,
  `PaperLib.ProbabilityTheory.one_add_smul_mul_inv_mul_eq_sub`,
  `PaperLib.ProbabilityTheory.one_add_smul_mul_inv_mul_isSymm`,
  `PaperLib.ProbabilityTheory.one_add_smul_mul_inv_mul_eq_inv_add_inv`,
  `PaperLib.ProbabilityTheory.one_add_smul_mul_inv_mul_mul_eq`,
  `PaperLib.ProbabilityTheory.smul_inv_add_eq_inv_add_smul_inv`.
* `PaperLib.ProbabilityTheory.integrable_exp_neg_mul_quadratic_shift_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_quadratic_shift_multivariateGaussian`,
  `PaperLib.ProbabilityTheory.integrable_exp_neg_mul_quadratic_multivariateGaussian_zero`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_quadratic_multivariateGaussian_zero`.
* Risk-sensitive log-expectation and sharpness results (in `PaperLib.ProbabilityTheory`):
  `neg_inv_mul_log_integral_exp_neg_mul_quadratic_shift_multivariateGaussian`,
  `neg_inv_mul_log_integral_exp_neg_mul_quadratic_multivariateGaussian_zero`,
  `not_integrable_exp_neg_half_inner_of_neg_posSemidef`.

## References

* P. Whittle, "Risk-sensitive linear/quadratic/gaussian control", *Adv. in Appl. Probab.* **13**
  (1981), no. 4, 764–777, doi:10.1017/s0001867800036508.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  doi:10.1017/cbo9781139020411.
* F. Zhang (ed.), *The Schur Complement and Its Applications*, Numerical Methods and Algorithms 4,
  Springer, 2005, doi:10.1007/b105056.

## Tags

multivariate Gaussian, quadratic form, Schur complement, Jacobson lemma, Whittle expectation,
risk-sensitive control
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

namespace PaperLib.ProbabilityTheory

/-! ### Private Euclidean-space and matrix helpers -/

section PrivateHelpers

private lemma inner_toEuclideanLin_eq_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma inner_toEuclideanLin_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, Aᵀ.toEuclideanLin x⟫_ℝ := by
  rw [real_inner_comm, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

private lemma inner_toEuclideanLin_comm_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ ι) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_adjoint, hA.eq]

private lemma toEuclideanLin_mul_apply {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ)
    (x : EuclideanSpace ℝ μ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma ofLp_sub_ne_zero {ι : Type*} {x y : EuclideanSpace ℝ ι} (h : x ≠ y) :
    (x - y).ofLp ≠ 0 :=
  fun h0 ↦ h (sub_eq_zero.mp (WithLp.ofLp_injective 2 (by simpa using h0)))

end PrivateHelpers

/-! ### Section 1: Joint block quadratic form -/

section BlockQuadraticForm

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Joint quadratic form on `EuclideanSpace ℝ ι × EuclideanSpace ℝ κ`:
$$Q(x, y) = \tfrac{1}{2}\bigl(q_0 + 2\langle q_x, x\rangle + 2\langle q_y, y\rangle +
\langle x, Q_{xx} x\rangle + 2\langle x, Q_{xy} y\rangle + \langle y, Q_{yy} y\rangle\bigr).$$ -/
@[expose] def blockQuadraticForm (q₀ : ℝ) (qx : EuclideanSpace ℝ ι) (qy : EuclideanSpace ℝ κ)
    (Qxx : Matrix ι ι ℝ) (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : ℝ :=
  (1 / 2 : ℝ) * (q₀ + 2 * ⟪qx, x⟫_ℝ + 2 * ⟪qy, y⟫_ℝ +
    ⟪x, Qxx.toEuclideanLin x⟫_ℝ + 2 * ⟪x, Qxy.toEuclideanLin y⟫_ℝ +
    ⟪y, Qyy.toEuclideanLin y⟫_ℝ)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.blockQuadraticForm`. -/
@[grind =]
lemma blockQuadraticForm_apply (q₀ : ℝ) (qx : EuclideanSpace ℝ ι) (qy : EuclideanSpace ℝ κ)
    (Qxx : Matrix ι ι ℝ) (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y =
      (1 / 2 : ℝ) * (q₀ + 2 * ⟪qx, x⟫_ℝ + 2 * ⟪qy, y⟫_ℝ +
        ⟪x, Qxx.toEuclideanLin x⟫_ℝ + 2 * ⟪x, Qxy.toEuclideanLin y⟫_ℝ +
        ⟪y, Qyy.toEuclideanLin y⟫_ℝ) := rfl

/-- Homogeneous block-matrix representation of `blockQuadraticForm` on `Unit ⊕ ι ⊕ κ` whenever
`Qyx = Qxyᵀ`: `blockQuadraticForm` equals `(1 / 2 : ℝ) * (w ⬝ᵥ (M *ᵥ w))` for the block matrix
`[[q₀, qxᵀ, qyᵀ], [qx, Qxx, Qxy], [qy, Qyx, Qyy]]` and vector `[1, x, y]`. -/
theorem blockQuadraticForm_eq_fromBlocks (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) (Qxx : Matrix ι ι ℝ) (Qxy : Matrix ι κ ℝ)
    (Qyx : Matrix κ ι ℝ) (Qyy : Matrix κ κ ℝ) (hQyx : Qyx = Qxyᵀ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y =
      (1 / 2 : ℝ) *
        (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Sum.elim x.ofLp y.ofLp) ⬝ᵥ
          (Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ q₀)
            (Matrix.of fun _ : Unit ↦ Sum.elim qx.ofLp qy.ofLp)
            (Matrix.of fun jk (_ : Unit) ↦ Sum.elim qx.ofLp qy.ofLp jk)
            (Matrix.fromBlocks Qxx Qxy Qyx Qyy) *ᵥ
              Sum.elim (fun _ : Unit ↦ (1 : ℝ)) (Sum.elim x.ofLp y.ofLp))) := by
  let qVec : ι ⊕ κ → ℝ := Sum.elim qx.ofLp qy.ofLp
  let xy : ι ⊕ κ → ℝ := Sum.elim x.ofLp y.ofLp
  let M₀ : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ q₀
  let R₀ : Matrix Unit (ι ⊕ κ) ℝ := Matrix.of fun _ ↦ qVec
  let C₀ : Matrix (ι ⊕ κ) Unit ℝ := Matrix.of fun jk _ ↦ qVec jk
  let Qblk : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := Matrix.fromBlocks Qxx Qxy Qyx Qyy
  have hMmul : Matrix.fromBlocks M₀ R₀ C₀ Qblk *ᵥ Sum.elim (fun _ : Unit ↦ (1 : ℝ)) xy =
      Sum.elim (M₀ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) + R₀ *ᵥ xy)
        (C₀ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) + Qblk *ᵥ xy) := by rw [Matrix.fromBlocks_mulVec]; rfl
  have htop : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (M₀ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) + R₀ *ᵥ xy) =
      q₀ + ⟪qx, x⟫_ℝ + ⟪qy, y⟫_ℝ := by
    rw [dotProduct_add]
    have hm0 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (M₀ *ᵥ fun _ : Unit ↦ (1 : ℝ)) = q₀ := by
      simp [M₀, dotProduct, Matrix.mulVec]
    have hr0 : (fun _ : Unit ↦ (1 : ℝ)) ⬝ᵥ (R₀ *ᵥ xy) = ⟪qx, x⟫_ℝ + ⟪qy, y⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, R₀, Matrix.of_apply, Fintype.sum_unique, one_mul,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, qVec, xy, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hm0, hr0, add_assoc]
  have hbot : xy ⬝ᵥ (C₀ *ᵥ (fun _ : Unit ↦ (1 : ℝ)) + Qblk *ᵥ xy) =
      ⟪qx, x⟫_ℝ + ⟪qy, y⟫_ℝ + ⟪x, Qxx.toEuclideanLin x⟫_ℝ +
        2 * ⟪x, Qxy.toEuclideanLin y⟫_ℝ + ⟪y, Qyy.toEuclideanLin y⟫_ℝ := by
    rw [dotProduct_add]
    have hc0 : xy ⬝ᵥ (C₀ *ᵥ fun _ : Unit ↦ (1 : ℝ)) = ⟪qx, x⟫_ℝ + ⟪qy, y⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, C₀, Matrix.of_apply, Fintype.sum_unique, mul_one,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, qVec, xy, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
    have hqmul : Qblk *ᵥ xy = Sum.elim (Qxx *ᵥ x.ofLp + Qxy *ᵥ y.ofLp)
        (Qyx *ᵥ x.ofLp + Qyy *ᵥ y.ofLp) := by dsimp only [Qblk]; rw [Matrix.fromBlocks_mulVec]; rfl
    have hyx : y.ofLp ⬝ᵥ (Qyx *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (Qxy *ᵥ y.ofLp) := by
      rw [hQyx, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    have hqq : xy ⬝ᵥ (Qblk *ᵥ xy) = ⟪x, Qxx.toEuclideanLin x⟫_ℝ +
        2 * ⟪x, Qxy.toEuclideanLin y⟫_ℝ + ⟪y, Qyy.toEuclideanLin y⟫_ℝ := by
      rw [hqmul, Matrix.dotProduct_block]
      change x.ofLp ⬝ᵥ (Qxx *ᵥ x.ofLp + Qxy *ᵥ y.ofLp) +
          y.ofLp ⬝ᵥ (Qyx *ᵥ x.ofLp + Qyy *ᵥ y.ofLp) = _
      simp only [dotProduct_add, ← inner_toEuclideanLin_eq_dotProduct, hyx]; ring
    rw [hc0, hqq]; ring
  rw [blockQuadraticForm_apply, hMmul, Matrix.dotProduct_block]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr]; rw [htop, hbot]; ring

end BlockQuadraticForm

/-! ### Section 2: Minimizer and completion of the square -/

section MinimizerAndSquareCompletion

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Stationary point / minimizer of `x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y`:
$$x^\star(y) = -Q_{xx}^{-1}(Q_{xy} y + q_x).$$ -/
@[expose] def blockQuadraticFormMinimizer (Qxx : Matrix ι ι ℝ) (Qxy : Matrix ι κ ℝ)
    (qx : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  -(Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y + qx))

/-- Coordinatewise evaluation of `PaperLib.ProbabilityTheory.blockQuadraticFormMinimizer`. -/
@[grind =]
lemma blockQuadraticFormMinimizer_apply (Qxx : Matrix ι ι ℝ) (Qxy : Matrix ι κ ℝ)
    (qx : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (i : ι) :
    blockQuadraticFormMinimizer Qxx Qxy qx y i =
      -(Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y + qx)) i := rfl

/-- First-order stationarity identity `Qxx (x⋆(y)) = -(Qxy y + qx)` whenever `Qxx` is
invertible. -/
theorem toEuclideanLin_blockQuadraticFormMinimizer (Qxx : Matrix ι ι ℝ) (Qxy : Matrix ι κ ℝ)
    (qx : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (hUnit : IsUnit Qxx) :
    Qxx.toEuclideanLin (blockQuadraticFormMinimizer Qxx Qxy qx y) =
      -(Qxy.toEuclideanLin y + qx) := by
  rw [blockQuadraticFormMinimizer, map_neg, ← toEuclideanLin_mul_apply,
    Matrix.mul_nonsing_inv _ (Qxx.isUnit_iff_isUnit_det.mp hUnit), Matrix.toEuclideanLin,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Completion of the square around `blockQuadraticFormMinimizer` when `Qxx` is symmetric and
invertible. -/
theorem blockQuadraticForm_sub_minimizer (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hSymm : Qxx.IsSymm) (hUnit : IsUnit Qxx) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) :
    blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y -
        blockQuadraticForm q₀ qx qy Qxx Qxy Qyy
          (blockQuadraticFormMinimizer Qxx Qxy qx y) y =
      (1 / 2 : ℝ) * ⟪x - blockQuadraticFormMinimizer Qxx Qxy qx y,
        Qxx.toEuclideanLin (x - blockQuadraticFormMinimizer Qxx Qxy qx y)⟫_ℝ := by
  set m := blockQuadraticFormMinimizer Qxx Qxy qx y
  have hQm : Qxx.toEuclideanLin m = -(Qxy.toEuclideanLin y + qx) :=
    toEuclideanLin_blockQuadraticFormMinimizer Qxx Qxy qx y hUnit
  have hxm : ⟪x, Qxx.toEuclideanLin m⟫_ℝ = -⟪x, Qxy.toEuclideanLin y⟫_ℝ - ⟪qx, x⟫_ℝ := by
    rw [hQm, inner_neg_right, inner_add_right, real_inner_comm x qx]; ring
  have hmx : ⟪m, Qxx.toEuclideanLin x⟫_ℝ = -⟪x, Qxy.toEuclideanLin y⟫_ℝ - ⟪qx, x⟫_ℝ := by
    rw [inner_toEuclideanLin_comm_of_isSymm hSymm m x, hxm]
  have hmm : ⟪m, Qxx.toEuclideanLin m⟫_ℝ = -⟪m, Qxy.toEuclideanLin y⟫_ℝ - ⟪qx, m⟫_ℝ := by
    rw [hQm, inner_neg_right, inner_add_right, real_inner_comm m qx]; ring
  rw [blockQuadraticForm_apply, blockQuadraticForm_apply, map_sub, inner_sub_left,
    inner_sub_right, inner_sub_right, hxm, hmx, hmm]; ring

/-- Closed-form Schur complement formula for `blockQuadraticForm` evaluated at
`blockQuadraticFormMinimizer` when `Qxx` is symmetric and invertible. -/
theorem blockQuadraticForm_minimizer_eq (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hSymm : Qxx.IsSymm) (hUnit : IsUnit Qxx) (y : EuclideanSpace ℝ κ) :
    blockQuadraticForm q₀ qx qy Qxx Qxy Qyy (blockQuadraticFormMinimizer Qxx Qxy qx y) y =
      (1 / 2 : ℝ) * ((q₀ - ⟪qx, Qxx⁻¹.toEuclideanLin qx⟫_ℝ) +
        2 * ⟪qy - Qxyᵀ.toEuclideanLin (Qxx⁻¹.toEuclideanLin qx), y⟫_ℝ +
        ⟪y, (Qyy - Qxyᵀ * Qxx⁻¹ * Qxy).toEuclideanLin y⟫_ℝ) := by
  set m := blockQuadraticFormMinimizer Qxx Qxy qx y
  have hQm : Qxx.toEuclideanLin m = -(Qxy.toEuclideanLin y + qx) :=
    toEuclideanLin_blockQuadraticFormMinimizer Qxx Qxy qx y hUnit
  have hInvSymm : Qxx⁻¹.IsSymm := hSymm.inv
  have hm_eq : m = -(Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y + qx)) := rfl
  have hmm : ⟪m, Qxx.toEuclideanLin m⟫_ℝ =
      ⟪Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y + qx), Qxy.toEuclideanLin y + qx⟫_ℝ := by
    rw [hQm, hm_eq, inner_neg_left, inner_neg_right, neg_neg]
  have hcross1 : ⟪Qxy.toEuclideanLin y, Qxx⁻¹.toEuclideanLin qx⟫_ℝ =
      ⟪Qxyᵀ.toEuclideanLin (Qxx⁻¹.toEuclideanLin qx), y⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_adjoint Qxy (Qxx⁻¹.toEuclideanLin qx) y,
      real_inner_comm]
  have hcross2 : ⟪qx, Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y)⟫_ℝ =
      ⟪Qxyᵀ.toEuclideanLin (Qxx⁻¹.toEuclideanLin qx), y⟫_ℝ := by
    rw [← inner_toEuclideanLin_comm_of_isSymm hInvSymm (Qxy.toEuclideanLin y) qx, hcross1]
  have hquad_y : ⟪Qxy.toEuclideanLin y, Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y)⟫_ℝ =
      ⟪y, (Qxyᵀ * Qxx⁻¹ * Qxy).toEuclideanLin y⟫_ℝ := by
    nth_rw 1 [real_inner_comm]
    rw [inner_toEuclideanLin_adjoint Qxy (Qxx⁻¹.toEuclideanLin (Qxy.toEuclideanLin y)) y,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  have hquad : ⟪m, Qxx.toEuclideanLin m⟫_ℝ = ⟪qx, Qxx⁻¹.toEuclideanLin qx⟫_ℝ +
      2 * ⟪Qxyᵀ.toEuclideanLin (Qxx⁻¹.toEuclideanLin qx), y⟫_ℝ +
      ⟪y, (Qxyᵀ * Qxx⁻¹ * Qxy).toEuclideanLin y⟫_ℝ := by
    rw [hmm, real_inner_comm, map_add, inner_add_left, inner_add_right, inner_add_right,
      hcross1, hcross2, hquad_y]; ring
  have hlin : ⟪qx, m⟫_ℝ + ⟪m, Qxy.toEuclideanLin y⟫_ℝ = -⟪m, Qxx.toEuclideanLin m⟫_ℝ := by
    rw [hQm, inner_neg_right, inner_add_right, real_inner_comm m qx]; ring
  have hschur : ⟪y, (Qyy - Qxyᵀ * Qxx⁻¹ * Qxy).toEuclideanLin y⟫_ℝ =
      ⟪y, Qyy.toEuclideanLin y⟫_ℝ - ⟪y, (Qxyᵀ * Qxx⁻¹ * Qxy).toEuclideanLin y⟫_ℝ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
  rw [blockQuadraticForm_apply, inner_sub_left]; linarith [hlin, hquad, hschur]

/-- When `Qxx.PosDef`, `blockQuadraticFormMinimizer Qxx Qxy qx y` is a global minimizer of
`x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y`. -/
theorem isMinOn_blockQuadraticForm (q₀ : ℝ) (qx : EuclideanSpace ℝ ι) (qy : EuclideanSpace ℝ κ)
    {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ) (hQxx : Qxx.PosDef)
    (y : EuclideanSpace ℝ κ) :
    IsMinOn (fun x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y) Set.univ
      (blockQuadraticFormMinimizer Qxx Qxy qx y) := by
  rw [isMinOn_iff]; intro x _
  have hdiff := blockQuadraticForm_sub_minimizer q₀ qx qy Qxy Qyy
    hQxx.isHermitian.isSymm hQxx.isUnit x y
  have hnn : 0 ≤ ⟪x - blockQuadraticFormMinimizer Qxx Qxy qx y,
      Qxx.toEuclideanLin (x - blockQuadraticFormMinimizer Qxx Qxy qx y)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hQxx.posSemidef.dotProduct_mulVec_nonneg _
  linarith

/-- Uniqueness of the global minimizer of `x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y` when
`Qxx.PosDef`. -/
theorem eq_blockQuadraticFormMinimizer_of_isMinOn (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hQxx : Qxx.PosDef) {x₀ : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ}
    (hx₀ : IsMinOn (fun x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y) Set.univ x₀) :
    x₀ = blockQuadraticFormMinimizer Qxx Qxy qx y := by
  by_contra hne
  have hpos : 0 < ⟪x₀ - blockQuadraticFormMinimizer Qxx Qxy qx y,
      Qxx.toEuclideanLin (x₀ - blockQuadraticFormMinimizer Qxx Qxy qx y)⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa only [star_trivial] using hQxx.dotProduct_mulVec_pos (ofLp_sub_ne_zero hne)
  have hdiff := blockQuadraticForm_sub_minimizer q₀ qx qy Qxy Qyy
    hQxx.isHermitian.isSymm hQxx.isUnit x₀ y
  have hle : blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x₀ y ≤
      blockQuadraticForm q₀ qx qy Qxx Qxy Qyy (blockQuadraticFormMinimizer Qxx Qxy qx y) y :=
    hx₀ (Set.mem_univ _)
  linarith

/-- When `(-Qxx).PosDef`, `blockQuadraticFormMinimizer Qxx Qxy qx y` is a global maximizer of
`x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y`. -/
theorem isMaxOn_blockQuadraticForm (q₀ : ℝ) (qx : EuclideanSpace ℝ ι) (qy : EuclideanSpace ℝ κ)
    {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ) (hQxx : (-Qxx).PosDef)
    (y : EuclideanSpace ℝ κ) :
    IsMaxOn (fun x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y) Set.univ
      (blockQuadraticFormMinimizer Qxx Qxy qx y) := by
  rw [isMaxOn_iff]; intro x _
  have hdiff := blockQuadraticForm_sub_minimizer q₀ qx qy Qxy Qyy
    (Matrix.isSymm_neg_iff.mp hQxx.isHermitian.isSymm) ((IsUnit.neg_iff Qxx).mp hQxx.isUnit) x y
  have hnp : ⟪x - blockQuadraticFormMinimizer Qxx Qxy qx y,
      Qxx.toEuclideanLin (x - blockQuadraticFormMinimizer Qxx Qxy qx y)⟫_ℝ ≤ 0 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    have hnn := hQxx.posSemidef.dotProduct_mulVec_nonneg
      (x - blockQuadraticFormMinimizer Qxx Qxy qx y).ofLp
    simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] using hnn
  linarith

/-- Uniqueness of the global maximizer of `x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y` when
`(-Qxx).PosDef`. -/
theorem eq_blockQuadraticFormMinimizer_of_isMaxOn (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hQxx : (-Qxx).PosDef) {x₀ : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ}
    (hx₀ : IsMaxOn (fun x ↦ blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y) Set.univ x₀) :
    x₀ = blockQuadraticFormMinimizer Qxx Qxy qx y := by
  by_contra hne
  have hneg : ⟪x₀ - blockQuadraticFormMinimizer Qxx Qxy qx y,
      Qxx.toEuclideanLin (x₀ - blockQuadraticFormMinimizer Qxx Qxy qx y)⟫_ℝ < 0 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    have hpos := hQxx.dotProduct_mulVec_pos (ofLp_sub_ne_zero hne)
    simpa only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Left.neg_pos_iff] using hpos
  have hdiff := blockQuadraticForm_sub_minimizer q₀ qx qy Qxy Qyy
    (Matrix.isSymm_neg_iff.mp hQxx.isHermitian.isSymm) ((IsUnit.neg_iff Qxx).mp hQxx.isUnit) x₀ y
  have hge : blockQuadraticForm q₀ qx qy Qxx Qxy Qyy (blockQuadraticFormMinimizer Qxx Qxy qx y) y ≤
      blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x₀ y :=
    hx₀ (Set.mem_univ _)
  linarith

end MinimizerAndSquareCompletion

/-! ### Section 3: Centered and general Gaussian integrals -/

section GaussianIntegrals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant square-root factor identity for positive-definite `Q : Matrix ι ι ℝ`:
$$\sqrt{\det(2\pi Q^{-1})} = (2\pi)^{|\iota|/2} (\det Q)^{-1/2}.$$ -/
theorem sqrt_det_two_pi_smul_inv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) :
    Real.sqrt (((2 * Real.pi) • Q⁻¹).det) =
      (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * (Q.det) ^ (-(1 : ℝ) / 2) := by
  have hQpos : 0 < Q.det := hQ.det_pos
  have hQinvDet : Q⁻¹.det = (Q.det)⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Matrix.det_smul, hQinvDet, Real.sqrt_mul (pow_nonneg h2pi.le _), Real.sqrt_eq_rpow,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi), ← Real.rpow_mul h2pi.le,
    Real.inv_rpow hQpos.le, ← Real.rpow_neg hQpos.le]
  congr 2 <;> ring

private lemma multivariateGaussianPDFReal_inv_eq {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (m x : EuclideanSpace ℝ ι) :
    TauCeti.Probability.multivariateGaussianPDFReal m Q⁻¹ x =
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Q⁻¹).det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ) := by
  have hQii : Q⁻¹⁻¹ = Q :=
    Matrix.nonsing_inv_nonsing_inv Q (Q.isUnit_iff_isUnit_det.mp hQ.isUnit)
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [hQii]; congr 2; ring

/-- Integrability with respect to Lebesgue measure of `x ↦ exp (-(1/2) * ⟪x - m, Q (x - m)⟫)`
for a positive-definite real matrix `Q`. -/
@[fun_prop]
theorem integrable_exp_neg_half_inner_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (m : EuclideanSpace ℝ ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ)) volume := by
  have hS : Q⁻¹.PosDef := hQ.inv
  have hdens : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m Q⁻¹) volume := by
    refine TauCeti.Probability.integrable_of_eq_withDensity (ν := multivariateGaussian m Q⁻¹)
      ?_ (TauCeti.Probability.measurable_multivariateGaussianPDFReal m Q⁻¹).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m Q⁻¹))
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Q⁻¹).det ^ (-(1 : ℝ) / 2)
  have hc_pos : 0 < c := by have hdet := hS.det_pos; positivity
  have hfun : (fun x : EuclideanSpace ℝ ι ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ)) =
      fun x ↦ c⁻¹ * TauCeti.Probability.multivariateGaussianPDFReal m Q⁻¹ x := by
    ext x; rw [multivariateGaussianPDFReal_inv_eq hQ m x, inv_mul_cancel_left₀ hc_pos.ne']
  rw [hfun]; exact hdens.const_mul c⁻¹

/-- Multivariate Gaussian integral of a shifted centered quadratic form:
$$\int_{\mathbb{R}^\iota} \exp\!\left(-\tfrac{1}{2}\langle x - m, Q(x - m)\rangle\right) dx
= \sqrt{\det(2\pi Q^{-1})}.$$ -/
theorem integral_exp_neg_half_inner_posDef {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    (m : EuclideanSpace ℝ ι) :
    ∫ x : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ) ∂volume =
      Real.sqrt (((2 * Real.pi) • Q⁻¹).det) := by
  have hS : Q⁻¹.PosDef := hQ.inv
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (Q⁻¹).det ^ (-(1 : ℝ) / 2)
  have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂(multivariateGaussian m Q⁻¹) := by
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      mul_one]
  have h2 : ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂(multivariateGaussian m Q⁻¹) =
      ∫ x : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal m Q⁻¹ x ∂volume := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def,
      TauCeti.Probability.integral_withDensity_ofReal
        (TauCeti.Probability.measurable_multivariateGaussianPDFReal m Q⁻¹).aemeasurable
        (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m Q⁻¹))]
    simp only [smul_eq_mul, mul_one]
  have h3 : ∫ x : EuclideanSpace ℝ ι,
        TauCeti.Probability.multivariateGaussianPDFReal m Q⁻¹ x ∂volume =
      c * ∫ x : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ) ∂volume := by
    have heq : TauCeti.Probability.multivariateGaussianPDFReal m Q⁻¹ =
        fun x ↦ c * Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ) :=
      funext (multivariateGaussianPDFReal_inv_eq hQ m)
    rw [heq, integral_const_mul]
  have hI : ∫ x : EuclideanSpace ℝ ι,
        Real.exp (-(1 / 2 : ℝ) * ⟪x - m, Q.toEuclideanLin (x - m)⟫_ℝ) ∂volume = c⁻¹ :=
    eq_inv_of_mul_eq_one_right (by linarith [(h1.trans h2).trans h3 |>.symm])
  rw [hI, sqrt_det_two_pi_smul_inv hQ]
  have hQinvDet : (Q⁻¹).det = (Q.det)⁻¹ := by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hQpos : 0 < Q.det := hQ.det_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  simp only [c, mul_inv, ← Real.rpow_neg h2pi.le, neg_div, neg_neg, hQinvDet,
    Real.inv_rpow hQpos.le, inv_inv]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

private lemma exp_neg_blockQuadraticForm_eq (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hQxx : Qxx.PosDef) (y : EuclideanSpace ℝ κ) :
    (fun x ↦ Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y)) =
      fun x ↦ Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy
          (blockQuadraticFormMinimizer Qxx Qxy qx y) y) *
        Real.exp (-(1 / 2 : ℝ) * ⟪x - blockQuadraticFormMinimizer Qxx Qxy qx y,
          Qxx.toEuclideanLin (x - blockQuadraticFormMinimizer Qxx Qxy qx y)⟫_ℝ) := by
  ext x; rw [← Real.exp_add]; congr 1
  linarith [blockQuadraticForm_sub_minimizer q₀ qx qy Qxy Qyy
    hQxx.isHermitian.isSymm hQxx.isUnit x y]

/-- Integrability with respect to Lebesgue measure of `x ↦ exp (-blockQuadraticForm ... x y)`
whenever `Qxx.PosDef`. -/
@[fun_prop]
theorem integrable_exp_neg_blockQuadraticForm (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hQxx : Qxx.PosDef) (y : EuclideanSpace ℝ κ) :
    Integrable (fun x ↦ Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y)) volume := by
  rw [exp_neg_blockQuadraticForm_eq q₀ qx qy Qxy Qyy hQxx y]
  exact (integrable_exp_neg_half_inner_posDef hQxx _).const_mul _

/-- **Jacobson's quadratic Gaussian integral lemma**: for `Qxx.PosDef`, integrating
`exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y)` over `x : EuclideanSpace ℝ ι` yields
`√(det (2π Qxx⁻¹)) * exp (-blockQuadraticForm ... (blockQuadraticFormMinimizer ...) y)`. -/
theorem integral_exp_neg_blockQuadraticForm (q₀ : ℝ) (qx : EuclideanSpace ℝ ι)
    (qy : EuclideanSpace ℝ κ) {Qxx : Matrix ι ι ℝ} (Qxy : Matrix ι κ ℝ) (Qyy : Matrix κ κ ℝ)
    (hQxx : Qxx.PosDef) (y : EuclideanSpace ℝ κ) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y) ∂volume =
      Real.sqrt (((2 * Real.pi) • Qxx⁻¹).det) *
        Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy
          (blockQuadraticFormMinimizer Qxx Qxy qx y) y) := by
  rw [exp_neg_blockQuadraticForm_eq q₀ qx qy Qxy Qyy hQxx y, integral_const_mul,
    integral_exp_neg_half_inner_posDef hQxx _, mul_comm]

end GaussianIntegrals

/-! ### Section 4: Matrix pencil identities and Gaussian expectations -/

section MatrixPencilIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant factorization `S.det * (S⁻¹ + σ • V).det = (1 + σ • V * S).det` when `S` is
invertible. -/
theorem det_mul_inv_add_smul {S : Matrix ι ι ℝ} (V : Matrix ι ι ℝ) (σ : ℝ) (hS : IsUnit S) :
    S.det * (S⁻¹ + σ • V).det = (1 + σ • V * S).det := by
  have hfac : (S⁻¹ + σ • V) * S = 1 + σ • V * S := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ (S.isUnit_iff_isUnit_det.mp hS)]
  rw [← hfac, Matrix.det_mul, mul_comm]

/-- Positivity of `(1 + σ • V * S).det` when `S.PosDef` and `(S⁻¹ + σ • V).PosDef`. -/
theorem det_one_add_smul_mul_pos {S V : Matrix ι ι ℝ} (σ : ℝ) (hS : S.PosDef)
    (hPrec : (S⁻¹ + σ • V).PosDef) : 0 < (1 + σ • V * S).det := by
  rw [← det_mul_inv_add_smul V σ hS.isUnit]; exact mul_pos hS.det_pos hPrec.det_pos

/-- Invertibility of `1 + σ • V * S` when `S.PosDef` and `(S⁻¹ + σ • V).PosDef`. -/
theorem isUnit_one_add_smul_mul_of_posDef {S V : Matrix ι ι ℝ} (σ : ℝ) (hS : S.PosDef)
    (hPrec : (S⁻¹ + σ • V).PosDef) : IsUnit (1 + σ • V * S) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (det_one_add_smul_mul_pos σ hS hPrec).ne')

/-- Woodbury / resolvent identity `(1 + σ • V * S)⁻¹ * V = V - σ • (V * (S⁻¹ + σ • V)⁻¹ * V)`
whenever `S` and `S⁻¹ + σ • V` are invertible. -/
theorem one_add_smul_mul_inv_mul_eq_sub {S V : Matrix ι ι ℝ} (σ : ℝ) (hS : IsUnit S)
    (hPrec : IsUnit (S⁻¹ + σ • V)) :
    (1 + σ • V * S)⁻¹ * V = V - σ • (V * (S⁻¹ + σ • V)⁻¹ * V) := by
  have hfac : 1 + σ • V * S = (S⁻¹ + σ • V) * S := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ (S.isUnit_iff_isUnit_det.mp hS)]
  have hinv_fac : (1 + σ • V * S)⁻¹ = S⁻¹ * (S⁻¹ + σ • V)⁻¹ := by rw [hfac, Matrix.mul_inv_rev]
  have hSinv : S⁻¹ = (S⁻¹ + σ • V) - σ • V := (add_sub_cancel_right S⁻¹ (σ • V)).symm
  rw [hinv_fac]; nth_rw 1 [hSinv]
  rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ ((S⁻¹ + σ • V).isUnit_iff_isUnit_det.mp hPrec),
    Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]

/-- Symmetry of `(1 + σ • V * S)⁻¹ * V` when `S.PosDef`, `V.IsSymm`, and
`(S⁻¹ + σ • V).PosDef`. -/
theorem one_add_smul_mul_inv_mul_isSymm {S V : Matrix ι ι ℝ} (σ : ℝ) (hS : S.PosDef)
    (hV : V.IsSymm) (hPrec : (S⁻¹ + σ • V).PosDef) : ((1 + σ • V * S)⁻¹ * V).IsSymm := by
  rw [one_add_smul_mul_inv_mul_eq_sub σ hS.isUnit hPrec.isUnit]
  refine hV.sub (Matrix.IsSymm.smul ?_ σ)
  have hPinv : ((S⁻¹ + σ • V)⁻¹).IsSymm := hPrec.isHermitian.isSymm.inv
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hV.eq, hPinv.eq, Matrix.mul_assoc]

/-- Inverse-sum identity `(1 + σ • V * S)⁻¹ * V = (σ • S + V⁻¹)⁻¹` whenever `IsUnit V`. -/
theorem one_add_smul_mul_inv_mul_eq_inv_add_inv (S : Matrix ι ι ℝ) {V : Matrix ι ι ℝ} (σ : ℝ)
    (hV : IsUnit V) : (1 + σ • V * S)⁻¹ * V = (σ • S + V⁻¹)⁻¹ := by
  have hVdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hV
  have hprod : σ • S + V⁻¹ = V⁻¹ * (1 + σ • V * S) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hVdet, Matrix.one_mul, add_comm]
  rw [hprod, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hVdet]

/-- Right-multiplication identity `((1 + σ • V * S)⁻¹ * V) * S = V * (S⁻¹ + σ • V)⁻¹` when
`S` and `S⁻¹ + σ • V` are invertible. -/
theorem one_add_smul_mul_inv_mul_mul_eq {S : Matrix ι ι ℝ} (V : Matrix ι ι ℝ) (σ : ℝ)
    (hS : IsUnit S) (hPrec : IsUnit (S⁻¹ + σ • V)) :
    ((1 + σ • V * S)⁻¹ * V) * S = V * (S⁻¹ + σ • V)⁻¹ := by
  have hfac : 1 + σ • V * S = (S⁻¹ + σ • V) * S := by
    rw [Matrix.add_mul, Matrix.nonsing_inv_mul _ (S.isUnit_iff_isUnit_det.mp hS)]
  have hcomm : (1 + σ • V * S) * V = V * (S * (S⁻¹ + σ • V)) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.mul_add, Matrix.mul_nonsing_inv _ (S.isUnit_iff_isUnit_det.mp hS), Matrix.mul_smul,
      Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  have hunit1 : IsUnit (1 + σ • V * S) := by rw [hfac]; exact hPrec.mul hS
  refine hunit1.mul_left_cancel ?_
  calc (1 + σ • V * S) * (((1 + σ • V * S)⁻¹ * V) * S)
      = ((1 + σ • V * S) * (1 + σ • V * S)⁻¹) * (V * S) := by simp only [Matrix.mul_assoc]
    _ = V * S := by
      rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit1), Matrix.one_mul]
    _ = V * (S * ((S⁻¹ + σ • V) * (S⁻¹ + σ • V)⁻¹)) := by
      rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hPrec), Matrix.mul_one]
    _ = (V * (S * (S⁻¹ + σ • V))) * (S⁻¹ + σ • V)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (1 + σ • V * S) * (V * (S⁻¹ + σ • V)⁻¹) := by rw [← hcomm, Matrix.mul_assoc]

/-- Scalar-rescaled precision inverse identity `σ • (S⁻¹ + σ • V)⁻¹ = (V + σ⁻¹ • S⁻¹)⁻¹` for
`σ ≠ 0`. -/
theorem smul_inv_add_eq_inv_add_smul_inv (S V : Matrix ι ι ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    σ • (S⁻¹ + σ • V)⁻¹ = (V + σ⁻¹ • S⁻¹)⁻¹ := by
  have hsum : V + σ⁻¹ • S⁻¹ = σ⁻¹ • (S⁻¹ + σ • V) := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hσ, one_smul, add_comm]
  rw [hsum]
  by_cases hdet : IsUnit (S⁻¹ + σ • V).det
  · let u : ℝˣ := Units.mk0 σ⁻¹ (inv_ne_zero hσ)
    simpa [u, Units.smul_def, inv_inv] using (Matrix.inv_smul' (S⁻¹ + σ • V) u hdet).symm
  · have hdet' : ¬IsUnit (σ⁻¹ • (S⁻¹ + σ • V)).det := by
      rw [Matrix.det_smul, IsUnit.mul_iff]; exact fun h ↦ hdet h.2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet', smul_zero]

end MatrixPencilIdentities

/-! ### Whittle's risk-sensitive Gaussian expectation -/

section WhittleExpectation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma shifted_quadratic_eq_blockQuadraticForm {S V : Matrix ι ι ℝ}
    (z v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hV : V.IsSymm) (w : EuclideanSpace ℝ ι) :
    (1 / 2 : ℝ) * ⟪w, S⁻¹.toEuclideanLin w⟫_ℝ +
        σ * ((1 / 2 : ℝ) * ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ + ⟪v, z + w⟫_ℝ + vbar) =
      blockQuadraticForm (2 * σ * vbar) (σ • v) (σ • v) (S⁻¹ + σ • V) (σ • V) (σ • V) w z := by
  have hVzw : ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ =
      ⟪w, V.toEuclideanLin w⟫_ℝ + 2 * ⟪w, V.toEuclideanLin z⟫_ℝ + ⟪z, V.toEuclideanLin z⟫_ℝ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right,
      inner_toEuclideanLin_comm_of_isSymm hV z w]; ring
  rw [blockQuadraticForm_apply, hVzw, inner_add_right, real_inner_smul_left, real_inner_smul_left]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    inner_add_right, real_inner_smul_right]; ring

private lemma multivariateGaussianPDFReal_zero_mul_exp_shift_eq {S V : Matrix ι ι ℝ}
    (z v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hV : V.IsSymm) :
    (fun w : EuclideanSpace ℝ ι ↦
        TauCeti.Probability.multivariateGaussianPDFReal 0 S w •
          Real.exp (-σ * ((1 / 2 : ℝ) * ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ +
            ⟪v, z + w⟫_ℝ + vbar))) =
      fun w ↦ ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-blockQuadraticForm (2 * σ * vbar) (σ • v) (σ • v)
          (S⁻¹ + σ • V) (σ • V) (σ • V) w z) := by
  ext w; rw [smul_eq_mul, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only; rw [sub_zero, mul_assoc, ← Real.exp_add]; congr 2
  linarith [shifted_quadratic_eq_blockQuadraticForm (S := S) z v vbar σ hV w]

/-- Integrability of `w ↦ exp (-σ * ((1/2) * ⟪z + w, V (z + w)⟫ + ⟪v, z + w⟫ + vbar))` under
`multivariateGaussian 0 S` when `S.PosDef`, `V.IsSymm`, and `(S⁻¹ + σ • V).PosDef`. -/
@[fun_prop]
theorem integrable_exp_neg_mul_quadratic_shift_multivariateGaussian {S V : Matrix ι ι ℝ}
    (z v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hS : S.PosDef) (hV : V.IsSymm)
    (hPrec : (S⁻¹ + σ • V).PosDef) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
      Real.exp (-σ * ((1 / 2 : ℝ) * ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ +
        ⟪v, z + w⟫_ℝ + vbar))) (multivariateGaussian 0 S) := by
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S)),
    multivariateGaussianPDFReal_zero_mul_exp_shift_eq z v vbar σ hV]
  exact (integrable_exp_neg_blockQuadraticForm _ _ _ _ _ hPrec z).const_mul _

/-- **Whittle's shifted Gaussian quadratic expectation formula**:
$$\int \exp\!\left(-\sigma\bigl(\tfrac{1}{2}\langle z+w, V(z+w)\rangle + \langle v, z+w\rangle
+ \bar v\bigr)\right) d\mathcal{N}(0, S)(w)$$
expressed explicitly via `(1 + σ • V * S).det`, `(1 + σ • V * S)⁻¹ * V`, and
`(V + σ⁻¹ • S⁻¹)⁻¹`. -/
theorem integral_exp_neg_mul_quadratic_shift_multivariateGaussian {S V : Matrix ι ι ℝ}
    (z v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hS : S.PosDef) (hV : V.IsSymm)
    (hPrec : (S⁻¹ + σ • V).PosDef) (hσ : σ ≠ 0) :
    ∫ w : EuclideanSpace ℝ ι,
      Real.exp (-σ * ((1 / 2 : ℝ) * ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ +
        ⟪v, z + w⟫_ℝ + vbar)) ∂(multivariateGaussian 0 S) =
    ((1 + σ • V * S).det) ^ (-(1 : ℝ) / 2) *
      Real.exp (-σ * (
        (1 / 2 : ℝ) * ⟪z, ((1 + σ • V * S)⁻¹ * V).toEuclideanLin z⟫_ℝ +
        ⟪v - σ • ((1 + σ • V * S)⁻¹ * V).toEuclideanLin (S.toEuclideanLin v), z⟫_ℝ +
        vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ)) := by
  -- Step 1: rewrite the Gaussian integral as a Lebesgue integral and invoke Jacobson's lemma.
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S).aemeasurable
      (ae_of_all _ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S)),
    multivariateGaussianPDFReal_zero_mul_exp_shift_eq z v vbar σ hV,
    integral_const_mul, integral_exp_neg_blockQuadraticForm _ _ _ _ _ hPrec z,
    sqrt_det_two_pi_smul_inv hPrec]
  -- Step 2: combine the normalization constants into `(1 + σ • V * S).det ^ (-1 / 2)`.
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hdet_eq : c * ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
      (S⁻¹ + σ • V).det ^ (-(1 : ℝ) / 2)) = ((1 + σ • V * S).det) ^ (-(1 : ℝ) / 2) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hpi_cancel : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2pi, neg_div, neg_add_cancel, Real.rpow_zero]
    have hdet_mul : S.det ^ (-(1 : ℝ) / 2) * (S⁻¹ + σ • V).det ^ (-(1 : ℝ) / 2) =
        (S.det * (S⁻¹ + σ • V).det) ^ (-(1 : ℝ) / 2) :=
      (Real.mul_rpow hS.det_pos.le hPrec.det_pos.le).symm
    have hrearr : c * ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
        (S⁻¹ + σ • V).det ^ (-(1 : ℝ) / 2)) =
      ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2)) *
        (S.det ^ (-(1 : ℝ) / 2) * (S⁻¹ + σ • V).det ^ (-(1 : ℝ) / 2)) := by simp only [c]; ring
    rw [hrearr, hpi_cancel, one_mul, hdet_mul, det_mul_inv_add_smul V σ hS.isUnit]
  -- Step 3: simplify the Schur-complement exponent via matrix pencil resolvent identities.
  have hmin_eq :
      blockQuadraticForm (2 * σ * vbar) (σ • v) (σ • v) (S⁻¹ + σ • V) (σ • V) (σ • V)
          (blockQuadraticFormMinimizer (S⁻¹ + σ • V) (σ • V) (σ • v) z) z =
        σ * ((1 / 2 : ℝ) * ⟪z, ((1 + σ • V * S)⁻¹ * V).toEuclideanLin z⟫_ℝ +
          ⟪v - σ • ((1 + σ • V * S)⁻¹ * V).toEuclideanLin (S.toEuclideanLin v), z⟫_ℝ +
          vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ) := by
    rw [blockQuadraticForm_minimizer_eq _ _ _ _ _ hPrec.isHermitian.isSymm hPrec.isUnit z]
    have h1 : ⟪σ • v, (S⁻¹ + σ • V)⁻¹.toEuclideanLin (σ • v)⟫_ℝ =
        σ * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right,
        ← smul_inv_add_eq_inv_add_smul_inv S V hσ, map_smul, LinearMap.smul_apply,
        real_inner_smul_right]
    have h2 : ⟪σ • v - (σ • V)ᵀ.toEuclideanLin ((S⁻¹ + σ • V)⁻¹.toEuclideanLin (σ • v)), z⟫_ℝ =
        σ * ⟪v - σ • ((1 + σ • V * S)⁻¹ * V).toEuclideanLin (S.toEuclideanLin v), z⟫_ℝ := by
      rw [Matrix.transpose_smul, hV.eq, map_smul, map_smul, LinearMap.smul_apply, map_smul,
        smul_smul, ← toEuclideanLin_mul_apply,
        ← one_add_smul_mul_inv_mul_mul_eq V σ hS.isUnit hPrec.isUnit,
        toEuclideanLin_mul_apply, ← smul_smul σ σ, ← smul_sub, real_inner_smul_left]
    have h3 : ⟪z, (σ • V - (σ • V)ᵀ * (S⁻¹ + σ • V)⁻¹ * (σ • V)).toEuclideanLin z⟫_ℝ =
        σ * ⟪z, ((1 + σ • V * S)⁻¹ * V).toEuclideanLin z⟫_ℝ := by
      have hmat : σ • V - (σ • V)ᵀ * (S⁻¹ + σ • V)⁻¹ * (σ • V) =
          σ • ((1 + σ • V * S)⁻¹ * V) := by
        rw [Matrix.transpose_smul, hV.eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
          one_add_smul_mul_inv_mul_eq_sub σ hS.isUnit hPrec.isUnit, smul_sub, smul_smul,
          Matrix.mul_assoc]
      rw [hmat, map_smul, LinearMap.smul_apply, real_inner_smul_right]
    rw [h1, h2, h3]; ring
  rw [← mul_assoc, hdet_eq, hmin_eq, neg_mul]

/-- Integrability specialization of
`integrable_exp_neg_mul_quadratic_shift_multivariateGaussian` at `z = 0`. -/
@[fun_prop]
theorem integrable_exp_neg_mul_quadratic_multivariateGaussian_zero {S V : Matrix ι ι ℝ}
    (v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hS : S.PosDef) (hV : V.IsSymm)
    (hPrec : (S⁻¹ + σ • V).PosDef) :
    Integrable (fun w : EuclideanSpace ℝ ι ↦
      Real.exp (-σ * ((1 / 2 : ℝ) * ⟪w, V.toEuclideanLin w⟫_ℝ + ⟪v, w⟫_ℝ + vbar)))
      (multivariateGaussian 0 S) := by
  simpa only [zero_add] using
    integrable_exp_neg_mul_quadratic_shift_multivariateGaussian 0 v vbar σ hS hV hPrec

/-- Zero-shift specialization (`z = 0`) of
`integral_exp_neg_mul_quadratic_shift_multivariateGaussian`. -/
theorem integral_exp_neg_mul_quadratic_multivariateGaussian_zero {S V : Matrix ι ι ℝ}
    (v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hS : S.PosDef) (hV : V.IsSymm)
    (hPrec : (S⁻¹ + σ • V).PosDef) (hσ : σ ≠ 0) :
    ∫ w : EuclideanSpace ℝ ι,
      Real.exp (-σ * ((1 / 2 : ℝ) * ⟪w, V.toEuclideanLin w⟫_ℝ + ⟪v, w⟫_ℝ + vbar))
      ∂(multivariateGaussian 0 S) =
    ((1 + σ • V * S).det) ^ (-(1 : ℝ) / 2) *
      Real.exp (-σ * (vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ)) := by
  simpa only [zero_add, inner_zero_left, inner_zero_right, mul_zero, add_zero] using
    integral_exp_neg_mul_quadratic_shift_multivariateGaussian 0 v vbar σ hS hV hPrec hσ

/-- Risk-sensitive certainty-equivalent (log-expectation) identity for the shifted Gaussian
quadratic integral. -/
theorem neg_inv_mul_log_integral_exp_neg_mul_quadratic_shift_multivariateGaussian
    {S V : Matrix ι ι ℝ} (z v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hS : S.PosDef)
    (hV : V.IsSymm) (hPrec : (S⁻¹ + σ • V).PosDef) (hσ : σ ≠ 0) :
    -σ⁻¹ * Real.log (∫ w : EuclideanSpace ℝ ι,
        Real.exp (-σ * ((1 / 2 : ℝ) * ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ +
          ⟪v, z + w⟫_ℝ + vbar)) ∂(multivariateGaussian 0 S)) =
      σ⁻¹ * Real.log (((1 + σ • V * S).det) ^ ((1 : ℝ) / 2)) +
        (1 / 2 : ℝ) * ⟪z, ((1 + σ • V * S)⁻¹ * V).toEuclideanLin z⟫_ℝ +
        ⟪v - σ • ((1 + σ • V * S)⁻¹ * V).toEuclideanLin (S.toEuclideanLin v), z⟫_ℝ +
        vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ := by
  have hdet_pos : 0 < (1 + σ • V * S).det := det_one_add_smul_mul_pos σ hS hPrec
  have hrpow_pos : 0 < ((1 + σ • V * S).det) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hdet_pos _
  rw [integral_exp_neg_mul_quadratic_shift_multivariateGaussian z v vbar σ hS hV hPrec hσ,
    Real.log_mul hrpow_pos.ne' (Real.exp_pos _).ne', Real.log_rpow hdet_pos,
    Real.log_rpow hdet_pos, Real.log_exp]
  have hcancel : σ⁻¹ * σ = 1 := inv_mul_cancel₀ hσ
  set E : ℝ := (1 / 2 : ℝ) * ⟪z, ((1 + σ • V * S)⁻¹ * V).toEuclideanLin z⟫_ℝ +
    ⟪v - σ • ((1 + σ • V * S)⁻¹ * V).toEuclideanLin (S.toEuclideanLin v), z⟫_ℝ +
    vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ
  have hsplit : -σ⁻¹ * (-(1 : ℝ) / 2 * Real.log (1 + σ • V * S).det + -σ * E) =
      σ⁻¹ * ((1 : ℝ) / 2 * Real.log (1 + σ • V * S).det) + (σ⁻¹ * σ) * E := by ring
  rw [hsplit, hcancel, one_mul]; simp only [E]; ring

/-- Risk-sensitive certainty-equivalent (log-expectation) identity at `z = 0`. -/
theorem neg_inv_mul_log_integral_exp_neg_mul_quadratic_multivariateGaussian_zero
    {S V : Matrix ι ι ℝ} (v : EuclideanSpace ℝ ι) (vbar σ : ℝ) (hS : S.PosDef) (hV : V.IsSymm)
    (hPrec : (S⁻¹ + σ • V).PosDef) (hσ : σ ≠ 0) :
    -σ⁻¹ * Real.log (∫ w : EuclideanSpace ℝ ι,
        Real.exp (-σ * ((1 / 2 : ℝ) * ⟪w, V.toEuclideanLin w⟫_ℝ + ⟪v, w⟫_ℝ + vbar))
        ∂(multivariateGaussian 0 S)) =
      σ⁻¹ * Real.log (((1 + σ • V * S).det) ^ ((1 : ℝ) / 2)) +
        vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ := by
  simpa only [zero_add, inner_zero_left, inner_zero_right, mul_zero, add_zero] using
    neg_inv_mul_log_integral_exp_neg_mul_quadratic_shift_multivariateGaussian
      0 v vbar σ hS hV hPrec hσ

end WhittleExpectation

/-! ### Section 5: Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma fin_two_sq_sum_pos {c₁ c₂ a b : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hab : a ≠ 0 ∨ b ≠ 0) : 0 < c₁ * a ^ 2 + c₂ * b ^ 2 := by
  rcases hab with ha | hb
  · exact add_pos_of_pos_of_nonneg (mul_pos hc₁ (sq_pos_of_ne_zero ha))
      (mul_nonneg hc₂.le (sq_nonneg b))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hc₁.le (sq_nonneg a))
      (mul_pos hc₂ (sq_pos_of_ne_zero hb))

private lemma fin_two_posDef_of_quadratic (A : Matrix (Fin 2) (Fin 2) ℝ) (hSymm : A.IsSymm)
    (hpos : ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
      0 < a * (A 0 0 * a + A 0 1 * b) + b * (A 1 0 * a + A 1 1 * b)) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm) ?_
  intro x hx
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
  simpa only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hpos (x 0) (x 1) hne

private lemma coupledCovFinTwo_posDef :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1).PosDef := by
  refine fin_two_posDef_of_quadratic _ (Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp) fun a b hab ↦ ?_
  simp only [Matrix.of_apply, Fin.isValue]; norm_num
  have hsq : 0 ≤ (a + b) ^ 2 := sq_nonneg _
  linarith [fin_two_sq_sum_pos zero_lt_one zero_lt_one hab]

private lemma coupledCovFinTwo_inv :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) / 3 else -(1 : ℝ) / 3 := by
  refine Matrix.inv_eq_left_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.isValue,
      ite_true] <;> norm_num

private lemma coupledPrecFinTwo_posDef (σ : ℝ) (hσ : σ = -(1 / 2 : ℝ) ∨ σ = 1) :
    ((Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)⁻¹ + σ •
      Matrix.of fun i j : Fin 2 ↦
        if i = j then (if i = 0 then (1 : ℝ) / 4 else -(1 : ℝ) / 4) else 1 / 4).PosDef := by
  rw [coupledCovFinTwo_inv]
  refine fin_two_posDef_of_quadratic _ (Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp) fun a b hab ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue]
  rcases hσ with rfl | rfl <;> norm_num
  · have hsq : 0 ≤ 11 * (a - b) ^ 2 := by positivity
    linarith [fin_two_sq_sum_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 8) hab]
  · have hsq : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    linarith [fin_two_sq_sum_pos (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 4) hab]

/-- Positive `Fin 2` witness for `integral_exp_neg_blockQuadraticForm` with a coupled
non-diagonal positive-definite matrix `Qxx` (`Qxx 0 1 ≠ 0`). -/
private theorem exists_integral_exp_neg_blockQuadraticForm_fin_two :
    ∃ (q₀ : ℝ) (qx qy : EuclideanSpace ℝ (Fin 2)) (Qxx Qxy Qyy : Matrix (Fin 2) (Fin 2) ℝ)
      (y : EuclideanSpace ℝ (Fin 2)),
      Qxx.PosDef ∧ Qxx 0 1 ≠ 0 ∧
      ∫ x : EuclideanSpace ℝ (Fin 2),
        Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy x y) ∂volume =
      Real.sqrt (((2 * Real.pi) • Qxx⁻¹).det) *
        Real.exp (-blockQuadraticForm q₀ qx qy Qxx Qxy Qyy
          (blockQuadraticFormMinimizer Qxx Qxy qx y) y) :=
  ⟨1, WithLp.toLp 2 ![1, -1], WithLp.toLp 2 ![2, 1],
    Matrix.of fun i j ↦ if i = j then 2 else 1,
    Matrix.of fun i j ↦ if i ≤ j then 1 else 0,
    Matrix.of fun i j ↦ if i = j then 3 else 1,
    WithLp.toLp 2 ![1, 2], coupledCovFinTwo_posDef, by simp,
    integral_exp_neg_blockQuadraticForm 1 _ _ _ _ coupledCovFinTwo_posDef _⟩

/-- Positive `Fin 2` witness for `integral_exp_neg_mul_quadratic_shift_multivariateGaussian` with
non-diagonal `PosDef` covariance `S`, non-diagonal indefinite symmetric `V`, nonzero `z, v, vbar`,
and both signs `σ = -1 / 2 < 0` and `σ = 1 > 0`. -/
private theorem exists_integral_exp_neg_mul_quadratic_shift_multivariateGaussian_fin_two :
    ∃ (S V : Matrix (Fin 2) (Fin 2) ℝ) (z v : EuclideanSpace ℝ (Fin 2)) (vbar : ℝ),
      S.PosDef ∧ S 0 1 ≠ 0 ∧ V.IsSymm ∧ V 0 1 ≠ 0 ∧
      (∀ σ ∈ ({-(1 / 2 : ℝ), (1 : ℝ)} : Set ℝ),
        σ ≠ 0 ∧ (S⁻¹ + σ • V).PosDef ∧
        ∫ w : EuclideanSpace ℝ (Fin 2),
          Real.exp (-σ * ((1 / 2 : ℝ) * ⟪z + w, V.toEuclideanLin (z + w)⟫_ℝ +
            ⟪v, z + w⟫_ℝ + vbar)) ∂(multivariateGaussian 0 S) =
        ((1 + σ • V * S).det) ^ (-(1 : ℝ) / 2) *
          Real.exp (-σ * (
            (1 / 2 : ℝ) * ⟪z, ((1 + σ • V * S)⁻¹ * V).toEuclideanLin z⟫_ℝ +
            ⟪v - σ • ((1 + σ • V * S)⁻¹ * V).toEuclideanLin (S.toEuclideanLin v), z⟫_ℝ +
            vbar - (1 / 2 : ℝ) * ⟪v, (V + σ⁻¹ • S⁻¹)⁻¹.toEuclideanLin v⟫_ℝ))) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then (1 : ℝ) / 4 else -(1 : ℝ) / 4) else 1 / 4
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hS : S.PosDef := coupledCovFinTwo_posDef
  have hV : V.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [V]
  refine ⟨S, V, z, v, 3, hS, by simp [S], hV, by simp [V], fun σ hσ ↦ ?_⟩
  rcases hσ with rfl | rfl
  · have hPrec := coupledPrecFinTwo_posDef (-(1 / 2 : ℝ)) (Or.inl rfl)
    exact ⟨by norm_num, hPrec,
      integral_exp_neg_mul_quadratic_shift_multivariateGaussian z v 3 (-(1 / 2 : ℝ))
        hS hV hPrec (by norm_num)⟩
  · have hPrec := coupledPrecFinTwo_posDef 1 (Or.inr rfl)
    exact ⟨one_ne_zero, hPrec,
      integral_exp_neg_mul_quadratic_shift_multivariateGaussian z v 3 1 hS hV hPrec one_ne_zero⟩

/-- Sharpness counterexample: whenever `ι` is nonempty and `(-Q).PosSemidef`,
`x ↦ exp (-(1/2) * ⟪x, Q x⟫)` is bounded below by `1` and hence not Lebesgue integrable. -/
theorem not_integrable_exp_neg_half_inner_of_neg_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {Q : Matrix ι ι ℝ} (hQ : (-Q).PosSemidef) :
    ¬ Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ)) volume := by
  intro hint
  have hbound : ∀ x : EuclideanSpace ℝ ι,
      ‖(1 : ℝ)‖ ≤ ‖Real.exp (-(1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ)‖ := by
    intro x
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.one_le_exp_iff, neg_mul, Right.nonneg_neg_iff]
    have hnn : 0 ≤ ⟪x, (-Q).toEuclideanLin x⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x.ofLp
    have hneg : ⟪x, Q.toEuclideanLin x⟫_ℝ ≤ 0 := by
      simpa only [map_neg, LinearMap.neg_apply, inner_neg_right, Left.nonneg_neg_iff] using hnn
    linarith
  have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ ι)) :=
    (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
      (hint.mono aestronglyMeasurable_const (ae_of_all _ hbound))
  have hnt : Nontrivial (EuclideanSpace ℝ ι) :=
    let ⟨i⟩ := ‹Nonempty ι›
    ⟨⟨0, EuclideanSpace.single i 1, fun h ↦ by
      have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) h; simp at hi⟩⟩
  exact hfin.measure_univ_lt_top.ne (measure_univ_of_isAddLeftInvariant volume)

/-- Concrete sharpness counterexample on `Fin 2` at `Q = 0`: the integral diverges because the
integrand is identically `1` on `ℝ²`. -/
private theorem not_integrable_exp_neg_half_inner_zero_fin_two :
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, (0 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x⟫_ℝ)) volume :=
  not_integrable_exp_neg_half_inner_of_neg_posSemidef
    (by rw [neg_zero]; exact Matrix.PosSemidef.zero)

/-- Concrete sharpness counterexample on `Fin 2` at `Q = -1`: the integrand grows exponentially
and is not Lebesgue integrable. -/
private theorem not_integrable_exp_neg_half_inner_neg_one_fin_two :
    ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-(1 / 2 : ℝ) * ⟪x, (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x⟫_ℝ))
      volume :=
  not_integrable_exp_neg_half_inner_of_neg_posSemidef (by rw [neg_neg]; exact Matrix.PosSemidef.one)

/-- Rank-one positive semidefinite sharpness counterexample on `Fin 2`: even when `Q.PosSemidef`,
if `Q = diag(1, 0)` fails positive definiteness, `x ↦ exp (-(1/2) * ⟪x, Q x⟫)` is not Lebesgue
integrable on `ℝ²`. -/
private theorem not_integrable_exp_neg_half_inner_rank_one_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
    Q.PosSemidef ∧ ¬ Q.PosDef ∧
      ¬ Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.exp (-(1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ)) volume := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hQ_eq : Q = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ_psd : Q.PosSemidef :=
    hQ_eq ▸ Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hQ_not_pd : ¬ Q.PosDef := fun hpd ↦ by
    have hdet := hpd.det_pos; rw [hQ_eq, Matrix.det_diagonal] at hdet
    norm_num [Fin.prod_univ_two] at hdet
  refine ⟨hQ_psd, hQ_not_pd, fun hint ↦ ?_⟩
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2))
      (volume.prod volume) := by
    refine ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hint).congr
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp [e, dotProduct, Matrix.mulVec, Fin.sum_univ_two, pow_two]
  obtain ⟨a, ha⟩ := hint_prod.prod_right_ae.exists
  dsimp only at ha
  exact ((integrable_const_iff_isFiniteMeasure (Real.exp_pos _).ne').mp ha).measure_univ_lt_top.ne
    (measure_univ_of_isAddLeftInvariant volume)

end Witnesses

end PaperLib.ProbabilityTheory
