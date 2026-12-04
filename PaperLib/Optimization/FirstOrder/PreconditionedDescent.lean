/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.DescentRecurrence
import PaperLib.Optimization.FirstOrder.FrankWolfeVanishing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Hessian

/-!
# Second-Order Hessian Bridges and Preconditioned Gradient Descent

This module connects the coordinate Hessian matrix `Optimization.hessianMatrix` on
`EuclideanSpace ℝ ι` with `fderiv ℝ (gradient F)`, `TauCeti.hessianOperator`, `L`-smoothness
(`TauCeti.HasLipschitzGrad`), strong convexity (`StrongConvexOn`), and the Polyak–Łojasiewicz
gradient inequality, and develops preconditioned gradient descent and inexact Newton iterations:

1. **Second-order Hessian bridges**:
   - `Optimization.toEuclideanLin_hessianMatrix_eq_fderiv_gradient` and
     `Optimization.hessianMatrix_eq_hessianOperator` identify the linear map of
     `hessianMatrix F w` with `fderiv ℝ (gradient F) w` and `TauCeti.hessianOperator F w`.
   - Loewner-order (`MatrixOrder`) helpers `Optimization.mul_norm_sq_le_inner_toEuclideanLin`,
     `Optimization.norm_toEuclideanLin_le_of_le_smul_one`, and
     `Optimization.l2_opNorm_le_of_nonneg_of_le_smul_one`.
   - `Optimization.hasLipschitzGrad_of_hessianMatrix_bounds` and
     `Optimization.hasLipschitzGrad_of_hessianMatrix_Icc` deduce `TauCeti.HasLipschitzGrad` from
     uniform Loewner Hessian bounds.
   - `Optimization.strongConvexOn_of_hessianMatrix_ge` deduces `StrongConvexOn Set.univ μ F` from
     `μ • 1 ≤ hessianMatrix F w`.
   - `Optimization.two_mul_sub_le_norm_gradient_sq_of_strongConvexOn` and
     `Optimization.two_mul_sub_le_norm_gradient_sq_of_hessianMatrix_ge` prove the
     Polyak–Łojasiewicz inequality `2 * μ * (F w - F y) ≤ ‖g w‖ ^ 2`.
   - `Optimization.existsUnique_isMinOn_univ_of_strongConvexOn` specializes unique minimizer
     existence to unconstrained strongly convex objectives on `EuclideanSpace ℝ ι`.
2. **Preconditioned gradient descent and inexact Newton convergence**:
   - `Optimization.precondDescentStep` and `Optimization.precondDescentIter` with `_def`,
     `_zero_step`, `_zero_matrix`, `_zero`, and `_succ` APIs.
   - `Optimization.precondDescentStep_le` (one-step smooth preconditioned descent lemma).
   - `Optimization.precondDescentIter_sub_le_pow_of_strongConvexOn` and
     `Optimization.precondDescentIter_sub_le_pow` (global linear convergence under strong convexity
     or uniform Hessian bounds).
   - `Optimization.avg_norm_gradient_sq_precondDescentIter_le` and
     `Optimization.tendsto_avg_norm_gradient_sq_precondDescentIter` (nonconvex `O(1 / T)` average
     squared-gradient decay).
   - `Optimization.norm_precondNewtonStep_sub_sq_le_opNorm`,
     `Optimization.norm_precondNewtonStep_sub_sq_le`, and
     `Optimization.norm_precondNewtonIter_sub_sq_le_half_pow` (local linear contraction of inexact
     unit-step Newton iterations under `PaperLib.Optimization.HasLipschitzHessian`).
3. **Concrete witnesses**:
   - `Optimization.exists_precondDescent_quadratic_witness_fin2` (`Fin 2` quadratic witness with
     inexact diagonal preconditioner verifying global and local convergence).
   - `Optimization.exists_precondDescent_divergence_witness_fin1` (`Fin 1` sharpness witness
     showing geometric divergence `‖w_k‖ = 2 ^ k * ‖w₀‖` when `α = 3 > μ₁ / (μ₂ ^ 2 * L)`).

## Main declarations

- `Optimization.toEuclideanLin_hessianMatrix_eq_fderiv_gradient`,
  `Optimization.hessianMatrix_eq_hessianOperator`,
  `Optimization.hasLipschitzGrad_of_hessianMatrix_bounds`,
  `Optimization.hasLipschitzGrad_of_hessianMatrix_Icc`,
  `Optimization.strongConvexOn_of_hessianMatrix_ge`,
  `Optimization.two_mul_sub_le_norm_gradient_sq_of_strongConvexOn`,
  `Optimization.two_mul_sub_le_norm_gradient_sq_of_hessianMatrix_ge`,
  `Optimization.existsUnique_isMinOn_univ_of_strongConvexOn`.
- `Optimization.precondDescentStep`, `Optimization.precondDescentStep_def`,
  `Optimization.precondDescentStep_zero_step`, `Optimization.precondDescentStep_zero_matrix`,
  `Optimization.precondDescentIter`, `Optimization.precondDescentIter_def`,
  `Optimization.precondDescentIter_zero`, `Optimization.precondDescentIter_succ`,
  `Optimization.mul_norm_sq_le_inner_toEuclideanLin`,
  `Optimization.norm_toEuclideanLin_le_of_le_smul_one`,
  `Optimization.l2_opNorm_le_of_nonneg_of_le_smul_one`,
  `Optimization.precondDescentStep_le`,
  `Optimization.precondDescentIter_sub_le_pow_of_strongConvexOn`,
  `Optimization.precondDescentIter_sub_le_pow`,
  `Optimization.avg_norm_gradient_sq_precondDescentIter_le`,
  `Optimization.tendsto_avg_norm_gradient_sq_precondDescentIter`,
  `Optimization.norm_precondNewtonStep_sub_sq_le_opNorm`,
  `Optimization.norm_precondNewtonStep_sub_sq_le`,
  `Optimization.norm_precondNewtonIter_sub_sq_le_half_pow`.
- `Optimization.exists_precondDescent_quadratic_witness_fin2`,
  `Optimization.exists_precondDescent_divergence_witness_fin1`.
-/

@[expose] public section

open Filter Matrix Set
open PaperLib.Optimization.FirstOrder (hasGradientAt_iff_hasFDerivAt_innerSL)
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace Topology

namespace Optimization

/-! ### 1. Second-order Hessian bridges and Loewner-order operator bounds -/

section MatrixOrderHelpers

private lemma isSymm_of_le_smul_one {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ} {μ₂ : ℝ}
    (hA : A ≤ μ₂ • (1 : Matrix ι ι ℝ)) : A.IsSymm := by
  have hHerm : (μ₂ • (1 : Matrix ι ι ℝ) - A).IsHermitian := ((Matrix.le_iff).1 hA).isHermitian
  have hsym := hHerm.isSymm.eq
  ext i j
  have hij := congr_fun (congr_fun hsym i) j
  simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at hij
  by_cases h : i = j
  · subst h; rfl
  · have hji : j ≠ i := Ne.symm h
    simp only [h, hji, ↓reduceIte, mul_zero, zero_sub] at hij
    exact neg_inj.1 hij

private lemma posDef_of_pos_smul_one_le {ι : Type*} [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {μ₁ : ℝ}
    (hμ₁ : 0 < μ₁) (hA : μ₁ • (1 : Matrix ι ι ℝ) ≤ A) : A.PosDef := by
  classical
  have := Fintype.ofFinite ι
  have hpsd : (A - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef := (Matrix.le_iff).1 hA
  have hsym : A.IsSymm := by
    have hHerm := hpsd.isHermitian.eq
    ext i j
    have hij := congr_fun (congr_fun hHerm i) j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, star_trivial, smul_eq_mul] at hij
    by_cases h : i = j
    · subst h; rfl
    · have hji : j ≠ i := Ne.symm h
      simp only [h, hji, ↓reduceIte, mul_zero, sub_zero] at hij
      exact hij
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.2 hsym)
    fun x hx ↦ ?_
  have hquad := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  have hx_pos : 0 < x ⬝ᵥ x := by
    by_contra hle
    push Not at hle
    have hx_nonneg : 0 ≤ x ⬝ᵥ x :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have h0 : x ⬝ᵥ x = 0 := le_antisymm hle hx_nonneg
    apply hx
    ext i
    have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (x j)) |>.1 h0
      i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 hi
  exact (mul_pos hμ₁ hx_pos).trans_le hquad

end MatrixOrderHelpers

section HessianBridges

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_ofLp_smul_single_vec (v : EuclideanSpace ℝ ι) :
    ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by
  ext i
  simp [Pi.single_apply]

private lemma toEuclideanCLM_apply_self (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A v = A.toEuclideanLin v := rfl

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_bound (B : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ v : EuclideanSpace ℝ ι, ‖B.toEuclideanLin v‖ ≤ C * ‖v‖) : ‖B‖ ≤ C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ by
    simpa only [toEuclideanCLM_apply_self] using hv v

open scoped Matrix.Norms.L2Operator in
private lemma norm_toEuclideanLin_le_l2_opNorm (B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖B.toEuclideanLin v‖ ≤ ‖B‖ * ‖v‖ := by
  have hop := (Matrix.toEuclideanCLM (𝕜 := ℝ) B).le_opNorm v
  rwa [toEuclideanCLM_apply_self, Matrix.l2_opNorm_toEuclideanCLM] at hop

/-- At a $C^2$ point `w`, the Euclidean linear map of `hessianMatrix F w` coincides with the
Fréchet derivative `fderiv ℝ (gradient F) w`. -/
theorem toEuclideanLin_hessianMatrix_eq_fderiv_gradient {F : EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F w) (v : EuclideanSpace ℝ ι) :
    (hessianMatrix F w).toEuclideanLin v = fderiv ℝ (gradient F) w v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) w :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : (hessianMatrix F w).IsSymm := hessianMatrix_isSymm hF
  ext i
  have hlhs : ((hessianMatrix F w).toEuclideanLin v).ofLp i =
      ∑ j : ι, hessianMatrix F w i j * v.ofLp j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hrhs : (fderiv ℝ (gradient F) w v).ofLp i =
      ∑ j : ι, v.ofLp j * (fderiv ℝ (gradient F) w (EuclideanSpace.single j (1 : ℝ))).ofLp i := by
    conv_lhs => rw [← sum_ofLp_smul_single_vec v]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym_ij : hessianMatrix F w i j = hessianMatrix F w j i :=
    congr_fun (congr_fun hsymm.eq j) i
  rw [hsym_ij, hessianMatrix_eq_fderiv_gradient hdiff j i, mul_comm]

/-- At a $C^2$ point `w`, the Euclidean linear map of `hessianMatrix F w` coincides with
`TauCeti.hessianOperator F w`. -/
theorem hessianMatrix_eq_hessianOperator {F : EuclideanSpace ℝ ι → ℝ}
    {w : EuclideanSpace ℝ ι} (hF : ContDiffAt ℝ 2 F w) (v : EuclideanSpace ℝ ι) :
    (hessianMatrix F w).toEuclideanLin v = TauCeti.hessianOperator F w v := by
  rw [toEuclideanLin_hessianMatrix_eq_fderiv_gradient hF v, TauCeti.fderiv_gradient]

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (A : Matrix ι ι ℝ)
    (u v : EuclideanSpace ℝ ι) :
    ⟪u, A.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  simpa [toEuclideanCLM_apply_self] using Matrix.inner_toEuclideanCLM A u v

/-- Lower Loewner bound `μ₁ • 1 ≤ A` yields the quadratic coercivity inequality
`μ₁ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
theorem mul_norm_sq_le_inner_toEuclideanLin {A : Matrix ι ι ℝ} {μ₁ : ℝ}
    (hA : μ₁ • (1 : Matrix ι ι ℝ) ≤ A) (v : EuclideanSpace ℝ ι) :
    μ₁ * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  have hpsd : (A - μ₁ • (1 : Matrix ι ι ℝ)).PosSemidef := (Matrix.le_iff).1 hA
  have hquad := hpsd.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec, ← hnorm_sq]
  exact hquad

private lemma inner_toEuclideanLin_le_of_le_smul_one {A : Matrix ι ι ℝ} {μ₂ : ℝ}
    (hA : A ≤ μ₂ • (1 : Matrix ι ι ℝ)) (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫_ℝ ≤ μ₂ * ‖v‖ ^ 2 := by
  have hpsd : (μ₂ • (1 : Matrix ι ι ℝ) - A).PosSemidef := (Matrix.le_iff).1 hA
  have hquad := hpsd.dotProduct_mulVec_nonneg v.ofLp
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  have hnorm_sq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec, ← hnorm_sq]
  exact hquad

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_of_abs_smul_one {A : Matrix ι ι ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlo : -(L • (1 : Matrix ι ι ℝ)) ≤ A) (hhi : A ≤ L • (1 : Matrix ι ι ℝ)) :
    ‖A‖ ≤ L := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  set T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsym : ∀ u v : EuclideanSpace ℝ ι, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ := fun u v ↦ by
    have hA_symm : A.IsSymm := isSymm_of_le_smul_one hhi
    simp only [T, toEuclideanCLM_apply_self]
    rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct_mulVec,
      inner_toEuclideanLin_eq_dotProduct_mulVec]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hA_symm.apply j i]
    ring
  have hquad_abs : ∀ v : EuclideanSpace ℝ ι, |⟪T v, v⟫_ℝ| ≤ L * ‖v‖ ^ 2 := fun v ↦ by
    have hlow : -(L * ‖v‖ ^ 2) ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
      have hneg := mul_norm_sq_le_inner_toEuclideanLin (μ₁ := -L) (by simpa [neg_smul] using hlo) v
      linarith
    have hupp : ⟪v, A.toEuclideanLin v⟫_ℝ ≤ L * ‖v‖ ^ 2 :=
      inner_toEuclideanLin_le_of_le_smul_one hhi v
    rw [real_inner_comm] at hlow hupp
    exact abs_le.2 ⟨hlow, hupp⟩
  refine ContinuousLinearMap.opNorm_le_bound T hL fun u ↦ ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]
    exact mul_nonneg hL (norm_nonneg u)
  · have hu : u ≠ 0 := fun h0 ↦ hTu (by rw [h0, map_zero])
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.2 hTu
    let a : EuclideanSpace ℝ ι := ‖T u‖ • u
    let b : EuclideanSpace ℝ ι := ‖u‖ • T u
    have ha_norm : ‖a‖ = ‖T u‖ * ‖u‖ := by
      simp [a, norm_smul]
    have hb_norm : ‖b‖ = ‖u‖ * ‖T u‖ := by
      simp [b, norm_smul]
    have hpol : 4 * ⟪T a, b⟫_ℝ = ⟪T (a + b), a + b⟫_ℝ - ⟪T (a - b), a - b⟫_ℝ := by
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
      rw [hsym b a, real_inner_comm b (T a)]
      ring
    have hTab : ⟪T a, b⟫_ℝ = ‖u‖ * ‖T u‖ ^ 3 := by
      simp only [a, b, map_smul, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      ring
    have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 * ‖u‖ ^ 2 * ‖T u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, ha_norm, hb_norm]
      ring
    have hbound : 4 * (‖u‖ * ‖T u‖ ^ 3) ≤ 4 * L * ‖u‖ ^ 2 * ‖T u‖ ^ 2 := by
      have h1 := (abs_le.1 (hquad_abs (a + b))).2
      have h2 := (abs_le.1 (hquad_abs (a - b))).1
      rw [← hTab, hpol]
      nlinarith [hpar]
    have hpos_fac : 0 < 4 * ‖u‖ * ‖T u‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left
      (by linarith : (4 * ‖u‖ * ‖T u‖ ^ 2) * ‖T u‖ ≤
        (4 * ‖u‖ * ‖T u‖ ^ 2) * (L * ‖u‖)) hpos_fac) le_rfl]

/-- Under `0 ≤ μ₂`, `0 ≤ A`, and `A ≤ μ₂ • 1` in the Loewner order, the Euclidean `L²` operator
norm of `A` is at most `μ₂`. -/
theorem l2_opNorm_le_of_nonneg_of_le_smul_one {A : Matrix ι ι ℝ} {μ₂ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hA0 : 0 ≤ A) (hA : A ≤ μ₂ • (1 : Matrix ι ι ℝ)) :
    (open scoped Matrix.Norms.L2Operator in ‖A‖) ≤ μ₂ := by
  have hneg : -(μ₂ • (1 : Matrix ι ι ℝ)) ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosSemidef.one.smul hμ₂
  exact l2_opNorm_le_of_abs_smul_one hμ₂ (hneg.trans hA0) hA

/-- Under `0 ≤ μ₂`, `0 ≤ A`, and `A ≤ μ₂ • 1` in the Loewner order,
`‖A.toEuclideanLin v‖ ≤ μ₂ * ‖v‖`. -/
theorem norm_toEuclideanLin_le_of_le_smul_one {A : Matrix ι ι ℝ} {μ₂ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hA0 : 0 ≤ A) (hA : A ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (v : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin v‖ ≤ μ₂ * ‖v‖ :=
  (norm_toEuclideanLin_le_l2_opNorm A v).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_le_of_nonneg_of_le_smul_one hμ₂ hA0 hA)
      (norm_nonneg v))

/-- A $C^2$ function `F : EuclideanSpace ℝ ι → ℝ` whose Hessian matrix satisfies
`-(L • 1) ≤ hessianMatrix F w ≤ L • 1` (`0 ≤ L`) everywhere has `L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_of_hessianMatrix_bounds {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) {L : ℝ} (hL : 0 ≤ L)
    (hbd : ∀ w : EuclideanSpace ℝ ι,
      -(L • (1 : Matrix ι ι ℝ)) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ L • (1 : Matrix ι ι ℝ)) :
    TauCeti.HasLipschitzGrad L F (gradient F) := by
  rw [PaperLib.Optimization.hasLipschitzGrad_gradient_iff]
  refine ⟨hL, hF.differentiable (by norm_num), fun x y ↦ ?_⟩
  have hderiv : ∀ w : EuclideanSpace ℝ ι,
      HasFDerivAt (gradient F) (TauCeti.hessianOperator F w) w := fun w ↦
    (hF.contDiffAt).hasFDerivAt_gradient
  have hnorm : ∀ w ∈ Set.univ, ‖TauCeti.hessianOperator F w‖ ≤ L := fun w _ ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hL fun v ↦ ?_
    rw [← hessianMatrix_eq_hessianOperator hF.contDiffAt v]
    exact (norm_toEuclideanLin_le_l2_opNorm (hessianMatrix F w) v).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_le_of_abs_smul_one hL (hbd w).1 (hbd w).2)
        (norm_nonneg v))
  simpa only [norm_sub_rev (gradient F x) (gradient F y), norm_sub_rev x y] using
    convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w _ ↦ (hderiv w).hasFDerivWithinAt) hnorm (Set.mem_univ y) (Set.mem_univ x)

/-- Corollary of `hasLipschitzGrad_of_hessianMatrix_bounds` for two-sided Loewner bounds
`μ • 1 ≤ hessianMatrix F w ≤ L • 1` with `0 ≤ μ` and `0 ≤ L`. -/
theorem hasLipschitzGrad_of_hessianMatrix_Icc {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hbd : ∀ w : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ L • (1 : Matrix ι ι ℝ)) :
    TauCeti.HasLipschitzGrad L F (gradient F) := by
  refine hasLipschitzGrad_of_hessianMatrix_bounds hF hL fun w ↦ ⟨?_, (hbd w).2⟩
  have hneg : -(L • (1 : Matrix ι ι ℝ)) ≤ 0 := by
    rw [Matrix.le_iff, zero_sub, neg_neg]
    exact Matrix.PosSemidef.one.smul hL
  have hpos : 0 ≤ μ • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.nonneg_iff_posSemidef]
    exact Matrix.PosSemidef.one.smul hμ
  exact hneg.trans (hpos.trans (hbd w).1)

/-- A $C^2$ function `F : EuclideanSpace ℝ ι → ℝ` satisfying `μ • 1 ≤ hessianMatrix F w`
everywhere is `μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_of_hessianMatrix_ge {F : EuclideanSpace ℝ ι → ℝ}
    (hF : ContDiff ℝ 2 F) {μ : ℝ}
    (hμ : ∀ w : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ hessianMatrix F w) :
    StrongConvexOn Set.univ μ F := by
  rw [strongConvexOn_iff_convex]
  let φ : EuclideanSpace ℝ ι → ℝ := fun w ↦ F w - μ / 2 * ‖w‖ ^ 2
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hφ_deriv : ∀ w : EuclideanSpace ℝ ι,
      HasFDerivAt φ (innerSL ℝ (gradient F w - μ • w)) w := fun w ↦ by
    have hgw : HasFDerivAt F (innerSL ℝ (gradient F w)) w :=
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF_diff w).hasGradientAt
    have hq : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ μ / 2 * ‖z‖ ^ 2)
        ((μ / 2) • (2 • innerSL ℝ w)) w :=
      ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_smul (μ / 2)
    refine (hgw.sub hq).congr_fderiv ?_
    ext v
    simp only [sub_apply, smul_apply, innerSL_apply_apply, inner_sub_left,
      real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
    ring
  have hφ_grad : gradient φ = fun w ↦ gradient F w - μ • w := funext fun w ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hφ_deriv w)).gradient
  have hH_φ : ∀ w : EuclideanSpace ℝ ι,
      HasFDerivAt (gradient φ)
        (TauCeti.hessianOperator F w - μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) w :=
    fun w ↦ by
      rw [hφ_grad]
      exact (hF.contDiffAt).hasFDerivAt_gradient.fun_sub
        (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).hasFDerivAt).const_smul μ)
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun w _ ↦ (hφ_deriv w).differentiableAt) (fun w _ ↦ hH_φ w) fun w _ v ↦ ?_
  have hquad := mul_norm_sq_le_inner_toEuclideanLin (hμ w) v
  rw [hessianMatrix_eq_hessianOperator hF.contDiffAt v, real_inner_comm] at hquad
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- **Polyak–Łojasiewicz (gradient dominance) inequality for strongly convex functions**: on any
real inner product space `E`, if `StrongConvexOn Set.univ μ F` with `0 < μ` and `F` has Fréchet
gradient `g`, then `2 * μ * (F w - F y) ≤ ‖g w‖ ^ 2` for all `w, y : E`. -/
theorem two_mul_sub_le_norm_gradient_sq_of_strongConvexOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {g : E → E} {μ : ℝ}
    (hF : StrongConvexOn Set.univ μ F) (hμ : 0 < μ)
    (hd : ∀ w : E, HasFDerivAt F (innerSL ℝ (g w)) w) (w y : E) :
    2 * μ * (F w - F y) ≤ ‖g w‖ ^ 2 := by
  have htan := hF.add_inner_add_half_le_of_hasFDerivAt (hd w) y
  rw [real_inner_comm] at htan
  have hsq : 0 ≤ ‖μ • (y - w) + g w‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, real_inner_smul_left] at hsq
  have hmul := mul_le_mul_of_nonneg_left htan (mul_pos zero_lt_two hμ).le
  linarith

/-- Euclidean specialization of `two_mul_sub_le_norm_gradient_sq_of_strongConvexOn` for $C^2$
functions with `μ • 1 ≤ hessianMatrix F w`. -/
theorem two_mul_sub_le_norm_gradient_sq_of_hessianMatrix_ge
    {F : EuclideanSpace ℝ ι → ℝ} (hF : ContDiff ℝ 2 F) {μ : ℝ} (hμ : 0 < μ)
    (hhess : ∀ w : EuclideanSpace ℝ ι, μ • (1 : Matrix ι ι ℝ) ≤ hessianMatrix F w)
    (w y : EuclideanSpace ℝ ι) :
    2 * μ * (F w - F y) ≤ ‖gradient F w‖ ^ 2 := by
  have hsc := strongConvexOn_of_hessianMatrix_ge hF hhess
  have hdiff := hF.differentiable (by norm_num)
  exact two_mul_sub_le_norm_gradient_sq_of_strongConvexOn hsc hμ
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hdiff z).hasGradientAt) w y

end HessianBridges

section MinimizerExistence

variable {ι : Type*} [Fintype ι]

/-- **Existence and uniqueness of the global minimizer** for a continuous `μ`-strongly convex
function (`0 < μ`) on `EuclideanSpace ℝ ι` (unconstrained `Set.univ` specialization of
`Optimization.existsUnique_isMinOn_of_strongConvexOn`). -/
theorem existsUnique_isMinOn_univ_of_strongConvexOn
    {F : EuclideanSpace ℝ ι → ℝ} (hF : Continuous F) {μ : ℝ} (hμ : 0 < μ)
    (hsc : StrongConvexOn Set.univ μ F) :
    ∃! wStar : EuclideanSpace ℝ ι, IsMinOn F Set.univ wStar := by
  obtain ⟨wStar, ⟨_, hmin⟩, huniq⟩ := existsUnique_isMinOn_of_strongConvexOn
    Set.univ_nonempty isClosed_univ hF.continuousOn hsc hμ
  exact ⟨wStar, hmin, fun y hy ↦ huniq y ⟨Set.mem_univ y, hy⟩⟩

end MinimizerExistence

/-! ### 2. Preconditioned gradient descent and convergence theorems -/

section PreconditionedDescentDefs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single step of preconditioned gradient descent:
`w - α • A.toEuclideanLin (gradient F w)`. -/
noncomputable def precondDescentStep (F : EuclideanSpace ℝ ι → ℝ) (A : Matrix ι ι ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  w - α • A.toEuclideanLin (gradient F w)

/-- Definitional formula for `Optimization.precondDescentStep`. -/
theorem precondDescentStep_def (F : EuclideanSpace ℝ ι → ℝ) (A : Matrix ι ι ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ ι) :
    precondDescentStep F A α w = w - α • A.toEuclideanLin (gradient F w) := rfl

/-- Zero stepsize leaves `precondDescentStep` fixed at `w`. -/
@[simp, grind =]
theorem precondDescentStep_zero_step (F : EuclideanSpace ℝ ι → ℝ) (A : Matrix ι ι ℝ)
    (w : EuclideanSpace ℝ ι) :
    precondDescentStep F A 0 w = w := by
  simp [precondDescentStep_def]

/-- Zero preconditioner leaves `precondDescentStep` fixed at `w`. -/
@[simp, grind =]
theorem precondDescentStep_zero_matrix (F : EuclideanSpace ℝ ι → ℝ) (α : ℝ)
    (w : EuclideanSpace ℝ ι) :
    precondDescentStep F 0 α w = w := by
  simp [precondDescentStep_def]

/-- Preconditioned gradient descent iterate sequence `w_{k + 1} = w_k - α_k • A_k ∇F(w_k)`. -/
noncomputable def precondDescentIter (F : EuclideanSpace ℝ ι → ℝ) (A : ℕ → Matrix ι ι ℝ)
    (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => w₀
  | k + 1 => precondDescentStep F (A k) (α k) (precondDescentIter F A α w₀ k)

/-- Definitional recursion characterization of `Optimization.precondDescentIter`. -/
theorem precondDescentIter_def (F : EuclideanSpace ℝ ι → ℝ) (A : ℕ → Matrix ι ι ℝ)
    (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    precondDescentIter F A α w₀ k =
      match k with
      | 0 => w₀
      | j + 1 => precondDescentStep F (A j) (α j) (precondDescentIter F A α w₀ j) := by
  cases k <;> rfl

/-- Initial iterate `k = 0` of `Optimization.precondDescentIter`. -/
@[simp, grind =]
theorem precondDescentIter_zero (F : EuclideanSpace ℝ ι → ℝ) (A : ℕ → Matrix ι ι ℝ)
    (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ ι) :
    precondDescentIter F A α w₀ 0 = w₀ := rfl

/-- Inductive step `k + 1` of `Optimization.precondDescentIter`. -/
@[simp, grind =]
theorem precondDescentIter_succ (F : EuclideanSpace ℝ ι → ℝ) (A : ℕ → Matrix ι ι ℝ)
    (α : ℕ → ℝ) (w₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    precondDescentIter F A α w₀ (k + 1) =
      precondDescentStep F (A k) (α k) (precondDescentIter F A α w₀ k) := rfl

end PreconditionedDescentDefs

section PreconditionedDescentTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **One-step preconditioned smooth descent lemma**: if `F` has `L`-Lipschitz gradient (`0 < L`),
the preconditioner satisfies `μ₁ • 1 ≤ A ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`), and
`0 < α ≤ μ₁ / (μ₂ ^ 2 * L)`, then
`F (precondDescentStep F A α w) ≤ F w - α * (μ₁ / 2) * ‖gradient F w‖ ^ 2`. -/
theorem precondDescentStep_le {F : EuclideanSpace ℝ ι → ℝ} {L μ₁ μ₂ α : ℝ}
    {A : Matrix ι ι ℝ} (hF : TauCeti.HasLipschitzGrad L F (gradient F)) (hL : 0 < L)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA_lo : μ₁ • (1 : Matrix ι ι ℝ) ≤ A) (hA_hi : A ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (hα0 : 0 < α) (hα : α ≤ μ₁ / (μ₂ ^ 2 * L)) (w : EuclideanSpace ℝ ι) :
    F (precondDescentStep F A α w) ≤ F w - α * (μ₁ / 2) * ‖gradient F w‖ ^ 2 := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hμ₁₂
  have hA0 : 0 ≤ A := by
    have hpos : 0 ≤ μ₁ • (1 : Matrix ι ι ℝ) := by
      rw [Matrix.nonneg_iff_posSemidef]
      exact Matrix.PosSemidef.one.smul hμ₁.le
    exact hpos.trans hA_lo
  have hdesc := PaperLib.Optimization.HasLipschitzGrad.apply_sub_smul_le hF w
    (A.toEuclideanLin (gradient F w)) α
  have hinner : μ₁ * ‖gradient F w‖ ^ 2 ≤ ⟪gradient F w, A.toEuclideanLin (gradient F w)⟫_ℝ :=
    mul_norm_sq_le_inner_toEuclideanLin hA_lo (gradient F w)
  have hnorm_le : ‖A.toEuclideanLin (gradient F w)‖ ≤ μ₂ * ‖gradient F w‖ :=
    norm_toEuclideanLin_le_of_le_smul_one hμ₂.le hA0 hA_hi (gradient F w)
  have hnorm_sq : ‖A.toEuclideanLin (gradient F w)‖ ^ 2 ≤ μ₂ ^ 2 * ‖gradient F w‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    simpa [mul_pow] using hsq
  have hden_pos : 0 < μ₂ ^ 2 * L := by positivity
  have hα_mul : α * μ₂ ^ 2 * L ≤ μ₁ := by
    have := (le_div_iff₀ hden_pos).1 hα
    linarith
  have hquad_step :
      F (w - α • A.toEuclideanLin (gradient F w)) ≤
        F w - α * μ₁ * ‖gradient F w‖ ^ 2 + L / 2 * α ^ 2 * (μ₂ ^ 2 * ‖gradient F w‖ ^ 2) := by
    have h1 : -α * ⟪gradient F w, A.toEuclideanLin (gradient F w)⟫_ℝ ≤
        -α * (μ₁ * ‖gradient F w‖ ^ 2) := by
      nlinarith [hα0.le, hinner]
    have h2 : L / 2 * α ^ 2 * ‖A.toEuclideanLin (gradient F w)‖ ^ 2 ≤
        L / 2 * α ^ 2 * (μ₂ ^ 2 * ‖gradient F w‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    linarith
  have halg : L / 2 * α ^ 2 * (μ₂ ^ 2 * ‖gradient F w‖ ^ 2) ≤
      α * (μ₁ / 2) * ‖gradient F w‖ ^ 2 := by
    have hnn : 0 ≤ α * ‖gradient F w‖ ^ 2 := mul_nonneg hα0.le (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right hα_mul hnn]
  rw [precondDescentStep_def]
  linarith

/-- **Global linear convergence of preconditioned gradient descent** for `L`-smooth `μ`-strongly
convex objectives: if `μ₁ • 1 ≤ A k ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`) and `0 < α ≤ μ₁ / (μ₂ ^ 2 * L)`,
then `F (w_k) - F wStar ≤ (1 - α * μ * μ₁) ^ k * (F w₀ - F wStar)`. -/
theorem precondDescentIter_sub_le_pow_of_strongConvexOn
    {F : EuclideanSpace ℝ ι → ℝ} {L μ μ₁ μ₂ α : ℝ} {A : ℕ → Matrix ι ι ℝ}
    {wStar w₀ : EuclideanSpace ℝ ι}
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hsc : StrongConvexOn Set.univ μ F)
    (hμ : 0 < μ) (hL : 0 < L)
    (hmin : IsMinOn F Set.univ wStar)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA : ∀ k : ℕ, μ₁ • (1 : Matrix ι ι ℝ) ≤ A k ∧ A k ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (hα0 : 0 < α) (hα : α ≤ μ₁ / (μ₂ ^ 2 * L)) (k : ℕ) :
    F (precondDescentIter F A (fun _ ↦ α) w₀ k) - F wStar ≤
      (1 - α * μ * μ₁) ^ k * (F w₀ - F wStar) := by
  let Δ : ℕ → ℝ := fun j ↦ F (precondDescentIter F A (fun _ ↦ α) w₀ j) - F wStar
  have hΔ : ∀ j ≥ 0, 0 ≤ Δ j := fun j _ ↦ sub_nonneg.2 (hmin (Set.mem_univ _))
  have hstep : ∀ j ≥ 0, (α * μ * μ₁) * Δ j ≤ Δ j - Δ (j + 1) := fun j _ ↦ by
    have hdesc := precondDescentStep_le hF hL hμ₁ hμ₁₂ (hA j).1 (hA j).2 hα0 hα
      (precondDescentIter F A (fun _ ↦ α) w₀ j)
    have hpl := two_mul_sub_le_norm_gradient_sq_of_strongConvexOn hsc hμ hF.hasFDerivAt
      (precondDescentIter F A (fun _ ↦ α) w₀ j) wStar
    have hmul : α * (μ₁ / 2) * (2 * μ * Δ j) ≤
        α * (μ₁ / 2) * ‖gradient F (precondDescentIter F A (fun _ ↦ α) w₀ j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpl (by positivity)
    dsimp only [Δ] at hmul ⊢
    rw [precondDescentIter_succ]
    linarith
  simpa only [Δ, precondDescentIter_zero, Nat.sub_zero] using
    linear_descent_le_pow hΔ hstep (Nat.zero_le k)

/-- Direct $C^2$ Hessian-bounds corollary of `precondDescentIter_sub_le_pow_of_strongConvexOn`
under `μ • 1 ≤ hessianMatrix F w ≤ L • 1` (`0 < μ`, `0 < L`). -/
theorem precondDescentIter_sub_le_pow
    {F : EuclideanSpace ℝ ι → ℝ} {L μ μ₁ μ₂ α : ℝ} {A : ℕ → Matrix ι ι ℝ}
    {wStar w₀ : EuclideanSpace ℝ ι}
    (hF : ContDiff ℝ 2 F) (hμ : 0 < μ) (hL : 0 < L)
    (hhess : ∀ w : EuclideanSpace ℝ ι,
      μ • (1 : Matrix ι ι ℝ) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ L • (1 : Matrix ι ι ℝ))
    (hmin : IsMinOn F Set.univ wStar)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA : ∀ k : ℕ, μ₁ • (1 : Matrix ι ι ℝ) ≤ A k ∧ A k ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (hα0 : 0 < α) (hα : α ≤ μ₁ / (μ₂ ^ 2 * L)) (k : ℕ) :
    F (precondDescentIter F A (fun _ ↦ α) w₀ k) - F wStar ≤
      (1 - α * μ * μ₁) ^ k * (F w₀ - F wStar) :=
  precondDescentIter_sub_le_pow_of_strongConvexOn
    (hasLipschitzGrad_of_hessianMatrix_Icc hF hμ.le hL.le hhess)
    (strongConvexOn_of_hessianMatrix_ge hF fun w ↦ (hhess w).1)
    hμ hL hmin hμ₁ hμ₁₂ hA hα0 hα k

/-- **Nonconvex `O(1 / T)` average squared-gradient bound**: for any `L`-smooth function bounded
below by `fHat`, preconditioned gradient descent with `μ₁ • 1 ≤ A k ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`)
and `0 < α ≤ μ₁ / (μ₂ ^ 2 * L)` satisfies
`(1 / T) * ∑ k < T, ‖gradient F w_k‖ ^ 2 ≤ 2 * (F w₀ - fHat) / (α * μ₁ * T)`. -/
theorem avg_norm_gradient_sq_precondDescentIter_le
    {F : EuclideanSpace ℝ ι → ℝ} {L fHat μ₁ μ₂ α : ℝ} {A : ℕ → Matrix ι ι ℝ}
    (w₀ : EuclideanSpace ℝ ι)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hL : 0 < L) (hfHat : ∀ w : EuclideanSpace ℝ ι, fHat ≤ F w)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA : ∀ k : ℕ, μ₁ • (1 : Matrix ι ι ℝ) ≤ A k ∧ A k ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (hα0 : 0 < α) (hα : α ≤ μ₁ / (μ₂ ^ 2 * L))
    {T : ℕ} (hT : 0 < T) :
    (1 / (T : ℝ)) *
        ∑ k ∈ Finset.range T, ‖gradient F (precondDescentIter F A (fun _ ↦ α) w₀ k)‖ ^ 2 ≤
      2 * (F w₀ - fHat) / (α * μ₁ * T) := by
  let w : ℕ → EuclideanSpace ℝ ι := precondDescentIter F A (fun _ ↦ α) w₀
  have hstep : ∀ k : ℕ, α * (μ₁ / 2) * ‖gradient F (w k)‖ ^ 2 ≤ F (w k) - F (w (k + 1)) :=
    fun k ↦ by
      have hdesc := precondDescentStep_le hF hL hμ₁ hμ₁₂ (hA k).1 (hA k).2 hα0 hα (w k)
      change F (w (k + 1)) ≤ F (w k) - α * (μ₁ / 2) * ‖gradient F (w k)‖ ^ 2 at hdesc
      linarith
  have hsum : ∑ k ∈ Finset.range T, α * (μ₁ / 2) * ‖gradient F (w k)‖ ^ 2 ≤
      ∑ k ∈ Finset.range T, (F (w k) - F (w (k + 1))) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ F (w k)) T] at hsum
  have hlow : F (w 0) - F (w T) ≤ F w₀ - fHat := by
    have := hfHat (w T)
    change F w₀ - F (w T) ≤ F w₀ - fHat
    linarith
  have hcomb : α * (μ₁ / 2) * ∑ k ∈ Finset.range T, ‖gradient F (w k)‖ ^ 2 ≤ F w₀ - fHat :=
    hsum.trans hlow
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hden_pos : 0 < α * μ₁ * T := by positivity
  rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ hT_pos hden_pos]
  nlinarith

/-- **Asymptotic nonconvex convergence**: under the hypotheses of
`avg_norm_gradient_sq_precondDescentIter_le`, the running average of squared gradient norms
converges to `0` as `T → ∞`. -/
theorem tendsto_avg_norm_gradient_sq_precondDescentIter
    {F : EuclideanSpace ℝ ι → ℝ} {L fHat μ₁ μ₂ α : ℝ} {A : ℕ → Matrix ι ι ℝ}
    (w₀ : EuclideanSpace ℝ ι)
    (hF : TauCeti.HasLipschitzGrad L F (gradient F))
    (hL : 0 < L) (hfHat : ∀ w : EuclideanSpace ℝ ι, fHat ≤ F w)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA : ∀ k : ℕ, μ₁ • (1 : Matrix ι ι ℝ) ≤ A k ∧ A k ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (hα0 : 0 < α) (hα : α ≤ μ₁ / (μ₂ ^ 2 * L)) :
    Filter.Tendsto
      (fun T : ℕ ↦ (1 / (T : ℝ)) *
        ∑ k ∈ Finset.range T, ‖gradient F (precondDescentIter F A (fun _ ↦ α) w₀ k)‖ ^ 2)
      Filter.atTop (nhds 0) := by
  have hnonneg : ∀ T : ℕ, 0 ≤ (1 / (T : ℝ)) *
      ∑ k ∈ Finset.range T, ‖gradient F (precondDescentIter F A (fun _ ↦ α) w₀ k)‖ ^ 2 :=
    fun T ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hub : ∀ᶠ T : ℕ in Filter.atTop,
      (1 / (T : ℝ)) *
        ∑ k ∈ Finset.range T, ‖gradient F (precondDescentIter F A (fun _ ↦ α) w₀ k)‖ ^ 2 ≤
      2 * (F w₀ - fHat) / (α * μ₁) / (T : ℝ) := by
    refine Filter.eventually_atTop.2 ⟨1, fun T hT ↦ ?_⟩
    exact (avg_norm_gradient_sq_precondDescentIter_le w₀ hF hL hfHat hμ₁ hμ₁₂ hA hα0 hα hT).trans_eq
      (by ring)
  have hlim : Filter.Tendsto (fun T : ℕ ↦ 2 * (F w₀ - fHat) / (α * μ₁) / (T : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Filter.Eventually.of_forall hnonneg) hub hlim

private lemma gradient_eq_zero_of_isMinOn_diff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {wStar : E}
    (hF : Differentiable ℝ F) (hmin : IsMinOn F Set.univ wStar) :
    gradient F wStar = 0 := by
  have hloc : IsLocalMin F wStar := Filter.Eventually.of_forall fun y ↦ hmin (Set.mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hF wStar).hasGradientAt)
  exact innerSL_inj.mp (hf0.trans (map_zero (innerSL ℝ)).symm)

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  have hsq : ‖u - v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

open scoped Matrix.Norms.Frobenius in
private lemma norm_toEuclideanLin_sq_le_frobenius_sq_mul (B : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ‖B.toEuclideanLin v‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖v‖ ^ 2 := by
  have hB_sq : ‖B‖ ^ 2 = ∑ i : ι, ∑ j : ι, B i j ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp
  rw [EuclideanSpace.real_norm_sq_eq, hB_sq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  change (B *ᵥ v.ofLp) i ^ 2 ≤ (∑ j : ι, B i j ^ 2) * ∑ j : ι, v.ofLp j ^ 2
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ v.ofLp j)

private lemma l2_opNorm_sq_le_frobenius_sq (B : Matrix ι ι ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖B‖) ^ 2 ≤
      (open scoped Matrix.Norms.Frobenius in ‖B‖) ^ 2 := by
  have hop_le : (open scoped Matrix.Norms.L2Operator in ‖B‖) ≤
      (open scoped Matrix.Norms.Frobenius in ‖B‖) := by
    refine l2_opNorm_le_of_bound B (open scoped Matrix.Norms.Frobenius in norm_nonneg B) fun v ↦ ?_
    have hsq := norm_toEuclideanLin_sq_le_frobenius_sq_mul B v
    open scoped Matrix.Norms.Frobenius in
    have hmul : ‖B.toEuclideanLin v‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 := hsq.trans_eq (by ring)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hmul
  exact pow_le_pow_left₀ (open scoped Matrix.Norms.L2Operator in norm_nonneg B) hop_le 2

/-- **One-step local inexact Newton contraction (operator-norm form)**:
if `F` is $C^2$ with `M`-Lipschitz Hessian (`PaperLib.Optimization.HasLipschitzHessian M F`),
`wStar` is a global minimizer, and `μ₁ • 1 ≤ A ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`), then
`‖precondDescentStep F A 1 w - wStar‖ ^ 2` is at most
`2 * μ₂ ^ 2 * ‖w - wStar‖ ^ 2 *`
`(‖A⁻¹ - hessianMatrix F wStar‖_op ^ 2 + M ^ 2 / 4 * ‖w - wStar‖ ^ 2)`. -/
theorem norm_precondNewtonStep_sub_sq_le_opNorm
    {F : EuclideanSpace ℝ ι → ℝ} {M μ₁ μ₂ : ℝ} {A : Matrix ι ι ℝ}
    {wStar : EuclideanSpace ℝ ι}
    (hF : ContDiff ℝ 2 F)
    (hM : PaperLib.Optimization.HasLipschitzHessian M F)
    (hmin : IsMinOn F Set.univ wStar)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA_lo : μ₁ • (1 : Matrix ι ι ℝ) ≤ A) (hA_hi : A ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (w : EuclideanSpace ℝ ι) :
    ‖precondDescentStep F A 1 w - wStar‖ ^ 2 ≤
      2 * μ₂ ^ 2 * ‖w - wStar‖ ^ 2 *
        ((open scoped Matrix.Norms.L2Operator in ‖A⁻¹ - hessianMatrix F wStar‖) ^ 2 +
          M ^ 2 / 4 * ‖w - wStar‖ ^ 2) := by
  have hμ₂ : 0 < μ₂ := hμ₁.trans_le hμ₁₂
  have hA_pd : A.PosDef := posDef_of_pos_smul_one_le hμ₁ hA_lo
  have hA0 : 0 ≤ A := hA_pd.posSemidef.nonneg
  have hA_unit : IsUnit A := hA_pd.isUnit
  have hA_inv : A.toEuclideanLin (A⁻¹.toEuclideanLin (w - wStar)) = w - wStar := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA_unit)]
  have hstep_eq : precondDescentStep F A 1 w - wStar =
      A.toEuclideanLin (A⁻¹.toEuclideanLin (w - wStar) - gradient F w) := by
    rw [precondDescentStep_def, one_smul, map_sub, hA_inv]
    abel
  have hnormA : ‖precondDescentStep F A 1 w - wStar‖ ^ 2 ≤
      μ₂ ^ 2 * ‖A⁻¹.toEuclideanLin (w - wStar) - gradient F w‖ ^ 2 := by
    rw [hstep_eq]
    have h1 := norm_toEuclideanLin_le_of_le_smul_one hμ₂.le hA0 hA_hi
      (A⁻¹.toEuclideanLin (w - wStar) - gradient F w)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    simpa [mul_pow] using hsq
  have hgrad0 : gradient F wStar = 0 :=
    gradient_eq_zero_of_isMinOn_diff hM.differentiable hmin
  have hsplit : A⁻¹.toEuclideanLin (w - wStar) - gradient F w =
      (A⁻¹ - hessianMatrix F wStar).toEuclideanLin (w - wStar) -
        (gradient F w - gradient F wStar - TauCeti.hessianOperator F wStar (w - wStar)) := by
    have hlin : (A⁻¹ - hessianMatrix F wStar).toEuclideanLin (w - wStar) =
        A⁻¹.toEuclideanLin (w - wStar) -
          (hessianMatrix F wStar).toEuclideanLin (w - wStar) := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hgrad0, sub_zero, ← hessianMatrix_eq_hessianOperator hF.contDiffAt (w - wStar), hlin]
    abel
  have h2split := norm_sub_sq_le_two_mul_add
    ((A⁻¹ - hessianMatrix F wStar).toEuclideanLin (w - wStar))
    (gradient F w - gradient F wStar - TauCeti.hessianOperator F wStar (w - wStar))
  have hu1 : ‖(A⁻¹ - hessianMatrix F wStar).toEuclideanLin (w - wStar)‖ ^ 2 ≤
      (open scoped Matrix.Norms.L2Operator in ‖A⁻¹ - hessianMatrix F wStar‖) ^ 2 *
        ‖w - wStar‖ ^ 2 := by
    have hop := norm_toEuclideanLin_le_l2_opNorm (A⁻¹ - hessianMatrix F wStar) (w - wStar)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    simpa [mul_pow] using hsq
  have hu2 : ‖gradient F w - gradient F wStar - TauCeti.hessianOperator F wStar (w - wStar)‖ ^ 2 ≤
      M ^ 2 / 4 * ‖w - wStar‖ ^ 2 * ‖w - wStar‖ ^ 2 := by
    have hty := hM.norm_gradient_sub_sub_hessian_le wStar w
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hty 2
    refine hsq.trans_eq ?_
    ring
  rw [hsplit] at hnormA
  have hinner_bd : ‖(A⁻¹ - hessianMatrix F wStar).toEuclideanLin (w - wStar) -
        (gradient F w - gradient F wStar - TauCeti.hessianOperator F wStar (w - wStar))‖ ^ 2 ≤
      2 * ((open scoped Matrix.Norms.L2Operator in ‖A⁻¹ - hessianMatrix F wStar‖) ^ 2 *
          ‖w - wStar‖ ^ 2 +
        M ^ 2 / 4 * ‖w - wStar‖ ^ 2 * ‖w - wStar‖ ^ 2) := by
    linarith [h2split, hu1, hu2]
  have hmul := mul_le_mul_of_nonneg_left hinner_bd (sq_nonneg μ₂)
  linarith [hnormA]

/-- **One-step local inexact Newton contraction (Frobenius-norm form)**:
if `F` is $C^2$ with `M`-Lipschitz Hessian (`PaperLib.Optimization.HasLipschitzHessian M F`),
`wStar` is a global minimizer, and `μ₁ • 1 ≤ A ≤ μ₂ • 1` (`0 < μ₁ ≤ μ₂`), then
`‖precondDescentStep F A 1 w - wStar‖ ^ 2` is at most
`2 * μ₂ ^ 2 * ‖w - wStar‖ ^ 2 *`
`(‖A⁻¹ - hessianMatrix F wStar‖_F ^ 2 + M ^ 2 / 4 * ‖w - wStar‖ ^ 2)`. -/
theorem norm_precondNewtonStep_sub_sq_le
    {F : EuclideanSpace ℝ ι → ℝ} {M μ₁ μ₂ : ℝ} {A : Matrix ι ι ℝ}
    {wStar : EuclideanSpace ℝ ι}
    (hF : ContDiff ℝ 2 F)
    (hM : PaperLib.Optimization.HasLipschitzHessian M F)
    (hmin : IsMinOn F Set.univ wStar)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA_lo : μ₁ • (1 : Matrix ι ι ℝ) ≤ A) (hA_hi : A ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (w : EuclideanSpace ℝ ι) :
    ‖precondDescentStep F A 1 w - wStar‖ ^ 2 ≤
      2 * μ₂ ^ 2 * ‖w - wStar‖ ^ 2 *
        ((open scoped Matrix.Norms.Frobenius in ‖A⁻¹ - hessianMatrix F wStar‖) ^ 2 +
          M ^ 2 / 4 * ‖w - wStar‖ ^ 2) := by
  have hop := norm_precondNewtonStep_sub_sq_le_opNorm hF hM hmin hμ₁ hμ₁₂ hA_lo hA_hi w
  have hfrob_sq := l2_opNorm_sq_le_frobenius_sq (A⁻¹ - hessianMatrix F wStar)
  have hsum : (open scoped Matrix.Norms.L2Operator in ‖A⁻¹ - hessianMatrix F wStar‖) ^ 2 +
        M ^ 2 / 4 * ‖w - wStar‖ ^ 2 ≤
      (open scoped Matrix.Norms.Frobenius in ‖A⁻¹ - hessianMatrix F wStar‖) ^ 2 +
        M ^ 2 / 4 * ‖w - wStar‖ ^ 2 := by
    linarith
  have hfac : 0 ≤ 2 * μ₂ ^ 2 * ‖w - wStar‖ ^ 2 := by positivity
  exact hop.trans (mul_le_mul_of_nonneg_left hsum hfac)

/-- **Iterated local linear contraction for unit-step inexact Newton updates**:
under the hypotheses of `norm_precondNewtonStep_sub_sq_le` across steps `A k`, if
`2 * μ₂ ^ 2 * (‖(A k)⁻¹ - hessianMatrix F wStar‖_F ^ 2 + M ^ 2 / 4 * ‖w₀ - wStar‖ ^ 2) ≤ 1 / 2`
for all `k`, then
`‖precondDescentIter F A (fun _ ↦ 1) w₀ k - wStar‖ ^ 2 ≤ (1 / 2) ^ k * ‖w₀ - wStar‖ ^ 2`. -/
theorem norm_precondNewtonIter_sub_sq_le_half_pow
    {F : EuclideanSpace ℝ ι → ℝ} {M μ₁ μ₂ : ℝ} {A : ℕ → Matrix ι ι ℝ}
    {wStar : EuclideanSpace ℝ ι} (w₀ : EuclideanSpace ℝ ι)
    (hF : ContDiff ℝ 2 F)
    (hM : PaperLib.Optimization.HasLipschitzHessian M F)
    (hmin : IsMinOn F Set.univ wStar)
    (hμ₁ : 0 < μ₁) (hμ₁₂ : μ₁ ≤ μ₂)
    (hA : ∀ k : ℕ, μ₁ • (1 : Matrix ι ι ℝ) ≤ A k ∧ A k ≤ μ₂ • (1 : Matrix ι ι ℝ))
    (hcontr : ∀ k : ℕ, 2 * μ₂ ^ 2 *
      ((open scoped Matrix.Norms.Frobenius in ‖(A k)⁻¹ - hessianMatrix F wStar‖) ^ 2 +
        M ^ 2 / 4 * ‖w₀ - wStar‖ ^ 2) ≤ 1 / 2)
    (k : ℕ) :
    ‖precondDescentIter F A (fun _ ↦ 1) w₀ k - wStar‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ k * ‖w₀ - wStar‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [precondDescentIter_succ]
    set wk := precondDescentIter F A (fun _ ↦ 1) w₀ k
    have hpow_le_one : (1 / 2 : ℝ) ^ k ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    have hwk_le : ‖wk - wStar‖ ^ 2 ≤ ‖w₀ - wStar‖ ^ 2 :=
      ih.trans (mul_le_of_le_one_left (sq_nonneg _) hpow_le_one)
    have hstep := norm_precondNewtonStep_sub_sq_le hF hM hmin hμ₁ hμ₁₂ (hA k).1 (hA k).2 wk
    have hrad : (open scoped Matrix.Norms.Frobenius in ‖(A k)⁻¹ - hessianMatrix F wStar‖) ^ 2 +
          M ^ 2 / 4 * ‖wk - wStar‖ ^ 2 ≤
        (open scoped Matrix.Norms.Frobenius in ‖(A k)⁻¹ - hessianMatrix F wStar‖) ^ 2 +
          M ^ 2 / 4 * ‖w₀ - wStar‖ ^ 2 := by
      gcongr
    have hfactor : 2 * μ₂ ^ 2 *
          ((open scoped Matrix.Norms.Frobenius in ‖(A k)⁻¹ - hessianMatrix F wStar‖) ^ 2 +
            M ^ 2 / 4 * ‖wk - wStar‖ ^ 2) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hrad (by positivity)).trans (hcontr k)
    calc ‖precondDescentStep F (A k) 1 wk - wStar‖ ^ 2
        ≤ (2 * μ₂ ^ 2 *
            ((open scoped Matrix.Norms.Frobenius in ‖(A k)⁻¹ - hessianMatrix F wStar‖) ^ 2 +
              M ^ 2 / 4 * ‖wk - wStar‖ ^ 2)) * ‖wk - wStar‖ ^ 2 := by
          linarith [hstep]
      _ ≤ (1 / 2 : ℝ) * ‖wk - wStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖w₀ - wStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * ‖w₀ - wStar‖ ^ 2 := by rw [pow_succ']; ring

end PreconditionedDescentTheory

/-! ### 3. Concrete `Fin 2` non-vacuity and `Fin 1` sharpness witnesses -/

section Witnesses

private lemma contDiff_coord_fin {n : ℕ} (i : Fin n) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma hasGradientAt_half_sq_add_sq_fin2 (w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2 + (y 1) ^ 2)
      (WithLp.toLp 2 ![w 0, 2 * w 1]) w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0) ^ 2)
      ((w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
    have hpow := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)).pow 2
      |>.const_mul (1 / 2 : ℝ))
    refine hpow.congr_fderiv ?_
    ext v
    simp
    ring
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
      ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
    have hpow := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)).pow 2
    refine hpow.congr_fderiv ?_
    ext v
    simp
  refine (h0.add h1).congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma posSemidef_diagonal_sub_smul {n : ℕ} {d : Fin n → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ d i) :
    c • (1 : Matrix (Fin n) (Fin n) ℝ) ≤ Matrix.diagonal d := by
  rw [Matrix.le_iff]
  have heq : Matrix.diagonal d - c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (fun i ↦ d i - c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.2 (h i)

private lemma posSemidef_smul_sub_diagonal {n : ℕ} {d : Fin n → ℝ} {c : ℝ}
    (h : ∀ i, d i ≤ c) :
    Matrix.diagonal d ≤ c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.le_iff]
  have heq : c • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.diagonal d =
      Matrix.diagonal (fun i ↦ c - d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [heq, Matrix.posSemidef_diagonal_iff]
  intro i
  exact sub_nonneg.2 (h i)

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_diagonal_fin2 (a b : ℝ) :
    ‖Matrix.diagonal ![a, b]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  norm_num [Fin.sum_univ_two]

/-- **Concrete `Fin 2` non-vacuity witness**: on `EuclideanSpace ℝ (Fin 2)`, the strongly convex
quadratic `F(w) = (1 / 2) * (w 0) ^ 2 + (w 1) ^ 2` satisfies `ContDiff ℝ 2 F`,
`1 • 1 ≤ hessianMatrix F w ≤ 2 • 1`, `IsMinOn F Set.univ 0`, and
`PaperLib.Optimization.HasLipschitzHessian 0 F`, and the inexact diagonal preconditioner
`A = diag(1, 3 / 5)` satisfies both the global linear convergence theorem
(`precondDescentIter_sub_le_pow`) and the local unit-step contraction theorem
(`norm_precondNewtonIter_sub_sq_le_half_pow`). -/
theorem exists_precondDescent_quadratic_witness_fin2 :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2 + (w 1) ^ 2
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![(1 : ℝ), 3 / 5]
    ContDiff ℝ 2 F ∧
      (∀ w, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      IsMinOn F Set.univ 0 ∧
      PaperLib.Optimization.HasLipschitzHessian 0 F ∧
      (∀ (w₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        F (precondDescentIter F A (fun _ ↦ 3 / 10) w₀ k) - F 0 ≤
          (1 - (3 / 10 : ℝ) * 1 * (3 / 5)) ^ k * (F w₀ - F 0)) ∧
      (∀ (w₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ),
        ‖precondDescentIter F A (fun _ ↦ 1) w₀ k - 0‖ ^ 2 ≤
          (1 / 2 : ℝ) ^ k * ‖w₀ - 0‖ ^ 2) := by
  intro F A
  have hcd : ContDiff ℝ 2 F :=
    (contDiff_const.mul ((contDiff_coord_fin (0 : Fin 2)).pow 2)).add
      ((contDiff_coord_fin (1 : Fin 2)).pow 2)
  have hgrad : ∀ w, gradient F w = (Matrix.diagonal ![(1 : ℝ), 2]).toEuclideanLin w := fun w ↦ by
    rw [(hasGradientAt_half_sq_add_sq_fin2 w).gradient]
    ext i
    fin_cases i <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hgrad_clm : gradient F =
      (Matrix.diagonal ![(1 : ℝ), 2]).toEuclideanLin.toContinuousLinearMap :=
    funext hgrad
  have hfderiv_grad : ∀ w,
      fderiv ℝ (gradient F) w =
        (Matrix.diagonal ![(1 : ℝ), 2]).toEuclideanLin.toContinuousLinearMap := fun w ↦ by
    rw [hgrad_clm, ContinuousLinearMap.fderiv]
  have hhess_eq : ∀ w, hessianMatrix F w = Matrix.diagonal ![(1 : ℝ), 2] := fun w ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) w :=
      ((hcd.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    ext j k
    rw [hessianMatrix_eq_fderiv_gradient hdiff j k, hfderiv_grad w]
    fin_cases j <;> fin_cases k <;>
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hhess_bounds : ∀ w,
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun w ↦ by
    rw [hhess_eq w]
    refine ⟨posSemidef_diagonal_sub_smul fun i ↦ by fin_cases i <;> norm_num,
      posSemidef_smul_sub_diagonal fun i ↦ by fin_cases i <;> norm_num⟩
  have hmin : IsMinOn F Set.univ 0 := fun w _ ↦ by
    change (1 / 2 : ℝ) * ((0 : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 +
        ((0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 ≤
      (1 / 2 : ℝ) * (w 0) ^ 2 + (w 1) ^ 2
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero]
    positivity
  have hLipH : PaperLib.Optimization.HasLipschitzHessian 0 F := by
    rw [PaperLib.Optimization.hasLipschitzHessian_iff_fderiv]
    refine ⟨le_rfl, hcd.differentiable (by norm_num), ?_, fun x y ↦ ?_⟩
    · rw [hgrad_clm]
      exact ContinuousLinearMap.differentiable _
    · rw [hfderiv_grad x, hfderiv_grad y, sub_self, norm_zero, zero_mul]
  have hA : ∀ k : ℕ, (3 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A k ∧
      A k ≤ (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := fun _ ↦
    ⟨posSemidef_diagonal_sub_smul fun i ↦ by fin_cases i <;> norm_num,
      posSemidef_smul_sub_diagonal fun i ↦ by fin_cases i <;> norm_num⟩
  refine ⟨hcd, hhess_bounds, hmin, hLipH, fun w₀ k ↦ ?_, fun w₀ k ↦ ?_⟩
  · exact precondDescentIter_sub_le_pow hcd zero_lt_one zero_lt_two hhess_bounds hmin
      (by norm_num) (by norm_num) hA (by norm_num) (by norm_num) k
  · refine norm_precondNewtonIter_sub_sq_le_half_pow w₀ hcd hLipH hmin
      (by norm_num) (by norm_num) hA (fun j ↦ ?_) k
    have hA_inv : (A j)⁻¹ = Matrix.diagonal ![(1 : ℝ), 5 / 3] := by
      refine Matrix.inv_eq_right_inv ?_
      dsimp only [A]
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    have hinv_diff : (A j)⁻¹ - hessianMatrix F 0 =
        Matrix.diagonal ![(0 : ℝ), -1 / 3] := by
      rw [hA_inv, hhess_eq 0]
      ext a b
      fin_cases a <;> fin_cases b <;> norm_num
    rw [hinv_diff, frobenius_norm_sq_diagonal_fin2]
    norm_num

private lemma hasGradientAt_half_sq_fin1 (w : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (y 0) ^ 2) w w := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL]
  have hpow := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := w)).pow 2
  refine (hpow.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  ring

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 1)`**: for
`F(w) = (1 / 2) * (w 0) ^ 2` (`μ = L = 1`), `A = 1` (`μ₁ = μ₂ = 1`), and stepsize
`α = 3 > 1 = μ₁ / (μ₂ ^ 2 * L)`, preconditioned gradient descent iterates satisfy
`‖w_k‖ = 2 ^ k * ‖w₀‖` and diverge geometrically whenever `w₀ ≠ 0`. -/
theorem exists_precondDescent_divergence_witness_fin1 :
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ (1 / 2 : ℝ) * (w 0) ^ 2
    let A : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    ContDiff ℝ 2 F ∧
      (∀ w, (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      TauCeti.HasLipschitzGrad 1 F (gradient F) ∧
      IsMinOn F Set.univ 0 ∧
      (1 : ℝ) / ((1 : ℝ) ^ 2 * 1) < 3 ∧
      (∀ (w₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
        ‖precondDescentIter F A (fun _ ↦ 3) w₀ k‖ = (2 : ℝ) ^ k * ‖w₀‖) ∧
      ∃ w₀ : EuclideanSpace ℝ (Fin 1), w₀ ≠ 0 ∧ ∀ k : ℕ,
        ‖precondDescentIter F A (fun _ ↦ 3) w₀ k‖ = (2 : ℝ) ^ k ∧
        F (precondDescentIter F A (fun _ ↦ 3) w₀ k) <
          F (precondDescentIter F A (fun _ ↦ 3) w₀ (k + 1)) := by
  intro F A
  have hcd : ContDiff ℝ 2 F := contDiff_const.mul ((contDiff_coord_fin (0 : Fin 1)).pow 2)
  have hgrad : gradient F = fun w ↦ w := funext fun w ↦ (hasGradientAt_half_sq_fin1 w).gradient
  have hhess_eq : ∀ w, hessianMatrix F w = (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun w ↦ by
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) w :=
      ((hcd.contDiffAt).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    ext j k
    rw [hessianMatrix_eq_fderiv_gradient hdiff j k, hgrad, fderiv_fun_id]
    fin_cases j; fin_cases k; simp
  have hhess_bounds : ∀ w,
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ hessianMatrix F w ∧
        hessianMatrix F w ≤ (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun w ↦ by
    rw [hhess_eq w, one_smul]
    exact ⟨le_rfl, le_rfl⟩
  have hsmooth : TauCeti.HasLipschitzGrad 1 F (gradient F) :=
    hasLipschitzGrad_of_hessianMatrix_Icc hcd zero_le_one zero_le_one hhess_bounds
  have hmin : IsMinOn F Set.univ 0 := fun w _ ↦ by
    change (1 / 2 : ℝ) * ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2 ≤ (1 / 2 : ℝ) * (w 0) ^ 2
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hstep_eq : ∀ w : EuclideanSpace ℝ (Fin 1),
      precondDescentStep F 1 3 w = (-2 : ℝ) • w := fun w ↦ by
    rw [precondDescentStep_def, hgrad]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.one_mulVec]
    module
  have hiter_eq : ∀ (w₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      precondDescentIter F A (fun _ ↦ 3) w₀ k = ((-2 : ℝ) ^ k) • w₀ := by
    intro w₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [precondDescentIter_succ, ih]
      change precondDescentStep F 1 3 (((-2 : ℝ) ^ k) • w₀) = _
      rw [hstep_eq, smul_smul, pow_succ']
  have hnorm_eq : ∀ (w₀ : EuclideanSpace ℝ (Fin 1)) (k : ℕ),
      ‖precondDescentIter F A (fun _ ↦ 3) w₀ k‖ = (2 : ℝ) ^ k * ‖w₀‖ := by
    intro w₀ k
    rw [hiter_eq w₀ k, norm_smul, Real.norm_eq_abs, abs_pow]
    norm_num
  refine ⟨hcd, hhess_bounds, hsmooth, hmin, by norm_num, hnorm_eq,
    WithLp.toLp 2 ![1], ?_, fun k ↦ ?_⟩
  · intro h0
    have := congr_arg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    norm_num at this
  · have hw0_norm : ‖(WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      norm_num [Fin.sum_univ_one]
    refine ⟨by rw [hnorm_eq, hw0_norm, mul_one], ?_⟩
    rw [hiter_eq, hiter_eq]
    have hval : ∀ c : ℝ,
        F (c • (WithLp.toLp 2 ![1] : EuclideanSpace ℝ (Fin 1))) = (1 / 2 : ℝ) * c ^ 2 := fun c ↦ by
      simp [F]
    rw [hval, hval, pow_succ']
    have hpow : ∀ n : ℕ, ((-2 : ℝ) ^ n) ^ 2 = ((2 : ℝ) ^ n) ^ 2 := fun n ↦ by
      rw [← pow_mul, ← pow_mul, mul_comm n 2, pow_mul, pow_mul]
      norm_num
    have hpow_k := hpow k
    have hpow_succ := hpow (k + 1)
    have hpos : (0 : ℝ) < (2 ^ k) ^ 2 := by positivity
    nlinarith [show ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * ((2 : ℝ) ^ k) ^ 2 by rw [pow_succ']; ring]

end Witnesses

end Optimization
