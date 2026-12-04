/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.QuadraticGaussianUpdate.QuadraticForm

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Trace–Pseudoinverse Minimization and Optimal Quadratic Gradient Updates

Spectral minimization of `tracePinvObj α g A = α² tr(A) + ⟪g, A⁺ g⟫_ℝ` over positive-semidefinite
matrices whose range contains `g`, including the three spectral structure lemmas (leading-eigenspace
alignment, vanishing of subleading eigenvalues, and multiplicity-one rank-one form), global lower
bound and uniqueness, and the unique closed-form rank-one nonnegative convex quadratic gradient
update `optGradUpdate` minimizing the isotropic Gaussian `L¹` norm.

## Main declarations

* `PaperLib.Optimization.optGradUpdateHessian`, `PaperLib.Optimization.optGradUpdate`,
  `PaperLib.Optimization.optGradUpdate_eq_quadraticFun`,
  `PaperLib.Optimization.optGradUpdate_nonneg`,
  `PaperLib.Optimization.isQuadraticFun_optGradUpdate`,
  `PaperLib.Optimization.convexOn_univ_optGradUpdate`,
  `PaperLib.Optimization.fderiv_optGradUpdate_self`,
  `PaperLib.Optimization.gradient_optGradUpdate_self`,
  `PaperLib.Optimization.isGreatest_image_closedBall_optGradUpdate`,
  `PaperLib.Optimization.setOf_isMinOn_optGradUpdate_eq_setOf_eq_zero`,
  `PaperLib.Optimization.setOf_optGradUpdate_eq_zero_eq`,
  `PaperLib.Optimization.setOf_isMinOn_optGradUpdate_eq`:
  rank-one Hessian, closed-form optimal update, feasibility, ball maximum, and zero hyperplane.
* `PaperLib.Optimization.tracePinvObj`,
  `PaperLib.Optimization.inner_eigenvector_eq_zero_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.mem_span_leading_eigenvectors_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.toEuclideanLin_eq_maxEigenvalue_smul_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.eigenvalues_eq_zero_of_lt_maxEigenvalue_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.card_leading_eigenvalues_eq_one_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.rank_and_trace_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.leading_eigenvector_eq_smul_or_neg_smul_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.eq_smul_vecMulVec_and_maxEigenvalue_of_isMinOn_tracePinvObj`,
  `PaperLib.Optimization.two_mul_mul_norm_le_tracePinvObj`,
  `PaperLib.Optimization.tracePinvObj_eq_two_mul_mul_norm_iff`:
  spectral trace–pseudoinverse functional, spectral structure lemmas, and global uniqueness.
* `PaperLib.Optimization.integral_abs_optGradUpdate_isotropicGaussian`,
  `PaperLib.Optimization.toReal_eLpNorm_optGradUpdate_isotropicGaussian`,
  `PaperLib.Optimization.integral_abs_optGradUpdate_le`,
  `PaperLib.Optimization.integral_abs_eq_optGradUpdate_iff`,
  `PaperLib.Optimization.eLpNorm_optGradUpdate_le`,
  `PaperLib.Optimization.eLpNorm_eq_optGradUpdate_iff`,
  `PaperLib.Optimization.eLpNorm_optGradUpdate_le_of_gradient`,
  `PaperLib.Optimization.eLpNorm_eq_optGradUpdate_iff_of_gradient`,
  `PaperLib.Optimization.setOf_isMinOn_integral_abs_nonneg_convex_quadratic_eq`:
  exact Gaussian `L¹` norm `α ‖g‖` and unique global `L¹`/`eLpNorm` optimality.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped ENNReal Gradient InnerProductSpace MatrixOrder Topology

namespace PaperLib.Optimization

/-! ### Section 1: Rank-one Hessian and closed-form optimal update -/

section RankOneDefs

private lemma isHermitian_vecMulVec_self {ι : Type*} (v : ι → ℝ) :
    (Matrix.vecMulVec v v).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma isHermitian_smul_real {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def, conj_trivial, hM.eq]

variable {ι : Type*} [Fintype ι]

/-- Rank-one Hessian matrix `(1 / (α * ‖g‖)) • g gᵀ` of the optimal quadratic gradient update. -/
def optGradUpdateHessian (α : ℝ) (g : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (1 / (α * ‖g‖)) • Matrix.vecMulVec g.ofLp g.ofLp

theorem optGradUpdateHessian_def (α : ℝ) (g : EuclideanSpace ℝ ι) :
    optGradUpdateHessian α g = (1 / (α * ‖g‖)) • Matrix.vecMulVec g.ofLp g.ofLp := by
  rfl

@[simp, grind =]
theorem optGradUpdateHessian_apply (α : ℝ) (g : EuclideanSpace ℝ ι) (i j : ι) :
    optGradUpdateHessian α g i j = (1 / (α * ‖g‖)) * (g i * g j) := by
  simp [optGradUpdateHessian, Matrix.vecMulVec_apply]

/-- Closed-form optimal nonnegative convex quadratic gradient update around `z₀`:
`z ↦ (α / 2) * ‖g‖ - ⟪z - z₀, g⟫_ℝ + (1 / (2 * α * ‖g‖)) * ⟪z - z₀, g⟫_ℝ ^ 2`. -/
def optGradUpdate (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) : ℝ :=
  (α / 2) * ‖g‖ - ⟪z - z₀, g⟫_ℝ + (1 / (2 * α * ‖g‖)) * ⟪z - z₀, g⟫_ℝ ^ 2

theorem optGradUpdate_def (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) :
    optGradUpdate α z₀ g =
      fun z ↦ (α / 2) * ‖g‖ - ⟪z - z₀, g⟫_ℝ + (1 / (2 * α * ‖g‖)) * ⟪z - z₀, g⟫_ℝ ^ 2 := by
  rfl

@[simp, grind =]
theorem optGradUpdate_apply (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    optGradUpdate α z₀ g z =
      (α / 2) * ‖g‖ - ⟪z - z₀, g⟫_ℝ + (1 / (2 * α * ‖g‖)) * ⟪z - z₀, g⟫_ℝ ^ 2 := by
  rfl

@[grind =]
theorem optGradUpdate_self (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) :
    optGradUpdate α z₀ g z₀ = (α / 2) * ‖g‖ := by simp

/-- A nonzero vector in `EuclideanSpace ℝ ι` witnesses `0 < Fintype.card ι`. -/
theorem card_pos_of_ne_zero {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) : 0 < Fintype.card ι := by
  have ⟨i₀, _⟩ : ∃ i : ι, g i ≠ 0 := by by_contra! h0; exact hg (PiLp.ext fun i ↦ h0 i)
  exact Fintype.card_pos_iff.mpr ⟨i₀⟩

private lemma vecMulVec_mul_self (v : EuclideanSpace ℝ ι) :
    Matrix.vecMulVec v.ofLp v.ofLp * Matrix.vecMulVec v.ofLp v.ofLp =
      (‖v‖ ^ 2) • Matrix.vecMulVec v.ofLp v.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [sq]; ring

private lemma trace_vecMulVec_self (v : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec v.ofLp v.ofLp).trace = ‖v‖ ^ 2 := by
  rw [Matrix.trace, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.vecMulVec_apply, sq]

/-- `optGradUpdateHessian α g` is symmetric for every `α` and `g`. -/
theorem isSymm_optGradUpdateHessian (α : ℝ) (g : EuclideanSpace ℝ ι) :
    (optGradUpdateHessian α g).IsSymm := by ext i j; simp [mul_comm (g j) (g i)]

/-- For `0 ≤ α`, `optGradUpdateHessian α g` is positive semidefinite. -/
theorem posSemidef_optGradUpdateHessian {α : ℝ} (hα : 0 ≤ α) (g : EuclideanSpace ℝ ι) :
    (optGradUpdateHessian α g).PosSemidef := by
  rw [optGradUpdateHessian_def]
  have hv : (Matrix.vecMulVec g.ofLp g.ofLp).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star g.ofLp
  exact hv.smul (div_nonneg zero_le_one (mul_nonneg hα (norm_nonneg g)))

/-- Trace of `optGradUpdateHessian α g` when `α ≠ 0` and `g ≠ 0`: `‖g‖ / α`. -/
theorem trace_optGradUpdateHessian {α : ℝ} {g : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hg : g ≠ 0) :
    (optGradUpdateHessian α g).trace = ‖g‖ / α := by
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [optGradUpdateHessian_def, Matrix.trace_smul, trace_vecMulVec_self, smul_eq_mul]
  field_simp [hα, hgn]

/-- Completed-square formula for `optGradUpdate α z₀ g z` when `α ≠ 0` and `g ≠ 0`. -/
theorem optGradUpdate_eq_sq_div {α : ℝ} {g : EuclideanSpace ℝ ι} (hα : α ≠ 0) (hg : g ≠ 0)
    (z₀ z : EuclideanSpace ℝ ι) :
    optGradUpdate α z₀ g z = (1 / (2 * α * ‖g‖)) * (α * ‖g‖ - ⟪z - z₀, g⟫_ℝ) ^ 2 := by
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [optGradUpdate_apply]; field_simp [hα, hgn]; ring

/-- For `0 < α`, `optGradUpdate α z₀ g` is globally nonnegative on `EuclideanSpace ℝ ι`. -/
theorem optGradUpdate_nonneg {α : ℝ} (hα : 0 < α) (z₀ g z : EuclideanSpace ℝ ι) :
    0 ≤ optGradUpdate α z₀ g z := by
  by_cases hg : g = 0
  · subst hg; simp
  · rw [optGradUpdate_eq_sq_div hα.ne' hg]
    have hpos : 0 < 2 * α * ‖g‖ := mul_pos (mul_pos zero_lt_two hα) (norm_pos_iff.mpr hg)
    exact mul_nonneg (div_nonneg zero_le_one hpos.le) (sq_nonneg _)

/-- Over `Metric.closedBall z₀ α` (`0 < α`), `optGradUpdate α z₀ g` has maximum `2 * α * ‖g‖`. -/
theorem isGreatest_image_closedBall_optGradUpdate {α : ℝ} (hα : 0 < α)
    (z₀ g : EuclideanSpace ℝ ι) :
    IsGreatest (optGradUpdate α z₀ g '' Metric.closedBall z₀ α) (2 * α * ‖g‖) := by
  by_cases hg : g = 0
  · subst hg
    exact ⟨⟨z₀, Metric.mem_closedBall_self hα.le, by simp⟩, by rintro _ ⟨z, _, rfl⟩; simp⟩
  · have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hpos : 0 < 2 * α * ‖g‖ := mul_pos (mul_pos zero_lt_two hα) hgn_pos
    let z_max : EuclideanSpace ℝ ι := z₀ - (α / ‖g‖) • g
    have hz_mem : z_max ∈ Metric.closedBall z₀ α := by
      rw [Metric.mem_closedBall, dist_eq_norm,
        show z_max - z₀ = -((α / ‖g‖) • g) by simp only [z_max]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hα.le hgn_pos.le),
        div_mul_cancel₀ α hgn_pos.ne']
    have hz_val : optGradUpdate α z₀ g z_max = 2 * α * ‖g‖ := by
      rw [optGradUpdate_eq_sq_div hα.ne' hg,
        show z_max - z₀ = -((α / ‖g‖) • g) by simp only [z_max]; abel,
        inner_neg_left, inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; field_simp [hα.ne', hgn_pos.ne']; ring
    refine ⟨⟨z_max, hz_mem, hz_val⟩, fun _ ⟨z, hz, hfz⟩ ↦ hfz ▸ ?_⟩
    have hdist : ‖z - z₀‖ ≤ α := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcs : |⟪z - z₀, g⟫_ℝ| ≤ α * ‖g‖ :=
      (abs_real_inner_le_norm (z - z₀) g).trans (mul_le_mul_of_nonneg_right hdist hgn_pos.le)
    have hsq : (α * ‖g‖ - ⟪z - z₀, g⟫_ℝ) ^ 2 ≤ (2 * α * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (by linarith [(abs_le.mp hcs).2]) (by linarith [(abs_le.mp hcs).1]) 2
    rw [optGradUpdate_eq_sq_div hα.ne' hg]
    exact (mul_le_mul_of_nonneg_left hsq (div_nonneg zero_le_one hpos.le)).trans_eq
      (by field_simp [hpos.ne'])

/-- For `0 < α`, the global minimizers of `optGradUpdate α z₀ g` coincide with its zero locus. -/
theorem setOf_isMinOn_optGradUpdate_eq_setOf_eq_zero {α : ℝ} (hα : 0 < α)
    (z₀ g : EuclideanSpace ℝ ι) :
    {z : EuclideanSpace ℝ ι | IsMinOn (optGradUpdate α z₀ g) Set.univ z} =
      {z : EuclideanSpace ℝ ι | optGradUpdate α z₀ g z = 0} := by
  have ⟨w₀, hw₀⟩ : ∃ w₀ : EuclideanSpace ℝ ι, optGradUpdate α z₀ g w₀ = 0 := by
    by_cases hg : g = 0
    · subst hg; exact ⟨z₀, by simp⟩
    · refine ⟨z₀ + (α / ‖g‖) • g, ?_⟩
      have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      rw [optGradUpdate_eq_sq_div hα.ne' hg, add_sub_cancel_left, inner_smul_left,
        real_inner_self_eq_norm_sq]
      simp only [conj_trivial]; field_simp [hα.ne', hgn]; ring
  ext z
  simp only [Set.mem_ofPred_eq, IsMinOn, IsMinFilter, eventually_principal, mem_univ, true_implies]
  exact ⟨fun hmin ↦ le_antisymm (hw₀ ▸ hmin w₀) (optGradUpdate_nonneg hα z₀ g z),
    fun hz w ↦ hz.symm ▸ optGradUpdate_nonneg hα z₀ g w⟩

/-- For `0 < α` and `g ≠ 0`, the zero locus of `optGradUpdate α z₀ g` is the affine hyperplane
`{z | ∃ u, ⟪u, g⟫_ℝ = 0 ∧ z = z₀ + (α / ‖g‖) • g + u}`. -/
theorem setOf_optGradUpdate_eq_zero_eq {α : ℝ} {g : EuclideanSpace ℝ ι} (hα : 0 < α) (hg : g ≠ 0)
    (z₀ : EuclideanSpace ℝ ι) :
    {z : EuclideanSpace ℝ ι | optGradUpdate α z₀ g z = 0} =
      {z : EuclideanSpace ℝ ι |
        ∃ u : EuclideanSpace ℝ ι, ⟪u, g⟫_ℝ = 0 ∧ z = z₀ + (α / ‖g‖) • g + u} := by
  have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  have hpos : 0 < 2 * α * ‖g‖ := mul_pos (mul_pos zero_lt_two hα) hgn_pos
  ext z; simp only [Set.mem_ofPred_eq]
  rw [optGradUpdate_eq_sq_div hα.ne' hg, mul_eq_zero_iff_left (one_div_ne_zero hpos.ne'),
    sq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h ↦ ⟨z - z₀ - (α / ‖g‖) • g, ?_, by abel⟩, fun ⟨u, hu, hz⟩ ↦ ?_⟩
  · rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, ← h]
    simp only [conj_trivial]; field_simp [hgn_pos.ne']; ring
  · subst hz
    rw [show z₀ + (α / ‖g‖) • g + u - z₀ = (α / ‖g‖) • g + u by abel, inner_add_left,
      inner_smul_left, real_inner_self_eq_norm_sq, hu]
    simp only [conj_trivial]; field_simp [hgn_pos.ne']; ring

/-- For `0 < α` and `g ≠ 0`, the global minimizers of `optGradUpdate α z₀ g` form the affine
hyperplane `{z | ∃ u, ⟪u, g⟫_ℝ = 0 ∧ z = z₀ + (α / ‖g‖) • g + u}`. -/
theorem setOf_isMinOn_optGradUpdate_eq {α : ℝ} {g : EuclideanSpace ℝ ι} (hα : 0 < α) (hg : g ≠ 0)
    (z₀ : EuclideanSpace ℝ ι) :
    {z : EuclideanSpace ℝ ι | IsMinOn (optGradUpdate α z₀ g) Set.univ z} =
      {z : EuclideanSpace ℝ ι |
        ∃ u : EuclideanSpace ℝ ι, ⟪u, g⟫_ℝ = 0 ∧ z = z₀ + (α / ‖g‖) • g + u} :=
  (setOf_isMinOn_optGradUpdate_eq_setOf_eq_zero hα z₀ g).trans
    (setOf_optGradUpdate_eq_zero_eq hα hg z₀)

end RankOneDefs

section SpectralTracePinv

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma toEuclideanLin_vecMulVec_self (v x : EuclideanSpace ℝ ι) :
    (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin x = ⟪x, v⟫_ℝ • v := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Action of `optGradUpdateHessian α g` on `EuclideanSpace ℝ ι`. -/
theorem toEuclideanLin_optGradUpdateHessian (α : ℝ) (g z : EuclideanSpace ℝ ι) :
    (optGradUpdateHessian α g).toEuclideanLin z = ((1 / (α * ‖g‖)) * ⟪z, g⟫_ℝ) • g := by
  rw [optGradUpdateHessian_def, map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_self,
    smul_smul]

/-- Representation of `optGradUpdate α z₀ g` as `quadraticFun (optGradUpdateHessian α g) z₀ g`
with center constant `(α / 2) * ‖g‖`. -/
theorem optGradUpdate_eq_quadraticFun (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) :
    optGradUpdate α z₀ g = quadraticFun (optGradUpdateHessian α g) z₀ g ((α / 2) * ‖g‖) := by
  have hdiv : (1 / 2 : ℝ) * (1 / (α * ‖g‖)) = 1 / (2 * α * ‖g‖) := by
    rw [div_mul_div_comm, one_mul, mul_assoc]
  ext z
  rw [optGradUpdate_apply, quadraticFun_apply, toEuclideanLin_optGradUpdateHessian,
    inner_smul_right, real_inner_comm g (z - z₀), ← mul_assoc, ← mul_assoc, hdiv]
  ring

/-- `optGradUpdate α z₀ g` is a quadratic function for every `α`, `z₀`, and `g`. -/
theorem isQuadraticFun_optGradUpdate (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) :
    IsQuadraticFun (optGradUpdate α z₀ g) := by
  rw [optGradUpdate_eq_quadraticFun]; exact isQuadraticFun_quadraticFun ..

/-- Fréchet derivative of `optGradUpdate α z₀ g` at any point `z`. -/
theorem hasFDerivAt_optGradUpdate (α : ℝ) (z₀ g z : EuclideanSpace ℝ ι) :
    HasFDerivAt (optGradUpdate α z₀ g)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        ((optGradUpdateHessian α g).toEuclideanLin (z - z₀) - g)) z := by
  rw [optGradUpdate_eq_quadraticFun]
  exact hasFDerivAt_quadraticFun (isSymm_optGradUpdateHessian α g) z₀ g ((α / 2) * ‖g‖) z

/-- Hilbert-space gradient of `optGradUpdate α z₀ g` at any point `z`. -/
theorem hasGradientAt_optGradUpdate (α : ℝ) (z₀ g z : EuclideanSpace ℝ ι) :
    HasGradientAt (optGradUpdate α z₀ g)
      ((optGradUpdateHessian α g).toEuclideanLin (z - z₀) - g) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_optGradUpdate α z₀ g z)

end SpectralTracePinv

section OptGradUpdateCalculus

variable {ι : Type*} [Fintype ι]

/-- For `0 ≤ α`, `optGradUpdate α z₀ g` is convex on `Set.univ`. -/
theorem convexOn_univ_optGradUpdate {α : ℝ} (hα : 0 ≤ α) (z₀ g : EuclideanSpace ℝ ι) :
    ConvexOn ℝ Set.univ (optGradUpdate α z₀ g) := by
  classical
  rw [optGradUpdate_eq_quadraticFun,
    convexOn_univ_quadraticFun_iff (isSymm_optGradUpdateHessian α g)]
  exact posSemidef_optGradUpdateHessian hα g

/-- At `z₀`, the Fréchet derivative of `optGradUpdate α z₀ g` equals the Riesz dual of `-g`. -/
@[simp, grind =]
theorem fderiv_optGradUpdate_self (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) :
    fderiv ℝ (optGradUpdate α z₀ g) z₀ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g) := by
  classical rw [optGradUpdate_eq_quadraticFun, fderiv_quadraticFun_self]

/-- At `z₀`, the gradient of `optGradUpdate α z₀ g` equals `-g`. -/
@[simp, grind =]
theorem gradient_optGradUpdate_self (α : ℝ) (z₀ g : EuclideanSpace ℝ ι) :
    gradient (optGradUpdate α z₀ g) z₀ = -g := by
  classical rw [optGradUpdate_eq_quadraticFun, gradient_quadraticFun_self]

private lemma trace_nonneg_and_eq_zero_iff_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ A.trace ∧ (A.trace = 0 ↔ A = 0) := by
  classical
  have htr : A.trace = ∑ i, hA.isHermitian.eigenvalues i := by
    simpa using hA.isHermitian.trace_eq_sum_eigenvalues
  rw [htr]
  refine ⟨Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i, ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · refine hA.isHermitian.eigenvalues_eq_zero_iff.mp (funext fun i ↦ ?_)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hA.eigenvalues_nonneg j).mp h0 i
      (Finset.mem_univ i)
  · simp [hA.isHermitian.eigenvalues_eq_zero_iff.mpr h0]

end OptGradUpdateCalculus

section SpectralMinimization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hermitianPseudoInverse_smul_vecMulVec {c : ℝ} {v : EuclideanSpace ℝ ι}
    (hc : c ≠ 0) (hv : v ≠ 0) :
    (c • Matrix.vecMulVec v.ofLp v.ofLp).hermitianPseudoInverse =
      (1 / (c * ‖v‖ ^ 4)) • Matrix.vecMulVec v.ofLp v.ofLp := by
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  set M := Matrix.vecMulVec v.ofLp v.ofLp
  have hMh : M.IsHermitian := isHermitian_vecMulVec_self v.ofLp
  have hmul (a b : ℝ) : (a • M) * (b • M) = (a * b * ‖v‖ ^ 2) • M := by
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_self, smul_smul, smul_smul]
  refine (Matrix.eq_hermitianPseudoInverse_of_penrose (isHermitian_smul_real hMh c)
    ?_ ?_ ?_ ?_).symm
  · rw [hmul, hmul]; congr 1; field_simp [hc, hvn]
  · rw [hmul, hmul]; congr 1; field_simp [hc, hvn]
  · rw [hmul]; exact isHermitian_smul_real hMh _
  · rw [hmul]; exact isHermitian_smul_real hMh _

/-- Hermitian Moore–Penrose pseudoinverse of `optGradUpdateHessian α g` when `α ≠ 0` and `g ≠ 0`. -/
theorem hermitianPseudoInverse_optGradUpdateHessian {α : ℝ} {g : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (hg : g ≠ 0) :
    (optGradUpdateHessian α g).hermitianPseudoInverse =
      (α / ‖g‖ ^ 3) • Matrix.vecMulVec g.ofLp g.ofLp := by
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [optGradUpdateHessian_def,
    hermitianPseudoInverse_smul_vecMulVec (one_div_ne_zero (mul_ne_zero hα hgn)) hg]
  congr 1; field_simp [hα, hgn]

/-- For `α ≠ 0`, `g` belongs to the range of `(optGradUpdateHessian α g).toEuclideanLin`. -/
theorem mem_range_optGradUpdateHessian {α : ℝ} (hα : α ≠ 0) (g : EuclideanSpace ℝ ι) :
    g ∈ LinearMap.range (optGradUpdateHessian α g).toEuclideanLin := by
  by_cases hg : g = 0
  · subst hg; exact ⟨0, map_zero _⟩
  · have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    refine ⟨(α * ‖g‖ / ‖g‖ ^ 2) • g, ?_⟩
    rw [toEuclideanLin_optGradUpdateHessian, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    rw [show (1 / (α * ‖g‖)) * (α * ‖g‖ / ‖g‖ ^ 2 * ‖g‖ ^ 2) = 1 by field_simp [hα, hgn],
      one_smul]

/-- Spectral trace–pseudoinverse objective `α ^ 2 * A.trace + ⟪g, A⁺ g⟫_ℝ` on `Matrix ι ι ℝ`. -/
def tracePinvObj (α : ℝ) (g : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) : ℝ :=
  α ^ 2 * A.trace + ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ

theorem tracePinvObj_def (α : ℝ) (g : EuclideanSpace ℝ ι) :
    tracePinvObj α g =
      fun A ↦ α ^ 2 * A.trace + ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ := by
  rfl

@[simp, grind =]
theorem tracePinvObj_apply (α : ℝ) (g : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    tracePinvObj α g A = α ^ 2 * A.trace + ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ := by
  rfl

/-- Value of `tracePinvObj α g` at `optGradUpdateHessian α g` when `α ≠ 0` and `g ≠ 0`. -/
theorem tracePinvObj_optGradUpdateHessian {α : ℝ} {g : EuclideanSpace ℝ ι}
    (hα : α ≠ 0) (hg : g ≠ 0) :
    tracePinvObj α g (optGradUpdateHessian α g) = 2 * α * ‖g‖ := by
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rw [tracePinvObj_apply, trace_optGradUpdateHessian hα hg,
    hermitianPseudoInverse_optGradUpdateHessian hα hg, map_smul, LinearMap.smul_apply,
    toEuclideanLin_vecMulVec_self, real_inner_self_eq_norm_sq, smul_smul, inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hα, hgn]; ring

private abbrev leadEig {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {g : EuclideanSpace ℝ ι}
    (hg : g ≠ 0) : ℝ := hA.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℝ ι) : 0 ≤ ⟪u, A.toEuclideanLin u⟫_ℝ := by
  have h : ⟪u, A.toEuclideanLin u⟫_ℝ = star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, star_trivial, mul_comm]
  rw [h]; exact hA.dotProduct_mulVec_nonneg u.ofLp

private lemma toEuclideanLin_eigenvectorBasis_real {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (i : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis i) = hA.eigenvalues i • hA.eigenvectorBasis i := by
  simp [hA.toEuclideanLin_eigenvectorBasis]

private lemma eigenvalues_le_eigenvalues₀_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hcard : 0 < Fintype.card ι) (i : ι) : hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, hcard⟩ :=
  hA.eigenvalues₀_antitone (show (⟨0, hcard⟩ : Fin (Fintype.card ι)) ≤ _ from Nat.zero_le _)

private lemma exists_eigenvalues_eq_eigenvalues₀_zero {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (hcard : 0 < Fintype.card ι) : ∃ i : ι, hA.eigenvalues i = hA.eigenvalues₀ ⟨0, hcard⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  exact ⟨e ⟨0, hcard⟩, by simp [Matrix.IsHermitian.eigenvalues, e]⟩

private lemma inner_eigenvector_eq_zero_of_eigenvalues_eq_zero {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {g : EuclideanSpace ℝ ι} (hg_mem : g ∈ LinearMap.range A.toEuclideanLin)
    {i : ι} (hi : hA.eigenvalues i = 0) : ⟪hA.eigenvectorBasis i, g⟫_ℝ = 0 := by
  obtain ⟨x, rfl⟩ := hg_mem
  rw [← Matrix.isSymmetric_toEuclideanLin_iff.mpr hA, toEuclideanLin_eigenvectorBasis_real,
    hi, zero_smul, inner_zero_left]

private lemma inner_hermitianPseudoInverse_eq_sum {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (g : EuclideanSpace ℝ ι) :
    ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ =
      ∑ i, (hA.eigenvalues i)⁻¹ * ⟪hA.eigenvectorBasis i, g⟫_ℝ ^ 2 := by
  set v := hA.eigenvectorBasis
  have hv_pinv (i : ι) : A.hermitianPseudoInverse.toEuclideanLin (v i) =
      (hA.eigenvalues i)⁻¹ • v i := by
    rw [Matrix.hermitianPseudoInverse_def]
    simpa using hA.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x⁻¹)
      (hA.toEuclideanLin_eigenvectorBasis i)
  conv_lhs => rw [← v.sum_repr' g]
  rw [map_sum]; simp_rw [map_smul, hv_pinv, smul_smul]; rw [v.orthonormal.inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [conj_trivial]; ring

private lemma pos_eigenvalues₀_zero_of_mem_range {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (hg_mem : g ∈ LinearMap.range A.toEuclideanLin) :
    0 < leadEig hA hg := by
  set hAh := hA.isHermitian
  have hpos_sum : 0 < ∑ i, ⟪hAh.eigenvectorBasis i, g⟫_ℝ ^ 2 := by
    rw [hAh.eigenvectorBasis.sum_sq_inner_right g]; exact sq_pos_of_pos (norm_pos_iff.mpr hg)
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_sum.ne'
  have hμ_ne : hAh.eigenvalues i₀ ≠ 0 := fun h ↦
    hi₀ (by simp [inner_eigenvector_eq_zero_of_eigenvalues_eq_zero hAh hg_mem h])
  exact (lt_of_le_of_ne (hA.eigenvalues_nonneg i₀) hμ_ne.symm).trans_le
    (eigenvalues_le_eigenvalues₀_zero hAh (card_pos_of_ne_zero hg) i₀)

private lemma norm_sq_div_le_inner_hermitianPseudoInverse {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (hg_mem : g ∈ LinearMap.range A.toEuclideanLin) :
    ‖g‖ ^ 2 / leadEig hA hg ≤ ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ ∧
      (⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ = ‖g‖ ^ 2 / leadEig hA hg ↔
        ∀ i, hA.isHermitian.eigenvalues i < leadEig hA hg →
          ⟪hA.isHermitian.eigenvectorBasis i, g⟫_ℝ = 0) := by
  have hcard := card_pos_of_ne_zero hg
  set hAh := hA.isHermitian; set lam₁ := leadEig hA hg
  have hterm (i : ι) : lam₁⁻¹ * ⟪hAh.eigenvectorBasis i, g⟫_ℝ ^ 2 ≤
      (hAh.eigenvalues i)⁻¹ * ⟪hAh.eigenvectorBasis i, g⟫_ℝ ^ 2 := by
    by_cases hc : ⟪hAh.eigenvectorBasis i, g⟫_ℝ = 0
    · simp [hc]
    · have hμ_ne : hAh.eigenvalues i ≠ 0 :=
        fun h ↦ hc (inner_eigenvector_eq_zero_of_eigenvalues_eq_zero hAh hg_mem h)
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (lt_of_le_of_ne (hA.eigenvalues_nonneg i) hμ_ne.symm)
          (eigenvalues_le_eigenvalues₀_zero hAh hcard i)) (sq_nonneg _)
  have hlhs : ‖g‖ ^ 2 / lam₁ = ∑ i, lam₁⁻¹ * ⟪hAh.eigenvectorBasis i, g⟫_ℝ ^ 2 := by
    rw [← Finset.mul_sum, hAh.eigenvectorBasis.sum_sq_inner_right g, div_eq_inv_mul]
  rw [inner_hermitianPseudoInverse_eq_sum hAh g, hlhs]
  refine ⟨Finset.sum_le_sum fun i _ ↦ hterm i, ?_⟩
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le fun i _ ↦ hterm i]
  refine ⟨fun heq i hlt ↦ ?_, fun h0 i _ ↦ ?_⟩
  · by_contra hc
    have hμ_ne : hAh.eigenvalues i ≠ 0 :=
      fun h ↦ hc (inner_eigenvector_eq_zero_of_eigenvalues_eq_zero hAh hg_mem h)
    exact (mul_lt_mul_of_pos_right
      (inv_strictAnti₀ (lt_of_le_of_ne (hA.eigenvalues_nonneg i) hμ_ne.symm) hlt)
      (sq_pos_of_ne_zero hc)).ne (heq i (Finset.mem_univ i))
  · by_cases hlt : hAh.eigenvalues i < lam₁
    · simp [h0 i hlt]
    · rw [le_antisymm (eigenvalues_le_eigenvalues₀_zero hAh hcard i) (not_lt.mp hlt)]

private lemma maxEigenvalue_le_trace_and_eq_iff {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) (hlam₁ : 0 < leadEig hA hg) :
    leadEig hA hg ≤ A.trace ∧
      (A.trace = leadEig hA hg ↔
        (∀ i, hA.isHermitian.eigenvalues i < leadEig hA hg → hA.isHermitian.eigenvalues i = 0) ∧
          (Finset.univ.filter fun i ↦ hA.isHermitian.eigenvalues i = leadEig hA hg).card = 1) := by
  have hcard := card_pos_of_ne_zero hg
  set hAh := hA.isHermitian; set lam₁ := leadEig hA hg
  set S := Finset.univ.filter fun i ↦ hAh.eigenvalues i = lam₁
  set T := Finset.univ.filter fun i ↦ ¬(hAh.eigenvalues i = lam₁)
  obtain ⟨i_max, hi_max⟩ := exists_eigenvalues_eq_eigenvalues₀_zero hAh hcard
  have hS_pos : 1 ≤ S.card :=
    Finset.one_le_card.mpr ⟨i_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_max⟩⟩
  have htr : A.trace = (S.card : ℝ) * lam₁ + ∑ i ∈ T, hAh.eigenvalues i := by
    have h1 : A.trace = ∑ i, hAh.eigenvalues i := by simpa using hAh.trace_eq_sum_eigenvalues
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ hAh.eigenvalues i = lam₁)]
    congr 1
    calc ∑ i ∈ S, hAh.eigenvalues i = ∑ _ ∈ S, lam₁ :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ = (S.card : ℝ) * lam₁ := by simp
  set R := ∑ i ∈ T, hAh.eigenvalues i
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ hA.eigenvalues_nonneg i
  have hS_ge : lam₁ ≤ (S.card : ℝ) * lam₁ :=
    le_mul_of_one_le_left hlam₁.le (by exact_mod_cast hS_pos)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun ⟨hsub, hcard1⟩ ↦ ?_⟩⟩
  · have hc : (S.card : ℝ) = 1 := mul_right_cancel₀ hlam₁.ne' (by linarith)
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hA.eigenvalues_nonneg i).mp
      (by linarith : R = 0)
    exact ⟨fun i hlt ↦ hall_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.ne⟩),
      by exact_mod_cast hc⟩
  · have hR_zero : R = 0 := Finset.sum_eq_zero fun i hi ↦ hsub i
      (lt_of_le_of_ne (eigenvalues_le_eigenvalues₀_zero hAh hcard i) (Finset.mem_filter.mp hi).2)
    rw [htr, hcard1, Nat.cast_one, one_mul, hR_zero, add_zero]

private lemma tracePinvObj_eq_min_of_isMinOn {α : ℝ} {g : EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) :
    (∀ i, hH.isHermitian.eigenvalues i < leadEig hH hg →
      ⟪hH.isHermitian.eigenvectorBasis i, g⟫_ℝ = 0) ∧
    (∀ i, hH.isHermitian.eigenvalues i < leadEig hH hg → hH.isHermitian.eigenvalues i = 0) ∧
    (Finset.univ.filter fun i ↦ hH.isHermitian.eigenvalues i = leadEig hH hg).card = 1 ∧
    leadEig hH hg = ‖g‖ / α := by
  set lam₁ := leadEig hH hg
  have hlam₁ : 0 < lam₁ := pos_eigenvalues₀_zero_of_mem_range hH hg hg_mem
  have hpinv := norm_sq_div_le_inner_hermitianPseudoInverse hH hg hg_mem
  have htr := maxEigenvalue_le_trace_and_eq_iff hH hg hlam₁
  have hscal := two_mul_mul_le_sq_mul_add_div α ‖g‖ hlam₁
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hle_opt : tracePinvObj α g H ≤ 2 * α * ‖g‖ := by
    have hm : tracePinvObj α g H ≤ tracePinvObj α g (optGradUpdateHessian α g) :=
      hmin ⟨posSemidef_optGradUpdateHessian hα.le g, mem_range_optGradUpdateHessian hα.ne' g⟩
    rwa [tracePinvObj_optGradUpdateHessian hα.ne' hg] at hm
  rw [tracePinvObj_apply] at hle_opt
  have htr_mul : α ^ 2 * lam₁ ≤ α ^ 2 * H.trace := mul_le_mul_of_nonneg_left htr.1 hα2.le
  have hpinv_eq : ⟪g, H.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ = ‖g‖ ^ 2 / lam₁ := by linarith
  have htr_eq : H.trace = lam₁ := mul_left_cancel₀ hα2.ne' (by linarith)
  exact ⟨hpinv.2.mp hpinv_eq, (htr.2.mp htr_eq).1, (htr.2.mp htr_eq).2,
    (sq_mul_add_div_eq_two_mul_mul_iff hα hlam₁).mp (by linarith)⟩

private lemma exists_single_leading_coord_eq {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0)
    (halign : ∀ i, hA.isHermitian.eigenvalues i < leadEig hA hg →
      ⟪hA.isHermitian.eigenvectorBasis i, g⟫_ℝ = 0)
    (hcard1 : (Finset.univ.filter fun i ↦ hA.isHermitian.eigenvalues i = leadEig hA hg).card = 1) :
    ∃ i₀ : ι, hA.isHermitian.eigenvalues i₀ = leadEig hA hg ∧
      (∀ i, i ≠ i₀ → hA.isHermitian.eigenvalues i < leadEig hA hg) ∧
      g = ⟪hA.isHermitian.eigenvectorBasis i₀, g⟫_ℝ • hA.isHermitian.eigenvectorBasis i₀ := by
  obtain ⟨i₀, hi₀S⟩ := Finset.card_eq_one.mp hcard1
  have hi₀_mem : i₀ ∈ Finset.univ.filter fun i ↦ hA.isHermitian.eigenvalues i = leadEig hA hg := by
    rw [hi₀S]; exact Finset.mem_singleton_self i₀
  have hne_lt (i : ι) (hi : i ≠ i₀) : hA.isHermitian.eigenvalues i < leadEig hA hg := by
    refine lt_of_le_of_ne (eigenvalues_le_eigenvalues₀_zero hA.isHermitian
      (card_pos_of_ne_zero hg) i) fun heq ↦ hi ?_
    have hm : i ∈ Finset.univ.filter (fun j ↦ hA.isHermitian.eigenvalues j = leadEig hA hg) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
    rwa [hi₀S, Finset.mem_singleton] at hm
  refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, hne_lt, ?_⟩
  conv_lhs => rw [← hA.isHermitian.eigenvectorBasis.sum_repr' g]
  rw [Finset.sum_eq_single i₀]
  · intro i _ hi; rw [halign i (hne_lt i hi), zero_smul]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

private lemma eq_smul_vecMulVec_of_spectral_conditions {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0)
    (halign : ∀ i, hA.isHermitian.eigenvalues i < leadEig hA hg →
      ⟪hA.isHermitian.eigenvectorBasis i, g⟫_ℝ = 0)
    (hsub : ∀ i, hA.isHermitian.eigenvalues i < leadEig hA hg → hA.isHermitian.eigenvalues i = 0)
    (hcard1 : (Finset.univ.filter fun i ↦ hA.isHermitian.eigenvalues i = leadEig hA hg).card = 1) :
    A = (leadEig hA hg / ‖g‖ ^ 2) • Matrix.vecMulVec g.ofLp g.ofLp := by
  obtain ⟨i₀, hi₀_eq, hne_lt, hg_eq⟩ := exists_single_leading_coord_eq hA hg halign hcard1
  set v := hA.isHermitian.eigenvectorBasis
  set c₀ := ⟪v i₀, g⟫_ℝ
  have hc₀_sq : c₀ ^ 2 = ‖g‖ ^ 2 := by
    have h := congrArg (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2) hg_eq
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, v.orthonormal.1 i₀, one_pow,
      mul_one, eq_comm] using h
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hg) (by rw [← hc₀_sq, h0, zero_pow two_ne_zero])
  have hv_eq : v i₀ = c₀⁻¹ • g := by
    calc v i₀ = c₀⁻¹ • (c₀ • v i₀) := by rw [smul_smul, inv_mul_cancel₀ hc₀_ne, one_smul]
      _ = c₀⁻¹ • g := by rw [← hg_eq]
  apply Matrix.toEuclideanLin.injective; ext1 x
  conv_lhs => rw [← v.sum_repr' x]
  rw [map_sum, Finset.sum_eq_single i₀]
  · rw [map_smul, toEuclideanLin_eigenvectorBasis_real, hi₀_eq, smul_smul, hv_eq,
      inner_smul_left, smul_smul, map_smul, LinearMap.smul_apply, toEuclideanLin_vecMulVec_self,
      smul_smul, real_inner_comm g x]
    simp only [conj_trivial]; congr 1; rw [← hc₀_sq]; field_simp [hc₀_ne]
  · intro i _ hi
    rw [map_smul, toEuclideanLin_eigenvectorBasis_real, hsub i (hne_lt i hi), zero_smul, smul_zero]
  · intro h; exact (h (Finset.mem_univ i₀)).elim

/-- **Spectral Lemma 1 (subleading eigenvector orthogonality)**: for any minimizer `H` of
`tracePinvObj α g` (`0 < α`, `g ≠ 0`), `g` is orthogonal to every subleading eigenvector of `H`. -/
theorem inner_eigenvector_eq_zero_of_isMinOn_tracePinvObj {α : ℝ} {g : EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) {i : ι}
    (hi : hH.isHermitian.eigenvalues i <
      hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩) :
    ⟪hH.isHermitian.eigenvectorBasis i, g⟫_ℝ = 0 :=
  (tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin).1 i hi

/-- **Spectral Lemma 1 (leading-eigenspace span)**: for any minimizer `H` of `tracePinvObj α g`
(`0 < α`, `g ≠ 0`), `g` lies in the span of the leading eigenvectors of `H`. -/
theorem mem_span_leading_eigenvectors_of_isMinOn_tracePinvObj {α : ℝ} {g : EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) :
    g ∈ Submodule.span ℝ (hH.isHermitian.eigenvectorBasis ''
      {i : ι | hH.isHermitian.eigenvalues i =
        hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩}) := by
  set S_span := Submodule.span ℝ (hH.isHermitian.eigenvectorBasis ''
    {i : ι | hH.isHermitian.eigenvalues i = leadEig hH hg})
  obtain ⟨halign, _, hcard1, _⟩ := tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin
  obtain ⟨i₀, hi₀_eq, _, hg_eq⟩ := exists_single_leading_coord_eq hH hg halign hcard1
  rw [hg_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i₀, hi₀_eq, rfl⟩)

/-- **Spectral Lemma 1 (leading-eigenspace equation)**: for any minimizer `H` of `tracePinvObj α g`
(`0 < α`, `g ≠ 0`), `H.toEuclideanLin g = λ₁ • g` where `λ₁` is the largest eigenvalue of `H`. -/
theorem toEuclideanLin_eq_maxEigenvalue_smul_of_isMinOn_tracePinvObj {α : ℝ}
    {g : EuclideanSpace ℝ ι} {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) :
    H.toEuclideanLin g = (hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩) • g := by
  obtain ⟨halign, _, hcard1, _⟩ := tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin
  obtain ⟨i₀, hi₀_eq, _, hg_eq⟩ := exists_single_leading_coord_eq hH hg halign hcard1
  calc H.toEuclideanLin g
      = H.toEuclideanLin (⟪hH.isHermitian.eigenvectorBasis i₀, g⟫_ℝ •
          hH.isHermitian.eigenvectorBasis i₀) := by rw [← hg_eq]
    _ = (leadEig hH hg) • (⟪hH.isHermitian.eigenvectorBasis i₀, g⟫_ℝ •
          hH.isHermitian.eigenvectorBasis i₀) := by
        rw [map_smul, toEuclideanLin_eigenvectorBasis_real, hi₀_eq, smul_comm]
    _ = (leadEig hH hg) • g := by rw [← hg_eq]

/-- **Spectral Lemma 2 (vanishing of subleading eigenvalues)**: for any minimizer `H` of
`tracePinvObj α g` (`0 < α`, `g ≠ 0`), every eigenvalue of `H` strictly below `λ₁` vanishes. -/
theorem eigenvalues_eq_zero_of_lt_maxEigenvalue_of_isMinOn_tracePinvObj {α : ℝ}
    {g : EuclideanSpace ℝ ι} {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) {i : ι}
    (hi : hH.isHermitian.eigenvalues i <
      hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩) :
    hH.isHermitian.eigenvalues i = 0 :=
  (tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin).2.1 i hi

/-- **Spectral Lemma 3 (multiplicity one of leading eigenvalue)**: for any minimizer `H` of
`tracePinvObj α g` (`0 < α`, `g ≠ 0`), the largest eigenvalue `λ₁` of `H` has multiplicity `1`. -/
theorem card_leading_eigenvalues_eq_one_of_isMinOn_tracePinvObj {α : ℝ} {g : EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) :
    (Finset.univ.filter fun i ↦
        hH.isHermitian.eigenvalues i =
          hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩).card = 1 :=
  (tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin).2.2.1

/-- **Spectral Lemma 3 (rank-one and trace = `λ₁`)**: for any minimizer `H` of `tracePinvObj α g`
(`0 < α`, `g ≠ 0`), `H` has rank `1` and `H.trace = λ₁`. -/
theorem rank_and_trace_of_isMinOn_tracePinvObj {α : ℝ} {g : EuclideanSpace ℝ ι}
    {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) :
    H.rank = 1 ∧ H.trace = hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩ := by
  obtain ⟨_, hsub, hcard1, _⟩ := tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin
  have hlam₁ : 0 < leadEig hH hg := pos_eigenvalues₀_zero_of_mem_range hH hg hg_mem
  have htr := (maxEigenvalue_le_trace_and_eq_iff hH hg hlam₁).2.mpr ⟨hsub, hcard1⟩
  have hfilt : (Finset.univ.filter fun i ↦ hH.isHermitian.eigenvalues i ≠ 0) =
      Finset.univ.filter fun i ↦ hH.isHermitian.eigenvalues i = leadEig hH hg := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hne ↦ ?_, fun heq ↦ heq ▸ hlam₁.ne'⟩
    by_contra hne_lam
    exact hne (hsub i (lt_of_le_of_ne
      (eigenvalues_le_eigenvalues₀_zero hH.isHermitian (card_pos_of_ne_zero hg) i) hne_lam))
  rw [hH.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype, hfilt, hcard1]
  exact ⟨rfl, htr⟩

/-- **Spectral Lemma 3 (unit leading eigenvector alignment)**: for any minimizer `H` of
`tracePinvObj α g` (`0 < α`, `g ≠ 0`), any leading eigenvector equals `±(‖g‖⁻¹ • g)`. -/
theorem leading_eigenvector_eq_smul_or_neg_smul_of_isMinOn_tracePinvObj {α : ℝ}
    {g : EuclideanSpace ℝ ι} {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) {j₀ : ι}
    (hj₀ : hH.isHermitian.eigenvalues j₀ =
      hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩) :
    hH.isHermitian.eigenvectorBasis j₀ = ‖g‖⁻¹ • g ∨
      hH.isHermitian.eigenvectorBasis j₀ = -(‖g‖⁻¹ • g) := by
  obtain ⟨halign, _, hcard1, _⟩ := tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin
  obtain ⟨i₀, _, hne_lt, hg_eq⟩ := exists_single_leading_coord_eq hH hg halign hcard1
  have hj_eq : j₀ = i₀ := by by_contra hne; exact (hne_lt j₀ hne).ne hj₀
  subst hj_eq
  have hnorm : |⟪hH.isHermitian.eigenvectorBasis j₀, g⟫_ℝ| = ‖g‖ := by
    have h := congrArg norm hg_eq
    simpa only [norm_smul, Real.norm_eq_abs, hH.isHermitian.eigenvectorBasis.orthonormal.1 j₀,
      mul_one, eq_comm] using h
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
  rcases eq_or_eq_neg_of_abs_eq hnorm with hc | hc
  · left
    calc hH.isHermitian.eigenvectorBasis j₀
        = ‖g‖⁻¹ • (‖g‖ • hH.isHermitian.eigenvectorBasis j₀) := by
          rw [smul_smul, inv_mul_cancel₀ hgn, one_smul]
      _ = ‖g‖⁻¹ • g := by rw [← hc, ← hg_eq]
  · right
    calc hH.isHermitian.eigenvectorBasis j₀
        = -(‖g‖⁻¹ • (-‖g‖ • hH.isHermitian.eigenvectorBasis j₀)) := by
          rw [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hgn, one_smul, neg_neg]
      _ = -(‖g‖⁻¹ • g) := by rw [← hc, ← hg_eq]

/-- **Spectral Lemma 3 & optimal eigenvalue**: for any minimizer `H` of `tracePinvObj α g` (`0 < α`,
`g ≠ 0`), `H = (λ₁ / ‖g‖ ^ 2) • g gᵀ` and `λ₁ = ‖g‖ / α`. -/
theorem eq_smul_vecMulVec_and_maxEigenvalue_of_isMinOn_tracePinvObj {α : ℝ}
    {g : EuclideanSpace ℝ ι} {H : Matrix ι ι ℝ} (hα : 0 < α) (hg : g ≠ 0) (hH : H.PosSemidef)
    (hg_mem : g ∈ LinearMap.range H.toEuclideanLin)
    (hmin : IsMinOn (tracePinvObj α g)
      {A : Matrix ι ι ℝ | A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin} H) :
    H = (hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩ / ‖g‖ ^ 2) •
        Matrix.vecMulVec g.ofLp g.ofLp ∧
      hH.isHermitian.eigenvalues₀ ⟨0, card_pos_of_ne_zero hg⟩ = ‖g‖ / α := by
  obtain ⟨halign, hsub, hcard1, hlam⟩ := tracePinvObj_eq_min_of_isMinOn hα hg hH hg_mem hmin
  exact ⟨eq_smul_vecMulVec_of_spectral_conditions hH hg halign hsub hcard1, hlam⟩

/-- Global lower bound: for `0 ≤ α`, `A.PosSemidef`, and `g ∈ LinearMap.range A.toEuclideanLin`,
`2 * α * ‖g‖ ≤ tracePinvObj α g A`. -/
theorem two_mul_mul_norm_le_tracePinvObj {α : ℝ} {g : EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ}
    (hα : 0 ≤ α) (hA : A.PosSemidef) (hg_mem : g ∈ LinearMap.range A.toEuclideanLin) :
    2 * α * ‖g‖ ≤ tracePinvObj α g A := by
  by_cases hg : g = 0
  · subst hg; rw [norm_zero, mul_zero, tracePinvObj_apply, map_zero, inner_zero_right, add_zero]
    exact mul_nonneg (sq_nonneg α) (trace_nonneg_and_eq_zero_iff_of_posSemidef hA).1
  · by_cases hα0 : α = 0
    · subst hα0; simp only [mul_zero, zero_mul, tracePinvObj_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      exact inner_toEuclideanLin_nonneg_of_posSemidef
        (Matrix.posSemidef_hermitianPseudoInverse hA) g
    · have hlam₁ := pos_eigenvalues₀_zero_of_mem_range hA hg hg_mem
      have hpinv := (norm_sq_div_le_inner_hermitianPseudoInverse hA hg hg_mem).1
      have htr := mul_le_mul_of_nonneg_left (maxEigenvalue_le_trace_and_eq_iff hA hg hlam₁).1
        (sq_nonneg α)
      have hscal := two_mul_mul_le_sq_mul_add_div α ‖g‖ hlam₁
      rw [tracePinvObj_apply]; linarith

/-- Sharp equality characterization: when `0 < α`, `g ≠ 0`, `A.PosSemidef`, and
`g ∈ LinearMap.range A.toEuclideanLin`, `tracePinvObj α g A = 2 * α * ‖g‖` holds if and only if
`A = (1 / (α * ‖g‖)) • Matrix.vecMulVec g.ofLp g.ofLp`. -/
theorem tracePinvObj_eq_two_mul_mul_norm_iff {α : ℝ} {g : EuclideanSpace ℝ ι} {A : Matrix ι ι ℝ}
    (hα : 0 < α) (hg : g ≠ 0) (hA : A.PosSemidef)
    (hg_mem : g ∈ LinearMap.range A.toEuclideanLin) :
    tracePinvObj α g A = 2 * α * ‖g‖ ↔
      A = (1 / (α * ‖g‖)) • Matrix.vecMulVec g.ofLp g.ofLp := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · have hmin : IsMinOn (tracePinvObj α g)
        {B : Matrix ι ι ℝ | B.PosSemidef ∧ g ∈ LinearMap.range B.toEuclideanLin} A :=
      fun B hB ↦ heq.symm ▸ two_mul_mul_norm_le_tracePinvObj hα.le hB.1 hB.2
    obtain ⟨hform, hlam⟩ := eq_smul_vecMulVec_and_maxEigenvalue_of_isMinOn_tracePinvObj
      hα hg hA hg_mem hmin
    rw [hform, hlam]; congr 1
    have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    field_simp [hα.ne', hgn]
  · rw [h, ← optGradUpdateHessian_def]; exact tracePinvObj_optGradUpdateHessian hα.ne' hg

/-! ### Section 4: Gaussian `L¹` norm and unique global optimality of `optGradUpdate` -/

/-- Exact `L¹` integral of `optGradUpdate α z₀ g` under `isotropicGaussian z₀ α` (`0 < α`). -/
theorem integral_abs_optGradUpdate_isotropicGaussian {α : ℝ} (hα : 0 < α)
    (z₀ g : EuclideanSpace ℝ ι) :
    ∫ z, |optGradUpdate α z₀ g z| ∂(isotropicGaussian z₀ α) = α * ‖g‖ := by
  by_cases hg : g = 0
  · subst hg; simp
  · rw [integral_abs_eq_of_quadraticFun_nonneg α (optGradUpdate_nonneg hα z₀ g)
      (optGradUpdate_eq_quadraticFun α z₀ g), trace_optGradUpdateHessian hα.ne' hg]
    field_simp [hα.ne']; ring

/-- Exact real-valued `L¹` seminorm of `optGradUpdate α z₀ g` under `isotropicGaussian z₀ α`
(`0 < α`). -/
theorem toReal_eLpNorm_optGradUpdate_isotropicGaussian {α : ℝ} (hα : 0 < α)
    (z₀ g : EuclideanSpace ℝ ι) :
    (MeasureTheory.eLpNorm (optGradUpdate α z₀ g) 1 (isotropicGaussian z₀ α)).toReal =
      α * ‖g‖ := by
  by_cases hg : g = 0
  · subst hg; simp [show optGradUpdate α z₀ (0 : EuclideanSpace ℝ ι) = 0 by ext; simp]
  · rw [toReal_eLpNorm_one_eq_of_quadraticFun_nonneg α (optGradUpdate_nonneg hα z₀ g)
      (optGradUpdate_eq_quadraticFun α z₀ g), trace_optGradUpdateHessian hα.ne' hg]
    field_simp [hα.ne']; ring

private lemma exists_centered_of_nonneg_fderiv {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hfderiv : fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)) :
    ∃ (A : Matrix ι ι ℝ) (c₀ : ℝ), A.PosSemidef ∧ g ∈ LinearMap.range A.toEuclideanLin ∧
      (1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ ≤ c₀ ∧
      q = quadraticFun A z₀ g c₀ := by
  obtain ⟨A, g', c₀, hA, hq_eq⟩ := (isQuadraticFun_iff_exists_quadraticFun z₀).mp hq
  have hg' : g' = g := by
    rw [hq_eq, fderiv_quadraticFun_self] at hfderiv
    exact neg_injective ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective hfderiv)
  subst g'
  obtain ⟨hpsd, hg_mem, hc₀⟩ := (forall_nonneg_quadraticFun_iff hA).mp (hq_eq ▸ hnn)
  exact ⟨A, c₀, hpsd, hg_mem, hc₀, hq_eq⟩

/-- **Global `L¹` optimality of `optGradUpdate`**: for `0 < α`, `optGradUpdate α z₀ g` minimizes
`∫ z, |q z| ∂(isotropicGaussian z₀ α)` among all globally nonnegative quadratic functions `q` with
`fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)`. -/
theorem integral_abs_optGradUpdate_le {α : ℝ} {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hα : 0 < α) (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hfderiv : fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)) :
    ∫ z, |optGradUpdate α z₀ g z| ∂(isotropicGaussian z₀ α) ≤
      ∫ z, |q z| ∂(isotropicGaussian z₀ α) := by
  obtain ⟨A, c₀, hpsd, hg_mem, hc₀, hq_eq⟩ := exists_centered_of_nonneg_fderiv hnn hq hfderiv
  rw [integral_abs_optGradUpdate_isotropicGaussian hα,
    integral_abs_eq_of_quadraticFun_nonneg α hnn hq_eq]
  have htr := two_mul_mul_norm_le_tracePinvObj hα.le hpsd hg_mem
  rw [tracePinvObj_apply] at htr; linarith

/-- **Unique global `L¹` optimality of `optGradUpdate`**: for `0 < α` and any globally nonnegative
quadratic function `q` with `fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)`,
`∫ z, |q z| ∂(isotropicGaussian z₀ α) = ∫ z, |optGradUpdate α z₀ g z| ∂(isotropicGaussian z₀ α)`
holds if and only if `q = optGradUpdate α z₀ g`. -/
theorem integral_abs_eq_optGradUpdate_iff {α : ℝ} {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hα : 0 < α) (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hfderiv : fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)) :
    ∫ z, |q z| ∂(isotropicGaussian z₀ α) =
        ∫ z, |optGradUpdate α z₀ g z| ∂(isotropicGaussian z₀ α) ↔
      q = optGradUpdate α z₀ g := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨A, c₀, hpsd, hg_mem, hc₀, hq_eq⟩ := exists_centered_of_nonneg_fderiv hnn hq hfderiv
  rw [integral_abs_optGradUpdate_isotropicGaussian hα,
    integral_abs_eq_of_quadraticFun_nonneg α hnn hq_eq] at heq
  by_cases hg : g = 0
  · subst hg
    simp only [norm_zero, mul_zero, map_zero, inner_zero_right] at heq hc₀
    have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    obtain ⟨htr_nn, htr_iff⟩ := trace_nonneg_and_eq_zero_iff_of_posSemidef hpsd
    have hc₀_zero : c₀ = 0 := by nlinarith
    have hA0 : A = 0 := htr_iff.mp (by nlinarith)
    ext z; simp [hq_eq, hA0, hc₀_zero]
  · have htr_le := two_mul_mul_norm_le_tracePinvObj hα.le hpsd hg_mem
    rw [tracePinvObj_apply] at htr_le
    have hc₀_eq : c₀ = (1 / 2 : ℝ) * ⟪g, A.hermitianPseudoInverse.toEuclideanLin g⟫_ℝ := by
      linarith
    have hobj_eq : tracePinvObj α g A = 2 * α * ‖g‖ := by rw [tracePinvObj_apply]; linarith
    have hA_eq : A = optGradUpdateHessian α g := by
      rw [optGradUpdateHessian_def]
      exact (tracePinvObj_eq_two_mul_mul_norm_iff hα hg hpsd hg_mem).mp hobj_eq
    have hc₀_val : c₀ = (α / 2) * ‖g‖ := by
      have h := tracePinvObj_optGradUpdateHessian hα.ne' hg
      rw [tracePinvObj_apply, trace_optGradUpdateHessian hα.ne' hg] at h
      rw [hc₀_eq, hA_eq]
      have h1 : α ^ 2 * (‖g‖ / α) = α * ‖g‖ := by field_simp [hα.ne']
      linarith
    rw [hq_eq, hA_eq, hc₀_val, ← optGradUpdate_eq_quadraticFun]

private lemma eLpNorm_one_eq_ofReal_integral_abs_of_isQuadraticFun
    {q : EuclideanSpace ℝ ι → ℝ} (z₀ : EuclideanSpace ℝ ι) (α : ℝ)
    (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q) :
    MeasureTheory.eLpNorm q 1 (isotropicGaussian z₀ α) =
      ENNReal.ofReal (∫ z, |q z| ∂(isotropicGaussian z₀ α)) := by
  obtain ⟨A, g', c₀, _, rfl⟩ := (isQuadraticFun_iff_exists_quadraticFun z₀).mp hq
  have hne : MeasureTheory.eLpNorm (quadraticFun A z₀ g' c₀) 1 (isotropicGaussian z₀ α) ≠ ⊤ :=
    (memLp_one_iff_integrable.mpr
      (integrable_quadraticFun_isotropicGaussian A z₀ g' c₀ α)).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hne, toReal_eLpNorm_one_eq_of_quadraticFun_nonneg α hnn rfl,
    integral_abs_eq_of_quadraticFun_nonneg α hnn rfl]

/-- **Global `eLpNorm` optimality of `optGradUpdate`** under `isotropicGaussian z₀ α` (`0 < α`). -/
theorem eLpNorm_optGradUpdate_le {α : ℝ} {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hα : 0 < α) (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hfderiv : fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)) :
    MeasureTheory.eLpNorm (optGradUpdate α z₀ g) 1 (isotropicGaussian z₀ α) ≤
      MeasureTheory.eLpNorm q 1 (isotropicGaussian z₀ α) := by
  rw [eLpNorm_one_eq_ofReal_integral_abs_of_isQuadraticFun z₀ α (optGradUpdate_nonneg hα z₀ g)
      (isQuadraticFun_optGradUpdate α z₀ g),
    eLpNorm_one_eq_ofReal_integral_abs_of_isQuadraticFun z₀ α hnn hq]
  exact ENNReal.ofReal_le_ofReal (integral_abs_optGradUpdate_le hα hnn hq hfderiv)

/-- **Unique global `eLpNorm` optimality of `optGradUpdate`** under `isotropicGaussian z₀ α`
(`0 < α`). -/
theorem eLpNorm_eq_optGradUpdate_iff {α : ℝ} {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hα : 0 < α) (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hfderiv : fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)) :
    MeasureTheory.eLpNorm q 1 (isotropicGaussian z₀ α) =
        MeasureTheory.eLpNorm (optGradUpdate α z₀ g) 1 (isotropicGaussian z₀ α) ↔
      q = optGradUpdate α z₀ g := by
  rw [eLpNorm_one_eq_ofReal_integral_abs_of_isQuadraticFun z₀ α hnn hq,
    eLpNorm_one_eq_ofReal_integral_abs_of_isQuadraticFun z₀ α (optGradUpdate_nonneg hα z₀ g)
      (isQuadraticFun_optGradUpdate α z₀ g),
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_nonneg fun _ ↦ abs_nonneg _)]
  exact integral_abs_eq_optGradUpdate_iff hα hnn hq hfderiv

/-- Gradient-form `eLpNorm` optimality of `optGradUpdate` (`gradient q z₀ = -g`, `0 < α`). -/
theorem eLpNorm_optGradUpdate_le_of_gradient {α : ℝ} {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hα : 0 < α) (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hgrad : gradient q z₀ = -g) :
    MeasureTheory.eLpNorm (optGradUpdate α z₀ g) 1 (isotropicGaussian z₀ α) ≤
      MeasureTheory.eLpNorm q 1 (isotropicGaussian z₀ α) :=
  eLpNorm_optGradUpdate_le hα hnn hq (by rw [← hgrad, toDual_gradient])

/-- Gradient-form unique `eLpNorm` optimality of `optGradUpdate` (`gradient q z₀ = -g`, `0 < α`). -/
theorem eLpNorm_eq_optGradUpdate_iff_of_gradient {α : ℝ} {z₀ g : EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι → ℝ} (hα : 0 < α) (hnn : ∀ z, 0 ≤ q z) (hq : IsQuadraticFun q)
    (hgrad : gradient q z₀ = -g) :
    MeasureTheory.eLpNorm q 1 (isotropicGaussian z₀ α) =
        MeasureTheory.eLpNorm (optGradUpdate α z₀ g) 1 (isotropicGaussian z₀ α) ↔
      q = optGradUpdate α z₀ g :=
  eLpNorm_eq_optGradUpdate_iff hα hnn hq (by rw [← hgrad, toDual_gradient])

/-- Set-level unique global optimality of `optGradUpdate α z₀ g` over the feasible cone of
nonnegative convex quadratic functions with center Fréchet derivative `-g` (`0 < α`). -/
theorem setOf_isMinOn_integral_abs_nonneg_convex_quadratic_eq {α : ℝ}
    (hα : 0 < α) (z₀ g : EuclideanSpace ℝ ι) :
    {q : EuclideanSpace ℝ ι → ℝ |
        ((∀ z, 0 ≤ q z) ∧ IsQuadraticFun q ∧ ConvexOn ℝ Set.univ q ∧
          fderiv ℝ q z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)) ∧
        IsMinOn (fun f ↦ ∫ z, |f z| ∂(isotropicGaussian z₀ α))
          {f | (∀ z, 0 ≤ f z) ∧ IsQuadraticFun f ∧ ConvexOn ℝ Set.univ f ∧
            fderiv ℝ f z₀ = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g)} q} =
      {optGradUpdate α z₀ g} := by
  have hfeas_opt : (∀ z, 0 ≤ optGradUpdate α z₀ g z) ∧
      IsQuadraticFun (optGradUpdate α z₀ g) ∧
      ConvexOn ℝ Set.univ (optGradUpdate α z₀ g) ∧
      fderiv ℝ (optGradUpdate α z₀ g) z₀ =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (-g) :=
    ⟨optGradUpdate_nonneg hα z₀ g, isQuadraticFun_optGradUpdate α z₀ g,
      convexOn_univ_optGradUpdate hα.le z₀ g, fderiv_optGradUpdate_self α z₀ g⟩
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, IsMinOn, IsMinFilter, eventually_principal]
  refine ⟨fun ⟨⟨hnn, hq, _, hfderiv⟩, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (integral_abs_eq_optGradUpdate_iff hα hnn hq hfderiv).mp
      (le_antisymm (hmin (optGradUpdate α z₀ g) hfeas_opt)
        (integral_abs_optGradUpdate_le hα hnn hq hfderiv))
  · subst h
    exact ⟨hfeas_opt, fun f ⟨hnn, hq, _, hfderiv⟩ ↦
      integral_abs_optGradUpdate_le hα hnn hq hfderiv⟩

end SpectralMinimization

/-! ### Section 4: Concrete `Fin 2` strict-optimality witness -/

section Witnesses

/-- Active `Fin 2` strict-optimality witness: the isotropic nonnegative convex quadratic
`q_iso(z) = (1 / 2) * ‖z‖ ^ 2 - z 0 + 1 / 2` shares the center gradient `-e₀` at `0` with
`optGradUpdate 1 0 e₀`, yet its Gaussian `L¹` norm under `isotropicGaussian 0 1` is `3 / 2 > 1`. -/
private theorem exists_fin_two_strict_isotropic_l1_gap_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2)) (q_iso : EuclideanSpace ℝ (Fin 2) → ℝ),
      g ≠ 0 ∧ (∀ z, 0 ≤ q_iso z) ∧ IsQuadraticFun q_iso ∧ ConvexOn ℝ Set.univ q_iso ∧
        gradient q_iso 0 = -g ∧
        ∫ z, |optGradUpdate 1 0 g z| ∂(isotropicGaussian 0 1) = 1 ∧
        ∫ z, |q_iso z| ∂(isotropicGaussian 0 1) = 3 / 2 := by
  let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hg_norm : ‖g‖ = 1 := by simp [g]
  have hg_ne : g ≠ 0 := norm_ne_zero_iff.mp (by rw [hg_norm]; exact one_ne_zero)
  let q_iso : EuclideanSpace ℝ (Fin 2) → ℝ :=
    quadraticFun (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 g (1 / 2)
  have hone_pinv : (1 : Matrix (Fin 2) (Fin 2) ℝ).hermitianPseudoInverse = 1 :=
    (Matrix.eq_hermitianPseudoInverse_of_penrose Matrix.isHermitian_one
      (by simp) (by simp) (by simp) (by simp)).symm
  have hnn : ∀ z, 0 ≤ q_iso z := by
    refine (forall_nonneg_quadraticFun_iff Matrix.isSymm_one).mpr
      ⟨Matrix.PosSemidef.one, ⟨g, by simp⟩, ?_⟩
    rw [hone_pinv]; simp [hg_norm]
  refine ⟨g, q_iso, hg_ne, hnn, isQuadraticFun_quadraticFun ..,
    (convexOn_univ_quadraticFun_iff Matrix.isSymm_one).mpr Matrix.PosSemidef.one,
    gradient_quadraticFun_self .., ?_, ?_⟩
  · rw [integral_abs_optGradUpdate_isotropicGaussian zero_lt_one, hg_norm, mul_one]
  · rw [integral_abs_eq_of_quadraticFun_nonneg 1 hnn rfl, Matrix.trace_one, Fintype.card_fin]
    norm_num

end Witnesses

end PaperLib.Optimization
