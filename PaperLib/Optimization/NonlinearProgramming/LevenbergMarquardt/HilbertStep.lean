module

public import PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Hilbert-Space Levenberg–Marquardt Steps, Local Error Bounds, and Armijo Backtracking

Reusable formalization of the Hilbert-space Levenberg–Marquardt (LM) operator `J† ∘ J + α I`,
regularized Gauss–Newton quadratic subproblem optimality, residual-energy identities, the
Euclidean matrix bridge to `PaperLib.Optimization.lmStep`, the Yamashita–Fukushima local error
bound from an injective Jacobian, Armijo backtracking line search with `IsLMIterateSeq`, and a
spectral lower bound on the zero set `Z` via the eigenbasis of `J† ∘ J` (without SVD). The
Fan–Yuan (2005) local Q-quadratic convergence theorem and concrete witnesses live in
`PaperLib.Optimization.NonlinearProgramming.LevenbergMarquardt.LocalConvergence`.

## Main declarations

- **Hilbert-space LM step & quadratic subproblem**: `PaperLib.Optimization.lmHilbertOp`,
  `PaperLib.Optimization.lmHilbertOp_isSymmetric`,
  `PaperLib.Optimization.lmHilbertOp_isSelfAdjoint`,
  `PaperLib.Optimization.inner_lmHilbertOp_self`, `PaperLib.Optimization.lmHilbertOp_coercive`,
  `PaperLib.Optimization.lmHilbertOp_pos`, `PaperLib.Optimization.lmHilbertOp_injective`,
  `PaperLib.Optimization.lmHilbertOp_bijective`, `PaperLib.Optimization.lmHilbertOp_isUnit`,
  `PaperLib.Optimization.lmHilbertEquiv`, `PaperLib.Optimization.lmHilbertStep`,
  `PaperLib.Optimization.lmHilbertOp_lmHilbertStep`,
  `PaperLib.Optimization.lmHilbertStep_eq_of_apply`,
  `PaperLib.Optimization.lmHilbertStep_eq_zero_iff`, `PaperLib.Optimization.lmHilbertQuadModel`,
  `PaperLib.Optimization.isMinOn_lmHilbertQuadModel_iff`,
  `PaperLib.Optimization.existsUnique_isMinOn_lmHilbertQuadModel`,
  `PaperLib.Optimization.lmHilbertQuadModel_lmHilbertStep_lt_zero`.
- **Residual-energy identities & Euclidean matrix bridge**:
  `PaperLib.Optimization.adjoint_add_lmHilbertStep`,
  `PaperLib.Optimization.neg_inner_adjoint_lmHilbertStep`,
  `PaperLib.Optimization.inner_adjoint_lmHilbertStep_neg`,
  `PaperLib.Optimization.norm_sq_lmHilbertStep_energy`,
  `PaperLib.Optimization.norm_sq_lmHilbertStep_le`,
  `PaperLib.Optimization.armijo_rhs_ge_of_lmHilbertStep`,
  `PaperLib.Optimization.adjoint_toEuclideanLin_apply`,
  `PaperLib.Optimization.adjoint_clm_eq_transpose_mulVec`,
  `PaperLib.Optimization.lmHilbertOp_toEuclideanLin_apply`,
  `PaperLib.Optimization.lmHilbertStep_toEuclideanLin`,
  `PaperLib.Optimization.lmHilbertStep_eq_lmStep`,
  `PaperLib.Optimization.lmHilbertQuadModel_eq_two_mul_lmQuadModel`.
- **Yamashita–Fukushima local error bound**:
  `PaperLib.Optimization.localNormBound_of_injective_fderiv`,
  `PaperLib.Optimization.localErrorBound_of_injective_fderiv`,
  `PaperLib.Optimization.localErrorBound_of_functionInjective_fderiv`,
  `PaperLib.Optimization.localErrorBound_of_linearIndependent_cols`.
- **Armijo line search, LM iterate sequences & spectral lower bound**:
  `PaperLib.Optimization.IsArmijoStep`, `PaperLib.Optimization.IsStrictArmijoStep`,
  `PaperLib.Optimization.exists_strictArmijo_of_adjoint_ne_zero`,
  `PaperLib.Optimization.exists_armijo_of_differentiableAt`,
  `PaperLib.Optimization.lmArmijoExp`, `PaperLib.Optimization.lmArmijoStepSize`,
  `PaperLib.Optimization.lmArmijoSeq`, `PaperLib.Optimization.IsLMIterateSeq`,
  `PaperLib.Optimization.lmArmijoSeq_isLMIterateSeq`,
  `PaperLib.Optimization.norm_sub_fderiv_le_of_fderiv_lipschitzOn`,
  `PaperLib.Optimization.exists_closest_zero_of_mem_ball`,
  `PaperLib.Optimization.eigenvalue_ge_sq_of_localErrorBound`,
  `PaperLib.Optimization.eigenvectorBasis_eigenvalue_ge_sq_of_localErrorBound`.

## References

- J. J. Moré, *The Levenberg–Marquardt algorithm: Implementation and theory*,
  Lecture Notes in Mathematics 630, Springer (1978), 105–116, `doi:10.1007/bfb0067700`.
- N. Yamashita and M. Fukushima, *On the rate of convergence of the Levenberg–Marquardt method*,
  Computing Supplementa 15, Springer (2001), 239–249, `doi:10.1007/978-3-7091-6217-0_18`.
- J.-Y. Fan and Y.-X. Yuan, *On the quadratic convergence of the Levenberg–Marquardt method
  without nonsingularity assumption*, Computing 74 (2005), 23–39, `doi:10.1007/s00607-004-0083-1`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed.,
  Springer (2006), `doi:10.1007/978-0-387-40065-5`.
- Å. Björck, *Numerical Methods for Least Squares Problems*,
  SIAM (1996), `doi:10.1137/1.9781611971484`.
- H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*,
  Springer (1996), `doi:10.1007/978-94-009-1740-8`.
-/

public section

open Filter Matrix Metric Optimization Set
open scoped Topology RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Hilbert-Space Levenberg–Marquardt Step, Quadratic Model, and Energy Identities -/

section HilbertLM

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Damped normal operator `J† ∘ J + α I` on a finite-dimensional real inner product space. -/
@[expose] noncomputable def lmHilbertOp (J : E →L[ℝ] F) (α : ℝ) : E →L[ℝ] E :=
  J.adjoint.comp J + α • ContinuousLinearMap.id ℝ E

/-- Definitional equality for `PaperLib.Optimization.lmHilbertOp`. -/
lemma lmHilbertOp_def (J : E →L[ℝ] F) (α : ℝ) :
    lmHilbertOp J α = J.adjoint.comp J + α • ContinuousLinearMap.id ℝ E := rfl

@[simp, grind =]
lemma lmHilbertOp_apply (J : E →L[ℝ] F) (α : ℝ) (v : E) :
    lmHilbertOp J α v = J.adjoint (J v) + α • v := rfl

/-- `PaperLib.Optimization.lmHilbertOp J α` is symmetric with respect to the real inner product. -/
theorem lmHilbertOp_isSymmetric (J : E →L[ℝ] F) (α : ℝ) :
    (lmHilbertOp J α : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, lmHilbertOp_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    real_inner_comm (J v) (J u)]

/-- `PaperLib.Optimization.lmHilbertOp J α` is self-adjoint. -/
theorem lmHilbertOp_isSelfAdjoint (J : E →L[ℝ] F) (α : ℝ) :
    IsSelfAdjoint (lmHilbertOp J α) :=
  (lmHilbertOp_isSymmetric J α).isSelfAdjoint

/-- Quadratic-form identity `⟪v, (J† J + α I) v⟫ = ‖J v‖^2 + α * ‖v‖^2`. -/
theorem inner_lmHilbertOp_self (J : E →L[ℝ] F) (α : ℝ) (v : E) :
    ⟪v, lmHilbertOp J α v⟫ = ‖J v‖ ^ 2 + α * ‖v‖ ^ 2 := by
  rw [lmHilbertOp_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Coercivity lower bound `α * ‖v‖^2 ≤ ⟪v, lmHilbertOp J α v⟫` for `0 ≤ α`. -/
theorem lmHilbertOp_coercive (J : E →L[ℝ] F) {α : ℝ} (_hα : 0 ≤ α) (v : E) :
    α * ‖v‖ ^ 2 ≤ ⟪v, lmHilbertOp J α v⟫ := by
  rw [inner_lmHilbertOp_self]; linarith [sq_nonneg ‖J v‖]

/-- Strict positivity `0 < ⟪v, lmHilbertOp J α v⟫` for `0 < α` and `v ≠ 0`. -/
theorem lmHilbertOp_pos (J : E →L[ℝ] F) {α : ℝ} (hα : 0 < α) {v : E} (hv : v ≠ 0) :
    0 < ⟪v, lmHilbertOp J α v⟫ := by
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hpos : 0 < α * ‖v‖ ^ 2 := mul_pos hα hv_sq
  linarith [lmHilbertOp_coercive J hα.le v]

/-- For `0 < α`, `PaperLib.Optimization.lmHilbertOp J α` is injective. -/
theorem lmHilbertOp_injective (J : E →L[ℝ] F) {α : ℝ} (hα : 0 < α) :
    Function.Injective (lmHilbertOp J α) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv0
  have hpos := lmHilbertOp_pos J hα hv0
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
  rw [hv, inner_zero_right] at hpos
  exact lt_irrefl 0 hpos

/-- For `0 < α`, `PaperLib.Optimization.lmHilbertOp J α` is bijective on finite-dimensional `E`. -/
theorem lmHilbertOp_bijective (J : E →L[ℝ] F) {α : ℝ} (hα : 0 < α) :
    Function.Bijective (lmHilbertOp J α) :=
  ⟨lmHilbertOp_injective J hα,
    LinearMap.injective_iff_surjective.mp (lmHilbertOp_injective J hα)⟩

/-- Continuous linear equivalence induced by `lmHilbertOp J α` when `0 < α`. -/
@[expose] noncomputable def lmHilbertEquiv (J : E →L[ℝ] F) {α : ℝ} (hα : 0 < α) : E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (lmHilbertOp J α).toLinearMap
    (lmHilbertOp_bijective J hα)).toContinuousLinearEquiv

@[simp]
lemma lmHilbertEquiv_apply (J : E →L[ℝ] F) {α : ℝ} (hα : 0 < α) (v : E) :
    lmHilbertEquiv J hα v = lmHilbertOp J α v := rfl

/-- For `0 < α`, `PaperLib.Optimization.lmHilbertOp J α` is a unit in `E →L[ℝ] E`. -/
theorem lmHilbertOp_isUnit (J : E →L[ℝ] F) {α : ℝ} (hα : 0 < α) :
    IsUnit (lmHilbertOp J α) := by
  refine ⟨⟨lmHilbertOp J α, (lmHilbertEquiv J hα).symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext v
    change lmHilbertEquiv J hα ((lmHilbertEquiv J hα).symm v) = v
    exact (lmHilbertEquiv J hα).apply_symm_apply v
  · ext v
    change (lmHilbertEquiv J hα).symm (lmHilbertEquiv J hα v) = v
    exact (lmHilbertEquiv J hα).symm_apply_apply v

/-- Hilbert-space Levenberg–Marquardt step solving `(J† ∘ J + α I) d = -J† r` for `0 < α`
(and defaulting to `0` when `α ≤ 0`). -/
@[expose] noncomputable def lmHilbertStep (J : E →L[ℝ] F) (r : F) (α : ℝ) : E := by
  classical
  exact if hα : 0 < α then (lmHilbertEquiv J hα).symm (-(J.adjoint r)) else 0

/-- For `0 < α`, `lmHilbertStep J r α` solves `(J† ∘ J + α I) d = -J† r`. -/
theorem lmHilbertOp_lmHilbertStep (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    lmHilbertOp J α (lmHilbertStep J r α) = -(J.adjoint r) := by
  classical
  simp only [lmHilbertStep, hα, ↓reduceDIte]
  exact (lmHilbertEquiv J hα).apply_symm_apply (-(J.adjoint r))

/-- Uniqueness of the Hilbert-space damped normal equation solution for `0 < α`. -/
theorem lmHilbertStep_eq_of_apply {J : E →L[ℝ] F} {r : F} {α : ℝ} {d : E} (hα : 0 < α)
    (hd : lmHilbertOp J α d = -(J.adjoint r)) : d = lmHilbertStep J r α :=
  (lmHilbertOp_injective J hα) (hd.trans (lmHilbertOp_lmHilbertStep J r hα).symm)

/-- When `α ≤ 0`, `lmHilbertStep J r α` defaults to `0`. -/
lemma lmHilbertStep_of_nonpos (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : α ≤ 0) :
    lmHilbertStep J r α = 0 := by
  classical
  simp [lmHilbertStep, not_lt.mpr hα]

/-- Whenever `J† r = 0`, `lmHilbertStep J r α = 0`. -/
theorem lmHilbertStep_zero_grad (J : E →L[ℝ] F) {r : F} (α : ℝ) (hgrad : J.adjoint r = 0) :
    lmHilbertStep J r α = 0 := by
  by_cases hα : 0 < α
  · exact (lmHilbertStep_eq_of_apply hα (by simp [hgrad])).symm
  · exact lmHilbertStep_of_nonpos J r (not_lt.mp hα)

@[simp, grind =]
lemma lmHilbertStep_zero_res (J : E →L[ℝ] F) (α : ℝ) : lmHilbertStep J 0 α = 0 :=
  lmHilbertStep_zero_grad J α (by simp)

/-- For `0 < α`, `lmHilbertStep J r α = 0` iff `J† r = 0`. -/
theorem lmHilbertStep_eq_zero_iff (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    lmHilbertStep J r α = 0 ↔ J.adjoint r = 0 := by
  refine ⟨fun h ↦ ?_, lmHilbertStep_zero_grad J α⟩
  have hmul := lmHilbertOp_lmHilbertStep J r hα
  rw [h, map_zero] at hmul
  exact neg_eq_zero.mp hmul.symm

end HilbertLM

section HilbertQuadModel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Hilbert-space regularized Gauss–Newton quadratic model `‖r + J d‖^2 + α * ‖d‖^2`. -/
@[expose] def lmHilbertQuadModel (J : E →L[ℝ] F) (r : F) (α : ℝ) (d : E) : ℝ :=
  ‖r + J d‖ ^ 2 + α * ‖d‖ ^ 2

/-- Definitional equality for `PaperLib.Optimization.lmHilbertQuadModel`. -/
lemma lmHilbertQuadModel_def (J : E →L[ℝ] F) (r : F) (α : ℝ) (d : E) :
    lmHilbertQuadModel J r α d = ‖r + J d‖ ^ 2 + α * ‖d‖ ^ 2 := rfl

@[simp, grind =]
lemma lmHilbertQuadModel_apply (J : E →L[ℝ] F) (r : F) (α : ℝ) (d : E) :
    lmHilbertQuadModel J r α d = ‖r + J d‖ ^ 2 + α * ‖d‖ ^ 2 := rfl

@[grind =]
lemma lmHilbertQuadModel_zero (J : E →L[ℝ] F) (r : F) (α : ℝ) :
    lmHilbertQuadModel J r α 0 = ‖r‖ ^ 2 := by
  simp

/-- For `0 ≤ α`, `lmHilbertQuadModel J r α d` is nonnegative. -/
theorem lmHilbertQuadModel_nonneg (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 ≤ α) (d : E) :
    0 ≤ lmHilbertQuadModel J r α d :=
  add_nonneg (sq_nonneg _) (mul_nonneg hα (sq_nonneg _))

end HilbertQuadModel

section HilbertQuadModelOpt

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Exact second-order difference expansion of `PaperLib.Optimization.lmHilbertQuadModel`. -/
theorem lmHilbertQuadModel_sub_eq (J : E →L[ℝ] F) (r : F) (α : ℝ) (z w : E) :
    lmHilbertQuadModel J r α w - lmHilbertQuadModel J r α z =
      2 * ⟪lmHilbertOp J α z + J.adjoint r, w - z⟫ + ⟪w - z, lmHilbertOp J α (w - z)⟫ := by
  have hwz : w = z + (w - z) := (add_sub_cancel z w).symm
  rw [lmHilbertQuadModel_def, lmHilbertQuadModel_def, inner_lmHilbertOp_self]
  conv_lhs =>
    lhs
    rw [hwz, map_add, ← add_assoc]
  simp only [norm_add_sq_real, lmHilbertOp_apply, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Exact quadratic excess around `lmHilbertStep J r α` when `0 < α`. -/
theorem lmHilbertQuadModel_sub_lmHilbertStep (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α)
    (d : E) :
    lmHilbertQuadModel J r α d - lmHilbertQuadModel J r α (lmHilbertStep J r α) =
      ‖J (d - lmHilbertStep J r α)‖ ^ 2 + α * ‖d - lmHilbertStep J r α‖ ^ 2 := by
  rw [lmHilbertQuadModel_sub_eq, lmHilbertOp_lmHilbertStep J r hα, neg_add_cancel,
    inner_zero_left, mul_zero, zero_add, inner_lmHilbertOp_self]

/-- Global optimality inequality: `lmHilbertStep J r α` minimizes `lmHilbertQuadModel J r α`. -/
theorem lmHilbertQuadModel_lmHilbertStep_le (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α)
    (d : E) :
    lmHilbertQuadModel J r α (lmHilbertStep J r α) ≤ lmHilbertQuadModel J r α d := by
  have hsub := lmHilbertQuadModel_sub_lmHilbertStep J r hα d
  have hnn : 0 ≤ ‖J (d - lmHilbertStep J r α)‖ ^ 2 + α * ‖d - lmHilbertStep J r α‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg _))
  linarith

/-- Strict global optimality of `lmHilbertStep J r α` for every `d ≠ lmHilbertStep J r α`. -/
theorem lmHilbertQuadModel_lmHilbertStep_lt_of_ne (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α)
    {d : E} (hd : d ≠ lmHilbertStep J r α) :
    lmHilbertQuadModel J r α (lmHilbertStep J r α) < lmHilbertQuadModel J r α d := by
  have hsub := lmHilbertQuadModel_sub_lmHilbertStep J r hα d
  have hpos : 0 < α * ‖d - lmHilbertStep J r α‖ ^ 2 :=
    mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd)))
  linarith [sq_nonneg ‖J (d - lmHilbertStep J r α)‖]

/-- Characterization of global minimizers of `lmHilbertQuadModel J r α` when `0 < α`. -/
theorem isMinOn_lmHilbertQuadModel_iff (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) (d : E) :
    IsMinOn (lmHilbertQuadModel J r α) univ d ↔ d = lmHilbertStep J r α := by
  refine ⟨fun hmin ↦ ?_, fun hd w _ ↦ hd ▸ lmHilbertQuadModel_lmHilbertStep_le J r hα w⟩
  by_contra hne
  have hlt := lmHilbertQuadModel_lmHilbertStep_lt_of_ne J r hα hne
  have hle : lmHilbertQuadModel J r α d ≤ lmHilbertQuadModel J r α (lmHilbertStep J r α) :=
    hmin (mem_univ _)
  linarith

/-- Existence and uniqueness of the global minimizer of `lmHilbertQuadModel J r α` for `0 < α`. -/
theorem existsUnique_isMinOn_lmHilbertQuadModel (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    ∃! d, IsMinOn (lmHilbertQuadModel J r α) univ d :=
  ⟨lmHilbertStep J r α, (isMinOn_lmHilbertQuadModel_iff J r hα _).mpr rfl,
    fun d hd ↦ (isMinOn_lmHilbertQuadModel_iff J r hα d).mp hd⟩

/-- Strict model decrease relative to `0` holds iff `J† r ≠ 0`. -/
theorem lmHilbertQuadModel_lmHilbertStep_lt_zero (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    lmHilbertQuadModel J r α (lmHilbertStep J r α) < lmHilbertQuadModel J r α 0 ↔
      J.adjoint r ≠ 0 := by
  have hsub := lmHilbertQuadModel_sub_lmHilbertStep J r hα 0
  rw [zero_sub, norm_neg, map_neg, norm_neg] at hsub
  constructor
  · intro hlt hgrad
    rw [lmHilbertStep_zero_grad J α hgrad] at hlt
    exact lt_irrefl _ hlt
  · intro hgrad
    have hd0 : lmHilbertStep J r α ≠ 0 := mt (lmHilbertStep_eq_zero_iff J r hα).mp hgrad
    have hpos : 0 < α * ‖lmHilbertStep J r α‖ ^ 2 :=
      mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hd0))
    linarith [sq_nonneg ‖J (lmHilbertStep J r α)‖]

/-! #### Residual-Energy Identities for `lmHilbertStep` -/

/-- Exact adjoint optimality equation `J† (r + J d) = -(α • d)` for `d = lmHilbertStep J r α`. -/
theorem adjoint_add_lmHilbertStep (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    J.adjoint (r + J (lmHilbertStep J r α)) = -(α • lmHilbertStep J r α) := by
  have hstat := lmHilbertOp_lmHilbertStep J r hα
  rw [lmHilbertOp_apply] at hstat
  rw [map_add]
  exact eq_neg_of_add_eq_zero_left (by
    calc
      J.adjoint r + J.adjoint (J (lmHilbertStep J r α)) + α • lmHilbertStep J r α
          = (J.adjoint (J (lmHilbertStep J r α)) + α • lmHilbertStep J r α) + J.adjoint r := by
            abel
      _ = -J.adjoint r + J.adjoint r := by rw [hstat]
      _ = 0 := neg_add_cancel _)

/-- Exact directional-derivative identity `-⟪J† r, d⟫ = ‖J d‖^2 + α * ‖d‖^2` for `0 < α`. -/
theorem neg_inner_adjoint_lmHilbertStep (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    -⟪J.adjoint r, lmHilbertStep J r α⟫ =
      ‖J (lmHilbertStep J r α)‖ ^ 2 + α * ‖lmHilbertStep J r α‖ ^ 2 := by
  have h1 : ⟪lmHilbertStep J r α, lmHilbertOp J α (lmHilbertStep J r α)⟫ =
      -⟪J.adjoint r, lmHilbertStep J r α⟫ := by
    rw [lmHilbertOp_lmHilbertStep J r hα, inner_neg_right, real_inner_comm]
  rw [← h1, inner_lmHilbertOp_self]

/-- Strict descent `⟪J† r, lmHilbertStep J r α⟫ < 0` whenever `0 < α` and `J† r ≠ 0`. -/
theorem inner_adjoint_lmHilbertStep_neg (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α)
    (hgrad : J.adjoint r ≠ 0) : ⟪J.adjoint r, lmHilbertStep J r α⟫ < 0 := by
  have hd0 : lmHilbertStep J r α ≠ 0 := mt (lmHilbertStep_eq_zero_iff J r hα).mp hgrad
  have hpos : 0 < α * ‖lmHilbertStep J r α‖ ^ 2 :=
    mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hd0))
  linarith [neg_inner_adjoint_lmHilbertStep J r hα, sq_nonneg ‖J (lmHilbertStep J r α)‖]

/-- Exact residual-energy identity `‖J d‖^2 + 2 α ‖d‖^2 = ‖r‖^2 - ‖r + J d‖^2` for `0 < α`. -/
theorem norm_sq_lmHilbertStep_energy (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    ‖J (lmHilbertStep J r α)‖ ^ 2 + 2 * α * ‖lmHilbertStep J r α‖ ^ 2 =
      ‖r‖ ^ 2 - ‖r + J (lmHilbertStep J r α)‖ ^ 2 := by
  have hneg := neg_inner_adjoint_lmHilbertStep J r hα
  rw [ContinuousLinearMap.adjoint_inner_left] at hneg
  rw [norm_add_sq_real]
  linarith

/-- Energy bound `‖J d‖^2 + α * ‖d‖^2 ≤ ‖r‖^2` for `d = lmHilbertStep J r α` and `0 < α`. -/
theorem norm_sq_lmHilbertStep_le (J : E →L[ℝ] F) (r : F) {α : ℝ} (hα : 0 < α) :
    ‖J (lmHilbertStep J r α)‖ ^ 2 + α * ‖lmHilbertStep J r α‖ ^ 2 ≤ ‖r‖ ^ 2 := by
  have henergy := norm_sq_lmHilbertStep_energy J r hα
  have hnn : 0 ≤ α * ‖lmHilbertStep J r α‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  linarith [sq_nonneg ‖r + J (lmHilbertStep J r α)‖]

/-- Armijo lower bound `(1 - σ) * ‖r‖^2 ≤ ‖r‖^2 + σ * ⟪J† r, lmHilbertStep J r α⟫` for
`0 ≤ σ` and `0 < α`. -/
theorem armijo_rhs_ge_of_lmHilbertStep (J : E →L[ℝ] F) (r : F) {α σ : ℝ} (hα : 0 < α)
    (hσ : 0 ≤ σ) :
    (1 - σ) * ‖r‖ ^ 2 ≤ ‖r‖ ^ 2 + σ * ⟪J.adjoint r, lmHilbertStep J r α⟫ := by
  have hbd : -⟪J.adjoint r, lmHilbertStep J r α⟫ ≤ ‖r‖ ^ 2 := by
    rw [neg_inner_adjoint_lmHilbertStep J r hα]
    exact norm_sq_lmHilbertStep_le J r hα
  nlinarith

end HilbertQuadModelOpt

/-! #### Bridge to Matrix `PaperLib.Optimization.lmStep` on `EuclideanSpace` -/

section EuclideanBridge

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Adjoint of `Matrix.toEuclideanLin J` acts on `EuclideanSpace ℝ m` as `Jᵀ *ᵥ r.ofLp`. -/
theorem adjoint_toEuclideanLin_apply (J : Matrix m n ℝ) (r : EuclideanSpace ℝ m) :
    (Matrix.toEuclideanLin J).toContinuousLinearMap.adjoint r =
      WithLp.toLp 2 (Jᵀ *ᵥ r.ofLp) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, star_trivial,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm (J *ᵥ u.ofLp) r.ofLp,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm (Jᵀ *ᵥ r.ofLp)]

/-- Adjoint of `J : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` in terms of its Jacobian
matrix `M` with respect to the standard orthonormal bases. -/
theorem adjoint_clm_eq_transpose_mulVec {J : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m}
    {M : Matrix m n ℝ}
    (hM : M = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis J.toLinearMap)
    (r : EuclideanSpace ℝ m) :
    J.adjoint r = WithLp.toLp 2 (Mᵀ *ᵥ r.ofLp) := by
  have htoLin : (Matrix.toEuclideanLin M).toContinuousLinearMap = J := by
    ext u i
    have hlin : Matrix.toEuclideanLin M = J.toLinearMap := by
      rw [hM, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    exact congrFun (congrArg WithLp.ofLp (congrArg (fun L ↦ L u) hlin)) i
  rw [← htoLin]
  exact adjoint_toEuclideanLin_apply M r

/-- Action of `PaperLib.Optimization.lmHilbertOp` for `Matrix.toEuclideanLin J` matches
`PaperLib.Optimization.lmMatrix J α`. -/
theorem lmHilbertOp_toEuclideanLin_apply (J : Matrix m n ℝ) (α : ℝ) (d : EuclideanSpace ℝ n) :
    lmHilbertOp (Matrix.toEuclideanLin J).toContinuousLinearMap α d =
      WithLp.toLp 2 (lmMatrix J α *ᵥ d.ofLp) := by
  ext i
  rw [lmHilbertOp_apply, adjoint_toEuclideanLin_apply, lmMatrix_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, PiLp.add_apply, PiLp.smul_apply,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Bridge theorem: for `0 < α`, `PaperLib.Optimization.lmHilbertStep` of
`Matrix.toEuclideanLin J` coincides with `PaperLib.Optimization.lmStep J r α`. -/
theorem lmHilbertStep_toEuclideanLin (J : Matrix m n ℝ) (r : m → ℝ) {α : ℝ} (hα : 0 < α) :
    lmHilbertStep (Matrix.toEuclideanLin J).toContinuousLinearMap (WithLp.toLp 2 r) α =
      WithLp.toLp 2 (lmStep J r α) := by
  symm
  refine lmHilbertStep_eq_of_apply hα ?_
  rw [lmHilbertOp_toEuclideanLin_apply, WithLp.ofLp_toLp, lmMatrix_mulVec_lmStep J r hα,
    adjoint_toEuclideanLin_apply, WithLp.ofLp_toLp]
  rfl

/-- Bridge theorem for an arbitrary `J : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m` with matrix
`M`: `(lmHilbertStep J r α).ofLp = lmStep M r.ofLp α` for `0 < α`. -/
theorem lmHilbertStep_eq_lmStep {J : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m}
    {M : Matrix m n ℝ}
    (hM : M = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis J.toLinearMap)
    (r : EuclideanSpace ℝ m) {α : ℝ} (hα : 0 < α) :
    (lmHilbertStep J r α).ofLp = lmStep M r.ofLp α := by
  have htoLin : (Matrix.toEuclideanLin M).toContinuousLinearMap = J := by
    ext u i
    have hlin : Matrix.toEuclideanLin M = J.toLinearMap := by
      rw [hM, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    exact congrFun (congrArg WithLp.ofLp (congrArg (fun L ↦ L u) hlin)) i
  rw [← htoLin]
  have hr : r = WithLp.toLp 2 r.ofLp := rfl
  conv_lhs => rw [hr, lmHilbertStep_toEuclideanLin M r.ofLp hα]

/-- Exact scaling relation `lmHilbertQuadModel = 2 * lmQuadModel` on `EuclideanSpace`. -/
theorem lmHilbertQuadModel_eq_two_mul_lmQuadModel (J : Matrix m n ℝ) (r : EuclideanSpace ℝ m)
    (α : ℝ) (d : EuclideanSpace ℝ n) :
    lmHilbertQuadModel (Matrix.toEuclideanLin J).toContinuousLinearMap r α d =
      2 * lmQuadModel J r.ofLp α d.ofLp := by
  rw [lmHilbertQuadModel_def, lmQuadModel_def, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hsum1 : ∑ i : m, ((r + (Matrix.toEuclideanLin J).toContinuousLinearMap d).ofLp i) ^ 2 =
      (r.ofLp + J *ᵥ d.ofLp) ⬝ᵥ (r.ofLp + J *ᵥ d.ofLp) := by
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, dotProduct, pow_two]
    rfl
  have hsum2 : ∑ i : n, (d.ofLp i) ^ 2 = d.ofLp ⬝ᵥ d.ofLp := by
    simp only [dotProduct, pow_two]
  rw [hsum1, hsum2]
  ring

end EuclideanBridge

/-! ### 2. Yamashita–Fukushima Local Error Bound from Injective Jacobian -/

section LocalErrorBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- If `r : E → F` is Fréchet differentiable at `zBar` with `r zBar = 0` and
`LinearMap.ker (fderiv ℝ r zBar : E →L[ℝ] F) = ⊥`, then `C * ‖z - zBar‖ ≤ ‖r z‖` near `zBar`. -/
theorem localNormBound_of_injective_fderiv {r : E → F} {zBar : E}
    (hr : DifferentiableAt ℝ r zBar) (hzBar : r zBar = 0)
    (hker : LinearMap.ker (fderiv ℝ r zBar : E →ₗ[ℝ] F) = ⊥) :
    ∃ C > 0, ∃ δ > 0, ∀ z ∈ Metric.ball zBar δ, C * ‖z - zBar‖ ≤ ‖r z‖ := by
  obtain ⟨K, hK_pos, hK⟩ := (fderiv ℝ r zBar).toLinearMap.exists_antilipschitzWith hker
  have hKr_pos : (0 : ℝ) < (K : ℝ) := hK_pos
  let c₀ : ℝ := (K : ℝ)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hKr_pos
  have hbound : ∀ᶠ z in 𝓝 zBar,
      ‖r z - r zBar - fderiv ℝ r zBar (z - zBar)‖ ≤ (c₀ / 2) * ‖z - zBar‖ :=
    hr.hasFDerivAt.isLittleO.bound (half_pos hc₀_pos)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff_ball.mp hbound
  refine ⟨c₀ / 2, half_pos hc₀_pos, δ, hδ_pos, fun z hz ↦ ?_⟩
  have hlin : c₀ * ‖z - zBar‖ ≤ ‖fderiv ℝ r zBar (z - zBar)‖ := by
    have hanti := hK.le_mul_dist (z - zBar) 0
    simp only [map_zero, dist_zero_right] at hanti
    change ‖z - zBar‖ ≤ (K : ℝ) * ‖fderiv ℝ r zBar (z - zBar)‖ at hanti
    rw [mul_comm, ← le_div_iff₀ hc₀_pos, div_eq_inv_mul, inv_inv]
    exact hanti
  have herr := hδ z hz
  rw [hzBar, sub_zero] at herr
  have htri : ‖fderiv ℝ r zBar (z - zBar)‖ - ‖r z - fderiv ℝ r zBar (z - zBar)‖ ≤ ‖r z‖ := by
    have h := norm_add_le (r z) (fderiv ℝ r zBar (z - zBar) - r z)
    rw [add_sub_cancel, norm_sub_rev] at h
    linarith
  linarith

omit [FiniteDimensional ℝ F] in
/-- **Yamashita–Fukushima local error bound**: if `r : E → F` is Fréchet differentiable at `zBar`
with `r zBar = 0` and `LinearMap.ker (fderiv ℝ r zBar : E →ₗ[ℝ] F) = ⊥`, then there exist
`C > 0` and `δ > 0` such that `C * Metric.infDist z {w | r w = 0} ≤ ‖r z‖` on `ball zBar δ`. -/
theorem localErrorBound_of_injective_fderiv {r : E → F} {zBar : E}
    (hr : DifferentiableAt ℝ r zBar) (hzBar : r zBar = 0)
    (hker : LinearMap.ker (fderiv ℝ r zBar : E →ₗ[ℝ] F) = ⊥) :
    ∃ C > 0, ∃ δ > 0, ∀ z ∈ Metric.ball zBar δ,
      C * Metric.infDist z {w | r w = 0} ≤ ‖r z‖ := by
  obtain ⟨C, hC_pos, δ, hδ_pos, hnorm⟩ := localNormBound_of_injective_fderiv hr hzBar hker
  refine ⟨C, hC_pos, δ, hδ_pos, fun z hz ↦ ?_⟩
  have hinf : Metric.infDist z {w | r w = 0} ≤ ‖z - zBar‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem (x := z) (s := {w | r w = 0}) hzBar
  exact (mul_le_mul_of_nonneg_left hinf hC_pos.le).trans (hnorm z hz)

omit [FiniteDimensional ℝ F] in
/-- Equivalent statement of `PaperLib.Optimization.localErrorBound_of_injective_fderiv` using
`Function.Injective (fderiv ℝ r zBar)`. -/
theorem localErrorBound_of_functionInjective_fderiv {r : E → F} {zBar : E}
    (hr : DifferentiableAt ℝ r zBar) (hzBar : r zBar = 0)
    (hinj : Function.Injective (fderiv ℝ r zBar)) :
    ∃ C > 0, ∃ δ > 0, ∀ z ∈ Metric.ball zBar δ,
      C * Metric.infDist z {w | r w = 0} ≤ ‖r z‖ :=
  localErrorBound_of_injective_fderiv hr hzBar (LinearMap.ker_eq_bot.mpr hinj)

/-- Matrix-rank corollary on `EuclideanSpace`: linearly independent Jacobian columns at `zBar`
with `r zBar = 0` imply the local error bound. -/
theorem localErrorBound_of_linearIndependent_cols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {r : EuclideanSpace ℝ n → EuclideanSpace ℝ m} {zBar : EuclideanSpace ℝ n}
    (hr : DifferentiableAt ℝ r zBar) (hzBar : r zBar = 0) {J : Matrix m n ℝ}
    (hJ : J = LinearMap.toMatrix (EuclideanSpace.basisFun n ℝ).toBasis
      (EuclideanSpace.basisFun m ℝ).toBasis (fderiv ℝ r zBar).toLinearMap)
    (hcols : LinearIndependent ℝ (fun j i ↦ J i j)) :
    ∃ C > 0, ∃ δ > 0, ∀ z ∈ Metric.ball zBar δ,
      C * Metric.infDist z {w | r w = 0} ≤ ‖r z‖ := by
  refine localErrorBound_of_functionInjective_fderiv hr hzBar ?_
  have htoLin : Matrix.toEuclideanLin J = (fderiv ℝ r zBar).toLinearMap := by
    rw [hJ, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  intro u v huv
  have hmul : J *ᵥ (u - v).ofLp = 0 := by
    have hdiff : (fderiv ℝ r zBar) (u - v) = 0 := by rw [map_sub, huv, sub_self]
    rw [← ContinuousLinearMap.coe_coe, ← htoLin, Matrix.toLpLin_apply] at hdiff
    exact congrArg WithLp.ofLp hdiff
  have hcomb : ∑ j : n, (u - v).ofLp j • (fun i : m ↦ J i j) = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul i
  have hzero := Fintype.linearIndependent_iff.mp hcols (u - v).ofLp hcomb
  ext j
  have hj := hzero j
  rw [PiLp.sub_apply, sub_eq_zero] at hj
  exact hj

end LocalErrorBound

/-! ### 3. Armijo Backtracking, LM Iterate Sequences, and Spectral Lower Bound on `Z` -/

section ArmijoAndSpectral

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Non-strict Armijo sufficient decrease condition for the squared residual norm `‖r ·‖^2`. -/
@[expose] def IsArmijoStep (r : E → F) (z d : E) (σ γ : ℝ) : Prop :=
  ‖r (z + γ • d)‖ ^ 2 ≤ ‖r z‖ ^ 2 + σ * γ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫

/-- Definitional equality for `PaperLib.Optimization.IsArmijoStep`. -/
lemma isArmijoStep_def (r : E → F) (z d : E) (σ γ : ℝ) :
    IsArmijoStep r z d σ γ =
      (‖r (z + γ • d)‖ ^ 2 ≤ ‖r z‖ ^ 2 + σ * γ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) := rfl

@[simp, grind =]
lemma isArmijoStep_iff {r : E → F} {z d : E} {σ γ : ℝ} :
    IsArmijoStep r z d σ γ ↔
      ‖r (z + γ • d)‖ ^ 2 ≤ ‖r z‖ ^ 2 + σ * γ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫ := Iff.rfl

/-- Strict Armijo sufficient decrease condition for the squared residual norm `‖r ·‖^2`. -/
@[expose] def IsStrictArmijoStep (r : E → F) (z d : E) (σ γ : ℝ) : Prop :=
  ‖r (z + γ • d)‖ ^ 2 < ‖r z‖ ^ 2 + σ * γ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫

/-- Definitional equality for `PaperLib.Optimization.IsStrictArmijoStep`. -/
lemma isStrictArmijoStep_def (r : E → F) (z d : E) (σ γ : ℝ) :
    IsStrictArmijoStep r z d σ γ =
      (‖r (z + γ • d)‖ ^ 2 < ‖r z‖ ^ 2 + σ * γ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) := rfl

@[simp, grind =]
lemma isStrictArmijoStep_iff {r : E → F} {z d : E} {σ γ : ℝ} :
    IsStrictArmijoStep r z d σ γ ↔
      ‖r (z + γ • d)‖ ^ 2 < ‖r z‖ ^ 2 + σ * γ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫ := Iff.rfl

/-- Strict Armijo decrease implies non-strict Armijo decrease. -/
theorem IsStrictArmijoStep.isArmijoStep {r : E → F} {z d : E} {σ γ : ℝ}
    (h : IsStrictArmijoStep r z d σ γ) : IsArmijoStep r z d σ γ :=
  le_of_lt h

private lemma hasDerivAt_norm_sq_line {r : E → F} {z d : E} (hr : DifferentiableAt ℝ r z) :
    HasDerivAt (fun t : ℝ ↦ ‖r (z + t • d)‖ ^ 2)
      (2 * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) 0 := by
  have hray : HasDerivAt (fun t : ℝ ↦ z + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z
  have hcomp_r : HasDerivAt (fun t : ℝ ↦ r (z + t • d)) ((fderiv ℝ r z) d) 0 := by
    have hf : HasFDerivAt r (fderiv ℝ r z) (z + (0 : ℝ) • d) := by
      simpa only [zero_smul, add_zero] using hr.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) hf hray
  have hnorm : HasDerivAt (fun t : ℝ ↦ ‖r (z + t • d)‖ ^ 2)
      (2 * ⟪r (z + (0 : ℝ) • d), (fderiv ℝ r z) d⟫) 0 :=
    HasDerivAt.norm_sq hcomp_r
  simpa only [zero_smul, add_zero, ContinuousLinearMap.adjoint_inner_left] using hnorm

/-- Whenever `r` is differentiable at `z`, `(fderiv ℝ r z)† (r z) ≠ 0`, `0 < α`, `σ < 1`,
`0 < ρ < 1`, and `0 < γ₀`, strict Armijo backtracking along
`d = lmHilbertStep (fderiv ℝ r z) (r z) α` terminates at some finite exponent `m : ℕ`. -/
theorem exists_strictArmijo_of_adjoint_ne_zero {r : E → F} {z : E} {α σ ρ γ₀ : ℝ}
    (hr : DifferentiableAt ℝ r z) (hgrad : (fderiv ℝ r z).adjoint (r z) ≠ 0)
    (hα : 0 < α) (hσ : σ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) :
    let d := lmHilbertStep (fderiv ℝ r z) (r z) α
    ∃ m : ℕ, IsStrictArmijoStep r z d σ (ρ ^ m * γ₀) := by
  intro d
  set D : ℝ := ⟪(fderiv ℝ r z).adjoint (r z), d⟫
  have hD : D < 0 := inner_adjoint_lmHilbertStep_neg (fderiv ℝ r z) (r z) hα hgrad
  have hderiv := hasDerivAt_norm_sq_line (d := d) hr
  have hslope : Tendsto (slope (fun t : ℝ ↦ ‖r (z + t • d)‖ ^ 2) 0) (𝓝[>] 0) (𝓝 (2 * D)) := by
    have hs := hderiv.tendsto_slope_zero_right
    have hfun :
        (fun t : ℝ ↦
          t⁻¹ • (‖r (z + (0 + t) • d)‖ ^ 2 - ‖r (z + (0 : ℝ) • d)‖ ^ 2)) =
          slope (fun t : ℝ ↦ ‖r (z + t • d)‖ ^ 2) 0 := by
      ext t; simp [slope_def_field, div_eq_inv_mul]
    rwa [hfun] at hs
  have hpow : Tendsto (fun m : ℕ ↦ ρ ^ m * γ₀) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const γ₀,
        .of_forall fun m ↦ mul_pos (pow_pos hρ0 m) hγ₀⟩
  have hlt_slope : 2 * D < σ * D := by nlinarith
  obtain ⟨m, hm⟩ := ((hslope.comp hpow).eventually (Iio_mem_nhds hlt_slope)).exists
  refine ⟨m, ?_⟩
  change slope (fun t : ℝ ↦ ‖r (z + t • d)‖ ^ 2) 0 (ρ ^ m * γ₀) < σ * D at hm
  rw [slope_def_field, sub_zero, zero_smul, add_zero,
    div_lt_iff₀ (mul_pos (pow_pos hρ0 m) hγ₀)] at hm
  rw [isStrictArmijoStep_iff]
  linarith

/-- Whenever `r` is differentiable at `z`, `0 < α`, `σ < 1`, `0 < ρ < 1`, and `0 < γ₀`, Armijo
backtracking along `d = lmHilbertStep (fderiv ℝ r z) (r z) α` terminates unconditionally. -/
theorem exists_armijo_of_differentiableAt {r : E → F} {z : E} {α σ ρ γ₀ : ℝ}
    (hr : DifferentiableAt ℝ r z) (hα : 0 < α) (hσ : σ < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) :
    let d := lmHilbertStep (fderiv ℝ r z) (r z) α
    ∃ m : ℕ, IsArmijoStep r z d σ (ρ ^ m * γ₀) := by
  intro d
  by_cases hgrad : (fderiv ℝ r z).adjoint (r z) = 0
  · refine ⟨0, ?_⟩
    have hd : d = 0 := lmHilbertStep_zero_grad (fderiv ℝ r z) α hgrad
    rw [isArmijoStep_iff, hd, smul_zero, add_zero, hgrad, inner_zero_left, mul_zero, add_zero]
  · obtain ⟨m, hm⟩ := exists_strictArmijo_of_adjoint_ne_zero hr hgrad hα hσ hρ0 hρ1 hγ₀
    exact ⟨m, hm.isArmijoStep⟩

/-- Least Armijo backtracking exponent via `Optimization.backtrackArmijoExp`. -/
noncomputable def lmArmijoExp (r : E → F) (σ ρ γ₀ : ℝ) (z d : E) : ℕ :=
  backtrackArmijoExp (fun t : ℝ ↦ ‖r (z + (t * γ₀) • d)‖ ^ 2) ρ σ
    (γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫)

/-- Selected Armijo backtracking step size `ρ ^ (lmArmijoExp r σ ρ γ₀ z d) * γ₀`. -/
@[expose] noncomputable def lmArmijoStepSize (r : E → F) (σ ρ γ₀ : ℝ) (z d : E) : ℝ :=
  ρ ^ lmArmijoExp r σ ρ γ₀ z d * γ₀

private lemma backtrack_cond_iff (r : E → F) (σ ρ γ₀ : ℝ) (z d : E) (m : ℕ) :
    (‖r (z + (ρ ^ m * γ₀) • d)‖ ^ 2 ≤
      ‖r (z + (0 * γ₀) • d)‖ ^ 2 +
        σ * ρ ^ m * (γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫)) ↔
      IsArmijoStep r z d σ (ρ ^ m * γ₀) := by
  rw [zero_mul, zero_smul, add_zero, isArmijoStep_iff]
  have hrhs : σ * ρ ^ m * (γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) =
      σ * (ρ ^ m * γ₀) * ⟪(fderiv ℝ r z).adjoint (r z), d⟫ := by ring
  rw [hrhs]

/-- Acceptance specification for `PaperLib.Optimization.lmArmijoExp`. -/
theorem lmArmijoExp_spec {r : E → F} {σ ρ γ₀ : ℝ} {z d : E}
    (h : ∃ m : ℕ, IsArmijoStep r z d σ (ρ ^ m * γ₀)) :
    IsArmijoStep r z d σ (lmArmijoStepSize r σ ρ γ₀ z d) := by
  have hex : ∃ m : ℕ, ‖r (z + (ρ ^ m * γ₀) • d)‖ ^ 2 ≤
      ‖r (z + (0 * γ₀) • d)‖ ^ 2 +
        σ * ρ ^ m * (γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) :=
    h.imp fun m hm ↦ (backtrack_cond_iff r σ ρ γ₀ z d m).mpr hm
  have hspec := backtrackArmijoExp_spec
    (φ := fun t : ℝ ↦ ‖r (z + (t * γ₀) • d)‖ ^ 2) (β := ρ) (σ := σ)
    (D := γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) hex
  exact (backtrack_cond_iff r σ ρ γ₀ z d (lmArmijoExp r σ ρ γ₀ z d)).mp hspec

/-- Minimality specification for `PaperLib.Optimization.lmArmijoExp`. -/
theorem lmArmijoExp_min {r : E → F} {σ ρ γ₀ : ℝ} {z d : E} {j : ℕ}
    (hj : j < lmArmijoExp r σ ρ γ₀ z d) : ¬ IsArmijoStep r z d σ (ρ ^ j * γ₀) := by
  have hfail : ‖r (z + (0 * γ₀) • d)‖ ^ 2 +
      σ * ρ ^ j * (γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) <
      ‖r (z + (ρ ^ j * γ₀) • d)‖ ^ 2 := backtrackArmijoExp_min hj
  rwa [← not_le, backtrack_cond_iff] at hfail

/-- If the initial trial step `γ₀` satisfies Armijo, then `lmArmijoExp = 0` and
`lmArmijoStepSize = γ₀`. -/
theorem lmArmijoStepSize_eq_init {r : E → F} {σ ρ γ₀ : ℝ} {z d : E}
    (h0 : IsArmijoStep r z d σ γ₀) : lmArmijoStepSize r σ ρ γ₀ z d = γ₀ := by
  have h0' : ‖r (z + (1 * γ₀) • d)‖ ^ 2 ≤
      ‖r (z + (0 * γ₀) • d)‖ ^ 2 + σ * (γ₀ * ⟪(fderiv ℝ r z).adjoint (r z), d⟫) := by
    simpa [one_mul, zero_mul, mul_assoc] using h0
  have hexp : lmArmijoExp r σ ρ γ₀ z d = 0 := backtrackArmijoExp_eq_zero h0'
  rw [lmArmijoStepSize, hexp, pow_zero, one_mul]

/-- Canonical Armijo-backtracked Levenberg–Marquardt iterate sequence starting from `z₀`. -/
@[expose] noncomputable def lmArmijoSeq (r : E → F) (η σ ρ γ₀ : ℝ) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => by
    classical
    let zk := lmArmijoSeq r η σ ρ γ₀ z₀ k
    exact if r zk = 0 then zk
    else
      let dk := lmHilbertStep (fderiv ℝ r zk) (r zk) (‖r zk‖ ^ η)
      zk + lmArmijoStepSize r σ ρ γ₀ zk dk • dk

@[simp]
lemma lmArmijoSeq_zero (r : E → F) (η σ ρ γ₀ : ℝ) (z₀ : E) :
    lmArmijoSeq r η σ ρ γ₀ z₀ 0 = z₀ := rfl

lemma lmArmijoSeq_succ (r : E → F) (η σ ρ γ₀ : ℝ) (z₀ : E) (k : ℕ) :
    lmArmijoSeq r η σ ρ γ₀ z₀ (k + 1) =
      by
        classical
        let zk := lmArmijoSeq r η σ ρ γ₀ z₀ k
        exact if r zk = 0 then zk
        else
          let dk := lmHilbertStep (fderiv ℝ r zk) (r zk) (‖r zk‖ ^ η)
          zk + lmArmijoStepSize r σ ρ γ₀ zk dk • dk := rfl

/-- Predicate characterizing valid Levenberg–Marquardt iterate sequences `(z, d, γ)` with
adaptive damping `λ_k = ‖r (z k)‖ ^ η` and Armijo backtracking from `γ₀`. -/
@[expose] def IsLMIterateSeq (r : E → F) (η σ ρ γ₀ : ℝ) (z : ℕ → E) (d : ℕ → E) (γ : ℕ → ℝ) :
    Prop :=
  ∀ k,
    (r (z k) = 0 → d k = 0 ∧ γ k = γ₀ ∧ z (k + 1) = z k) ∧
    (r (z k) ≠ 0 →
      d k = lmHilbertStep (fderiv ℝ r (z k)) (r (z k)) (‖r (z k)‖ ^ η) ∧
      (∃ m : ℕ, IsArmijoStep r (z k) (d k) σ (ρ ^ m * γ₀) ∧
        (∀ j < m, ¬ IsArmijoStep r (z k) (d k) σ (ρ ^ j * γ₀)) ∧
        γ k = ρ ^ m * γ₀) ∧
      z (k + 1) = z k + γ k • d k)

/-- Definitional equality for `PaperLib.Optimization.IsLMIterateSeq`. -/
lemma isLMIterateSeq_def (r : E → F) (η σ ρ γ₀ : ℝ) (z : ℕ → E) (d : ℕ → E) (γ : ℕ → ℝ) :
    IsLMIterateSeq r η σ ρ γ₀ z d γ =
      (∀ k,
        (r (z k) = 0 → d k = 0 ∧ γ k = γ₀ ∧ z (k + 1) = z k) ∧
        (r (z k) ≠ 0 →
          d k = lmHilbertStep (fderiv ℝ r (z k)) (r (z k)) (‖r (z k)‖ ^ η) ∧
          (∃ m : ℕ, IsArmijoStep r (z k) (d k) σ (ρ ^ m * γ₀) ∧
            (∀ j < m, ¬ IsArmijoStep r (z k) (d k) σ (ρ ^ j * γ₀)) ∧
            γ k = ρ ^ m * γ₀) ∧
          z (k + 1) = z k + γ k • d k)) := rfl

@[grind =]
lemma isLMIterateSeq_iff {r : E → F} {η σ ρ γ₀ : ℝ} {z : ℕ → E} {d : ℕ → E} {γ : ℕ → ℝ} :
    IsLMIterateSeq r η σ ρ γ₀ z d γ ↔
      ∀ k,
        (r (z k) = 0 → d k = 0 ∧ γ k = γ₀ ∧ z (k + 1) = z k) ∧
        (r (z k) ≠ 0 →
          d k = lmHilbertStep (fderiv ℝ r (z k)) (r (z k)) (‖r (z k)‖ ^ η) ∧
          (∃ m : ℕ, IsArmijoStep r (z k) (d k) σ (ρ ^ m * γ₀) ∧
            (∀ j < m, ¬ IsArmijoStep r (z k) (d k) σ (ρ ^ j * γ₀)) ∧
            γ k = ρ ^ m * γ₀) ∧
          z (k + 1) = z k + γ k • d k) := Iff.rfl

/-- Whenever `r` is differentiable along `lmArmijoSeq`, `lmArmijoSeq` satisfies
`PaperLib.Optimization.IsLMIterateSeq`. -/
theorem lmArmijoSeq_isLMIterateSeq {r : E → F} {η σ ρ γ₀ : ℝ} (z₀ : E)
    (hdiff : ∀ k, DifferentiableAt ℝ r (lmArmijoSeq r η σ ρ γ₀ z₀ k))
    (hσ : σ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ₀ : 0 < γ₀) :
    let z := lmArmijoSeq r η σ ρ γ₀ z₀
    let d := fun k ↦ by
      classical
      exact if r (z k) = 0 then 0 else lmHilbertStep (fderiv ℝ r (z k)) (r (z k)) (‖r (z k)‖ ^ η)
    let γ := fun k ↦ by
      classical
      exact if r (z k) = 0 then γ₀ else lmArmijoStepSize r σ ρ γ₀ (z k) (d k)
    IsLMIterateSeq r η σ ρ γ₀ z d γ := by
  classical
  intro z d γ k
  constructor
  · intro hk0
    refine ⟨ite_eq_left hk0, ite_eq_left hk0, ?_⟩
    change (if r (z k) = 0 then z k else _) = z k
    exact ite_eq_left hk0
  · intro hkne
    have hd : d k = lmHilbertStep (fderiv ℝ r (z k)) (r (z k)) (‖r (z k)‖ ^ η) :=
      ite_eq_right hkne
    have hγ : γ k = lmArmijoStepSize r σ ρ γ₀ (z k) (d k) := ite_eq_right hkne
    have hα : 0 < ‖r (z k)‖ ^ η := Real.rpow_pos_of_pos (norm_pos_iff.mpr hkne) η
    have hex := exists_armijo_of_differentiableAt (hdiff k) hα hσ hρ0 hρ1 hγ₀
    rw [← hd] at hex
    refine ⟨hd, ⟨lmArmijoExp r σ ρ γ₀ (z k) (d k), lmArmijoExp_spec hex,
      fun j hj ↦ lmArmijoExp_min hj, hγ⟩, ?_⟩
    change (if r (z k) = 0 then z k else _) = _
    rw [ite_eq_right hkne]
    dsimp only
    rw [← hd, ← hγ]

/-! #### Vector-Valued Quadratic Taylor Remainder and Closest-Zero Existence -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Quadratic Taylor remainder `‖r y - r x - (fderiv ℝ r x) (y - x)‖ ≤ (L / 2) * ‖y - x‖^2`
for Fréchet-differentiable vector-valued maps with `L`-Lipschitz Fréchet derivative on a convex
set `S`. -/
theorem norm_sub_fderiv_le_of_fderiv_lipschitzOn {r : E → F} {S : Set E} {x y : E} {L : ℝ}
    (hS : Convex ℝ S) (hx : x ∈ S) (hy : y ∈ S)
    (hdiff : ∀ z ∈ S, DifferentiableAt ℝ r z)
    (hlip : ∀ u ∈ S, ∀ v ∈ S, ‖fderiv ℝ r u - fderiv ℝ r v‖ ≤ L * ‖u - v‖) :
    ‖r y - r x - fderiv ℝ r x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  let w : F := r y - r x - fderiv ℝ r x (y - x)
  by_cases hw : w = 0
  · change ‖w‖ ≤ (L / 2) * ‖y - x‖ ^ 2
    rw [hw, norm_zero]
    by_cases hxy : x = y
    · simp [hxy]
    · have h0 := hlip y hy x hx
      have hL : 0 ≤ L := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0)
        (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hxy)))
      exact mul_nonneg (div_nonneg hL (by norm_num)) (sq_nonneg _)
  · let f : E → ℝ := fun z ↦ ⟪w, r z⟫
    have hf_diff : ∀ z ∈ S, DifferentiableAt ℝ f z := fun z hz ↦
      (innerSL ℝ w).differentiableAt.comp z (hdiff z hz)
    have hf_fderiv : ∀ z ∈ S, fderiv ℝ f z = (innerSL ℝ w).comp (fderiv ℝ r z) := fun z hz ↦ by
      rw [← ((innerSL ℝ w).hasFDerivAt.comp z (hdiff z hz).hasFDerivAt).fderiv]; rfl
    have hf_lip : ∀ u ∈ S, ∀ v ∈ S, ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ (‖w‖ * L) * ‖u - v‖ :=
      fun u hu v hv ↦ by
        rw [hf_fderiv u hu, hf_fderiv v hv, ← ContinuousLinearMap.comp_sub]
        calc
          ‖(innerSL ℝ w).comp (fderiv ℝ r u - fderiv ℝ r v)‖
              ≤ ‖innerSL ℝ w‖ * ‖fderiv ℝ r u - fderiv ℝ r v‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖w‖ * (L * ‖u - v‖) := by
              have hinner : ‖innerSL ℝ w‖ = ‖w‖ := innerSL_apply_norm ℝ w
              rw [hinner]
              exact mul_le_mul_of_nonneg_left (hlip u hu v hv) (norm_nonneg w)
          _ = (‖w‖ * L) * ‖u - v‖ := by ring
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ S := fun t ht ↦ by
      have hconv := hS hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
      have heq : (1 - t) • x + t • y = x + t • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at hconv
    have hrem := abs_sub_fderiv_le_of_fderiv_lipschitzOn_segment zero_le_one hseg hf_diff hf_lip
    have heval : f (x + (1 : ℝ) • (y - x)) - f x - 1 * fderiv ℝ f x (y - x) = ‖w‖ ^ 2 := by
      simp only [one_smul, add_sub_cancel, one_mul, hf_fderiv x hx,
        ContinuousLinearMap.comp_apply, innerSL_apply_apply]
      rw [← inner_sub_right, ← inner_sub_right, real_inner_self_eq_norm_sq]
    rw [heval, one_pow, mul_one, abs_of_nonneg (sq_nonneg _)] at hrem
    have hrem' : ‖w‖ * ‖w‖ ≤ ‖w‖ * ((L / 2) * ‖y - x‖ ^ 2) := by
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm, div_eq_mul_inv] using hrem
    exact le_of_mul_le_mul_left hrem' (norm_pos_iff.mpr hw)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma opNorm_le_of_ball_lipschitz {r : E → F} {zBar : E} {δ₀ L : ℝ}
    (hlip : ∀ u ∈ Metric.ball zBar δ₀, ∀ v ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r u - fderiv ℝ r v‖ ≤ L * ‖u - v‖)
    {z : E} (hz : z ∈ Metric.ball zBar δ₀) :
    ‖fderiv ℝ r z‖ ≤ ‖fderiv ℝ r zBar‖ + max L 1 * δ₀ + 1 := by
  have hzBar : zBar ∈ Metric.ball zBar δ₀ :=
    Metric.mem_ball_self (by
      by_contra hle; push Not at hle
      simp [Metric.ball, dist_eq_norm] at hz; linarith [norm_nonneg (z - zBar)])
  have hdiff : ‖fderiv ℝ r z - fderiv ℝ r zBar‖ ≤ max L 1 * δ₀ := by
    have h1 := hlip z hz zBar hzBar
    have h2 : L * ‖z - zBar‖ ≤ max L 1 * ‖z - zBar‖ :=
      mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _)
    have h3 : max L 1 * ‖z - zBar‖ ≤ max L 1 * δ₀ :=
      mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
        (le_trans zero_le_one (le_max_right L 1))
    exact h1.trans (h2.trans h3)
  have htri := norm_add_le (fderiv ℝ r zBar) (fderiv ℝ r z - fderiv ℝ r zBar)
  rw [add_sub_cancel] at htri
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma norm_sub_le_of_ball_lipschitz {r : E → F} {zBar : E} {δ₀ L : ℝ}
    (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    (hlip : ∀ u ∈ Metric.ball zBar δ₀, ∀ v ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r u - fderiv ℝ r v‖ ≤ L * ‖u - v‖)
    {x y : E} (hx : x ∈ Metric.ball zBar δ₀) (hy : y ∈ Metric.ball zBar δ₀) :
    ‖r x - r y‖ ≤ (‖fderiv ℝ r zBar‖ + max L 1 * δ₀ + 1) * ‖x - y‖ :=
  (convex_ball zBar δ₀).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz ↦ hdiff z hz) (fun _ hz ↦ opNorm_le_of_ball_lipschitz hlip hz) hy hx

omit [FiniteDimensional ℝ F] in
/-- Existence of a closest point in `{w | r w = 0}` inside `ball zBar δ₀` for any
`z ∈ ball zBar (δ₀ / 2)` whenever `r zBar = 0` and `r` is differentiable on `ball zBar δ₀`. -/
theorem exists_closest_zero_of_mem_ball {r : E → F} {zBar : E} {δ₀ : ℝ}
    (hzBar : r zBar = 0) (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    {z : E} (hz : z ∈ Metric.ball zBar (δ₀ / 2)) :
    ∃ w ∈ {w | r w = 0}, w ∈ Metric.ball zBar δ₀ ∧
      Metric.infDist z {w | r w = 0} = dist z w := by
  let Z : Set E := {w | r w = 0}
  let K : Set E := Metric.closedBall z (dist zBar z)
  have hK_sub : K ⊆ Metric.ball zBar δ₀ := fun w hw ↦ by
    have hz_lt : dist z zBar < δ₀ / 2 := Metric.mem_ball.mp hz
    have hw_le : dist w z ≤ dist zBar z := Metric.mem_closedBall.mp hw
    have htri : dist w zBar ≤ dist w z + dist z zBar := dist_triangle w z zBar
    rw [Metric.mem_ball, dist_comm zBar z] at *
    linarith
  have hcont_ball : ContinuousOn r (Metric.ball zBar δ₀) := fun u hu ↦
    (hdiff u hu).continuousAt.continuousWithinAt
  have hZK_closed : IsClosed (K ∩ r ⁻¹' {0}) :=
    (hcont_ball.mono hK_sub).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      isClosed_singleton
  have hZK_eq : Z ∩ K = K ∩ r ⁻¹' {0} := by
    ext w; simp [Z, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, and_comm]
  have hZK_compact : IsCompact (Z ∩ K) := by
    rw [hZK_eq]
    exact (isCompact_closedBall z (dist zBar z)).of_isClosed_subset hZK_closed
      Set.inter_subset_left
  have hzBar_K : zBar ∈ K := Metric.mem_closedBall.mpr le_rfl
  obtain ⟨w, hwZK, hwdist⟩ := hZK_compact.exists_infDist_eq_dist ⟨zBar, hzBar, hzBar_K⟩ z
  have hinf_eq : Metric.infDist z (Z ∩ K) = Metric.infDist z Z :=
    Metric.infDist_inter_closedBall_of_mem (s := Z) (x := z) hzBar
  exact ⟨w, hwZK.1, hK_sub hwZK.2, hinf_eq.symm.trans hwdist⟩

/-! #### Key Spectral Lower Bound on `Z` via `eigenvectorBasis` -/

/-- **Spectral lower bound on the zero set `Z`**: under local Lipschitz continuity of `fderiv ℝ r`
and the local error bound `c * infDist z Z ≤ ‖r z‖` on `ball zBar δ₀`, for every
`w ∈ Z ∩ ball zBar (δ₀ / 2)`, every nonzero eigenvalue `μ` of
`T(w) = (fderiv ℝ r w)† ∘ (fderiv ℝ r w)` satisfies `c ^ 2 ≤ μ`. -/
theorem eigenvalue_ge_sq_of_localErrorBound {r : E → F} {zBar : E} {δ₀ L c : ℝ}
    (hzBar : r zBar = 0)
    (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ L * ‖y - z‖)
    (hc : 0 < c)
    (herr : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    {w : E} (hwZ : r w = 0) (hw_ball : w ∈ Metric.ball zBar (δ₀ / 2))
    {μ : ℝ} (hμ : Module.End.HasEigenvalue
      (((fderiv ℝ r w).adjoint.comp (fderiv ℝ r w)).toLinearMap) μ)
    (hμ_ne : μ ≠ 0) : c ^ 2 ≤ μ := by
  let Jw := fderiv ℝ r w
  let Tw := Jw.adjoint.comp Jw
  obtain ⟨v₀, hv₀_eig, hv₀_ne⟩ := hμ.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv₀_eig
  let v : E := (‖v₀‖⁻¹) • v₀
  have hv_norm : ‖v‖ = 1 := norm_smul_inv_norm hv₀_ne
  have hv_eig : Tw v = μ • v := by
    have hv₀' : Tw v₀ = μ • v₀ := hv₀_eig
    calc
      Tw v = ‖v₀‖⁻¹ • Tw v₀ := map_smul Tw ‖v₀‖⁻¹ v₀
      _ = ‖v₀‖⁻¹ • (μ • v₀) := by rw [hv₀']
      _ = μ • v := by rw [smul_comm]
  have hJw_v_sq : ‖Jw v‖ ^ 2 = μ := by
    have h1 : ⟪v, Tw v⟫ = ‖Jw v‖ ^ 2 := by
      change ⟪v, Jw.adjoint (Jw v)⟫ = ‖Jw v‖ ^ 2
      rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have h2 : ⟪v, Tw v⟫ = μ := by
      rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
    linarith
  have hμ_pos : 0 < μ := lt_of_le_of_ne (hJw_v_sq ▸ sq_nonneg _) hμ_ne.symm
  have hJw_v_norm : ‖Jw v‖ = √μ := by rw [← hJw_v_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsqrtμ_pos : 0 < √μ := Real.sqrt_pos.mpr hμ_pos
  by_contra hlt
  push Not at hlt
  have hsqrtμ_lt : √μ < c := by nlinarith [Real.sq_sqrt hμ_pos.le]
  let L₁ : ℝ := max L 1
  have hL₁_pos : 0 < L₁ := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hlip₁ : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ L₁ * ‖y - z‖ := fun y hy z hz ↦
    (hlip y hy z hz).trans (mul_le_mul_of_nonneg_right (le_max_left L 1) (norm_nonneg _))
  have hw_lt : dist w zBar < δ₀ / 2 := Metric.mem_ball.mp hw_ball
  let T₀ : ℝ := δ₀ / 2 - dist w zBar
  have hT₀_pos : 0 < T₀ := sub_pos.mpr hw_lt
  let A : ℝ := 2 * c * L₁ / √μ + L₁ / 2 + 1
  have hA_pos : 0 < A := by positivity
  let t : ℝ := min (T₀ / 2) ((c - √μ) / (2 * A))
  have ht_pos : 0 < t := lt_min (half_pos hT₀_pos) (div_pos (sub_pos.mpr hsqrtμ_lt) (by positivity))
  have ht_lt : t < T₀ := (min_le_left _ _).trans_lt (half_lt_self hT₀_pos)
  have hu_ball2 : w + t • v ∈ Metric.ball zBar (δ₀ / 2) := by
    rw [Metric.mem_ball]
    have htri : dist (w + t • v) zBar ≤ dist (w + t • v) w + dist w zBar := dist_triangle _ _ _
    have hstep : dist (w + t • v) w = t := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
        hv_norm, mul_one]
    have ht_bd : t + dist w zBar < δ₀ / 2 := by dsimp [T₀] at ht_lt; linarith
    exact htri.trans_lt (by linarith)
  have hδ₀_pos : 0 < δ₀ := by linarith [dist_nonneg (x := w) (y := zBar)]
  have hu_ball : w + t • v ∈ Metric.ball zBar δ₀ :=
    Metric.ball_subset_ball (half_le_self hδ₀_pos.le) hu_ball2
  have hw_ball0 : w ∈ Metric.ball zBar δ₀ :=
    Metric.ball_subset_ball (half_le_self hδ₀_pos.le) hw_ball
  obtain ⟨wt, hwtZ, hwt_ball, hwtdist⟩ := exists_closest_zero_of_mem_ball hzBar hdiff hu_ball2
  have hdist_le_t : ‖(w + t • v) - wt‖ ≤ t := by
    rw [← dist_eq_norm, ← hwtdist]
    have hle := Metric.infDist_le_dist_of_mem (x := w + t • v) (s := {u | r u = 0}) hwZ
    rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
      hv_norm, mul_one] at hle
  have hwt_sub_w : ‖wt - w‖ ≤ 2 * t := by
    have htri : ‖wt - w‖ ≤ ‖wt - (w + t • v)‖ + ‖t • v‖ := by
      have heq : wt - w = (wt - (w + t • v)) + t • v := by abel
      rw [heq]; exact norm_add_le _ _
    rw [norm_sub_rev (w + t • v) wt] at hdist_le_t
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one] at htri
    linarith
  have hJw_wt : ‖Jw (wt - w)‖ ≤ 2 * L₁ * t ^ 2 := by
    have hrem := norm_sub_fderiv_le_of_fderiv_lipschitzOn (convex_ball zBar δ₀) hw_ball0 hwt_ball
      hdiff hlip₁
    have hwt0 : r wt = 0 := hwtZ
    rw [hwt0, hwZ, sub_zero, zero_sub, norm_neg] at hrem
    have hsq : ‖wt - w‖ ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwt_sub_w 2
    have hmul : (L₁ / 2) * ‖wt - w‖ ^ 2 ≤ (L₁ / 2) * (2 * t) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  have hinner_wt : μ * |⟪v, wt - w⟫| ≤ √μ * (2 * L₁ * t ^ 2) := by
    have heq : μ * ⟪v, wt - w⟫ = ⟪Jw v, Jw (wt - w)⟫ := by
      rw [← real_inner_smul_left, ← hv_eig]
      change ⟪Jw.adjoint (Jw v), wt - w⟫ = ⟪Jw v, Jw (wt - w)⟫
      exact ContinuousLinearMap.adjoint_inner_left Jw (wt - w) (Jw v)
    calc
      μ * |⟪v, wt - w⟫| = |μ * ⟪v, wt - w⟫| := by rw [abs_mul, abs_of_pos hμ_pos]
      _ = |⟪Jw v, Jw (wt - w)⟫| := by rw [heq]
      _ ≤ ‖Jw v‖ * ‖Jw (wt - w)‖ := abs_real_inner_le_norm _ _
      _ ≤ √μ * (2 * L₁ * t ^ 2) := by
        rw [hJw_v_norm]; exact mul_le_mul_of_nonneg_left hJw_wt hsqrtμ_pos.le
  have hproj_abs : |⟪v, wt - w⟫| ≤ (2 * L₁ / √μ) * t ^ 2 := by
    have h1 : μ * |⟪v, wt - w⟫| ≤ μ * ((2 * L₁ / √μ) * t ^ 2) := by
      have hsq : √μ * √μ = μ := Real.mul_self_sqrt hμ_pos.le
      calc
        μ * |⟪v, wt - w⟫| ≤ √μ * (2 * L₁ * t ^ 2) := hinner_wt
        _ = (√μ * √μ) * ((2 * L₁ / √μ) * t ^ 2) := by field_simp [hsqrtμ_pos.ne']
        _ = μ * ((2 * L₁ / √μ) * t ^ 2) := by rw [hsq]
    exact le_of_mul_le_mul_left h1 hμ_pos
  have hinf_lb : t - (2 * L₁ / √μ) * t ^ 2 ≤ Metric.infDist (w + t • v) {u | r u = 0} := by
    have hcs : |⟪v, (w + t • v) - wt⟫| ≤ ‖(w + t • v) - wt‖ := by
      simpa [hv_norm, one_mul] using abs_real_inner_le_norm v ((w + t • v) - wt)
    have hinner_eq : ⟪v, (w + t • v) - wt⟫ = t - ⟪v, wt - w⟫ := by
      have heq : (w + t • v) - wt = t • v - (wt - w) := by abel
      rw [heq, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
        mul_one]
    rw [hwtdist, dist_eq_norm]
    have h2 : t - |⟪v, wt - w⟫| ≤ |t - ⟪v, wt - w⟫| := by
      linarith [le_abs_self (t - ⟪v, wt - w⟫), neg_abs_le ⟪v, wt - w⟫, le_abs_self ⟪v, wt - w⟫]
    linarith [hinner_eq ▸ hcs]
  have hr_ub : ‖r (w + t • v)‖ ≤ √μ * t + (L₁ / 2) * t ^ 2 := by
    have hrem := norm_sub_fderiv_le_of_fderiv_lipschitzOn (convex_ball zBar δ₀) hw_ball0 hu_ball
      hdiff hlip₁
    rw [hwZ, sub_zero, add_sub_cancel_left] at hrem
    have hnorm_tv : ‖t • v‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hv_norm, mul_one]
    rw [hnorm_tv] at hrem
    have htri := norm_add_le (Jw (t • v)) (r (w + t • v) - Jw (t • v))
    rw [add_sub_cancel] at htri
    have hJw_tv : ‖Jw (t • v)‖ = √μ * t := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, hJw_v_norm, mul_comm]
    linarith
  have herr_u := herr (w + t • v) hu_ball
  have hcomb : c * (t - (2 * L₁ / √μ) * t ^ 2) ≤ √μ * t + (L₁ / 2) * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hinf_lb hc.le]
  have hdiv : c - (2 * c * L₁ / √μ) * t ≤ √μ + (L₁ / 2) * t := by
    have hmul : t * (c - (2 * c * L₁ / √μ) * t) ≤ t * (√μ + (L₁ / 2) * t) := by
      calc
        t * (c - (2 * c * L₁ / √μ) * t) = c * (t - (2 * L₁ / √μ) * t ^ 2) := by ring
        _ ≤ √μ * t + (L₁ / 2) * t ^ 2 := hcomb
        _ = t * (√μ + (L₁ / 2) * t) := by ring
    exact le_of_mul_le_mul_left hmul ht_pos
  have hAt : A * t ≤ (c - √μ) / 2 := by
    have ht_le : t ≤ (c - √μ) / (2 * A) := min_le_right _ _
    calc
      A * t ≤ A * ((c - √μ) / (2 * A)) := mul_le_mul_of_nonneg_left ht_le hA_pos.le
      _ = (c - √μ) / 2 := by field_simp [hA_pos.ne']
  have hcontr : (2 * c * L₁ / √μ + L₁ / 2) * t < c - √μ := by
    have hA_lt : (2 * c * L₁ / √μ + L₁ / 2) * t < A * t :=
      mul_lt_mul_of_pos_right (by dsimp [A]; linarith) ht_pos
    linarith
  linarith

/-- Specialization of `PaperLib.Optimization.eigenvalue_ge_sq_of_localErrorBound` to the sorted
eigenvalue family `(hT.eigenvalues rfl)`. -/
theorem eigenvectorBasis_eigenvalue_ge_sq_of_localErrorBound {r : E → F} {zBar : E} {δ₀ L c : ℝ}
    (hzBar : r zBar = 0)
    (hdiff : ∀ z ∈ Metric.ball zBar δ₀, DifferentiableAt ℝ r z)
    (hlip : ∀ y ∈ Metric.ball zBar δ₀, ∀ z ∈ Metric.ball zBar δ₀,
      ‖fderiv ℝ r y - fderiv ℝ r z‖ ≤ L * ‖y - z‖)
    (hc : 0 < c)
    (herr : ∀ z ∈ Metric.ball zBar δ₀, c * Metric.infDist z {w | r w = 0} ≤ ‖r z‖)
    {w : E} (hwZ : r w = 0) (hw_ball : w ∈ Metric.ball zBar (δ₀ / 2))
    (hT : ((fderiv ℝ r w).adjoint.comp (fderiv ℝ r w)).toLinearMap.IsSymmetric)
    {i : Fin (Module.finrank ℝ E)} (hi : hT.eigenvalues rfl i ≠ 0) :
    c ^ 2 ≤ hT.eigenvalues rfl i :=
  eigenvalue_ge_sq_of_localErrorBound hzBar hdiff hlip hc herr hwZ hw_ball
    (hT.hasEigenvalue_eigenvalues rfl i) hi

end ArmijoAndSpectral

end PaperLib.Optimization
