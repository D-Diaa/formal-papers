module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Variable Projection, Kaufman Gauss–Newton Steps, and Generalized Cross-Validation

Separable Tikhonov nonlinear least-squares problems
`min_{z, y} ‖A(y) z - r₀‖ ^ 2 + lam ^ 2 * ‖z‖ ^ 2` over real Euclidean and normed spaces:

1. **Variable projection reduction (`varProFullObj`, `varProAugRes`, `varProInnerSol`,
   `varProReducedObj`)**: augmented residual representation, damped normal equations and
   residual-penalization orthogonality (`lam ≠ 0`), exact quadratic excess, unique inner optimality,
   and joint-versus-reduced minimization equivalence on `Set.univ ×ˢ S`.
2. **Smoothness and Golub–Pereyra–Kaufman envelope theorem (`varProReducedJacobian`,
   `varProAugJacobian`)**: entrywise-to-operator `HasFDerivAt` bridge, vanishing partial
   `z`-derivative, explicit Fréchet derivative of `varProInnerSol` on real normed spaces,
   Golub–Pereyra envelope derivative `L dy = 2 * ⟪A(y) z(y) - r₀, (dA dy) z(y)⟫_ℝ`, coordinate Riesz
   gradient on `EuclideanSpace ℝ p`, and Kaufman augmented Jacobian transpose identity.
3. **Kaufman Gauss–Newton step and line-search monotonicity**: equivalence between reduced least
   squares, augmented least squares, and normal equations; descent-direction identity
   `⟪∇ varProReducedObj y, d⟫_ℝ = -2 * ‖J d‖ ^ 2` with strict descent characterization; and
   nonnegative line-search non-increase.
4. **Weighted generalized cross-validation (`tikhonovInfluenceMatrix`, `weightedGCVDenom`,
   `weightedGCVScore`, `gcvScore`)**: trace identity, spectral bounds `0 ≤ trace(H_lam) ≤ k`
   (`< k` when `0 < k`), uniform bound `1 ≤ weightedGCVDenom M lam ω` for `ω ≤ 1` and `lam ≠ 0`, and
   numerator residual identity.
5. **Concrete finite-dimensional witnesses**: active `Fin 2` global minimizer and strict Kaufman
   step, zero-damping inner non-uniqueness counterexample, and `Fin 3 × Fin 2` GCV witnesses.

## Main declarations

- `Optimization.varProFullObj`, `Optimization.varProAugRes`, `Optimization.varProInnerSol`,
  `Optimization.varProReducedObj`, `Optimization.varProFullObj_eq_norm_varProAugRes_sq`,
  `Optimization.varProInnerSol_normal_mulVec`, `Optimization.varProInnerSol_inner_orthog`,
  `Optimization.varProFullObj_eq_varProReducedObj_add`,
  `Optimization.varProFullObj_varProInnerSol_le`,
  `Optimization.varProFullObj_eq_varProReducedObj_iff`,
  `Optimization.isMinOn_varProFullObj_univ_prod_iff`, `Optimization.isMinOn_varProFullObj_univ_iff`.
- `Optimization.hasFDerivAt_toEuclideanLin_of_entry`,
  `Optimization.hasFDerivAt_entry_of_toEuclideanLin`,
  `Optimization.hasFDerivAt_varProFullObj_varProInnerSol`,
  `Optimization.hasFDerivAt_varProInnerSol`,
  `Optimization.differentiableAt_varProInnerSol`, `Optimization.hasFDerivAt_varProReducedObj`.
- `Optimization.varProReducedJacobian`, `Optimization.varProAugJacobian`,
  `Optimization.hasGradientAt_varProReducedObj`, `Optimization.gradient_varProReducedObj`,
  `Optimization.varProReducedJacobian_transpose_eq_varProAugJacobian`.
- `Optimization.isLeastSquaresSol_varProAugJacobian_iff`,
  `Optimization.isLeastSquaresSol_varProReduced_iff_normal_mulVec`,
  `Optimization.inner_gradient_varProReducedObj_eq_neg_two_norm_sq`,
  `Optimization.inner_gradient_varProReducedObj_neg_iff`,
  `Optimization.varProFullObj_lineSearch_le`, `Optimization.varProReducedObj_lineSearch_le`.
- `Optimization.tikhonovInfluenceMatrix`, `Optimization.weightedGCVDenom`,
  `Optimization.weightedGCVScore`, `Optimization.gcvScore`,
  `Optimization.trace_tikhonovInfluenceMatrix`, `Optimization.trace_tikhonovInfluenceMatrix_nonneg`,
  `Optimization.trace_tikhonovInfluenceMatrix_le`, `Optimization.trace_tikhonovInfluenceMatrix_lt`,
  `Optimization.one_le_weightedGCVDenom`, `Optimization.weightedGCVDenom_ne_zero`,
  `Optimization.weightedGCVScore_nonneg`,
  `Optimization.one_sub_tikhonovInfluenceMatrix_toEuclideanLin`.
- `Optimization.exists_varPro_minimizer_and_kaufman_descent_fin2`,
  `Optimization.exists_varPro_nonunique_inner_zero_lam_fin2`,
  `Optimization.exists_weightedGCV_pos_and_denom_zero_witness`.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Topology

namespace Optimization

/-! ### 1. Separable Tikhonov Least Squares and Variable Projection Reduction -/

section AugResDefs

variable {Y m n : Type*} [Fintype n] [DecidableEq n]

/-- The *augmented residual vector* in `EuclideanSpace ℝ (m ⊕ n)` stacking
`(A y).toEuclideanLin z - r₀` above `lam • z`. -/
noncomputable def varProAugRes (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) : EuclideanSpace ℝ (m ⊕ n) :=
  WithLp.toLp 2 (Sum.elim ((A y).toEuclideanLin z - r₀).ofLp (lam • z).ofLp)

/-- Definitional formula for `Optimization.varProAugRes`. -/
theorem varProAugRes_def (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) :
    varProAugRes A r₀ lam z y =
      WithLp.toLp 2 (Sum.elim ((A y).toEuclideanLin z - r₀).ofLp (lam • z).ofLp) := rfl

@[simp, grind =]
theorem varProAugRes_inl (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) (i : m) :
    varProAugRes A r₀ lam z y (Sum.inl i) = ((A y).toEuclideanLin z - r₀) i := rfl

@[simp, grind =]
theorem varProAugRes_inr (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) (j : n) :
    varProAugRes A r₀ lam z y (Sum.inr j) = lam * z j := rfl

end AugResDefs

section FullObjAndAugRes

variable {Y m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The *separable Tikhonov nonlinear least-squares objective*
`‖(A y).toEuclideanLin z - r₀‖ ^ 2 + lam ^ 2 * ‖z‖ ^ 2`. -/
noncomputable def varProFullObj (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) : ℝ :=
  (A y).tikhonovObjective r₀ (lam ^ 2) z

/-- Definitional formula for `Optimization.varProFullObj`. -/
theorem varProFullObj_def (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ lam z y = (A y).tikhonovObjective r₀ (lam ^ 2) z := rfl

/-- Explicit squared-norm expansion of `Optimization.varProFullObj`. -/
theorem varProFullObj_eq_norm_sq (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ lam z y = ‖(A y).toEuclideanLin z - r₀‖ ^ 2 + lam ^ 2 * ‖z‖ ^ 2 :=
  (A y).tikhonovObjective_def r₀ (lam ^ 2) z

@[simp, grind =]
theorem varProFullObj_zero_lam (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ 0 z y = ‖(A y).toEuclideanLin z - r₀‖ ^ 2 := by
  rw [varProFullObj_def, sq, mul_zero, Matrix.tikhonovObjective_zero_param]

@[simp, grind =]
theorem varProFullObj_zero_z (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (y : Y) :
    varProFullObj A r₀ lam 0 y = ‖r₀‖ ^ 2 := by
  rw [varProFullObj_def, Matrix.tikhonovObjective_at_zero]

@[simp, grind =]
theorem varProFullObj_neg_lam (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ (-lam) z y = varProFullObj A r₀ lam z y := by
  rw [varProFullObj_def, varProFullObj_def, neg_sq]

/-- `varProFullObj` is everywhere nonnegative. -/
theorem varProFullObj_nonneg (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (z : EuclideanSpace ℝ n) (y : Y) :
    0 ≤ varProFullObj A r₀ lam z y := by rw [varProFullObj_eq_norm_sq]; positivity

/-- The squared Euclidean norm of `varProAugRes` equals `varProFullObj`. -/
@[simp, grind =]
theorem varProFullObj_eq_norm_varProAugRes_sq (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y) :
    ‖varProAugRes A r₀ lam z y‖ ^ 2 = varProFullObj A r₀ lam z y := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, varProFullObj_eq_norm_sq,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ‖lam * z j‖ ^ 2 = lam ^ 2 * ‖z j‖ ^ 2
  rw [norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]

end FullObjAndAugRes

section InnerSolAndReduction

variable {Y m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The *closed-form inner Tikhonov solution*
`((A y).tikhonovMatrix (lam ^ 2)).toEuclideanLin r₀`. -/
noncomputable def varProInnerSol (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (y : Y) : EuclideanSpace ℝ n :=
  ((A y).tikhonovMatrix (lam ^ 2)).toEuclideanLin r₀

/-- Definitional formula for `Optimization.varProInnerSol`. -/
theorem varProInnerSol_def (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (y : Y) :
    varProInnerSol A r₀ lam y = ((A y).tikhonovMatrix (lam ^ 2)).toEuclideanLin r₀ := rfl

@[simp, grind =]
theorem varProInnerSol_zero_rhs (A : Y → Matrix m n ℝ) (lam : ℝ) (y : Y) :
    varProInnerSol A 0 lam y = 0 := map_zero _

@[simp, grind =]
theorem varProInnerSol_neg_lam (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (y : Y) :
    varProInnerSol A r₀ (-lam) y = varProInnerSol A r₀ lam y := by
  rw [varProInnerSol_def, varProInnerSol_def, neg_sq]

/-- The *variable-projection reduced objective*
`varProFullObj A r₀ lam (varProInnerSol A r₀ lam y) y`. -/
noncomputable def varProReducedObj (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (y : Y) : ℝ :=
  varProFullObj A r₀ lam (varProInnerSol A r₀ lam y) y

/-- Definitional formula for `Optimization.varProReducedObj`. -/
theorem varProReducedObj_def (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (y : Y) :
    varProReducedObj A r₀ lam y = varProFullObj A r₀ lam (varProInnerSol A r₀ lam y) y := rfl

@[simp, grind =]
theorem varProReducedObj_zero_rhs (A : Y → Matrix m n ℝ) (lam : ℝ) (y : Y) :
    varProReducedObj A 0 lam y = 0 := by
  rw [varProReducedObj_def, varProInnerSol_zero_rhs, varProFullObj_zero_z, norm_zero,
    zero_pow two_ne_zero]

@[simp, grind =]
theorem varProReducedObj_neg_lam (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (y : Y) :
    varProReducedObj A r₀ (-lam) y = varProReducedObj A r₀ lam y := by
  rw [varProReducedObj_def, varProInnerSol_neg_lam, varProFullObj_neg_lam, varProReducedObj_def]

/-- `varProReducedObj` is everywhere nonnegative. -/
theorem varProReducedObj_nonneg (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ)
    (y : Y) : 0 ≤ varProReducedObj A r₀ lam y :=
  varProFullObj_nonneg A r₀ lam (varProInnerSol A r₀ lam y) y

/-- First-order Euclidean stationarity of `varProInnerSol` for `lam ≠ 0`. -/
theorem varProInnerSol_stationary_eq (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : lam ≠ 0) (y : Y) :
    (A y)ᵀ.toEuclideanLin ((A y).toEuclideanLin (varProInnerSol A r₀ lam y) - r₀) +
      (lam ^ 2) • varProInnerSol A r₀ lam y = 0 := by
  have h := (A y).tikhonovMatrix_stationary_eq r₀ (sq_pos_of_ne_zero hlam)
  dsimp only at h
  simpa only [conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq,
    varProInnerSol_def] using h

/-- Coordinate `mulVec` damped normal equation for `varProInnerSol` when `lam ≠ 0`. -/
theorem varProInnerSol_normal_mulVec (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : lam ≠ 0) (y : Y) :
    ((A y)ᵀ * (A y)) *ᵥ (varProInnerSol A r₀ lam y).ofLp +
      lam ^ 2 • (varProInnerSol A r₀ lam y).ofLp = (A y)ᵀ *ᵥ r₀.ofLp := by
  have hstat := congrArg WithLp.ofLp (varProInnerSol_stationary_eq A r₀ hlam y)
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, map_sub, WithLp.ofLp_sub,
    toEuclideanLin, toLpLin_apply, mulVec_mulVec] at hstat
  exact eq_of_sub_eq_zero (by rw [← hstat]; abel)

/-- Euclidean inner-product orthogonality for `varProInnerSol` when `lam ≠ 0`. -/
theorem varProInnerSol_inner_orthog (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : lam ≠ 0) (y : Y) (w : EuclideanSpace ℝ n) :
    ⟪(A y).toEuclideanLin (varProInnerSol A r₀ lam y) - r₀, (A y).toEuclideanLin w⟫_ℝ +
      lam ^ 2 * ⟪varProInnerSol A r₀ lam y, w⟫_ℝ = 0 := by
  have h0 : ⟪(A y)ᵀ.toEuclideanLin ((A y).toEuclideanLin (varProInnerSol A r₀ lam y) - r₀) +
      (lam ^ 2) • varProInnerSol A r₀ lam y, w⟫_ℝ = 0 := by
    rw [varProInnerSol_stationary_eq A r₀ hlam y, inner_zero_left]
  have hadj : (A y)ᵀ.toEuclideanLin = (A y).toEuclideanLin.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [inner_add_left, inner_smul_left, hadj, LinearMap.adjoint_inner_left] at h0
  simpa using h0

/-- **Exact quadratic excess identity for variable projection.** -/
theorem varProFullObj_eq_varProReducedObj_add (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ lam z y = varProReducedObj A r₀ lam y +
      ‖(A y).toEuclideanLin (z - varProInnerSol A r₀ lam y)‖ ^ 2 +
      lam ^ 2 * ‖z - varProInnerSol A r₀ lam y‖ ^ 2 := by
  have h := (A y).tikhonovObjective_sub_tikhonovMatrix r₀ (sq_pos_of_ne_zero hlam) z
  dsimp only at h
  rw [varProReducedObj_def, varProFullObj_def, varProFullObj_def, varProInnerSol_def]; linarith

/-- **Global inner optimality of `varProInnerSol`.** -/
theorem varProFullObj_varProInnerSol_le (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) {lam : ℝ}
    (hlam : lam ≠ 0) (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ lam (varProInnerSol A r₀ lam y) y ≤ varProFullObj A r₀ lam z y := by
  rw [varProFullObj_def, varProFullObj_def, varProInnerSol_def]
  exact ((A y).isLeast_tikhonovObjective r₀ (sq_pos_of_ne_zero hlam)).2 ⟨z, rfl⟩

/-- Equivalent bound `varProReducedObj A r₀ lam y ≤ varProFullObj A r₀ lam z y` for `lam ≠ 0`. -/
theorem varProReducedObj_le_varProFullObj (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (z : EuclideanSpace ℝ n) (y : Y) :
    varProReducedObj A r₀ lam y ≤ varProFullObj A r₀ lam z y := by
  rw [varProReducedObj_def]; exact varProFullObj_varProInnerSol_le A r₀ hlam z y

/-- **Unique inner optimality.** -/
theorem varProFullObj_eq_varProReducedObj_iff (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (z : EuclideanSpace ℝ n) (y : Y) :
    varProFullObj A r₀ lam z y = varProReducedObj A r₀ lam y ↔ z = varProInnerSol A r₀ lam y := by
  rw [varProReducedObj_def, varProFullObj_def, varProFullObj_def, varProInnerSol_def]
  exact (A y).tikhonovObjective_eq_iff r₀ (sq_pos_of_ne_zero hlam) z

/-- **Joint-versus-reduced minimization equivalence on `Set.univ ×ˢ S`.** -/
theorem isMinOn_varProFullObj_univ_prod_iff (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) {S : Set Y} {zStar : EuclideanSpace ℝ n} {yStar : Y}
    (hyStar : yStar ∈ S) :
    IsMinOn (fun p : EuclideanSpace ℝ n × Y ↦ varProFullObj A r₀ lam p.1 p.2)
        (Set.univ ×ˢ S) (zStar, yStar) ↔
      zStar = varProInnerSol A r₀ lam yStar ∧ IsMinOn (varProReducedObj A r₀ lam) S yStar := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin ↦ ?_, fun ⟨hz, hred⟩ ⟨z, y⟩ hp ↦ ?_⟩
  · have hle : varProFullObj A r₀ lam zStar yStar ≤ varProReducedObj A r₀ lam yStar := by
      rw [varProReducedObj_def]
      exact hmin (varProInnerSol A r₀ lam yStar, yStar) ⟨mem_univ _, hyStar⟩
    have hz : zStar = varProInnerSol A r₀ lam yStar :=
      (varProFullObj_eq_varProReducedObj_iff A r₀ hlam zStar yStar).mp
        (le_antisymm hle (varProReducedObj_le_varProFullObj A r₀ hlam zStar yStar))
    refine ⟨hz, fun y hy ↦ ?_⟩
    rw [varProReducedObj_def, varProReducedObj_def, ← hz]
    exact hmin (varProInnerSol A r₀ lam y, y) ⟨mem_univ _, hy⟩
  · exact (by rw [hz, varProReducedObj_def] : varProFullObj A r₀ lam zStar yStar = _).trans_le
      ((hred y hp.2).trans (varProReducedObj_le_varProFullObj A r₀ hlam z y))

/-- **Unconstrained joint-versus-reduced minimization equivalence.** -/
theorem isMinOn_varProFullObj_univ_iff (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    {lam : ℝ} (hlam : lam ≠ 0) (zStar : EuclideanSpace ℝ n) (yStar : Y) :
    IsMinOn (fun p : EuclideanSpace ℝ n × Y ↦ varProFullObj A r₀ lam p.1 p.2)
        (Set.univ ×ˢ (Set.univ : Set Y)) (zStar, yStar) ↔
      zStar = varProInnerSol A r₀ lam yStar ∧ IsMinOn (varProReducedObj A r₀ lam) Set.univ yStar :=
  isMinOn_varProFullObj_univ_prod_iff A r₀ hlam (mem_univ yStar)

end InnerSolAndReduction

/-! ### 2. Tikhonov Solution Smoothness and the Golub–Pereyra–Kaufman Envelope Theorem -/

section PartialZDeriv

variable {Y m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Partial Fréchet derivative of `z ↦ varProFullObj A r₀ lam z y` at any `z`. -/
theorem hasFDerivAt_varProFullObj_left (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y) :
    HasFDerivAt (fun z' ↦ varProFullObj A r₀ lam z' y)
      (((2 : ℝ) • (innerSL ℝ ((A y).toEuclideanLin z - r₀)).comp
          (LinearMap.toContinuousLinearMap (A y).toEuclideanLin)) +
        (lam ^ 2) • ((2 : ℝ) • innerSL ℝ z)) z := by
  have heq : (fun z' ↦ varProFullObj A r₀ lam z' y) =
      fun z' ↦ ‖(LinearMap.toContinuousLinearMap (A y).toEuclideanLin) z' - r₀‖ ^ 2 +
        lam ^ 2 * ‖z'‖ ^ 2 := funext fun z' ↦ varProFullObj_eq_norm_sq A r₀ lam z' y
  rw [heq]
  have h1 := (((LinearMap.toContinuousLinearMap (A y).toEuclideanLin).hasFDerivAt
    (x := z)).sub_const r₀).norm_sq
  have h2 := ((hasFDerivAt_id (𝕜 := ℝ) z).norm_sq).const_mul (lam ^ 2)
  refine (h1.fun_add h2).congr_fderiv (by ext w; simp [nsmul_eq_mul, smul_eq_mul])

/-- **Vanishing partial `z`-derivative at `varProInnerSol`.** -/
theorem hasFDerivAt_varProFullObj_varProInnerSol [DecidableEq m] (A : Y → Matrix m n ℝ)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) (y : Y) :
    HasFDerivAt (fun z' ↦ varProFullObj A r₀ lam z' y) (0 : StrongDual ℝ (EuclideanSpace ℝ n))
      (varProInnerSol A r₀ lam y) := by
  refine (hasFDerivAt_varProFullObj_left A r₀ lam (varProInnerSol A r₀ lam y) y).congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul, zero_apply]
  linarith [varProInnerSol_inner_orthog A r₀ hlam y w]

end PartialZDeriv

section OperatorHelpers

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma adjoint_toContinuousLinearMap_toEuclideanLin [DecidableEq m] (M : Matrix m n ℝ) :
    (LinearMap.toContinuousLinearMap M.toEuclideanLin).adjoint =
      LinearMap.toContinuousLinearMap Mᵀ.toEuclideanLin := by
  ext v i
  refine congrArg (fun u : EuclideanSpace ℝ n ↦ u i) (ext_inner_right ℝ fun w ↦ ?_)
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_toContinuousLinearMap', ← conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma opNorm_dampedGram_inv_le (M : Matrix m n ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (Mᵀ * M + μ • 1)⁻¹‖ ≤ μ⁻¹ := by
  classical
  set S : Matrix n n ℝ := Mᵀ * M + μ • 1
  have hdet : S.det ≠ 0 := by
    have hS : IsUnit S := by
      simpa only [S, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
        Matrix.isUnit_conjTranspose_mul_self_add_smul_one M hμ
    exact ((isUnit_iff_isUnit_det S).mp hS).ne_zero
  refine (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) S⁻¹).opNorm_le_bound
    (inv_nonneg.mpr hμ.le) fun v ↦ ?_
  set u := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) S⁻¹ v
  have hSu : S.toEuclideanLin u = v := by
    rw [← Matrix.toEuclideanCLM_apply]
    exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet v
  have hexp : S.toEuclideanLin u = Mᵀ.toEuclideanLin (M.toEuclideanLin u) + μ • u := by
    simp [S, map_add, map_smul, toEuclideanLin, toLpLin_mul_same, toLpLin_one]
  have hadj : Mᵀ.toEuclideanLin = M.toEuclideanLin.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  have hquad : μ * ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    rw [← hSu, hexp, inner_add_right, hadj, LinearMap.adjoint_inner_right, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖M.toEuclideanLin u‖]
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact mul_nonneg (inv_nonneg.mpr hμ.le) (norm_nonneg v)
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    exact (le_inv_mul_iff₀ hμ).mpr (by nlinarith [real_inner_le_norm u v])

private lemma dampedGram_toEuclideanCLM_eq (M : Matrix m n ℝ) (μ : ℝ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (Mᵀ * M + μ • 1) =
      (LinearMap.toContinuousLinearMap M.toEuclideanLin).adjoint.comp
        (LinearMap.toContinuousLinearMap M.toEuclideanLin) +
      μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) := by
  classical
  ext w i
  rw [Matrix.toEuclideanCLM_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, adjoint_toContinuousLinearMap_toEuclideanLin]
  simp [map_add, map_smul, toEuclideanLin, toLpLin_mul_same, toLpLin_one]

end OperatorHelpers

section EntrywiseBridge

variable {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

private lemma toEuclideanLin_eq_sum_proj_smulRight_single (M : Matrix m n ℝ) :
    LinearMap.toContinuousLinearMap M.toEuclideanLin =
      ∑ i : m, ∑ j : n, M i j •
        (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)) := by
  ext z k
  simp only [LinearMap.coe_toContinuousLinearMap', toEuclideanLin, toLpLin_apply, mulVec,
    dotProduct, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, WithLp.ofLp_sum,
    WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, PiLp.ofLp_single, Pi.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · exact Finset.sum_congr rfl fun j _ ↦ by simp
  · intro i _ hik; exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hik]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Entrywise-to-operator Fréchet derivative bridge.** -/
theorem hasFDerivAt_toEuclideanLin_of_entry {A : E → Matrix m n ℝ}
    {dA_entry : m → n → StrongDual ℝ E} {y : E}
    (hA : ∀ i j, HasFDerivAt (fun y' ↦ A y' i j) (dA_entry i j) y) :
    HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin)
      (∑ i : m, ∑ j : n, (dA_entry i j).smulRight
        ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)))) y := by
  rw [show (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) = _ from
    funext fun y' ↦ toEuclideanLin_eq_sum_proj_smulRight_single (A y')]
  exact HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ (hA i j).smul_const _

/-- Operator-level Fréchet differentiability of `y' ↦ (A y').toEuclideanLin` implies entrywise
Fréchet differentiability of `A` with derivative `dy ↦ ⟪single i 1, (dA dy) (single j 1)⟫_ℝ`. -/
theorem hasFDerivAt_entry_of_toEuclideanLin {A : E → Matrix m n ℝ}
    {dA : E →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)} {y : E}
    (h : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (i : m) (j : n) :
    HasFDerivAt (fun y' ↦ A y' i j)
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp (dA.flip (EuclideanSpace.single j 1)))
      y := by
  have hev : (fun y' ↦ A y' i j) = fun y' ↦
      innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
        ((LinearMap.toContinuousLinearMap (A y').toEuclideanLin) (EuclideanSpace.single j 1)) := by
    ext y'; simp [innerSL_apply_apply, EuclideanSpace.inner_single_left, toEuclideanLin,
      toLpLin_apply]
  rw [hev]
  have hj : HasFDerivAt
      (fun y' ↦ (LinearMap.toContinuousLinearMap (A y').toEuclideanLin) (EuclideanSpace.single j 1))
      (dA.flip (EuclideanSpace.single j 1)) y :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m)
      (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp y h
  exact (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp y hj

/-- **Explicit Fréchet derivative of `varProInnerSol`.** -/
theorem hasFDerivAt_varProInnerSol {A : E → Matrix m n ℝ}
    {dA : E →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)} {y : E}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) :
    let z₀ := varProInnerSol A r₀ lam y
    let Sinv := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ((A y)ᵀ * (A y) + (lam ^ 2) • 1)⁻¹
    let adjL : (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) →L[ℝ]
        (EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ n)
        (F := EuclideanSpace ℝ m)).toLinearIsometry.toContinuousLinearMap
    let dR : E →L[ℝ] EuclideanSpace ℝ n :=
      (adjL.comp dA).flip r₀ -
        ((LinearMap.toContinuousLinearMap (A y)ᵀ.toEuclideanLin).comp (dA.flip z₀) +
          (adjL.comp dA).flip ((A y).toEuclideanLin z₀))
    HasFDerivAt (varProInnerSol A r₀ lam) (Sinv.comp dR) y := by
  intro z₀ Sinv adjL dR
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  let T (y' : E) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap (A y').toEuclideanLin
  let S (y' : E) : Matrix n n ℝ := (A y')ᵀ * (A y') + (lam ^ 2) • 1
  let Sop (y' : E) := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (S y')
  let SinvF (y' : E) := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (S y')⁻¹
  let R (y' : E) : EuclideanSpace ℝ n :=
    ((T y').adjoint - (T y).adjoint) r₀ -
      ((T y').adjoint ((T y') z₀) - (T y).adjoint ((T y) z₀))
  have hdet (y' : E) : (S y').det ≠ 0 := by
    have hS : IsUnit (S y') := by
      simpa only [S, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
        Matrix.isUnit_conjTranspose_mul_self_add_smul_one (A y') hlam2
    exact ((isUnit_iff_isUnit_det (S y')).mp hS).ne_zero
  have hS_apply (y'' : E) (w : EuclideanSpace ℝ n) :
      Sop y'' w = (T y'').adjoint (T y'' w) + (lam ^ 2) • w := by
    dsimp only [Sop, S]; rw [dampedGram_toEuclideanCLM_eq]; rfl
  have hSop_sol (y'' : E) : Sop y'' (varProInnerSol A r₀ lam y'') = (T y'').adjoint r₀ := by
    have hst := varProInnerSol_stationary_eq A r₀ hlam y''
    rw [map_sub] at hst
    rw [hS_apply, adjoint_toContinuousLinearMap_toEuclideanLin]
    dsimp only [T]; simp only [LinearMap.coe_toContinuousLinearMap']
    exact eq_of_sub_eq_zero (by rw [← hst]; abel)
  have hdiff_eq (y' : E) : varProInnerSol A r₀ lam y' - z₀ = SinvF y' (R y') := by
    have hlamz : (lam ^ 2) • z₀ = (T y).adjoint r₀ - (T y).adjoint (T y z₀) := by
      have hSy := hSop_sol y
      rw [show varProInnerSol A r₀ lam y = z₀ from rfl, hS_apply] at hSy
      exact eq_of_sub_eq_zero (by rw [← hSy]; abel)
    have hSR : Sop y' (varProInnerSol A r₀ lam y' - z₀) = R y' := by
      rw [map_sub, hSop_sol y', hS_apply, hlamz]; dsimp only [R]; rw [sub_apply]; abel
    have hleft : SinvF y' (Sop y' (varProInnerSol A r₀ lam y' - z₀)) =
        varProInnerSol A r₀ lam y' - z₀ := by
      dsimp only [SinvF, Sop]
      rw [← mul_apply_eq_comp, ← map_mul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet y')), map_one, one_apply_eq_self]
    rw [← hleft, hSR]
  have hadj_deriv : HasFDerivAt (fun y' ↦ (T y').adjoint) (adjL.comp dA) y :=
    adjL.hasFDerivAt.comp y hA
  have hTz₀_deriv : HasFDerivAt (fun y' ↦ T y' z₀) (dA.flip z₀) y :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ m) z₀).hasFDerivAt.comp y hA
  have hR_deriv : HasFDerivAt R dR y := by
    have h1 := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ n) r₀).hasFDerivAt.comp y
      (hadj_deriv.sub_const (T y).adjoint)
    have h2 : HasFDerivAt (fun y' ↦ (T y').adjoint (T y' z₀) - (T y).adjoint (T y z₀))
        ((LinearMap.toContinuousLinearMap (A y)ᵀ.toEuclideanLin).comp (dA.flip z₀) +
          (adjL.comp dA).flip ((A y).toEuclideanLin z₀)) y := by
      simpa only [T, adjoint_toContinuousLinearMap_toEuclideanLin,
        LinearMap.coe_toContinuousLinearMap'] using
        (hadj_deriv.clm_apply hTz₀_deriv).sub_const ((T y).adjoint (T y z₀))
    exact h1.fun_sub h2
  have hSop_cont : ContinuousAt Sop y := by
    rw [show Sop = fun y' ↦ (T y').adjoint.comp (T y') +
      (lam ^ 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ n) from
      funext fun y' ↦ dampedGram_toEuclideanCLM_eq (A y') (lam ^ 2)]
    exact (hadj_deriv.continuousAt.clm_comp hA.continuousAt).add continuousAt_const
  have hresolvent (y' : E) (v : EuclideanSpace ℝ n) :
      (SinvF y' - Sinv) v = - SinvF y' ((Sop y' - Sop y) (Sinv v)) := by
    have h1 : Sop y (Sinv v) = v :=
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (hdet y) v
    have h2 : SinvF y' (Sop y' (Sinv v)) = Sinv v := by
      dsimp only [SinvF, Sop]
      rw [← mul_apply_eq_comp, ← map_mul,
        nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet y')), map_one, one_apply_eq_self]
    rw [sub_apply, sub_apply, map_sub, h1, h2]; abel
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hRy : R y = 0 := by simp [R]
  have hR_o : (fun h : E ↦ R (y + h) - dR h) =o[𝓝 0] fun h ↦ h := by
    simpa only [hRy, sub_zero] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hR_deriv
  have hsplit (h : E) :
      varProInnerSol A r₀ lam (y + h) - varProInnerSol A r₀ lam y - (Sinv.comp dR) h =
        SinvF (y + h) (R (y + h) - dR h) + (SinvF (y + h) - Sinv) (dR h) := by
    have hlin (u v : EuclideanSpace ℝ n) :
        SinvF (y + h) u - Sinv v = SinvF (y + h) (u - v) + (SinvF (y + h) - Sinv) v := by
      rw [map_sub, sub_apply]; abel
    rw [show varProInnerSol A r₀ lam (y + h) - varProInnerSol A r₀ lam y =
      SinvF (y + h) (R (y + h)) from hdiff_eq (y + h), ContinuousLinearMap.comp_apply]
    exact hlin (R (y + h)) (dR h)
  refine Asymptotics.IsLittleO.congr' (Asymptotics.IsLittleO.add ?_ ?_)
    (Eventually.of_forall fun h ↦ (hsplit h).symm) EventuallyEq.rfl
  · refine Asymptotics.IsBigO.trans_isLittleO ?_ hR_o
    rw [Asymptotics.isBigO_iff]
    exact ⟨(lam ^ 2)⁻¹, Eventually.of_forall fun h ↦ ((SinvF (y + h)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (opNorm_dampedGram_inv_le (A (y + h)) hlam2) (norm_nonneg _))⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    set K := (lam ^ 2)⁻¹ * ‖Sinv‖ * ‖dR‖ + 1
    have hK : 0 < K := by dsimp only [K]; positivity
    have htend : Tendsto (fun h : E ↦ Sop (y + h) - Sop y) (𝓝 0) (𝓝 0) := by
      have hadd : Tendsto (fun h : E ↦ y + h) (𝓝 0) (𝓝 (y + 0)) :=
        tendsto_const_nhds.add tendsto_id
      rw [add_zero] at hadd
      have hcomp : Tendsto (fun h : E ↦ Sop (y + h)) (𝓝 0) (𝓝 (Sop y)) :=
        hSop_cont.tendsto.comp hadd
      have hsub := hcomp.sub (tendsto_const_nhds (x := Sop y))
      simpa only [sub_self] using hsub
    filter_upwards [htend.eventually (Metric.ball_mem_nhds 0 (div_pos hc hK))] with h hh
    have hh' : ‖Sop (y + h) - Sop y‖ < c / K := by simpa [dist_zero_right] using hh
    rw [hresolvent (y + h) (dR h), norm_neg]
    calc ‖SinvF (y + h) ((Sop (y + h) - Sop y) (Sinv (dR h)))‖
        ≤ (lam ^ 2)⁻¹ * (‖Sop (y + h) - Sop y‖ * (‖Sinv‖ * (‖dR‖ * ‖h‖))) :=
          ((SinvF (y + h)).le_opNorm _).trans <|
            mul_le_mul (opNorm_dampedGram_inv_le (A (y + h)) hlam2)
              (((Sop (y + h) - Sop y).le_opNorm _).trans <|
                mul_le_mul_of_nonneg_left ((Sinv.le_opNorm _).trans
                  (mul_le_mul_of_nonneg_left (dR.le_opNorm h) (norm_nonneg _))) (norm_nonneg _))
              (norm_nonneg _) (inv_nonneg.mpr hlam2.le)
      _ = ‖Sop (y + h) - Sop y‖ * ((lam ^ 2)⁻¹ * ‖Sinv‖ * ‖dR‖) * ‖h‖ := by ring
      _ ≤ (c / K) * K * ‖h‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul hh'.le (by dsimp only [K]; linarith) (by positivity) (div_pos hc hK).le)
          (norm_nonneg h)
      _ = c * ‖h‖ := by rw [div_mul_cancel₀ c hK.ne']

/-- **Differentiability of `varProInnerSol`.** -/
theorem differentiableAt_varProInnerSol {A : E → Matrix m n ℝ} {y : E}
    (hA : DifferentiableAt ℝ (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) :
    DifferentiableAt ℝ (varProInnerSol A r₀ lam) y :=
  (hasFDerivAt_varProInnerSol hA.hasFDerivAt r₀ hlam).differentiableAt

/-- **Golub–Pereyra Envelope Theorem.** -/
theorem hasFDerivAt_varProReducedObj {A : E → Matrix m n ℝ}
    {dA : E →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)} {y : E}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) :
    HasFDerivAt (varProReducedObj A r₀ lam)
      ((2 : ℝ) • (innerSL ℝ ((A y).toEuclideanLin (varProInnerSol A r₀ lam y) - r₀)).comp
        (dA.flip (varProInnerSol A r₀ lam y))) y := by
  set z := varProInnerSol A r₀ lam
  obtain ⟨dz, hdz⟩ : ∃ dz : E →L[ℝ] EuclideanSpace ℝ n, HasFDerivAt z dz y :=
    ⟨_, hasFDerivAt_varProInnerSol hA r₀ hlam⟩
  let T (y' : E) : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
    LinearMap.toContinuousLinearMap (A y').toEuclideanLin
  have h1 := ((hA.clm_apply hdz).sub_const r₀).norm_sq
  have h2 := (hdz.norm_sq).const_mul (lam ^ 2)
  rw [show varProReducedObj A r₀ lam = fun y' ↦ ‖T y' (z y') - r₀‖ ^ 2 + lam ^ 2 * ‖z y'‖ ^ 2 from
    funext fun y' ↦ varProFullObj_eq_norm_sq A r₀ lam (z y') y']
  refine (h1.fun_add h2).congr_fderiv ?_
  ext dy
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, LinearMap.coe_toContinuousLinearMap', inner_add_right]
  linarith [varProInnerSol_inner_orthog A r₀ hlam y (dz dy)]

end EntrywiseBridge

section EuclideanJacobians

variable {m n p : Type*}

/-- The *Kaufman / Golub–Pereyra augmented Jacobian* `Matrix (m ⊕ n) p ℝ` stacking `J` above `0`. -/
def varProAugJacobian (J : Matrix m p ℝ) : Matrix (m ⊕ n) p ℝ :=
  Matrix.of fun idx l ↦ Sum.elim (fun i ↦ J i l) (fun _ ↦ 0) idx

/-- Definitional formula for `Optimization.varProAugJacobian`. -/
theorem varProAugJacobian_def (J : Matrix m p ℝ) :
    varProAugJacobian (n := n) J =
      Matrix.of fun idx l ↦ Sum.elim (fun i ↦ J i l) (fun _ ↦ 0) idx := rfl

@[simp, grind =]
theorem varProAugJacobian_inl (J : Matrix m p ℝ) (i : m) (l : p) :
    varProAugJacobian (n := n) J (Sum.inl i) l = J i l := rfl

@[simp, grind =]
theorem varProAugJacobian_inr (J : Matrix m p ℝ) (j : n) (l : p) :
    varProAugJacobian (n := n) J (Sum.inr j) l = 0 := rfl

@[simp, grind =]
theorem varProAugJacobian_zero : varProAugJacobian (n := n) (0 : Matrix m p ℝ) = 0 := by
  ext (i | j) l <;> rfl

end EuclideanJacobians

section ReducedJacobianBasic

variable {m n p : Type*} [Fintype m] [DecidableEq p]

/-- The *variable-projection reduced Jacobian* `J(z) ∈ Matrix m p ℝ` with entries
`J(z)_{i, l} = (dA e_l z)_i`, representing `dy ↦ (dA dy) z`. -/
noncomputable def varProReducedJacobian
    (dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m))
    (z : EuclideanSpace ℝ n) : Matrix m p ℝ :=
  Matrix.of fun i l ↦ dA (EuclideanSpace.single l 1) z i

/-- Definitional formula for `Optimization.varProReducedJacobian`. -/
theorem varProReducedJacobian_def
    (dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m))
    (z : EuclideanSpace ℝ n) :
    varProReducedJacobian dA z = Matrix.of fun i l ↦ dA (EuclideanSpace.single l 1) z i := rfl

@[simp, grind =]
theorem varProReducedJacobian_apply
    (dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m))
    (z : EuclideanSpace ℝ n) (i : m) (l : p) :
    varProReducedJacobian dA z i l = dA (EuclideanSpace.single l 1) z i := rfl

@[simp, grind =]
theorem varProReducedJacobian_zero_right
    (dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)) :
    varProReducedJacobian dA 0 = 0 := by ext i l; simp [varProReducedJacobian_apply]

@[simp, grind =]
theorem varProReducedJacobian_zero_left (z : EuclideanSpace ℝ n) :
    varProReducedJacobian
      (0 : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)) z = 0 := by
  ext i l; simp [varProReducedJacobian_apply]

/-- `varProReducedJacobian dA z` acts on `v : EuclideanSpace ℝ p` as `dA v z`. -/
theorem varProReducedJacobian_toEuclideanLin [Fintype p]
    (dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m))
    (z : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ p) :
    (varProReducedJacobian dA z).toEuclideanLin v = dA v z := by
  have hv : v = ∑ l : p, v l • EuclideanSpace.single l (1 : ℝ) := by
    ext k; simp [PiLp.ofLp_single, Pi.single_apply]
  ext i; conv_rhs => rw [hv]
  simp only [map_sum, map_smul, sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toEuclideanLin, toLpLin_apply, mulVec,
    dotProduct, varProReducedJacobian_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

end ReducedJacobianBasic

section CoordinateGradient

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Applying `(varProAugJacobian J)ᵀ` to `varProAugRes` recovers `Jᵀ (A(y) z - r₀)`. -/
theorem varProAugJacobian_transpose_toEuclideanLin_varProAugRes {Y : Type*}
    (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y)
    (J : Matrix m p ℝ) :
    Jᵀ.toEuclideanLin ((A y).toEuclideanLin z - r₀) =
      (varProAugJacobian (n := n) J)ᵀ.toEuclideanLin (varProAugRes A r₀ lam z y) := by
  ext l; simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, transpose_apply]
  rw [Fintype.sum_sum_type]; simp [varProAugJacobian_inl, varProAugJacobian_inr, varProAugRes_inl]

/-- **Augmented Jacobian transpose-residual identity (`varProReducedJacobian`).** -/
theorem varProReducedJacobian_transpose_eq_varProAugJacobian [DecidableEq p] {Y : Type*}
    (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y)
    (dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)) :
    (varProReducedJacobian dA z)ᵀ.toEuclideanLin ((A y).toEuclideanLin z - r₀) =
      (varProAugJacobian (n := n) (varProReducedJacobian dA z))ᵀ.toEuclideanLin
        (varProAugRes A r₀ lam z y) :=
  varProAugJacobian_transpose_toEuclideanLin_varProAugRes A r₀ lam z y (varProReducedJacobian dA z)

/-- **Coordinate Riesz gradient (`HasGradientAt`) of `varProReducedObj`.** -/
theorem hasGradientAt_varProReducedObj [Fintype p] [DecidableEq p]
    {A : EuclideanSpace ℝ p → Matrix m n ℝ}
    {dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)}
    {y : EuclideanSpace ℝ p}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) :
    HasGradientAt (varProReducedObj A r₀ lam)
      ((2 : ℝ) • (varProReducedJacobian dA (varProInnerSol A r₀ lam y))ᵀ.toEuclideanLin
        ((A y).toEuclideanLin (varProInnerSol A r₀ lam y) - r₀)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_varProReducedObj hA r₀ hlam).congr_fderiv ?_
  ext dy
  set z₀ := varProInnerSol A r₀ lam y
  set J := varProReducedJacobian dA z₀
  have hadj : Jᵀ.toEuclideanLin = J.toEuclideanLin.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real, hadj,
    LinearMap.adjoint_inner_left, varProReducedJacobian_toEuclideanLin, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    smul_eq_mul, J, z₀]

/-- **Coordinate `gradient` formula for `varProReducedObj`.** -/
theorem gradient_varProReducedObj [Fintype p] [DecidableEq p]
    {A : EuclideanSpace ℝ p → Matrix m n ℝ}
    {dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)}
    {y : EuclideanSpace ℝ p}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) :
    ∇ (varProReducedObj A r₀ lam) y =
      (2 : ℝ) • (varProReducedJacobian dA (varProInnerSol A r₀ lam y))ᵀ.toEuclideanLin
        ((A y).toEuclideanLin (varProInnerSol A r₀ lam y) - r₀) :=
  (hasGradientAt_varProReducedObj hA r₀ hlam).gradient

end CoordinateGradient

/-! ### 3. Kaufman Reduced Gauss–Newton Step and Line-Search Monotonicity -/

section KaufmanEquivalence

variable {Y m n p : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

private lemma norm_varProAugJacobian_sub_neg_varProAugRes_sq (A : Y → Matrix m n ℝ)
    (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y) (J : Matrix m p ℝ)
    (d : EuclideanSpace ℝ p) :
    ‖(varProAugJacobian (n := n) J).toEuclideanLin d - (-varProAugRes A r₀ lam z y)‖ ^ 2 =
      ‖J.toEuclideanLin d - (r₀ - (A y).toEuclideanLin z)‖ ^ 2 + lam ^ 2 * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hlhs : ((varProAugJacobian (n := n) J).toEuclideanLin d -
        (-varProAugRes A r₀ lam z y)) (Sum.inl i) =
        (J.toEuclideanLin d - (r₀ - (A y).toEuclideanLin z)) i := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_neg, Pi.sub_apply, Pi.neg_apply, varProAugRes_inl,
        toEuclideanLin, toLpLin_apply, mulVec, dotProduct, varProAugJacobian_inl]; ring
    rw [hlhs]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrhs : ((varProAugJacobian (n := n) J).toEuclideanLin d -
        (-varProAugRes A r₀ lam z y)) (Sum.inr j) = lam * z j := by
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, varProAugJacobian_inr,
        varProAugRes_inr]
    rw [hrhs, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Kaufman reduced-versus-augmented least-squares equivalence.** -/
theorem isLeastSquaresSol_varProAugJacobian_iff (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y) (J : Matrix m p ℝ) (d : EuclideanSpace ℝ p) :
    J.IsLeastSquaresSol (r₀ - (A y).toEuclideanLin z) d ↔
      (varProAugJacobian (n := n) J).IsLeastSquaresSol (-varProAugRes A r₀ lam z y) d := by
  rw [Matrix.isLeastSquaresSol_iff, Matrix.isLeastSquaresSol_iff]
  refine ⟨fun h v ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_,
    fun h v ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  · rw [norm_varProAugJacobian_sub_neg_varProAugRes_sq,
      norm_varProAugJacobian_sub_neg_varProAugRes_sq]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (h v) 2) _
  · have hsq := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
    rw [norm_varProAugJacobian_sub_neg_varProAugRes_sq,
      norm_varProAugJacobian_sub_neg_varProAugRes_sq] at hsq
    linarith

/-- **Normal-equations characterization of the Kaufman Gauss–Newton step.** -/
theorem isLeastSquaresSol_varProReduced_iff_normal_mulVec (A : Y → Matrix m n ℝ)
    (r₀ : EuclideanSpace ℝ m) (z : EuclideanSpace ℝ n) (y : Y) (J : Matrix m p ℝ)
    (d : EuclideanSpace ℝ p) :
    J.IsLeastSquaresSol (r₀ - (A y).toEuclideanLin z) d ↔
      (Jᵀ * J) *ᵥ d.ofLp = Jᵀ *ᵥ (r₀ - (A y).toEuclideanLin z).ofLp := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isLeastSquaresSol_iff_normal_mulVec (A := J)
      (b := r₀ - (A y).toEuclideanLin z) (x := d))

/-- **Three-way equivalence (`List.TFAE`) for Kaufman Gauss–Newton steps.** -/
theorem isLeastSquaresSol_kaufman_tfae (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m)
    (lam : ℝ) (z : EuclideanSpace ℝ n) (y : Y) (J : Matrix m p ℝ) (d : EuclideanSpace ℝ p) :
    List.TFAE [J.IsLeastSquaresSol (r₀ - (A y).toEuclideanLin z) d,
      (varProAugJacobian (n := n) J).IsLeastSquaresSol (-varProAugRes A r₀ lam z y) d,
      (Jᵀ * J) *ᵥ d.ofLp = Jᵀ *ᵥ (r₀ - (A y).toEuclideanLin z).ofLp] := by
  tfae_have 1 ↔ 2 := isLeastSquaresSol_varProAugJacobian_iff A r₀ lam z y J d
  tfae_have 1 ↔ 3 := isLeastSquaresSol_varProReduced_iff_normal_mulVec A r₀ z y J d
  tfae_finish

end KaufmanEquivalence

section KaufmanDescent

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

/-- **Kaufman Gauss–Newton descent-direction identity.** -/
theorem inner_gradient_varProReducedObj_eq_neg_two_norm_sq
    {A : EuclideanSpace ℝ p → Matrix m n ℝ}
    {dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)}
    {y d : EuclideanSpace ℝ p}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0)
    (hls : (varProReducedJacobian dA (varProInnerSol A r₀ lam y)).IsLeastSquaresSol
      (r₀ - (A y).toEuclideanLin (varProInnerSol A r₀ lam y)) d) :
    ⟪∇ (varProReducedObj A r₀ lam) y, d⟫_ℝ =
      -2 * ‖(varProReducedJacobian dA (varProInnerSol A r₀ lam y)).toEuclideanLin d‖ ^ 2 := by
  set z := varProInnerSol A r₀ lam y
  set J := varProReducedJacobian dA z
  have hnorm : (Jᵀ * J).toEuclideanLin d = Jᵀ.toEuclideanLin (r₀ - (A y).toEuclideanLin z) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isLeastSquaresSol_iff_normal_eq (A := J)
        (b := r₀ - (A y).toEuclideanLin z) (x := d)).mp hls
  have hadj : Jᵀ.toEuclideanLin = J.toEuclideanLin.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  have hcomp : (Jᵀ * J).toEuclideanLin d = Jᵀ.toEuclideanLin (J.toEuclideanLin d) := by
    simp [toEuclideanLin, toLpLin_mul_same]
  rw [gradient_varProReducedObj hA r₀ hlam]
  change ⟪(2 : ℝ) • Jᵀ.toEuclideanLin ((A y).toEuclideanLin z - r₀), d⟫_ℝ =
    -2 * ‖J.toEuclideanLin d‖ ^ 2
  rw [show (A y).toEuclideanLin z - r₀ = -(r₀ - (A y).toEuclideanLin z) by abel, map_neg, smul_neg,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real, ← hnorm, hcomp, hadj,
    LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; ring

/-- Every Kaufman Gauss–Newton step is a non-ascent direction for `varProReducedObj`. -/
theorem inner_gradient_varProReducedObj_nonpos {A : EuclideanSpace ℝ p → Matrix m n ℝ}
    {dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)}
    {y d : EuclideanSpace ℝ p}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0)
    (hls : (varProReducedJacobian dA (varProInnerSol A r₀ lam y)).IsLeastSquaresSol
      (r₀ - (A y).toEuclideanLin (varProInnerSol A r₀ lam y)) d) :
    ⟪∇ (varProReducedObj A r₀ lam) y, d⟫_ℝ ≤ 0 := by
  rw [inner_gradient_varProReducedObj_eq_neg_two_norm_sq hA r₀ hlam hls]
  nlinarith [sq_nonneg
    ‖(varProReducedJacobian dA (varProInnerSol A r₀ lam y)).toEuclideanLin d‖]

/-- **Strict Gauss–Newton descent characterization.** -/
theorem inner_gradient_varProReducedObj_neg_iff {A : EuclideanSpace ℝ p → Matrix m n ℝ}
    {dA : EuclideanSpace ℝ p →L[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m)}
    {y d : EuclideanSpace ℝ p}
    (hA : HasFDerivAt (fun y' ↦ LinearMap.toContinuousLinearMap (A y').toEuclideanLin) dA y)
    (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0)
    (hls : (varProReducedJacobian dA (varProInnerSol A r₀ lam y)).IsLeastSquaresSol
      (r₀ - (A y).toEuclideanLin (varProInnerSol A r₀ lam y)) d) :
    ⟪∇ (varProReducedObj A r₀ lam) y, d⟫_ℝ < 0 ↔
      (varProReducedJacobian dA (varProInnerSol A r₀ lam y))ᵀ.toEuclideanLin
        (r₀ - (A y).toEuclideanLin (varProInnerSol A r₀ lam y)) ≠ 0 := by
  set z := varProInnerSol A r₀ lam y
  set J := varProReducedJacobian dA z
  have hnorm : (Jᵀ * J).toEuclideanLin d = Jᵀ.toEuclideanLin (r₀ - (A y).toEuclideanLin z) := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isLeastSquaresSol_iff_normal_eq (A := J)
        (b := r₀ - (A y).toEuclideanLin z) (x := d)).mp hls
  have hcomp : (Jᵀ * J).toEuclideanLin d = Jᵀ.toEuclideanLin (J.toEuclideanLin d) := by
    simp [toEuclideanLin, toLpLin_mul_same]
  have hadj : Jᵀ.toEuclideanLin = J.toEuclideanLin.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  rw [inner_gradient_varProReducedObj_eq_neg_two_norm_sq hA r₀ hlam hls]
  refine ⟨fun hneg hzero ↦ ?_, fun hne ↦ ?_⟩
  · have hsq0 : ‖J.toEuclideanLin d‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, ← hadj, ← hcomp, hnorm,
        hzero, inner_zero_left]
    linarith
  · have hJd : J.toEuclideanLin d ≠ 0 := fun h0 ↦ hne (by rw [← hnorm, hcomp, h0, map_zero])
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hJd)]

end KaufmanDescent

section LineSearch

variable {Y m n : Type*} [AddCommMonoid Y] [Module ℝ Y]

/-- **Nonnegative line-search non-increase (`varProFullObj`).** -/
theorem varProFullObj_lineSearch_le [Fintype m] [Fintype n] [DecidableEq n]
    (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (z : EuclideanSpace ℝ n)
    (y d : Y) {γStar : ℝ}
    (hmin : IsMinOn (fun γ : ℝ ↦ varProFullObj A r₀ lam z (y + γ • d)) (Set.Ici 0) γStar) :
    varProFullObj A r₀ lam z (y + γStar • d) ≤ varProFullObj A r₀ lam z y := by
  simpa only [zero_smul, add_zero] using isMinOn_iff.mp hmin 0 (Set.mem_Ici.mpr le_rfl)

/-- At `γStar = 0`, the line-search objective equals `varProFullObj A r₀ lam z y`. -/
theorem varProFullObj_lineSearch_zero [Fintype m] [Fintype n] [DecidableEq n]
    (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) (lam : ℝ) (z : EuclideanSpace ℝ n)
    (y d : Y) :
    varProFullObj A r₀ lam z (y + (0 : ℝ) • d) = varProFullObj A r₀ lam z y := by
  rw [zero_smul, add_zero]

/-- **Two-stage variable-projection + line-search monotonicity (`varProReducedObj`).** -/
theorem varProReducedObj_lineSearch_le [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Y → Matrix m n ℝ) (r₀ : EuclideanSpace ℝ m) {lam : ℝ} (hlam : lam ≠ 0) (y d : Y)
    {γStar : ℝ}
    (hmin : IsMinOn
      (fun γ : ℝ ↦ varProFullObj A r₀ lam (varProInnerSol A r₀ lam y) (y + γ • d))
      (Set.Ici 0) γStar) :
    varProReducedObj A r₀ lam (y + γStar • d) ≤ varProReducedObj A r₀ lam y :=
  (varProReducedObj_le_varProFullObj A r₀ hlam (varProInnerSol A r₀ lam y) (y + γStar • d)).trans
    (varProFullObj_lineSearch_le A r₀ lam (varProInnerSol A r₀ lam y) y d hmin)

end LineSearch

/-! ### 4. Weighted Generalized Cross-Validation -/

section InfluenceMatrix

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The *Tikhonov influence (hat) matrix* `M * (Mᵀ * M + lam ^ 2 • 1)⁻¹ * Mᵀ`. -/
noncomputable def tikhonovInfluenceMatrix (M : Matrix m n ℝ) (lam : ℝ) : Matrix m m ℝ :=
  M * (Mᵀ * M + (lam ^ 2) • 1)⁻¹ * Mᵀ

/-- Definitional formula for `Optimization.tikhonovInfluenceMatrix`. -/
theorem tikhonovInfluenceMatrix_def (M : Matrix m n ℝ) (lam : ℝ) :
    tikhonovInfluenceMatrix M lam = M * (Mᵀ * M + (lam ^ 2) • 1)⁻¹ * Mᵀ := rfl

/-- Factorization `tikhonovInfluenceMatrix M lam = M * M.tikhonovMatrix (lam ^ 2)`. -/
theorem tikhonovInfluenceMatrix_eq_mul_tikhonovMatrix (M : Matrix m n ℝ) (lam : ℝ) :
    tikhonovInfluenceMatrix M lam = M * M.tikhonovMatrix (lam ^ 2) := by
  rw [tikhonovInfluenceMatrix_def, Matrix.tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.mul_assoc]

@[simp, grind =]
theorem tikhonovInfluenceMatrix_zero_matrix (lam : ℝ) :
    tikhonovInfluenceMatrix (0 : Matrix m n ℝ) lam = 0 := by simp [tikhonovInfluenceMatrix_def]

@[simp, grind =]
theorem tikhonovInfluenceMatrix_neg_lam (M : Matrix m n ℝ) (lam : ℝ) :
    tikhonovInfluenceMatrix M (-lam) = tikhonovInfluenceMatrix M lam := by
  rw [tikhonovInfluenceMatrix_def, tikhonovInfluenceMatrix_def, neg_sq]

/-- `tikhonovInfluenceMatrix M lam` is symmetric for every `lam : ℝ`. -/
theorem isSymm_tikhonovInfluenceMatrix (M : Matrix m n ℝ) (lam : ℝ) :
    (tikhonovInfluenceMatrix M lam).IsSymm := by
  rw [Matrix.IsSymm, tikhonovInfluenceMatrix_def, transpose_mul, transpose_mul,
    transpose_transpose, transpose_nonsing_inv, transpose_add, transpose_mul, transpose_transpose,
    transpose_smul, transpose_one, Matrix.mul_assoc]

/-- General trace identity for `lam ≠ 0`. -/
theorem trace_tikhonovInfluenceMatrix_card (M : Matrix m n ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (tikhonovInfluenceMatrix M lam).trace =
      (Fintype.card n : ℝ) - lam ^ 2 * ((Mᵀ * M + (lam ^ 2) • 1)⁻¹).trace := by
  set S : Matrix n n ℝ := Mᵀ * M + (lam ^ 2) • 1
  have hS : IsUnit S.det := by
    rw [← isUnit_iff_isUnit_det]
    simpa only [S, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one M (sq_pos_of_ne_zero hlam)
  have hres : S⁻¹ * (Mᵀ * M) = 1 - (lam ^ 2) • S⁻¹ := eq_sub_of_add_eq <| by
    calc S⁻¹ * (Mᵀ * M) + (lam ^ 2) • S⁻¹
        = S⁻¹ * (Mᵀ * M + (lam ^ 2) • 1) := by rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul S hS
  calc (tikhonovInfluenceMatrix M lam).trace
      = (M * S⁻¹ * Mᵀ).trace := by rw [tikhonovInfluenceMatrix_def]
    _ = (Mᵀ * M * S⁻¹).trace := Matrix.trace_mul_cycle M S⁻¹ Mᵀ
    _ = (S⁻¹ * (Mᵀ * M)).trace := Matrix.trace_mul_comm (Mᵀ * M) S⁻¹
    _ = (Fintype.card n : ℝ) - lam ^ 2 * (S⁻¹).trace := by
        rw [hres, trace_sub, trace_one, trace_smul, smul_eq_mul]

/-- For `lam ≠ 0`, `0 ≤ (tikhonovInfluenceMatrix M lam).trace`. -/
theorem trace_tikhonovInfluenceMatrix_nonneg (M : Matrix m n ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    0 ≤ (tikhonovInfluenceMatrix M lam).trace := by
  classical
  set S : Matrix n n ℝ := Mᵀ * M + (lam ^ 2) • 1
  have hS : IsUnit S.det := by
    rw [← isUnit_iff_isUnit_det]
    simpa only [S, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one M (sq_pos_of_ne_zero hlam)
  rw [tikhonovInfluenceMatrix_def, Matrix.trace]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply]
  let e : m → ℝ := Pi.single i 1
  let u : n → ℝ := S⁻¹ *ᵥ (Mᵀ *ᵥ e)
  have hSu : S *ᵥ u = Mᵀ *ᵥ e := by
    dsimp only [u]; rw [mulVec_mulVec, mul_nonsing_inv S hS, one_mulVec]
  have hdiag : (M * S⁻¹ * Mᵀ) i i = (S *ᵥ u) ⬝ᵥ u := by
    have h1 : (M * S⁻¹ * Mᵀ) i i = e ⬝ᵥ ((M * (S⁻¹ * Mᵀ)) *ᵥ e) := by
      rw [Matrix.mul_assoc]; simp [e, single_dotProduct]
    have h2 : e ⬝ᵥ ((M * (S⁻¹ * Mᵀ)) *ᵥ e) = (Mᵀ *ᵥ e) ⬝ᵥ u := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    rw [h1, h2, ← hSu]
  have hexp : (S *ᵥ u) ⬝ᵥ u = (M *ᵥ u) ⬝ᵥ (M *ᵥ u) + lam ^ 2 * (u ⬝ᵥ u) := by
    dsimp only [S]
    rw [add_mulVec, smul_mulVec, one_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_comm (Mᵀ *ᵥ (M *ᵥ u)) u, dotProduct_mulVec, vecMul_transpose]
  rw [hdiag, hexp]
  have h1 : 0 ≤ (M *ᵥ u) ⬝ᵥ (M *ᵥ u) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have h2 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  nlinarith [sq_nonneg lam]

private lemma diag_dampedGram_inv_pos (M : Matrix m n ℝ) {lam : ℝ} (hlam : lam ≠ 0) (j : n) :
    0 < ((Mᵀ * M + (lam ^ 2) • 1 : Matrix n n ℝ)⁻¹) j j := by
  set S : Matrix n n ℝ := Mᵀ * M + (lam ^ 2) • 1
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  have hS : IsUnit S.det := by
    rw [← isUnit_iff_isUnit_det]
    simpa only [S, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.isUnit_conjTranspose_mul_self_add_smul_one M hlam2
  let e : n → ℝ := Pi.single j 1
  let w : n → ℝ := S⁻¹ *ᵥ e
  have hSw : S *ᵥ w = e := by dsimp only [w]; rw [mulVec_mulVec, mul_nonsing_inv S hS, one_mulVec]
  have hdiag : (S⁻¹) j j = (S *ᵥ w) ⬝ᵥ w := by
    rw [show (S⁻¹) j j = e ⬝ᵥ w by simp [e, w, single_dotProduct], hSw]
  have hexp : (S *ᵥ w) ⬝ᵥ w = (M *ᵥ w) ⬝ᵥ (M *ᵥ w) + lam ^ 2 * (w ⬝ᵥ w) := by
    dsimp only [S]
    rw [add_mulVec, smul_mulVec, one_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_comm (Mᵀ *ᵥ (M *ᵥ w)) w, dotProduct_mulVec, vecMul_transpose]
  have hw_ne : ∃ l : n, w l ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hw0 : w = 0 := funext hzero
    rw [hw0, mulVec_zero] at hSw
    have : (0 : ℝ) = 1 := by simpa [e] using congrFun hSw j
    norm_num at this
  obtain ⟨l, hl⟩ := hw_ne
  have hww_pos : 0 < w ⬝ᵥ w :=
    Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (w k)) ⟨l, Finset.mem_univ l, mul_self_pos.mpr hl⟩
  have hMM : 0 ≤ (M *ᵥ w) ⬝ᵥ (M *ᵥ w) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [hdiag, hexp]; nlinarith

end InfluenceMatrix

section WeightedGCVGeneral

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- The *weighted GCV denominator* `trace(1 - ω • tikhonovInfluenceMatrix M lam)`. -/
noncomputable def weightedGCVDenom (M : Matrix m n ℝ) (lam ω : ℝ) : ℝ :=
  (1 - ω • tikhonovInfluenceMatrix M lam).trace

/-- Definitional formula for `Optimization.weightedGCVDenom`. -/
theorem weightedGCVDenom_def (M : Matrix m n ℝ) (lam ω : ℝ) :
    weightedGCVDenom M lam ω = (1 - ω • tikhonovInfluenceMatrix M lam).trace := rfl

/-- Explicit expansion `weightedGCVDenom M lam ω = card m - ω * trace(H_lam)`. -/
theorem weightedGCVDenom_eq_card_sub (M : Matrix m n ℝ) (lam ω : ℝ) :
    weightedGCVDenom M lam ω =
      (Fintype.card m : ℝ) - ω * (tikhonovInfluenceMatrix M lam).trace := by
  rw [weightedGCVDenom_def, trace_sub, trace_one, trace_smul, smul_eq_mul]

@[simp, grind =]
theorem weightedGCVDenom_zero_weight (M : Matrix m n ℝ) (lam : ℝ) :
    weightedGCVDenom M lam 0 = Fintype.card m := by
  rw [weightedGCVDenom_eq_card_sub, zero_mul, sub_zero]

@[simp, grind =]
theorem weightedGCVDenom_zero_matrix (lam ω : ℝ) :
    weightedGCVDenom (0 : Matrix m n ℝ) lam ω = Fintype.card m := by
  rw [weightedGCVDenom_eq_card_sub, tikhonovInfluenceMatrix_zero_matrix, trace_zero, mul_zero,
    sub_zero]

/-- **Numerator residual identity.** -/
theorem one_sub_tikhonovInfluenceMatrix_toEuclideanLin (M : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (lam : ℝ) :
    (1 - tikhonovInfluenceMatrix M lam).toEuclideanLin b =
      b - M.toEuclideanLin ((M.tikhonovMatrix (lam ^ 2)).toEuclideanLin b) := by
  rw [tikhonovInfluenceMatrix_eq_mul_tikhonovMatrix, map_sub, LinearMap.sub_apply]
  simp [toEuclideanLin, toLpLin_one, toLpLin_mul_same]

end WeightedGCVGeneral

section WeightedGCVFin

/-- The *weighted generalized cross-validation (WGCV) score* for `(k + 1) × k` systems. -/
noncomputable def weightedGCVScore {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam ω : ℝ) : ℝ :=
  ((k : ℝ) * ‖(1 - tikhonovInfluenceMatrix M lam).toEuclideanLin b‖ ^ 2) /
    (weightedGCVDenom M lam ω) ^ 2

/-- Definitional formula for `Optimization.weightedGCVScore`. -/
theorem weightedGCVScore_def {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam ω : ℝ) :
    weightedGCVScore M b lam ω =
      ((k : ℝ) * ‖(1 - tikhonovInfluenceMatrix M lam).toEuclideanLin b‖ ^ 2) /
        (weightedGCVDenom M lam ω) ^ 2 := rfl

/-- The *unweighted generalized cross-validation (GCV) score* `weightedGCVScore M b lam 1`. -/
noncomputable def gcvScore {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam : ℝ) : ℝ :=
  weightedGCVScore M b lam 1

/-- Definitional formula for `Optimization.gcvScore`. -/
theorem gcvScore_def {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam : ℝ) :
    gcvScore M b lam = weightedGCVScore M b lam 1 := rfl

@[simp, grind =]
theorem weightedGCVScore_one {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam : ℝ) :
    weightedGCVScore M b lam 1 = gcvScore M b lam := rfl

@[simp, grind =]
theorem gcvScore_zero_rhs {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) (lam : ℝ) :
    gcvScore M 0 lam = 0 := by simp [gcvScore_def, weightedGCVScore_def]

/-- Trace identity for `M : Matrix (Fin (k + 1)) (Fin k) ℝ` when `lam ≠ 0`. -/
theorem trace_tikhonovInfluenceMatrix {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (tikhonovInfluenceMatrix M lam).trace =
      (k : ℝ) - lam ^ 2 * ((Mᵀ * M + (lam ^ 2) • 1)⁻¹).trace := by
  simpa [Fintype.card_fin] using trace_tikhonovInfluenceMatrix_card M hlam

/-- For `lam ≠ 0`, `(tikhonovInfluenceMatrix M lam).trace ≤ k`. -/
theorem trace_tikhonovInfluenceMatrix_le {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) : (tikhonovInfluenceMatrix M lam).trace ≤ k := by
  rw [trace_tikhonovInfluenceMatrix M hlam]
  have htr : 0 ≤ ((Mᵀ * M + (lam ^ 2) • 1)⁻¹).trace :=
    Finset.sum_nonneg fun j _ ↦ (diag_dampedGram_inv_pos M hlam j).le
  nlinarith [sq_nonneg lam]

/-- For `0 < k` and `lam ≠ 0`, `(tikhonovInfluenceMatrix M lam).trace < k` strictly. -/
theorem trace_tikhonovInfluenceMatrix_lt {k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    (tikhonovInfluenceMatrix M lam).trace < k := by
  rw [trace_tikhonovInfluenceMatrix M hlam]
  have htr : 0 < ((Mᵀ * M + (lam ^ 2) • 1)⁻¹).trace :=
    Finset.sum_pos (fun j _ ↦ diag_dampedGram_inv_pos M hlam j) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  nlinarith [sq_pos_of_ne_zero hlam]

/-- **Strict denominator lower bound**: `1 ≤ weightedGCVDenom M lam ω` for `lam ≠ 0` and `ω ≤ 1`. -/
theorem one_le_weightedGCVDenom {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam ω : ℝ}
    (hlam : lam ≠ 0) (hω : ω ≤ 1) : 1 ≤ weightedGCVDenom M lam ω := by
  rw [weightedGCVDenom_eq_card_sub, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hnn := trace_tikhonovInfluenceMatrix_nonneg M hlam
  linarith [(mul_le_of_le_one_left hnn hω).trans (trace_tikhonovInfluenceMatrix_le M hlam)]

/-- For `lam ≠ 0` and `ω ≤ 1`, `weightedGCVDenom M lam ω ≠ 0`. -/
theorem weightedGCVDenom_ne_zero {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ) {lam ω : ℝ}
    (hlam : lam ≠ 0) (hω : ω ≤ 1) : weightedGCVDenom M lam ω ≠ 0 := by
  linarith [one_le_weightedGCVDenom M hlam hω]

/-- `weightedGCVScore` is nonnegative for all `M`, `b`, `lam`, and `ω`. -/
theorem weightedGCVScore_nonneg {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam ω : ℝ) : 0 ≤ weightedGCVScore M b lam ω := by
  rw [weightedGCVScore_def]; positivity

/-- `gcvScore` is nonnegative for all `M`, `b`, and `lam`. -/
theorem gcvScore_nonneg {k : ℕ} (M : Matrix (Fin (k + 1)) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (lam : ℝ) : 0 ≤ gcvScore M b lam :=
  weightedGCVScore_nonneg M b lam 1

end WeightedGCVFin

/-! ### 5. Concrete Finite-Dimensional Witnesses -/

section Witnesses

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private def modelA (y : R2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), 0], ![y 0 - 1, y 1 - 1]]

private def targetR0 : R2 := WithLp.toLp 2 ![2, 0]

/-- **Active positive witness on `EuclideanSpace ℝ (Fin 2)`**: global joint-and-reduced minimizer
and strict one-step Kaufman Gauss–Newton descent. -/
theorem exists_varPro_minimizer_and_kaufman_descent_fin2 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (r₀ zStar yStar y₀ d : EuclideanSpace ℝ (Fin 2)) (lam : ℝ),
      lam ≠ 0 ∧ zStar ≠ 0 ∧ yStar ≠ 0 ∧ d ≠ 0 ∧
      IsMinOn (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        varProFullObj A r₀ lam p.1 p.2) (Set.univ ×ˢ Set.univ) (zStar, yStar) ∧
      zStar = varProInnerSol A r₀ lam yStar ∧
      IsMinOn (varProReducedObj A r₀ lam) Set.univ yStar ∧
      ⟪∇ (varProReducedObj A r₀ lam) y₀, d⟫_ℝ < 0 ∧
      y₀ + (1 : ℝ) • d = yStar := by
  let zStar : R2 := WithLp.toLp 2 ![1, 0]
  let yStar : R2 := WithLp.toLp 2 ![1, 1]
  let y₀ : R2 := WithLp.toLp 2 ![2, 1]
  let d : R2 := WithLp.toLp 2 ![-1, 0]
  have hfull_val (z y : R2) : varProFullObj modelA targetR0 1 z y =
      (z 0 - 2) ^ 2 + ((y 0 - 1) * z 0 + (y 1 - 1) * z 1) ^ 2 + (z 0 ^ 2 + z 1 ^ 2) := by
    rw [varProFullObj_eq_norm_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hr0 : ((modelA y).toEuclideanLin z - targetR0) 0 = z 0 - 2 := by
      simp [modelA, targetR0, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
    have hr1 : ((modelA y).toEuclideanLin z - targetR0) 1 =
        (y 0 - 1) * z 0 + (y 1 - 1) * z 1 := by
      simp [modelA, targetR0, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
    rw [hr0, hr1]; simp only [Real.norm_eq_abs, sq_abs]; ring
  have hmin : IsMinOn (fun p : R2 × R2 ↦ varProFullObj modelA targetR0 1 p.1 p.2)
      (Set.univ ×ˢ Set.univ) (zStar, yStar) := by
    rw [isMinOn_iff]; rintro ⟨z, y⟩ _; rw [hfull_val zStar yStar, hfull_val z y]
    change (1 - 2 : ℝ) ^ 2 + ((1 - 1) * 1 + (1 - 1) * 0) ^ 2 + (1 ^ 2 + 0 ^ 2) ≤ _
    nlinarith [sq_nonneg (z 0 - 1), sq_nonneg ((y 0 - 1) * z 0 + (y 1 - 1) * z 1),
      sq_nonneg (z 1)]
  obtain ⟨hzStar, hred_min⟩ :=
    (isMinOn_varProFullObj_univ_iff modelA targetR0 one_ne_zero zStar yStar).mp hmin
  let dA_entry : Fin 2 → Fin 2 → StrongDual ℝ R2 := fun i j ↦
    if i = 0 then 0 else EuclideanSpace.proj (𝕜 := ℝ) j
  have hentry (y : R2) (i j : Fin 2) :
      HasFDerivAt (fun y' : R2 ↦ modelA y' i j) (dA_entry i j) y := by
    fin_cases i <;> fin_cases j <;> simp only [modelA, dA_entry, Matrix.of_apply]
    · exact hasFDerivAt_const (1 : ℝ) y
    · exact hasFDerivAt_const (0 : ℝ) y
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).sub_const 1
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)).sub_const 1
  have hdA := hasFDerivAt_toEuclideanLin_of_entry (hentry y₀)
  set dA := ∑ i : Fin 2, ∑ j : Fin 2, (dA_entry i j).smulRight
    ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.single i (1 : ℝ)))
  have hz0_eq : varProInnerSol modelA targetR0 1 y₀ = WithLp.toLp 2 ![2 / 3, 0] := by
    have hnorm := varProInnerSol_normal_mulVec modelA targetR0 one_ne_zero y₀
    set z₀ := varProInnerSol modelA targetR0 1 y₀
    have hc0 := congrFun hnorm 0
    have hc1 := congrFun hnorm 1
    simp only [modelA, targetR0, y₀, Pi.add_apply, Pi.smul_apply, mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at hc0 hc1
    ext k; fin_cases k
    · change z₀.ofLp 0 = 2 / 3; linarith
    · change z₀.ofLp 1 = 0; linarith
  have hJ_eq : varProReducedJacobian dA (varProInnerSol modelA targetR0 1 y₀) =
      Matrix.of ![![(0 : ℝ), 0], ![2 / 3, 0]] := by
    rw [hz0_eq]; ext i l; fin_cases i <;> fin_cases l <;>
      simp [varProReducedJacobian_apply, dA, dA_entry, Fin.sum_univ_two]
  have hres_y0 : targetR0 - (modelA y₀).toEuclideanLin (WithLp.toLp 2 ![2 / 3, 0]) =
      WithLp.toLp 2 ![4 / 3, -2 / 3] := by
    ext k; fin_cases k <;> (simp [targetR0, modelA, y₀, toEuclideanLin, toLpLin_apply]; norm_num)
  have hls : (varProReducedJacobian dA (varProInnerSol modelA targetR0 1 y₀)).IsLeastSquaresSol
      (targetR0 - (modelA y₀).toEuclideanLin (varProInnerSol modelA targetR0 1 y₀)) d := by
    rw [isLeastSquaresSol_varProReduced_iff_normal_mulVec, hJ_eq, hz0_eq, hres_y0]
    ext k; fin_cases k
    · simp [d, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]; norm_num
    · simp [d, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
  have hJd : (Matrix.of ![![(0 : ℝ), 0], ![2 / 3, 0]]).toEuclideanLin d =
      WithLp.toLp 2 ![0, -2 / 3] := by
    ext k; fin_cases k
    · simp [d, toEuclideanLin, toLpLin_apply]
    · simp [d, toEuclideanLin, toLpLin_apply]; norm_num
  have hdesc : ⟪∇ (varProReducedObj modelA targetR0 1) y₀, d⟫_ℝ < 0 := by
    rw [inner_gradient_varProReducedObj_eq_neg_two_norm_sq hdA targetR0 one_ne_zero hls, hJ_eq,
      hJd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  refine ⟨modelA, targetR0, zStar, yStar, y₀, d, 1, one_ne_zero,
    fun h ↦ by simpa [zStar] using congrArg (fun v : R2 ↦ v 0) h,
    fun h ↦ by simpa [yStar] using congrArg (fun v : R2 ↦ v 0) h,
    fun h ↦ by simpa [d] using congrArg (fun v : R2 ↦ v 0) h,
    hmin, hzStar, hred_min, hdesc, ?_⟩
  ext k; fin_cases k
  · simp [y₀, d, yStar]; norm_num
  · simp [y₀, d, yStar]

/-- **Sharpness of `lam ≠ 0` for inner uniqueness** on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_varPro_nonunique_inner_zero_lam_fin2 :
    ∃ (A : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (r₀ y z₁ z₂ : EuclideanSpace ℝ (Fin 2)),
      z₁ ≠ z₂ ∧
      IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ varProFullObj A r₀ 0 z y) Set.univ z₁ ∧
      IsMinOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ varProFullObj A r₀ 0 z y) Set.univ z₂ := by
  let A : R2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![(1 : ℝ), 0], ![0, 0]]
  let r₀ : R2 := WithLp.toLp 2 ![1, 0]
  let z₁ : R2 := WithLp.toLp 2 ![1, 0]
  let z₂ : R2 := WithLp.toLp 2 ![1, 1]
  have hz_zero (z : R2) (hz0 : z 0 = 1) : varProFullObj A r₀ 0 z 0 = 0 := by
    rw [varProFullObj_zero_lam, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [A, r₀, hz0, toEuclideanLin, toLpLin_apply, dotProduct, Fin.sum_univ_two]
  refine ⟨A, r₀, 0, z₁, z₂,
    fun h ↦ by simpa [z₁, z₂] using congrArg (fun v : R2 ↦ v 1) h,
    isMinOn_iff.mpr fun z _ ↦ by rw [hz_zero z₁ rfl]; exact varProFullObj_nonneg A r₀ 0 z 0,
    isMinOn_iff.mpr fun z _ ↦ by rw [hz_zero z₂ rfl]; exact varProFullObj_nonneg A r₀ 0 z 0⟩

/-- **Weighted GCV active witness and `ω ≤ 1` sharpness on `Fin 3 × Fin 2` (`k = 2`)**. -/
theorem exists_weightedGCV_pos_and_denom_zero_witness :
    ∃ (M : Matrix (Fin 3) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 3)),
      1 < weightedGCVDenom M 1 1 ∧ 0 < gcvScore M b 1 ∧ weightedGCVDenom M 1 3 = 0 := by
  let M : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hgram : Mᵀ * M + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have hinv : (Mᵀ * M + ((1 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hgram]; refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have htr : (tikhonovInfluenceMatrix M 1).trace = 1 := by
    rw [trace_tikhonovInfluenceMatrix M one_ne_zero, hinv]; simp [Matrix.trace]; norm_num
  have hd1 : weightedGCVDenom M 1 1 = 2 := by
    rw [weightedGCVDenom_eq_card_sub, htr, Fintype.card_fin]; norm_num
  have hd3 : weightedGCVDenom M 1 3 = 0 := by
    rw [weightedGCVDenom_eq_card_sub, htr, Fintype.card_fin]; norm_num
  have hMb : Mᵀ *ᵥ b.ofLp = 0 := by
    ext j; fin_cases j <;> simp [M, b, mulVec, dotProduct, Fin.sum_univ_three]
  have hres2 : ((1 - tikhonovInfluenceMatrix M 1).toEuclideanLin b) 2 = 1 := by
    rw [one_sub_tikhonovInfluenceMatrix_toEuclideanLin, Matrix.tikhonovMatrix_def,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, id_eq]
    have h0 : ((Mᵀ * M + ((1 : ℝ) ^ 2 : ℝ) • 1)⁻¹ * Mᵀ).toEuclideanLin b = 0 := by
      ext j; change (((Mᵀ * M + ((1 : ℝ) ^ 2 : ℝ) • 1)⁻¹ * Mᵀ) *ᵥ b.ofLp) j = 0
      rw [← mulVec_mulVec, hMb, mulVec_zero]; rfl
    rw [h0, map_zero, sub_zero]; rfl
  have hnorm_pos : 0 < ‖(1 - tikhonovInfluenceMatrix M 1).toEuclideanLin b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hres2]
    have h0 : 0 ≤ ‖((1 - tikhonovInfluenceMatrix M 1).toEuclideanLin b) 0‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖((1 - tikhonovInfluenceMatrix M 1).toEuclideanLin b) 1‖ ^ 2 := sq_nonneg _
    norm_num at *; linarith
  have hgcv_pos : 0 < gcvScore M b 1 := by
    rw [gcvScore_def, weightedGCVScore_def, hd1]; positivity
  exact ⟨M, b, by linarith, hgcv_pos, hd3⟩

end Witnesses

end Optimization
