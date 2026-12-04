module

public import PaperLib.Geometry.MinimalSurface.MaximumPrinciple
public import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quasilinear Mean-Curvature Elliptic Strong Comparison and Tangency Principle

This module develops the non-divergence matrix representation of the planar mean-curvature
divergence operator on `ℝ² = EuclideanSpace ℝ (Fin 2)` and establishes the quasilinear second-order
elliptic strong comparison and tangency principles via Hopf's boundary-point lemma
(`TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq`).

## Main declarations

- `EllipticPDE.meanCurvMatrix`: the symmetric `2 × 2` elliptic coefficient matrix
  `(1 + p₀² + p₁²)⁻³/² [[1 + p₁², -p₀ p₁], [-p₀ p₁, 1 + p₀²]]` associated with the planar
  mean-curvature operator, with symmetry (`meanCurvMatrix_isSymm`), smoothness
  (`contDiff_meanCurvMatrix_entry`, `continuous_meanCurvMatrix`), uniform ellipticity lower bound
  (`meanCurvMatrix_quadForm_ge`), and trace bound (`meanCurvMatrix_trace_le`).
- `EllipticPDE.meanCurvDivOp`: the planar mean-curvature divergence operator
  `MinimalSurface.minimalGraphOp u x / √(1 + MinimalSurface.graphGradSq u x) ^ 3`, bridged to
  `meanCurvMatrix` (`sum_meanCurvMatrix_mul_fderiv_fderiv`), `TauCeti.graphMeanCurvature`
  (`meanCurvDivOp_eq_graphMeanCurvature`), and explicit divergence form
  (`div_grad_div_sqrt_eq_meanCurvDivOp`).
- Local extremum tests: `meanCurvDivOp_eq_laplacian_of_gradient_eq_zero`,
  `isLocalMax_meanCurvDivOp_nonpos`, `isLocalMin_meanCurvDivOp_nonneg`.
- **Quasilinear strong comparison / tangency principles**:
  - `EllipticPDE.eqOn_of_meanCurvDivOp_le_of_le_of_eq`: general quasilinear comparison on a
    preconnected open set `U ⊆ ℝ²` for `meanCurvDivOp u - f(x, u, ∇u)`.
  - `EllipticPDE.eqOn_of_meanCurvDivOp_le_of_ge_of_eq`: symmetric form with `v ≤ u`.
  - `EllipticPDE.eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq` and
    `EllipticPDE.eqOn_of_meanCurvDivOp_eq_div_sqrt_of_ge_of_eq`: prescribed-height corollaries for
    `meanCurvDivOp u = ψ(u) / √(1 + ‖∇u‖²)` with `C¹` (or locally Lipschitz) `ψ` on an open `I ⊆ ℝ`.
  - `EllipticPDE.eventuallyEq_of_meanCurvDivOp_eq_div_sqrt_of_le_nhds` and
    `EllipticPDE.eventuallyEq_of_meanCurvDivOp_eq_div_sqrt_of_ge_nhds`: local tangency forms.
- **Non-vacuity and sharpness witnesses**:
  - `EllipticPDE.witness_meanCurvDivOp_const_one`: positive witness on `Set.univ` with
    `ψ(s) = 2 * (1 - s) / s ^ 2` and `u = v = const 1`.
  - `EllipticPDE.witness_meanCurvDivOp_disconnected`: sharpness witness showing preconnectedness
    cannot be omitted (disjoint balls with constant minimal solutions `0` and `1`).
-/

public section

noncomputable section

namespace EllipticPDE

open Filter Matrix Metric Set RealInnerProductSpace Topology
open scoped ContDiff Gradient

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Mean-curvature coefficient matrix and divergence operator -/

section MatrixAndOperator

/-- The symmetric `2 × 2` elliptic coefficient matrix of the planar mean-curvature operator at
slope vector `p ∈ ℝ²`:
`A(p) = (1 + p₀² + p₁²)⁻³/² [[1 + p₁², -p₀ p₁], [-p₀ p₁, 1 + p₀²]]`. -/
def meanCurvMatrix (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    ((if i = j then 1 + p 0 ^ 2 + p 1 ^ 2 else 0) - p i * p j) /
      Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3

/-- Function-level unfolding identity for `EllipticPDE.meanCurvMatrix`. -/
theorem meanCurvMatrix_def (p : ℝ²) :
    meanCurvMatrix p =
      Matrix.of fun i j ↦
        ((if i = j then 1 + p 0 ^ 2 + p 1 ^ 2 else 0) - p i * p j) /
          Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3 := by rfl

/-- Entrywise evaluation of `EllipticPDE.meanCurvMatrix`. -/
@[simp, grind =] theorem meanCurvMatrix_apply (p : ℝ²) (i j : Fin 2) :
    meanCurvMatrix p i j =
      ((if i = j then 1 + p 0 ^ 2 + p 1 ^ 2 else 0) - p i * p j) /
        Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3 := by rfl

/-- Explicit `(0, 0)` entry `(1 + p₁²) / √(1 + p₀² + p₁²)³` of `meanCurvMatrix p`. -/
theorem meanCurvMatrix_zero_zero (p : ℝ²) :
    meanCurvMatrix p 0 0 = (1 + p 1 ^ 2) / Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3 := by
  simp only [meanCurvMatrix_apply, ↓reduceIte]; ring

/-- Explicit `(0, 1)` entry `-p₀ p₁ / √(1 + p₀² + p₁²)³` of `meanCurvMatrix p`. -/
theorem meanCurvMatrix_zero_one (p : ℝ²) :
    meanCurvMatrix p 0 1 = -(p 0 * p 1) / Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3 := by
  simp [meanCurvMatrix_apply]

/-- Explicit `(1, 0)` entry `-p₀ p₁ / √(1 + p₀² + p₁²)³` of `meanCurvMatrix p`. -/
theorem meanCurvMatrix_one_zero (p : ℝ²) :
    meanCurvMatrix p 1 0 = -(p 0 * p 1) / Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3 := by
  simp only [meanCurvMatrix_apply, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]; ring

/-- Explicit `(1, 1)` entry `(1 + p₀²) / √(1 + p₀² + p₁²)³` of `meanCurvMatrix p`. -/
theorem meanCurvMatrix_one_one (p : ℝ²) :
    meanCurvMatrix p 1 1 = (1 + p 0 ^ 2) / Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) ^ 3 := by
  simp only [meanCurvMatrix_apply, ↓reduceIte]; ring

/-- `meanCurvMatrix p` is symmetric for every slope vector `p ∈ ℝ²`. -/
theorem meanCurvMatrix_isSymm (p : ℝ²) : (meanCurvMatrix p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, meanCurvMatrix_apply, meanCurvMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

private theorem norm_sq_eq_coords (p : ℝ²) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem one_add_coords_eq_one_add_norm_sq (p : ℝ²) :
    1 + p 0 ^ 2 + p 1 ^ 2 = 1 + ‖p‖ ^ 2 := by
  rw [norm_sq_eq_coords]; ring

/-- Every entry `p ↦ meanCurvMatrix p i j` is `C^∞` smooth on `ℝ²`. -/
theorem contDiff_meanCurvMatrix_entry (i j : Fin 2) :
    ContDiff ℝ ∞ fun p : ℝ² ↦ meanCurvMatrix p i j := by
  have hcoord : ∀ k : Fin 2, ContDiff ℝ ∞ fun p : ℝ² ↦ p k := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hrad : ContDiff ℝ ∞ fun p : ℝ² ↦ 1 + p 0 ^ 2 + p 1 ^ 2 :=
    (contDiff_const.add ((hcoord 0).pow 2)).add ((hcoord 1).pow 2)
  have hsqrt : ContDiff ℝ ∞ fun p : ℝ² ↦ Real.sqrt (1 + p 0 ^ 2 + p 1 ^ 2) :=
    hrad.sqrt fun p ↦ by positivity
  have hnum : ContDiff ℝ ∞ fun p : ℝ² ↦
      (if i = j then 1 + p 0 ^ 2 + p 1 ^ 2 else 0) - p i * p j := by
    split_ifs
    · exact hrad.sub ((hcoord i).mul (hcoord j))
    · exact contDiff_const.sub ((hcoord i).mul (hcoord j))
  exact hnum.div (hsqrt.pow 3) fun p ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'

/-- The matrix-valued map `p ↦ meanCurvMatrix p` is continuous on `ℝ²`. -/
theorem continuous_meanCurvMatrix : Continuous meanCurvMatrix :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ (contDiff_meanCurvMatrix_entry i j).continuous

/-- Uniform ellipticity lower bound for `meanCurvMatrix p`:
`(1 / √(1 + ‖p‖²)³) ‖ξ‖² ≤ ξᵀ (meanCurvMatrix p) ξ` for all `p, ξ ∈ ℝ²`. -/
theorem meanCurvMatrix_quadForm_ge (p ξ : ℝ²) :
    (1 / Real.sqrt (1 + ‖p‖ ^ 2) ^ 3) * ‖ξ‖ ^ 2 ≤ (meanCurvMatrix p).toQuadraticForm' ξ := by
  have hqf : (meanCurvMatrix p).toQuadraticForm' ξ =
      ξ 0 * (meanCurvMatrix p 0 0 * ξ 0 + meanCurvMatrix p 0 1 * ξ 1) +
        ξ 1 * (meanCurvMatrix p 1 0 * ξ 0 + meanCurvMatrix p 1 1 * ξ 1) := by
    rw [Matrix.toQuadraticForm'_apply, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hqf, meanCurvMatrix_zero_zero, meanCurvMatrix_zero_one, meanCurvMatrix_one_zero,
    meanCurvMatrix_one_one, one_add_coords_eq_one_add_norm_sq, norm_sq_eq_coords ξ]
  have hden : 0 < Real.sqrt (1 + ‖p‖ ^ 2) ^ 3 := pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
  have hsq : 0 ≤ (p 1 * ξ 0 - p 0 * ξ 1) ^ 2 := sq_nonneg _
  have hrhs :
      ξ 0 * ((1 + p 1 ^ 2) / Real.sqrt (1 + ‖p‖ ^ 2) ^ 3 * ξ 0 +
          -(p 0 * p 1) / Real.sqrt (1 + ‖p‖ ^ 2) ^ 3 * ξ 1) +
        ξ 1 * (-(p 0 * p 1) / Real.sqrt (1 + ‖p‖ ^ 2) ^ 3 * ξ 0 +
          (1 + p 0 ^ 2) / Real.sqrt (1 + ‖p‖ ^ 2) ^ 3 * ξ 1) =
      (ξ 0 ^ 2 + ξ 1 ^ 2 + (p 1 * ξ 0 - p 0 * ξ 1) ^ 2) / Real.sqrt (1 + ‖p‖ ^ 2) ^ 3 := by
    ring
  rw [hrhs, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hden.le

/-- Global upper bound `tr (meanCurvMatrix p) ≤ 2` for every slope vector `p ∈ ℝ²`. -/
theorem meanCurvMatrix_trace_le (p : ℝ²) : (meanCurvMatrix p).trace ≤ 2 := by
  have htr : (meanCurvMatrix p).trace = meanCurvMatrix p 0 0 + meanCurvMatrix p 1 1 := by
    rw [Matrix.trace, Fin.sum_univ_two]; rfl
  rw [htr, meanCurvMatrix_zero_zero, meanCurvMatrix_one_one]
  set r : ℝ := 1 + p 0 ^ 2 + p 1 ^ 2
  have hr1 : 1 ≤ r := by dsimp only [r]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hsqrt1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr1
  have hsqrt_pos : 0 < Real.sqrt r := zero_lt_one.trans_le hsqrt1
  have hsum : (1 + p 1 ^ 2) / Real.sqrt r ^ 3 + (1 + p 0 ^ 2) / Real.sqrt r ^ 3 =
      (1 + r) / Real.sqrt r ^ 3 := by
    dsimp only [r]; ring
  rw [hsum, div_le_iff₀ (pow_pos hsqrt_pos 3)]
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by linarith)
  have hcube : Real.sqrt r ^ 3 = r * Real.sqrt r := by rw [pow_succ, hsq]
  rw [hcube]
  nlinarith

/-- The planar mean-curvature divergence operator
`H(u)(x) = minimalGraphOp u x / √(1 + graphGradSq u x)³`. -/
def meanCurvDivOp (u : ℝ² → ℝ) (x : ℝ²) : ℝ :=
  MinimalSurface.minimalGraphOp u x / Real.sqrt (1 + MinimalSurface.graphGradSq u x) ^ 3

/-- Unfolding identity for `EllipticPDE.meanCurvDivOp`. -/
theorem meanCurvDivOp_def (u : ℝ² → ℝ) (x : ℝ²) :
    meanCurvDivOp u x =
      MinimalSurface.minimalGraphOp u x / Real.sqrt (1 + MinimalSurface.graphGradSq u x) ^ 3 :=
  by rfl

/-- `meanCurvDivOp u x` coincides with `TauCeti.graphMeanCurvature u x` at every `C²` point. -/
theorem meanCurvDivOp_eq_graphMeanCurvature {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    meanCurvDivOp u x = TauCeti.graphMeanCurvature u x := by
  rw [meanCurvDivOp_def, MinimalSurface.graphMeanCurvature_eq_minimalGraphOp_div hu,
    TauCeti.graphAreaElement_apply, MinimalSurface.graphGradSq_eq_norm_sq_gradient]

/-- Non-divergence matrix expansion of `meanCurvDivOp`: at any `C²` point `x`,
`∑ i, ∑ j, meanCurvMatrix (∇ u x) i j * D²u(x)(e_i, e_j) = meanCurvDivOp u x`. -/
theorem sum_meanCurvMatrix_mul_fderiv_fderiv {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      meanCurvMatrix (∇ u x) i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
    meanCurvDivOp u x := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
    meanCurvMatrix_zero_zero, meanCurvMatrix_zero_one, meanCurvMatrix_one_zero,
    meanCurvMatrix_one_one, ← MinimalSurface.partialXX_eq_fderiv_fderiv hu,
    ← MinimalSurface.partialXY_eq_fderiv_fderiv hu,
    ← MinimalSurface.partialXY_eq_fderiv_fderiv_swap hu,
    ← MinimalSurface.partialYY_eq_fderiv_fderiv hu,
    ← MinimalSurface.partialX_eq_gradient, ← MinimalSurface.partialY_eq_gradient,
    meanCurvDivOp_def, MinimalSurface.minimalGraphOp_def, MinimalSurface.graphGradSq_def]
  have hrad : 1 + MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2 =
      1 + (MinimalSurface.partialX u x ^ 2 + MinimalSurface.partialY u x ^ 2) := by ring
  rw [hrad]
  ring

/-- **Divergence-form identity for `meanCurvDivOp`**: at any `C²` point `x`, letting
`V(y) = (1 / √(1 + ‖∇ u y‖²)) • ∇ u y`, we have `∂_x (V₀)(x) + ∂_y (V₁)(x) = meanCurvDivOp u x`. -/
theorem div_grad_div_sqrt_eq_meanCurvDivOp {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x) :
    let V : ℝ² → ℝ² := fun y ↦ (1 / Real.sqrt (1 + ‖∇ u y‖ ^ 2)) • ∇ u y
    MinimalSurface.partialX (fun y ↦ V y 0) x + MinimalSurface.partialY (fun y ↦ V y 1) x =
      meanCurvDivOp u x := by
  intro V
  rw [meanCurvDivOp_eq_graphMeanCurvature hu,
    TauCeti.graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hu, Fin.sum_univ_two,
    MinimalSurface.partialX_def, MinimalSurface.partialY_def]
  have h0 : (fun y : ℝ² ↦ V y 0) = fun y ↦ (∇ u y) 0 / TauCeti.graphAreaElement u y := by
    ext y; simp only [V, PiLp.smul_apply, smul_eq_mul, TauCeti.graphAreaElement_apply]; ring
  have h1 : (fun y : ℝ² ↦ V y 1) = fun y ↦ (∇ u y) 1 / TauCeti.graphAreaElement u y := by
    ext y; simp only [V, PiLp.smul_apply, smul_eq_mul, TauCeti.graphAreaElement_apply]; ring
  rw [h0, h1]

/-! ### 2. Critical-point and local-extremum tests -/

/-- At a critical point `∇ u x = 0`, `meanCurvDivOp u x` reduces to the Laplacian
`partialXX u x + partialYY u x`. -/
theorem meanCurvDivOp_eq_laplacian_of_gradient_eq_zero {u : ℝ² → ℝ} {x : ℝ²}
    (hgrad : ∇ u x = 0) :
    meanCurvDivOp u x = MinimalSurface.partialXX u x + MinimalSurface.partialYY u x := by
  have hpx : MinimalSurface.partialX u x = 0 := by
    rw [MinimalSurface.partialX_eq_gradient, hgrad]; rfl
  have hpy : MinimalSurface.partialY u x = 0 := by
    rw [MinimalSurface.partialY_eq_gradient, hgrad]; rfl
  rw [meanCurvDivOp_def, MinimalSurface.minimalGraphOp_def, MinimalSurface.graphGradSq_def,
    hpx, hpy]
  simp

/-- At a `C²` local maximum `x` of `u`, the gradient vanishes, `meanCurvDivOp u x` reduces to the
Laplacian `partialXX u x + partialYY u x`, and `meanCurvDivOp u x ≤ 0`. -/
theorem isLocalMax_meanCurvDivOp_nonpos {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hmax : IsLocalMax u x) :
    ∇ u x = 0 ∧
      meanCurvDivOp u x = MinimalSurface.partialXX u x + MinimalSurface.partialYY u x ∧
      meanCurvDivOp u x ≤ 0 := by
  have hgrad : ∇ u x = 0 := by
    rw [MinimalSurface.gradient_eq_partials, MinimalSurface.isLocalMax_partialX_eq_zero hmax,
      MinimalSurface.isLocalMax_partialY_eq_zero hmax]
    ext i; fin_cases i <;> rfl
  have hlap := meanCurvDivOp_eq_laplacian_of_gradient_eq_zero hgrad
  exact ⟨hgrad, hlap, hlap.le.trans (MinimalSurface.isLocalMax_hessian_trace_nonpos hu hmax)⟩

/-- At a `C²` local minimum `x` of `u`, the gradient vanishes, `meanCurvDivOp u x` reduces to the
Laplacian `partialXX u x + partialYY u x`, and `0 ≤ meanCurvDivOp u x`. -/
theorem isLocalMin_meanCurvDivOp_nonneg {u : ℝ² → ℝ} {x : ℝ²} (hu : ContDiffAt ℝ 2 u x)
    (hmin : IsLocalMin u x) :
    ∇ u x = 0 ∧
      meanCurvDivOp u x = MinimalSurface.partialXX u x + MinimalSurface.partialYY u x ∧
      0 ≤ meanCurvDivOp u x := by
  have hgrad : ∇ u x = 0 := by
    rw [MinimalSurface.gradient_eq_partials, MinimalSurface.isLocalMin_partialX_eq_zero hmin,
      MinimalSurface.isLocalMin_partialY_eq_zero hmin]
    ext i; fin_cases i <;> rfl
  have hlap := meanCurvDivOp_eq_laplacian_of_gradient_eq_zero hgrad
  exact ⟨hgrad, hlap, (MinimalSurface.isLocalMin_hessian_trace_nonneg hu hmin).trans hlap.ge⟩

end MatrixAndOperator

/-! ### 3. Quasilinear strong comparison and tangency principle -/

section QuasilinearComparison

private theorem continuousAt_gradient_of_contDiffAt {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) : ContinuousAt (∇ u) x := by
  have hf : ContinuousAt (fderiv ℝ u) x := hu.continuousAt_fderiv (by norm_num)
  have hcoord : ∀ i : Fin 2, ContinuousAt (fun y : ℝ² ↦ (∇ u y) i) x := fun i ↦ by
    have heq : (fun y : ℝ² ↦ (∇ u y) i) =
        fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) :=
      funext fun y ↦ TauCeti.gradient_euclidean_apply u y i
    rw [heq]
    exact hf.clm_apply continuousAt_const
  have hlin : (∇ u) = fun y ↦
      (∇ u y) 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (∇ u y) 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext y i; fin_cases i <;> simp
  rw [hlin]
  exact ((hcoord 0).smul continuousAt_const).add ((hcoord 1).smul continuousAt_const)

private theorem continuousAt_sndFDeriv_coord_of_contDiffAt {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    ContinuousAt
      (fun y : ℝ² ↦ fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ u)) x := h1.continuousAt_fderiv (by norm_num)
  exact (h2.clm_apply continuousAt_const).clm_apply continuousAt_const

private theorem eventually_bound_meanCurvMatrix_diff {u v : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (i j : Fin 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 x,
      |meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j| ≤ C * ‖∇ u z - ∇ v z‖ := by
  have hgu : ContinuousAt (∇ u) x := continuousAt_gradient_of_contDiffAt hu
  have hgv : ContinuousAt (∇ v) x := continuousAt_gradient_of_contDiffAt hv
  have hcd : ContDiff ℝ 1 (fun p : ℝ² ↦ meanCurvMatrix p i j) :=
    (contDiff_meanCurvMatrix_entry i j).of_le (by simp)
  let R : ℝ := max ‖∇ u x‖ ‖∇ v x‖ + 1
  obtain ⟨K, hlip⟩ := hcd.contDiffOn.exists_lipschitzOnWith (s := Metric.closedBall (0 : ℝ²) R)
    one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
  have hu_ev : ∀ᶠ z in 𝓝 x, ∇ u z ∈ Metric.closedBall (0 : ℝ²) R := by
    have hball : Metric.ball (0 : ℝ²) R ∈ 𝓝 (∇ u x) :=
      Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [R]; linarith [le_max_left ‖∇ u x‖ ‖∇ v x‖])
    exact Filter.Eventually.mono (hgu.preimage_mem_nhds hball) fun _ hz ↦
      Metric.ball_subset_closedBall hz
  have hv_ev : ∀ᶠ z in 𝓝 x, ∇ v z ∈ Metric.closedBall (0 : ℝ²) R := by
    have hball : Metric.ball (0 : ℝ²) R ∈ 𝓝 (∇ v x) :=
      Metric.isOpen_ball.mem_nhds (by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [R]; linarith [le_max_right ‖∇ u x‖ ‖∇ v x‖])
    exact Filter.Eventually.mono (hgv.preimage_mem_nhds hball) fun _ hz ↦
      Metric.ball_subset_closedBall hz
  refine ⟨K, K.coe_nonneg, ?_⟩
  filter_upwards [hu_ev, hv_ev] with z huz hvz
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    hlip.dist_le_mul (∇ u z) huz (∇ v z) hvz

private theorem gradient_sub_eq {u v : ℝ² → ℝ} {z : ℝ²}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    ∇ (u - v) z = ∇ u z - ∇ v z := by
  ext i
  rw [PiLp.sub_apply, TauCeti.gradient_euclidean_apply, TauCeti.gradient_euclidean_apply,
    TauCeti.gradient_euclidean_apply]
  change fderiv ℝ (fun y ↦ u y - v y) z (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_sub hu hv, sub_apply]

private theorem meanCurvMatrix_locally_elliptic {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) :
    ∃ lam > 0, ∀ᶠ z in 𝓝 x, ∀ ξ : ℝ²,
      lam * ‖ξ‖ ^ 2 ≤ (meanCurvMatrix (∇ u z)).toQuadraticForm' ξ := by
  have hgu : ContinuousAt (∇ u) x := continuousAt_gradient_of_contDiffAt hu
  let M : ℝ := ‖∇ u x‖ + 1
  have hM_pos : 0 < Real.sqrt (1 + M ^ 2) ^ 3 := pow_pos (Real.sqrt_pos.mpr (by positivity)) 3
  refine ⟨1 / Real.sqrt (1 + M ^ 2) ^ 3, by positivity, ?_⟩
  have hball : Metric.ball (0 : ℝ²) M ∈ 𝓝 (∇ u x) :=
    Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right]; dsimp only [M]; linarith)
  filter_upwards [hgu.preimage_mem_nhds hball] with z hz ξ
  have hnorm_le : ‖∇ u z‖ ≤ M := by
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hz; exact hz.le
  have hsq_le : 1 + ‖∇ u z‖ ^ 2 ≤ 1 + M ^ 2 := by nlinarith [norm_nonneg (∇ u z)]
  have hpow_le : Real.sqrt (1 + ‖∇ u z‖ ^ 2) ^ 3 ≤ Real.sqrt (1 + M ^ 2) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hsq_le) 3
  have hcoef_le : 1 / Real.sqrt (1 + M ^ 2) ^ 3 ≤ 1 / Real.sqrt (1 + ‖∇ u z‖ ^ 2) ^ 3 :=
    one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3) hpow_le
  exact (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)).trans
    (meanCurvMatrix_quadForm_ge (∇ u z) ξ)

private theorem eventually_bound_sndFDeriv_coord {v : ℝ² → ℝ} {x : ℝ²}
    (hv : ContDiffAt ℝ 2 v x) (i j : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ z in 𝓝 x,
      |fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ B := by
  have hc := continuousAt_sndFDeriv_coord_of_contDiffAt hv i j
  let B : ℝ :=
    |fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| + 1
  refine ⟨B, by positivity, ?_⟩
  have hnbhd : Metric.ball
      (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) 1 ∈
      𝓝 (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
    Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [hc.preimage_mem_nhds hnbhd] with z hz
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
  have htri := abs_sub_abs_le_abs_sub
    (fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  dsimp only [B]; linarith

private theorem drift_isBoundedUnder {U : Set ℝ²} {u v : ℝ² → ℝ} {f : ℝ² → ℝ → ℝ² → ℝ} {x : ℝ²}
    (hU : IsOpen U) (hx : x ∈ U)
    (hucd : ∀ y ∈ U, ContDiffAt ℝ 2 u y) (hvcd : ∀ y ∈ U, ContDiffAt ℝ 2 v y)
    (hflip : ∃ L₂ : ℝ, ∀ᶠ z in 𝓝 x,
      |f z (u z) (∇ u z) - f z (u z) (∇ v z)| ≤ L₂ * ‖∇ u z - ∇ v z‖) :
    let r : ℝ² → ℝ := fun z ↦
      (∑ i : Fin 2, ∑ j : Fin 2,
        (meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j) *
          fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
      (f z (u z) (∇ u z) - f z (u z) (∇ v z))
    let w : ℝ² → ℝ := u - v
    let b : ℝ² → ℝ² := fun z ↦ if ∇ w z = 0 then 0 else (r z / ‖∇ w z‖ ^ 2) • ∇ w z
    (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖ := by
  intro r w b
  obtain ⟨L₂, hfl2⟩ := hflip
  choose CA hCA_nonneg hCA using fun i j ↦
    eventually_bound_meanCurvMatrix_diff (hucd x hx) (hvcd x hx) i j
  choose BH hBH_nonneg hBH using fun i j ↦
    eventually_bound_sndFDeriv_coord (hvcd x hx) i j
  let β : ℝ := (∑ i : Fin 2, ∑ j : Fin 2, CA i j * BH i j) + max L₂ 0
  have hβ_nonneg : 0 ≤ β := add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hCA_nonneg i j) (hBH_nonneg i j)) (le_max_right _ _)
  refine isBoundedUnder_of_eventually_le (a := β) ?_
  have hCA_all : ∀ᶠ z in 𝓝 x, ∀ i j : Fin 2,
      |meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j| ≤ CA i j * ‖∇ u z - ∇ v z‖ :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hCA i j
  have hBH_all : ∀ᶠ z in 𝓝 x, ∀ i j : Fin 2,
      |fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        BH i j :=
    eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ hBH i j
  filter_upwards [hU.mem_nhds hx, hfl2, hCA_all, hBH_all] with z hzU hfl hca hbh
  have hgw : ∇ w z = ∇ u z - ∇ v z :=
    gradient_sub_eq ((hucd z hzU).differentiableAt (by norm_num))
      ((hvcd z hzU).differentiableAt (by norm_num))
  dsimp only [b]
  split_ifs with h0
  · simpa using hβ_nonneg
  · have hnorm_pos : 0 < ‖∇ w z‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hnorm_pos)]
    let H (i j : Fin 2) : ℝ :=
      fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have hsum_le :
        |∑ i : Fin 2, ∑ j : Fin 2,
          (meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j) * H i j| ≤
        (∑ i : Fin 2, ∑ j : Fin 2, CA i j * BH i j) * ‖∇ w z‖ := by
      calc
        _ ≤ ∑ i : Fin 2, |∑ j : Fin 2,
              (meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j) * H i j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
              |(meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j) * H i j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, (CA i j * BH i j) * ‖∇ w z‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, hgw]
          calc
            |meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j| * |H i j| ≤
              (CA i j * ‖∇ u z - ∇ v z‖) * BH i j :=
                mul_le_mul (hca i j) (hbh i j) (abs_nonneg _)
                  (mul_nonneg (hCA_nonneg i j) (norm_nonneg _))
            _ = (CA i j * BH i j) * ‖∇ u z - ∇ v z‖ := by ring
        _ = (∑ i : Fin 2, ∑ j : Fin 2, CA i j * BH i j) * ‖∇ w z‖ := by
          simp_rw [← Finset.sum_mul]
    have hf_le : |f z (u z) (∇ u z) - f z (u z) (∇ v z)| ≤ max L₂ 0 * ‖∇ w z‖ := by
      rw [hgw]
      exact hfl.trans (mul_le_mul_of_nonneg_right (le_max_left L₂ 0) (norm_nonneg _))
    have hhr : |r z| ≤ β * ‖∇ w z‖ :=
      (abs_sub _ _).trans ((add_le_add hsum_le hf_le).trans_eq (by dsimp only [β]; ring))
    calc |r z| / ‖∇ w z‖ ^ 2 * ‖∇ w z‖
        = |r z| / ‖∇ w z‖ := by field_simp [hnorm_pos.ne']
      _ ≤ β := (div_le_iff₀ hnorm_pos).mpr hhr

/-- **Quasilinear Mean-Curvature Strong Comparison / Tangency Principle**:
let `U ⊆ ℝ²` be a preconnected open set containing `p`, and let `u, v : ℝ² → ℝ` be `C²` on `U`.
Suppose `f : ℝ² → ℝ → ℝ² → ℝ` satisfies the local Lipschitz-type comparison bounds along `(u, v)`
near every `x ∈ U`, and on `U` we have
`meanCurvDivOp v x - f x (v x) (∇ v x) ≤ meanCurvDivOp u x - f x (u x) (∇ u x)`
together with `u ≤ v` on `U` and `u p = v p`. Then `u = v` on all of `U`. -/
theorem eqOn_of_meanCurvDivOp_le_of_le_of_eq
    {U : Set ℝ²} {p : ℝ²} {u v : ℝ² → ℝ} {f : ℝ² → ℝ → ℝ² → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hf_lip : ∀ x ∈ U, ∃ L₁ L₂ : ℝ, ∀ᶠ z in 𝓝 x,
      |f z (u z) (∇ u z) - f z (u z) (∇ v z)| ≤ L₂ * ‖∇ u z - ∇ v z‖ ∧
      |f z (u z) (∇ v z) - f z (v z) (∇ v z)| ≤ L₁ * |u z - v z|)
    (hcomp : ∀ x ∈ U,
      meanCurvDivOp v x - f x (v x) (∇ v x) ≤ meanCurvDivOp u x - f x (u x) (∇ u x))
    (hle : ∀ x ∈ U, u x ≤ v x) (heq : u p = v p) :
    EqOn u v U := by
  let a : ℝ² → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦ meanCurvMatrix (∇ u z)
  let r : ℝ² → ℝ := fun z ↦
    (∑ i : Fin 2, ∑ j : Fin 2,
      (meanCurvMatrix (∇ u z) i j - meanCurvMatrix (∇ v z) i j) *
        fderiv ℝ (fderiv ℝ v) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
    (f z (u z) (∇ u z) - f z (u z) (∇ v z))
  let w : ℝ² → ℝ := u - v
  let b : ℝ² → ℝ² := fun z ↦ if ∇ w z = 0 then 0 else (r z / ‖∇ w z‖ ^ 2) • ∇ w z
  let c : ℝ² → ℝ := fun z ↦
    if u z = v z then 0 else (f z (u z) (∇ v z) - f z (v z) (∇ v z)) / (u z - v z)
  have ha : ∀ x ∈ U, ∃ lam > 0, ∀ᶠ z in 𝓝 x,
      ∀ ξ : ℝ², lam * ‖ξ‖ ^ 2 ≤ (a z).toQuadraticForm' ξ :=
    fun x hx ↦ meanCurvMatrix_locally_elliptic (hucd x hx)
  have htr : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ (a z).trace := fun x _ ↦
    isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun z ↦ meanCurvMatrix_trace_le _)
  have hb : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) fun z ↦ ‖b z‖ := fun x hx ↦ by
    obtain ⟨_, L₂, hflip⟩ := hf_lip x hx
    exact drift_isBoundedUnder hU hx hucd hvcd ⟨L₂, hflip.mono fun _ h ↦ h.1⟩
  have hcbdd : ∀ x ∈ U, (𝓝 x).IsBoundedUnder (· ≤ ·) c := fun x hx ↦ by
    obtain ⟨L₁, _, hflip⟩ := hf_lip x hx
    refine isBoundedUnder_of_eventually_le (a := max L₁ 0) ?_
    filter_upwards [hflip] with z hfl
    dsimp only [c]
    split_ifs with h0
    · exact le_max_right _ _
    · have hsub_ne : u z - v z ≠ 0 := sub_ne_zero.mpr h0
      have habs : |(f z (u z) (∇ v z) - f z (v z) (∇ v z)) / (u z - v z)| ≤ max L₁ 0 := by
        rw [abs_div, div_le_iff₀ (abs_pos.mpr hsub_ne)]
        exact hfl.2.trans (mul_le_mul_of_nonneg_right (le_max_left L₁ 0) (abs_nonneg _))
      exact (le_abs_self _).trans habs
  have hL : ∀ x ∈ U,
      ∑ i : Fin 2, ∑ j : Fin 2,
        a x i j * fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ v x (b x) - c x * v x ≤
      ∑ i : Fin 2, ∑ j : Fin 2,
        a x i j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) - c x * u x := by
    intro x hx
    have hdu : DifferentiableAt ℝ u x := (hucd x hx).differentiableAt (by norm_num)
    have hdv : DifferentiableAt ℝ v x := (hvcd x hx).differentiableAt (by norm_num)
    have hgw : ∇ w x = ∇ u x - ∇ v x := gradient_sub_eq hdu hdv
    have hdrift : fderiv ℝ u x (b x) - fderiv ℝ v x (b x) = r x := by
      have hfd : fderiv ℝ u x (b x) - fderiv ℝ v x (b x) = fderiv ℝ w x (b x) := by
        change fderiv ℝ u x (b x) - fderiv ℝ v x (b x) = fderiv ℝ (fun y ↦ u y - v y) x (b x)
        rw [fderiv_fun_sub hdu hdv, sub_apply]
      rw [hfd, ← inner_gradient_left]
      dsimp only [b]
      split_ifs with h0
      · rw [inner_zero_right]
        have hgeq : ∇ u x = ∇ v x := sub_eq_zero.mp (hgw.symm.trans h0)
        simp [r, hgeq]
      · rw [inner_smul_right, real_inner_self_eq_norm_sq]
        have hne : ‖∇ w x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
        field_simp [hne]
    have hzero : c x * (u x - v x) = f x (u x) (∇ v x) - f x (v x) (∇ v x) := by
      dsimp only [c]
      split_ifs with h0
      · simp [h0]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr h0)
    have hAu := sum_meanCurvMatrix_mul_fderiv_fderiv (hucd x hx)
    have hAv := sum_meanCurvMatrix_mul_fderiv_fderiv (hvcd x hx)
    have hsplit :
        (∑ i : Fin 2, ∑ j : Fin 2,
          (meanCurvMatrix (∇ u x) i j - meanCurvMatrix (∇ v x) i j) *
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        (∑ i : Fin 2, ∑ j : Fin 2,
          a x i j *
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        meanCurvDivOp v x := by
      rw [← hAv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [a]; ring
    have hcomp_x := hcomp x hx
    dsimp only [r] at hdrift
    rw [hsplit] at hdrift
    linarith [hAu]
  exact TauCeti.PDE.eqOn_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le_of_le_of_eq
    hU hp hUconn hucd hvcd ha htr hb hcbdd hL hle heq

/-- Symmetric form of `eqOn_of_meanCurvDivOp_le_of_le_of_eq` when `v ≤ u` on `U` and
`meanCurvDivOp u - f(x, u, ∇u) ≤ meanCurvDivOp v - f(x, v, ∇v)`. -/
theorem eqOn_of_meanCurvDivOp_le_of_ge_of_eq
    {U : Set ℝ²} {p : ℝ²} {u v : ℝ² → ℝ} {f : ℝ² → ℝ → ℝ² → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hf_lip : ∀ x ∈ U, ∃ L₁ L₂ : ℝ, ∀ᶠ z in 𝓝 x,
      |f z (v z) (∇ v z) - f z (v z) (∇ u z)| ≤ L₂ * ‖∇ v z - ∇ u z‖ ∧
      |f z (v z) (∇ u z) - f z (u z) (∇ u z)| ≤ L₁ * |v z - u z|)
    (hcomp : ∀ x ∈ U,
      meanCurvDivOp u x - f x (u x) (∇ u x) ≤ meanCurvDivOp v x - f x (v x) (∇ v x))
    (hge : ∀ x ∈ U, v x ≤ u x) (heq : u p = v p) :
    EqOn u v U :=
  (eqOn_of_meanCurvDivOp_le_of_le_of_eq hU hp hUconn hvcd hucd hf_lip hcomp hge heq.symm).symm

/-! ### 4. Prescribed-height and local tangency corollaries -/

private theorem inv_sqrt_one_add_norm_sq_lipschitz (p q : ℝ²) :
    |1 / Real.sqrt (1 + ‖p‖ ^ 2) - 1 / Real.sqrt (1 + ‖q‖ ^ 2)| ≤ ‖p - q‖ := by
  set a : ℝ := Real.sqrt (1 + ‖p‖ ^ 2)
  set b : ℝ := Real.sqrt (1 + ‖q‖ ^ 2)
  have ha1 : 1 ≤ a := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖p‖])
  have hb1 : 1 ≤ b := Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖q‖])
  have ha : 0 < a := zero_lt_one.trans_le ha1
  have hb : 0 < b := zero_lt_one.trans_le hb1
  rw [one_div, one_div]
  have h1 : |a⁻¹ - b⁻¹| = |b - a| / (a * b) := by
    rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [ha.ne', hb.ne'],
      abs_div, abs_of_pos (mul_pos ha hb)]
  have h2 : |b - a| = |‖q‖ ^ 2 - ‖p‖ ^ 2| / (a + b) := by
    have hdiff : (b - a) * (a + b) = ‖q‖ ^ 2 - ‖p‖ ^ 2 := by
      have ha2 : a ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = 1 + ‖q‖ ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith
    have hsum_pos : 0 < a + b := add_pos ha hb
    rw [show b - a = (‖q‖ ^ 2 - ‖p‖ ^ 2) / (a + b) by rw [← hdiff]; field_simp [hsum_pos.ne'],
      abs_div, abs_of_pos hsum_pos]
  have h3 : |‖q‖ ^ 2 - ‖p‖ ^ 2| = |‖q‖ - ‖p‖| * (‖q‖ + ‖p‖) := by
    rw [show ‖q‖ ^ 2 - ‖p‖ ^ 2 = (‖q‖ - ‖p‖) * (‖q‖ + ‖p‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h4 : ‖q‖ + ‖p‖ ≤ a + b := by
    have hp_le : ‖p‖ ≤ a := by
      rw [← Real.sqrt_sq (norm_nonneg p)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hq_le : ‖q‖ ≤ b := by
      rw [← Real.sqrt_sq (norm_nonneg q)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have h5 : |‖q‖ - ‖p‖| ≤ ‖p - q‖ := by
    rw [abs_sub_comm]; exact abs_norm_sub_norm_le p q
  rw [h1, h2, h3]
  have hnum : |‖q‖ - ‖p‖| * (‖q‖ + ‖p‖) / (a + b) ≤ |‖q‖ - ‖p‖| := by
    rw [div_le_iff₀ (add_pos ha hb)]
    exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
  have hab : 1 ≤ a * b := one_mul (1 : ℝ) ▸ mul_le_mul ha1 hb1 zero_le_one ha.le
  calc |‖q‖ - ‖p‖| * (‖q‖ + ‖p‖) / (a + b) / (a * b)
      ≤ |‖q‖ - ‖p‖| / (a * b) := div_le_div_of_nonneg_right hnum (mul_pos ha hb).le
    _ ≤ |‖q‖ - ‖p‖| := div_le_self (abs_nonneg _) hab
    _ ≤ ‖p - q‖ := h5

private theorem hf_lip_of_div_sqrt {U : Set ℝ²} {I : Set ℝ} {ψ : ℝ → ℝ} {u v : ℝ² → ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hψ : LocallyLipschitzOn I ψ)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hmem : ∀ x ∈ U, u x ∈ I ∧ v x ∈ I) :
    ∀ x ∈ U, ∃ L₁ L₂ : ℝ, ∀ᶠ z in 𝓝 x,
      |ψ (u z) / Real.sqrt (1 + ‖∇ u z‖ ^ 2) - ψ (u z) / Real.sqrt (1 + ‖∇ v z‖ ^ 2)| ≤
        L₂ * ‖∇ u z - ∇ v z‖ ∧
      |ψ (u z) / Real.sqrt (1 + ‖∇ v z‖ ^ 2) - ψ (v z) / Real.sqrt (1 + ‖∇ v z‖ ^ 2)| ≤
        L₁ * |u z - v z| := by
  intro x hx
  have hcu : ContinuousAt u x := (hucd x hx).continuousAt
  have hcv : ContinuousAt v x := (hvcd x hx).continuousAt
  have hψ_cont_u : ContinuousAt ψ (u x) :=
    (hψ.continuousOn.continuousAt (hI.mem_nhds (hmem x hx).1))
  -- Bound `|ψ (u z)|` near `x`.
  let L₂ : ℝ := |ψ (u x)| + 1
  have hL₂_ev : ∀ᶠ z in 𝓝 x, |ψ (u z)| ≤ L₂ := by
    have hnbhd : Metric.ball (ψ (u x)) 1 ∈ 𝓝 (ψ (u x)) := Metric.ball_mem_nhds _ zero_lt_one
    filter_upwards [(hψ_cont_u.comp hcu).preimage_mem_nhds hnbhd] with z hz
    rw [Set.mem_preimage, Function.comp_apply, Metric.mem_ball, Real.dist_eq] at hz
    have htri := abs_sub_abs_le_abs_sub (ψ (u z)) (ψ (u x))
    dsimp only [L₂]; linarith
  -- Local Lipschitz bound for `ψ` along `(u z, v z)` near `x`.
  have hψ_lip_uv : ∃ L₁ : ℝ, ∀ᶠ z in 𝓝 x, |ψ (u z) - ψ (v z)| ≤ L₁ * |u z - v z| := by
    by_cases heqv : u x = v x
    · obtain ⟨K, t, ht, hlip⟩ := hψ (hmem x hx).1
      have ht_nhds : t ∈ 𝓝 (u x) := nhdsWithin_eq_nhds.mpr (hI.mem_nhds (hmem x hx).1) ▸ ht
      refine ⟨K, ?_⟩
      filter_upwards [hcu.preimage_mem_nhds ht_nhds,
        hcv.preimage_mem_nhds (heqv ▸ ht_nhds)] with z huz hvz
      simpa only [Real.dist_eq] using hlip.dist_le_mul (u z) huz (v z) hvz
    · have hψ_cont_v : ContinuousAt ψ (v x) :=
        hψ.continuousOn.continuousAt (hI.mem_nhds (hmem x hx).2)
      let δ : ℝ := |u x - v x| / 2
      have hδ : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr heqv))
      let M : ℝ := |ψ (u x) - ψ (v x)| + 1
      refine ⟨M / δ, ?_⟩
      have hdiff_cont : ContinuousAt (fun z ↦ u z - v z) x := hcu.sub hcv
      have hψdiff_cont : ContinuousAt (fun z ↦ ψ (u z) - ψ (v z)) x :=
        (hψ_cont_u.comp hcu).sub (hψ_cont_v.comp hcv)
      filter_upwards [hdiff_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ hδ),
        hψdiff_cont.preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)] with z hz1 hz2
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hz1 hz2
      have hlow : δ ≤ |u z - v z| := by
        have htri := abs_sub_abs_le_abs_sub (u x - v x) (u z - v z)
        rw [abs_sub_comm] at hz1
        dsimp only [δ] at htri hz1 ⊢; linarith
      have hup : |ψ (u z) - ψ (v z)| ≤ M := by
        have htri := abs_sub_abs_le_abs_sub (ψ (u z) - ψ (v z)) (ψ (u x) - ψ (v x))
        dsimp only [M]; linarith
      calc |ψ (u z) - ψ (v z)|
          ≤ M := hup
        _ = (M / δ) * δ := by field_simp [hδ.ne']
        _ ≤ (M / δ) * |u z - v z| := mul_le_mul_of_nonneg_left hlow (by positivity)
  obtain ⟨L₁, hL₁_ev⟩ := hψ_lip_uv
  refine ⟨max L₁ 0, L₂, ?_⟩
  filter_upwards [hU.mem_nhds hx, hL₂_ev, hL₁_ev] with z _ hL₂ hL₁
  constructor
  · calc |ψ (u z) / Real.sqrt (1 + ‖∇ u z‖ ^ 2) - ψ (u z) / Real.sqrt (1 + ‖∇ v z‖ ^ 2)|
        = |ψ (u z)| * |1 / Real.sqrt (1 + ‖∇ u z‖ ^ 2) - 1 / Real.sqrt (1 + ‖∇ v z‖ ^ 2)| := by
          rw [← abs_mul]; congr 1; ring
      _ ≤ L₂ * ‖∇ u z - ∇ v z‖ :=
          mul_le_mul hL₂ (inv_sqrt_one_add_norm_sq_lipschitz (∇ u z) (∇ v z))
            (abs_nonneg _) (by positivity)
  · have hsqrt1 : 1 ≤ Real.sqrt (1 + ‖∇ v z‖ ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖∇ v z‖])
    calc |ψ (u z) / Real.sqrt (1 + ‖∇ v z‖ ^ 2) - ψ (v z) / Real.sqrt (1 + ‖∇ v z‖ ^ 2)|
        = |ψ (u z) - ψ (v z)| / Real.sqrt (1 + ‖∇ v z‖ ^ 2) := by
          rw [← sub_div, abs_div, abs_of_pos (zero_lt_one.trans_le hsqrt1)]
      _ ≤ |ψ (u z) - ψ (v z)| := div_le_self (abs_nonneg _) hsqrt1
      _ ≤ L₁ * |u z - v z| := hL₁
      _ ≤ max L₁ 0 * |u z - v z| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)

/-- **Prescribed-Height Mean-Curvature Strong Comparison Principle (`u ≤ v`)**:
if `ψ : ℝ → ℝ` is locally Lipschitz on an open set `I ⊆ ℝ`, `u` and `v` are `C²` on a preconnected
open set `U ⊆ ℝ²` with values in `I`, satisfy
`meanCurvDivOp u x = ψ (u x) / √(1 + ‖∇ u x‖²)` and
`meanCurvDivOp v x = ψ (v x) / √(1 + ‖∇ v x‖²)` on `U`, and `u ≤ v` on `U` with `u p = v p` at
some `p ∈ U`, then `u = v` on all of `U`. -/
theorem eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq
    {U : Set ℝ²} {I : Set ℝ} {p : ℝ²} {ψ : ℝ → ℝ} {u v : ℝ² → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hI : IsOpen I) (hψ : LocallyLipschitzOn I ψ)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hmem : ∀ x ∈ U, u x ∈ I ∧ v x ∈ I)
    (hu_eq : ∀ x ∈ U, meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2))
    (hv_eq : ∀ x ∈ U, meanCurvDivOp v x = ψ (v x) / Real.sqrt (1 + ‖∇ v x‖ ^ 2))
    (hle : ∀ x ∈ U, u x ≤ v x) (heq : u p = v p) :
    EqOn u v U :=
  eqOn_of_meanCurvDivOp_le_of_le_of_eq (f := fun _ s q ↦ ψ s / Real.sqrt (1 + ‖q‖ ^ 2))
    hU hp hUconn hucd hvcd (hf_lip_of_div_sqrt hU hI hψ hucd hvcd hmem)
    (fun x hx ↦ by rw [hu_eq x hx, hv_eq x hx, sub_self, sub_self]) hle heq

/-- **Prescribed-Height Mean-Curvature Strong Comparison Principle (`v ≤ u`)**: symmetric form of
`eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq` when `v ≤ u` on `U`. -/
theorem eqOn_of_meanCurvDivOp_eq_div_sqrt_of_ge_of_eq
    {U : Set ℝ²} {I : Set ℝ} {p : ℝ²} {ψ : ℝ → ℝ} {u v : ℝ² → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hI : IsOpen I) (hψ : LocallyLipschitzOn I ψ)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hmem : ∀ x ∈ U, u x ∈ I ∧ v x ∈ I)
    (hu_eq : ∀ x ∈ U, meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2))
    (hv_eq : ∀ x ∈ U, meanCurvDivOp v x = ψ (v x) / Real.sqrt (1 + ‖∇ v x‖ ^ 2))
    (hge : ∀ x ∈ U, v x ≤ u x) (heq : u p = v p) :
    EqOn u v U :=
  (eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq hU hp hUconn hI hψ hvcd hucd
    (fun x hx ↦ (hmem x hx).symm) hv_eq hu_eq hge heq.symm).symm

/-- **Prescribed-Height Corollary for `C¹` right-hand side on an open interval/set**:
specialization of `eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq` when `ContDiffOn ℝ 1 ψ I`. -/
theorem eqOn_of_meanCurvDivOp_eq_div_sqrt_of_contDiffOn_of_le_of_eq
    {U : Set ℝ²} {I : Set ℝ} {p : ℝ²} {ψ : ℝ → ℝ} {u v : ℝ² → ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hUconn : IsPreconnected U)
    (hI : IsOpen I) (hψ : ContDiffOn ℝ 1 ψ I)
    (hucd : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hvcd : ∀ x ∈ U, ContDiffAt ℝ 2 v x)
    (hmem : ∀ x ∈ U, u x ∈ I ∧ v x ∈ I)
    (hu_eq : ∀ x ∈ U, meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2))
    (hv_eq : ∀ x ∈ U, meanCurvDivOp v x = ψ (v x) / Real.sqrt (1 + ‖∇ v x‖ ^ 2))
    (hle : ∀ x ∈ U, u x ≤ v x) (heq : u p = v p) :
    EqOn u v U := by
  have hlip : LocallyLipschitzOn I ψ := fun s hs ↦ by
    obtain ⟨K, t, ht, hl⟩ := (hψ.contDiffAt (hI.mem_nhds hs)).exists_lipschitzOnWith
    exact ⟨K, t, nhdsWithin_le_nhds ht, hl⟩
  exact eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq hU hp hUconn hI hlip hucd hvcd hmem
    hu_eq hv_eq hle heq

/-- **Local Tangency Principle (`u ≤ᶠ[𝓝 p] v`)**: if `u, v` are `C²` near `p` with values in an
open set `I` on which `ψ` is locally Lipschitz, both solve
`meanCurvDivOp w x = ψ (w x) / √(1 + ‖∇ w x‖²)` near `p`, and `u ≤ v` near `p` with `u p = v p`,
then `u =ᶠ[𝓝 p] v`. -/
theorem eventuallyEq_of_meanCurvDivOp_eq_div_sqrt_of_le_nhds
    {I : Set ℝ} {p : ℝ²} {ψ : ℝ → ℝ} {u v : ℝ² → ℝ}
    (hI : IsOpen I) (hψ : LocallyLipschitzOn I ψ)
    (hucd : ContDiffAt ℝ 2 u p) (hvcd : ContDiffAt ℝ 2 v p)
    (hmem : u p ∈ I ∧ v p ∈ I)
    (hu_eq : ∀ᶠ x in 𝓝 p, meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2))
    (hv_eq : ∀ᶠ x in 𝓝 p, meanCurvDivOp v x = ψ (v x) / Real.sqrt (1 + ‖∇ v x‖ ^ 2))
    (hle : ∀ᶠ x in 𝓝 p, u x ≤ v x) (heq : u p = v p) :
    u =ᶠ[𝓝 p] v := by
  have huI : ∀ᶠ x in 𝓝 p, u x ∈ I :=
    hucd.continuousAt.preimage_mem_nhds (hI.mem_nhds hmem.1)
  have hvI : ∀ᶠ x in 𝓝 p, v x ∈ I :=
    hvcd.continuousAt.preimage_mem_nhds (hI.mem_nhds hmem.2)
  have hall : ∀ᶠ x in 𝓝 p,
      ContDiffAt ℝ 2 u x ∧ ContDiffAt ℝ 2 v x ∧ (u x ∈ I ∧ v x ∈ I) ∧
      meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2) ∧
      meanCurvDivOp v x = ψ (v x) / Real.sqrt (1 + ‖∇ v x‖ ^ 2) ∧
      u x ≤ v x :=
    (hucd.eventually (by simp)).and <| (hvcd.eventually (by simp)).and <|
      (huI.and hvI).and <| hu_eq.and <| hv_eq.and hle
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hall
  have heqOn : EqOn u v (Metric.ball p r) :=
    eqOn_of_meanCurvDivOp_eq_div_sqrt_of_le_of_eq Metric.isOpen_ball (Metric.mem_ball_self hr)
      (convex_ball p r).isPreconnected hI hψ
      (fun x hx ↦ (hball hx).1) (fun x hx ↦ (hball hx).2.1) (fun x hx ↦ (hball hx).2.2.1)
      (fun x hx ↦ (hball hx).2.2.2.1) (fun x hx ↦ (hball hx).2.2.2.2.1)
      (fun x hx ↦ (hball hx).2.2.2.2.2) heq
  exact Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds p hr) heqOn

/-- **Local Tangency Principle (`v ≤ᶠ[𝓝 p] u`)**: symmetric form of
`eventuallyEq_of_meanCurvDivOp_eq_div_sqrt_of_le_nhds`. -/
theorem eventuallyEq_of_meanCurvDivOp_eq_div_sqrt_of_ge_nhds
    {I : Set ℝ} {p : ℝ²} {ψ : ℝ → ℝ} {u v : ℝ² → ℝ}
    (hI : IsOpen I) (hψ : LocallyLipschitzOn I ψ)
    (hucd : ContDiffAt ℝ 2 u p) (hvcd : ContDiffAt ℝ 2 v p)
    (hmem : u p ∈ I ∧ v p ∈ I)
    (hu_eq : ∀ᶠ x in 𝓝 p, meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2))
    (hv_eq : ∀ᶠ x in 𝓝 p, meanCurvDivOp v x = ψ (v x) / Real.sqrt (1 + ‖∇ v x‖ ^ 2))
    (hge : ∀ᶠ x in 𝓝 p, v x ≤ u x) (heq : u p = v p) :
    u =ᶠ[𝓝 p] v :=
  (eventuallyEq_of_meanCurvDivOp_eq_div_sqrt_of_le_nhds hI hψ hvcd hucd hmem.symm hv_eq hu_eq
    hge heq.symm).symm

end QuasilinearComparison

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: on `U = Set.univ` with `I = Set.Ioi 0` and the `C¹`
right-hand side `ψ(s) = 2 * (1 - s) / s²`, the constant height function `u ≡ 1` satisfies every
hypothesis of `eqOn_of_meanCurvDivOp_eq_div_sqrt_of_contDiffOn_of_le_of_eq`, and the theorem
yields `EqOn u u Set.univ`. -/
theorem witness_meanCurvDivOp_const_one :
    let ψ : ℝ → ℝ := fun s ↦ 2 * (1 - s) / s ^ 2
    let u : ℝ² → ℝ := fun _ ↦ 1
    IsOpen (Set.Ioi (0 : ℝ)) ∧ ContDiffOn ℝ 1 ψ (Set.Ioi (0 : ℝ)) ∧
      (∀ x : ℝ², ContDiffAt ℝ 2 u x) ∧
      (∀ x : ℝ², u x ∈ Set.Ioi (0 : ℝ)) ∧
      (∀ x : ℝ², meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2)) ∧
      EqOn u u Set.univ := by
  intro ψ u
  have hI : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hψ : ContDiffOn ℝ 1 ψ (Set.Ioi (0 : ℝ)) :=
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)).div
      (contDiffOn_id.pow 2) fun s hs ↦ pow_ne_zero 2 (Set.mem_Ioi.mp hs).ne'
  have hcd : ∀ x : ℝ², ContDiffAt ℝ 2 u x := fun _ ↦ contDiffAt_const
  have hmem : ∀ x : ℝ², u x ∈ Set.Ioi (0 : ℝ) := fun _ ↦ zero_lt_one
  have hpde : ∀ x : ℝ², meanCurvDivOp u x = ψ (u x) / Real.sqrt (1 + ‖∇ u x‖ ^ 2) := fun x ↦ by
    rw [meanCurvDivOp_def, MinimalSurface.minimalGraphOp_const, zero_div]
    simp [ψ, u]
  have heqOn : EqOn u u Set.univ :=
    eqOn_of_meanCurvDivOp_eq_div_sqrt_of_contDiffOn_of_le_of_eq isOpen_univ (Set.mem_univ 0)
      isPreconnected_univ hI hψ (fun x _ ↦ hcd x) (fun x _ ↦ hcd x)
      (fun x _ ↦ ⟨hmem x, hmem x⟩) (fun x _ ↦ hpde x) (fun x _ ↦ hpde x)
      (fun _ _ ↦ le_rfl) rfl
  exact ⟨hI, hψ, hcd, hmem, hpde, heqOn⟩

/-- **Sharpness witness (preconnectedness cannot be dropped)**: on the disconnected open set
`U = Metric.ball 0 1 ∪ Metric.ball (EuclideanSpace.single 0 4) 1`, the functions `u ≡ 0` and
`v(x) = if x 0 < 2 then 0 else 1` are `C²` minimal solutions (`meanCurvDivOp = 0`, `ψ ≡ 0`)
satisfying `u ≤ v` on `U` and `u 0 = v 0`, yet `¬ EqOn u v U` since
`u (4, 0) = 0 ≠ 1 = v (4, 0)`. -/
theorem witness_meanCurvDivOp_disconnected :
    let q : ℝ² := EuclideanSpace.single 0 4
    let U : Set ℝ² := Metric.ball (0 : ℝ²) 1 ∪ Metric.ball q 1
    let u : ℝ² → ℝ := fun _ ↦ 0
    let v : ℝ² → ℝ := fun x ↦ if x 0 < 2 then 0 else 1
    IsOpen U ∧ ¬ IsPreconnected U ∧ (0 : ℝ²) ∈ U ∧ q ∈ U ∧
      (∀ x ∈ U, ContDiffAt ℝ 2 u x) ∧ (∀ x ∈ U, ContDiffAt ℝ 2 v x) ∧
      (∀ x ∈ U, meanCurvDivOp u x = 0) ∧ (∀ x ∈ U, meanCurvDivOp v x = 0) ∧
      (∀ x ∈ U, u x ≤ v x) ∧ u 0 = v 0 ∧ ¬ EqOn u v U := by
  intro q U u v
  have hU_open : IsOpen U := Metric.isOpen_ball.union Metric.isOpen_ball
  have h0U : (0 : ℝ²) ∈ U := Or.inl (Metric.mem_ball_self zero_lt_one)
  have hqU : q ∈ U := Or.inr (Metric.mem_ball_self zero_lt_one)
  have hlt2 : ∀ x ∈ Metric.ball (0 : ℝ²) 1, x 0 < 2 := fun x hx ↦ by
    have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hc : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    linarith [(abs_le.mp hc).2]
  have hge2 : ∀ x ∈ Metric.ball q 1, ¬ x 0 < 2 := fun x hx ↦ by
    have hnorm : ‖x - q‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hc : |x 0 - 4| ≤ ‖x - q‖ := by
      have h0 := PiLp.norm_apply_le (x - q) 0
      simpa [q, Real.norm_eq_abs, PiLp.sub_apply] using h0
    linarith [(abs_le.mp hc).1]
  have hdisj : Disjoint (Metric.ball (0 : ℝ²) 1) (Metric.ball q 1) :=
    Set.disjoint_left.mpr fun x hx0 hxq ↦ hge2 x hxq (hlt2 x hx0)
  have hnot_conn : ¬ IsPreconnected U := by
    intro hconn
    have hne : (U ∩ (Metric.ball (0 : ℝ²) 1 ∩ Metric.ball q 1)).Nonempty :=
      hconn (Metric.ball (0 : ℝ²) 1) (Metric.ball q 1) Metric.isOpen_ball Metric.isOpen_ball
        (fun x hx ↦ hx) ⟨0, h0U, Metric.mem_ball_self zero_lt_one⟩
        ⟨q, hqU, Metric.mem_ball_self zero_lt_one⟩
    rcases hne with ⟨x, _, hx0, hxq⟩
    exact Set.disjoint_left.mp hdisj hx0 hxq
  have hv_germ : ∀ x ∈ U, (v =ᶠ[𝓝 x] fun _ : ℝ² ↦ (0 : ℝ)) ∨ (v =ᶠ[𝓝 x] fun _ : ℝ² ↦ (1 : ℝ)) := by
    intro x hx
    rcases hx with hx0 | hxq
    · left
      filter_upwards [Metric.isOpen_ball.mem_nhds hx0] with y hy
      simp [v, hlt2 y hy]
    · right
      filter_upwards [Metric.isOpen_ball.mem_nhds hxq] with y hy
      simp [v, hge2 y hy]
  have hv_cd : ∀ x ∈ U, ContDiffAt ℝ 2 v x := fun x hx ↦ by
    rcases hv_germ x hx with h0 | h1
    · exact contDiffAt_const.congr_of_eventuallyEq h0
    · exact contDiffAt_const.congr_of_eventuallyEq h1
  have hu_pde : ∀ x ∈ U, meanCurvDivOp u x = 0 := fun x _ ↦ by
    rw [meanCurvDivOp_def, MinimalSurface.minimalGraphOp_const, zero_div]
  have hv_pde : ∀ x ∈ U, meanCurvDivOp v x = 0 := fun x hx ↦ by
    rcases hv_germ x hx with h0 | h1
    · rw [meanCurvDivOp_def, MinimalSurface.minimalGraphOp_congr_nhds h0,
        MinimalSurface.minimalGraphOp_const, zero_div]
    · rw [meanCurvDivOp_def, MinimalSurface.minimalGraphOp_congr_nhds h1,
        MinimalSurface.minimalGraphOp_const, zero_div]
  have hle : ∀ x ∈ U, u x ≤ v x := fun x _ ↦ by
    dsimp only [u, v]; split_ifs <;> norm_num
  have h0eq : u 0 = v 0 := by
    simp [u, v]
  have hnot_eqOn : ¬ EqOn u v U := by
    intro heq
    have hq := heq hqU
    have hqge : ¬ q 0 < 2 := hge2 q (Metric.mem_ball_self zero_lt_one)
    simp [u, v, hqge] at hq
  exact ⟨hU_open, hnot_conn, h0U, hqU, fun _ _ ↦ contDiffAt_const, hv_cd, hu_pde, hv_pde, hle,
    h0eq, hnot_eqOn⟩

end Witnesses

end EllipticPDE
