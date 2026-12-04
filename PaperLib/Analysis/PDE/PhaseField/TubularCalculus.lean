module

public import PaperLib.Geometry.Euclidean.SignedDistance.Weingarten

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Tubular Parallel-Surface Curvature and Interfacial Coordinate Calculus

Reusable three-dimensional tubular differential calculus for phase-field sharp-interface analysis
in `EuclideanSpace ℝ (Fin 3)`, building on the eikonal signed-distance, tangential operator, and
Weingarten reciprocity infrastructure in `PaperLib.Geometry.Euclidean.SignedDistance`:

1. **Extended curvatures and ambient 3D operators**: `extMeanCurv`, `extGaussCurv`,
   `euclideanLaplacian`, `euclideanVecLaplacian`, `matrixDiv`, `tangentialMatrixDiv`,
   `ambientJacobianMat`, `tangentialJacobian`, `surfaceVecLaplacian`, `normalHessian`, and
   `normalVelocity`, with their definitional and algebraic APIs.
2. **Gilbarg–Trudinger parallel-surface curvature formulas**: exact rational normal-ray formulas
   for `extMeanCurv`, `extGaussCurv`, `det (weingartenShiftMatrix d t y)`, and
   `(tubeJacobian d x)⁻¹` in terms of principal curvatures `κ₁, κ₂`, together with exact first
   and second normal derivatives along `openTube d δ` and small-`ε` asymptotic expansions along
   `normalRay d y (ε * z)`.
3. **Interfacial coordinate transformation**: `interfacialCoord d ε x = (P_d(x), d(x) / ε)` and
   all seven exact differential operator identities (gradient, scalar Laplacian, time derivative,
   vector divergence, Jacobian matrix, vector Laplacian, and matrix divergence).
4. **Curved-surface and flat witnesses**: explicit curvature evaluations on `sphereSignedDist R`
   and `coordSignedDist 2`.

## Main declarations

- `PhaseField.extMeanCurv`, `PhaseField.extGaussCurv`, `PhaseField.euclideanLaplacian`,
  `PhaseField.euclideanVecLaplacian`, `PhaseField.matrixDiv`, `PhaseField.tangentialMatrixDiv`,
  `PhaseField.ambientJacobianMat`, `PhaseField.tangentialJacobian`,
  `PhaseField.surfaceVecLaplacian`, `PhaseField.normalHessian`, `PhaseField.normalVelocity`.
- `PhaseField.euclideanLaplacian_eq_trace_hessian`,
  `PhaseField.extMeanCurv_eq_neg_euclideanLaplacian`,
  `PhaseField.trace_ambientJacobianMat`, `PhaseField.trace_tangentialJacobian`.
- `PhaseField.exists_principalCurvatures_normalRay`,
  `PhaseField.exists_principalCurvatures_extCurv_normalRay`,
  `PhaseField.extMeanCurv_normalRay_eq_sum`, `PhaseField.extGaussCurv_normalRay_eq_mul`,
  `PhaseField.det_weingartenShiftMatrix_eq_curv`, `PhaseField.tubeJacobian_inv_eq_curv`.
- `PhaseField.hasDerivAt_extMeanCurv_normalRay`,
  `PhaseField.inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss`,
  `PhaseField.hasDerivAt_normalDeriv_extMeanCurv_normalRay`,
  `PhaseField.normalHessian_extMeanCurv_eq`.
- `PhaseField.extMeanCurv_normalRay_isBigO`, `PhaseField.extMeanCurv_sq_normalRay_isBigO`,
  `PhaseField.normalDeriv_extMeanCurv_normalRay_isBigO`.
- `PhaseField.interfacialCoord`, `PhaseField.gradient_comp_interfacialCoord`,
  `PhaseField.euclideanLaplacian_comp_interfacialCoord`,
  `PhaseField.deriv_time_closestPointMap`, `PhaseField.deriv_time_comp_interfacialCoord`,
  `PhaseField.deriv_time_comp_interfacialCoord_of_normalExt`,
  `PhaseField.deriv_time_comp_interfacialCoord_of_mem_levelSet_zero`,
  `PhaseField.euclideanDiv_comp_interfacialCoord`,
  `PhaseField.ambientJacobianMat_comp_interfacialCoord`,
  `PhaseField.euclideanVecLaplacian_comp_interfacialCoord`,
  `PhaseField.matrixDiv_comp_interfacialCoord`.
- `PhaseField.extMeanCurv_sphereSignedDist`, `PhaseField.extGaussCurv_sphereSignedDist`,
  `PhaseField.extMeanCurv_coordSignedDist`, `PhaseField.extGaussCurv_coordSignedDist`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace PhaseField

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Private calculus and linear-algebra helpers -/

section PrivateHelpers

private lemma differentiableAt_gradient_of_contDiffAt_two {φ : E3 → ℝ} {x : E3}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap).contDiff.contDiffAt
    |>.comp x (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma hasFDerivAt_innerSL_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
  convert hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt using 1; ext v; rfl

private lemma fderiv_eq_inner_gradient {f : E3 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f x)
    (v : E3) : fderiv ℝ f x v = ⟪gradient f x, v⟫_ℝ := by
  rw [(hasFDerivAt_innerSL_gradient hf).fderiv]; rfl

private lemma fderiv_coord_eq_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E3} {x : E} (hF : DifferentiableAt ℝ F x) (i : Fin 3) (v : E) :
    fderiv ℝ (fun y ↦ F y i) x v = fderiv ℝ F x v i := by
  let p : E3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have h : HasFDerivAt (fun y ↦ F y i) (p.comp (fderiv ℝ F x)) x :=
    p.hasFDerivAt.comp x hF.hasFDerivAt
  rw [h.fderiv]; rfl

private lemma deriv_coord_eq_proj {γ : ℝ → E3} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) (i : Fin 3) :
    deriv (fun s ↦ γ s i) t = deriv γ t i :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

private lemma trace_of_eigenvectors (A : Matrix (Fin 3) (Fin 3) ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ E3) {e₀ e₁ : ℝ}
    (h0 : EuclideanGeometry.matVecMul A (b 0) = e₀ • b 0)
    (h1 : EuclideanGeometry.matVecMul A (b 1) = e₁ • b 1)
    (h2 : EuclideanGeometry.matVecMul A (b 2) = 0) :
    A.trace = e₀ + e₁ ∧ (A * A).trace = e₀ ^ 2 + e₁ ^ 2 := by
  have htr_b (M : Matrix (Fin 3) (Fin 3) ℝ) :
      M.trace = ∑ k : Fin 3, ⟪b k, EuclideanGeometry.matVecMul M (b k)⟫_ℝ := by
    let L : E3 →ₗ[ℝ] E3 := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).toLinearMap
    have hstd : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L = M := by
      ext i j
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, L,
        ContinuousLinearMap.coe_coe, ← EuclideanGeometry.matVecMul_def,
        ← EuclideanGeometry.stdBasisVec_eq_basisFun, EuclideanGeometry.matVecMul_stdBasisVec_apply]
    have htr : M.trace = (LinearMap.toMatrix b.toBasis b.toBasis L).trace := by
      rw [← hstd, ← LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis L,
        LinearMap.trace_eq_matrix_trace ℝ b.toBasis L]
    rw [htr, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply, L, ContinuousLinearMap.coe_coe,
      ← EuclideanGeometry.matVecMul_def]
  constructor
  · rw [htr_b A, Fin.sum_univ_three, h0, h1, h2, real_inner_smul_right, real_inner_smul_right,
      inner_zero_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      b.orthonormal.1 0, b.orthonormal.1 1]; ring
  · rw [htr_b (A * A), Fin.sum_univ_three]
    simp only [EuclideanGeometry.matVecMul_mul, h0, h1, h2, EuclideanGeometry.matVecMul_smul,
      EuclideanGeometry.matVecMul_zero, inner_zero_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, b.orthonormal.1 0, b.orthonormal.1 1]; ring

private lemma euclideanDiv_add {F G : E3 → E3} {x : E3}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    EuclideanGeometry.euclideanDiv (fun y ↦ F y + G y) x =
      EuclideanGeometry.euclideanDiv F x + EuclideanGeometry.euclideanDiv G x := by
  rw [EuclideanGeometry.euclideanDiv_eq_sum_inner (hF.fun_add hG),
    EuclideanGeometry.euclideanDiv_eq_sum_inner hF,
    EuclideanGeometry.euclideanDiv_eq_sum_inner hG, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [fderiv_fun_add hF hG, add_apply, inner_add_right]

private lemma euclideanDiv_congr_eventuallyEq {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    EuclideanGeometry.euclideanDiv F x = EuclideanGeometry.euclideanDiv G x := by
  rw [EuclideanGeometry.euclideanDiv_def, EuclideanGeometry.euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (fun y ↦ F y i) =ᶠ[𝓝 x] fun y ↦ G y i := h.mono fun y hy ↦ congrArg (fun v ↦ v i) hy
  rw [hi.fderiv_eq]

private lemma hasDerivAt_inv_one_sub_mul {κ t : ℝ} (h : 1 - t * κ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ κ / (1 - s * κ)) (κ ^ 2 / (1 - t * κ) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s * κ) (-κ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).mul_const κ)
  convert (hasDerivAt_const t κ).fun_div hd h using 1; ring

private lemma hasDerivAt_sq_inv_one_sub_mul {κ t : ℝ} (h : 1 - t * κ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ κ ^ 2 / (1 - s * κ) ^ 2) (2 * κ ^ 3 / (1 - t * κ) ^ 3) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s * κ) (-κ) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).mul_const κ)
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s * κ) ^ 2) (2 * (1 - t * κ) * (-κ)) t := by
    simpa [mul_assoc] using hd.fun_pow 2
  convert (hasDerivAt_const t (κ ^ 2)).fun_div hd2 (pow_ne_zero 2 h) using 1
  field_simp [h]; ring

private lemma normalRay_closestPointMap_eq {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ) :
    EuclideanGeometry.normalRay d (EuclideanGeometry.closestPointMap d x) (d x) = x := by
  rw [EuclideanGeometry.normalRay_def,
    EuclideanGeometry.gradient_closestPointMap_eq hcont hC2 heik hx,
    EuclideanGeometry.closestPointMap_def]; abel

private lemma hasDerivAt_normalRay_at {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ) :
    HasDerivAt (EuclideanGeometry.normalRay d (EuclideanGeometry.closestPointMap d x))
      (gradient d x) (d x) := by
  rw [show EuclideanGeometry.normalRay d (EuclideanGeometry.closestPointMap d x) =
      fun s ↦ EuclideanGeometry.closestPointMap d x + s • gradient d x from
    funext fun s ↦ by
      rw [EuclideanGeometry.normalRay_def,
        EuclideanGeometry.gradient_closestPointMap_eq hcont hC2 heik hx]]
  simpa only [one_smul] using ((hasDerivAt_id' (d x)).smul_const (gradient d x)).const_add _

end PrivateHelpers

/-! ### 1. Extended mean & Gaussian curvatures and ambient 3D operators -/

section Operators

/-- Extended mean curvature $\bar H(x) = -\mathrm{tr}(H_d(x))$ of $d \colon \mathbb{R}^3 \to
\mathbb{R}$ (equals $\kappa_1 + \kappa_2$ when $\nabla d$ is the unit normal). -/
noncomputable def extMeanCurv (d : E3 → ℝ) (x : E3) : ℝ :=
  -(EuclideanGeometry.euclideanHessian d x).trace
lemma extMeanCurv_def (d : E3 → ℝ) (x : E3) :
    extMeanCurv d x = -(EuclideanGeometry.euclideanHessian d x).trace := rfl

/-- Extended Gaussian curvature
$\bar K(x) = \frac{1}{2}\bigl((\mathrm{tr}\,H_d(x))^2 - \mathrm{tr}(H_d(x)^2)\bigr)$. -/
noncomputable def extGaussCurv (d : E3 → ℝ) (x : E3) : ℝ :=
  ((EuclideanGeometry.euclideanHessian d x).trace ^ 2 -
    (EuclideanGeometry.euclideanHessian d x * EuclideanGeometry.euclideanHessian d x).trace) / 2
lemma extGaussCurv_def (d : E3 → ℝ) (x : E3) :
    extGaussCurv d x =
      ((EuclideanGeometry.euclideanHessian d x).trace ^ 2 -
        (EuclideanGeometry.euclideanHessian d x *
          EuclideanGeometry.euclideanHessian d x).trace) / 2 := rfl

/-- Ambient 3D Euclidean scalar Laplacian $\Delta u(x) = \mathrm{div}(\nabla u)(x)$. -/
noncomputable def euclideanLaplacian (u : E3 → ℝ) (x : E3) : ℝ :=
  EuclideanGeometry.euclideanDiv (gradient u) x
lemma euclideanLaplacian_def (u : E3 → ℝ) (x : E3) :
    euclideanLaplacian u x = EuclideanGeometry.euclideanDiv (gradient u) x := rfl

/-- The ambient Euclidean Laplacian equals the trace of the Euclidean Hessian matrix. -/
theorem euclideanLaplacian_eq_trace_hessian (u : E3 → ℝ) (x : E3) :
    euclideanLaplacian u x = (EuclideanGeometry.euclideanHessian u x).trace :=
  (EuclideanGeometry.trace_euclideanHessian_eq_euclideanDiv_gradient u x).symm

/-- The extended mean curvature equals the negative Euclidean Laplacian of $d$. -/
theorem extMeanCurv_eq_neg_euclideanLaplacian (d : E3 → ℝ) (x : E3) :
    extMeanCurv d x = -euclideanLaplacian d x := by
  rw [extMeanCurv_def, euclideanLaplacian_eq_trace_hessian]

@[simp]
lemma euclideanLaplacian_const (c : ℝ) (x : E3) : euclideanLaplacian (fun _ ↦ c) x = 0 := by
  rw [euclideanLaplacian_def, show gradient (fun _ : E3 ↦ c) = fun _ ↦ 0 from
    funext fun _ ↦ by simp [gradient], EuclideanGeometry.euclideanDiv_const]

/-- Ambient 3D componentwise Euclidean vector Laplacian $(\Delta v)_i(x) = \Delta(v_i)(x)$. -/
noncomputable def euclideanVecLaplacian (v : E3 → E3) (x : E3) : E3 :=
  WithLp.toLp 2 (fun i ↦ euclideanLaplacian (fun y ↦ v y i) x)
lemma euclideanVecLaplacian_def (v : E3 → E3) (x : E3) :
    euclideanVecLaplacian v x = WithLp.toLp 2 (fun i ↦ euclideanLaplacian (fun y ↦ v y i) x) := rfl
@[simp, grind =]
lemma euclideanVecLaplacian_apply (v : E3 → E3) (x : E3) (i : Fin 3) :
    euclideanVecLaplacian v x i = euclideanLaplacian (fun y ↦ v y i) x := rfl
@[simp]
lemma euclideanVecLaplacian_const (c x : E3) : euclideanVecLaplacian (fun _ ↦ c) x = 0 := by
  ext i; simp

/-- Row-wise ambient Euclidean divergence
$(\mathrm{div}\,Q)_i(x) = \mathrm{div}(Q_{i,\cdot})(x)$. -/
noncomputable def matrixDiv (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 (fun i ↦ EuclideanGeometry.euclideanDiv (fun y ↦ WithLp.toLp 2 (fun j ↦ Q y i j)) x)
lemma matrixDiv_def (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    matrixDiv Q x = WithLp.toLp 2
      (fun i ↦ EuclideanGeometry.euclideanDiv (fun y ↦ WithLp.toLp 2 (fun j ↦ Q y i j)) x) := rfl
@[simp, grind =]
lemma matrixDiv_apply (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) (i : Fin 3) :
    matrixDiv Q x i =
      EuclideanGeometry.euclideanDiv (fun y ↦ WithLp.toLp 2 (fun j ↦ Q y i j)) x := rfl
@[simp]
lemma matrixDiv_const (C : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) : matrixDiv (fun _ ↦ C) x = 0 := by
  ext i; simp [matrixDiv_apply]

/-- Row-wise tangential divergence $(\mathrm{div}_\Gamma Q)_i(x) =
\mathrm{div}_\Gamma(Q_{i,\cdot})(x)$. -/
noncomputable def tangentialMatrixDiv (d : E3 → ℝ) (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (x : E3) : E3 :=
  WithLp.toLp 2
    (fun i ↦ EuclideanGeometry.tangentialDiv d (fun y ↦ WithLp.toLp 2 (fun j ↦ Q y i j)) x)
lemma tangentialMatrixDiv_def (d : E3 → ℝ) (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    tangentialMatrixDiv d Q x = WithLp.toLp 2
      (fun i ↦ EuclideanGeometry.tangentialDiv d (fun y ↦ WithLp.toLp 2 (fun j ↦ Q y i j)) x) :=
  rfl
@[simp, grind =]
lemma tangentialMatrixDiv_apply (d : E3 → ℝ) (Q : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (x : E3) (i : Fin 3) :
    tangentialMatrixDiv d Q x i =
      EuclideanGeometry.tangentialDiv d (fun y ↦ WithLp.toLp 2 (fun j ↦ Q y i j)) x := rfl
@[simp]
lemma tangentialMatrixDiv_const (d : E3 → ℝ) (C : Matrix (Fin 3) (Fin 3) ℝ) (x : E3) :
    tangentialMatrixDiv d (fun _ ↦ C) x = 0 := by
  ext i; simp [tangentialMatrixDiv_apply]

/-- Ambient Jacobian matrix $(\nabla v)_{ij}(x) = (\nabla v_i)_j(x)$. -/
noncomputable def ambientJacobianMat (v : E3 → E3) (x : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j ↦ gradient (fun y ↦ v y i) x j)
lemma ambientJacobianMat_def (v : E3 → E3) (x : E3) :
    ambientJacobianMat v x = Matrix.of (fun i j ↦ gradient (fun y ↦ v y i) x j) := rfl
@[simp, grind =]
lemma ambientJacobianMat_apply (v : E3 → E3) (x : E3) (i j : Fin 3) :
    ambientJacobianMat v x i j = gradient (fun y ↦ v y i) x j := rfl
@[simp]
lemma ambientJacobianMat_const (c x : E3) : ambientJacobianMat (fun _ ↦ c) x = 0 := by
  ext i j; simp [gradient]

/-- At a differentiability point of $v$, `(ambientJacobianMat v x).trace = euclideanDiv v x`. -/
theorem trace_ambientJacobianMat {v : E3 → E3} {x : E3} (hv : DifferentiableAt ℝ v x) :
    (ambientJacobianMat v x).trace = EuclideanGeometry.euclideanDiv v x := by
  rw [Matrix.trace, EuclideanGeometry.euclideanDiv_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hv
  rw [Matrix.diag_apply, ambientJacobianMat_apply, ← EuclideanGeometry.inner_stdBasisVec_right,
    ← fderiv_eq_inner_gradient hvi, EuclideanGeometry.stdBasisVec_def]

/-- Tangential Jacobian matrix $(\nabla_\Gamma v)_{ij}(x) = (\nabla_\Gamma v_i)_j(x)$. -/
noncomputable def tangentialJacobian (d : E3 → ℝ) (v : E3 → E3) (x : E3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j ↦ EuclideanGeometry.tangentialGrad d (fun y ↦ v y i) x j)
lemma tangentialJacobian_def (d : E3 → ℝ) (v : E3 → E3) (x : E3) :
    tangentialJacobian d v x =
      Matrix.of (fun i j ↦ EuclideanGeometry.tangentialGrad d (fun y ↦ v y i) x j) := rfl
@[simp, grind =]
lemma tangentialJacobian_apply (d : E3 → ℝ) (v : E3 → E3) (x : E3) (i j : Fin 3) :
    tangentialJacobian d v x i j = EuclideanGeometry.tangentialGrad d (fun y ↦ v y i) x j := rfl
@[simp]
lemma tangentialJacobian_const (d : E3 → ℝ) (c x : E3) :
    tangentialJacobian d (fun _ ↦ c) x = 0 := by
  ext i j; simp

/-- At a differentiability point of $v$,
`(tangentialJacobian d v x).trace = tangentialDiv d v x`. -/
theorem trace_tangentialJacobian (d : E3 → ℝ) {v : E3 → E3} {x : E3}
    (hv : DifferentiableAt ℝ v x) :
    (tangentialJacobian d v x).trace = EuclideanGeometry.tangentialDiv d v x := by
  rw [Matrix.trace, EuclideanGeometry.tangentialDiv_def, ← trace_ambientJacobianMat hv,
    Matrix.trace, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hv
  have hinner : ⟪gradient d x, gradient (fun y ↦ v y i) x⟫_ℝ =
      fderiv ℝ v x (gradient d x) i := by
    rw [real_inner_comm, ← fderiv_eq_inner_gradient hvi (gradient d x), fderiv_coord_eq_proj hv]
  rw [Matrix.diag_apply, tangentialJacobian_apply, EuclideanGeometry.tangentialGrad_eq_sub,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.diag_apply, ambientJacobianMat_apply,
    RCLike.inner_apply, conj_trivial, hinner, mul_comm]

/-- Componentwise surface (Laplace–Beltrami) vector Laplacian
$(\Delta_\Gamma v)_i(x) = \Delta_\Gamma(v_i)(x)$. -/
noncomputable def surfaceVecLaplacian (d : E3 → ℝ) (v : E3 → E3) (x : E3) : E3 :=
  WithLp.toLp 2 (fun i ↦ EuclideanGeometry.surfaceLaplacian d (fun y ↦ v y i) x)
lemma surfaceVecLaplacian_def (d : E3 → ℝ) (v : E3 → E3) (x : E3) :
    surfaceVecLaplacian d v x =
      WithLp.toLp 2 (fun i ↦ EuclideanGeometry.surfaceLaplacian d (fun y ↦ v y i) x) := rfl
@[simp, grind =]
lemma surfaceVecLaplacian_apply (d : E3 → ℝ) (v : E3 → E3) (x : E3) (i : Fin 3) :
    surfaceVecLaplacian d v x i = EuclideanGeometry.surfaceLaplacian d (fun y ↦ v y i) x := rfl
@[simp]
lemma surfaceVecLaplacian_const (d : E3 → ℝ) (c x : E3) :
    surfaceVecLaplacian d (fun _ ↦ c) x = 0 := by
  ext i; simp

/-- Second normal derivative
$\partial_\nu^2 f(x) = \langle H_f(x)\,\nabla d(x), \nabla d(x) \rangle$. -/
noncomputable def normalHessian (f : E3 → ℝ) (d : E3 → ℝ) (x : E3) : ℝ :=
  ⟪EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian f x) (gradient d x),
    gradient d x⟫_ℝ
lemma normalHessian_def (f : E3 → ℝ) (d : E3 → ℝ) (x : E3) :
    normalHessian f d x =
      ⟪EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian f x) (gradient d x),
        gradient d x⟫_ℝ := rfl
@[simp]
lemma normalHessian_const (c : ℝ) (d : E3 → ℝ) (x : E3) : normalHessian (fun _ ↦ c) d x = 0 := by
  have h0 : EuclideanGeometry.euclideanHessian (fun _ : E3 ↦ c) x = 0 := by
    ext i j; simp [EuclideanGeometry.euclideanHessian_apply, gradient]
  rw [normalHessian_def, h0, EuclideanGeometry.matVecMul_zero_matrix, inner_zero_left]

/-- Normal velocity $V_\nu(t, x) = -\partial_t d(t, x)$ of an evolving signed-distance function. -/
noncomputable def normalVelocity (d : ℝ → E3 → ℝ) (t : ℝ) (x : E3) : ℝ :=
  -deriv (fun s ↦ d s x) t
lemma normalVelocity_def (d : ℝ → E3 → ℝ) (t : ℝ) (x : E3) :
    normalVelocity d t x = -deriv (fun s ↦ d s x) t := rfl
@[simp]
lemma normalVelocity_const (d₀ : E3 → ℝ) (t : ℝ) (x : E3) :
    normalVelocity (fun _ ↦ d₀) t x = 0 := by
  simp [normalVelocity_def]

end Operators

/-! ### 2. Gilbarg–Trudinger parallel-surface curvature formulas -/

section ParallelSurfaceCurvature

variable {d : E3 → ℝ} {δ : ℝ}

/-- Principal-curvature spectral decomposition along normal rays from $y \in \{d = 0\}$ inside a
$C^2$ eikonal open tube `openTube d δ`: there exist principal curvatures $\kappa_1, \kappa_2$ and
an orthonormal frame $b$ with $b_2 = \nabla d(y)$ such that for all $|t| < \delta$,
$1 - t\kappa_i \ne 0$ and $H_d(y + t\nabla d(y))$ has eigenvalues $-\kappa_i / (1 - t\kappa_i)$
on $b_0, b_1$ and $0$ on $b_2$. -/
theorem exists_principalCurvatures_normalRay (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) :
    ∃ (κ₁ κ₂ : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3),
      b 2 = gradient d y ∧
      EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d y) (b 0) = (-κ₁) • b 0 ∧
      EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d y) (b 1) = (-κ₂) • b 1 ∧
      EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d y) (b 2) = 0 ∧
      (∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
        EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d
            (EuclideanGeometry.normalRay d y t)) (b 0) = (-(κ₁ / (1 - t * κ₁))) • b 0 ∧
        EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d
            (EuclideanGeometry.normalRay d y t)) (b 1) = (-(κ₂ / (1 - t * κ₂))) • b 1 ∧
        EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d
            (EuclideanGeometry.normalRay d y t)) (b 2) = 0) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hy_tube : y ∈ EuclideanGeometry.openTube d δ := by
    simpa [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hy] using hδ
  have hdet0 : IsUnit (EuclideanGeometry.weingartenRetractMatrix d 0 y).det := by
    simp [EuclideanGeometry.weingartenRetractMatrix_zero]
  obtain ⟨μ₁, μ₂, _, _, b, hb0, hb1, hb2, hH0, hH1, hH2, -, -, -, -, -, -, -⟩ :=
    EuclideanGeometry.exists_principalFrame_fin3 hU hC2 heik hy_tube hdet0
  rw [← hb0] at hH0; rw [← hb1] at hH1; rw [← hb2] at hH2
  refine ⟨-μ₁, -μ₂, b, hb2, by simpa using hH0, by simpa using hH1, hH2, fun t ht ↦ ?_⟩
  have hht : |d y + t| < δ := by simpa [EuclideanGeometry.mem_levelSet_iff.mp hy] using ht
  have hshift_unit := EuclideanGeometry.isUnit_det_weingartenShiftMatrix hcont hC2 heik hy_tube hht
  have hinv := EuclideanGeometry.weingartenShiftMatrix_inv_eq_weingartenRetractMatrix hcont hC2
    heik hy_tube hht
  have hS_ne (k : Fin 3) (μ : ℝ)
      (hHk : EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d y) (b k) =
        μ • b k) : 1 + t * μ ≠ 0 := by
    intro hzero
    have hW : EuclideanGeometry.matVecMul (EuclideanGeometry.weingartenShiftMatrix d t y) (b k) =
        0 := by
      rw [EuclideanGeometry.matVecMul_weingartenShiftMatrix_of_eigenvector hHk, hzero, zero_smul]
    exact b.orthonormal.ne_zero k <| by
      rw [← EuclideanGeometry.matVecMul_inv_mul hshift_unit (b k), hW,
        EuclideanGeometry.matVecMul_zero]
  have hne1 : 1 - t * (-μ₁) ≠ 0 := by simpa [sub_eq_add_neg, mul_neg] using hS_ne 0 μ₁ hH0
  have hne2 : 1 - t * (-μ₂) ≠ 0 := by simpa [sub_eq_add_neg, mul_neg] using hS_ne 1 μ₂ hH1
  have hH_ray_eig (k : Fin 3) (μ : ℝ)
      (hHk : EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d y) (b k) =
        μ • b k) (hne : 1 + t * μ ≠ 0) :
      EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d
          (EuclideanGeometry.normalRay d y t)) (b k) = (μ / (1 + t * μ)) • b k := by
    by_cases ht0 : t = 0
    · subst ht0; simpa using hHk
    · have hR_bk : EuclideanGeometry.matVecMul
          (EuclideanGeometry.weingartenRetractMatrix d t (EuclideanGeometry.normalRay d y t))
          (b k) = (1 + t * μ)⁻¹ • b k := by
        have hmul := EuclideanGeometry.matVecMul_inv_mul hshift_unit (b k)
        rw [hinv, EuclideanGeometry.levelShiftMap_eq_normalRay,
          EuclideanGeometry.matVecMul_weingartenShiftMatrix_of_eigenvector hHk,
          EuclideanGeometry.matVecMul_smul] at hmul
        calc _ = (1 + t * μ)⁻¹ • ((1 + t * μ) • _) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (1 + t * μ)⁻¹ • b k := by rw [hmul]
      rw [EuclideanGeometry.matVecMul_weingartenRetractMatrix] at hR_bk
      have hsub : t • EuclideanGeometry.matVecMul
          (EuclideanGeometry.euclideanHessian d (EuclideanGeometry.normalRay d y t)) (b k) =
          (1 - (1 + t * μ)⁻¹) • b k := by
        rw [sub_smul, one_smul]; exact eq_sub_of_add_eq (by rw [← hR_bk]; abel)
      have hcoeff : t⁻¹ * (1 - (1 + t * μ)⁻¹) = μ / (1 + t * μ) := by field_simp [ht0, hne]; ring
      calc _ = t⁻¹ • (t • _) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
        _ = (μ / (1 + t * μ)) • b k := by rw [hsub, smul_smul, hcoeff]
  have hseg := EuclideanGeometry.normalRay_mem_openTube hcont hC2 heik hy_tube hht
  have hgrad_ray : gradient d (EuclideanGeometry.normalRay d y t) = b 2 := by
    rw [hb2]; exact EuclideanGeometry.gradient_normalRay_eq hU hC2 heik hseg
  refine ⟨hne1, hne2, ?_, ?_, ?_⟩
  · convert hH_ray_eig 0 μ₁ hH0 (by simpa [sub_eq_add_neg, mul_neg] using hne1) using 2; ring
  · convert hH_ray_eig 1 μ₂ hH1 (by simpa [sub_eq_add_neg, mul_neg] using hne2) using 2; ring
  · rw [← hgrad_ray]
    exact EuclideanGeometry.matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik
      (hseg t right_mem_uIcc)

/-- Joint parallel-surface principal-curvature representation for both `extMeanCurv` and
`extGaussCurv` along `normalRay d y t` for $|t| < \delta$. -/
theorem exists_principalCurvatures_extCurv_normalRay (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) :
    ∃ κ₁ κ₂ : ℝ, extMeanCurv d y = κ₁ + κ₂ ∧ extGaussCurv d y = κ₁ * κ₂ ∧
      ∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
        extMeanCurv d (EuclideanGeometry.normalRay d y t) =
          κ₁ / (1 - t * κ₁) + κ₂ / (1 - t * κ₂) ∧
        extGaussCurv d (EuclideanGeometry.normalRay d y t) =
          (κ₁ / (1 - t * κ₁)) * (κ₂ / (1 - t * κ₂)) := by
  obtain ⟨κ₁, κ₂, b, -, -, -, -, hray⟩ :=
    exists_principalCurvatures_normalRay hδ hcont hC2 heik hy
  have hboth (t : ℝ) (ht : |t| < δ) :
      1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
      extMeanCurv d (EuclideanGeometry.normalRay d y t) =
        κ₁ / (1 - t * κ₁) + κ₂ / (1 - t * κ₂) ∧
      extGaussCurv d (EuclideanGeometry.normalRay d y t) =
        (κ₁ / (1 - t * κ₁)) * (κ₂ / (1 - t * κ₂)) := by
    obtain ⟨hne1, hne2, h0, h1, h2⟩ := hray t ht
    obtain ⟨htr, htr2⟩ := trace_of_eigenvectors _ b h0 h1 h2
    exact ⟨hne1, hne2, by rw [extMeanCurv_def, htr]; ring,
      by rw [extGaussCurv_def, htr, htr2]; ring⟩
  have h0 := hboth 0 (by simpa using hδ)
  exact ⟨κ₁, κ₂, by simpa using h0.2.2.1, by simpa using h0.2.2.2, hboth⟩

/-- **Gilbarg–Trudinger parallel-surface mean curvature formula**: along a normal ray from
$y \in \{d = 0\}$, $\bar H(y + t\nabla d(y)) = \frac{\kappa_1}{1 - t\kappa_1} +
\frac{\kappa_2}{1 - t\kappa_2}$ for all $|t| < \delta$. -/
theorem extMeanCurv_normalRay_eq_sum (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) :
    ∃ κ₁ κ₂ : ℝ, ∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
      extMeanCurv d (EuclideanGeometry.normalRay d y t) =
        κ₁ / (1 - t * κ₁) + κ₂ / (1 - t * κ₂) := by
  obtain ⟨κ₁, κ₂, -, -, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  exact ⟨κ₁, κ₂, fun t ht ↦ let ⟨h1, h2, hH, _⟩ := hboth t ht; ⟨h1, h2, hH⟩⟩

/-- **Gilbarg–Trudinger parallel-surface Gaussian curvature formula**: along a normal ray from
$y \in \{d = 0\}$, $\bar K(y + t\nabla d(y)) = \frac{\kappa_1}{1 - t\kappa_1} \cdot
\frac{\kappa_2}{1 - t\kappa_2}$ for all $|t| < \delta$. -/
theorem extGaussCurv_normalRay_eq_mul (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) :
    ∃ κ₁ κ₂ : ℝ, ∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
      extGaussCurv d (EuclideanGeometry.normalRay d y t) =
        (κ₁ / (1 - t * κ₁)) * (κ₂ / (1 - t * κ₂)) := by
  obtain ⟨κ₁, κ₂, -, -, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  exact ⟨κ₁, κ₂, fun t ht ↦ let ⟨h1, h2, _, hK⟩ := hboth t ht; ⟨h1, h2, hK⟩⟩

/-- Exact determinant of the Weingarten shift matrix in terms of mean and Gaussian curvatures:
$\det(I + t H_d(y)) = 1 - t \bar H(y) + t^2 \bar K(y)$. -/
theorem det_weingartenShiftMatrix_eq_curv {U : Set E3} (hU : IsOpen U)
    (hC2 : ContDiffOn ℝ 2 d U) (heik : EuclideanGeometry.IsEikonalOn d U)
    {y : E3} (hy : y ∈ U) (t : ℝ) :
    (EuclideanGeometry.weingartenShiftMatrix d t y).det =
      1 - t * extMeanCurv d y + t ^ 2 * extGaussCurv d y := by
  obtain ⟨μ, b, hb_last, hb_eig, hdet⟩ :=
    EuclideanGeometry.exists_principal_orthonormalBasis hU hC2 heik hy
  have hdet_shift : (EuclideanGeometry.weingartenShiftMatrix d t y).det =
      (1 + t * μ 0) * (1 + t * μ 1) := by
    rw [← EuclideanGeometry.weingartenRetractMatrix_neg, hdet (-t), Fin.prod_univ_two]; ring
  have hH2 : EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian d y) (b 2) = 0 := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, hb_last]
    exact EuclideanGeometry.matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hy
  obtain ⟨htr, htr2⟩ := trace_of_eigenvectors _ b (hb_eig 0) (hb_eig 1) hH2
  rw [hdet_shift, extMeanCurv_def, extGaussCurv_def, htr, htr2]; ring

/-- Reciprocal of the 3D tube Jacobian in terms of base-point curvatures:
$J_d(x)^{-1} = 1 - d(x) \bar H(P_d(x)) + d(x)^2 \bar K(P_d(x))$. -/
theorem tubeJacobian_inv_eq_curv (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ) :
    (EuclideanGeometry.tubeJacobian d x)⁻¹ =
      1 - d x * extMeanCurv d (EuclideanGeometry.closestPointMap d x) +
        d x ^ 2 * extGaussCurv d (EuclideanGeometry.closestPointMap d x) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hP0 := EuclideanGeometry.closestPointMap_mem_levelSet_zero hcont hC2 heik hx
  have hP_tube : EuclideanGeometry.closestPointMap d x ∈ EuclideanGeometry.openTube d δ := by
    simpa [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hP0] using
      lt_of_le_of_lt (abs_nonneg (d x)) hx
  have hmul : EuclideanGeometry.weingartenRetractMatrix d (d x) x *
      EuclideanGeometry.weingartenShiftMatrix d (d x) (EuclideanGeometry.closestPointMap d x) =
      1 := by
    simpa only [EuclideanGeometry.closestPointMap_def, EuclideanGeometry.levelRetractMap_def] using
      EuclideanGeometry.weingartenRetractMatrix_mul_weingartenShiftMatrix hcont hC2 heik hx
        (h := d x) (by simpa using lt_of_le_of_lt (abs_nonneg (d x)) hx)
  have hdet_mul : EuclideanGeometry.tubeJacobian d x *
      (EuclideanGeometry.weingartenShiftMatrix d (d x)
        (EuclideanGeometry.closestPointMap d x)).det = 1 := by
    rw [EuclideanGeometry.tubeJacobian_def, ← Matrix.det_mul, hmul, Matrix.det_one]
  rw [inv_eq_of_mul_eq_one_right hdet_mul, det_weingartenShiftMatrix_eq_curv hU hC2 heik hP_tube]

/-- Exact derivative of $t \mapsto \bar H(y + t\nabla d(y))$ along a normal ray from
$y \in \{d = 0\}$: $\frac{d}{dt}\bar H(y + t\nabla d(y)) =
\frac{\kappa_1^2}{(1 - t\kappa_1)^2} + \frac{\kappa_2^2}{(1 - t\kappa_2)^2}$. -/
theorem hasDerivAt_extMeanCurv_normalRay (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) :
    ∃ κ₁ κ₂ : ℝ, ∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
      HasDerivAt (fun s : ℝ ↦ extMeanCurv d (EuclideanGeometry.normalRay d y s))
        (κ₁ ^ 2 / (1 - t * κ₁) ^ 2 + κ₂ ^ 2 / (1 - t * κ₂) ^ 2) t := by
  obtain ⟨κ₁, κ₂, hray⟩ := extMeanCurv_normalRay_eq_sum hδ hcont hC2 heik hy
  refine ⟨κ₁, κ₂, fun t ht ↦ ?_⟩
  obtain ⟨hne1, hne2, -⟩ := hray t ht
  have hopen : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
  have hev : (fun s : ℝ ↦ extMeanCurv d (EuclideanGeometry.normalRay d y s)) =ᶠ[𝓝 t]
      fun s : ℝ ↦ κ₁ / (1 - s * κ₁) + κ₂ / (1 - s * κ₂) := by
    filter_upwards [hopen.mem_nhds ht] with s hs; exact (hray s hs).2.2
  exact ⟨hne1, hne2, ((hasDerivAt_inv_one_sub_mul hne1).fun_add
    (hasDerivAt_inv_one_sub_mul hne2)).congr_of_eventuallyEq hev⟩

/-- Exact first normal derivative of the extended mean curvature on a $C^3$ eikonal open tube:
$\langle \nabla \bar H(x), \nabla d(x) \rangle = \bar H(x)^2 - 2\bar K(x)$. -/
theorem inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ) :
    ⟪gradient (extMeanCurv d) x, gradient d x⟫_ℝ =
      extMeanCurv d x ^ 2 - 2 * extGaussCurv d x := by
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg (d x)) hx
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  set y : E3 := EuclideanGeometry.closestPointMap d x
  have hy0 := EuclideanGeometry.closestPointMap_mem_levelSet_zero hcont hC2 heik hx
  have hray_x := normalRay_closestPointMap_eq hcont hC2 heik hx
  have hH_diff : DifferentiableAt ℝ (extMeanCurv d) x := by
    have htr : ContDiffOn ℝ 1 (fun z ↦ (EuclideanGeometry.euclideanHessian d z).trace)
        (EuclideanGeometry.openTube d δ) :=
      ContDiffOn.sum fun i _ ↦ EuclideanGeometry.contDiffOn_euclideanHessian_apply hU hC3 i i
    exact ((htr.neg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hH_at : HasFDerivAt (extMeanCurv d) (innerSL ℝ (gradient (extMeanCurv d) x))
      (EuclideanGeometry.normalRay d y (d x)) := by
    rw [hray_x]; exact hasFDerivAt_innerSL_gradient hH_diff
  have hcomp_deriv : HasDerivAt (fun s : ℝ ↦ extMeanCurv d (EuclideanGeometry.normalRay d y s))
      ⟪gradient (extMeanCurv d) x, gradient d x⟫_ℝ (d x) := by
    simpa [Function.comp_def, innerSL_apply_apply] using
      hH_at.comp_hasDerivAt (d x) (hasDerivAt_normalRay_at hcont hC2 heik hx)
  obtain ⟨κ₁, κ₂, -, -, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy0
  obtain ⟨hne1, hne2, hHval, hKval⟩ := hboth (d x) hx
  have hopen : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
  have hev : (fun s : ℝ ↦ extMeanCurv d (EuclideanGeometry.normalRay d y s)) =ᶠ[𝓝 (d x)]
      fun s : ℝ ↦ κ₁ / (1 - s * κ₁) + κ₂ / (1 - s * κ₂) := by
    filter_upwards [hopen.mem_nhds hx] with s hs; exact (hboth s hs).2.2.1
  have heq := hcomp_deriv.unique <| ((hasDerivAt_inv_one_sub_mul hne1).fun_add
    (hasDerivAt_inv_one_sub_mul hne2)).congr_of_eventuallyEq hev
  rw [hray_x] at hHval hKval
  rw [heq, hHval, hKval, ← div_pow, ← div_pow]; ring

/-- Exact derivative of the normal derivative of $\bar H$ along a normal ray from $y \in \{d=0\}$:
$\frac{d}{dt}\langle \nabla\bar H, \nabla d\rangle(y + t\nabla d(y)) =
\frac{2\kappa_1^3}{(1 - t\kappa_1)^3} + \frac{2\kappa_2^3}{(1 - t\kappa_2)^3}$. -/
theorem hasDerivAt_normalDeriv_extMeanCurv_normalRay (hδ : 0 < δ) (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) :
    ∃ κ₁ κ₂ : ℝ, ∀ t : ℝ, |t| < δ → 1 - t * κ₁ ≠ 0 ∧ 1 - t * κ₂ ≠ 0 ∧
      HasDerivAt (fun s : ℝ ↦ ⟪gradient (extMeanCurv d) (EuclideanGeometry.normalRay d y s),
          gradient d (EuclideanGeometry.normalRay d y s)⟫_ℝ)
        (2 * κ₁ ^ 3 / (1 - t * κ₁) ^ 3 + 2 * κ₂ ^ 3 / (1 - t * κ₂) ^ 3) t := by
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hy_tube : y ∈ EuclideanGeometry.openTube d δ := by
    simpa [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hy] using hδ
  obtain ⟨κ₁, κ₂, -, -, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  refine ⟨κ₁, κ₂, fun t ht ↦ ?_⟩
  obtain ⟨hne1, hne2, -, -⟩ := hboth t ht
  have hopen : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
  have hev : (fun s : ℝ ↦ ⟪gradient (extMeanCurv d) (EuclideanGeometry.normalRay d y s),
        gradient d (EuclideanGeometry.normalRay d y s)⟫_ℝ) =ᶠ[𝓝 t]
      fun s : ℝ ↦ κ₁ ^ 2 / (1 - s * κ₁) ^ 2 + κ₂ ^ 2 / (1 - s * κ₂) ^ 2 := by
    filter_upwards [hopen.mem_nhds ht] with s hs
    have hsm : EuclideanGeometry.normalRay d y s ∈ EuclideanGeometry.openTube d δ :=
      EuclideanGeometry.normalRay_mem_openTube hcont hC2 heik hy_tube
        (by simpa [EuclideanGeometry.mem_levelSet_iff.mp hy] using hs) s right_mem_uIcc
    obtain ⟨-, -, hHs, hKs⟩ := hboth s hs
    rw [inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss hcont hC3 heik hsm, hHs, hKs,
      ← div_pow, ← div_pow]; ring
  exact ⟨hne1, hne2, ((hasDerivAt_sq_inv_one_sub_mul hne1).fun_add
    (hasDerivAt_sq_inv_one_sub_mul hne2)).congr_of_eventuallyEq hev⟩

/-- Exact second normal derivative of the extended mean curvature on a $C^4$ eikonal open tube:
$\langle H_{\bar H}(x)\,\nabla d(x), \nabla d(x) \rangle =
2\bar H(x)(\bar H(x)^2 - 3\bar K(x))$. -/
theorem normalHessian_extMeanCurv_eq (hcont : Continuous d)
    (hC4 : ContDiffOn ℝ 4 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ) :
    normalHessian (extMeanCurv d) d x =
      2 * extMeanCurv d x * (extMeanCurv d x ^ 2 - 3 * extGaussCurv d x) := by
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg (d x)) hx
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ) := hC4.of_le (by norm_num)
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC4.of_le (by norm_num)
  set y : E3 := EuclideanGeometry.closestPointMap d x
  have hy0 := EuclideanGeometry.closestPointMap_mem_levelSet_zero hcont hC2 heik hx
  have hy_tube : y ∈ EuclideanGeometry.openTube d δ := by
    rw [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hy0, abs_zero]
    exact hδ
  have hray_x := normalRay_closestPointMap_eq hcont hC2 heik hx
  have hgrad_y := EuclideanGeometry.gradient_closestPointMap_eq hcont hC2 heik hx
  have hgradH_diff : DifferentiableAt ℝ (gradient (extMeanCurv d)) x := by
    have htr : ContDiffOn ℝ 2 (fun z ↦ (EuclideanGeometry.euclideanHessian d z).trace)
        (EuclideanGeometry.openTube d δ) :=
      ContDiffOn.sum fun i _ ↦ EuclideanGeometry.contDiffOn_euclideanHessian_apply hU hC4 i i
    exact differentiableAt_gradient_of_contDiffAt_two ((htr.neg x hx).contDiffAt (hU.mem_nhds hx))
  have hgradH_at : HasFDerivAt (gradient (extMeanCurv d))
      (fderiv ℝ (gradient (extMeanCurv d)) x) (EuclideanGeometry.normalRay d y (d x)) := by
    rw [hray_x]; exact hgradH_diff.hasFDerivAt
  have hcomp_grad : HasDerivAt
      (fun s : ℝ ↦ gradient (extMeanCurv d) (EuclideanGeometry.normalRay d y s))
      (EuclideanGeometry.matVecMul (EuclideanGeometry.euclideanHessian (extMeanCurv d) x)
        (gradient d x)) (d x) := by
    have h1 := hgradH_at.comp_hasDerivAt (d x) (hasDerivAt_normalRay_at hcont hC2 heik hx)
    rwa [EuclideanGeometry.fderiv_gradient_eq_matVecMul_euclideanHessian hgradH_diff] at h1
  have hopen : IsOpen {s : ℝ | |s| < δ} := isOpen_lt continuous_abs continuous_const
  have hev_grad : (fun s : ℝ ↦ gradient d (EuclideanGeometry.normalRay d y s)) =ᶠ[𝓝 (d x)]
      fun _ ↦ gradient d x := by
    filter_upwards [hopen.mem_nhds hx] with s hs
    have hseg := EuclideanGeometry.normalRay_mem_openTube hcont hC2 heik hy_tube (t := s)
      (by rwa [EuclideanGeometry.mem_levelSet_iff.mp hy0, zero_add])
    rw [EuclideanGeometry.gradient_normalRay_eq hU hC2 heik hseg, hgrad_y]
  have hinner_deriv : HasDerivAt (fun s : ℝ ↦ ⟪gradient (extMeanCurv d)
        (EuclideanGeometry.normalRay d y s), gradient d (EuclideanGeometry.normalRay d y s)⟫_ℝ)
      (normalHessian (extMeanCurv d) d x) (d x) :=
    (by simpa [normalHessian_def] using hcomp_grad.inner ℝ (hasDerivAt_const (d x) (gradient d x)) :
      HasDerivAt (fun s ↦ ⟪gradient (extMeanCurv d) (EuclideanGeometry.normalRay d y s),
        gradient d x⟫_ℝ) _ (d x)).congr_of_eventuallyEq (hev_grad.mono fun s hs ↦ by simp [hs])
  obtain ⟨κ₁, κ₂, -, -, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy0
  obtain ⟨hne1, hne2, hHval, hKval⟩ := hboth (d x) hx
  have hev_rat : (fun s : ℝ ↦ ⟪gradient (extMeanCurv d) (EuclideanGeometry.normalRay d y s),
        gradient d (EuclideanGeometry.normalRay d y s)⟫_ℝ) =ᶠ[𝓝 (d x)]
      fun s : ℝ ↦ κ₁ ^ 2 / (1 - s * κ₁) ^ 2 + κ₂ ^ 2 / (1 - s * κ₂) ^ 2 := by
    filter_upwards [hopen.mem_nhds hx] with s hs
    have hsm : EuclideanGeometry.normalRay d y s ∈ EuclideanGeometry.openTube d δ :=
      EuclideanGeometry.normalRay_mem_openTube hcont hC2 heik hy_tube (t := s)
        (by rwa [EuclideanGeometry.mem_levelSet_iff.mp hy0, zero_add]) s right_mem_uIcc
    obtain ⟨-, -, hHs, hKs⟩ := hboth s hs
    rw [inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss hcont hC3 heik hsm, hHs, hKs,
      ← div_pow, ← div_pow]; ring
  have heq := hinner_deriv.unique <| ((hasDerivAt_sq_inv_one_sub_mul hne1).fun_add
    (hasDerivAt_sq_inv_one_sub_mul hne2)).congr_of_eventuallyEq hev_rat
  rw [hray_x] at hHval hKval
  rw [heq, hHval, hKval, mul_div_assoc, mul_div_assoc, ← div_pow, ← div_pow]; ring

/-- Small-$\varepsilon$ Taylor expansion of $\bar H(y + \varepsilon z \nabla d(y))$ as
$\varepsilon \to 0^+$ for $y \in \{d = 0\}$. -/
theorem extMeanCurv_normalRay_isBigO (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (z : ℝ) :
    (fun ε : ℝ ↦ extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) -
        (extMeanCurv d y + ε * z * (extMeanCurv d y ^ 2 - 2 * extGaussCurv d y)))
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  obtain ⟨κ₁, κ₂, hH0, hK0, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  have hterm (κ : ℝ) :
      (fun ε : ℝ ↦ κ / (1 - ε * z * κ) - (κ + ε * z * κ ^ 2))
        =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ 1 - ε * z * κ :=
      (((by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 - ε * z * κ) 0).eventually
        (lt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.le
    refine Asymptotics.isBigO_iff.mpr ⟨2 * |z| ^ 2 * |κ| ^ 3, ?_⟩
    filter_upwards [hhalf] with ε hε
    have hden_pos : 0 < 1 - ε * z * κ := by linarith
    have halg : κ / (1 - ε * z * κ) - (κ + ε * z * κ ^ 2) =
        ε ^ 2 * (z ^ 2 * κ ^ 3 / (1 - ε * z * κ)) := by
      have hne : 1 - ε * z * κ ≠ 0 := hden_pos.ne'
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
    rw [halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_pow,
      abs_pow, abs_of_pos hden_pos, mul_comm (|ε| ^ 2), div_eq_mul_inv]
    have hinv_le : (1 - ε * z * κ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    calc |z| ^ 2 * |κ| ^ 3 * (1 - ε * z * κ)⁻¹ * |ε| ^ 2
        ≤ |z| ^ 2 * |κ| ^ 3 * 2 * |ε| ^ 2 := by gcongr
      _ = 2 * |z| ^ 2 * |κ| ^ 3 * |ε| ^ 2 := by ring
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
    nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
      (gt_mem_nhds (by simpa using hδ)))
  refine ((hterm κ₁).add (hterm κ₂)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsmall] with ε hε
  obtain ⟨-, -, hHε, -⟩ := hboth (ε * z) hε
  rw [hHε, hH0, hK0]; ring

/-- Small-$\varepsilon$ Taylor expansion of $\bar H(y + \varepsilon z \nabla d(y))^2$ as
$\varepsilon \to 0^+$ for $y \in \{d = 0\}$. -/
theorem extMeanCurv_sq_normalRay_isBigO (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (z : ℝ) :
    (fun ε : ℝ ↦ extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) ^ 2 -
        (extMeanCurv d y ^ 2 +
          2 * ε * z * extMeanCurv d y * (extMeanCurv d y ^ 2 - 2 * extGaussCurv d y)))
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  set H₀ := extMeanCurv d y
  set A := z * (extMeanCurv d y ^ 2 - 2 * extGaussCurv d y)
  let r : ℝ → ℝ := fun ε ↦ extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) - (H₀ + ε * A)
  have hr : r =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    simpa [r, H₀, A, mul_assoc] using extMeanCurv_normalRay_isBigO hδ hcont hC2 heik hy z
  have h1 := hr.const_mul_left (2 * H₀)
  have h2 : (fun ε : ℝ ↦ 2 * A * (ε * r ε)) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    have hε : (fun ε : ℝ ↦ ε) =O[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ (1 : ℝ) :=
      ((continuousAt_id : ContinuousAt (fun ε : ℝ ↦ ε) 0).tendsto.mono_left
        nhdsWithin_le_nhds).isBigO_one ℝ
    simpa [one_mul] using (hε.mul hr).const_mul_left (2 * A)
  have h3 : (fun ε : ℝ ↦ r ε ^ 2) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
    have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((by fun_prop : Continuous (fun ε : ℝ ↦ ε ^ 2)).continuousAt.tendsto
        (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa [sq, one_mul] using (hr.trans (hsq.isBigO_one ℝ)).mul hr
  have h4 := (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] (0 : ℝ))).const_mul_left (A ^ 2)
  refine (((h1.add h2).add h3).add h4).congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  dsimp only
  have hdecomp : extMeanCurv d (EuclideanGeometry.normalRay d y (ε * z)) = H₀ + ε * A + r ε := by
    simp [r]
  rw [hdecomp]; simp only [H₀, A]; ring

/-- Small-$\varepsilon$ Taylor expansion of $\langle \nabla\bar H, \nabla d \rangle(y +
\varepsilon z \nabla d(y))$ as $\varepsilon \to 0^+$ for $y \in \{d = 0\}$. -/
theorem normalDeriv_extMeanCurv_normalRay_isBigO (hδ : 0 < δ) (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {y : E3} (hy : y ∈ EuclideanGeometry.levelSet d 0) (z : ℝ) :
    (fun ε : ℝ ↦ ⟪gradient (extMeanCurv d) (EuclideanGeometry.normalRay d y (ε * z)),
        gradient d (EuclideanGeometry.normalRay d y (ε * z))⟫_ℝ -
        (extMeanCurv d y ^ 2 - 2 * extGaussCurv d y))
      =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε := by
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hy_tube : y ∈ EuclideanGeometry.openTube d δ := by
    simpa [EuclideanGeometry.mem_openTube_iff, EuclideanGeometry.mem_levelSet_iff.mp hy] using hδ
  obtain ⟨κ₁, κ₂, hH0, hK0, hboth⟩ :=
    exists_principalCurvatures_extCurv_normalRay hδ hcont hC2 heik hy
  have hterm (κ : ℝ) :
      (fun ε : ℝ ↦ κ ^ 2 / (1 - ε * z * κ) ^ 2 - κ ^ 2) =O[𝓝[>] (0 : ℝ)] fun ε : ℝ ↦ ε := by
    have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 / 2 : ℝ) ≤ 1 - ε * z * κ ∧ |ε * z * κ| ≤ 1 := by
      have h1 := (by fun_prop : ContinuousAt (fun ε : ℝ ↦ 1 - ε * z * κ) 0).eventually
        (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1 - 0 * z * κ))
      have h2 := (by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z * κ|) 0).eventually
        (gt_mem_nhds (by norm_num : |0 * z * κ| < (1 : ℝ)))
      exact ((h1.and h2).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ ⟨h.1.le, h.2.le⟩
    refine Asymptotics.isBigO_iff.mpr ⟨12 * |z| * |κ| ^ 3, ?_⟩
    filter_upwards [hhalf] with ε ⟨hε1, hε2⟩
    have hden_pos : 0 < 1 - ε * z * κ := by linarith
    have halg : κ ^ 2 / (1 - ε * z * κ) ^ 2 - κ ^ 2 =
        ε * (z * κ ^ 3 * (2 - ε * z * κ) / (1 - ε * z * κ) ^ 2) := by
      have hne : (1 - ε * z * κ) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
      rw [mul_div_assoc', sub_eq_iff_eq_add, div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]; ring
    rw [halg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul, abs_pow,
      abs_pow, abs_of_pos hden_pos, mul_comm |ε|, div_eq_mul_inv]
    have hnum_le : |2 - ε * z * κ| ≤ 3 := by
      calc |2 - ε * z * κ| ≤ |(2 : ℝ)| + |ε * z * κ| := abs_sub _ _
        _ ≤ 2 + 1 := by rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        _ = 3 := by norm_num
    have hinv_le : ((1 - ε * z * κ) ^ 2)⁻¹ ≤ 4 := by
      have hsq : (1 / 4 : ℝ) ≤ (1 - ε * z * κ) ^ 2 := by nlinarith
      rw [inv_le_comm₀ (pow_pos hden_pos 2) (by norm_num : (0 : ℝ) < 4)]; linarith
    calc |z| * |κ| ^ 3 * |2 - ε * z * κ| * ((1 - ε * z * κ) ^ 2)⁻¹ * |ε|
        ≤ |z| * |κ| ^ 3 * 3 * 4 * |ε| := by gcongr
      _ = 12 * |z| * |κ| ^ 3 * |ε| := by ring
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |ε * z| < δ :=
    nhdsWithin_le_nhds ((by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * z|) 0).eventually
      (gt_mem_nhds (by simpa using hδ)))
  refine ((hterm κ₁).add (hterm κ₂)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hsmall] with ε hε
  have hray_mem : EuclideanGeometry.normalRay d y (ε * z) ∈ EuclideanGeometry.openTube d δ :=
    EuclideanGeometry.normalRay_mem_openTube hcont hC2 heik hy_tube
      (by simpa [EuclideanGeometry.mem_levelSet_iff.mp hy] using hε) (ε * z) right_mem_uIcc
  obtain ⟨-, -, hHε, hKε⟩ := hboth (ε * z) hε
  change κ₁ ^ 2 / (1 - ε * z * κ₁) ^ 2 - κ₁ ^ 2 +
      (κ₂ ^ 2 / (1 - ε * z * κ₂) ^ 2 - κ₂ ^ 2) = _
  rw [inner_gradient_extMeanCurv_normal_eq_sq_sub_two_gauss hcont hC3 heik hray_mem,
    hHε, hKε, hH0, hK0, ← div_pow, ← div_pow]; ring

end ParallelSurfaceCurvature

/-! ### 3. Interfacial coordinate transformation and all 7 exact operator identities -/

section InterfacialCoordinates

/-- Stretched interfacial coordinate map
$\Phi_{d,\varepsilon}(x) = (P_d(x), d(x) / \varepsilon)$. -/
noncomputable def interfacialCoord (d : E3 → ℝ) (ε : ℝ) (x : E3) : E3 × ℝ :=
  (EuclideanGeometry.closestPointMap d x, d x / ε)
lemma interfacialCoord_def (d : E3 → ℝ) (ε : ℝ) (x : E3) :
    interfacialCoord d ε x = (EuclideanGeometry.closestPointMap d x, d x / ε) := rfl
@[simp, grind =]
lemma interfacialCoord_fst (d : E3 → ℝ) (ε : ℝ) (x : E3) :
    (interfacialCoord d ε x).1 = EuclideanGeometry.closestPointMap d x := rfl
@[simp, grind =]
lemma interfacialCoord_snd (d : E3 → ℝ) (ε : ℝ) (x : E3) :
    (interfacialCoord d ε x).2 = d x / ε := rfl

private lemma hasFDerivAt_interfacialCoord {d : E3 → ℝ} {ε : ℝ} {x : E3}
    (hd2 : ContDiffAt ℝ 2 d x) :
    HasFDerivAt (interfacialCoord d ε)
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (EuclideanGeometry.tangentProjMatrix d x -
          d x • EuclideanGeometry.euclideanHessian d x)).prod
        (ε⁻¹ • innerSL ℝ (gradient d x))) x := by
  have h2 : HasFDerivAt (fun y ↦ d y / ε) (ε⁻¹ • innerSL ℝ (gradient d x)) x := by
    rw [show (fun y ↦ d y / ε) = fun y ↦ ε⁻¹ * d y from funext fun y ↦ by rw [div_eq_inv_mul]]
    exact (hasFDerivAt_innerSL_gradient (hd2.differentiableAt (by norm_num))).const_mul ε⁻¹
  exact (EuclideanGeometry.hasFDerivAt_closestPointMap hd2).prodMk h2

private lemma hasFDerivAt_slice_fst {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {q : E3 × ℝ → α} {y₀ : E3} {z₀ : ℝ} (hq : DifferentiableAt ℝ q (y₀, z₀)) :
    HasFDerivAt (fun w : E3 ↦ q (w, z₀))
      ((fderiv ℝ q (y₀, z₀)).comp (ContinuousLinearMap.inl ℝ E3 ℝ)) y₀ :=
  hq.hasFDerivAt.comp y₀ ((hasFDerivAt_id y₀).prodMk (hasFDerivAt_const z₀ y₀))

private lemma hasDerivAt_slice_snd {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {q : E3 × ℝ → α} {y₀ : E3} {z₀ : ℝ} (hq : DifferentiableAt ℝ q (y₀, z₀)) :
    HasDerivAt (fun s : ℝ ↦ q (y₀, s)) (fderiv ℝ q (y₀, z₀) (0, 1)) z₀ :=
  hq.hasFDerivAt.comp_hasDerivAt z₀ ((hasDerivAt_const z₀ y₀).prodMk (hasDerivAt_id' z₀))

private lemma hasFDerivAt_comp_closestPointMap_const {α : Type*} [NormedAddCommGroup α]
    [NormedSpace ℝ α] {d : E3 → ℝ} {ε : ℝ} {x : E3} {q : E3 × ℝ → α}
    (hd2 : ContDiffAt ℝ 2 d x) (hq : DifferentiableAt ℝ q (interfacialCoord d ε x)) :
    HasFDerivAt (fun y : E3 ↦ q (EuclideanGeometry.closestPointMap d y, d x / ε))
      ((fderiv ℝ q (interfacialCoord d ε x)).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (EuclideanGeometry.tangentProjMatrix d x -
            d x • EuclideanGeometry.euclideanHessian d x)).prod 0)) x := by
  have hpair : HasFDerivAt (fun y : E3 ↦ (EuclideanGeometry.closestPointMap d y, d x / ε))
      ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (EuclideanGeometry.tangentProjMatrix d x -
          d x • EuclideanGeometry.euclideanHessian d x)).prod 0) x :=
    (EuclideanGeometry.hasFDerivAt_closestPointMap hd2).prodMk (hasFDerivAt_const (d x / ε) x)
  exact hq.hasFDerivAt.comp (f := fun y : E3 ↦ (EuclideanGeometry.closestPointMap d y, d x / ε))
    x hpair

private lemma gradient_comp_interfacialCoord_aux {d : E3 → ℝ} {ε : ℝ} {x : E3}
    {q : E3 × ℝ → ℝ} (hd2 : ContDiffAt ℝ 2 d x)
    (hq : DifferentiableAt ℝ q (interfacialCoord d ε x)) :
    gradient (q ∘ interfacialCoord d ε) x =
      (ε⁻¹ * deriv (fun s ↦ q (EuclideanGeometry.closestPointMap d x, s)) (d x / ε)) •
        gradient d x +
      gradient (fun y ↦ q (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  have hΦ := hasFDerivAt_interfacialCoord (ε := ε) hd2
  have hcomp : DifferentiableAt ℝ (q ∘ interfacialCoord d ε) x := hq.comp x hΦ.differentiableAt
  have hfst_fd := hasFDerivAt_comp_closestPointMap_const hd2 hq
  have hq_snd : HasDerivAt (fun s ↦ q (EuclideanGeometry.closestPointMap d x, s))
      (fderiv ℝ q (interfacialCoord d ε x) (0, 1)) (d x / ε) := hasDerivAt_slice_snd hq
  apply ext_inner_right ℝ; intro v
  rw [inner_add_left, real_inner_smul_left, ← fderiv_eq_inner_gradient hcomp,
    ← fderiv_eq_inner_gradient hfst_fd.differentiableAt, (hq.hasFDerivAt.comp x hΦ).fderiv,
    hfst_fd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smul_apply,
    innerSL_apply_apply, zero_apply, smul_eq_mul]
  set u := Matrix.toEuclideanCLM (𝕜 := ℝ)
    (EuclideanGeometry.tangentProjMatrix d x - d x • EuclideanGeometry.euclideanHessian d x) v
  have hsplit : (u, ε⁻¹ * ⟪gradient d x, v⟫_ℝ) =
      (ε⁻¹ * ⟪gradient d x, v⟫_ℝ) • ((0 : E3), (1 : ℝ)) + (u, 0) := by ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, hq_snd.deriv]; ring

/-- **Operator Identity 1 (Gradient)**: in stretched interfacial coordinates $(P_d(x),
d(x)/\varepsilon)$,
$$\nabla\bigl(q \circ \Phi_{d,\varepsilon}\bigr)(x)
  = \varepsilon^{-1}\,(\partial_z q)(P_d(x), d(x)/\varepsilon)\,\nabla d(x)
    + \nabla_{S_d}\bigl(y \mapsto q(P_d(y), d(x)/\varepsilon)\bigr)(x).$$ -/
theorem gradient_comp_interfacialCoord {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {q : E3 × ℝ → ℝ} {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ)
    (hq : DifferentiableAt ℝ q (interfacialCoord d ε x)) :
    gradient (q ∘ interfacialCoord d ε) x =
      (ε⁻¹ * deriv (fun s ↦ q (EuclideanGeometry.closestPointMap d x, s)) (d x / ε)) •
        gradient d x +
      EuclideanGeometry.tangentialGrad d
        (fun y ↦ q (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hd2 : ContDiffAt ℝ 2 d x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  rw [gradient_comp_interfacialCoord_aux hd2 hq]
  congr 1
  have hu : DifferentiableAt ℝ (fun y : E3 ↦ q (y, d x / ε))
      (EuclideanGeometry.closestPointMap d x) := (hasFDerivAt_slice_fst hq).differentiableAt
  have hcomp_eq : (fun y ↦ q (EuclideanGeometry.closestPointMap d y, d x / ε)) =
      (fun y : E3 ↦ q (y, d x / ε)) ∘ EuclideanGeometry.closestPointMap d := rfl
  have horth : ⟪gradient d x,
      gradient (fun y ↦ q (EuclideanGeometry.closestPointMap d y, d x / ε)) x⟫_ℝ = 0 := by
    rw [hcomp_eq, real_inner_comm]
    exact EuclideanGeometry.inner_gradient_comp_closestPointMap_gradient_eq_zero hU hC2 heik hx hu
  exact (EuclideanGeometry.tangentialGrad_eq_gradient_of_inner_eq_zero horth).symm

/-- **Operator Identity 2 (Scalar Laplacian)**: in stretched interfacial coordinates on an open
$C^3$ eikonal tube, for any $C^2$ profile $q \colon \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$
at $(P_d(x), d(x)/\varepsilon)$,
$$\Delta\bigl(q \circ \Phi_{d,\varepsilon}\bigr)(x)
  = \varepsilon^{-2}\,\partial_z^2 q(P_d(x), d(x)/\varepsilon)
    - \varepsilon^{-1}\,\bar H(x)\,\partial_z q(P_d(x), d(x)/\varepsilon)
    + \Delta_{S_d}\bigl(y \mapsto q(P_d(y), d(x)/\varepsilon)\bigr)(x).$$ -/
theorem euclideanLaplacian_comp_interfacialCoord {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {q : E3 × ℝ → ℝ} {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ)
    (hq : ContDiffAt ℝ 2 q (interfacialCoord d ε x)) :
    euclideanLaplacian (q ∘ interfacialCoord d ε) x =
      (ε⁻¹) ^ 2 *
          deriv (fun s ↦ deriv (fun u ↦ q (EuclideanGeometry.closestPointMap d x, u)) s)
            (d x / ε) -
        ε⁻¹ * extMeanCurv d x *
          deriv (fun s ↦ q (EuclideanGeometry.closestPointMap d x, s)) (d x / ε) +
        EuclideanGeometry.surfaceLaplacian d
          (fun y ↦ q (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ) := hC3.of_le (by norm_num)
  have hd2 : ContDiffAt ℝ 2 d x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  set y₀ := EuclideanGeometry.closestPointMap d x
  set z₀ := d x / ε
  let qz : E3 × ℝ → ℝ := fun r ↦ fderiv ℝ q r (0, 1)
  have hqz_diff : DifferentiableAt ℝ qz (interfacialCoord d ε x) :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : E3), (1 : ℝ))).contDiff.contDiffAt.comp _
      (hq.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hP_diff := EuclideanGeometry.differentiableAt_closestPointMap hd2
  have hΦ_fd := hasFDerivAt_interfacialCoord (ε := ε) hd2
  have hq_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q (interfacialCoord d ε y) :=
    hΦ_fd.differentiableAt.continuousAt.tendsto
      ((hq.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num))
  let g_y : E3 × ℝ → E3 := fun r ↦
    (InnerProductSpace.toDual ℝ E3).symm
      ((fderiv ℝ q r).comp (ContinuousLinearMap.inl ℝ E3 ℝ))
  have hgy_diff : DifferentiableAt ℝ g_y (interfacialCoord d ε x) := by
    let L1 := (InnerProductSpace.toDual ℝ E3).symm.toLinearIsometry.toContinuousLinearMap
    let L2 : (E3 × ℝ →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ E3 (E3 × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E3 ℝ)
    exact ((L1.comp L2).contDiff.contDiffAt.comp _
      (hq.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  let W : E3 → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦
    EuclideanGeometry.tangentProjMatrix d y - d y • EuclideanGeometry.euclideanHessian d y
  let F_frozen : E3 → E3 := fun y ↦
    EuclideanGeometry.matVecMul (W y) (g_y (EuclideanGeometry.closestPointMap d y, z₀))
  let δg : E3 → E3 := fun y ↦
    g_y (interfacialCoord d ε y) - g_y (EuclideanGeometry.closestPointMap d y, z₀)
  let F_rem : E3 → E3 := fun y ↦ EuclideanGeometry.matVecMul (W y) (δg y)
  have hgrad_slice (y : E3) (z : ℝ) (hqr : DifferentiableAt ℝ q (y, z)) :
      gradient (fun w : E3 ↦ q (w, z)) y = g_y (y, z) := by
    have hfs := hasFDerivAt_slice_fst hqr
    apply ext_inner_right ℝ; intro v
    rw [← fderiv_eq_inner_gradient hfs.differentiableAt, hfs.fderiv]
    change fderiv ℝ q (y, z) (v, 0) =
      ⟪(InnerProductSpace.toDual ℝ E3).symm
        ((fderiv ℝ q (y, z)).comp (ContinuousLinearMap.inl ℝ E3 ℝ)), v⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply]; rfl
  have hgrad_ev : gradient (q ∘ interfacialCoord d ε) =ᶠ[𝓝 x]
      fun y ↦ (ε⁻¹ * qz (interfacialCoord d ε y)) • gradient d y + (F_frozen y + F_rem y) := by
    filter_upwards [hU.mem_nhds hx, hq_ev] with y hy hqy
    have hdy2 : ContDiffAt ℝ 2 d y := (hC2 y hy).contDiffAt (hU.mem_nhds hy)
    have hcomp := EuclideanGeometry.gradient_comp_closestPointMap_eq hdy2
      (hasFDerivAt_slice_fst hqy).differentiableAt
    have htan : gradient (fun w ↦ q (EuclideanGeometry.closestPointMap d w, d y / ε)) y =
        F_frozen y + F_rem y := by
      have h1 : gradient (fun w ↦ q (EuclideanGeometry.closestPointMap d w, d y / ε)) y =
          EuclideanGeometry.matVecMul (W y) (g_y (interfacialCoord d ε y)) := by
        rw [interfacialCoord_def, ← hgrad_slice _ _ hqy]; exact hcomp
      rw [h1]; simp [F_frozen, F_rem, δg, EuclideanGeometry.matVecMul_sub]
    rw [gradient_comp_interfacialCoord_aux hdy2 hqy, (hasDerivAt_slice_snd hqy).deriv, htan]; rfl
  have hgrad_d_diff := differentiableAt_gradient_of_contDiffAt_two hd2
  have hW_diff (i j : Fin 3) : DifferentiableAt ℝ (fun y ↦ W y i j) x := by
    have hP : DifferentiableAt ℝ (fun y ↦ EuclideanGeometry.tangentProjMatrix d y i j) x := by
      rw [show (fun y ↦ EuclideanGeometry.tangentProjMatrix d y i j) =
          fun y ↦ (if i = j then (1 : ℝ) else 0) - gradient d y i * gradient d y j from
        funext fun y ↦ EuclideanGeometry.tangentProjMatrix_apply d y i j]
      exact (differentiableAt_const _).fun_sub
        (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp x hgrad_d_diff).fun_mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp x hgrad_d_diff))
    have hH : DifferentiableAt ℝ (fun y ↦ EuclideanGeometry.euclideanHessian d y i j) x :=
      ((EuclideanGeometry.contDiffOn_euclideanHessian_apply (n := 1) hU hC3 i j x hx).contDiffAt
        (hU.mem_nhds hx)).differentiableAt one_ne_zero
    exact hP.fun_sub ((hd2.differentiableAt (by norm_num)).fun_mul hH)
  have hmatVec_diff {G : E3 → E3} (hG : DifferentiableAt ℝ G x) :
      DifferentiableAt ℝ (fun y ↦ EuclideanGeometry.matVecMul (W y) (G y)) x := by
    have hcoord (i : Fin 3) :
        DifferentiableAt ℝ (fun y ↦ EuclideanGeometry.matVecMul (W y) (G y) i) x := by
      rw [show (fun y ↦ EuclideanGeometry.matVecMul (W y) (G y) i) =
          fun y ↦ ∑ j : Fin 3, W y i j * G y j from
        funext fun y ↦ EuclideanGeometry.matVecMul_apply _ _ i]
      exact DifferentiableAt.fun_sum fun j _ ↦ (hW_diff i j).fun_mul
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp x hG)
    exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      |>.differentiableAt).comp x (differentiableAt_pi.mpr hcoord)
  have hgy_frozen_fd := hasFDerivAt_comp_closestPointMap_const hd2 hgy_diff
  have hδg_fd : HasFDerivAt δg
      ((ε⁻¹ • innerSL ℝ (gradient d x)).smulRight
        (fderiv ℝ g_y (interfacialCoord d ε x) (0, 1))) x := by
    refine ((hgy_diff.hasFDerivAt.comp x hΦ_fd).fun_sub hgy_frozen_fd).congr_fderiv ?_
    ext v
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, zero_apply,
      smul_eq_mul]
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero,
      show ((0 : E3), ε⁻¹ * ⟪gradient d x, v⟫_ℝ) = (ε⁻¹ * ⟪gradient d x, v⟫_ℝ) • ((0 : E3), (1 : ℝ))
        by simp, map_smul]
  have hqz_comp_fd : HasFDerivAt (fun y ↦ ε⁻¹ * qz (interfacialCoord d ε y))
      (ε⁻¹ • (fderiv ℝ qz (interfacialCoord d ε x)).comp
        (fderiv ℝ (interfacialCoord d ε) x)) x := by
    have h1 := (hqz_diff.hasFDerivAt.comp x hΦ_fd.differentiableAt.hasFDerivAt).const_mul ε⁻¹
    exact h1
  have hterm1_diff : DifferentiableAt ℝ
      (fun y ↦ (ε⁻¹ * qz (interfacialCoord d ε y)) • gradient d y) x :=
    hqz_comp_fd.differentiableAt.fun_smul hgrad_d_diff
  have hF_frozen_diff : DifferentiableAt ℝ F_frozen x :=
    hmatVec_diff hgy_frozen_fd.differentiableAt
  have hF_rem_diff : DifferentiableAt ℝ F_rem x := hmatVec_diff hδg_fd.differentiableAt
  have hterm1_div : EuclideanGeometry.euclideanDiv
      (fun y ↦ (ε⁻¹ * qz (interfacialCoord d ε y)) • gradient d y) x =
      (ε⁻¹) ^ 2 * deriv (fun s ↦ deriv (fun u ↦ q (y₀, u)) s) z₀ -
        ε⁻¹ * extMeanCurv d x * deriv (fun s ↦ q (y₀, s)) z₀ := by
    rw [EuclideanGeometry.euclideanDiv_smul hqz_comp_fd.differentiableAt hgrad_d_diff,
      ← euclideanLaplacian_def, ← neg_neg (euclideanLaplacian d x),
      ← extMeanCurv_eq_neg_euclideanLaplacian]
    have hgrad_qz : ⟪gradient (fun y ↦ ε⁻¹ * qz (interfacialCoord d ε y)) x, gradient d x⟫_ℝ =
        (ε⁻¹) ^ 2 * deriv (fun s ↦ deriv (fun u ↦ q (y₀, u)) s) z₀ := by
      rw [← fderiv_eq_inner_gradient hqz_comp_fd.differentiableAt, hqz_comp_fd.fderiv, smul_apply,
        ContinuousLinearMap.comp_apply, hΦ_fd.fderiv, ContinuousLinearMap.prod_apply,
        ← (EuclideanGeometry.hasFDerivAt_closestPointMap hd2).fderiv,
        EuclideanGeometry.fderiv_closestPointMap_gradient_eq_zero hU hC2 heik hx]
      simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, heik.2 x hx,
        one_pow, mul_one, smul_eq_mul]
      rw [show ((0 : E3), ε⁻¹) = ε⁻¹ • ((0 : E3), (1 : ℝ)) by simp, map_smul, smul_eq_mul]
      have hqz_s : (fun s : ℝ ↦ deriv (fun u ↦ q (y₀, u)) s) =ᶠ[𝓝 z₀] fun s ↦ qz (y₀, s) := by
        have hev_s : ∀ᶠ s in 𝓝 z₀, DifferentiableAt ℝ q (y₀, s) :=
          (continuousAt_const.prodMk continuousAt_id).tendsto
            ((hq.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num))
        exact hev_s.mono fun s hs ↦ (hasDerivAt_slice_snd hs).deriv
      have hqz_d : deriv (fun s ↦ qz (y₀, s)) z₀ = fderiv ℝ qz (interfacialCoord d ε x) (0, 1) :=
        (hasDerivAt_slice_snd hqz_diff).deriv
      rw [hqz_s.deriv_eq, hqz_d]; ring
    have hqz0 : deriv (fun s ↦ q (y₀, s)) z₀ = qz (interfacialCoord d ε x) :=
      (hasDerivAt_slice_snd (hq.differentiableAt (by norm_num))).deriv
    rw [hgrad_qz, hqz0]; ring
  have hF_rem_div : EuclideanGeometry.euclideanDiv F_rem x = 0 := by
    have hδg0 : δg x = 0 := by simp [δg, interfacialCoord_def, z₀]
    rw [EuclideanGeometry.euclideanDiv_def]
    have hterm_i (i : Fin 3) :
        fderiv ℝ (fun y ↦ F_rem y i) x (EuclideanSpace.single i 1) =
          ε⁻¹ * (gradient d x i) *
            ∑ j : Fin 3, W x i j * fderiv ℝ g_y (interfacialCoord d ε x) (0, 1) j := by
      have hrew : (fun y ↦ F_rem y i) = fun y ↦ ∑ j : Fin 3, W y i j * δg y j :=
        funext fun y ↦ EuclideanGeometry.matVecMul_apply _ _ i
      have hδg_j (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ δg y j) x :=
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).differentiableAt.comp x hδg_fd.differentiableAt
      rw [hrew, fderiv_fun_sum fun j _ ↦ (hW_diff i j).fun_mul (hδg_j j), sum_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fderiv_fun_mul (hW_diff i j) (hδg_j j), add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, ← EuclideanGeometry.stdBasisVec_def,
        fderiv_coord_eq_proj hδg_fd.differentiableAt j, hδg_fd.fderiv]
      simp only [hδg0, PiLp.zero_apply, zero_mul, add_zero, ContinuousLinearMap.smulRight_apply,
        smul_apply, innerSL_apply_apply, EuclideanGeometry.inner_stdBasisVec_right, PiLp.smul_apply,
        smul_eq_mul]; ring
    simp_rw [hterm_i]
    have hW_symm : (W x).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
        (EuclideanGeometry.tangentProjMatrix_isSymm d x).eq,
        (EuclideanGeometry.euclideanHessian_isSymm hd2).eq]
    have hW_grad : EuclideanGeometry.matVecMul (W x) (gradient d x) = 0 := by
      simp only [W, EuclideanGeometry.sub_matVecMul, EuclideanGeometry.smul_matVecMul,
        EuclideanGeometry.matVecMul_tangentProjMatrix_gradient_eq_zero (heik.2 x hx),
        EuclideanGeometry.matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx,
        smul_zero, sub_self]
    calc ∑ i : Fin 3, ε⁻¹ * gradient d x i *
            ∑ j : Fin 3, W x i j * fderiv ℝ g_y (interfacialCoord d ε x) (0, 1) j
        = ε⁻¹ * ∑ j : Fin 3, (∑ i : Fin 3, W x j i * gradient d x i) *
            fderiv ℝ g_y (interfacialCoord d ε x) (0, 1) j := by
          rw [Finset.mul_sum]
          conv_rhs => arg 2; ext j; rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hW_symm.apply j i]; ring
      _ = ε⁻¹ * ∑ j : Fin 3, EuclideanGeometry.matVecMul (W x) (gradient d x) j *
            fderiv ℝ g_y (interfacialCoord d ε x) (0, 1) j := by
          simp only [EuclideanGeometry.matVecMul_apply]
      _ = 0 := by simp [hW_grad]
  have hF_frozen_ev : F_frozen =ᶠ[𝓝 x] EuclideanGeometry.tangentialGrad d
      (fun y ↦ q (EuclideanGeometry.closestPointMap d y, z₀)) := by
    have hqz0_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ q (EuclideanGeometry.closestPointMap d y, z₀) :=
      (hP_diff.continuousAt.prodMk continuousAt_const).tendsto
        ((hq.eventually (by simp)).mono fun r hr ↦ hr.differentiableAt (by norm_num))
    filter_upwards [hU.mem_nhds hx, hqz0_ev] with y hy hqy
    have hdy2 : ContDiffAt ℝ 2 d y := (hC2 y hy).contDiffAt (hU.mem_nhds hy)
    have hu := (hasFDerivAt_slice_fst hqy).differentiableAt
    have hcomp_eq : (fun w ↦ q (EuclideanGeometry.closestPointMap d w, z₀)) =
        (fun w : E3 ↦ q (w, z₀)) ∘ EuclideanGeometry.closestPointMap d := rfl
    have horth : ⟪gradient d y,
        gradient (fun w ↦ q (EuclideanGeometry.closestPointMap d w, z₀)) y⟫_ℝ = 0 := by
      rw [hcomp_eq, real_inner_comm]
      exact EuclideanGeometry.inner_gradient_comp_closestPointMap_gradient_eq_zero hU hC2 heik hy hu
    rw [EuclideanGeometry.tangentialGrad_eq_gradient_of_inner_eq_zero horth, hcomp_eq,
      EuclideanGeometry.gradient_comp_closestPointMap_eq hdy2 hu,
      hgrad_slice (EuclideanGeometry.closestPointMap d y) z₀ hqy]
  rw [euclideanLaplacian_def, euclideanDiv_congr_eventuallyEq hgrad_ev,
    euclideanDiv_add hterm1_diff (hF_frozen_diff.fun_add hF_rem_diff),
    euclideanDiv_add hF_frozen_diff hF_rem_diff, hterm1_div, hF_rem_div, add_zero,
    euclideanDiv_congr_eventuallyEq hF_frozen_ev, ← EuclideanGeometry.surfaceLaplacian_def]

/-- Time derivative of the evolving closest-point projection $s \mapsto P_{d(s)}(x)$:
$\partial_t P_{d(t)}(x) = V_\nu(t, x)\,\nabla d(t, x) - d(t, x)\,\partial_t(\nabla d)(t, x)$. -/
theorem deriv_time_closestPointMap {d : ℝ → E3 → ℝ} {t : ℝ} {x : E3}
    (hd_t : DifferentiableAt ℝ (fun s ↦ d s x) t)
    (hgrad_t : DifferentiableAt ℝ (fun s ↦ gradient (d s) x) t) :
    deriv (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t =
      normalVelocity d t x • gradient (d t) x -
        d t x • deriv (fun s ↦ gradient (d s) x) t := by
  have hhd := (hasDerivAt_const t x).fun_sub (hd_t.hasDerivAt.fun_smul hgrad_t.hasDerivAt)
  rw [show (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) =
      fun s ↦ x - d s x • gradient (d s) x from
    funext fun s ↦ EuclideanGeometry.closestPointMap_def (d s) x,
    hhd.deriv, normalVelocity_def, zero_sub, neg_add, neg_smul, sub_eq_add_neg, add_comm]

/-- **Operator Identity 3 (Time Derivative)**: for an evolving signed-distance function
$d \colon \mathbb{R} \to \mathbb{R}^3 \to \mathbb{R}$ and time-dependent profile
$q \colon \mathbb{R} \to \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}$,
$$\partial_t\bigl(q(t, P_{d(t)}(x), d(t, x)/\varepsilon)\bigr)
  = (\partial_t q)(t, P_{d(t)}(x), d(t, x)/\varepsilon)
    + \langle \nabla_y q(t, P_{d(t)}(x), d(t, x)/\varepsilon), \partial_t P_{d(t)}(x) \rangle
    - \varepsilon^{-1}\,V_\nu(t, x)\,(\partial_z q)(t, P_{d(t)}(x), d(t, x)/\varepsilon).$$ -/
theorem deriv_time_comp_interfacialCoord {d : ℝ → E3 → ℝ} {q : ℝ → E3 × ℝ → ℝ}
    {ε t : ℝ} {x : E3}
    (hd_t : DifferentiableAt ℝ (fun s ↦ d s x) t)
    (hP_t : DifferentiableAt ℝ (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t)
    (hq : DifferentiableAt ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x)) :
    deriv (fun s ↦ q s (interfacialCoord (d s) ε x)) t =
      deriv (fun s ↦ q s (interfacialCoord (d t) ε x)) t +
        ⟪gradient (fun y ↦ q t (y, d t x / ε)) (EuclideanGeometry.closestPointMap (d t) x),
          deriv (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t⟫_ℝ -
        ε⁻¹ * normalVelocity d t x *
          deriv (fun z ↦ q t (EuclideanGeometry.closestPointMap (d t) x, z)) (d t x / ε) := by
  set y₀ := EuclideanGeometry.closestPointMap (d t) x
  set z₀ := d t x / ε
  set vP := deriv (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t
  set vz := ε⁻¹ * deriv (fun s ↦ d s x) t
  have hz_t : HasDerivAt (fun s ↦ d s x / ε) vz t := by
    rw [show (fun s ↦ d s x / ε) = fun s ↦ ε⁻¹ * d s x from
      funext fun s ↦ by rw [div_eq_inv_mul]]
    exact hd_t.hasDerivAt.const_mul ε⁻¹
  have hcomp : HasDerivAt (fun s ↦ q s (interfacialCoord (d s) ε x))
      (fderiv ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x) ((1 : ℝ), (vP, vz))) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, interfacialCoord (d s) ε x))
        ((1 : ℝ), (vP, vz)) t :=
      (hasDerivAt_id' t).prodMk (hP_t.hasDerivAt.prodMk hz_t)
    exact hq.hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ (s, interfacialCoord (d s) ε x)) t hcurve
  have hqt : HasDerivAt (fun s ↦ q s (interfacialCoord (d t) ε x))
      (fderiv ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x) (1, (0, 0))) t := by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, interfacialCoord (d t) ε x))
        ((1 : ℝ), ((0 : E3), (0 : ℝ))) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t (interfacialCoord (d t) ε x))
    exact hq.hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ (s, interfacialCoord (d t) ε x)) t hcurve
  have hqz : HasDerivAt (fun z ↦ q t (y₀, z))
      (fderiv ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x) (0, (0, 1))) z₀ := by
    have hcurve : HasDerivAt (fun z : ℝ ↦ (t, (y₀, z))) ((0 : ℝ), ((0 : E3), (1 : ℝ))) z₀ :=
      (hasDerivAt_const z₀ t).prodMk ((hasDerivAt_const z₀ y₀).prodMk (hasDerivAt_id' z₀))
    exact hq.hasFDerivAt.comp_hasDerivAt (f := fun z : ℝ ↦ (t, (y₀, z))) z₀ hcurve
  have hqy_pair : HasFDerivAt (fun y : E3 ↦ (t, (y, z₀)))
      ((0 : E3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ))) y₀ :=
    (hasFDerivAt_const t y₀).prodMk ((hasFDerivAt_id y₀).prodMk (hasFDerivAt_const z₀ y₀))
  have hqy : HasFDerivAt (fun y : E3 ↦ q t (y, z₀))
      ((fderiv ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x)).comp
        ((0 : E3 →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ E3).prod (0 : E3 →L[ℝ] ℝ)))) y₀ :=
    hq.hasFDerivAt.comp (f := fun y : E3 ↦ (t, (y, z₀))) y₀ hqy_pair
  have hinner : ⟪gradient (fun y ↦ q t (y, z₀)) y₀, vP⟫_ℝ =
      fderiv ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x) (0, (vP, 0)) := by
    rw [← fderiv_eq_inner_gradient hqy.differentiableAt, hqy.fderiv]; rfl
  have hsplit : ((1 : ℝ), (vP, vz)) =
      ((1 : ℝ), ((0 : E3), (0 : ℝ))) + ((0 : ℝ), (vP, (0 : ℝ))) +
        vz • ((0 : ℝ), ((0 : E3), (1 : ℝ))) := by ext <;> simp
  rw [hcomp.deriv, hsplit, map_add, map_add, map_smul, smul_eq_mul, ← hqt.deriv, ← hinner,
    ← hqz.deriv, normalVelocity_def]
  simp only [vz]; ring

/-- Simplified time derivative when $\nabla_y q(t, P_{d(t)}(x), d(t, x)/\varepsilon)$ is
orthogonal to $\partial_t P_{d(t)}(x)$. -/
theorem deriv_time_comp_interfacialCoord_of_normalExt {d : ℝ → E3 → ℝ} {q : ℝ → E3 × ℝ → ℝ}
    {ε t : ℝ} {x : E3}
    (hd_t : DifferentiableAt ℝ (fun s ↦ d s x) t)
    (hP_t : DifferentiableAt ℝ (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t)
    (hq : DifferentiableAt ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x))
    (hzero : ⟪gradient (fun y ↦ q t (y, d t x / ε)) (EuclideanGeometry.closestPointMap (d t) x),
        deriv (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t⟫_ℝ = 0) :
    deriv (fun s ↦ q s (interfacialCoord (d s) ε x)) t =
      deriv (fun s ↦ q s (interfacialCoord (d t) ε x)) t -
        ε⁻¹ * normalVelocity d t x *
          deriv (fun z ↦ q t (EuclideanGeometry.closestPointMap (d t) x, z)) (d t x / ε) := by
  rw [deriv_time_comp_interfacialCoord hd_t hP_t hq, hzero, add_zero]

/-- On $x \in \{d(t) = 0\}$, if $\nabla_y q(t, x, 0)$ is tangential, the $\partial_t P_{d(t)}(x)$
term drops out of the interfacial time derivative. -/
theorem deriv_time_comp_interfacialCoord_of_mem_levelSet_zero {d : ℝ → E3 → ℝ}
    {q : ℝ → E3 × ℝ → ℝ} {ε t : ℝ} {x : E3}
    (hx0 : x ∈ EuclideanGeometry.levelSet (d t) 0)
    (hd_t : DifferentiableAt ℝ (fun s ↦ d s x) t)
    (hgrad_t : DifferentiableAt ℝ (fun s ↦ gradient (d s) x) t)
    (hq : DifferentiableAt ℝ (Function.uncurry q) (t, interfacialCoord (d t) ε x))
    (htan : ⟪gradient (fun y ↦ q t (y, 0)) x, gradient (d t) x⟫_ℝ = 0) :
    deriv (fun s ↦ q s (interfacialCoord (d s) ε x)) t =
      deriv (fun s ↦ q s (interfacialCoord (d t) ε x)) t -
        ε⁻¹ * normalVelocity d t x * deriv (fun z ↦ q t (x, z)) 0 := by
  have hd0 : d t x = 0 := EuclideanGeometry.mem_levelSet_iff.mp hx0
  have hcp0 := EuclideanGeometry.closestPointMap_of_mem_levelSet_zero hx0
  have hP_t : DifferentiableAt ℝ (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t := by
    rw [show (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) =
        fun s ↦ x - d s x • gradient (d s) x from
      funext fun s ↦ EuclideanGeometry.closestPointMap_def (d s) x]
    exact (differentiableAt_const x).fun_sub (hd_t.fun_smul hgrad_t)
  have hzero : ⟪gradient (fun y ↦ q t (y, d t x / ε)) (EuclideanGeometry.closestPointMap (d t) x),
      deriv (fun s ↦ EuclideanGeometry.closestPointMap (d s) x) t⟫_ℝ = 0 := by
    rw [deriv_time_closestPointMap hd_t hgrad_t, hd0, zero_div, zero_smul, sub_zero, hcp0,
      real_inner_smul_right, htan, mul_zero]
  simpa [hcp0, hd0] using deriv_time_comp_interfacialCoord_of_normalExt hd_t hP_t hq hzero

/-- **Operator Identity 5 (Jacobian Matrix)**: in stretched interfacial coordinates on an open
$C^2$ eikonal tube,
$$\nabla\bigl(v \circ \Phi_{d,\varepsilon}\bigr)(x)
  = \varepsilon^{-1}\,\bigl(\partial_z v(P_d(x), d(x)/\varepsilon) \otimes \nabla d(x)\bigr)
    + \nabla_{S_d}\bigl(y \mapsto v(P_d(y), d(x)/\varepsilon)\bigr)(x).$$ -/
theorem ambientJacobianMat_comp_interfacialCoord {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {v : E3 × ℝ → E3} {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ)
    (hv : DifferentiableAt ℝ v (interfacialCoord d ε x)) :
    ambientJacobianMat (v ∘ interfacialCoord d ε) x =
      ε⁻¹ • EuclideanGeometry.outerProd
          (deriv (fun s ↦ v (EuclideanGeometry.closestPointMap d x, s)) (d x / ε))
          (gradient d x) +
        tangentialJacobian d
          (fun y ↦ v (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  have hv_z : DifferentiableAt ℝ (fun s : ℝ ↦ v (EuclideanGeometry.closestPointMap d x, s))
      (d x / ε) := (hasDerivAt_slice_snd hv).differentiableAt
  ext i j
  have hvi : DifferentiableAt ℝ (fun r : E3 × ℝ ↦ v r i) (interfacialCoord d ε x) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).differentiableAt.comp _ hv
  have hgrad_j := congrArg (fun w : E3 ↦ w j)
    (gradient_comp_interfacialCoord hcont hC2 heik hx hvi)
  simp only [ambientJacobianMat_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    EuclideanGeometry.outerProd_apply, tangentialJacobian_apply]
  simpa only [Function.comp_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    deriv_coord_eq_proj hv_z i, mul_assoc] using hgrad_j

/-- **Operator Identity 4 (Vector Divergence)**: in stretched interfacial coordinates on an open
$C^2$ eikonal tube,
$$\mathrm{div}\bigl(v \circ \Phi_{d,\varepsilon}\bigr)(x)
  = \varepsilon^{-1}\,\langle \partial_z v(P_d(x), d(x)/\varepsilon), \nabla d(x) \rangle
    + \mathrm{div}_{S_d}\bigl(y \mapsto v(P_d(y), d(x)/\varepsilon)\bigr)(x).$$ -/
theorem euclideanDiv_comp_interfacialCoord {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {v : E3 × ℝ → E3} {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ)
    (hv : DifferentiableAt ℝ v (interfacialCoord d ε x)) :
    EuclideanGeometry.euclideanDiv (v ∘ interfacialCoord d ε) x =
      ε⁻¹ * ⟪deriv (fun s ↦ v (EuclideanGeometry.closestPointMap d x, s)) (d x / ε),
          gradient d x⟫_ℝ +
        EuclideanGeometry.tangentialDiv d
          (fun y ↦ v (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hd2 : ContDiffAt ℝ 2 d x := (hC2 x hx).contDiffAt (hU.mem_nhds hx)
  have hcomp_diff : DifferentiableAt ℝ (v ∘ interfacialCoord d ε) x :=
    hv.comp x (hasFDerivAt_interfacialCoord (ε := ε) hd2).differentiableAt
  have hslice_diff := (hasFDerivAt_comp_closestPointMap_const hd2 hv).differentiableAt
  rw [← trace_ambientJacobianMat hcomp_diff,
    ambientJacobianMat_comp_interfacialCoord hcont hC2 heik hx hv,
    Matrix.trace_add, Matrix.trace_smul, EuclideanGeometry.trace_outerProd,
    trace_tangentialJacobian d hslice_diff, smul_eq_mul]

/-- **Operator Identity 6 (Vector Laplacian)**: in stretched interfacial coordinates on an open
$C^3$ eikonal tube, for any $C^2$ vector field $v \colon \mathbb{R}^3 \times \mathbb{R} \to
\mathbb{R}^3$ at $(P_d(x), d(x)/\varepsilon)$,
$$\Delta\bigl(v \circ \Phi_{d,\varepsilon}\bigr)(x)
  = \varepsilon^{-2}\,\partial_z^2 v(P_d(x), d(x)/\varepsilon)
    - \varepsilon^{-1}\,\bar H(x)\,\partial_z v(P_d(x), d(x)/\varepsilon)
    + \Delta_{S_d}\bigl(y \mapsto v(P_d(y), d(x)/\varepsilon)\bigr)(x).$$ -/
theorem euclideanVecLaplacian_comp_interfacialCoord {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC3 : ContDiffOn ℝ 3 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {v : E3 × ℝ → E3} {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ)
    (hv : ContDiffAt ℝ 2 v (interfacialCoord d ε x)) :
    euclideanVecLaplacian (v ∘ interfacialCoord d ε) x =
      ((ε⁻¹) ^ 2) •
          deriv (fun s ↦ deriv (fun u ↦ v (EuclideanGeometry.closestPointMap d x, u)) s)
            (d x / ε) -
        (ε⁻¹ * extMeanCurv d x) •
          deriv (fun s ↦ v (EuclideanGeometry.closestPointMap d x, s)) (d x / ε) +
        surfaceVecLaplacian d
          (fun y ↦ v (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  set y₀ := EuclideanGeometry.closestPointMap d x
  set z₀ := d x / ε
  have hv_line : ContDiffAt ℝ 2 (fun s : ℝ ↦ v (y₀, s)) z₀ :=
    hv.comp z₀ (contDiffAt_const.prodMk contDiffAt_id)
  have hdv_diff : DifferentiableAt ℝ (fun s : ℝ ↦ deriv (fun u ↦ v (y₀, u)) s) z₀ := by
    have hfd1 : ContDiffAt ℝ 1 (fun s : ℝ ↦ fderiv ℝ (fun u ↦ v (y₀, u)) s (1 : ℝ)) z₀ :=
      (ContinuousLinearMap.apply ℝ E3 (1 : ℝ)).contDiff.contDiffAt.comp z₀
        (hv_line.fderiv_right (m := 1) (by norm_num))
    simpa [fderiv_apply_one_eq_deriv] using hfd1.differentiableAt one_ne_zero
  have hv_ev : ∀ᶠ s in 𝓝 z₀, DifferentiableAt ℝ (fun u : ℝ ↦ v (y₀, u)) s :=
    (hv_line.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
  ext i
  have hvi : ContDiffAt ℝ 2 (fun r : E3 × ℝ ↦ v r i) (interfacialCoord d ε x) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.contDiffAt.comp _ hv
  have hlap := euclideanLaplacian_comp_interfacialCoord hcont hC3 heik hx hvi
  have hderiv1 : deriv (fun s ↦ v (y₀, s) i) z₀ = deriv (fun s ↦ v (y₀, s)) z₀ i :=
    deriv_coord_eq_proj (hv_line.differentiableAt (by norm_num)) i
  have hderiv2 : deriv (fun s ↦ deriv (fun u ↦ v (y₀, u) i) s) z₀ =
      deriv (fun s ↦ deriv (fun u ↦ v (y₀, u)) s) z₀ i := by
    have hev : (fun s ↦ deriv (fun u ↦ v (y₀, u) i) s) =ᶠ[𝓝 z₀]
        fun s ↦ deriv (fun u ↦ v (y₀, u)) s i :=
      hv_ev.mono fun s hs ↦ deriv_coord_eq_proj hs i
    rw [hev.deriv_eq, deriv_coord_eq_proj hdv_diff i]
  change euclideanLaplacian (fun y ↦ v (interfacialCoord d ε y) i) x =
    (ε⁻¹) ^ 2 * deriv (fun s ↦ deriv (fun u ↦ v (y₀, u)) s) z₀ i -
      ε⁻¹ * extMeanCurv d x * deriv (fun s ↦ v (y₀, s)) z₀ i +
      EuclideanGeometry.surfaceLaplacian d
        (fun y ↦ v (EuclideanGeometry.closestPointMap d y, z₀) i) x
  rw [← hderiv1, ← hderiv2]; exact hlap

/-- **Operator Identity 7 (Matrix Divergence)**: in stretched interfacial coordinates on an open
$C^2$ eikonal tube, for any $3 \times 3$ matrix field $Q \colon \mathbb{R}^3 \times \mathbb{R} \to
M_3(\mathbb{R})$ differentiable entrywise at $(P_d(x), d(x)/\varepsilon)$,
$$\mathrm{div}\bigl(Q \circ \Phi_{d,\varepsilon}\bigr)(x)
  = \varepsilon^{-1}\,(\partial_z Q)(P_d(x), d(x)/\varepsilon)\,\nabla d(x)
    + \mathrm{div}_{S_d}\bigl(y \mapsto Q(P_d(y), d(x)/\varepsilon)\bigr)(x).$$ -/
theorem matrixDiv_comp_interfacialCoord {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {Q : E3 × ℝ → Matrix (Fin 3) (Fin 3) ℝ} {x : E3} (hx : x ∈ EuclideanGeometry.openTube d δ)
    (hQ : ∀ i j, DifferentiableAt ℝ (fun r ↦ Q r i j) (interfacialCoord d ε x)) :
    matrixDiv (Q ∘ interfacialCoord d ε) x =
      ε⁻¹ • EuclideanGeometry.matVecMul
          (Matrix.of fun i j ↦
            deriv (fun s ↦ Q (EuclideanGeometry.closestPointMap d x, s) i j) (d x / ε))
          (gradient d x) +
        tangentialMatrixDiv d
          (fun y ↦ Q (EuclideanGeometry.closestPointMap d y, d x / ε)) x := by
  let toLp := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  ext i
  let row : E3 × ℝ → E3 := fun r ↦ WithLp.toLp 2 (fun j ↦ Q r i j)
  have hrow_diff : DifferentiableAt ℝ row (interfacialCoord d ε x) :=
    toLp.differentiableAt.comp _ (differentiableAt_pi.mpr fun j ↦ hQ i j)
  have hrow_z : DifferentiableAt ℝ (fun s : ℝ ↦ row (EuclideanGeometry.closestPointMap d x, s))
      (d x / ε) := (hasDerivAt_slice_snd hrow_diff).differentiableAt
  have hdiv := euclideanDiv_comp_interfacialCoord hcont hC2 heik hx hrow_diff
  simp only [matrixDiv_apply, Function.comp_def, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.matVecMul_apply, Matrix.of_apply, tangentialMatrixDiv_apply]
  rw [show EuclideanGeometry.euclideanDiv
      (fun y ↦ WithLp.toLp 2 fun j ↦ Q (interfacialCoord d ε y) i j) x =
      EuclideanGeometry.euclideanDiv (row ∘ interfacialCoord d ε) x from rfl, hdiv,
    PiLp.inner_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← deriv_coord_eq_proj hrow_z j, mul_comm]

end InterfacialCoordinates

/-! ### 4. Curved-surface and flat witnesses -/

section Witnesses

/-- Extended mean curvature of the sphere signed-distance function $d_R(x) = \|x\| - R$ in
$\mathbb{R}^3$ at $x \ne 0$: $\bar H(x) = -2 / \|x\|$. -/
theorem extMeanCurv_sphereSignedDist (R : ℝ) {x : E3} (hx : x ≠ 0) :
    extMeanCurv (EuclideanGeometry.sphereSignedDist R) x = -2 / ‖x‖ := by
  have hnorm : ‖gradient (EuclideanGeometry.sphereSignedDist R) x‖ = 1 :=
    (EuclideanGeometry.isEikonalOn_sphereSignedDist R).2 x hx
  rw [extMeanCurv_def,
    EuclideanGeometry.euclideanHessian_sphereSignedDist_eq_inv_norm_smul_tangentProjMatrix R hx,
    Matrix.trace_smul, EuclideanGeometry.trace_tangentProjMatrix hnorm]
  simp only [smul_eq_mul, Nat.cast_ofNat]; ring

/-- Extended Gaussian curvature of the sphere signed-distance function $d_R(x) = \|x\| - R$ in
$\mathbb{R}^3$ at $x \ne 0$: $\bar K(x) = 1 / \|x\|^2$. -/
theorem extGaussCurv_sphereSignedDist (R : ℝ) {x : E3} (hx : x ≠ 0) :
    extGaussCurv (EuclideanGeometry.sphereSignedDist R) x = 1 / ‖x‖ ^ 2 := by
  have hnorm : ‖gradient (EuclideanGeometry.sphereSignedDist R) x‖ = 1 :=
    (EuclideanGeometry.isEikonalOn_sphereSignedDist R).2 x hx
  rw [extGaussCurv_def,
    EuclideanGeometry.euclideanHessian_sphereSignedDist_eq_inv_norm_smul_tangentProjMatrix R hx,
    Matrix.smul_mul, Matrix.mul_smul, EuclideanGeometry.tangentProjMatrix_mul_self hnorm,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    EuclideanGeometry.trace_tangentProjMatrix hnorm]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hne]; ring

/-- Extended mean curvature of the flat hyperplane signed-distance function `coordSignedDist 2`
in $\mathbb{R}^3$ vanishes identically. -/
@[simp]
theorem extMeanCurv_coordSignedDist (x : E3) :
    extMeanCurv (EuclideanGeometry.coordSignedDist 2) x = 0 := by
  simp [extMeanCurv_def]

/-- Extended Gaussian curvature of the flat hyperplane signed-distance function `coordSignedDist 2`
in $\mathbb{R}^3$ vanishes identically. -/
@[simp]
theorem extGaussCurv_coordSignedDist (x : E3) :
    extGaussCurv (EuclideanGeometry.coordSignedDist 2) x = 0 := by
  simp [extGaussCurv_def]

end Witnesses

end PhaseField
