module

public import PaperLib.Optimization.SelfConcordant.Defs
public import PaperLib.Optimization.SelfConcordant.LewisWeights
public import PaperLib.Optimization.SelfConcordant.PolytopeBarrier
public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# $\ell_p$ Lewis-Weight Potential: Regularity, Estimators, and Exact Derivatives

This module constructs the concrete $\ell_p$ Lewis-weight potential $\phi_p$ and rescaled barrier
$\psi = c \phi_p$ on open polyhedra $P = \{x \in \mathbb{R}^n \mid (Ax)_i > b_i\}$, together
with explicit approximate gradient and Hessian estimators depending solely on $(A, b, p, c, x)$
and an approximate $\ell_p$ Lewis-weight vector $\hat{u}$.

Under standard Lean axioms, we establish $C^3$ regularity on $P$ via the implicit function
theorem, the exact Fréchet derivative of the log-Lewis-weight map
$x \mapsto \log u(A_x, p)$, and exact formulas for the Euclidean gradient $\nabla \phi_p(x)$ and
standard-basis Hessian matrix $\nabla^2 \phi_p(x)$.

## Main declarations

* `Optimization.polytopeSlackMatrix`, `Optimization.injective_mulVec_polytopeSlackMatrix`,
  `Optimization.row_ne_zero_polytopeSlackMatrix`.
* `Optimization.lewisPotential`, `Optimization.lewisPotential_def`,
  `Optimization.lewisPotential_apply_of_mem`, `Optimization.lewisWeightBarrier`.
* `Optimization.approxLewisBarrierGrad`, `Optimization.approxLewisBarrierHessLog`,
  `Optimization.approxLewisBarrierHessHigh`.
* `Optimization.contDiffOn_lewisPotential`,
  `Optimization.hasFDerivAt_log_lpLewisWeight_polytopeSlackMatrix`,
  `Optimization.gradient_lewisPotential`, `Optimization.hessianMat_lewisPotential`.
-/

public section

open Filter InnerProductSpace Set Topology
open scoped Matrix MatrixOrder RealInnerProductSpace

namespace Optimization

/-! ### Slack Matrix, $\ell_p$ Lewis-Weight Potential, and Estimators -/

section CoreDefinitions

/-- Slack-rescaled constraint matrix `A_x = diag(((A *ᵥ x.ofLp) i - b i)⁻¹) * A`. -/
noncomputable def polytopeSlackMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ ((A *ᵥ x.ofLp) i - b i)⁻¹) * A

theorem polytopeSlackMatrix_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    polytopeSlackMatrix A b x =
      Matrix.diagonal (fun i ↦ ((A *ᵥ x.ofLp) i - b i)⁻¹) * A := by rfl

@[simp, grind =]
theorem polytopeSlackMatrix_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) (j : Fin n) :
    polytopeSlackMatrix A b x i j = ((A *ᵥ x.ofLp) i - b i)⁻¹ * A i j := by
  simp [polytopeSlackMatrix, Matrix.diagonal_mul]

/-- At any interior point `x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}`, `polytopeSlackMatrix A b x`
preserves injectivity of matrix-vector multiplication. -/
theorem injective_mulVec_polytopeSlackMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hA : Function.Injective A.mulVec)
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    Function.Injective (polytopeSlackMatrix A b x).mulVec := by
  intro u v huv; apply hA; ext i; have hi := congrFun huv i
  simp only [polytopeSlackMatrix, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hi
  exact mul_left_cancel₀ (inv_ne_zero (sub_pos.mpr (hx i)).ne') hi

/-- At any interior point `x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}`, `polytopeSlackMatrix A b x`
preserves nonvanishing of every row. -/
theorem row_ne_zero_polytopeSlackMatrix {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hrows : ∀ i, A i ≠ 0)
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}) (i : Fin m) :
    polytopeSlackMatrix A b x i ≠ 0 := by
  intro h0; apply hrows i; ext j
  have hij := congrFun h0 j; rw [polytopeSlackMatrix_apply, Pi.zero_apply] at hij
  exact (mul_eq_zero.mp hij).resolve_left (inv_ne_zero (sub_pos.mpr (hx i)).ne')

/-- The $\ell_p$ Lewis-weight potential on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`:
`ϕ_p(x) = (1 / 2) * log det(A_xᵀ diag(u_bar ^ (1 - 2 / p)) A_x) - n * (p - 2) / (2 * p)` inside
the open polyhedron (and `0` outside), for `u_bar = lpLewisWeight (polytopeSlackMatrix A b x) p`.
-/
noncomputable def lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := by
  classical
  exact if ∀ i, b i < (A *ᵥ x.ofLp) i then
    let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
    (1 / 2 : ℝ) * Real.log (Axᵀ * Matrix.diagonal (fun i ↦ u_bar i ^ (1 - 2 / p)) * Ax).det -
      ((n : ℝ) * (p - 2)) / (2 * p)
  else 0

theorem lewisPotential_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (p : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) [Decidable (∀ i, b i < (A *ᵥ x.ofLp) i)] :
    lewisPotential A b p x = if ∀ i, b i < (A *ᵥ x.ofLp) i then
      let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
      (1 / 2 : ℝ) * Real.log (Axᵀ * Matrix.diagonal (fun i ↦ u_bar i ^ (1 - 2 / p)) * Ax).det -
        ((n : ℝ) * (p - 2)) / (2 * p) else 0 := by dsimp [lewisPotential]; congr!

/-- Interior evaluation formula for `lewisPotential A b p` on
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem lewisPotential_apply_of_mem {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    lewisPotential A b p x = let Ax := polytopeSlackMatrix A b x; let u_bar := lpLewisWeight Ax p
      (1 / 2 : ℝ) * Real.log (Axᵀ * Matrix.diagonal (fun i ↦ u_bar i ^ (1 - 2 / p)) * Ax).det -
        ((n : ℝ) * (p - 2)) / (2 * p) := by
  classical rw [lewisPotential_def]; exact ite_eq_left hx

/-- Rescaled $\ell_p$ Lewis-weight barrier `c_scale * lewisPotential A b p x`. -/
noncomputable def lewisWeightBarrier {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := c_scale * lewisPotential A b p x

theorem lewisWeightBarrier_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale : ℝ) :
    lewisWeightBarrier A b p c_scale = fun x ↦ c_scale * lewisPotential A b p x := by rfl

@[simp, grind =]
theorem lewisWeightBarrier_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lewisWeightBarrier A b p c_scale x = c_scale * lewisPotential A b p x := by rfl

/-- Explicit gradient estimator for `lewisWeightBarrier A b p c_scale` computed solely from
`(A, b, c_scale, x)` and an approximate $\ell_p$ Lewis-weight vector `u_hat`. -/
noncomputable def approxLewisBarrierGrad {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin n) := -WithLp.toLp 2 (c_scale • ((polytopeSlackMatrix A b x)ᵀ *ᵥ u_hat))

theorem approxLewisBarrierGrad_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) :
    approxLewisBarrierGrad A b c_scale x u_hat =
      -WithLp.toLp 2 (c_scale • ((polytopeSlackMatrix A b x)ᵀ *ᵥ u_hat)) := by rfl

@[simp, grind =]
theorem approxLewisBarrierGrad_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) (j : Fin n) :
    (approxLewisBarrierGrad A b c_scale x u_hat).ofLp j =
      -(c_scale * ((polytopeSlackMatrix A b x)ᵀ *ᵥ u_hat) j) := by simp [approxLewisBarrierGrad]

/-- Explicit $O(p)$-accurate Hessian estimator for `lewisWeightBarrier A b p c_scale` computed
solely from `(A, b, p, c_scale, δ, x)` and an approximate $\ell_p$ Lewis-weight vector `u_hat`. -/
noncomputable def approxLewisBarrierHessLog {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (p c_scale δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (c_scale * (p + 3) * (1 + δ)) •
    ((polytopeSlackMatrix A b x)ᵀ * Matrix.diagonal u_hat * polytopeSlackMatrix A b x)

theorem approxLewisBarrierHessLog_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) :
    approxLewisBarrierHessLog A b p c_scale δ x u_hat = (c_scale * (p + 3) * (1 + δ)) •
      ((polytopeSlackMatrix A b x)ᵀ * Matrix.diagonal u_hat * polytopeSlackMatrix A b x) := by rfl

@[simp, grind =]
theorem approxLewisBarrierHessLog_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) (j k : Fin n) :
    approxLewisBarrierHessLog A b p c_scale δ x u_hat j k = c_scale * (p + 3) * (1 + δ) *
      ((polytopeSlackMatrix A b x)ᵀ * Matrix.diagonal u_hat * polytopeSlackMatrix A b x) j k := by
  simp [approxLewisBarrierHessLog]

/-- Explicit high-precision Hessian estimator for `lewisWeightBarrier A b p c_scale` computed
solely from `(A, b, p, c_scale, x)` and an approximate $\ell_p$ Lewis-weight vector `u_hat`. -/
noncomputable def approxLewisBarrierHessHigh {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (p c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let α := 2 / (p - 2); let Ax := polytopeSlackMatrix A b x
  let w_hat : Fin m → ℝ := fun i ↦ u_hat i ^ (1 - 2 / p)
  let G_hat := Axᵀ * Matrix.diagonal w_hat * Ax
  let P_hat := Matrix.diagonal (fun i ↦ Real.sqrt (w_hat i)) * Ax * G_hat⁻¹ * Axᵀ *
    Matrix.diagonal (fun i ↦ Real.sqrt (w_hat i))
  let W_hat := Matrix.diagonal u_hat
  let M_hat := (2 * (1 + α) ^ 2) • (W_hat * (P_hat ⊙ P_hat + α • W_hat)⁻¹ * W_hat) -
    (1 + 2 * α) • W_hat
  c_scale • (Axᵀ * M_hat * Ax)

theorem approxLewisBarrierHessHigh_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) :
    approxLewisBarrierHessHigh A b p c_scale x u_hat =
      let α := 2 / (p - 2); let Ax := polytopeSlackMatrix A b x
      let w_hat : Fin m → ℝ := fun i ↦ u_hat i ^ (1 - 2 / p)
      let G_hat := Axᵀ * Matrix.diagonal w_hat * Ax
      let P_hat := Matrix.diagonal (fun i ↦ Real.sqrt (w_hat i)) * Ax * G_hat⁻¹ * Axᵀ *
        Matrix.diagonal (fun i ↦ Real.sqrt (w_hat i))
      let W_hat := Matrix.diagonal u_hat
      let M_hat := (2 * (1 + α) ^ 2) • (W_hat * (P_hat ⊙ P_hat + α • W_hat)⁻¹ * W_hat) -
        (1 + 2 * α) • W_hat
      c_scale • (Axᵀ * M_hat * Ax) := by rfl

@[simp, grind =]
theorem approxLewisBarrierHessHigh_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p c_scale : ℝ) (x : EuclideanSpace ℝ (Fin n)) (u_hat : Fin m → ℝ) (j k : Fin n) :
    approxLewisBarrierHessHigh A b p c_scale x u_hat j k =
      let α := 2 / (p - 2); let Ax := polytopeSlackMatrix A b x
      let w_hat : Fin m → ℝ := fun i ↦ u_hat i ^ (1 - 2 / p)
      let G_hat := Axᵀ * Matrix.diagonal w_hat * Ax
      let P_hat := Matrix.diagonal (fun i ↦ Real.sqrt (w_hat i)) * Ax * G_hat⁻¹ * Axᵀ *
        Matrix.diagonal (fun i ↦ Real.sqrt (w_hat i))
      let W_hat := Matrix.diagonal u_hat
      let M_hat := (2 * (1 + α) ^ 2) • (W_hat * (P_hat ⊙ P_hat + α • W_hat)⁻¹ * W_hat) -
        (1 + 2 * α) • W_hat
      c_scale * (Axᵀ * M_hat * Ax) j k := by rfl

end CoreDefinitions

/-! ### Private Matrix, Weighted Gram, and Projection Helpers -/

section PrivateMatrixAPI

private def lwbGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Aᵀ * Matrix.diagonal w * A

private lemma lwbGram_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (j k : Fin n) : lwbGram A w j k = ∑ i, w i * A i j * A i k := by
  simp only [lwbGram, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma lwbGram_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    (lwbGram A w)ᵀ = lwbGram A w := by simp [lwbGram, Matrix.transpose_mul, Matrix.mul_assoc]

private lemma lwbGram_eq_sum_vecMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    lwbGram A w = ∑ i, w i • Matrix.vecMulVec (A i) (A i) := by
  ext j k; simp only [lwbGram_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma posSemidef_lwbGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lwbGram A w).PosSemidef := by
  simpa only [lwbGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosSemidef.diagonal hw).conjTranspose_mul_mul_same A

private lemma posDef_lwbGram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hA : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i) : (lwbGram A w).PosDef := by
  simpa only [lwbGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.PosDef.diagonal hw).conjTranspose_mul_mul_same hA

private lemma lwb_slackGram_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin m → ℝ) :
    lwbGram (polytopeSlackMatrix A b x) w =
      lwbGram A (fun i ↦ w i * (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹) := by
  ext j k; simp only [lwbGram_apply, polytopeSlackMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [sq, mul_inv]; ring

private noncomputable def lwbProj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * A * (lwbGram A w)⁻¹ * Aᵀ *
    Matrix.diagonal (fun i ↦ Real.sqrt (w i))

private lemma lwbProj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (w : Fin m → ℝ)
    (i j : Fin m) :
    lwbProj A w i j = Real.sqrt (w i) * Real.sqrt (w j) * (A i ⬝ᵥ ((lwbGram A w)⁻¹ *ᵥ A j)) := by
  have hmid : (A * (lwbGram A w)⁻¹ * Aᵀ) i j = A i ⬝ᵥ ((lwbGram A w)⁻¹ *ᵥ A j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
      Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show lwbProj A w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) * (A * (lwbGram A w)⁻¹ * Aᵀ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (w i)) by simp only [lwbProj, Matrix.mul_assoc],
    show ∀ (d : Fin m → ℝ) (M : Matrix (Fin m) (Fin m) ℝ),
      (Matrix.diagonal d * M * Matrix.diagonal d) i j = d i * M i j * d j by
      intro d M; simp [Matrix.mul_apply, Matrix.diagonal_apply], hmid]; ring

private lemma lwbProj_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) : (lwbProj A w).PosSemidef := by
  let C : Matrix (Fin n) (Fin m) ℝ := Aᵀ * Matrix.diagonal (fun i ↦ Real.sqrt (w i))
  exact (show lwbProj A w = Cᴴ * (lwbGram A w)⁻¹ * C by
    simp [lwbProj, C, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.mul_assoc]) ▸ (posSemidef_lwbGram A hw).inv.conjTranspose_mul_mul_same C

end PrivateMatrixAPI

/-! ### Implicit-Function Smoothness, Exact Derivatives, and Hessian Identity -/

section SmoothnessAndDerivatives
open scoped Matrix.Norms.Operator

private noncomputable def lwbRowCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 (A i))

private lemma lwbRowCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin n)) : lwbRowCLM A i x = (A *ᵥ x.ofLp) i := by
  rw [lwbRowCLM, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm, WithLp.ofLp_toLp, Matrix.mulVec]

private noncomputable def lwbSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ := (A *ᵥ x.ofLp) i - b i

private lemma lwbSlack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) : lwbSlack A b i = fun x ↦ lwbRowCLM A i x - b i :=
  funext fun x ↦ by rw [lwbSlack, lwbRowCLM_apply]

private lemma lwb_isOpen_polytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
  rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, b i < (A *ᵥ x.ofLp) i} =
      ⋂ i : Fin m, (fun x ↦ lwbSlack A b i x) ⁻¹' Set.Ioi 0 by ext x; simp [lwbSlack, sub_pos]]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage
    (by rw [lwbSlack_eq]; exact (lwbRowCLM A i).continuous.sub continuous_const)

private lemma hasFDerivAt_lwbSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (lwbSlack A b i) (lwbRowCLM A i) x := by
  rw [lwbSlack_eq]; exact (lwbRowCLM A i).hasFDerivAt.sub_const (b i)

private lemma lwb_slack_lw {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {p : ℝ}
    (hp0 : 0 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) :
    Function.Injective (polytopeSlackMatrix A b x).mulVec ∧
      (∀ i, polytopeSlackMatrix A b x i ≠ 0) ∧
      IsLpLewisWeight (polytopeSlackMatrix A b x) p
        (lpLewisWeight (polytopeSlackMatrix A b x) p) :=
  let hAx := injective_mulVec_polytopeSlackMatrix hA hx
  let hr := row_ne_zero_polytopeSlackMatrix hrows hx
  ⟨hAx, hr, isLpLewisWeight_lpLewisWeight hAx hr hp0⟩

private noncomputable def lwbToE (m : ℕ) : (Fin m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap

private lemma lwbToE_apply_ofLp (m : ℕ) (v : Fin m → ℝ) : (lwbToE m v).ofLp = v := rfl

private noncomputable def lwbMatCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (M *ᵥ v.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul] }

private lemma lwbMatCLM_apply_ofLp {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin m) : (lwbMatCLM M v).ofLp i = (M *ᵥ v.ofLp) i := rfl

private lemma lwbMatCLM_isInvertible_of_posDef {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) : (lwbMatCLM M).IsInvertible := by
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := lwbMatCLM M⁻¹) ?_ ?_ <;>
    (ext v i; simp [lwbMatCLM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M hd, Matrix.nonsing_inv_mul M hd])

private lemma lwbMatCLM_inverse_eq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (lwbMatCLM M).inverse = lwbMatCLM M⁻¹ := by
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  refine ContinuousLinearMap.inverse_eq ?_ ?_ <;>
    (ext v i; simp [lwbMatCLM, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv M hd, Matrix.nonsing_inv_mul M hd])

private noncomputable def lwbWeightGramCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin m → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := lwbGram A
      map_add' := fun _ _ ↦ by ext j k; simp [lwbGram_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        ext j k; simp only [lwbGram_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }

private noncomputable def lwbQuadCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ A i ⬝ᵥ (M *ᵥ A i)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] }

private lemma quad_inv_lwbGram_dir_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (w v : Fin m → ℝ) (i : Fin m) :
    A i ⬝ᵥ (((lwbGram A w)⁻¹ * lwbGram A v * (lwbGram A w)⁻¹) *ᵥ A i) =
      ∑ j : Fin m, (A i ⬝ᵥ ((lwbGram A w)⁻¹ *ᵥ A j)) ^ 2 * v j := by
  have hsymm : (lwbGram A w)⁻¹ᵀ = (lwbGram A w)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, lwbGram_transpose]
  rw [lwbGram_eq_sum_vecMulVec A v, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  congr 1; let u := (lwbGram A w)⁻¹ *ᵥ A j
  have hmat : (lwbGram A w)⁻¹ * Matrix.vecMulVec (A j) (A j) * (lwbGram A w)⁻¹ =
      Matrix.vecMulVec u u := by
    ext r s; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, u, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [show (lwbGram A w)⁻¹ a s = (lwbGram A w)⁻¹ s a from
        congrFun (congrFun hsymm s) a]; ring
  rw [hmat, show ∀ x y z : Fin n → ℝ, Matrix.vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x from fun _ _ _ ↦ by
    ext r; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (A i) u, dotProduct_comm u (A i), sq]

private noncomputable def lwbTau {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    Real.exp (z.ofLp i) * (A i ⬝ᵥ ((lwbGram A (fun j ↦ Real.exp (z.ofLp j)))⁻¹ *ᵥ A i))

private lemma contDiff_lwbExpVec (m : ℕ) :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin m) ↦ fun j : Fin m ↦ Real.exp (z.ofLp j)) :=
  contDiff_pi.mpr fun j ↦ Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma hasFDerivAt_lwbExpVec {m : ℕ} (z : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦ fun j : Fin m ↦ Real.exp (y.ofLp j))
      (ContinuousLinearMap.pi fun j ↦ Real.exp (z.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) z :=
  hasFDerivAt_pi.mpr fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.exp

private lemma contDiffAt_lwbTau {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.mulVec) (z : EuclideanSpace ℝ (Fin m)) :
    ContDiffAt ℝ 3 (lwbTau A) z := by
  have hG_pd := posDef_lwbGram A hA fun j ↦ Real.exp_pos (z.ofLp j)
  have hinv_cd : ContDiffAt ℝ 3 (fun y : EuclideanSpace ℝ (Fin m) ↦
      (lwbGram A (fun j ↦ Real.exp (y.ofLp j)))⁻¹) z := by
    simp_rw [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hG_pd.isUnit.unit).comp z
      (((lwbWeightGramCLM A).contDiff.comp (contDiff_lwbExpVec m)).contDiffAt)
  exact (lwbToE m).contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i ↦
    (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).contDiffAt.mul
      ((lwbQuadCLM A i).contDiff.contDiffAt.comp z hinv_cd))

private lemma hasFDerivAt_lwbTau {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.mulVec) (z : EuclideanSpace ℝ (Fin m)) :
    HasFDerivAt (lwbTau A)
      (lwbMatCLM (Matrix.diagonal (fun i ↦ (lwbTau A z).ofLp i) -
        lwbProj A (fun j ↦ Real.exp (z.ofLp j)) ⊙
          lwbProj A (fun j ↦ Real.exp (z.ofLp j)))) z := by
  let v : Fin m → ℝ := fun j ↦ Real.exp (z.ofLp j)
  have hv_pos : ∀ j, 0 < v j := fun _ ↦ Real.exp_pos _
  have hu := (posDef_lwbGram A hA hv_pos).isUnit
  have hinv_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin m) ↦
      (lwbGram A (fun j ↦ Real.exp (y.ofLp j)))⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin n) (Fin n) ℝ)
        (lwbGram A v)⁻¹ (lwbGram A v)⁻¹).comp
        ((lwbWeightGramCLM A).comp (ContinuousLinearMap.pi fun j ↦
          v j • EuclideanSpace.proj (𝕜 := ℝ) j))) z := by
    have hcomp := (hasFDerivAt_ringInverse hu.unit).comp z
      ((lwbWeightGramCLM A).hasFDerivAt.comp z (hasFDerivAt_lwbExpVec z))
    rw [show (↑hu.unit⁻¹ : Matrix (Fin n) (Fin n) ℝ) = (lwbGram A v)⁻¹ by
      rw [← Ring.inverse_unit hu.unit, IsUnit.unit_spec, Matrix.nonsing_inv_eq_ringInverse]]
      at hcomp
    exact hcomp.congr_of_eventuallyEq
      (EventuallyEq.of_eq (funext fun _ ↦ Matrix.nonsing_inv_eq_ringInverse _))
  refine ((lwbToE m).hasFDerivAt.comp z (hasFDerivAt_pi.mpr fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.exp.mul
      ((lwbQuadCLM A i).hasFDerivAt.comp z hinv_fd))).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_); ext i
  have hquad_dir : ((lwbQuadCLM A i) ((-ContinuousLinearMap.mulLeftRight ℝ _
      (lwbGram A v)⁻¹ (lwbGram A v)⁻¹) (lwbWeightGramCLM A fun j ↦ v j * h.ofLp j))) =
      -∑ j : Fin m, (A i ⬝ᵥ ((lwbGram A v)⁻¹ *ᵥ A j)) ^ 2 * (v j * h.ofLp j) := by
    change A i ⬝ᵥ (-((lwbGram A v)⁻¹ * lwbGram A (fun j ↦ v j * h.ofLp j) *
      (lwbGram A v)⁻¹) *ᵥ A i) = _
    rw [Matrix.neg_mulVec, dotProduct_neg, quad_inv_lwbGram_dir_eq]
  change v i * ((lwbQuadCLM A i) ((-ContinuousLinearMap.mulLeftRight ℝ _
        (lwbGram A v)⁻¹ (lwbGram A v)⁻¹) (lwbWeightGramCLM A fun j ↦ v j * h.ofLp j))) +
      (A i ⬝ᵥ ((lwbGram A v)⁻¹ *ᵥ A i)) * (v i * h.ofLp i) =
    ((Matrix.diagonal (fun k ↦ (lwbTau A z).ofLp k) - lwbProj A v ⊙ lwbProj A v) *ᵥ h.ofLp) i
  rw [hquad_dir, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal, mul_neg, Finset.mul_sum]
  have hsum : ∑ j, v i * ((A i ⬝ᵥ ((lwbGram A v)⁻¹ *ᵥ A j)) ^ 2 * (v j * h.ofLp j)) =
      ∑ j, (lwbProj A v ⊙ lwbProj A v) i j * h.ofLp j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.hadamard_apply, lwbProj_apply]
      calc v i * ((A i ⬝ᵥ ((lwbGram A v)⁻¹ *ᵥ A j)) ^ 2 * (v j * h.ofLp j))
          = (Real.sqrt (v i) * Real.sqrt (v i)) * (Real.sqrt (v j) * Real.sqrt (v j)) *
              (A i ⬝ᵥ ((lwbGram A v)⁻¹ *ᵥ A j)) ^ 2 * h.ofLp j := by
            rw [Real.mul_self_sqrt (hv_pos i).le, Real.mul_self_sqrt (hv_pos j).le]; ring
        _ = _ := by ring
  rw [hsum]; dsimp only [lwbTau]; rw [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, dotProduct]
  dsimp only [v]; ring

private noncomputable def lwbLogSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ -2 * Real.log (lwbSlack A b i x)

private lemma contDiffAt_lwbLogSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) :
    ContDiffAt ℝ 3 (lwbLogSlack A b) x :=
  (lwbToE m).contDiff.contDiffAt.comp x (contDiffAt_pi.mpr fun i ↦ contDiffAt_const.mul
    ((show ContDiffAt ℝ 3 (lwbSlack A b i) x by
      rw [lwbSlack_eq]; exact ((lwbRowCLM A i).contDiff.sub contDiff_const).contDiffAt).log
      (sub_pos.mpr (hx i)).ne'))

private lemma hasFDerivAt_lwbLogSlack {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) :
    HasFDerivAt (lwbLogSlack A b) (lwbMatCLM ((-2 : ℝ) • polytopeSlackMatrix A b x)) x := by
  refine ((lwbToE m).hasFDerivAt.comp x (hasFDerivAt_pi.mpr fun i ↦ by
    simpa only [smul_smul] using
      ((hasFDerivAt_lwbSlack A b i x).log (sub_pos.mpr (hx i)).ne').const_mul
        (-2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_); ext i
  change (-2 * (lwbSlack A b i x)⁻¹) * lwbRowCLM A i dx =
    (((-2 : ℝ) • polytopeSlackMatrix A b x) *ᵥ dx.ofLp) i
  rw [lwbRowCLM_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct, lwbSlack, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [polytopeSlackMatrix_apply]; ring

private noncomputable def lwbLogImplicit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (α : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (WithLp.toLp 2 fun i ↦ Real.exp ((1 + α) * p.2.ofLp i)) - lwbTau A (p.2 + lwbLogSlack A b p.1)

private lemma lwb_exp_logSlack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i)
    (q : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Real.exp ((q + lwbLogSlack A b x).ofLp i) =
      Real.exp (q.ofLp i) * (((A *ᵥ x.ofLp) i - b i) ^ 2)⁻¹ := by
  rw [WithLp.ofLp_add, Pi.add_apply, lwbLogSlack, Real.exp_add]; congr 1
  change Real.exp (-2 * Real.log (lwbSlack A b i x)) = _
  rw [show (-2 : ℝ) * Real.log (lwbSlack A b i x) = -Real.log (((A *ᵥ x.ofLp) i - b i) ^ 2) by
    rw [Real.log_pow, lwbSlack]; norm_num, Real.exp_neg,
    Real.exp_log (sq_pos_of_pos (sub_pos.mpr (hx i)))]

private lemma lwb_alpha_exps {p : ℝ} (hp : 2 < p) :
    let α := 2 / (p - 2); (1 + α) * (1 - 2 / p) = 1 ∧ (2 / p) * (1 + α) = α := by
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'; have hp0 : p ≠ 0 := by linarith
  dsimp only; constructor <;> (field_simp; ring)

private lemma lwbLogImplicit_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i)
    (q : EuclideanSpace ℝ (Fin m)) :
    lwbLogImplicit A b (2 / (p - 2)) (x, q) = 0 ↔
      IsLpLewisWeight (polytopeSlackMatrix A b x) p
        (fun i ↦ Real.exp ((1 + 2 / (p - 2)) * q.ofLp i)) := by
  let α : ℝ := 2 / (p - 2); obtain ⟨hexp1, hexp2⟩ := lwb_alpha_exps hp
  let Ax := polytopeSlackMatrix A b x
  have hgram : Axᵀ * Matrix.diagonal
      (fun j ↦ (Real.exp ((1 + α) * q.ofLp j)) ^ (1 - 2 / p)) * Ax =
      lwbGram A (fun j ↦ Real.exp ((q + lwbLogSlack A b x).ofLp j)) := by
    rw [show (fun j ↦ (Real.exp ((1 + α) * q.ofLp j)) ^ (1 - 2 / p)) =
        fun j ↦ Real.exp (q.ofLp j) from funext fun j ↦ by
      rw [← Real.exp_mul]; congr 1; linear_combination q.ofLp j * hexp1,
      ← lwbGram, lwb_slackGram_eq]
    congr 1; ext j; exact (lwb_exp_logSlack_eq A b hx q j).symm
  have htau : ∀ i : Fin m, (lwbTau A (q + lwbLogSlack A b x)).ofLp i =
      Real.exp (q.ofLp i) * (Ax i ⬝ᵥ
        ((lwbGram A (fun j ↦ Real.exp ((q + lwbLogSlack A b x).ofLp j)))⁻¹ *ᵥ Ax i)) :=
    fun i ↦ by
      have hrow : Ax i = (((A *ᵥ x.ofLp) i - b i)⁻¹) • A i := by
        ext j; simp [Ax, polytopeSlackMatrix_apply]
      simp only [lwbTau, WithLp.ofLp_toLp, lwb_exp_logSlack_eq A b hx q i, hrow,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; rw [sq, mul_inv]; ring
  have hpow : ∀ i, (Real.exp ((1 + α) * q.ofLp i)) ^ (2 / p) = Real.exp (α * q.ofLp i) :=
    fun i ↦ by rw [← Real.exp_mul]; congr 1; linear_combination q.ofLp i * hexp2
  rw [isLpLewisWeight_iff]
  refine ⟨fun h0 ↦ ⟨fun _ ↦ Real.exp_pos _, fun i ↦ ?_⟩, fun ⟨_, hu⟩ ↦ ?_⟩
  · have hi : Real.exp ((1 + α) * q.ofLp i) - (lwbTau A (q + lwbLogSlack A b x)).ofLp i = 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) h0
    rw [sub_eq_zero, htau i] at hi; rw [hpow i, hgram]
    exact mul_left_cancel₀ (Real.exp_pos _).ne'
      ((show Real.exp ((1 + α) * q.ofLp i) = Real.exp (q.ofLp i) * Real.exp (α * q.ofLp i) by
        rw [← Real.exp_add]; congr 1; ring) ▸ hi)
  · ext i; simp only [lwbLogImplicit, WithLp.ofLp_sub, Pi.sub_apply, PiLp.zero_apply,
      sub_eq_zero, htau i]
    have hi := hu i; rw [hpow i, hgram] at hi; rw [← hi, ← Real.exp_add]; congr 1; ring

private lemma contDiffAt_lwbLogImplicit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (α : ℝ) (hA : Function.Injective A.mulVec)
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hx : ∀ i, b i < (A *ᵥ p.1.ofLp) i) : ContDiffAt ℝ 3 (lwbLogImplicit A b α) p :=
  (((lwbToE m).contDiff.contDiffAt.comp p (contDiffAt_pi.mpr fun i ↦
    (Real.contDiff_exp.comp (contDiff_const.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd))).contDiffAt)).sub
    ((contDiffAt_lwbTau A hA _).comp p
      (contDiffAt_snd.add ((contDiffAt_lwbLogSlack A b hx).comp p contDiffAt_fst))))

private lemma hasFDerivAt_lwbLogImplicit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (α : ℝ) (hA : Function.Injective A.mulVec)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, b i < (A *ᵥ x₀.ofLp) i)
    (q₀ : EuclideanSpace ℝ (Fin m)) :
    let z₀ := q₀ + lwbLogSlack A b x₀
    let D_exp := Matrix.diagonal (fun i ↦ (1 + α) * Real.exp ((1 + α) * q₀.ofLp i))
    let D_tau := Matrix.diagonal (fun i ↦ (lwbTau A z₀).ofLp i) -
      lwbProj A (fun j ↦ Real.exp (z₀.ofLp j)) ⊙ lwbProj A (fun j ↦ Real.exp (z₀.ofLp j))
    HasFDerivAt (lwbLogImplicit A b α)
      ((lwbMatCLM D_exp).comp (ContinuousLinearMap.snd ℝ _ _) -
        (lwbMatCLM D_tau).comp (ContinuousLinearMap.snd ℝ _ _ +
          (lwbMatCLM ((-2 : ℝ) • polytopeSlackMatrix A b x₀)).comp
            (ContinuousLinearMap.fst ℝ _ _))) (x₀, q₀) := by
  dsimp only; let z₀ := q₀ + lwbLogSlack A b x₀
  let D_exp := Matrix.diagonal (fun i ↦ (1 + α) * Real.exp ((1 + α) * q₀.ofLp i))
  have h1 : HasFDerivAt (fun r : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      (WithLp.toLp 2 fun i ↦ Real.exp ((1 + α) * r.2.ofLp i) : EuclideanSpace ℝ (Fin m)))
      ((lwbMatCLM D_exp).comp (ContinuousLinearMap.snd ℝ _ _)) (x₀, q₀) := by
    refine ((lwbToE m).hasFDerivAt.comp (x₀, q₀) (hasFDerivAt_pi.mpr fun i ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (x₀, q₀)
        (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt).const_mul (1 + α)).exp)).congr_fderiv
      (ContinuousLinearMap.ext fun dr ↦ ?_); ext i
    simp [lwbToE, lwbMatCLM, D_exp, Matrix.mulVec_diagonal]; ring
  have harg := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) _).hasFDerivAt.add
    ((hasFDerivAt_lwbLogSlack A b hx₀).comp (x₀, q₀) (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt)
  exact (h1.sub ((hasFDerivAt_lwbTau A hA z₀).comp (x₀, q₀) harg)).congr_of_eventuallyEq
    (EventuallyEq.of_eq rfl)

private noncomputable def lwbLogWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (1 - 2 / p) * Real.log (lpLewisWeight (polytopeSlackMatrix A b x) p i)

private lemma lwbProj_logSlack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) :
    lwbProj A (fun j ↦ Real.exp ((lwbLogWeight A b p x + lwbLogSlack A b x).ofLp j)) =
      lwbProj (polytopeSlackMatrix A b x)
        (fun i ↦ lpLewisWeight (polytopeSlackMatrix A b x) p i ^ (1 - 2 / p)) := by
  let q := lwbLogWeight A b p x; let Ax := polytopeSlackMatrix A b x
  let w_bar : Fin m → ℝ := fun i ↦ lpLewisWeight Ax p i ^ (1 - 2 / p)
  have hu_pos := (lwb_slack_lw (by linarith) hA hrows hx).2.2.pos
  have hv_eq : (fun j ↦ Real.exp ((q + lwbLogSlack A b x).ofLp j)) =
      fun j ↦ w_bar j * (((A *ᵥ x.ofLp) j - b j) ^ 2)⁻¹ := funext fun j ↦ by
    rw [lwb_exp_logSlack_eq A b hx q j]; dsimp only [q, lwbLogWeight, Ax, w_bar]
    rw [Real.rpow_def_of_pos (hu_pos j), mul_comm (Real.log _)]
  ext i j; rw [lwbProj_apply, lwbProj_apply, show lwbGram A _ = lwbGram Ax w_bar by
    rw [hv_eq, ← lwb_slackGram_eq]]
  have hsqrt : ∀ k, Real.sqrt (Real.exp ((q + lwbLogSlack A b x).ofLp k)) =
      Real.sqrt (w_bar k) * ((A *ᵥ x.ofLp) k - b k)⁻¹ := fun k ↦ by
    rw [congrFun hv_eq k, Real.sqrt_mul (Real.rpow_nonneg (hu_pos k).le _), ← inv_pow,
      Real.sqrt_sq (inv_pos.mpr (sub_pos.mpr (hx k))).le]
  have hrow : ∀ k, Ax k = ((A *ᵥ x.ofLp) k - b k)⁻¹ • A k := fun k ↦ by
    ext l; simp [Ax, polytopeSlackMatrix_apply]
  rw [hsqrt i, hsqrt j]
  calc Real.sqrt (w_bar i) * ((A *ᵥ x.ofLp) i - b i)⁻¹ *
        (Real.sqrt (w_bar j) * ((A *ᵥ x.ofLp) j - b j)⁻¹) * (A i ⬝ᵥ ((lwbGram Ax w_bar)⁻¹ *ᵥ A j))
      = Real.sqrt (w_bar i) * Real.sqrt (w_bar j) *
          ((((A *ᵥ x.ofLp) i - b i)⁻¹ • A i) ⬝ᵥ
            ((lwbGram Ax w_bar)⁻¹ *ᵥ (((A *ᵥ x.ofLp) j - b j)⁻¹ • A j))) := by
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
    _ = _ := by rw [← hrow i, ← hrow j]

private lemma lwbTau_logSlack_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, b i < (A *ᵥ x.ofLp) i) (i : Fin m) :
    (lwbTau A (lwbLogWeight A b p x + lwbLogSlack A b x)).ofLp i =
      lpLewisWeight (polytopeSlackMatrix A b x) p i := by
  let α := 2 / (p - 2); have hp0 : 0 < p := by linarith
  have hexp_inv := (lwb_alpha_exps hp).1
  have hu_lw := (lwb_slack_lw hp0 hA hrows hx).2.2
  have hu_eq : (fun k ↦ Real.exp ((1 + α) * (lwbLogWeight A b p x).ofLp k)) =
      lpLewisWeight (polytopeSlackMatrix A b x) p := funext fun k ↦ by
    dsimp only [lwbLogWeight]; rw [← mul_assoc, hexp_inv, one_mul, Real.exp_log (hu_lw.pos k)]
  have hi : Real.exp ((1 + α) * (lwbLogWeight A b p x).ofLp i) -
      (lwbTau A (lwbLogWeight A b p x + lwbLogSlack A b x)).ofLp i = 0 :=
    congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i)
      ((lwbLogImplicit_eq_zero_iff A b hp hx (lwbLogWeight A b p x)).mpr (hu_eq.symm ▸ hu_lw))
  linarith [congrFun hu_eq i]

private lemma lwb_hessCore_posDef {m n : ℕ} (Ax : Matrix (Fin m) (Fin n) ℝ) {p α : ℝ} (hα : 0 < α)
    {u : Fin m → ℝ} (hu : ∀ i, 0 < u i) :
    (lwbProj Ax (fun i ↦ u i ^ (1 - 2 / p)) ⊙ lwbProj Ax (fun i ↦ u i ^ (1 - 2 / p)) +
      α • Matrix.diagonal u).PosDef := by
  have hw_nn : ∀ i, 0 ≤ u i ^ (1 - 2 / p) := fun i ↦ Real.rpow_nonneg (hu i).le _
  rw [add_comm]; exact ((Matrix.PosDef.diagonal hu).smul hα).add_posSemidef
    ((lwbProj_posSemidef Ax hw_nn).hadamard (lwbProj_posSemidef Ax hw_nn))

private lemma contDiffAt_and_hasFDerivAt_lwbLogWeight {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {p : ℝ} (hp : 2 < p)
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ∀ i, b i < (A *ᵥ x₀.ofLp) i) :
    let α := 2 / (p - 2); let Ax₀ := polytopeSlackMatrix A b x₀; let u₀ := lpLewisWeight Ax₀ p
    let P₀ := lwbProj Ax₀ (fun i ↦ u₀ i ^ (1 - 2 / p)); let W₀ := Matrix.diagonal u₀
    ContDiffAt ℝ 3 (lwbLogWeight A b p) x₀ ∧
      HasFDerivAt (lwbLogWeight A b p)
        (lwbMatCLM ((-2 : ℝ) • ((P₀ ⊙ P₀ + α • W₀)⁻¹ * (W₀ - P₀ ⊙ P₀) * Ax₀))) x₀ := by
  dsimp only; let α := 2 / (p - 2); let Ax₀ := polytopeSlackMatrix A b x₀
  let u₀ := lpLewisWeight Ax₀ p; let P₀ := lwbProj Ax₀ (fun i ↦ u₀ i ^ (1 - 2 / p))
  let W₀ := Matrix.diagonal u₀; let q₀ := lwbLogWeight A b p x₀; have hp0 : 0 < p := by linarith
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp); have hexp_inv := (lwb_alpha_exps hp).1
  have hu₀_lw := (lwb_slack_lw hp0 hA hrows hx₀).2.2
  have hu₀_eq : (fun i ↦ Real.exp ((1 + α) * q₀.ofLp i)) = u₀ := funext fun i ↦ by
    dsimp only [q₀, lwbLogWeight, Ax₀, u₀]
    rw [← mul_assoc, hexp_inv, one_mul, Real.exp_log (hu₀_lw.pos i)]
  have hF0 : lwbLogImplicit A b α (x₀, q₀) = 0 :=
    (lwbLogImplicit_eq_zero_iff A b hp hx₀ q₀).mpr (hu₀_eq.symm ▸ hu₀_lw)
  have hcd_F := contDiffAt_lwbLogImplicit A b α hA hx₀ (p := (x₀, q₀))
  have hfd_F := hasFDerivAt_lwbLogImplicit A b α hA hx₀ q₀
  have hDtau : Matrix.diagonal (fun k ↦ (lwbTau A (q₀ + lwbLogSlack A b x₀)).ofLp k) -
      lwbProj A (fun j ↦ Real.exp ((q₀ + lwbLogSlack A b x₀).ofLp j)) ⊙
        lwbProj A (fun j ↦ Real.exp ((q₀ + lwbLogSlack A b x₀).ofLp j)) = W₀ - P₀ ⊙ P₀ := by
    rw [lwbProj_logSlack_eq A b hp hA hrows hx₀]; congr 1; ext j k
    by_cases hjk : j = k
    · subst hjk; simp only [Matrix.diagonal_apply_eq, W₀]
      exact lwbTau_logSlack_eq A b hp hA hrows hx₀ j
    · simp [hjk, W₀]
  have hDq_eq : fderiv ℝ (lwbLogImplicit A b α) (x₀, q₀) ∘L .inr ℝ _ _ =
      lwbMatCLM (P₀ ⊙ P₀ + α • W₀) := by
    rw [hfd_F.fderiv]; refine ContinuousLinearMap.ext fun dq ↦ ?_; ext i
    change (_ *ᵥ dq.ofLp) i - (_ *ᵥ (dq + lwbMatCLM ((-2 : ℝ) • Ax₀) 0).ofLp) i =
      ((P₀ ⊙ P₀ + α • W₀) *ᵥ dq.ofLp) i
    rw [map_zero, add_zero, hDtau]
    simp only [W₀, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_diagonal, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      congrFun hu₀_eq i]; ring
  have hDx_eq : fderiv ℝ (lwbLogImplicit A b α) (x₀, q₀) ∘L .inl ℝ _ _ =
      lwbMatCLM ((2 : ℝ) • ((W₀ - P₀ ⊙ P₀) * Ax₀)) := by
    rw [hfd_F.fderiv]; refine ContinuousLinearMap.ext fun dx ↦ ?_; ext i
    change (_ *ᵥ (0 : EuclideanSpace ℝ (Fin m)).ofLp) i -
        (_ *ᵥ ((0 : EuclideanSpace ℝ (Fin m)) + lwbMatCLM ((-2 : ℝ) • Ax₀) dx).ofLp) i = _
    rw [zero_add, show (0 : EuclideanSpace ℝ (Fin m)).ofLp = 0 from rfl, Matrix.mulVec_zero,
      Pi.zero_apply, zero_sub, hDtau]
    change -((W₀ - P₀ ⊙ P₀) *ᵥ (((-2 : ℝ) • Ax₀) *ᵥ dx.ofLp)) i =
      (((2 : ℝ) • ((W₀ - P₀ ⊙ P₀) * Ax₀)) *ᵥ dx.ofLp) i
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    simp [Pi.smul_apply]
  have hB₀_pd := lwb_hessCore_posDef Ax₀ (p := p) hα hu₀_lw.pos
  have hInv : (fderiv ℝ (lwbLogImplicit A b α) (x₀, q₀) ∘L .inr ℝ _ _).IsInvertible :=
    hDq_eq ▸ lwbMatCLM_isInvertible_of_posDef hB₀_pd
  have hp3 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  let g := hcd_F.implicitFunction hp3 hInv
  have hev_eq : lwbLogWeight A b p =ᶠ[𝓝 x₀] g := by
    filter_upwards [(lwb_isOpen_polytope A b).mem_nhds hx₀,
      hcd_F.eventually_apply_implicitFunction hp3 hInv] with x hx hFx
    obtain ⟨hAx, hrx, _⟩ := lwb_slack_lw hp0 hA hrows hx
    have heq_u := eq_lpLewisWeight_of_isLpLewisWeight hAx hrx hp0
      ((lwbLogImplicit_eq_zero_iff A b hp hx (g x)).mp (hF0 ▸ hFx))
    ext i; simp only [lwbLogWeight, WithLp.ofLp_toLp]
    rw [← congrFun heq_u i, Real.log_exp, ← mul_assoc, mul_comm (1 - 2 / p), hexp_inv, one_mul]
  refine ⟨(hcd_F.contDiffAt_implicitFunction hp3 hInv).congr_of_eventuallyEq hev_eq,
    ((hcd_F.hasStrictFDerivAt_implicitFunction hp3 hInv).hasFDerivAt.congr_of_eventuallyEq
      hev_eq).congr_fderiv (ContinuousLinearMap.ext fun dx ↦ ?_)⟩
  rw [hDq_eq, lwbMatCLM_inverse_eq hB₀_pd, hDx_eq]; ext i
  change -((P₀ ⊙ P₀ + α • W₀)⁻¹ *ᵥ (((2 : ℝ) • ((W₀ - P₀ ⊙ P₀) * Ax₀)) *ᵥ dx.ofLp)) i =
    (((-2 : ℝ) • ((P₀ ⊙ P₀ + α • W₀)⁻¹ * (W₀ - P₀ ⊙ P₀) * Ax₀)) *ᵥ dx.ofLp) i
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  simp [Pi.smul_apply, Matrix.mul_assoc]

private lemma lwb_eventuallyEq_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec)
    (hrows : ∀ i, A i ≠ 0) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : ∀ i, b i < (A *ᵥ x₀.ofLp) i) :
    lewisPotential A b p =ᶠ[𝓝 x₀] fun x ↦
      (1 / 2 : ℝ) * Real.log (lwbGram A (fun j ↦
        Real.exp ((lwbLogWeight A b p x + lwbLogSlack A b x).ofLp j))).det -
        ((n : ℝ) * (p - 2)) / (2 * p) := by
  filter_upwards [(lwb_isOpen_polytope A b).mem_nhds hx₀] with x hx
  rw [lewisPotential_apply_of_mem A b p hx]
  have hu_pos := (lwb_slack_lw (by linarith) hA hrows hx).2.2.pos
  have hexp_q : (fun j ↦ lpLewisWeight (polytopeSlackMatrix A b x) p j ^ (1 - 2 / p)) =
      fun j ↦ Real.exp ((lwbLogWeight A b p x).ofLp j) := funext fun j ↦ by
    simp [lwbLogWeight, Real.rpow_def_of_pos (hu_pos j), mul_comm]
  dsimp only; rw [hexp_q, ← lwbGram, lwb_slackGram_eq]
  simp_rw [← lwb_exp_logSlack_eq A b hx (lwbLogWeight A b p x)]

/-- For `2 < p` and full-column-rank `A` with nonzero rows, `lewisPotential A b p` is `C³` on the
open polyhedron `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`. -/
theorem contDiffOn_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0) :
    ContDiffOn ℝ 3 (lewisPotential A b p) {x | ∀ i, b i < (A *ᵥ x.ofLp) i} := by
  intro x₀ hx₀
  let zFun := fun x ↦ lwbLogWeight A b p x + lwbLogSlack A b x
  have hz_cd := (contDiffAt_and_hasFDerivAt_lwbLogWeight A b hp hA hrows hx₀).1.add
    (contDiffAt_lwbLogSlack A b hx₀)
  have hdet_cd := (Matrix.contDiff_det (n := Fin n) (𝕜 := ℝ)).contDiffAt.comp x₀
    ((((lwbWeightGramCLM A).contDiff.comp (contDiff_lwbExpVec m)).contDiffAt).comp x₀ hz_cd)
  have hdet_ne := (posDef_lwbGram A hA fun j ↦ Real.exp_pos ((zFun x₀).ofLp j)).det_pos.ne'
  exact (((contDiffAt_const.mul (hdet_cd.log hdet_ne)).sub contDiffAt_const).congr_of_eventuallyEq
    (lwb_eventuallyEq_lewisPotential A b hp hA hrows hx₀)).contDiffWithinAt

/-- Exact coordinatewise Fréchet derivative of `x ↦ Real.log (lpLewisWeight (Ax) p i)` on the
open polyhedron `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}` for `2 < p`. -/
theorem hasFDerivAt_log_lpLewisWeight_polytopeSlackMatrix {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {p : ℝ} (hp : 2 < p)
    (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) (i : Fin m) :
    let α := 2 / (p - 2); let Ax := polytopeSlackMatrix A b x; let u := lpLewisWeight Ax p
    let w := fun k ↦ u k ^ (1 - 2 / p)
    let P := Matrix.diagonal (fun k ↦ Real.sqrt (w k)) * Ax *
      (Axᵀ * Matrix.diagonal w * Ax)⁻¹ * Axᵀ * Matrix.diagonal (fun k ↦ Real.sqrt (w k))
    let W := Matrix.diagonal u
    let M := (-2 * (1 + α)) • ((P ⊙ P + α • W)⁻¹ * (W - P ⊙ P) * Ax)
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
      Real.log (lpLewisWeight (polytopeSlackMatrix A b y) p i))
      (innerSL ℝ (WithLp.toLp 2 (M i))) x := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have hexp_inv := (lwb_alpha_exps hp).1
  let α := 2 / (p - 2); let Ax := polytopeSlackMatrix A b x; let u := lpLewisWeight Ax p
  let w : Fin m → ℝ := fun k ↦ u k ^ (1 - 2 / p)
  let P₀ := lwbProj Ax w; let W := Matrix.diagonal u
  let M := (-2 * (1 + α)) • ((P₀ ⊙ P₀ + α • W)⁻¹ * (W - P₀ ⊙ P₀) * Ax)
  have hfd := (contDiffAt_and_hasFDerivAt_lwbLogWeight A b hp hA hrows hx).2
  have hlog_fd := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hfd).const_mul (1 + α)
  have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦
      (1 + α) * (lwbLogWeight A b p y).ofLp i) =ᶠ[𝓝 x]
      fun y ↦ Real.log (lpLewisWeight (polytopeSlackMatrix A b y) p i) := by
    filter_upwards [(lwb_isOpen_polytope A b).mem_nhds hx] with y hy
    have hu_pos := (lwb_slack_lw hp0 hA hrows hy).2.2.pos i
    dsimp only [lwbLogWeight]
    rw [← mul_assoc, hexp_inv, one_mul]
  refine (hlog_fd.congr_of_eventuallyEq hev.symm).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm]
  change (1 + α) * (lwbMatCLM ((-2 : ℝ) • ((P₀ ⊙ P₀ + α • W)⁻¹ * (W - P₀ ⊙ P₀) * Ax)) h).ofLp i =
    (M *ᵥ h.ofLp) i
  rw [lwbMatCLM_apply_ofLp]
  simp only [M, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact Euclidean gradient of `lewisPotential A b p` on `{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`:
`∇ϕ_p(x) = -A_xᵀ u_bar` where `u_bar = lpLewisWeight (polytopeSlackMatrix A b x) p`. -/
theorem gradient_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    gradient (lewisPotential A b p) x = -WithLp.toLp 2
      ((polytopeSlackMatrix A b x)ᵀ *ᵥ lpLewisWeight (polytopeSlackMatrix A b x) p) := by
  let α := 2 / (p - 2); have hp0 : 0 < p := by linarith
  have hexp_inv := (lwb_alpha_exps hp).1
  let Ax := polytopeSlackMatrix A b x; let u₀ := lpLewisWeight Ax p
  let P₀ := lwbProj Ax (fun i ↦ u₀ i ^ (1 - 2 / p)); let W₀ := Matrix.diagonal u₀
  let Dq := lwbMatCLM ((-2 : ℝ) • ((P₀ ⊙ P₀ + α • W₀)⁻¹ * (W₀ - P₀ ⊙ P₀) * Ax))
  have hq_fd' : HasFDerivAt (lwbLogWeight A b p) Dq x :=
    (contDiffAt_and_hasFDerivAt_lwbLogWeight A b hp hA hrows hx).2
  have hexp_u_at : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, b i < (A *ᵥ y.ofLp) i) →
      ∀ i, Real.exp ((1 + α) * (lwbLogWeight A b p y).ofLp i) =
        lpLewisWeight (polytopeSlackMatrix A b y) p i := fun y hy i ↦ by
    dsimp only [lwbLogWeight]
    rw [← mul_assoc, hexp_inv, one_mul, Real.exp_log ((lwb_slack_lw hp0 hA hrows hy).2.2.pos i)]
  have hsum_dq : ∀ dx : EuclideanSpace ℝ (Fin n), ∑ i : Fin m, u₀ i * (Dq dx).ofLp i = 0 := by
    let S : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ ∑ i : Fin m, Real.exp ((1 + α) * (lwbLogWeight A b p y).ofLp i)
    have hS_fd : HasFDerivAt S
        (∑ i : Fin m, ((1 + α) * u₀ i) • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp Dq)) x :=
      ((HasFDerivAt.sum fun i _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          hq_fd').const_mul (1 + α)).exp).congr_of_eventuallyEq
        (EventuallyEq.of_eq (funext fun y ↦ by simp [S]))).congr_fderiv
        (Finset.sum_congr rfl fun i _ ↦ by ext dx; simp [u₀, Ax, hexp_u_at x hx i]; ring)
    have hS_const : S =ᶠ[𝓝 x] fun _ ↦ (n : ℝ) := by
      filter_upwards [(lwb_isOpen_polytope A b).mem_nhds hx] with y hy
      obtain ⟨hAy, hry, _⟩ := lwb_slack_lw hp0 hA hrows hy
      simp only [S, hexp_u_at y hy]; exact sum_lpLewisWeight hAy hry hp0
    have h0 := hS_fd.unique ((hasFDerivAt_const (n : ℝ) x).congr_of_eventuallyEq hS_const)
    intro dx; have hdx : (∑ i : Fin m, ((1 + α) * u₀ i) •
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp Dq)) dx = 0 := by rw [h0]; rfl
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj,
      smul_eq_mul] at hdx
    have hsum0 : (1 + α) * ∑ i : Fin m, u₀ i * (Dq dx).ofLp i = 0 := by
      rw [Finset.mul_sum, ← hdx]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact (mul_eq_zero.mp hsum0).resolve_left (by linarith [div_pos zero_lt_two (sub_pos.mpr hp)])
  let zFun := fun y ↦ lwbLogWeight A b p y + lwbLogSlack A b y
  let v₀ : Fin m → ℝ := fun j ↦ Real.exp ((zFun x).ofLp j)
  have hG_fd := ((lwbWeightGramCLM A).hasFDerivAt.comp (zFun x)
    (hasFDerivAt_lwbExpVec (zFun x))).comp x (hq_fd'.add (hasFDerivAt_lwbLogSlack A b hx))
  have hpot_fd := ((((Matrix.hasFDerivAt_log_det_of_posDef
    (posDef_lwbGram A hA fun _ ↦ Real.exp_pos _)).comp x hG_fd).const_mul
      (1 / 2 : ℝ)).sub_const (((n : ℝ) * (p - 2)) / (2 * p))).congr_of_eventuallyEq
      (lwb_eventuallyEq_lewisPotential A b hp hA hrows hx)
  refine (hasGradientAt_iff_hasFDerivAt.mpr (hpot_fd.congr_fderiv ?_)).gradient; ext dx
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * ((lwbGram A v₀)⁻¹ *
      lwbGram A (fun i ↦ v₀ i * ((Dq dx).ofLp i + (((-2 : ℝ) • Ax) *ᵥ dx.ofLp) i))).trace =
    ⟪-WithLp.toLp 2 (Axᵀ *ᵥ u₀), dx⟫_ℝ
  have htr : ((lwbGram A v₀)⁻¹ *
      lwbGram A (fun i ↦ v₀ i * ((Dq dx).ofLp i + (((-2 : ℝ) • Ax) *ᵥ dx.ofLp) i))).trace =
      ∑ i : Fin m, u₀ i * ((Dq dx).ofLp i - 2 * (Ax *ᵥ dx.ofLp) i) := by
    rw [lwbGram_eq_sum_vecMulVec A
        (fun i ↦ v₀ i * ((Dq dx).ofLp i + (((-2 : ℝ) • Ax) *ᵥ dx.ofLp) i)),
      Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    dsimp only [u₀, Ax]; rw [← lwbTau_logSlack_eq A b hp hA hrows hx i]
    dsimp only [lwbTau, v₀, zFun]; ring
  rw [htr, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_neg,
    WithLp.ofLp_toLp, dotProduct_neg, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    dotProduct_comm, dotProduct, show ∑ i : Fin m, u₀ i * ((Dq dx).ofLp i - 2 * (Ax *ᵥ dx.ofLp) i)
      = (∑ i : Fin m, u₀ i * (Dq dx).ofLp i) - 2 * ∑ i : Fin m, u₀ i * (Ax *ᵥ dx.ofLp) i by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    hsum_dq dx]; ring

/-- Exact standard-basis Hessian matrix of `lewisPotential A b p` on
`{x | ∀ i, b i < (A *ᵥ x.ofLp) i}`: it coincides with `approxLewisBarrierHessHigh` evaluated at
unit scale and the exact $\ell_p$ Lewis weights. -/
theorem hessianMat_lewisPotential {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {p : ℝ} (hp : 2 < p) (hA : Function.Injective A.mulVec) (hrows : ∀ i, A i ≠ 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ {x | ∀ i, b i < (A *ᵥ x.ofLp) i}) :
    hessianMat (lewisPotential A b p) x =
      approxLewisBarrierHessHigh A b p 1 x (lpLewisWeight (polytopeSlackMatrix A b x) p) := by
  let α := 2 / (p - 2); have hp0 : 0 < p := by linarith
  have hα : 0 < α := div_pos zero_lt_two (sub_pos.mpr hp); have hexp_inv := (lwb_alpha_exps hp).1
  let Ax := polytopeSlackMatrix A b x; let u₀ := lpLewisWeight Ax p
  let P₀ := lwbProj Ax (fun i ↦ u₀ i ^ (1 - 2 / p)); let W₀ := Matrix.diagonal u₀
  let B₀ := P₀ ⊙ P₀ + α • W₀
  have hB₀_pd : B₀.PosDef := lwb_hessCore_posDef Ax hα (lwb_slack_lw hp0 hA hrows hx).2.2.pos
  let θ := fun y ↦ (1 + α) • lwbLogWeight A b p y + (1 / 2 : ℝ) • lwbLogSlack A b y
  have hθ_fd : HasFDerivAt θ
      ((1 + α) • lwbMatCLM ((-2 : ℝ) • (B₀⁻¹ * (W₀ - P₀ ⊙ P₀) * Ax)) +
        (1 / 2 : ℝ) • lwbMatCLM ((-2 : ℝ) • Ax)) x :=
    ((contDiffAt_and_hasFDerivAt_lwbLogWeight A b hp hA hrows hx).2.const_smul (1 + α)).add
      ((hasFDerivAt_lwbLogSlack A b hx).const_smul (1 / 2 : ℝ))
  have hθ_exp : ∀ y : EuclideanSpace ℝ (Fin n), (∀ i, b i < (A *ᵥ y.ofLp) i) →
      ∀ i, Real.exp ((θ y).ofLp i) =
        ((A *ᵥ y.ofLp) i - b i)⁻¹ * lpLewisWeight (polytopeSlackMatrix A b y) p i :=
    fun y hy i ↦ by
      simp only [θ, lwbLogWeight, lwbLogSlack, lwbSlack, WithLp.ofLp_add, Pi.add_apply,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Real.exp_add]
      change Real.exp ((1 + α) * ((1 - 2 / p) *
        Real.log (lpLewisWeight (polytopeSlackMatrix A b y) p i))) *
        Real.exp ((1 / 2 : ℝ) * (-2 * Real.log ((A *ᵥ y.ofLp) i - b i))) = _
      rw [← mul_assoc, hexp_inv, one_mul,
        Real.exp_log ((lwb_slack_lw hp0 hA hrows hy).2.2.pos i),
        show (1 / 2 : ℝ) * (-2 * Real.log ((A *ᵥ y.ofLp) i - b i)) =
          -Real.log ((A *ᵥ y.ofLp) i - b i) by ring,
        Real.exp_neg, Real.exp_log (sub_pos.mpr (hy i)), mul_comm]
  have hev_grad : gradient (lewisPotential A b p) =ᶠ[𝓝 x]
      fun y ↦ -(lwbMatCLM Aᵀ (lwbToE m (fun i ↦ Real.exp ((θ y).ofLp i)))) := by
    filter_upwards [(lwb_isOpen_polytope A b).mem_nhds hx] with y hy
    rw [gradient_lewisPotential A b hp hA hrows hy]; ext j
    rw [WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_toLp,
      lwbMatCLM_apply_ofLp, lwbToE_apply_ofLp]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      polytopeSlackMatrix_apply, hθ_exp y hy]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let H := approxLewisBarrierHessHigh A b p 1 x u₀
  have hM_id : W₀ + (2 * (1 + α)) • (W₀ * B₀⁻¹ * (W₀ - P₀ ⊙ P₀)) =
      (2 * (1 + α) ^ 2) • (W₀ * B₀⁻¹ * W₀) - (1 + 2 * α) • W₀ := by
    rw [show W₀ - P₀ ⊙ P₀ = (1 + α) • W₀ - B₀ by
        ext i j; simp [B₀, Matrix.sub_apply, Matrix.add_apply]; ring,
      Matrix.mul_assoc W₀, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.nonsing_inv_mul B₀ (isUnit_iff_ne_zero.mpr hB₀_pd.det_pos.ne'), Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc]
    ext i j; simp [Matrix.add_apply, Matrix.sub_apply]; ring
  have hgrad_fd : HasFDerivAt (gradient (lewisPotential A b p)) (lwbMatCLM H) x := by
    refine (((-((lwbMatCLM Aᵀ).comp (lwbToE m))).hasFDerivAt.comp x
      ((hasFDerivAt_lwbExpVec (θ x)).comp x hθ_fd)).congr_of_eventuallyEq hev_grad).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ ?_)
    let sInv : Fin m → ℝ := fun i ↦ ((A *ᵥ x.ofLp) i - b i)⁻¹
    have hH_eq : H = Axᵀ * (W₀ + (2 * (1 + α)) • (W₀ * B₀⁻¹ * (W₀ - P₀ ⊙ P₀))) * Ax := by
      rw [show H = approxLewisBarrierHessHigh A b p 1 x u₀ from rfl,
        approxLewisBarrierHessHigh_def, one_smul]; exact hM_id ▸ rfl
    ext j
    rw [lwbMatCLM_apply_ofLp, hH_eq, show Axᵀ = Aᵀ * Matrix.diagonal sInv by
        simp [Ax, sInv, polytopeSlackMatrix_def, Matrix.transpose_mul],
      Matrix.mul_assoc Aᵀ (Matrix.diagonal sInv), Matrix.mul_assoc Aᵀ, ← Matrix.mulVec_mulVec,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.comp_apply, WithLp.ofLp_neg, Pi.neg_apply, lwbMatCLM_apply_ofLp,
      lwbToE_apply_ofLp]
    have hvec : (ContinuousLinearMap.pi fun j ↦
          Real.exp ((θ x).ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j)
        (((1 + α) • lwbMatCLM ((-2 : ℝ) • (B₀⁻¹ * (W₀ - P₀ ⊙ P₀) * Ax)) +
          (1 / 2 : ℝ) • lwbMatCLM ((-2 : ℝ) • Ax)) dx) =
        -((Matrix.diagonal sInv *
          (W₀ + (2 * (1 + α)) • (W₀ * B₀⁻¹ * (W₀ - P₀ ⊙ P₀))) * Ax) *ᵥ dx.ofLp) := by
      ext i
      simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, EuclideanSpace.coe_proj,
        smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        lwbMatCLM_apply_ofLp, hθ_exp x hx i, W₀, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul,
        Matrix.mul_add, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.neg_apply, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
      dsimp only [sInv, u₀, Ax]; ring
    rw [congrFun (congrArg (Matrix.mulVec Aᵀ) hvec) j, Matrix.mulVec_neg, Pi.neg_apply, neg_neg]
  have hhess_op := (((contDiffOn_lewisPotential A b hp hA hrows).contDiffAt
    ((lwb_isOpen_polytope A b).mem_nhds hx)).of_le
    (by norm_num)).hasStrictFDerivAt_gradient.hasFDerivAt.unique hgrad_fd
  ext j k
  have hpair := dotProduct_hessianMat_mulVec_eq_inner_hessianOperator (lewisPotential A b p) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  rw [hhess_op, EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
    at hpair
  simpa [H, u₀, Ax, lwbMatCLM, Matrix.mulVec, dotProduct, PiLp.single_apply, Finset.sum_ite_eq']
    using hpair

end SmoothnessAndDerivatives

end Optimization
