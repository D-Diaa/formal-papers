/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.TangentialCalculus.Projector
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tangential Differential Operators and Explicit–Implicit Equivalence

This module develops first- and second-order differential operators of Tangential Differential
Calculus (TDC) on surfaces in $\mathbb{R}^3$: ambient and parameter Fréchet gradients/Jacobians,
the ambient Fréchet Hessian and Schwarz symmetry, implicit and explicit scalar tangential gradients
and their equivalence, directional and covariant vector surface gradients, the Weingarten map and
mean curvature, vector and row-wise tensor surface divergences, Leibniz and contraction-divergence
rules, projector divergence identities, and the $C^2$ implicit, eikonal, and parametrized
Weingarten symmetry theorems.

## Main declarations

* `TangentialCalculus.ambientGrad`, `TangentialCalculus.paramGrad`,
  `TangentialCalculus.ambientJacobian`, `TangentialCalculus.ambientHessian`,
  `TangentialCalculus.transpose_ambientHessian`, `TangentialCalculus.paramJacobian`,
  `TangentialCalculus.metricTensor`,
  `TangentialCalculus.paramGrad_comp_eq_transpose_paramJacobian_mulVec`: Fréchet gradients,
  Jacobians, ambient Hessian $\nabla^2\varphi$ with Schwarz symmetry, first fundamental form
  $\mathbf{G} = \mathbf{J}^\mathrm{T}\mathbf{J}$, and chain rule.
* `TangentialCalculus.scalarTangentialGrad`, `TangentialCalculus.explicitScalarTangentialGrad`,
  `TangentialCalculus.det_metricTensor_eq_dotProduct_crossProduct`,
  `TangentialCalculus.isUnit_metricTensor_of_cross_ne_zero`,
  `TangentialCalculus.jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj`,
  `TangentialCalculus.explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad`: implicit and
  explicit scalar tangential gradients, Lagrange identity, parametric projector factorization
  $\mathbf{J}\mathbf{G}^{-1}\mathbf{J}^\mathrm{T} = \mathbf{P}$, and explicit–implicit equivalence.
* `TangentialCalculus.dirVecSurfaceGrad`, `TangentialCalculus.covVecSurfaceGrad`,
  `TangentialCalculus.weingartenMap`, `TangentialCalculus.meanCurvature`,
  `TangentialCalculus.vecSurfaceDiv`, `TangentialCalculus.tensorSurfaceDiv`: vector surface
  gradients, Weingarten map $\mathbf{H}$, mean curvature $\varkappa = \mathrm{tr}(\mathbf{H})$,
  and vector/tensor surface divergences.
* `TangentialCalculus.vecSurfaceDiv_scalar_mul`,
  `TangentialCalculus.vecSurfaceDiv_transpose_mulVec`,
  `TangentialCalculus.vecSurfaceDiv_mulVec_of_isSymm`,
  `TangentialCalculus.tensorSurfaceDiv_mul_apply`: Leibniz and tensor–vector contraction rules.
* `TangentialCalculus.transpose_weingartenMap_mulVec_normal`,
  `TangentialCalculus.isInPlaneTensor_weingartenMap`,
  `TangentialCalculus.covVecSurfaceGrad_normal_eq_weingartenMap`,
  `TangentialCalculus.tensorSurfaceDiv_normalProj`,
  `TangentialCalculus.tensorSurfaceDiv_tangentProj`: Weingarten in-plane structure and projector
  divergence identities $\mathrm{div}_\Gamma\mathbf{Q} = \varkappa\mathbf{n}$ and
  $\mathrm{div}_\Gamma\mathbf{P} = -\varkappa\mathbf{n}$.
* `TangentialCalculus.differentiableAt_implicitUnitNormal_ambientGrad`,
  `TangentialCalculus.weingartenMap_implicitUnitNormal`,
  `TangentialCalculus.transpose_weingartenMap_implicitUnitNormal`,
  `TangentialCalculus.isWeingartenMatrix_weingartenMap_implicitUnitNormal`,
  `TangentialCalculus.weingartenMap_ambientGrad_eq_ambientHessian`,
  `TangentialCalculus.isWeingartenMatrix_weingartenMap_ambientGrad`,
  `TangentialCalculus.transpose_weingartenMap_of_parametrized`,
  `TangentialCalculus.isWeingartenMatrix_weingartenMap_of_parametrized`: $C^2$ level-set, eikonal,
  and parametrized Weingarten formulas and symmetry ($\mathbf{H}^\mathrm{T} = \mathbf{H}$).
-/

@[expose] public section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology

namespace TangentialCalculus

/-! ### Private differentiability and coordinate helpers -/

section Helpers

private lemma fderiv_apply_eq_dotProduct {k : ℕ} (u : (Fin k → ℝ) → ℝ) (x h : Fin k → ℝ) :
    fderiv ℝ u x h = dotProduct (fun i ↦ fderiv ℝ u x (Pi.single i 1)) h := by
  have hsum : h = ∑ i : Fin k, h i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hsum]
  simp [map_smul, dotProduct, mul_comm]

private lemma fderiv_proj_apply {k : ℕ} {f : (Fin k → ℝ) → (Fin 3 → ℝ)} {x : Fin k → ℝ}
    (hf : DifferentiableAt ℝ f x) (h : Fin k → ℝ) (i : Fin 3) :
    fderiv ℝ f x h i = fderiv ℝ (fun y ↦ f y i) x h := by
  let p : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcomp : fderiv ℝ (fun y ↦ f y i) x = p.comp (fderiv ℝ f x) :=
    (p.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hcomp]; rfl

private lemma dotProduct_self_pos_of_ne_zero' {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    fun h0 ↦ hv (dotProduct_self_eq_zero.mp h0.symm)

private noncomputable def matrixEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm A i j)

private lemma differentiableAt_entry_of_matrix {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : DifferentiableAt ℝ A x) (i j : Fin 3) :
    DifferentiableAt ℝ (fun y ↦ A y i j) x := (matrixEntryCLM i j).differentiableAt.comp x hA

private lemma differentiableAt_row_of_matrix {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : DifferentiableAt ℝ A x) (i : Fin 3) :
    DifferentiableAt ℝ (fun y j ↦ A y i j) x :=
  differentiableAt_pi.mpr fun j ↦ differentiableAt_entry_of_matrix hA i j

private lemma differentiableAt_matrix_of_entries {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 3 → ℝ} (hA : ∀ i j : Fin 3, DifferentiableAt ℝ (fun y ↦ A y i j) x) :
    DifferentiableAt ℝ A x := by
  have heq : A = fun y ↦ ∑ i : Fin 3, ∑ j : Fin 3, A y i j • Matrix.single i j (1 : ℝ) := by
    funext y; ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [heq]; exact DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun j _ ↦ (hA i j).smul_const _

private lemma differentiableAt_normalProj {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hd : DifferentiableAt ℝ nField x) : DifferentiableAt ℝ (fun y ↦ normalProj (nField y)) x :=
  differentiableAt_matrix_of_entries fun i j ↦ by
    simpa only [normalProj_apply] using
      (differentiableAt_pi.mp hd i).fun_mul (differentiableAt_pi.mp hd j)

end Helpers

/-! ### Ambient and parameter Fréchet derivatives and metric tensor -/

section AmbientDerivatives

/-- The ambient Fréchet gradient `∇u(x) : Fin 3 → ℝ` with `i`-th entry
`fderiv ℝ u x (Pi.single i 1)`. -/
noncomputable def ambientGrad (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ fderiv ℝ u x (Pi.single i 1)

theorem ambientGrad_def (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ambientGrad u x = fun i ↦ fderiv ℝ u x (Pi.single i 1) := rfl

@[simp] theorem ambientGrad_apply (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    ambientGrad u x i = fderiv ℝ u x (Pi.single i 1) := rfl

/-- The parameter Fréchet gradient `∇_r û(r) : Fin 2 → ℝ` of `uhat : (Fin 2 → ℝ) → ℝ`. -/
noncomputable def paramGrad (uhat : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun a ↦ fderiv ℝ uhat r (Pi.single a 1)

theorem paramGrad_def (uhat : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → ℝ) :
    paramGrad uhat r = fun a ↦ fderiv ℝ uhat r (Pi.single a 1) := rfl

@[simp] theorem paramGrad_apply (uhat : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → ℝ) (a : Fin 2) :
    paramGrad uhat r a = fderiv ℝ uhat r (Pi.single a 1) := rfl

/-- The ambient Fréchet Jacobian `∇v(x) : Matrix (Fin 3) (Fin 3) ℝ` with `(i, j)` entry
`∂_j v_i(x)`. -/
noncomputable def ambientJacobian (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1)

theorem ambientJacobian_def (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ambientJacobian v x = Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1) := rfl

@[simp] theorem ambientJacobian_apply (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)
    (i j : Fin 3) : ambientJacobian v x i j = fderiv ℝ (fun y ↦ v y i) x (Pi.single j 1) := rfl

/-- The ambient Fréchet Hessian matrix `∇²φ(x) : Matrix (Fin 3) (Fin 3) ℝ` of a scalar field
`φ : (Fin 3 → ℝ) → ℝ`, defined as the ambient Jacobian of `ambientGrad φ` at `x`. -/
noncomputable def ambientHessian (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ambientJacobian (ambientGrad φ) x

theorem ambientHessian_def (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    ambientHessian φ x = ambientJacobian (ambientGrad φ) x := rfl

@[simp] theorem ambientHessian_apply (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    ambientHessian φ x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x (Pi.single j 1) := rfl

/-- The surface parametrization Jacobian `J(r) = Dφ(r) : Matrix (Fin 3) (Fin 2) ℝ`. -/
noncomputable def paramJacobian (φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (r : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i a ↦ fderiv ℝ (fun s ↦ φ s i) r (Pi.single a 1)

theorem paramJacobian_def (φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (r : Fin 2 → ℝ) :
    paramJacobian φ r = Matrix.of fun i a ↦ fderiv ℝ (fun s ↦ φ s i) r (Pi.single a 1) := rfl

@[simp] theorem paramJacobian_apply (φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (r : Fin 2 → ℝ)
    (i : Fin 3) (a : Fin 2) : paramJacobian φ r i a = fderiv ℝ (fun s ↦ φ s i) r (Pi.single a 1) :=
  rfl

/-- The first fundamental form (surface metric tensor) `G = Jᵀ * J` of `J`. -/
def metricTensor (J : Matrix (Fin 3) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Jᵀ * J

theorem metricTensor_def (J : Matrix (Fin 3) (Fin 2) ℝ) : metricTensor J = Jᵀ * J := rfl

@[simp] theorem transpose_metricTensor (J : Matrix (Fin 3) (Fin 2) ℝ) :
    (metricTensor J)ᵀ = metricTensor J := by
  rw [metricTensor_def, transpose_mul, transpose_transpose]

theorem metricTensor_apply (J : Matrix (Fin 3) (Fin 2) ℝ) (a b : Fin 2) :
    metricTensor J a b = dotProduct (fun i ↦ J i a) (fun i ↦ J i b) := by
  simp [metricTensor_def, Matrix.mul_apply, dotProduct]

/-- The Fréchet derivative of `u` acts by dot product with `ambientGrad u x`. -/
theorem fderiv_apply_eq_dotProduct_ambientGrad (u : (Fin 3 → ℝ) → ℝ) (x h : Fin 3 → ℝ) :
    fderiv ℝ u x h = dotProduct (ambientGrad u x) h := fderiv_apply_eq_dotProduct u x h

/-- The Fréchet derivative of `uhat` acts by dot product with `paramGrad uhat r`. -/
theorem fderiv_apply_eq_dotProduct_paramGrad (uhat : (Fin 2 → ℝ) → ℝ) (r h : Fin 2 → ℝ) :
    fderiv ℝ uhat r h = dotProduct (paramGrad uhat r) h := fderiv_apply_eq_dotProduct uhat r h

/-- For differentiable `v`, `fderiv ℝ v x h = ambientJacobian v x *ᵥ h`. -/
theorem fderiv_apply_eq_ambientJacobian_mulVec {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hv : DifferentiableAt ℝ v x) (h : Fin 3 → ℝ) :
    fderiv ℝ v x h = ambientJacobian v x *ᵥ h := by
  ext i; rw [fderiv_proj_apply hv h i, fderiv_apply_eq_dotProduct_ambientGrad]
  simp [mulVec, dotProduct]

/-- For differentiable `φ`, `fderiv ℝ φ r h = paramJacobian φ r *ᵥ h`. -/
theorem fderiv_apply_eq_paramJacobian_mulVec {φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r : Fin 2 → ℝ}
    (hφ : DifferentiableAt ℝ φ r) (h : Fin 2 → ℝ) :
    fderiv ℝ φ r h = paramJacobian φ r *ᵥ h := by
  ext i; rw [fderiv_proj_apply hφ h i, fderiv_apply_eq_dotProduct_paramGrad]
  simp [mulVec, dotProduct]

section AmbientGradRules
variable {u v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}

@[simp] theorem ambientGrad_const (c : ℝ) (x : Fin 3 → ℝ) : ambientGrad (fun _ ↦ c) x = 0 := by
  ext i; simp [ambientGrad_apply]

theorem ambientGrad_eq_of_eventuallyEq (h : u =ᶠ[nhds x] v) :
    ambientGrad u x = ambientGrad v x := by ext i; simp [ambientGrad_apply, h.fderiv_eq]

theorem ambientGrad_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientGrad (fun y ↦ u y + v y) x = ambientGrad u x + ambientGrad v x := by
  ext i; change fderiv ℝ (u + v) x (Pi.single i 1) = _; rw [fderiv_add hu hv]; rfl

theorem ambientGrad_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientGrad (fun y ↦ u y - v y) x = ambientGrad u x - ambientGrad v x := by
  ext i; change fderiv ℝ (u - v) x (Pi.single i 1) = _; rw [fderiv_sub hu hv]; rfl

theorem ambientGrad_smul (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    ambientGrad (fun y ↦ c * u y) x = c • ambientGrad u x := by
  ext i; simpa [ambientGrad_apply, smul_eq_mul] using
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (fderiv_const_mul hu c)

/-- Leibniz product rule for the ambient gradient. -/
theorem ambientGrad_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientGrad (fun y ↦ u y * v y) x = u x • ambientGrad v x + v x • ambientGrad u x := by
  ext i; simpa [ambientGrad_apply, smul_eq_mul, add_comm] using
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (fderiv_fun_mul hu hv)

theorem ambientGrad_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    ambientGrad (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, ambientGrad (f a) x := by
  ext i; simpa [ambientGrad_apply, Finset.sum_apply] using
    congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) (fderiv_fun_sum hf)
end AmbientGradRules

section AmbientJacobianRules
variable {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

@[simp] theorem ambientJacobian_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    ambientJacobian (fun _ ↦ c) x = 0 := by ext i j; simp [ambientJacobian_apply]

@[simp] theorem ambientJacobian_id (x : Fin 3 → ℝ) : ambientJacobian (fun y ↦ y) x = 1 := by
  ext i j
  have hproj : (fun y : Fin 3 → ℝ ↦ y i) = ContinuousLinearMap.proj (R := ℝ) i := rfl
  rw [ambientJacobian_apply, hproj, ContinuousLinearMap.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

theorem ambientJacobian_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientJacobian (fun y ↦ u y + v y) x = ambientJacobian u x + ambientJacobian v x := by
  ext i j; simpa [ambientJacobian_apply, ambientGrad_apply] using
    congrFun (ambientGrad_add (differentiableAt_pi.mp hu i) (differentiableAt_pi.mp hv i)) j

theorem ambientJacobian_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    ambientJacobian (fun y ↦ u y - v y) x = ambientJacobian u x - ambientJacobian v x := by
  ext i j; simpa [ambientJacobian_apply, ambientGrad_apply] using
    congrFun (ambientGrad_sub (differentiableAt_pi.mp hu i) (differentiableAt_pi.mp hv i)) j

theorem ambientJacobian_smul (c : ℝ) (hv : DifferentiableAt ℝ v x) :
    ambientJacobian (fun y ↦ c • v y) x = c • ambientJacobian v x := by
  ext i j; simpa [ambientJacobian_apply, ambientGrad_apply, smul_eq_mul] using
    congrFun (ambientGrad_smul c (differentiableAt_pi.mp hv i)) j

/-- Product rule for the ambient Jacobian of `f • v`. -/
theorem ambientJacobian_scalar_mul {f : (Fin 3 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    ambientJacobian (fun y ↦ f y • v y) x =
      f x • ambientJacobian v x + Matrix.vecMulVec (v x) (ambientGrad f x) := by
  ext i j; simpa [ambientJacobian_apply, ambientGrad_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    using congrFun (ambientGrad_mul hf (differentiableAt_pi.mp hv i)) j
end AmbientJacobianRules

/-- **Chain rule for surface pullbacks**: `∇_r (u ∘ φ)(r) = J(r)ᵀ ∇u(φ(r))`. -/
theorem paramGrad_comp_eq_transpose_paramJacobian_mulVec
    {u : (Fin 3 → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u (φ r)) (hφ : DifferentiableAt ℝ φ r) :
    paramGrad (u ∘ φ) r = (paramJacobian φ r)ᵀ *ᵥ ambientGrad u (φ r) := by
  ext a
  have hcomp : fderiv ℝ (u ∘ φ) r = (fderiv ℝ u (φ r)).comp (fderiv ℝ φ r) :=
    (hu.hasFDerivAt.comp r hφ.hasFDerivAt).fderiv
  rw [paramGrad_apply, hcomp, ContinuousLinearMap.comp_apply,
    fderiv_apply_eq_paramJacobian_mulVec hφ, fderiv_apply_eq_dotProduct_ambientGrad,
    dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]

end AmbientDerivatives

/-! ### Implicit and explicit scalar tangential gradients and equivalence -/

section ScalarTangentialGrad

/-- The implicit scalar tangential gradient `∇_Γ u(x) = P(n) ∇u(x)` with respect to `n`. -/
noncomputable def scalarTangentialGrad (n : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ := tangentProj n *ᵥ ambientGrad u x

theorem scalarTangentialGrad_def (n : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    scalarTangentialGrad n u x = tangentProj n *ᵥ ambientGrad u x := rfl

/-- The explicit parametric scalar tangential gradient `∇_Γ^{expl} û(r) = J G⁻¹ ∇_r û(r)`. -/
noncomputable def explicitScalarTangentialGrad (J : Matrix (Fin 3) (Fin 2) ℝ)
    (uhat : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → ℝ) : Fin 3 → ℝ :=
  J *ᵥ ((metricTensor J)⁻¹ *ᵥ paramGrad uhat r)

theorem explicitScalarTangentialGrad_def (J : Matrix (Fin 3) (Fin 2) ℝ)
    (uhat : (Fin 2 → ℝ) → ℝ) (r : Fin 2 → ℝ) :
    explicitScalarTangentialGrad J uhat r = J *ᵥ ((metricTensor J)⁻¹ *ᵥ paramGrad uhat r) := rfl

@[simp] theorem scalarTangentialGrad_neg_normal (n : Fin 3 → ℝ) (u : (Fin 3 → ℝ) → ℝ)
    (x : Fin 3 → ℝ) : scalarTangentialGrad (-n) u x = scalarTangentialGrad n u x := by
  rw [scalarTangentialGrad_def, scalarTangentialGrad_def, tangentProj_neg]

/-- For a unit normal `n`, `∇_Γ u(x)` is a tangential vector. -/
theorem isTangentialVec_scalarTangentialGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (u : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : IsTangentialVec n (scalarTangentialGrad n u x) :=
  isTangentialVec_tangentProj_mulVec hn (ambientGrad u x)

section ScalarRules
variable (n : Fin 3 → ℝ) {u v : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}

@[simp] theorem scalarTangentialGrad_const (c : ℝ) (x : Fin 3 → ℝ) :
    scalarTangentialGrad n (fun _ ↦ c) x = 0 := by
  rw [scalarTangentialGrad_def, ambientGrad_const, mulVec_zero]

theorem scalarTangentialGrad_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarTangentialGrad n (fun y ↦ u y + v y) x =
      scalarTangentialGrad n u x + scalarTangentialGrad n v x := by
  rw [scalarTangentialGrad_def, ambientGrad_add hu hv, mulVec_add,
    ← scalarTangentialGrad_def, ← scalarTangentialGrad_def]

theorem scalarTangentialGrad_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarTangentialGrad n (fun y ↦ u y - v y) x =
      scalarTangentialGrad n u x - scalarTangentialGrad n v x := by
  rw [scalarTangentialGrad_def, ambientGrad_sub hu hv, mulVec_sub,
    ← scalarTangentialGrad_def, ← scalarTangentialGrad_def]

theorem scalarTangentialGrad_smul (c : ℝ) (hu : DifferentiableAt ℝ u x) :
    scalarTangentialGrad n (fun y ↦ c * u y) x = c • scalarTangentialGrad n u x := by
  rw [scalarTangentialGrad_def, ambientGrad_smul c hu, mulVec_smul, ← scalarTangentialGrad_def]

/-- **Scalar tangential Leibniz rule**: `∇_Γ (u v) = u ∇_Γ v + v ∇_Γ u`. -/
theorem scalarTangentialGrad_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarTangentialGrad n (fun y ↦ u y * v y) x =
      u x • scalarTangentialGrad n v x + v x • scalarTangentialGrad n u x := by
  rw [scalarTangentialGrad_def, ambientGrad_mul hu hv, mulVec_add, mulVec_smul, mulVec_smul,
    ← scalarTangentialGrad_def, ← scalarTangentialGrad_def]
end ScalarRules

/-- **Lagrange determinant identity**: `det (Jᵀ J) = ‖J_{:,0} × J_{:,1}‖²`. -/
theorem det_metricTensor_eq_dotProduct_crossProduct (J : Matrix (Fin 3) (Fin 2) ℝ) :
    (metricTensor J).det =
      dotProduct (crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1))
        (crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1)) := by
  rw [Matrix.det_fin_two, cross_dot_cross, metricTensor_apply, metricTensor_apply,
    metricTensor_apply, metricTensor_apply]

/-- When the tangent columns of `J` have nonzero cross product, `det (metricTensor J) > 0`. -/
theorem det_metricTensor_pos_of_cross_ne_zero {J : Matrix (Fin 3) (Fin 2) ℝ}
    (hJ : crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) ≠ 0) :
    0 < (metricTensor J).det := by
  rw [det_metricTensor_eq_dotProduct_crossProduct]; exact dotProduct_self_pos_of_ne_zero' hJ

/-- When the tangent columns of `J` have nonzero cross product, `metricTensor J` is invertible. -/
theorem isUnit_metricTensor_of_cross_ne_zero {J : Matrix (Fin 3) (Fin 2) ℝ}
    (hJ : crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) ≠ 0) :
    IsUnit (metricTensor J) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr (det_metricTensor_pos_of_cross_ne_zero hJ).ne'

/-- **Parametric projector factorization (general orthogonal unit normal)**: if the tangent columns
of `J` have nonzero cross product and `n` is a unit normal orthogonal to both columns of `J`,
then `J * (metricTensor J)⁻¹ * Jᵀ = tangentProj n`. -/
theorem jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth
    {J : Matrix (Fin 3) (Fin 2) ℝ} {n : Fin 3 → ℝ}
    (hJ : crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) ≠ 0) (hn : IsUnitNormal n)
    (h0 : dotProduct (fun i ↦ J i 0) n = 0) (h1 : dotProduct (fun i ↦ J i 1) n = 0) :
    J * (metricTensor J)⁻¹ * Jᵀ = tangentProj n := by
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ match j with | 0 => J i 0 | 1 => J i 1 | 2 => n i
  have horth : ∀ a : Fin 2, dotProduct (fun i ↦ J i a) n = 0 := fun a ↦ by
    fin_cases a <;> assumption
  have hJTn : Jᵀ *ᵥ n = 0 := by ext a; simpa [mulVec, dotProduct] using horth a
  have hGinvG : (metricTensor J)⁻¹ * metricTensor J = 1 :=
    Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_metricTensor_of_cross_ne_zero hJ))
  have hMJ : J * (metricTensor J)⁻¹ * Jᵀ * J = J := by
    calc J * (metricTensor J)⁻¹ * Jᵀ * J
        = J * ((metricTensor J)⁻¹ * (Jᵀ * J)) := by simp [Matrix.mul_assoc]
      _ = J * (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rw [← metricTensor_def, hGinvG]
      _ = J := Matrix.mul_one J
  have hPJ : tangentProj n * J = J := by
    ext i a
    have hv := congrFun (tangentProj_mulVec n (fun k ↦ J k a)) i
    rw [dotProduct_comm, horth a, zero_smul, sub_zero] at hv
    simpa [Matrix.mul_apply, mulVec, dotProduct] using hv
  have hMn : (J * (metricTensor J)⁻¹ * Jᵀ) *ᵥ n = 0 := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hJTn, mulVec_zero, mulVec_zero]
  have hMB : (J * (metricTensor J)⁻¹ * Jᵀ) * B = tangentProj n * B := by
    ext i j; fin_cases j
    · simpa [B, Matrix.mul_apply] using
        (congrFun (congrFun hMJ i) 0).trans (congrFun (congrFun hPJ i) 0).symm
    · simpa [B, Matrix.mul_apply] using
        (congrFun (congrFun hMJ i) 1).trans (congrFun (congrFun hPJ i) 1).symm
    · simpa [B, Matrix.mul_apply, mulVec, dotProduct] using
        (congrFun hMn i).trans (congrFun (tangentProj_mulVec_self hn) i).symm
  have hBTB : (Bᵀ * B).det = (metricTensor J).det := by
    have hlast : ∀ a : Fin 2, (Bᵀ * B) a.castSucc 2 = 0 ∧ (Bᵀ * B) 2 a.castSucc = 0 := by
      intro a
      have ha := horth a
      have ha' : dotProduct n (fun i ↦ J i a) = 0 := by rw [dotProduct_comm]; exact ha
      fin_cases a <;> exact ⟨by simpa [B, Matrix.mul_apply, dotProduct] using ha,
        by simpa [B, Matrix.mul_apply, dotProduct] using ha'⟩
    have h22 : (Bᵀ * B) 2 2 = 1 := by
      simpa [B, Matrix.mul_apply, dotProduct] using hn.dotProduct_self
    have hblk : ∀ a b : Fin 2, (Bᵀ * B) a.castSucc b.castSucc = metricTensor J a b := by
      intro a b; fin_cases a <;> fin_cases b <;>
        simp [B, metricTensor_apply, Matrix.mul_apply, dotProduct]
    rw [Matrix.det_fin_three, Matrix.det_fin_two, h22,
      show (Bᵀ * B) 0 2 = 0 from (hlast 0).1, show (Bᵀ * B) 1 2 = 0 from (hlast 1).1,
      show (Bᵀ * B) 2 0 = 0 from (hlast 0).2, show (Bᵀ * B) 2 1 = 0 from (hlast 1).2,
      show (Bᵀ * B) 0 0 = metricTensor J 0 0 from hblk 0 0,
      show (Bᵀ * B) 0 1 = metricTensor J 0 1 from hblk 0 1,
      show (Bᵀ * B) 1 0 = metricTensor J 1 0 from hblk 1 0,
      show (Bᵀ * B) 1 1 = metricTensor J 1 1 from hblk 1 1]
    ring
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr fun h0det ↦
    (det_metricTensor_pos_of_cross_ne_zero hJ).ne' <| by
      rw [← hBTB, Matrix.det_mul, Matrix.det_transpose, h0det, mul_zero]
  have hBBinv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hmul := congrArg (· * B⁻¹) hMB
  rw [Matrix.mul_assoc (J * (metricTensor J)⁻¹ * Jᵀ), Matrix.mul_assoc (tangentProj n),
    hBBinv, Matrix.mul_one, Matrix.mul_one] at hmul
  exact hmul

/-- **Parametric projector factorization**: for regular `J` with nonzero column cross product,
`J * (metricTensor J)⁻¹ * Jᵀ = tangentProj (explicitUnitNormal J)`. -/
theorem jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj
    {J : Matrix (Fin 3) (Fin 2) ℝ}
    (hJ : crossProduct (fun i ↦ J i 0) (fun i ↦ J i 1) ≠ 0) :
    J * (metricTensor J)⁻¹ * Jᵀ = tangentProj (explicitUnitNormal J) :=
  jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth hJ
    (isUnitNormal_explicitUnitNormal hJ) (dotProduct_col0_explicitUnitNormal J)
    (dotProduct_col1_explicitUnitNormal J)

/-- **Explicit–implicit tangential gradient equivalence**: for differentiable `u` and regular `φ`,
the explicit parametric gradient of `u ∘ φ` equals the implicit ambient tangential gradient of `u`
at `φ r` for any unit normal `n` orthogonal to both columns of `paramJacobian φ r`. -/
theorem explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad
    {u : (Fin 3 → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r : Fin 2 → ℝ} {n : Fin 3 → ℝ}
    (hu : DifferentiableAt ℝ u (φ r)) (hφ : DifferentiableAt ℝ φ r)
    (hJ : crossProduct (fun i ↦ paramJacobian φ r i 0) (fun i ↦ paramJacobian φ r i 1) ≠ 0)
    (hn : IsUnitNormal n)
    (h0 : dotProduct (fun i ↦ paramJacobian φ r i 0) n = 0)
    (h1 : dotProduct (fun i ↦ paramJacobian φ r i 1) n = 0) :
    explicitScalarTangentialGrad (paramJacobian φ r) (u ∘ φ) r =
      scalarTangentialGrad n u (φ r) := by
  rw [explicitScalarTangentialGrad_def, paramGrad_comp_eq_transpose_paramJacobian_mulVec hu hφ,
    mulVec_mulVec, mulVec_mulVec,
    jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj_of_orth hJ hn h0 h1,
    scalarTangentialGrad_def]

/-- Explicit–implicit tangential gradient equivalence specialized to `explicitUnitNormal`. -/
theorem explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad_explicitUnitNormal
    {u : (Fin 3 → ℝ) → ℝ} {φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r : Fin 2 → ℝ}
    (hu : DifferentiableAt ℝ u (φ r)) (hφ : DifferentiableAt ℝ φ r)
    (hJ : crossProduct (fun i ↦ paramJacobian φ r i 0) (fun i ↦ paramJacobian φ r i 1) ≠ 0) :
    explicitScalarTangentialGrad (paramJacobian φ r) (u ∘ φ) r =
      scalarTangentialGrad (explicitUnitNormal (paramJacobian φ r)) u (φ r) :=
  explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad hu hφ hJ
    (isUnitNormal_explicitUnitNormal hJ) (dotProduct_col0_explicitUnitNormal _)
    (dotProduct_col1_explicitUnitNormal _)

end ScalarTangentialGrad

/-! ### Vector surface gradients, Weingarten map, mean curvature, and surface divergences -/

section VectorAndTensorOperators

/-- The directional vector surface gradient `∇_Γ^{dir} v(x) = (∇v(x)) P(n)`. -/
noncomputable def dirVecSurfaceGrad (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := ambientJacobian v x * tangentProj n

/-- The covariant vector surface gradient `∇_Γ^{cov} v(x) = P(n) ∇_Γ^{dir} v(x)`. -/
noncomputable def covVecSurfaceGrad (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := tangentProj n * dirVecSurfaceGrad n v x

/-- The Weingarten map (extended shape operator) `H(x) = ∇_Γ^{dir} n(x)`. -/
noncomputable def weingartenMap (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := dirVecSurfaceGrad (nField x) nField x

/-- The mean curvature `κ(x) = tr(H(x))` (sum of the two principal curvatures). -/
noncomputable def meanCurvature (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  (weingartenMap nField x).trace

/-- The vector surface divergence `div_Γ v(x) = tr(∇_Γ^{dir} v(x))`. -/
noncomputable def vecSurfaceDiv (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x : Fin 3 → ℝ) : ℝ := (dirVecSurfaceGrad n v x).trace

/-- The row-wise tensor surface divergence `(div_Γ A)_i = div_Γ (A_{i,·})`. -/
noncomputable def tensorSurfaceDiv (n : Fin 3 → ℝ)
    (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ vecSurfaceDiv n (fun y j ↦ A y i j) x

section OperatorAPI
variable (n : Fin 3 → ℝ) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ)

theorem dirVecSurfaceGrad_def : dirVecSurfaceGrad n v x = ambientJacobian v x * tangentProj n := rfl

theorem covVecSurfaceGrad_def :
    covVecSurfaceGrad n v x = tangentProj n * dirVecSurfaceGrad n v x := rfl

theorem weingartenMap_def (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    weingartenMap nField x = dirVecSurfaceGrad (nField x) nField x := rfl

theorem meanCurvature_def (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    meanCurvature nField x = (weingartenMap nField x).trace := rfl

theorem vecSurfaceDiv_def : vecSurfaceDiv n v x = (dirVecSurfaceGrad n v x).trace := rfl

theorem tensorSurfaceDiv_def (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    tensorSurfaceDiv n A x = fun i ↦ vecSurfaceDiv n (fun y j ↦ A y i j) x := rfl

@[simp] theorem tensorSurfaceDiv_apply (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    tensorSurfaceDiv n A x i = vecSurfaceDiv n (fun y j ↦ A y i j) x := rfl

/-- The `i`-th row of `dirVecSurfaceGrad n v x` is `scalarTangentialGrad n (fun y ↦ v y i) x`. -/
theorem dirVecSurfaceGrad_apply (i j : Fin 3) :
    dirVecSurfaceGrad n v x i j = scalarTangentialGrad n (fun y ↦ v y i) x j := by
  rw [dirVecSurfaceGrad_def, scalarTangentialGrad_def, Matrix.mul_apply, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsymm : tangentProj n k j = tangentProj n j k := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun (transpose_tangentProj n) j) k
  rw [hsymm, mul_comm]; rfl

@[simp] theorem dirVecSurfaceGrad_neg_normal :
    dirVecSurfaceGrad (-n) v x = dirVecSurfaceGrad n v x := by
  rw [dirVecSurfaceGrad_def, dirVecSurfaceGrad_def, tangentProj_neg]

@[simp] theorem covVecSurfaceGrad_neg_normal :
    covVecSurfaceGrad (-n) v x = covVecSurfaceGrad n v x := by
  rw [covVecSurfaceGrad_def, covVecSurfaceGrad_def, tangentProj_neg, dirVecSurfaceGrad_neg_normal]

@[simp] theorem vecSurfaceDiv_neg_normal : vecSurfaceDiv (-n) v x = vecSurfaceDiv n v x := by
  rw [vecSurfaceDiv_def, vecSurfaceDiv_def, dirVecSurfaceGrad_neg_normal]

@[simp] theorem tensorSurfaceDiv_neg_normal (A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    tensorSurfaceDiv (-n) A x = tensorSurfaceDiv n A x := by
  ext i; rw [tensorSurfaceDiv_apply, tensorSurfaceDiv_apply, vecSurfaceDiv_neg_normal]

/-- Sandwich form of the covariant vector surface gradient: `∇_Γ^{cov} v = P (∇v) P`. -/
theorem covVecSurfaceGrad_eq_sandwich :
    covVecSurfaceGrad n v x = tangentProj n * ambientJacobian v x * tangentProj n := by
  rw [covVecSurfaceGrad_def, dirVecSurfaceGrad_def, Matrix.mul_assoc]

/-- Mean curvature equals the surface divergence of the normal field. -/
theorem meanCurvature_eq_vecSurfaceDiv (nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    meanCurvature nField x = vecSurfaceDiv (nField x) nField x := rfl

/-- Entrywise sum formula for the vector surface divergence. -/
theorem vecSurfaceDiv_eq_sum_scalarTangentialGrad :
    vecSurfaceDiv n v x = ∑ i : Fin 3, scalarTangentialGrad n (fun y ↦ v y i) x i := by
  rw [vecSurfaceDiv_def, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simpa [Matrix.diag_apply] using dirVecSurfaceGrad_apply n v x i i
end OperatorAPI

/-- For a unit normal `n`, `div_Γ v = tr(∇_Γ^{cov} v)`. -/
theorem vecSurfaceDiv_eq_trace_covVecSurfaceGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    vecSurfaceDiv n v x = (covVecSurfaceGrad n v x).trace := by
  rw [covVecSurfaceGrad_eq_sandwich, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    tangentProj_mul_tangentProj hn, Matrix.trace_mul_comm, ← dirVecSurfaceGrad_def,
    ← vecSurfaceDiv_def]
end VectorAndTensorOperators

/-! ### Structural identities and Leibniz rules -/

section StructuralAndLeibniz

/-- For a unit normal `n`, `dirVecSurfaceGrad n v x *ᵥ n = 0`. -/
theorem dirVecSurfaceGrad_mulVec_normal {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : dirVecSurfaceGrad n v x *ᵥ n = 0 := by
  rw [dirVecSurfaceGrad_def, ← mulVec_mulVec, tangentProj_mulVec_self hn, mulVec_zero]

/-- For a unit normal `n`, `covVecSurfaceGrad n v x` is an in-plane tensor. -/
theorem isInPlaneTensor_covVecSurfaceGrad {n : Fin 3 → ℝ} (hn : IsUnitNormal n)
    (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    IsInPlaneTensor n (covVecSurfaceGrad n v x) := by
  rw [covVecSurfaceGrad_eq_sandwich]; exact isInPlaneTensor_sandwich hn (ambientJacobian v x)

/-- Contracting an in-plane tensor `A` against `covVecSurfaceGrad` agrees with
`dirVecSurfaceGrad`. -/
theorem frobenius_inner_covVecSurfaceGrad_eq {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪A, covVecSurfaceGrad n v x⟫_ℝ = ⟪A, dirVecSurfaceGrad n v x⟫_ℝ := by
  rw [covVecSurfaceGrad_def, ← frobenius_inner_tangentProj_left, hA.tangentProj_mul_eq_self]

/-- Left-hand variant: `⟪covVecSurfaceGrad n v x, A⟫_ℝ = ⟪dirVecSurfaceGrad n v x, A⟫_ℝ`. -/
theorem frobenius_inner_covVecSurfaceGrad_left_eq {n : Fin 3 → ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IsInPlaneTensor n A) (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) :
    ⟪covVecSurfaceGrad n v x, A⟫_ℝ = ⟪dirVecSurfaceGrad n v x, A⟫_ℝ := by
  rw [covVecSurfaceGrad_def, frobenius_inner_tangentProj_mul_eq_of_isInPlaneTensor hA]

section VectorRules
variable (n : Fin 3 → ℝ) {f : (Fin 3 → ℝ) → ℝ} {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

@[simp] theorem dirVecSurfaceGrad_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    dirVecSurfaceGrad n (fun _ ↦ c) x = 0 := by
  rw [dirVecSurfaceGrad_def, ambientJacobian_const, zero_mul]

theorem dirVecSurfaceGrad_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dirVecSurfaceGrad n (fun y ↦ u y + v y) x =
      dirVecSurfaceGrad n u x + dirVecSurfaceGrad n v x := by
  rw [dirVecSurfaceGrad_def, ambientJacobian_add hu hv, add_mul, ← dirVecSurfaceGrad_def,
    ← dirVecSurfaceGrad_def]

theorem dirVecSurfaceGrad_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    dirVecSurfaceGrad n (fun y ↦ u y - v y) x =
      dirVecSurfaceGrad n u x - dirVecSurfaceGrad n v x := by
  rw [dirVecSurfaceGrad_def, ambientJacobian_sub hu hv, sub_mul, ← dirVecSurfaceGrad_def,
    ← dirVecSurfaceGrad_def]

theorem dirVecSurfaceGrad_smul (c : ℝ) (hv : DifferentiableAt ℝ v x) :
    dirVecSurfaceGrad n (fun y ↦ c • v y) x = c • dirVecSurfaceGrad n v x := by
  rw [dirVecSurfaceGrad_def, ambientJacobian_smul c hv, smul_mul_assoc, ← dirVecSurfaceGrad_def]

/-- **Vector directional gradient Leibniz rule**:
`∇_Γ^{dir}(f • v) = f • ∇_Γ^{dir} v + v ⊗ ∇_Γ f`. -/
theorem dirVecSurfaceGrad_scalar_mul (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    dirVecSurfaceGrad n (fun y ↦ f y • v y) x =
      f x • dirVecSurfaceGrad n v x + Matrix.vecMulVec (v x) (scalarTangentialGrad n f x) := by
  rw [dirVecSurfaceGrad_def, ambientJacobian_scalar_mul hf hv, add_mul, smul_mul_assoc,
    ← dirVecSurfaceGrad_def, Matrix.vecMulVec_mul, ← mulVec_transpose, transpose_tangentProj,
    ← scalarTangentialGrad_def]

@[simp] theorem vecSurfaceDiv_const (c : Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    vecSurfaceDiv n (fun _ ↦ c) x = 0 := by
  rw [vecSurfaceDiv_def, dirVecSurfaceGrad_const, trace_zero]

theorem vecSurfaceDiv_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecSurfaceDiv n (fun y ↦ u y + v y) x = vecSurfaceDiv n u x + vecSurfaceDiv n v x := by
  rw [vecSurfaceDiv_def, dirVecSurfaceGrad_add n hu hv, trace_add, ← vecSurfaceDiv_def,
    ← vecSurfaceDiv_def]

theorem vecSurfaceDiv_sub (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecSurfaceDiv n (fun y ↦ u y - v y) x = vecSurfaceDiv n u x - vecSurfaceDiv n v x := by
  rw [vecSurfaceDiv_def, dirVecSurfaceGrad_sub n hu hv, trace_sub, ← vecSurfaceDiv_def,
    ← vecSurfaceDiv_def]

theorem vecSurfaceDiv_smul (c : ℝ) (hv : DifferentiableAt ℝ v x) :
    vecSurfaceDiv n (fun y ↦ c • v y) x = c * vecSurfaceDiv n v x := by
  rw [vecSurfaceDiv_def, dirVecSurfaceGrad_smul n c hv, trace_smul, smul_eq_mul,
    ← vecSurfaceDiv_def]

theorem vecSurfaceDiv_sum {ι : Type*} (s : Finset ι) {g : ι → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hg : ∀ a ∈ s, DifferentiableAt ℝ (g a) x) :
    vecSurfaceDiv n (fun y ↦ ∑ a ∈ s, g a y) x = ∑ a ∈ s, vecSurfaceDiv n (g a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hgs : ∀ b ∈ s, DifferentiableAt ℝ (g b) x := fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)
    rw [vecSurfaceDiv_add n (hg a (Finset.mem_insert_self a s)) (DifferentiableAt.fun_sum hgs),
      ih hgs]

/-- **Vector surface divergence Leibniz rule**:
`div_Γ (f • v) = (∇_Γ f) ⬝ᵥ v + f * div_Γ v`. -/
theorem vecSurfaceDiv_scalar_mul (hf : DifferentiableAt ℝ f x) (hv : DifferentiableAt ℝ v x) :
    vecSurfaceDiv n (fun y ↦ f y • v y) x =
      dotProduct (scalarTangentialGrad n f x) (v x) + f x * vecSurfaceDiv n v x := by
  rw [vecSurfaceDiv_def, dirVecSurfaceGrad_scalar_mul n hf hv, trace_add, trace_smul,
    smul_eq_mul, Matrix.trace_vecMulVec, dotProduct_comm, add_comm, ← vecSurfaceDiv_def]
end VectorRules

section TensorRules
variable (n : Fin 3 → ℝ) {f : (Fin 3 → ℝ) → ℝ} {u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
variable {A B : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ} {x : Fin 3 → ℝ}

@[simp] theorem tensorSurfaceDiv_const (M : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    tensorSurfaceDiv n (fun _ ↦ M) x = 0 := by ext i; exact vecSurfaceDiv_const n (fun j ↦ M i j) x

theorem tensorSurfaceDiv_add (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    tensorSurfaceDiv n (fun y ↦ A y + B y) x = tensorSurfaceDiv n A x + tensorSurfaceDiv n B x := by
  ext i; exact vecSurfaceDiv_add n (differentiableAt_row_of_matrix hA i)
    (differentiableAt_row_of_matrix hB i)

theorem tensorSurfaceDiv_sub (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) :
    tensorSurfaceDiv n (fun y ↦ A y - B y) x = tensorSurfaceDiv n A x - tensorSurfaceDiv n B x := by
  ext i; exact vecSurfaceDiv_sub n (differentiableAt_row_of_matrix hA i)
    (differentiableAt_row_of_matrix hB i)

theorem tensorSurfaceDiv_smul (c : ℝ) (hA : DifferentiableAt ℝ A x) :
    tensorSurfaceDiv n (fun y ↦ c • A y) x = c • tensorSurfaceDiv n A x := by
  ext i; exact vecSurfaceDiv_smul n c (differentiableAt_row_of_matrix hA i)

/-- **Tensor surface divergence scalar Leibniz rule**:
`div_Γ (f • A) = f • div_Γ A + A *ᵥ ∇_Γ f`. -/
theorem tensorSurfaceDiv_scalar_mul (hf : DifferentiableAt ℝ f x) (hA : DifferentiableAt ℝ A x) :
    tensorSurfaceDiv n (fun y ↦ f y • A y) x =
      f x • tensorSurfaceDiv n A x + A x *ᵥ scalarTangentialGrad n f x := by
  ext i; rw [tensorSurfaceDiv_apply]
  change vecSurfaceDiv n (fun y ↦ f y • fun j ↦ A y i j) x = _
  rw [vecSurfaceDiv_scalar_mul n hf (differentiableAt_row_of_matrix hA i), add_comm,
    dotProduct_comm]; rfl

/-- Surface divergence of `u ⊗ v`: `div_Γ (u ⊗ v) = (∇_Γ^{dir} u) v + (div_Γ v) u`. -/
theorem tensorSurfaceDiv_vecMulVec (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    tensorSurfaceDiv n (fun y ↦ Matrix.vecMulVec (u y) (v y)) x =
      dirVecSurfaceGrad n u x *ᵥ v x + vecSurfaceDiv n v x • u x := by
  ext i; rw [tensorSurfaceDiv_apply]
  change vecSurfaceDiv n (fun y ↦ u y i • v y) x = _
  rw [vecSurfaceDiv_scalar_mul n (differentiableAt_pi.mp hu i) hv, mul_comm (u x i)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [dirVecSurfaceGrad_apply]

/-- **Tensor–vector contraction divergence rule**:
`div_Γ (Aᵀ v) = ⟪A, ∇_Γ^{dir} v⟫_ℝ + (div_Γ A) ⬝ᵥ v`. -/
theorem vecSurfaceDiv_transpose_mulVec (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x) :
    vecSurfaceDiv n (fun y ↦ (A y)ᵀ *ᵥ v y) x =
      ⟪A x, dirVecSurfaceGrad n v x⟫_ℝ + dotProduct (tensorSurfaceDiv n A x) (v x) := by
  have heq : (fun y ↦ (A y)ᵀ *ᵥ v y) = fun y ↦ ∑ i : Fin 3, v y i • fun j ↦ A y i j := by
    funext y; ext j; simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [heq, vecSurfaceDiv_sum n Finset.univ (fun i _ ↦
    (differentiableAt_pi.mp hv i).fun_smul (differentiableAt_row_of_matrix hA i))]
  have hterm (i : Fin 3) : vecSurfaceDiv n (fun y ↦ v y i • fun j ↦ A y i j) x =
      (∑ j : Fin 3, A x i j * dirVecSurfaceGrad n v x i j) + tensorSurfaceDiv n A x i * v x i := by
    rw [vecSurfaceDiv_scalar_mul n (differentiableAt_pi.mp hv i)
      (differentiableAt_row_of_matrix hA i), tensorSurfaceDiv_apply, mul_comm (v x i)]
    congr 1; simp only [dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [dirVecSurfaceGrad_apply, mul_comm]
  simp_rw [hterm, Finset.sum_add_distrib]; rw [Matrix.frobenius_real_inner_eq_sum_mul]; rfl

/-- Symmetric specialization: if `(A y)ᵀ = A y`, then
`div_Γ (A v) = ⟪A, ∇_Γ^{dir} v⟫_ℝ + (div_Γ A) ⬝ᵥ v`. -/
theorem vecSurfaceDiv_mulVec_of_isSymm (hA : DifferentiableAt ℝ A x) (hv : DifferentiableAt ℝ v x)
    (hsymm : ∀ y, (A y)ᵀ = A y) : vecSurfaceDiv n (fun y ↦ A y *ᵥ v y) x =
      ⟪A x, dirVecSurfaceGrad n v x⟫_ℝ + dotProduct (tensorSurfaceDiv n A x) (v x) := by
  simpa only [hsymm] using vecSurfaceDiv_transpose_mulVec n hA hv

/-- Entrywise product rule for `div_Γ (A * B)`:
`(div_Γ (A B))_i = ⟪B, ∇_Γ^{dir} (A_{i,·})⟫_ℝ + (A (div_Γ B))_i`. -/
theorem tensorSurfaceDiv_mul_apply (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x)
    (i : Fin 3) : tensorSurfaceDiv n (fun y ↦ A y * B y) x i =
      ⟪B x, dirVecSurfaceGrad n (fun y k ↦ A y i k) x⟫_ℝ + (A x *ᵥ tensorSurfaceDiv n B x) i := by
  have hrow : (fun y j ↦ (A y * B y) i j) = fun y ↦ (B y)ᵀ *ᵥ fun k ↦ A y i k := by
    funext y; ext j; simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  rw [tensorSurfaceDiv_apply, hrow,
    vecSurfaceDiv_transpose_mulVec n hB (differentiableAt_row_of_matrix hA i), dotProduct_comm]; rfl
end TensorRules
end StructuralAndLeibniz

/-! ### Weingarten map and projector divergence identities -/

section WeingartenAndProjectorDiv
variable {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

/-- At any point where `nField x` is a unit normal, `H(x) n(x) = 0`. -/
theorem weingartenMap_mulVec_normal (hn : IsUnitNormal (nField x)) :
    weingartenMap nField x *ᵥ nField x = 0 := dirVecSurfaceGrad_mulVec_normal hn nField x

private lemma ambientGrad_dotProduct_self {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hd : DifferentiableAt ℝ g x) :
    ambientGrad (fun y ↦ dotProduct (g y) (g y)) x = (2 : ℝ) • ((ambientJacobian g x)ᵀ *ᵥ g x) := by
  have hdiff (i : Fin 3) : DifferentiableAt ℝ (fun y ↦ g y i) x := differentiableAt_pi.mp hd i
  have hsum : (fun y ↦ dotProduct (g y) (g y)) = fun y ↦ ∑ i : Fin 3, g y i * g y i := rfl
  rw [hsum, ambientGrad_sum Finset.univ (fun i _ ↦ (hdiff i).fun_mul (hdiff i))]
  ext j
  simp only [Finset.sum_apply, ambientGrad_mul (hdiff _) (hdiff _), Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, Matrix.transpose_apply, ambientJacobian_apply,
    ambientGrad_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For a differentiable unit normal field on a neighborhood of `x`, `(∇n(x))ᵀ n(x) = 0`. -/
theorem transpose_ambientJacobian_mulVec_normal_eq_zero
    (hn : ∀ᶠ y in nhds x, IsUnitNormal (nField y)) (hd : DifferentiableAt ℝ nField x) :
    (ambientJacobian nField x)ᵀ *ᵥ nField x = 0 := by
  have hgrad0 : ambientGrad (fun y ↦ dotProduct (nField y) (nField y)) x = 0 := by
    rw [ambientGrad_eq_of_eventuallyEq (hn.mono fun _ hy ↦ hy.dotProduct_self), ambientGrad_const]
  rw [ambientGrad_dotProduct_self hd] at hgrad0
  exact (smul_eq_zero.mp hgrad0).resolve_left two_ne_zero

/-- For a differentiable unit normal field on a neighborhood of `x`, `H(x)ᵀ n(x) = 0`. -/
theorem transpose_weingartenMap_mulVec_normal
    (hn : ∀ᶠ y in nhds x, IsUnitNormal (nField y)) (hd : DifferentiableAt ℝ nField x) :
    (weingartenMap nField x)ᵀ *ᵥ nField x = 0 := by
  rw [weingartenMap_def, dirVecSurfaceGrad_def, transpose_mul, transpose_tangentProj,
    ← mulVec_mulVec, transpose_ambientJacobian_mulVec_normal_eq_zero hn hd, mulVec_zero]

/-- For a differentiable unit normal field on a neighborhood of `x`, `weingartenMap nField x` is
an in-plane tensor. -/
theorem isInPlaneTensor_weingartenMap
    (hn : ∀ᶠ y in nhds x, IsUnitNormal (nField y)) (hd : DifferentiableAt ℝ nField x) :
    IsInPlaneTensor (nField x) (weingartenMap nField x) :=
  ⟨weingartenMap_mulVec_normal hn.self_of_nhds, transpose_weingartenMap_mulVec_normal hn hd⟩

/-- For a differentiable unit normal field on a neighborhood of `x`, `∇_Γ^{cov} n = H`. -/
theorem covVecSurfaceGrad_normal_eq_weingartenMap
    (hn : ∀ᶠ y in nhds x, IsUnitNormal (nField y)) (hd : DifferentiableAt ℝ nField x) :
    covVecSurfaceGrad (nField x) nField x = weingartenMap nField x := by
  rw [covVecSurfaceGrad_def, ← weingartenMap_def]
  exact (isInPlaneTensor_weingartenMap hn hd).tangentProj_mul_eq_self

/-- Entrywise tangential gradient of the normal projector `Q_{ij} = n_i n_j`. -/
theorem scalarTangentialGrad_normalProj_apply (hd : DifferentiableAt ℝ nField x) (i j : Fin 3) :
    scalarTangentialGrad (nField x) (fun y ↦ normalProj (nField y) i j) x =
      nField x i • scalarTangentialGrad (nField x) (fun y ↦ nField y j) x +
        nField x j • scalarTangentialGrad (nField x) (fun y ↦ nField y i) x := by
  simpa only [normalProj_apply] using
    scalarTangentialGrad_mul (nField x) (differentiableAt_pi.mp hd i) (differentiableAt_pi.mp hd j)

/-- Entrywise tangential gradient of the tangential projector `P_{ij} = δ_{ij} - n_i n_j`. -/
theorem scalarTangentialGrad_tangentProj_apply (hd : DifferentiableAt ℝ nField x) (i j : Fin 3) :
    scalarTangentialGrad (nField x) (fun y ↦ tangentProj (nField y) i j) x =
      -(nField x i • scalarTangentialGrad (nField x) (fun y ↦ nField y j) x +
        nField x j • scalarTangentialGrad (nField x) (fun y ↦ nField y i) x) := by
  have hsub : (fun y ↦ tangentProj (nField y) i j) =
      fun y ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - normalProj (nField y) i j := rfl
  rw [hsub, scalarTangentialGrad_sub (nField x) (differentiableAt_const _)
    (differentiableAt_entry_of_matrix (differentiableAt_normalProj hd) i j),
    scalarTangentialGrad_const, zero_sub, scalarTangentialGrad_normalProj_apply hd]

/-- **Normal projector surface divergence**: `div_Γ Q = κ n`. -/
theorem tensorSurfaceDiv_normalProj (hn : IsUnitNormal (nField x))
    (hd : DifferentiableAt ℝ nField x) :
    tensorSurfaceDiv (nField x) (fun y ↦ normalProj (nField y)) x =
      meanCurvature nField x • nField x := by
  rw [show (fun y ↦ normalProj (nField y)) = fun y ↦ Matrix.vecMulVec (nField y) (nField y) from
      funext fun y ↦ normalProj_def (nField y),
    tensorSurfaceDiv_vecMulVec (nField x) hd hd, ← weingartenMap_def,
    weingartenMap_mulVec_normal hn, zero_add, ← meanCurvature_eq_vecSurfaceDiv]

/-- **Tangential projector surface divergence**: `div_Γ P = -κ n`. -/
theorem tensorSurfaceDiv_tangentProj (hn : IsUnitNormal (nField x))
    (hd : DifferentiableAt ℝ nField x) :
    tensorSurfaceDiv (nField x) (fun y ↦ tangentProj (nField y)) x =
      -(meanCurvature nField x) • nField x := by
  rw [show (fun y ↦ tangentProj (nField y)) = fun y ↦ 1 - normalProj (nField y) from
      funext fun y ↦ tangentProj_eq_one_sub_normalProj (nField y),
    tensorSurfaceDiv_sub (nField x) (differentiableAt_const _) (differentiableAt_normalProj hd),
    tensorSurfaceDiv_const, zero_sub, tensorSurfaceDiv_normalProj hn hd, neg_smul]

/-- Surface divergence of `A * Q`: `div_Γ (A Q) = κ (A n)`. -/
theorem tensorSurfaceDiv_mul_normalProj {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal (nField x)) (hA : DifferentiableAt ℝ A x)
    (hd : DifferentiableAt ℝ nField x) :
    tensorSurfaceDiv (nField x) (fun y ↦ A y * normalProj (nField y)) x =
      meanCurvature nField x • (A x *ᵥ nField x) := by
  have hAn : DifferentiableAt ℝ (fun y ↦ A y *ᵥ nField y) x :=
    differentiableAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct] using DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_entry_of_matrix hA i j).fun_mul (differentiableAt_pi.mp hd j)
  rw [show (fun y ↦ A y * normalProj (nField y)) =
      fun y ↦ Matrix.vecMulVec (A y *ᵥ nField y) (nField y) from
        funext fun y ↦ by rw [normalProj_def, Matrix.mul_vecMulVec],
    tensorSurfaceDiv_vecMulVec (nField x) hAn hd,
    dirVecSurfaceGrad_mulVec_normal hn, zero_add, ← meanCurvature_eq_vecSurfaceDiv]

/-- Surface divergence of `A * P`: `div_Γ (A P) = div_Γ A - κ (A n)`. -/
theorem tensorSurfaceDiv_mul_tangentProj {A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ}
    (hn : IsUnitNormal (nField x)) (hA : DifferentiableAt ℝ A x)
    (hd : DifferentiableAt ℝ nField x) :
    tensorSurfaceDiv (nField x) (fun y ↦ A y * tangentProj (nField y)) x =
      tensorSurfaceDiv (nField x) A x - meanCurvature nField x • (A x *ᵥ nField x) := by
  have hAQdiff : DifferentiableAt ℝ (fun y ↦ A y * normalProj (nField y)) x :=
    differentiableAt_matrix_of_entries fun i j ↦ by
      simpa only [Matrix.mul_apply] using DifferentiableAt.fun_sum fun k _ ↦
        (differentiableAt_entry_of_matrix hA i k).fun_mul
          (differentiableAt_entry_of_matrix (differentiableAt_normalProj hd) k j)
  rw [show (fun y ↦ A y * tangentProj (nField y)) = fun y ↦ A y - A y * normalProj (nField y) from
      funext fun y ↦ by rw [tangentProj_eq_one_sub_normalProj, mul_sub, mul_one],
    tensorSurfaceDiv_sub (nField x) hA hAQdiff, tensorSurfaceDiv_mul_normalProj hn hA hd]
end WeingartenAndProjectorDiv

/-! ### `C²` ambient Hessian symmetry and implicit, eikonal, and parametrized Weingarten symmetry -/

section WeingartenSymmetry

private lemma contDiffAt_one_partial {k : ℕ} {f : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (a : Fin k) :
    ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ f y (Pi.single a 1)) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma partial_partial_comm {k : ℕ} {f : (Fin k → ℝ) → ℝ} {x : Fin k → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (a b : Fin k) :
    fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single a 1)) x (Pi.single b 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single b 1)) x (Pi.single a 1) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev (c d : Fin k) : fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single c 1)) x (Pi.single d 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single d 1) (Pi.single c 1) := by
    let ev : ((Fin k → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single c 1)
    have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ f y (Pi.single c 1))
        (ev.comp (fderiv ℝ (fderiv ℝ f) x)) x := ev.hasFDerivAt.comp x hdf.hasFDerivAt
    simpa [ev] using congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ ↦ L (Pi.single d 1)) hcomp.fderiv
  rw [hev a b, hev b a]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single b 1) (Pi.single a 1)

/-- If `φ : (Fin 3 → ℝ) → ℝ` is `C²` at `x`, then `ambientGrad φ` is Fréchet differentiable at `x`.
-/
theorem differentiableAt_ambientGrad_of_contDiffAt_two {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (ambientGrad φ) x :=
  differentiableAt_pi.mpr fun i ↦ (contDiffAt_one_partial hφ i).differentiableAt one_ne_zero

/-- **Schwarz's theorem for `ambientHessian`**: if `φ` is `C²` at `x`, then `ambientHessian φ x`
is symmetric (`(ambientHessian φ x)ᵀ = ambientHessian φ x`). -/
theorem transpose_ambientHessian {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) : (ambientHessian φ x)ᵀ = ambientHessian φ x := by
  ext i j; exact partial_partial_comm hφ j i

private lemma hasFDerivAt_inv_sqrt_dotProduct_comp {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hd : DifferentiableAt ℝ g x) (hg : g x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ (Real.sqrt (dotProduct (g y) (g y)))⁻¹) x ∧
      ambientGrad (fun y ↦ (Real.sqrt (dotProduct (g y) (g y)))⁻¹) x =
        (-(Real.sqrt (dotProduct (g x) (g x)))⁻¹ ^ 3) • ((ambientJacobian g x)ᵀ *ᵥ g x) := by
  let sqf : (Fin 3 → ℝ) → ℝ := fun y ↦ dotProduct (g y) (g y)
  have hsq_diff : DifferentiableAt ℝ sqf x :=
    DifferentiableAt.fun_sum fun i _ ↦
      (differentiableAt_pi.mp hd i).fun_mul (differentiableAt_pi.mp hd i)
  have hs₀ : 0 < sqf x := dotProduct_self_pos_of_ne_zero' hg
  set r := Real.sqrt (sqf x)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hs₀).ne'
  have hcomp : HasFDerivAt (fun y ↦ (Real.sqrt (sqf y))⁻¹)
      ((-(r ^ 2)⁻¹ * (1 / (2 * r))) • fderiv ℝ sqf x) x :=
    ((hasDerivAt_inv hr_ne).comp (sqf x) (Real.hasDerivAt_sqrt hs₀.ne')).comp_hasFDerivAt x
      hsq_diff.hasFDerivAt
  refine ⟨hcomp.differentiableAt, ?_⟩
  ext j
  rw [ambientGrad_apply, hcomp.fderiv, smul_apply, ← ambientGrad_apply,
    congrFun (ambientGrad_dotProduct_self hd) j]
  simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hr_ne]

/-- If `φ : (Fin 3 → ℝ) → ℝ` is `C²` at `x` with `ambientGrad φ x ≠ 0`, then the normalized
level-set normal field `y ↦ implicitUnitNormal (ambientGrad φ y)` is Fréchet differentiable at `x`.
-/
theorem differentiableAt_implicitUnitNormal_ambientGrad {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ambientGrad φ x ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x := by
  have hd := differentiableAt_ambientGrad_of_contDiffAt_two hφ
  have heq : (fun y ↦ implicitUnitNormal (ambientGrad φ y)) =
      fun y ↦ (Real.sqrt (dotProduct (ambientGrad φ y) (ambientGrad φ y)))⁻¹ • ambientGrad φ y :=
    funext fun y ↦ implicitUnitNormal_def (ambientGrad φ y)
  rw [heq]; exact (hasFDerivAt_inv_sqrt_dotProduct_comp hd hg).1.fun_smul hd

/-- Ambient Jacobian of the normalized level-set normal `n(y) = ∇φ(y) / ‖∇φ(y)‖` at a `C²`
non-critical point `x`: `∇n(x) = ‖∇φ(x)‖⁻¹ • (tangentProj (n(x)) * ambientHessian φ x)`. -/
theorem ambientJacobian_implicitUnitNormal_ambientGrad {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ambientGrad φ x ≠ 0) :
    ambientJacobian (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x =
      (Real.sqrt (dotProduct (ambientGrad φ x) (ambientGrad φ x)))⁻¹ •
        (tangentProj (implicitUnitNormal (ambientGrad φ x)) * ambientHessian φ x) := by
  have hd := differentiableAt_ambientGrad_of_contDiffAt_two hφ
  obtain ⟨hinv_diff, hinv_grad⟩ := hasFDerivAt_inv_sqrt_dotProduct_comp hd hg
  have heq : (fun y ↦ implicitUnitNormal (ambientGrad φ y)) =
      fun y ↦ (Real.sqrt (dotProduct (ambientGrad φ y) (ambientGrad φ y)))⁻¹ • ambientGrad φ y :=
    funext fun y ↦ implicitUnitNormal_def (ambientGrad φ y)
  set r := Real.sqrt (dotProduct (ambientGrad φ x) (ambientGrad φ x))
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero' hg)).ne'
  set n := implicitUnitNormal (ambientGrad φ x)
  have hgn : ambientGrad φ x = r • n := by
    rw [show n = r⁻¹ • ambientGrad φ x from implicitUnitNormal_def _, smul_smul,
      mul_inv_cancel₀ hr_ne, one_smul]
  rw [heq, ambientJacobian_scalar_mul hinv_diff hd, hinv_grad, ← ambientHessian_def,
    transpose_ambientHessian hφ]
  change r⁻¹ • ambientHessian φ x +
      Matrix.vecMulVec (ambientGrad φ x) ((-(r⁻¹ ^ 3)) • (ambientHessian φ x *ᵥ ambientGrad φ x)) =
    r⁻¹ • (tangentProj n * ambientHessian φ x)
  rw [hgn, mulVec_smul, smul_vecMulVec, vecMulVec_smul, vecMulVec_smul, smul_smul, smul_smul]
  have hQ : Matrix.vecMulVec n (ambientHessian φ x *ᵥ n) = normalProj n * ambientHessian φ x := by
    rw [normalProj_def, Matrix.vecMulVec_mul, ← mulVec_transpose, transpose_ambientHessian hφ]
  rw [hQ, show r * -(r⁻¹ ^ 3) * r = -r⁻¹ by field_simp [hr_ne], neg_smul, ← sub_eq_add_neg,
    ← smul_sub, tangentProj_eq_one_sub_normalProj, Matrix.sub_mul, Matrix.one_mul]

/-- **Implicit (`C²` level-set) Weingarten formula**: for a `C²` level-set function `φ` with
`ambientGrad φ x ≠ 0` and `n(y) = implicitUnitNormal (ambientGrad φ y)`,
`weingartenMap n x = ‖∇φ(x)‖⁻¹ • (P * ∇²φ(x) * P)`. -/
theorem weingartenMap_implicitUnitNormal {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ambientGrad φ x ≠ 0) :
    weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x =
      (Real.sqrt (dotProduct (ambientGrad φ x) (ambientGrad φ x)))⁻¹ •
        (tangentProj (implicitUnitNormal (ambientGrad φ x)) * ambientHessian φ x *
          tangentProj (implicitUnitNormal (ambientGrad φ x))) := by
  rw [weingartenMap_def, dirVecSurfaceGrad_def,
    ambientJacobian_implicitUnitNormal_ambientGrad hφ hg, smul_mul_assoc]

/-- **Symmetry of the implicit (`C²` level-set) Weingarten map**:
`(weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x)ᵀ =
weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x`. -/
theorem transpose_weingartenMap_implicitUnitNormal {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ambientGrad φ x ≠ 0) :
    (weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x)ᵀ =
      weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x := by
  rw [weingartenMap_implicitUnitNormal hφ hg, transpose_smul, transpose_mul, transpose_mul,
    transpose_tangentProj, transpose_ambientHessian hφ, Matrix.mul_assoc]

/-- For a `C²` level-set function `φ` with `ambientGrad φ x ≠ 0`, the Weingarten map of the
normalized gradient field satisfies `IsWeingartenMatrix`. -/
theorem isWeingartenMatrix_weingartenMap_implicitUnitNormal {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (hg : ambientGrad φ x ≠ 0) :
    IsWeingartenMatrix (implicitUnitNormal (ambientGrad φ x))
      (weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x) :=
  ⟨transpose_weingartenMap_implicitUnitNormal hφ hg,
    weingartenMap_mulVec_normal (isUnitNormal_implicitUnitNormal hg)⟩

/-- **Eikonal normal-kernel identity**: if `φ` is `C²` at `x` and satisfies `IsSignedDistanceAt`
on a neighborhood of `x`, then `∇²φ(x) *ᵥ ∇φ(x) = 0`. -/
theorem ambientHessian_mulVec_ambientGrad_eq_zero {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (heik : ∀ᶠ y in 𝓝 x, IsSignedDistanceAt φ y) :
    ambientHessian φ x *ᵥ ambientGrad φ x = 0 := by
  rw [← transpose_ambientHessian hφ, ambientHessian_def]
  exact transpose_ambientJacobian_mulVec_normal_eq_zero
    (heik.mono fun _ hy ↦ hy.isUnitNormal_grad) (differentiableAt_ambientGrad_of_contDiffAt_two hφ)

/-- **Eikonal Weingarten–Hessian identity**: if `φ` is `C²` at `x` and satisfies
`IsSignedDistanceAt` on a neighborhood of `x`, then `weingartenMap (ambientGrad φ) x = ∇²φ(x)`. -/
theorem weingartenMap_ambientGrad_eq_ambientHessian {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (heik : ∀ᶠ y in 𝓝 x, IsSignedDistanceAt φ y) :
    weingartenMap (ambientGrad φ) x = ambientHessian φ x := by
  rw [weingartenMap_def, dirVecSurfaceGrad_def, ← ambientHessian_def,
    tangentProj_eq_one_sub_normalProj, Matrix.mul_sub, Matrix.mul_one, normalProj_def,
    Matrix.mul_vecMulVec, ambientHessian_mulVec_ambientGrad_eq_zero hφ heik, zero_vecMulVec,
    sub_zero]

/-- **Eikonal Weingarten symmetry**: if `φ` is `C²` at `x` and satisfies `IsSignedDistanceAt` on a
neighborhood of `x`, then `weingartenMap (ambientGrad φ) x` is symmetric. -/
theorem transpose_weingartenMap_ambientGrad {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (heik : ∀ᶠ y in 𝓝 x, IsSignedDistanceAt φ y) :
    (weingartenMap (ambientGrad φ) x)ᵀ = weingartenMap (ambientGrad φ) x := by
  rw [weingartenMap_ambientGrad_eq_ambientHessian hφ heik, transpose_ambientHessian hφ]

/-- If `φ` is `C²` at `x` and satisfies `IsSignedDistanceAt` on a neighborhood of `x`, then
`weingartenMap (ambientGrad φ) x` satisfies `IsWeingartenMatrix (ambientGrad φ x)`. -/
theorem isWeingartenMatrix_weingartenMap_ambientGrad {φ : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x) (heik : ∀ᶠ y in 𝓝 x, IsSignedDistanceAt φ y) :
    IsWeingartenMatrix (ambientGrad φ x) (weingartenMap (ambientGrad φ) x) :=
  ⟨transpose_weingartenMap_ambientGrad hφ heik,
    weingartenMap_mulVec_normal heik.self_of_nhds.isUnitNormal_grad⟩

/-- **Explicit (`C²` parametrized surface) Weingarten symmetry**: if `σ : (Fin 2 → ℝ) → (Fin 3 → ℝ)`
is `C²` at `r` with linearly independent tangent columns (`a₀ ×₃ a₁ ≠ 0`), and `nField` is Fréchet
differentiable at `σ r` and agrees along `σ` near `r` with `explicitUnitNormal (paramJacobian σ ·)`,
then `(weingartenMap nField (σ r))ᵀ = weingartenMap nField (σ r)`. -/
theorem transpose_weingartenMap_of_parametrized
    {σ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r : Fin 2 → ℝ} {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hσ : ContDiffAt ℝ 2 σ r)
    (hcross : crossProduct (fun i ↦ paramJacobian σ r i 0) (fun i ↦ paramJacobian σ r i 1) ≠ 0)
    (hn : DifferentiableAt ℝ nField (σ r))
    (hn_eq : (fun s ↦ nField (σ s)) =ᶠ[𝓝 r] fun s ↦ explicitUnitNormal (paramJacobian σ s)) :
    (weingartenMap nField (σ r))ᵀ = weingartenMap nField (σ r) := by
  have hσ_i (i : Fin 3) : ContDiffAt ℝ 2 (fun s ↦ σ s i) r :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).contDiffAt).comp r hσ
  have hJ_diff (i : Fin 3) (a : Fin 2) : DifferentiableAt ℝ (fun s ↦ paramJacobian σ s i a) r :=
    (contDiffAt_one_partial (hσ_i i) a).differentiableAt one_ne_zero
  have hJ_cont (i : Fin 3) (a : Fin 2) : ContinuousAt (fun s ↦ paramJacobian σ s i a) r :=
    (hJ_diff i a).continuousAt
  have hcross_cont : ContinuousAt
      (fun s ↦ crossProduct (fun i ↦ paramJacobian σ s i 0) (fun i ↦ paramJacobian σ s i 1)) r :=
    continuousAt_pi.mpr fun k ↦ by
      fin_cases k <;> simp only [crossProduct, LinearMap.mk₂_apply, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.isValue] <;>
        exact ((hJ_cont _ _).mul (hJ_cont _ _)).sub ((hJ_cont _ _).mul (hJ_cont _ _))
  have hcross_ev := hcross_cont.eventually_ne hcross
  set J := paramJacobian σ r; set n := nField (σ r)
  set P := tangentProj n; set H := weingartenMap nField (σ r)
  have hn_r : n = explicitUnitNormal J := hn_eq.self_of_nhds
  have hn_unit : IsUnitNormal n := by rw [hn_r]; exact isUnitNormal_explicitUnitNormal hcross
  have hP_eq : J * (metricTensor J)⁻¹ * Jᵀ = P := by
    rw [show P = tangentProj (explicitUnitNormal J) by rw [← hn_r]]
    exact jacobian_mul_inv_metricTensor_mul_transpose_eq_tangentProj hcross
  have hP_col (a : Fin 2) : P *ᵥ (fun i ↦ J i a) = fun i ↦ J i a :=
    tangentProj_mulVec_eq_self <| by
      rw [isTangentialVec_def, dotProduct_comm, hn_r]; exact dotProduct_col_explicitUnitNormal J a
  have hσ_diff : DifferentiableAt ℝ σ r := hσ.differentiableAt (by norm_num)
  have hnσ_i_diff (i : Fin 3) : DifferentiableAt ℝ (fun s ↦ nField (σ s) i) r :=
    (differentiableAt_pi.mp hn i).comp r hσ_diff
  have hdn_col (i : Fin 3) (b : Fin 2) :
      fderiv ℝ (fun s ↦ nField (σ s) i) r (Pi.single b 1) = (H *ᵥ (fun k ↦ J k b)) i := by
    have hchain := congrFun
      (paramGrad_comp_eq_transpose_paramJacobian_mulVec (differentiableAt_pi.mp hn i) hσ_diff) b
    rw [show H *ᵥ (fun k ↦ J k b) = ambientJacobian nField (σ r) *ᵥ (fun k ↦ J k b) by
      rw [show H = ambientJacobian nField (σ r) * P from rfl, ← mulVec_mulVec, hP_col b]]
    simpa only [paramGrad_apply, Function.comp_def, mulVec, dotProduct, Matrix.transpose_apply,
      ambientGrad_apply, ambientJacobian_apply, mul_comm] using hchain
  have hdot_adj (w : Fin 3 → ℝ) : dotProduct n (H *ᵥ w) = dotProduct (Hᵀ *ᵥ n) w := by
    simp only [dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm_ev : (fun s ↦ ∑ i : Fin 3, nField (σ s) i * nField (σ s) i) =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) :=
    by
      filter_upwards [hn_eq, hcross_ev] with s hs hcs
      change dotProduct (nField (σ s)) (nField (σ s)) = 1
      rw [hs]; exact (isUnitNormal_explicitUnitNormal hcs).dotProduct_self
  have hJT_HT_n : Jᵀ *ᵥ (Hᵀ *ᵥ n) = 0 := by
    ext b
    have hf0 : fderiv ℝ (fun s ↦ ∑ i : Fin 3, nField (σ s) i * nField (σ s) i) r (Pi.single b 1) =
        0 := by rw [hnorm_ev.fderiv_eq]; simp
    rw [fderiv_fun_sum fun i _ ↦ (hnσ_i_diff i).fun_mul (hnσ_i_diff i)] at hf0
    simp only [FunLike.coe_sum, Finset.sum_apply,
      fderiv_fun_mul (hnσ_i_diff _) (hnσ_i_diff _), add_apply, smul_apply, smul_eq_mul,
      hdn_col _ b] at hf0
    have hdot : dotProduct n (H *ᵥ fun k ↦ J k b) = (Jᵀ *ᵥ (Hᵀ *ᵥ n)) b := by
      rw [hdot_adj]; simp [mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
    have hsum2 : (∑ i : Fin 3, (n i * (H *ᵥ fun k ↦ J k b) i + n i * (H *ᵥ fun k ↦ J k b) i)) =
        2 * ((Jᵀ *ᵥ (Hᵀ *ᵥ n)) b) := by
      rw [← hdot, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum2] at hf0; simpa using (mul_eq_zero.mp hf0).resolve_left two_ne_zero
  have hHT_n : Hᵀ *ᵥ n = 0 := by
    have hP0 : P *ᵥ (Hᵀ *ᵥ n) = 0 := by rw [← hP_eq, ← mulVec_mulVec, hJT_HT_n, mulVec_zero]
    have hQ0 : normalProj n *ᵥ (Hᵀ *ᵥ n) = 0 := by
      rw [normalProj_mulVec, dotProduct_comm, ← hdot_adj, weingartenMap_mulVec_normal hn_unit,
        dotProduct_zero, zero_smul]
    calc Hᵀ *ᵥ n = (P + normalProj n) *ᵥ (Hᵀ *ᵥ n) := by rw [tangentProj_add_normalProj, one_mulVec]
      _ = 0 := by rw [add_mulVec, hP0, hQ0, add_zero]
  set B := Jᵀ * H * J
  have hB_entry (a b : Fin 2) : B a b =
      -∑ i : Fin 3, n i * fderiv ℝ (fun s ↦ fderiv ℝ (fun t ↦ σ t i) s (Pi.single a 1)) r
        (Pi.single b 1) := by
    have horth_ev : (fun s ↦ ∑ i : Fin 3, nField (σ s) i * paramJacobian σ s i a) =ᶠ[𝓝 r]
        fun _ ↦ (0 : ℝ) := hn_eq.mono fun s hs ↦ by
      dsimp only at hs ⊢; change dotProduct (nField (σ s)) (fun i ↦ paramJacobian σ s i a) = 0
      rw [hs, dotProduct_comm]; exact dotProduct_col_explicitUnitNormal _ a
    have hf0 : fderiv ℝ (fun s ↦ ∑ i : Fin 3, nField (σ s) i * paramJacobian σ s i a) r
        (Pi.single b 1) = 0 := by rw [horth_ev.fderiv_eq]; simp
    rw [fderiv_fun_sum fun i _ ↦ (hnσ_i_diff i).fun_mul (hJ_diff i a)] at hf0
    simp only [FunLike.coe_sum, Finset.sum_apply, fderiv_fun_mul (hnσ_i_diff _) (hJ_diff _ a),
      add_apply, smul_apply, smul_eq_mul, hdn_col _ b] at hf0
    have hsplit : (∑ i : Fin 3, (n i * fderiv ℝ (fun s ↦ paramJacobian σ s i a) r (Pi.single b 1) +
        J i a * (H *ᵥ fun k ↦ J k b) i)) =
        (∑ i : Fin 3, n i * fderiv ℝ (fun s ↦ fderiv ℝ (fun t ↦ σ t i) s (Pi.single a 1)) r
          (Pi.single b 1)) + B a b := by
      rw [Finset.sum_add_distrib]; congr 1
      simp only [B, Matrix.mul_apply, Matrix.transpose_apply, mulVec, dotProduct, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    rw [hsplit] at hf0; linarith
  have hB_symm : Bᵀ = B := by
    ext a b; rw [Matrix.transpose_apply, hB_entry b a, hB_entry a b]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [partial_partial_comm (hσ_i i) b a]
  have hG_inv_symm : ((metricTensor J)⁻¹)ᵀ = (metricTensor J)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, transpose_metricTensor]
  have hH_fact : H = J * (metricTensor J)⁻¹ * B * (metricTensor J)⁻¹ * Jᵀ := by
    calc H = P * H * P :=
          ((isInPlaneTensor_iff_sandwich hn_unit H).mp
            ⟨weingartenMap_mulVec_normal hn_unit, hHT_n⟩).symm
      _ = (J * (metricTensor J)⁻¹ * Jᵀ) * H * (J * (metricTensor J)⁻¹ * Jᵀ) := by rw [hP_eq]
      _ = J * (metricTensor J)⁻¹ * B * (metricTensor J)⁻¹ * Jᵀ := by simp only [B, Matrix.mul_assoc]
  calc Hᵀ = (J * (metricTensor J)⁻¹ * B * (metricTensor J)⁻¹ * Jᵀ)ᵀ := by rw [← hH_fact]
    _ = J * (metricTensor J)⁻¹ * B * (metricTensor J)⁻¹ * Jᵀ := by
        simp only [transpose_mul, transpose_transpose, hG_inv_symm, hB_symm, Matrix.mul_assoc]
    _ = H := hH_fact.symm

/-- Under the hypotheses of `transpose_weingartenMap_of_parametrized`, `weingartenMap nField (σ r)`
satisfies `IsWeingartenMatrix (nField (σ r))`. -/
theorem isWeingartenMatrix_weingartenMap_of_parametrized
    {σ : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {r : Fin 2 → ℝ} {nField : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hσ : ContDiffAt ℝ 2 σ r)
    (hcross : crossProduct (fun i ↦ paramJacobian σ r i 0) (fun i ↦ paramJacobian σ r i 1) ≠ 0)
    (hn : DifferentiableAt ℝ nField (σ r))
    (hn_eq : (fun s ↦ nField (σ s)) =ᶠ[𝓝 r] fun s ↦ explicitUnitNormal (paramJacobian σ s)) :
    IsWeingartenMatrix (nField (σ r)) (weingartenMap nField (σ r)) :=
  ⟨transpose_weingartenMap_of_parametrized hσ hcross hn hn_eq, weingartenMap_mulVec_normal <| by
    rw [show nField (σ r) = explicitUnitNormal (paramJacobian σ r) from hn_eq.self_of_nhds]
    exact isUnitNormal_explicitUnitNormal hcross⟩
end WeingartenSymmetry

/-! ### Non-vacuity witnesses on flat and curved surfaces -/

section Witnesses

/-- Non-vacuity witness for the explicit–implicit equivalence theorem on the horizontal plane
parametrization `φ(r₀, r₁) = (r₀, r₁, 0)` and coordinate function `u(x) = x₀`. -/
theorem exists_explicitScalarTangentialGrad_eq_scalarTangentialGrad :
    ∃ (u : (Fin 3 → ℝ) → ℝ) (φ : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (r : Fin 2 → ℝ),
      DifferentiableAt ℝ u (φ r) ∧ DifferentiableAt ℝ φ r ∧
        crossProduct (fun i ↦ paramJacobian φ r i 0) (fun i ↦ paramJacobian φ r i 1) ≠ 0 ∧
        explicitScalarTangentialGrad (paramJacobian φ r) (u ∘ φ) r =
          scalarTangentialGrad (explicitUnitNormal (paramJacobian φ r)) u (φ r) := by
  let Lφ : (Fin 2 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ match i with
      | 0 => ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)
      | 1 => ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
      | 2 => 0
  let Lu : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  have hcol (a : Fin 2) : (fun i ↦ paramJacobian Lφ 0 i a) = Pi.single a.castSucc 1 := by
    ext i
    have hcomp : (fun s : Fin 2 → ℝ ↦ Lφ s i) =
        (ContinuousLinearMap.proj (R := ℝ) i).comp Lφ := rfl
    rw [paramJacobian_apply, hcomp, ContinuousLinearMap.fderiv]
    fin_cases a <;> fin_cases i <;> simp [Lφ]
  have hcross : crossProduct (fun i ↦ paramJacobian Lφ 0 i 0)
      (fun i ↦ paramJacobian Lφ 0 i 1) ≠ 0 := by
    rw [hcol 0, hcol 1]; intro h0; have h2 := congrFun h0 2; simp [crossProduct] at h2
  exact ⟨Lu, Lφ, 0, Lu.differentiableAt, Lφ.differentiableAt, hcross,
    explicitScalarTangentialGrad_comp_eq_scalarTangentialGrad_explicitUnitNormal
      Lu.differentiableAt Lφ.differentiableAt hcross⟩

/-- Curved non-vacuity witness on the unit sphere level-set `φ(y) = ½(y₀² + y₁² + y₂² - 1)` at
the north pole `e₂ = (0, 0, 1)`: `φ` is `C²`, `∇φ(e₂) = e₂ ≠ 0`, and the implicit Weingarten map
equals `tangentProj e₂` with nonzero mean curvature `2`. -/
theorem exists_curved_weingartenMap_implicitUnitNormal :
    ∃ (φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ),
      ContDiffAt ℝ 2 φ x ∧ ambientGrad φ x ≠ 0 ∧
        IsWeingartenMatrix (implicitUnitNormal (ambientGrad φ x))
          (weingartenMap (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x) ∧
        meanCurvature (fun y ↦ implicitUnitNormal (ambientGrad φ y)) x = 2 := by
  let φ : (Fin 3 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (∑ i : Fin 3, y i * y i - 1)
  let e₂ : Fin 3 → ℝ := Pi.single (2 : Fin 3) 1
  have hp_cd (i : Fin 3) : ContDiff ℝ 2 (fun y : Fin 3 → ℝ ↦ y i) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
  have hφ_cd : ContDiff ℝ 2 φ :=
    contDiff_const.mul ((ContDiff.sum fun i _ ↦ (hp_cd i).mul (hp_cd i)).sub contDiff_const)
  have hp_diff (y : Fin 3 → ℝ) (i : Fin 3) : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ z i) y :=
    (hp_cd i).contDiffAt.differentiableAt (by norm_num)
  have hp_grad (y : Fin 3 → ℝ) (i : Fin 3) :
      ambientGrad (fun z : Fin 3 → ℝ ↦ z i) y = Pi.single i 1 := by
    ext j
    have hproj : (fun z : Fin 3 → ℝ ↦ z i) = ContinuousLinearMap.proj (R := ℝ) i := rfl
    rw [ambientGrad_apply, hproj, ContinuousLinearMap.fderiv]; simp [Pi.single_apply, eq_comm]
  have hgrad_id : ambientGrad φ = fun y ↦ y := by
    funext y
    have hsum_diff : DifferentiableAt ℝ (fun z : Fin 3 → ℝ ↦ ∑ i : Fin 3, z i * z i) y :=
      DifferentiableAt.fun_sum fun i _ ↦ (hp_diff y i).fun_mul (hp_diff y i)
    rw [show φ = fun z ↦ (1 / 2 : ℝ) * (∑ i : Fin 3, z i * z i - 1) from rfl,
      ambientGrad_smul _ (hsum_diff.fun_sub (differentiableAt_const 1)),
      ambientGrad_sub hsum_diff (differentiableAt_const 1), ambientGrad_const, sub_zero,
      ambientGrad_sum Finset.univ (fun i _ ↦ (hp_diff y i).fun_mul (hp_diff y i))]
    ext j
    simp only [Pi.smul_apply, Finset.sum_apply, ambientGrad_mul (hp_diff y _) (hp_diff y _),
      hp_grad, Pi.add_apply, Pi.single_apply, smul_eq_mul, Finset.mul_sum]
    have : ∑ i : Fin 3, (1 / 2 : ℝ) * (y i * (if j = i then 1 else 0) +
        y i * (if j = i then 1 else 0)) = ∑ i : Fin 3, if j = i then y i else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
    rw [this, Finset.sum_ite_eq]; simp
  have he₂_unit : IsUnitNormal e₂ := by rw [isUnitNormal_def, dotProduct_single]; simp [e₂]
  have hg_ne : ambientGrad φ e₂ ≠ 0 := by rw [hgrad_id]; exact he₂_unit.ne_zero
  refine ⟨φ, e₂, hφ_cd.contDiffAt, hg_ne,
    isWeingartenMatrix_weingartenMap_implicitUnitNormal hφ_cd.contDiffAt hg_ne, ?_⟩
  rw [meanCurvature_def, weingartenMap_implicitUnitNormal hφ_cd.contDiffAt hg_ne,
    ambientHessian_def, hgrad_id, ambientJacobian_id, he₂_unit.sqrt_dotProduct, inv_one, one_smul,
    Matrix.mul_one, implicitUnitNormal_of_isUnitNormal he₂_unit,
    tangentProj_mul_tangentProj he₂_unit, trace_tangentProj_eq_two he₂_unit]

end Witnesses

end TangentialCalculus
