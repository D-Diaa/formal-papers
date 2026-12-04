module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multidimensional Parabolic Operators in Divergence Form and Orthogonal Covariance

This module develops coordinate partial derivatives, trace-form and divergence-form parabolic
differential operators, regularized classical solution predicates, diffusivity-tensor
classifications, drift–diffusion equivalence, directional averaging for diagonal diffusivities,
orthogonal coordinate covariance, and pointwise spectral diagonalization on
`EuclideanSpace ℝ (Fin d)` (`d : ℕ`).

## Main declarations

* `TauCeti.PDE.coordPartial`, `TauCeti.PDE.coordSecondPartial`,
  `TauCeti.PDE.coordPartial_eq_inner_gradient`: first- and second-order coordinate partial
  derivatives along `EuclideanSpace.basisFun (Fin d) ℝ`.
* `TauCeti.PDE.traceParabolicOp`, `TauCeti.PDE.divParabolicFlux`, `TauCeti.PDE.divParabolicOp`,
  `TauCeti.PDE.divParabolicOp_eq_sum`, `TauCeti.PDE.nonlinearDivParabolicFlux`,
  `TauCeti.PDE.nonlinearDivParabolicOp`, `TauCeti.PDE.nonlinearDivParabolicOp_const_state`:
  trace-form, linear divergence-form, and quasilinear divergence-form parabolic operators.
* `TauCeti.PDE.IsTraceParabolicOn`, `TauCeti.PDE.IsDivParabolicOn`,
  `TauCeti.PDE.IsNonconsAdvDiffOn`, `TauCeti.PDE.IsConsAdvDiffOn`,
  `TauCeti.PDE.IsNonlinearDivParabolicOn`: classical solution predicates on $I \times \Omega$
  enforcing pointwise temporal differentiability, spatial $C^2$ regularity, and (for divergence
  forms) flux differentiability alongside the pointwise PDE identity.
* `TauCeti.PDE.IsDiagonalDiffusivity`, `TauCeti.PDE.IsIsotropicDiffusivity`,
  `TauCeti.PDE.IsSymmPosSemidefDiffusivity`: diffusivity-tensor predicates on $I \times \Omega$.
* `TauCeti.PDE.diffusivityDriftVector`, `TauCeti.PDE.effectiveAdvectionVelocity`,
  `TauCeti.PDE.divParabolicOp_eq_inner_drift_add_traceParabolicOp`,
  `TauCeti.PDE.isConsAdvDiffOn_iff_isNonconsAdvDiffOn_effectiveAdvectionVelocity`: drift vector
  $b_j = \sum_i \partial_{x_i} A_{i,j}$, effective advection velocity $f - b$, and equivalence
  between conservative and nonconservative advection–diffusion formulations.
* `TauCeti.PDE.divParabolicOp_of_isDiagonalDiffusivity`,
  `TauCeti.PDE.divParabolicOp_diagonal_eq_average`,
  `TauCeti.PDE.add_mul_divParabolicOp_diagonal_eq_average`: diagonal collapse and $d$-dimensional
  directional averaging with $d$-scaled diffusivities.
* `TauCeti.PDE.pointwiseDiv_conj_linearIsometryEquiv`,
  `TauCeti.PDE.divParabolicOp_orthogonal_covariance`,
  `TauCeti.PDE.exists_unitaryGroup_diagonalize_isSymm`,
  `TauCeti.PDE.exists_unitaryGroup_diagonalize_posSemidef`: orthogonal invariance of pointwise
  divergence, coordinate covariance of $\mathrm{div}(A \nabla u)$ under any $\Theta \in
  \mathrm{O}(d)$, and pointwise spectral diagonalization for symmetric and positive semidefinite
  diffusivities.
* `TauCeti.PDE.planarQuadraticHeatSol`, `TauCeti.PDE.planarIndicatorOrigin`: smooth planar ($d=2$)
  positive solution witnesses, discontinuous negative witnesses rejecting totalized-derivative
  false positives for `IsTraceParabolicOn`, `IsDivParabolicOn`, and `IsNonconsAdvDiffOn`, and
  concrete negative diffusivity-tensor witnesses for `IsDiagonalDiffusivity`,
  `IsIsotropicDiffusivity`, and `IsSymmPosSemidefDiffusivity`.

## Source correspondence

* `sec:sl-divergence` — module overview and conventions on `EuclideanSpace ℝ (Fin d)`.
* `def:sl-parabolic-operators` — `TauCeti.PDE.coordPartial`, `TauCeti.PDE.coordSecondPartial`,
  `TauCeti.PDE.traceParabolicOp`, `TauCeti.PDE.divParabolicFlux`, `TauCeti.PDE.divParabolicOp`,
  `TauCeti.PDE.nonlinearDivParabolicOp`, `TauCeti.PDE.IsTraceParabolicOn`,
  `TauCeti.PDE.IsDivParabolicOn`, `TauCeti.PDE.IsNonconsAdvDiffOn`, `TauCeti.PDE.IsConsAdvDiffOn`,
  `TauCeti.PDE.IsNonlinearDivParabolicOn`, `TauCeti.PDE.IsDiagonalDiffusivity`,
  `TauCeti.PDE.IsIsotropicDiffusivity`, `TauCeti.PDE.IsSymmPosSemidefDiffusivity`.
* `thm:sl-drift-diffusion` — `TauCeti.PDE.diffusivityDriftVector`,
  `TauCeti.PDE.effectiveAdvectionVelocity`,
  `TauCeti.PDE.divParabolicOp_eq_inner_drift_add_traceParabolicOp`,
  `TauCeti.PDE.isConsAdvDiffOn_iff_isNonconsAdvDiffOn_effectiveAdvectionVelocity`.
* `thm:sl-directional-averaging` — `TauCeti.PDE.divParabolicOp_of_isDiagonalDiffusivity`,
  `TauCeti.PDE.divParabolicOp_diagonal_eq_average`,
  `TauCeti.PDE.add_mul_divParabolicOp_diagonal_eq_average`.
* `thm:sl-orthogonal-covariance` — `TauCeti.PDE.pointwiseDiv_conj_linearIsometryEquiv`,
  `TauCeti.PDE.divParabolicOp_orthogonal_covariance`,
  `TauCeti.PDE.exists_unitaryGroup_diagonalize_isSymm`,
  `TauCeti.PDE.exists_unitaryGroup_diagonalize_posSemidef`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace Matrix Set
open scoped ContDiff Gradient InnerProductSpace Matrix

/-! ### Coordinate partial derivatives and multidimensional parabolic operators -/

section Operators

variable {d : ℕ}
variable {w v : EuclideanSpace ℝ (Fin d) → ℝ}
variable {A μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
variable {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
variable {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
variable {I I₁ I₂ : Set ℝ} {Ω Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}

/-- First-order coordinate partial derivative $\partial_{x_i} w(x) = D w(x)(e_i)$ of a scalar
function $w : \mathbb{R}^d \to \mathbb{R}$ along the $i$-th standard basis vector. -/
def coordPartial (w : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ w x (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem coordPartial_def (w : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial w i x = fderiv ℝ w x (EuclideanSpace.basisFun (Fin d) ℝ i) := rfl

@[simp, grind =]
theorem coordPartial_apply (w : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial w i x = fderiv ℝ w x (EuclideanSpace.basisFun (Fin d) ℝ i) := rfl

/-- Second-order coordinate partial derivative
$\partial_{x_i}\partial_{x_j} w(x) = \partial_{x_i}(\partial_{x_j} w)(x)$. -/
def coordSecondPartial (w : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coordPartial (fun y ↦ coordPartial w j y) i x

theorem coordSecondPartial_def (w : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSecondPartial w i j x = coordPartial (fun y ↦ coordPartial w j y) i x := rfl

@[simp, grind =]
theorem coordSecondPartial_apply (w : EuclideanSpace ℝ (Fin d) → ℝ) (i j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordSecondPartial w i j x =
      fderiv ℝ (fun y ↦ fderiv ℝ w y (EuclideanSpace.basisFun (Fin d) ℝ j)) x
        (EuclideanSpace.basisFun (Fin d) ℝ i) := rfl

/-- The $i$-th coordinate partial derivative equals the inner product of the gradient with the
$i$-th standard basis vector. -/
theorem coordPartial_eq_inner_gradient (w : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial w i x = ⟪gradient w x, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ := by
  rw [coordPartial_def, inner_gradient_left]

/-- The $i$-th coordinate of the gradient $\nabla w(x)$ is the $i$-th coordinate partial derivative
$\partial_{x_i} w(x)$. -/
theorem gradient_apply_eq_coordPartial (w : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient w x i = coordPartial w i x := by
  rw [coordPartial_eq_inner_gradient, real_inner_comm]
  simpa using (EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply (gradient w x) i

/-- Coordinate partial derivative of a constant scalar function vanishes. -/
theorem coordPartial_const (c : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) i x = 0 := by simp

/-- Second coordinate partial derivative of a constant scalar function vanishes. -/
theorem coordSecondPartial_const (c : ℝ) (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordSecondPartial (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) i j x = 0 := by simp

/-- Linearity of `coordPartial` under pointwise addition of differentiable functions. -/
theorem coordPartial_add {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin d) :
    coordPartial (fun y ↦ v y + w y) i x = coordPartial v i x + coordPartial w i x := by
  rw [coordPartial_def, coordPartial_def, coordPartial_def, fderiv_fun_add hv hw]; rfl

/-- Linearity of `coordPartial` under constant scalar multiplication. -/
theorem coordPartial_const_mul (c : ℝ) (w : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    coordPartial (fun y ↦ c * w y) i x = c * coordPartial w i x := by
  rw [coordPartial_def, coordPartial_def]
  have hfun : (fun y ↦ c * w y) = c • w := rfl
  rw [hfun, fderiv_const_smul_field]; rfl

/-- Linearity of `coordPartial` under finite sums of differentiable functions. -/
theorem coordPartial_finset_sum {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hg : ∀ k ∈ s, DifferentiableAt ℝ (g k) x) (i : Fin d) :
    coordPartial (fun y ↦ ∑ k ∈ s, g k y) i x = ∑ k ∈ s, coordPartial (g k) i x := by
  rw [coordPartial_def, fderiv_fun_sum hg, sum_apply]; rfl

/-- Product rule for `coordPartial`. -/
theorem coordPartial_mul {x : EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) (i : Fin d) :
    coordPartial (fun y ↦ v y * w y) i x =
      v x * coordPartial w i x + w x * coordPartial v i x := by
  rw [coordPartial_def, coordPartial_def, coordPartial_def, fderiv_fun_mul hv hw]; simp

/-- A function that is `C^2` at `x` has each first coordinate partial derivative differentiable at
`x`. -/
theorem differentiableAt_coordPartial_of_contDiffAt {x : EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffAt ℝ 2 w x) (j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ coordPartial w j y) x :=
  ((hw.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

/-- A function that is `C^2` at `x` has differentiable gradient at `x`. -/
theorem differentiableAt_gradient_of_contDiffAt {x : EuclideanSpace ℝ (Fin d)}
    (hw : ContDiffAt ℝ 2 w x) :
    DifferentiableAt ℝ (gradient w) x :=
  (hw.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-- Pointwise divergence on `EuclideanSpace ℝ (Fin d)` expands as the sum of coordinate partial
derivatives of the vector field components when the field is differentiable at `x`. -/
theorem pointwiseDiv_eq_sum_coordPartial {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hF : DifferentiableAt ℝ F x) :
    pointwiseDiv F x = ∑ i : Fin d, coordPartial (fun y ↦ F y i) i x := by
  rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ F y i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ F x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
  rw [coordPartial_def, hproj.fderiv]
  change ⟪EuclideanSpace.basisFun (Fin d) ℝ i,
      fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i)⟫_ℝ =
    fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i) i
  simpa using ((EuclideanSpace.basisFun (Fin d) ℝ).repr_apply_apply
    (fderiv ℝ F x (EuclideanSpace.basisFun (Fin d) ℝ i)) i).symm

/-- Trace-form second-order parabolic operator
$\sum_{i,j} \mu_{i,j}(x, t) \partial_{x_i}\partial_{x_j} u(x, t)$. -/
def traceParabolicOp (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, μ x t i j * coordSecondPartial (fun y ↦ u y t) i j x

theorem traceParabolicOp_def (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    traceParabolicOp μ u x t =
      ∑ i : Fin d, ∑ j : Fin d, μ x t i j * coordSecondPartial (fun y ↦ u y t) i j x := rfl

@[simp, grind =]
theorem traceParabolicOp_apply (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    traceParabolicOp μ u x t =
      ∑ i : Fin d, ∑ j : Fin d, μ x t i j * coordSecondPartial (fun y ↦ u y t) i j x := rfl

/-- Linear diffusive flux $x \mapsto A(x, t) \nabla_x u(x, t)$ at fixed time $t \in \mathbb{R}$. -/
def divParabolicFlux (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (A x t) (gradient (fun y ↦ u y t) x)

theorem divParabolicFlux_def (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divParabolicFlux A u t x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A x t) (gradient (fun y ↦ u y t) x) := rfl

@[simp, grind =]
theorem divParabolicFlux_apply (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    divParabolicFlux A u t x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A x t) (gradient (fun y ↦ u y t) x) := rfl

/-- Coordinate formula for the diffusive flux:
$(A(x, t) \nabla_x u(x, t))_i = \sum_j A_{i,j}(x, t) \partial_{x_j} u(x, t)$. -/
theorem divParabolicFlux_apply_coord (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    divParabolicFlux A u t x i =
      ∑ j : Fin d, A x t i j * coordPartial (fun z ↦ u z t) j x := by
  rw [divParabolicFlux_def, Matrix.toEuclideanCLM_apply_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gradient_apply_eq_coordPartial]

/-- Linear divergence-form parabolic operator $\mathrm{div}_x(A(x, t) \nabla_x u(x, t))$. -/
def divParabolicOp (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  pointwiseDiv (divParabolicFlux A u t) x

theorem divParabolicOp_def (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    divParabolicOp A u x t = pointwiseDiv (divParabolicFlux A u t) x := rfl

@[simp, grind =]
theorem divParabolicOp_apply (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    divParabolicOp A u x t = pointwiseDiv (divParabolicFlux A u t) x := rfl

/-- Coordinate expansion of the divergence-form parabolic operator when the flux
$y \mapsto A(y, t) \nabla_y u(y, t)$ is differentiable at $x$:
$\mathrm{div}(A \nabla u)(x, t) = \sum_i \partial_{x_i}(\sum_j A_{i,j} \partial_{x_j} u)(x, t)$. -/
theorem divParabolicOp_eq_sum {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hflux : DifferentiableAt ℝ (divParabolicFlux A u t) x) :
    divParabolicOp A u x t =
      ∑ i : Fin d, coordPartial
        (fun y ↦ ∑ j : Fin d, A y t i j * coordPartial (fun z ↦ u z t) j y) i x := by
  rw [divParabolicOp_def, pointwiseDiv_eq_sum_coordPartial hflux]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ divParabolicFlux A u t y i) =
      fun y ↦ ∑ j : Fin d, A y t i j * coordPartial (fun z ↦ u z t) j y :=
    funext fun y ↦ divParabolicFlux_apply_coord A u t y i
  rw [hfun]

/-- Quasilinear divergence-form parabolic flux
$y \mapsto A(y, t, u(y, t), \nabla_y u(y, t)) \nabla_y u(y, t)$ at fixed time $t$. -/
def nonlinearDivParabolicFlux
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (A x t (u x t) (gradient (fun z ↦ u z t) x))
    (gradient (fun z ↦ u z t) x)

theorem nonlinearDivParabolicFlux_def
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearDivParabolicFlux A u t x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A x t (u x t) (gradient (fun z ↦ u z t) x))
        (gradient (fun z ↦ u z t) x) := rfl

@[simp, grind =]
theorem nonlinearDivParabolicFlux_apply
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlinearDivParabolicFlux A u t x =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A x t (u x t) (gradient (fun z ↦ u z t) x))
        (gradient (fun z ↦ u z t) x) := rfl

/-- Quasilinear divergence-form parabolic operator
$\mathrm{div}_x(A(x, t, u(x, t), \nabla_x u(x, t)) \nabla_x u(x, t))$. -/
def nonlinearDivParabolicOp
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  pointwiseDiv (nonlinearDivParabolicFlux A u t) x

theorem nonlinearDivParabolicOp_def
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    nonlinearDivParabolicOp A u x t = pointwiseDiv (nonlinearDivParabolicFlux A u t) x := rfl

@[simp, grind =]
theorem nonlinearDivParabolicOp_apply
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    nonlinearDivParabolicOp A u x t =
      pointwiseDiv (fun y ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A y t (u y t) (gradient (fun z ↦ u z t) y))
          (gradient (fun z ↦ u z t) y)) x := rfl

/-- When a quasilinear diffusivity tensor depends only on $(y, t)$ and not on $(u, \nabla u)$,
`nonlinearDivParabolicOp` reduces identically to `divParabolicOp`. -/
theorem nonlinearDivParabolicOp_const_state
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    nonlinearDivParabolicOp (fun y s _ _ ↦ A y s) u x t = divParabolicOp A u x t := rfl

/-! ### Regularized classical parabolic and advection–diffusion PDE predicates -/

/-- Classical solution of the trace-form parabolic equation
$\partial_t u = \sum_{i,j} \mu_{i,j} \partial_{x_i}\partial_{x_j} u$ on $I \times \Omega$,
requiring temporal differentiability and spatial $C^2$ regularity at every point of
$I \times \Omega$. -/
def IsTraceParabolicOn (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
    deriv (u x) t = traceParabolicOp μ u x t

theorem isTraceParabolicOn_def (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsTraceParabolicOn μ I Ω u =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        deriv (u x) t = traceParabolicOp μ u x t) := rfl

@[simp, grind =]
theorem isTraceParabolicOn_iff :
    IsTraceParabolicOn μ I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        deriv (u x) t = traceParabolicOp μ u x t := Iff.rfl

/-- Domain monotonicity for classical trace-form parabolic solutions. -/
theorem IsTraceParabolicOn.mono (h : IsTraceParabolicOn μ I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsTraceParabolicOn μ I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Classical solution of the divergence-form parabolic equation
$\partial_t u = \mathrm{div}(A \nabla u)$ on $I \times \Omega$, requiring temporal
differentiability, spatial $C^2$ regularity, and differentiability of the diffusive flux at every
point of $I \times \Omega$. -/
def IsDivParabolicOn (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (divParabolicFlux A u t) x ∧
    deriv (u x) t = divParabolicOp A u x t

theorem isDivParabolicOn_def (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsDivParabolicOn A I Ω u =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (divParabolicFlux A u t) x ∧
        deriv (u x) t = divParabolicOp A u x t) := rfl

@[simp, grind =]
theorem isDivParabolicOn_iff :
    IsDivParabolicOn A I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (divParabolicFlux A u t) x ∧
        deriv (u x) t = divParabolicOp A u x t := Iff.rfl

/-- Domain monotonicity for classical divergence-form parabolic solutions. -/
theorem IsDivParabolicOn.mono (h : IsDivParabolicOn A I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsDivParabolicOn A I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Classical solution of the nonconservative advection–diffusion equation
$\partial_t u + \langle f, \nabla u \rangle = \sum_{i,j} \mu_{i,j} \partial_{x_i}\partial_{x_j} u$
on $I \times \Omega$, enforcing temporal differentiability and spatial $C^2$ regularity. -/
def IsNonconsAdvDiffOn (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
    deriv (u x) t + ⟪f x t, gradient (fun y ↦ u y t) x⟫_ℝ = traceParabolicOp μ u x t

theorem isNonconsAdvDiffOn_def (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (μ : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsNonconsAdvDiffOn f μ I Ω u =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        deriv (u x) t + ⟪f x t, gradient (fun y ↦ u y t) x⟫_ℝ =
          traceParabolicOp μ u x t) := rfl

@[simp, grind =]
theorem isNonconsAdvDiffOn_iff :
    IsNonconsAdvDiffOn f μ I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        deriv (u x) t + ⟪f x t, gradient (fun y ↦ u y t) x⟫_ℝ =
          traceParabolicOp μ u x t := Iff.rfl

/-- Domain monotonicity for classical nonconservative advection–diffusion solutions. -/
theorem IsNonconsAdvDiffOn.mono (h : IsNonconsAdvDiffOn f μ I₂ Ω₂ u)
    (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsNonconsAdvDiffOn f μ I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Classical solution of the conservative-diffusion advection–diffusion equation
$\partial_t u + \langle f, \nabla u \rangle = \mathrm{div}(A \nabla u)$ on $I \times \Omega$,
enforcing temporal differentiability, spatial $C^2$ regularity, and flux differentiability. -/
def IsConsAdvDiffOn (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (divParabolicFlux A u t) x ∧
    deriv (u x) t + ⟪f x t, gradient (fun y ↦ u y t) x⟫_ℝ = divParabolicOp A u x t

theorem isConsAdvDiffOn_def (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsConsAdvDiffOn f A I Ω u =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (divParabolicFlux A u t) x ∧
        deriv (u x) t + ⟪f x t, gradient (fun y ↦ u y t) x⟫_ℝ =
          divParabolicOp A u x t) := rfl

@[simp, grind =]
theorem isConsAdvDiffOn_iff :
    IsConsAdvDiffOn f A I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (divParabolicFlux A u t) x ∧
        deriv (u x) t + ⟪f x t, gradient (fun y ↦ u y t) x⟫_ℝ =
          divParabolicOp A u x t := Iff.rfl

/-- Domain monotonicity for classical conservative-diffusion advection–diffusion solutions. -/
theorem IsConsAdvDiffOn.mono (h : IsConsAdvDiffOn f A I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsConsAdvDiffOn f A I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- Classical solution of the quasilinear divergence-form parabolic equation
$\partial_t u = \mathrm{div}(A(x, t, u, \nabla u) \nabla u)$ on $I \times \Omega$, enforcing
temporal differentiability, spatial $C^2$ regularity, and differentiability of the quasilinear
flux at every point of $I \times \Omega$. -/
def IsNonlinearDivParabolicOn
    (A : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
    DifferentiableAt ℝ (nonlinearDivParabolicFlux A u t) x ∧
    deriv (u x) t = nonlinearDivParabolicOp A u x t

theorem isNonlinearDivParabolicOn_def
    (B : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    IsNonlinearDivParabolicOn B I Ω u =
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (nonlinearDivParabolicFlux B u t) x ∧
        deriv (u x) t = nonlinearDivParabolicOp B u x t) := rfl

@[simp, grind =]
theorem isNonlinearDivParabolicOn_iff
    {B : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} :
    IsNonlinearDivParabolicOn B I Ω u ↔
      ∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (u x) t ∧ ContDiffAt ℝ 2 (fun y ↦ u y t) x ∧
        DifferentiableAt ℝ (nonlinearDivParabolicFlux B u t) x ∧
        deriv (u x) t = nonlinearDivParabolicOp B u x t := Iff.rfl

/-- Domain monotonicity for classical quasilinear divergence-form parabolic solutions. -/
theorem IsNonlinearDivParabolicOn.mono
    {B : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (h : IsNonlinearDivParabolicOn B I₂ Ω₂ u) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsNonlinearDivParabolicOn B I₁ Ω₁ u :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- When a quasilinear diffusivity tensor is independent of $(u, \nabla u)$, classical solutions
of the quasilinear divergence-form PDE coincide with classical solutions of the linear
divergence-form PDE. -/
theorem isNonlinearDivParabolicOn_const_state_iff :
    IsNonlinearDivParabolicOn (fun y s _ _ ↦ A y s) I Ω u ↔ IsDivParabolicOn A I Ω u := Iff.rfl

/-- Zero advection reduces `IsNonconsAdvDiffOn` to `IsTraceParabolicOn`. -/
theorem isNonconsAdvDiffOn_zero_iff :
    IsNonconsAdvDiffOn (fun _ _ ↦ 0) μ I Ω u ↔ IsTraceParabolicOn μ I Ω u := by
  simp [isNonconsAdvDiffOn_iff, isTraceParabolicOn_iff]

/-- Zero advection reduces `IsConsAdvDiffOn` to `IsDivParabolicOn`. -/
theorem isConsAdvDiffOn_zero_iff :
    IsConsAdvDiffOn (fun _ _ ↦ 0) A I Ω u ↔ IsDivParabolicOn A I Ω u := by
  simp [isConsAdvDiffOn_iff, isDivParabolicOn_iff]

/-! ### Diffusivity-tensor structural predicates -/

/-- A diffusivity tensor field $A(x, t)$ is diagonal on $I \times \Omega$ if $A(x, t)$ is a
diagonal matrix for every $(t, x) \in I \times \Omega$. -/
def IsDiagonalDiffusivity (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, Matrix.IsDiag (A x t)

theorem isDiagonalDiffusivity_def (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsDiagonalDiffusivity A I Ω = (∀ t ∈ I, ∀ x ∈ Ω, Matrix.IsDiag (A x t)) := rfl

@[simp, grind =]
theorem isDiagonalDiffusivity_iff :
    IsDiagonalDiffusivity A I Ω ↔ ∀ t ∈ I, ∀ x ∈ Ω, Matrix.IsDiag (A x t) := Iff.rfl

/-- A diffusivity tensor field $A(x, t)$ is isotropic on $I \times \Omega$ if there exists a scalar
diffusivity $\nu(x, t)$ such that $A(x, t) = \nu(x, t) I_d$ on $I \times \Omega$. -/
def IsIsotropicDiffusivity (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
    ∀ t ∈ I, ∀ x ∈ Ω, A x t = Matrix.diagonal (fun _ : Fin d ↦ ν x t)

theorem isIsotropicDiffusivity_def (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsIsotropicDiffusivity A I Ω =
      (∃ ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        ∀ t ∈ I, ∀ x ∈ Ω, A x t = Matrix.diagonal (fun _ : Fin d ↦ ν x t)) := rfl

@[simp, grind =]
theorem isIsotropicDiffusivity_iff :
    IsIsotropicDiffusivity A I Ω ↔
      ∃ ν : EuclideanSpace ℝ (Fin d) → ℝ → ℝ,
        ∀ t ∈ I, ∀ x ∈ Ω, A x t = Matrix.diagonal (fun _ : Fin d ↦ ν x t) := Iff.rfl

/-- Every isotropic diffusivity tensor is diagonal. -/
theorem IsIsotropicDiffusivity.isDiagonalDiffusivity (hA : IsIsotropicDiffusivity A I Ω) :
    IsDiagonalDiffusivity A I Ω := by
  obtain ⟨ν, hν⟩ := hA
  intro t ht x hx
  rw [hν t ht x hx]
  exact Matrix.isDiag_diagonal _

/-- A diffusivity tensor field $A(x, t)$ is symmetric positive semidefinite on $I \times \Omega$ if
$A(x, t)$ is symmetric and positive semidefinite at every $(t, x) \in I \times \Omega$. -/
def IsSymmPosSemidefDiffusivity (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I, ∀ x ∈ Ω, (A x t).PosSemidef

theorem isSymmPosSemidefDiffusivity_def
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsSymmPosSemidefDiffusivity A I Ω =
      (∀ t ∈ I, ∀ x ∈ Ω, (A x t).PosSemidef) := rfl

@[simp, grind =]
theorem isSymmPosSemidefDiffusivity_iff :
    IsSymmPosSemidefDiffusivity A I Ω ↔
      ∀ t ∈ I, ∀ x ∈ Ω, (A x t).PosSemidef := Iff.rfl

/-- Every symmetric positive semidefinite diffusivity tensor is symmetric at each point. -/
theorem IsSymmPosSemidefDiffusivity.isSymm (hA : IsSymmPosSemidefDiffusivity A I Ω)
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    (A x t).IsSymm :=
  (hA t ht x hx).isHermitian

end Operators

/-! ### Drift–diffusion equivalence and diagonal directional averaging -/

section DriftDiffusionAndAveraging

variable {d : ℕ}

/-- Diffusivity-induced drift vector $b(x, t) \in \mathbb{R}^d$ with $j$-th coordinate
$b_j(x, t) = \sum_i \partial_{x_i} A_{i,j}(x, t)$, measuring the first-order transport created by
spatial variation of the diffusivity tensor $A$. -/
def diffusivityDriftVector (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d, coordPartial (fun y ↦ A y t i j) i x

theorem diffusivityDriftVector_def (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    diffusivityDriftVector A x t =
      WithLp.toLp 2 fun j : Fin d ↦ ∑ i : Fin d, coordPartial (fun y ↦ A y t i j) i x := rfl

@[simp, grind =]
theorem diffusivityDriftVector_apply (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) (j : Fin d) :
    diffusivityDriftVector A x t j = ∑ i : Fin d, coordPartial (fun y ↦ A y t i j) i x := rfl

/-- Effective advection velocity $f_{\mathrm{eff}}(x, t) = f(x, t) - b(x, t)$ obtained when
rewriting $\partial_t u + \langle f, \nabla u \rangle = \mathrm{div}(A \nabla u)$ in trace
form. -/
def effectiveAdvectionVelocity (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  f x t - diffusivityDriftVector A x t

theorem effectiveAdvectionVelocity_def
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    effectiveAdvectionVelocity f A x t = f x t - diffusivityDriftVector A x t := rfl

@[simp, grind =]
theorem effectiveAdvectionVelocity_apply
    (f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    effectiveAdvectionVelocity f A x t = f x t - diffusivityDriftVector A x t := rfl

/-- Differentiability of every matrix entry $y \mapsto A_{i,j}(y, t)$ at $x$ together with
$C^2$ spatial regularity of $u(\cdot, t)$ at $x$ guarantees differentiability of the diffusive
flux $y \mapsto A(y, t) \nabla_y u(y, t)$ at $x$. -/
theorem differentiableAt_divParabolicFlux_of_entries
    {A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hA : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ A y t i j) x)
    (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) :
    DifferentiableAt ℝ (divParabolicFlux A u t) x := by
  have hcoord : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ divParabolicFlux A u t y i) x := by
    intro i
    have hfun : (fun y ↦ divParabolicFlux A u t y i) =
        fun y ↦ ∑ j : Fin d, A y t i j * coordPartial (fun z ↦ u z t) j y :=
      funext fun y ↦ divParabolicFlux_apply_coord A u t y i
    rw [hfun]
    exact DifferentiableAt.fun_sum fun j _ ↦
      (hA i j).fun_mul (differentiableAt_coordPartial_of_contDiffAt hu j)
  exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.differentiableAt.comp
    x (differentiableAt_pi.mpr hcoord)

/-- **Drift–diffusion expansion.** If every entry $y \mapsto A_{i,j}(y, t)$ is differentiable at
$x$ and $y \mapsto u(y, t)$ is $C^2$ at $x$, then
$\mathrm{div}(A \nabla u)(x, t) = \langle b(x, t), \nabla u(x, t) \rangle +
\sum_{i,j} A_{i,j}(x, t) \partial_{x_i}\partial_{x_j} u(x, t)$, where
$b_j = \sum_i \partial_{x_i} A_{i,j}$. -/
theorem divParabolicOp_eq_inner_drift_add_traceParabolicOp
    {A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hA : ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ A y t i j) x)
    (hu : ContDiffAt ℝ 2 (fun y ↦ u y t) x) :
    divParabolicOp A u x t =
      ⟪diffusivityDriftVector A x t, gradient (fun y ↦ u y t) x⟫_ℝ +
        traceParabolicOp A u x t := by
  rw [divParabolicOp_eq_sum (differentiableAt_divParabolicFlux_of_entries hA hu)]
  have hterm : ∀ i : Fin d,
      coordPartial (fun y ↦ ∑ j : Fin d, A y t i j * coordPartial (fun z ↦ u z t) j y) i x =
        ∑ j : Fin d,
          (coordPartial (fun y ↦ A y t i j) i x * coordPartial (fun z ↦ u z t) j x +
            A x t i j * coordSecondPartial (fun y ↦ u y t) i j x) := by
    intro i
    rw [coordPartial_finset_sum Finset.univ
      (g := fun j y ↦ A y t i j * coordPartial (fun z ↦ u z t) j y)
      (fun j _ ↦ (hA i j).fun_mul (differentiableAt_coordPartial_of_contDiffAt hu j)) i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coordPartial_mul (hA i j) (differentiableAt_coordPartial_of_contDiffAt hu j),
      coordSecondPartial_def]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [traceParabolicOp_def]
  congr 1
  rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, diffusivityDriftVector_apply, gradient_apply_eq_coordPartial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Equivalence of conservative and nonconservative advection–diffusion formulations.** When the
entries of $A(\cdot, t)$ are spatially differentiable on $I \times \Omega$, a function $u$ solves
$\partial_t u + \langle f, \nabla u \rangle = \mathrm{div}(A \nabla u)$ classically on
$I \times \Omega$ if and only if it solves
$\partial_t u + \langle f - b, \nabla u \rangle = \sum_{i,j} A_{i,j} \partial_{x_i}\partial_{x_j} u$
classically on $I \times \Omega$, with $b = \mathrm{diffusivityDriftVector}\;A$. -/
theorem isConsAdvDiffOn_iff_isNonconsAdvDiffOn_effectiveAdvectionVelocity
    {f : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hA : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i j : Fin d, DifferentiableAt ℝ (fun y ↦ A y t i j) x) :
    IsConsAdvDiffOn f A I Ω u ↔
      IsNonconsAdvDiffOn (effectiveAdvectionVelocity f A) A I Ω u := by
  constructor
  · intro h t ht x hx
    obtain ⟨hut, hu2, _, hpde⟩ := h t ht x hx
    have hexp := divParabolicOp_eq_inner_drift_add_traceParabolicOp (hA t ht x hx) hu2
    rw [effectiveAdvectionVelocity_def, inner_sub_left]
    exact ⟨hut, hu2, by linarith⟩
  · intro h t ht x hx
    obtain ⟨hut, hu2, hpde⟩ := h t ht x hx
    have hexp := divParabolicOp_eq_inner_drift_add_traceParabolicOp (hA t ht x hx) hu2
    rw [effectiveAdvectionVelocity_def, inner_sub_left] at hpde
    exact ⟨hut, hu2, differentiableAt_divParabolicFlux_of_entries (hA t ht x hx) hu2, by linarith⟩

/-- For a diffusivity tensor field that is diagonal on an open set $\Omega$ containing $x$, the
divergence-form operator collapses to the sum of directional 1D divergence operators
$\sum_j \partial_{x_j}(A_{j,j} \partial_{x_j} u)$. -/
theorem divParabolicOp_of_isDiagonalDiffusivity
    {A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ}
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hΩ : IsOpen Ω) (hdiag : IsDiagonalDiffusivity A I Ω)
    {t : ℝ} (ht : t ∈ I) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hflux : DifferentiableAt ℝ (divParabolicFlux A u t) x) :
    divParabolicOp A u x t =
      ∑ j : Fin d, coordPartial
        (fun y ↦ A y t j j * coordPartial (fun z ↦ u z t) j y) j x := by
  rw [divParabolicOp_eq_sum hflux]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : (fun y ↦ ∑ j : Fin d, A y t i j * coordPartial (fun z ↦ u z t) j y) =ᶠ[nhds x]
      (fun y ↦ A y t i i * coordPartial (fun z ↦ u z t) i y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hdiag t ht y hy (Ne.symm hji), zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  rw [coordPartial_def, coordPartial_def, hev.fderiv_eq]

/-- **Directional averaging for a diagonal diffusivity tensor.** When $d \neq 0$, the
divergence-form operator of $\Lambda(x, t) = \mathrm{diag}(\nu_1(x, t), \ldots, \nu_d(x, t))$ is
the uniform average of the $d$ directional operators with $d$-scaled diffusivities $d \nu_j$:
$\mathrm{div}(\Lambda \nabla u) = \frac{1}{d} \sum_{j=1}^d
\partial_{x_j}((d \nu_j) \partial_{x_j} u)$. -/
theorem divParabolicOp_diagonal_eq_average
    (ν : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hd : (d : ℝ) ≠ 0)
    (hflux : DifferentiableAt ℝ
      (divParabolicFlux (fun y s ↦ Matrix.diagonal fun j ↦ ν j y s) u t) x) :
    divParabolicOp (fun y s ↦ Matrix.diagonal fun j ↦ ν j y s) u x t =
      (1 / (d : ℝ)) * ∑ j : Fin d, coordPartial
        (fun y ↦ ((d : ℝ) * ν j y t) * coordPartial (fun z ↦ u z t) j y) j x := by
  have hdiag : IsDiagonalDiffusivity (fun y s ↦ Matrix.diagonal fun j ↦ ν j y s) univ univ :=
    fun _ _ _ _ ↦ Matrix.isDiag_diagonal _
  rw [divParabolicOp_of_isDiagonalDiffusivity isOpen_univ hdiag (mem_univ t) (mem_univ x) hflux]
  have hterm : ∀ j : Fin d,
      coordPartial (fun y ↦ ((d : ℝ) * ν j y t) * coordPartial (fun z ↦ u z t) j y) j x =
        (d : ℝ) * coordPartial (fun y ↦ ν j y t * coordPartial (fun z ↦ u z t) j y) j x := by
    intro j
    have hfun : (fun y ↦ ((d : ℝ) * ν j y t) * coordPartial (fun z ↦ u z t) j y) =
        fun y ↦ (d : ℝ) * (ν j y t * coordPartial (fun z ↦ u z t) j y) := funext fun y ↦ by ring
    rw [hfun, coordPartial_const_mul]
  simp_rw [Matrix.diagonal_apply_eq, hterm, ← Finset.mul_sum]
  field_simp [hd]

/-- **First-order explicit time-step directional averaging identity.** For $d \neq 0$ and any step
size $\Delta t \in \mathbb{R}$,
$u(x, t) + \Delta t \, \mathrm{div}(\Lambda \nabla u)(x, t) = \frac{1}{d} \sum_{j=1}^d
\bigl(u(x, t) + \Delta t \, \partial_{x_j}((d \nu_j) \partial_{x_j} u)(x, t)\bigr)$. -/
theorem add_mul_divParabolicOp_diagonal_eq_average
    (ν : Fin d → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (dt : ℝ)
    (hd : (d : ℝ) ≠ 0)
    (hflux : DifferentiableAt ℝ
      (divParabolicFlux (fun y s ↦ Matrix.diagonal fun j ↦ ν j y s) u t) x) :
    u x t + dt * divParabolicOp (fun y s ↦ Matrix.diagonal fun j ↦ ν j y s) u x t =
      (1 / (d : ℝ)) * ∑ j : Fin d,
        (u x t + dt * coordPartial
          (fun y ↦ ((d : ℝ) * ν j y t) * coordPartial (fun z ↦ u z t) j y) j x) := by
  rw [divParabolicOp_diagonal_eq_average ν hd hflux, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, mul_add]
  field_simp [hd]

end DriftDiffusionAndAveraging

/-! ### Orthogonal coordinate covariance and pointwise spectral diagonalization -/

section OrthogonalCovarianceAndSpectrum

variable {d : ℕ}

/-- **Orthogonal invariance of pointwise divergence.** For any linear isometry equivalence
$l : E \simeq_{\mathrm{li}} E$ on a real inner product space $E$ and any vector field $F : E \to E$
differentiable at $x$, the pushforward vector field $\xi \mapsto l(F(l^{-1}(\xi)))$ has the same
pointwise divergence at $l(x)$ as $F$ has at $x$. -/
theorem pointwiseDiv_conj_linearIsometryEquiv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : E ≃ₗᵢ[ℝ] E) {F : E → E} {x : E} (hF : DifferentiableAt ℝ F x) :
    pointwiseDiv (fun ξ ↦ l (F (l.symm ξ))) (l x) = pointwiseDiv F x := by
  have hFlx : HasFDerivAt F (fderiv ℝ F x) (l.symm (l x)) := by
    simpa [LinearIsometryEquiv.symm_apply_apply] using hF.hasFDerivAt
  have h1 : HasFDerivAt (fun ξ ↦ F (l.symm ξ))
      ((fderiv ℝ F x).comp l.symm.toContinuousLinearEquiv.toContinuousLinearMap) (l x) :=
    hFlx.comp (l x) (l.symm.toContinuousLinearEquiv.hasFDerivAt (x := l x))
  have h2 : HasFDerivAt (fun ξ ↦ l (F (l.symm ξ)))
      (l.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ F x).comp l.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (l x) :=
    l.toContinuousLinearEquiv.hasFDerivAt.comp (l x) h1
  rw [pointwiseDiv_apply, pointwiseDiv_apply, h2.fderiv]
  have hconj :
      ((l.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((fderiv ℝ F x).comp l.symm.toContinuousLinearEquiv.toContinuousLinearMap) :
          E →L[ℝ] E) : E →ₗ[ℝ] E) =
        l.toLinearEquiv.conj (fderiv ℝ F x : E →ₗ[ℝ] E) := LinearMap.ext fun _ ↦ rfl
  rw [hconj, LinearMap.trace_conj']

private lemma toLinearIsometryEquiv_eq_toEuclideanCLM
    (Θ : Matrix.unitaryGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.UnitaryGroup.toLinearIsometryEquiv Θ v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) v := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply]; rfl

private lemma toLinearIsometryEquiv_symm_eq_toEuclideanCLM_transpose
    (Θ : Matrix.unitaryGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    (Matrix.UnitaryGroup.toLinearIsometryEquiv Θ).symm v =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ v := by
  have hmul : (Θ : Matrix (Fin d) (Fin d) ℝ) * (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self Θ
  apply (Matrix.UnitaryGroup.toLinearIsometryEquiv Θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, toLinearIsometryEquiv_eq_toEuclideanCLM,
    ← mul_apply_eq_comp, ← map_mul, hmul, map_one, one_apply_eq_self]

/-- **Orthogonal coordinate covariance of $\mathrm{div}(A \nabla u)$.** For any orthogonal matrix
$\Theta \in \mathrm{O}(d)$ with induced linear isometry equivalence $l = \Theta$, setting
$\xi = l(x)$, $\tilde{u}(\xi, s) = u(l^{-1}\xi, s)$, and
$\tilde{A}(\xi, s) = \Theta A(l^{-1}\xi, s) \Theta^\top$, one has
$\mathrm{div}_x(A \nabla_x u)(x, t) = \mathrm{div}_\xi(\tilde{A} \nabla_\xi \tilde{u})(\xi, t)$
whenever the flux $y \mapsto A(y, t) \nabla_y u(y, t)$ is differentiable at $x$. -/
theorem divParabolicOp_orthogonal_covariance
    (Θ : Matrix.unitaryGroup (Fin d) ℝ)
    (A : EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hflux : DifferentiableAt ℝ (divParabolicFlux A u t) x) :
    let l := Matrix.UnitaryGroup.toLinearIsometryEquiv Θ
    divParabolicOp A u x t =
      divParabolicOp
        (fun ξ s ↦ (Θ : Matrix (Fin d) (Fin d) ℝ) * A (l.symm ξ) s *
          (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ)
        (fun ξ s ↦ u (l.symm ξ) s) (l x) t := by
  intro l
  have hflux_eq :
      divParabolicFlux
          (fun ξ s ↦ (Θ : Matrix (Fin d) (Fin d) ℝ) * A (l.symm ξ) s *
            (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ)
          (fun ξ s ↦ u (l.symm ξ) s) t =
        fun ξ ↦ l (divParabolicFlux A u t (l.symm ξ)) := by
    funext ξ
    rw [divParabolicFlux_def, divParabolicFlux_def]
    have hgrad : gradient (fun η ↦ u (l.symm η) t) ξ =
        l (gradient (fun y ↦ u y t) (l.symm ξ)) := by
      simpa [Function.comp_def] using
        TauCeti.gradient_comp_linearIsometryEquiv_right l.symm (fun y ↦ u y t) ξ
    rw [hgrad, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
      ← toLinearIsometryEquiv_symm_eq_toEuclideanCLM_transpose Θ,
      LinearIsometryEquiv.symm_apply_apply, ← toLinearIsometryEquiv_eq_toEuclideanCLM Θ]
  rw [divParabolicOp_def, divParabolicOp_def, hflux_eq,
    pointwiseDiv_conj_linearIsometryEquiv l hflux]

/-- **Pointwise orthogonal diagonalization of a symmetric diffusivity matrix.** If $M$ is a real
symmetric $d \times d$ matrix, there exist $\Theta \in \mathrm{O}(d)$ and
$\lambda : \mathrm{Fin}\,d \to \mathbb{R}$ such that
$\Theta M \Theta^\top = \mathrm{diag}(\lambda)$. -/
theorem exists_unitaryGroup_diagonalize_isSymm {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) :
    ∃ (Θ : Matrix.unitaryGroup (Fin d) ℝ) (lam : Fin d → ℝ),
      (Θ : Matrix (Fin d) (Fin d) ℝ) * M * (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ =
        Matrix.diagonal lam := by
  have hH : M.IsHermitian := hM
  refine ⟨star hH.eigenvectorUnitary, hH.eigenvalues, ?_⟩
  have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

/-- **Pointwise orthogonal diagonalization of a symmetric positive semidefinite diffusivity
matrix.** If $M$ is symmetric positive semidefinite, there exist $\Theta \in \mathrm{O}(d)$ and
nonnegative principal diffusivities $\lambda : \mathrm{Fin}\,d \to \mathbb{R}$ ($\lambda_j \ge 0$)
such that $\Theta M \Theta^\top = \mathrm{diag}(\lambda)$. -/
theorem exists_unitaryGroup_diagonalize_posSemidef
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef) :
    ∃ (Θ : Matrix.unitaryGroup (Fin d) ℝ) (lam : Fin d → ℝ),
      (∀ j : Fin d, 0 ≤ lam j) ∧
      (Θ : Matrix (Fin d) (Fin d) ℝ) * M * (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ =
        Matrix.diagonal lam := by
  have hH : M.IsHermitian := hM.isHermitian
  refine ⟨star hH.eigenvectorUnitary, hH.eigenvalues, fun j ↦ hM.eigenvalues_nonneg j, ?_⟩
  have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hspec

end OrthogonalCovarianceAndSpectrum

/-! ### Planar ($d = 2$) positive smooth witnesses and negative non-differentiable witnesses -/

section PlanarWitnesses

/-- Smooth planar quadratic heat solution $u(x, t) = \frac{1}{2} \|x\|^2 + 2 t$ on
$\mathbb{R}^2 \times \mathbb{R}$ solving $\partial_t u = \Delta u = \mathrm{div}(I_2 \nabla u)$. -/
def planarQuadraticHeatSol (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 * t

theorem planarQuadraticHeatSol_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarQuadraticHeatSol x t = (1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 * t := rfl

@[simp, grind =]
theorem planarQuadraticHeatSol_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarQuadraticHeatSol x t = (1 / 2 : ℝ) * ‖x‖ ^ 2 + 2 * t := rfl

/-- Non-differentiable planar step function $u(x, t) = \mathbf{1}_{\{0\}}(x)$ on
$\mathbb{R}^2 \times \mathbb{R}$, used as a negative witness proving that the regularity
requirements in `IsTraceParabolicOn` and `IsDivParabolicOn` reject non-differentiable functions
whose totalized derivatives vanish. -/
def planarIndicatorOrigin (x : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : ℝ :=
  Set.indicator ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))
    (fun _ ↦ (1 : ℝ)) x

theorem planarIndicatorOrigin_def (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarIndicatorOrigin x t =
      Set.indicator ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ (1 : ℝ)) x := rfl

@[simp, grind =]
theorem planarIndicatorOrigin_apply (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    planarIndicatorOrigin x t =
      Set.indicator ({(0 : EuclideanSpace ℝ (Fin 2))} : Set (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ (1 : ℝ)) x := rfl

private lemma gradient_planarQuadraticHeatSol (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y ↦ planarQuadraticHeatSol y t) x = x := by
  simpa [planarQuadraticHeatSol_def] using
    TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2)) (1 : ℝ) (2 * t) x

private lemma contDiffAt_planarQuadraticHeatSol (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ContDiffAt ℝ 2 (fun y ↦ planarQuadraticHeatSol y t) x :=
  ((contDiff_const.mul (contDiff_id.norm_sq ℝ)).add contDiff_const).contDiffAt

private lemma coordSecondPartial_planarQuadraticHeatSol (t : ℝ) (i j : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    coordSecondPartial (fun y ↦ planarQuadraticHeatSol y t) i j x = if i = j then 1 else 0 := by
  rw [coordSecondPartial_def]
  have h1 : (fun y ↦ coordPartial (fun z ↦ planarQuadraticHeatSol z t) j y) =
      fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    funext y
    rw [← gradient_apply_eq_coordPartial, gradient_planarQuadraticHeatSol]; rfl
  rw [h1, coordPartial_def, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- The planar quadratic profile $u(x, t) = \frac{1}{2} \|x\|^2 + 2 t$ is a global classical
solution of the trace-form heat equation $\partial_t u = \sum_{i,j} \delta_{i,j}
\partial_{x_i}\partial_{x_j} u$ on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem isTraceParabolicOn_planarQuadraticHeatSol :
    IsTraceParabolicOn (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) univ univ
      planarQuadraticHeatSol := by
  intro t _ x _
  have ht : HasDerivAt (planarQuadraticHeatSol x) 2 t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ (2 : ℝ) * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact hmul.const_add ((1 / 2 : ℝ) * ‖x‖ ^ 2)
  refine ⟨ht.differentiableAt, contDiffAt_planarQuadraticHeatSol t x, ?_⟩
  rw [ht.deriv, traceParabolicOp_def]
  simp_rw [coordSecondPartial_planarQuadraticHeatSol]
  simp [Matrix.one_apply]

/-- The planar quadratic profile $u(x, t) = \frac{1}{2} \|x\|^2 + 2 t$ is a global classical
solution of the divergence-form heat equation $\partial_t u = \mathrm{div}(I_2 \nabla u)$ on
$\mathbb{R} \times \mathbb{R}^2$. -/
theorem isDivParabolicOn_planarQuadraticHeatSol :
    IsDivParabolicOn (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) univ univ
      planarQuadraticHeatSol := by
  have hcons :=
    (isConsAdvDiffOn_iff_isNonconsAdvDiffOn_effectiveAdvectionVelocity
      (f := fun _ _ ↦ 0) (A := fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (I := univ) (Ω := univ) (u := planarQuadraticHeatSol)
      (fun _ _ _ _ _ _ ↦ differentiableAt_const _)).mpr
  rw [← isConsAdvDiffOn_zero_iff]
  refine hcons fun t _ x _ ↦ ?_
  obtain ⟨ht, hu2, hpde⟩ := isTraceParabolicOn_planarQuadraticHeatSol t (mem_univ t) x (mem_univ x)
  have hdrift : diffusivityDriftVector (fun _ _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x t = 0 := by
    ext j; simp [diffusivityDriftVector_apply]
  exact ⟨ht, hu2, by simpa [effectiveAdvectionVelocity_def, hdrift] using hpde⟩

/-- The identity matrix is isotropic on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem isIsotropicDiffusivity_one_euclideanFinTwo :
    IsIsotropicDiffusivity (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) univ univ :=
  ⟨fun _ _ ↦ 1, fun _ _ _ _ ↦ (Matrix.diagonal_one (n := Fin 2) (α := ℝ)).symm⟩

/-- The identity matrix is symmetric positive semidefinite on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem isSymmPosSemidefDiffusivity_one_euclideanFinTwo :
    IsSymmPosSemidefDiffusivity (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) univ univ :=
  fun _ _ _ _ ↦ Matrix.PosSemidef.one

private lemma not_continuousAt_planarIndicatorOrigin (t : ℝ) :
    ¬ ContinuousAt (fun y ↦ planarIndicatorOrigin y t) (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro hcont
  have hlim : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) •
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) Filter.atTop (nhds 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hval := hcont.tendsto.comp hlim
  have hzero : (fun n : ℕ ↦ planarIndicatorOrigin
      (((1 : ℝ) / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t) =
      fun _ ↦ (0 : ℝ) := by
    funext n
    have hne : ((1 : ℝ) / ((n : ℝ) + 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
      intro heq
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
      simp only [PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, PiLp.single_apply,
        ↓reduceIte, mul_one] at h0
      exact (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)).ne' h0
    rw [planarIndicatorOrigin_def, Set.indicator_of_notMem (by simpa using hne)]
  rw [Function.comp_def, hzero] at hval
  have h1 : planarIndicatorOrigin (0 : EuclideanSpace ℝ (Fin 2)) t = 1 := by simp
  rw [h1] at hval
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds hval
  norm_num at h01

/-- Negative witness: the discontinuous origin indicator $u(x, t) = \mathbf{1}_{\{0\}}(x)$ fails
`IsTraceParabolicOn` on any domain containing the origin, even though all its totalized spatial
and temporal derivatives vanish at $0$. -/
theorem not_isTraceParabolicOn_planarIndicatorOrigin
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    ¬ IsTraceParabolicOn μ I Ω planarIndicatorOrigin :=
  fun h ↦ not_continuousAt_planarIndicatorOrigin t (h t ht 0 h0).2.1.continuousAt

/-- Negative witness: the discontinuous origin indicator $u(x, t) = \mathbf{1}_{\{0\}}(x)$ fails
`IsDivParabolicOn` on any domain containing the origin, ruling out totalized-derivative false
positives. -/
theorem not_isDivParabolicOn_planarIndicatorOrigin
    (A : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    ¬ IsDivParabolicOn A I Ω planarIndicatorOrigin :=
  fun h ↦ not_continuousAt_planarIndicatorOrigin t (h t ht 0 h0).2.1.continuousAt

/-- Negative witness: the discontinuous origin indicator $u(x, t) = \mathbf{1}_{\{0\}}(x)$ fails
`IsNonconsAdvDiffOn` on any domain containing the origin for any advection velocity and
diffusivity tensor, ruling out totalized-derivative false positives. -/
theorem not_isNonconsAdvDiffOn_planarIndicatorOrigin
    (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {t : ℝ} (ht : t ∈ I) (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    ¬ IsNonconsAdvDiffOn f μ I Ω planarIndicatorOrigin :=
  fun h ↦ not_continuousAt_planarIndicatorOrigin t (h t ht 0 h0).2.1.continuousAt

/-- Negative witness: the constant off-diagonal planar matrix with off-diagonal entries equal to $1$
is not a diagonal diffusivity tensor on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem not_isDiagonalDiffusivity_offDiag_euclideanFinTwo :
    ¬ IsDiagonalDiffusivity
        (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
          Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1)
        univ univ := by
  intro hdiag
  have h01 := hdiag 0 (mem_univ 0) 0 (mem_univ 0) (show (0 : Fin 2) ≠ 1 by decide)
  norm_num at h01

/-- Negative witness: the constant anisotropic diagonal matrix $\mathrm{diag}(1, 2)$ is not an
isotropic diffusivity tensor on $\mathbb{R} \times \mathbb{R}^2$. -/
theorem not_isIsotropicDiffusivity_anisotropicDiag_euclideanFinTwo :
    ¬ IsIsotropicDiffusivity
        (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
          Matrix.of fun i j : Fin 2 ↦
            if i = j then (if i = 0 then (1 : ℝ) else 2) else 0)
        univ univ := by
  rintro ⟨ν, hν⟩
  have heq := hν 0 (mem_univ 0) 0 (mem_univ 0)
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) heq
  simp only [Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply_eq] at h00 h11
  norm_num at h11
  linarith

/-- Negative witness: the negated identity matrix $-I_2$ is not symmetric positive semidefinite on
$\mathbb{R} \times \mathbb{R}^2$. -/
theorem not_isSymmPosSemidefDiffusivity_negOne_euclideanFinTwo :
    ¬ IsSymmPosSemidefDiffusivity
        (fun (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) ↦
          -(1 : Matrix (Fin 2) (Fin 2) ℝ))
        univ univ := by
  intro hpsd
  have h0 := (hpsd 0 (mem_univ 0) 0 (mem_univ 0)).dotProduct_mulVec_nonneg
    (fun _ : Fin 2 ↦ (1 : ℝ))
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, star_trivial, dotProduct, Fin.sum_univ_two] at h0
  norm_num at h0

end PlanarWitnesses

end TauCeti.PDE

end
