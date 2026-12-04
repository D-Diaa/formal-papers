module

public import PaperLib.Analysis.NonlinearParabolicRegularity.FullyNonlinear.Viscosity
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Triangle
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Elliptic Viscosity Solutions, Strong Maximum Principle, and Liouville Theorem

Time-independent elliptic viscosity solutions on finite-dimensional Euclidean spaces
`EuclideanSpace ℝ ι`, linear second-order elliptic operators in non-divergence form, a (Lean with
standard axioms) Hopf-barrier proof of the viscosity strong maximum principle for upper
semicontinuous subsolutions,
the elliptic viscosity Liouville theorem with a smooth coercive Lyapunov barrier (subsolutions and
supersolutions), the globally smooth logarithmic-quadratic Lyapunov barrier
`ω(y) = (‖y‖² + 1) log(‖y‖² + 1)`, and nontrivial positive and hypothesis-sharpness witnesses.

## Main declarations

* `TauCeti.PDE.ellipticHessianMatrix`, `TauCeti.PDE.ellipticHessianMatrix_apply`,
  `TauCeti.PDE.ellipticHessianMatrix_isSymm`,
  `TauCeti.PDE.ellipticHessianMatrix_eq_spatialHessianMatrix`,
  `TauCeti.PDE.ellipticHessianMatrix_add`, `TauCeti.PDE.ellipticHessianMatrix_smul`,
  `TauCeti.PDE.ellipticHessianMatrix_const`: coordinate Hessian matrix and calculus rules.
* `TauCeti.PDE.TouchesFromAbove`, `TauCeti.PDE.TouchesFromBelow`,
  `TauCeti.PDE.TouchesFromAbove.of_isLocalMax_sub`,
  `TauCeti.PDE.TouchesFromBelow.of_isLocalMin_sub`,
  `TauCeti.PDE.TouchesFromAbove.add_const`, `TauCeti.PDE.TouchesFromBelow.add_const`.
* `TauCeti.PDE.IsEllipticViscositySubsolutionOn`,
  `TauCeti.PDE.IsEllipticViscositySupersolutionOn`,
  `TauCeti.PDE.IsEllipticViscositySolutionOn`: elliptic viscosity sub/supersolutions and
  solutions, `.mono`, and classical–viscosity equivalence on open sets.
* `TauCeti.PDE.linearEllipticOp`, `TauCeti.PDE.negLinearEllipticOp`,
  `TauCeti.PDE.isEllipticViscositySubsolutionOn_neg_iff`,
  `TauCeti.PDE.isEllipticViscositySupersolutionOn_neg_iff`.
* `TauCeti.PDE.gradient_hopfBarrier`, `TauCeti.PDE.ellipticHessianMatrix_hopfBarrier_apply`,
  `TauCeti.PDE.linearEllipticOp_hopfBarrier`,
  `TauCeti.PDE.isConst_on_of_isMaxOn_of_isEllipticViscositySubsolutionOn`: Hopf barrier formulas
  and viscosity strong maximum principle on connected open sets.
* `TauCeti.PDE.isConst_of_lyapunov_sub_tendsto_atBot_of_isEllipticViscositySubsolution`,
  `TauCeti.PDE.isConst_of_lyapunov_of_isEllipticViscositySubsolution`,
  `TauCeti.PDE.isConst_of_lyapunov_of_isEllipticViscositySupersolution`: Lyapunov Liouville
  theorems.
* `TauCeti.PDE.logQuadBarrier`, `TauCeti.PDE.contDiff_logQuadBarrier`,
  `TauCeti.PDE.tendsto_logQuadBarrier_cocompact_atTop`,
  `TauCeti.PDE.tendsto_div_logQuadBarrier_zero_of_quad_bound`,
  `TauCeti.PDE.gradient_logQuadBarrier`, `TauCeti.PDE.ellipticHessianMatrix_logQuadBarrier_apply`,
  `TauCeti.PDE.linearEllipticOp_logQuadBarrier`,
  `TauCeti.PDE.linearEllipticOp_logQuadBarrier_nonpos`.
* `TauCeti.PDE.exists_isEllipticViscositySolutionOn_and_not_isEllipticViscositySolutionOn`,
  `TauCeti.PDE.exists_nonconst_isEllipticViscositySolutionOn_negLaplacian`,
  `TauCeti.PDE.exists_bounded_nonconst_isEllipticViscositySolutionOn_zero`: positive and sharpness
  witnesses.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped Gradient MatrixOrder RealInnerProductSpace Topology

/-! ### Coordinate elliptic Hessian matrix -/

section EllipticHessian

/-- Coordinate Hessian matrix `D² φ(y)` of `φ : EuclideanSpace ℝ ι → ℝ` in the standard
orthonormal basis `EuclideanSpace.single i 1`. -/
def ellipticHessianMatrix {ι : Type*} [DecidableEq ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

theorem ellipticHessianMatrix_def {ι : Type*} [DecidableEq ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix φ y = Matrix.of fun i j ↦
      fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [ellipticHessianMatrix]

@[simp, grind =]
theorem ellipticHessianMatrix_apply {ι : Type*} [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) (i j : ι) :
    ellipticHessianMatrix φ y i j =
      fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  rw [ellipticHessianMatrix_def, of_apply]

/-- On a fixed time slice `φ t`, `TauCeti.PDE.ellipticHessianMatrix` coincides with
`TauCeti.PDE.spatialHessianMatrix`. -/
theorem ellipticHessianMatrix_eq_spatialHessianMatrix {ι : Type*} [DecidableEq ι]
    (φ : ℝ → EuclideanSpace ℝ ι → ℝ) (t : ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (φ t) y = spatialHessianMatrix φ t y := by
  ext i j; rw [ellipticHessianMatrix_apply, spatialHessianMatrix_apply]

/-- Symmetry of `TauCeti.PDE.ellipticHessianMatrix` at a `C²` point (Schwarz's theorem). -/
theorem ellipticHessianMatrix_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ y) :
    (ellipticHessianMatrix φ y).IsSymm := by
  rw [ellipticHessianMatrix_eq_spatialHessianMatrix (fun _ ↦ φ) 0 y]
  exact spatialHessianMatrix_isSymm hφ

/-- Additivity of `TauCeti.PDE.ellipticHessianMatrix` for functions `C²` at `y`. -/
theorem ellipticHessianMatrix_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ ψ : EuclideanSpace ℝ ι → ℝ} {y : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ y) (hψ : ContDiffAt ℝ 2 ψ y) :
    ellipticHessianMatrix (φ + ψ) y =
      ellipticHessianMatrix φ y + ellipticHessianMatrix ψ y := by
  ext i j
  have h2 := congrArg (· ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)])
    (iteratedFDeriv_add_apply hφ hψ)
  simpa [ellipticHessianMatrix_apply, iteratedFDeriv_two_apply] using h2

/-- Scalar homogeneity of `TauCeti.PDE.ellipticHessianMatrix`. -/
theorem ellipticHessianMatrix_smul {ι : Type*} [Finite ι] [DecidableEq ι]
    (c : ℝ) (φ : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (c • φ) y = c • ellipticHessianMatrix φ y := by
  have := Fintype.ofFinite ι
  ext i j
  rw [ellipticHessianMatrix_apply, Matrix.smul_apply, ellipticHessianMatrix_apply,
    TauCeti.fderiv_fderiv_const_smul]
  simp

/-- Negation of `TauCeti.PDE.ellipticHessianMatrix`. -/
theorem ellipticHessianMatrix_neg {ι : Type*} [Finite ι] [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (-φ) y = -ellipticHessianMatrix φ y := by
  have h : -φ = (-1 : ℝ) • φ := by ext z; simp
  rw [h, ellipticHessianMatrix_smul, neg_one_smul]

/-- The coordinate Hessian matrix of a constant function vanishes identically. -/
@[simp]
theorem ellipticHessianMatrix_const {ι : Type*} [DecidableEq ι]
    (c : ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (fun _ ↦ c) y = 0 := by
  ext i j
  have h1 : fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ c) = 0 :=
    funext fun _ ↦ fderiv_const_apply c
  simp [ellipticHessianMatrix_apply, h1]

/-- Adding a constant leaves `TauCeti.PDE.ellipticHessianMatrix` unchanged. -/
theorem ellipticHessianMatrix_add_const {ι : Type*} [Finite ι] [DecidableEq ι]
    (φ : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (fun z ↦ φ z + c) y = ellipticHessianMatrix φ y := by
  have := Fintype.ofFinite ι
  ext i j
  have h1 : fderiv ℝ (fun z ↦ φ z + c) = fderiv ℝ φ := funext fun z ↦
    fderiv_add_const (E := EuclideanSpace ℝ ι) (f := φ) (x := z) c
  simp [ellipticHessianMatrix_apply, h1]

end EllipticHessian

/-! ### Elliptic touching predicates and viscosity solutions -/

section EllipticTouching

variable {ι : Type*} [Fintype ι]

/-- Elliptic touching from above on `Ω` at `y₀`: `u y₀ = φ y₀` and `u y ≤ φ y` for all
`y ∈ Ω` in some `δ`-ball around `y₀` (`δ > 0`). -/
def TouchesFromAbove (Ω : Set (EuclideanSpace ℝ ι)) (u φ : EuclideanSpace ℝ ι → ℝ)
    (y₀ : EuclideanSpace ℝ ι) : Prop :=
  u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → u y ≤ φ y

theorem touchesFromAbove_def (Ω : Set (EuclideanSpace ℝ ι))
    (u φ : EuclideanSpace ℝ ι → ℝ) (y₀ : EuclideanSpace ℝ ι) :
    TouchesFromAbove Ω u φ y₀ =
      (u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → u y ≤ φ y) := by
  rw [TouchesFromAbove]

@[grind =]
theorem touchesFromAbove_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromAbove Ω u φ y₀ ↔
      u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → u y ≤ φ y := by
  rw [touchesFromAbove_def]

/-- Elliptic touching from below on `Ω` at `y₀`: `u y₀ = φ y₀` and `φ y ≤ u y` for all
`y ∈ Ω` in some `δ`-ball around `y₀` (`δ > 0`). -/
def TouchesFromBelow (Ω : Set (EuclideanSpace ℝ ι)) (u φ : EuclideanSpace ℝ ι → ℝ)
    (y₀ : EuclideanSpace ℝ ι) : Prop :=
  u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → φ y ≤ u y

theorem touchesFromBelow_def (Ω : Set (EuclideanSpace ℝ ι))
    (u φ : EuclideanSpace ℝ ι → ℝ) (y₀ : EuclideanSpace ℝ ι) :
    TouchesFromBelow Ω u φ y₀ =
      (u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → φ y ≤ u y) := by
  rw [TouchesFromBelow]

@[grind =]
theorem touchesFromBelow_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromBelow Ω u φ y₀ ↔
      u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → φ y ≤ u y := by
  rw [touchesFromBelow_def]

/-- If `u - φ` attains a local maximum at `y₀` and `u y₀ = φ y₀`, then `φ` touches `u`
from above on any domain `Ω` at `y₀`. -/
theorem TouchesFromAbove.of_isLocalMax_sub {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (heq : u y₀ = φ y₀) (hmax : IsLocalMax (fun y ↦ u y - φ y) y₀) :
    TouchesFromAbove Ω u φ y₀ := by
  obtain ⟨δ, hδ, hle⟩ := Metric.eventually_nhds_iff.mp hmax
  exact touchesFromAbove_iff.mpr
    ⟨heq, δ, hδ, fun y _ hy ↦ by linarith [hle (by rwa [dist_eq_norm])]⟩

/-- If `u - φ` attains a local minimum at `y₀` and `u y₀ = φ y₀`, then `φ` touches `u`
from below on any domain `Ω` at `y₀`. -/
theorem TouchesFromBelow.of_isLocalMin_sub {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (heq : u y₀ = φ y₀) (hmin : IsLocalMin (fun y ↦ u y - φ y) y₀) :
    TouchesFromBelow Ω u φ y₀ := by
  obtain ⟨δ, hδ, hge⟩ := Metric.eventually_nhds_iff.mp hmin
  exact touchesFromBelow_iff.mpr
    ⟨heq, δ, hδ, fun y _ hy ↦ by linarith [hge (by rwa [dist_eq_norm])]⟩

/-- Shifting both functions by the same constant preserves touching from above. -/
theorem TouchesFromAbove.add_const {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromAbove Ω u φ y₀) (c : ℝ) :
    TouchesFromAbove Ω (fun y ↦ u y + c) (fun y ↦ φ y + c) y₀ := by
  obtain ⟨heq, δ, hδ, hle⟩ := touchesFromAbove_iff.mp h
  exact touchesFromAbove_iff.mpr
    ⟨by rw [heq], δ, hδ, fun y hy hnorm ↦ by linarith [hle hy hnorm]⟩

/-- Shifting both functions by the same constant preserves touching from below. -/
theorem TouchesFromBelow.add_const {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromBelow Ω u φ y₀) (c : ℝ) :
    TouchesFromBelow Ω (fun y ↦ u y + c) (fun y ↦ φ y + c) y₀ := by
  obtain ⟨heq, δ, hδ, hge⟩ := touchesFromBelow_iff.mp h
  exact touchesFromBelow_iff.mpr
    ⟨by rw [heq], δ, hδ, fun y hy hnorm ↦ by linarith [hge hy hnorm]⟩

/-- Negation interchanges touching from above and touching from below. -/
theorem touchesFromAbove_neg_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromAbove Ω (-u) (-φ) y₀ ↔ TouchesFromBelow Ω u φ y₀ := by
  rw [touchesFromAbove_iff, touchesFromBelow_iff]
  simp only [Pi.neg_apply, neg_inj, neg_le_neg_iff]

end EllipticTouching

section EllipticViscosity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elliptic viscosity subsolution of `F(y, u, ∇ u, D² u) = 0` on `Ω`. -/
def IsEllipticViscositySubsolutionOn (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
    ContDiffAt ℝ 2 φ y₀ → TouchesFromAbove Ω u φ y₀ →
      F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) ≤ 0

theorem isEllipticViscositySubsolutionOn_def (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) :
    IsEllipticViscositySubsolutionOn Ω F u =
      (∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
        ContDiffAt ℝ 2 φ y₀ → TouchesFromAbove Ω u φ y₀ →
          F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) ≤ 0) := by
  rw [IsEllipticViscositySubsolutionOn]

@[grind =]
theorem isEllipticViscositySubsolutionOn_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySubsolutionOn Ω F u ↔
      ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
        ContDiffAt ℝ 2 φ y₀ → TouchesFromAbove Ω u φ y₀ →
          F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) ≤ 0 := by
  rw [isEllipticViscositySubsolutionOn_def]

/-- Elliptic viscosity supersolution of `F(y, u, ∇ u, D² u) = 0` on `Ω`. -/
def IsEllipticViscositySupersolutionOn (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
    ContDiffAt ℝ 2 φ y₀ → TouchesFromBelow Ω u φ y₀ →
      0 ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀)

theorem isEllipticViscositySupersolutionOn_def (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) :
    IsEllipticViscositySupersolutionOn Ω F u =
      (∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
        ContDiffAt ℝ 2 φ y₀ → TouchesFromBelow Ω u φ y₀ →
          0 ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀)) := by
  rw [IsEllipticViscositySupersolutionOn]

@[grind =]
theorem isEllipticViscositySupersolutionOn_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySupersolutionOn Ω F u ↔
      ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
        ContDiffAt ℝ 2 φ y₀ → TouchesFromBelow Ω u φ y₀ →
          0 ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) := by
  rw [isEllipticViscositySupersolutionOn_def]

/-- Elliptic viscosity solution of `F(y, u, ∇ u, D² u) = 0` on `Ω`. -/
def IsEllipticViscositySolutionOn (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsEllipticViscositySubsolutionOn Ω F u ∧ IsEllipticViscositySupersolutionOn Ω F u

theorem isEllipticViscositySolutionOn_def (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) :
    IsEllipticViscositySolutionOn Ω F u =
      (IsEllipticViscositySubsolutionOn Ω F u ∧ IsEllipticViscositySupersolutionOn Ω F u) := by
  rw [IsEllipticViscositySolutionOn]

@[simp, grind =]
theorem isEllipticViscositySolutionOn_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySolutionOn Ω F u ↔
      IsEllipticViscositySubsolutionOn Ω F u ∧ IsEllipticViscositySupersolutionOn Ω F u := by
  rw [isEllipticViscositySolutionOn_def]

/-- Restricting an elliptic viscosity subsolution to an open subset preserves it. -/
theorem IsEllipticViscositySubsolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (hu : IsEllipticViscositySubsolutionOn Ω F u)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsEllipticViscositySubsolutionOn Ω' F u := by
  rw [isEllipticViscositySubsolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  obtain ⟨heq, δ, hδ, hle⟩ := touchesFromAbove_iff.mp htouch
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ' y₀ hy₀
  refine hu (hsub hy₀) hφ
    (touchesFromAbove_iff.mpr ⟨heq, min r δ, lt_min hr hδ, fun y _ hy ↦ ?_⟩)
  exact hle (hball (by simpa [mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_left _ _)))
    (lt_of_lt_of_le hy (min_le_right _ _))

/-- Restricting an elliptic viscosity supersolution to an open subset preserves it. -/
theorem IsEllipticViscositySupersolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (hu : IsEllipticViscositySupersolutionOn Ω F u)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsEllipticViscositySupersolutionOn Ω' F u := by
  rw [isEllipticViscositySupersolutionOn_iff] at hu ⊢
  intro y₀ hy₀ φ hφ htouch
  obtain ⟨heq, δ, hδ, hge⟩ := touchesFromBelow_iff.mp htouch
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ' y₀ hy₀
  refine hu (hsub hy₀) hφ
    (touchesFromBelow_iff.mpr ⟨heq, min r δ, lt_min hr hδ, fun y _ hy ↦ ?_⟩)
  exact hge (hball (by simpa [mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_left _ _)))
    (lt_of_lt_of_le hy (min_le_right _ _))

/-- Restricting an elliptic viscosity solution to an open subset preserves it. -/
theorem IsEllipticViscositySolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} (hu : IsEllipticViscositySolutionOn Ω F u)
    (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsEllipticViscositySolutionOn Ω' F u :=
  isEllipticViscositySolutionOn_iff.mpr
    ⟨(isEllipticViscositySolutionOn_iff.mp hu).1.mono hΩ' hsub,
      (isEllipticViscositySolutionOn_iff.mp hu).2.mono hΩ' hsub⟩

/-- Classical–viscosity equivalence for elliptic subsolutions on an open set `Ω` when `F` is
antitone in symmetric matrices. -/
theorem isEllipticViscositySubsolutionOn_iff_classical {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : ∀ ⦃y⦄, y ∈ Ω →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N → F y r p N ≤ F y r p M)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y) :
    IsEllipticViscositySubsolutionOn Ω F u ↔
      ∀ y ∈ Ω, F y (u y) (∇ u y) (ellipticHessianMatrix u y) ≤ 0 := by
  rw [isEllipticViscositySubsolutionOn_iff]
  refine ⟨fun hvisc y hy ↦
      hvisc hy (hu y hy) (touchesFromAbove_iff.mpr ⟨rfl, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩),
    fun hclass y₀ hy₀ φ hφ htouch ↦ ?_⟩
  obtain ⟨heq, δ, hδ, hle⟩ := touchesFromAbove_iff.mp htouch
  have hloc : IsLocalMax (fun y ↦ u y - φ y) y₀ := by
    filter_upwards [hΩ.mem_nhds hy₀, ball_mem_nhds y₀ hδ] with y hyΩ hyB
    simp only [mem_ball, dist_eq_norm] at hyB
    linarith [hle hyΩ hyB, heq]
  obtain ⟨hgrad, hhess⟩ :=
    grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub (u := fun _ ↦ u) (φ := fun _ ↦ φ)
      (t₀ := 0) (hu y₀ hy₀) hφ hloc
  rw [← ellipticHessianMatrix_eq_spatialHessianMatrix,
    ← ellipticHessianMatrix_eq_spatialHessianMatrix] at hhess
  have hell := hF hy₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix_isSymm (hu y₀ hy₀))
    (ellipticHessianMatrix_isSymm hφ) hhess
  have hpde := hclass y₀ hy₀
  rw [hgrad] at hpde
  exact hell.trans hpde

/-- Classical–viscosity equivalence for elliptic supersolutions on an open set `Ω` when `F` is
antitone in symmetric matrices. -/
theorem isEllipticViscositySupersolutionOn_iff_classical {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : ∀ ⦃y⦄, y ∈ Ω →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N → F y r p N ≤ F y r p M)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y) :
    IsEllipticViscositySupersolutionOn Ω F u ↔
      ∀ y ∈ Ω, 0 ≤ F y (u y) (∇ u y) (ellipticHessianMatrix u y) := by
  rw [isEllipticViscositySupersolutionOn_iff]
  refine ⟨fun hvisc y hy ↦
      hvisc hy (hu y hy) (touchesFromBelow_iff.mpr ⟨rfl, 1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩),
    fun hclass y₀ hy₀ φ hφ htouch ↦ ?_⟩
  obtain ⟨heq, δ, hδ, hge⟩ := touchesFromBelow_iff.mp htouch
  have hloc : IsLocalMax (fun y ↦ φ y - u y) y₀ := by
    filter_upwards [hΩ.mem_nhds hy₀, ball_mem_nhds y₀ hδ] with y hyΩ hyB
    simp only [mem_ball, dist_eq_norm] at hyB
    linarith [hge hyΩ hyB, heq]
  obtain ⟨hgrad, hhess⟩ :=
    grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub (u := fun _ ↦ φ) (φ := fun _ ↦ u)
      (t₀ := 0) hφ (hu y₀ hy₀) hloc
  rw [← ellipticHessianMatrix_eq_spatialHessianMatrix,
    ← ellipticHessianMatrix_eq_spatialHessianMatrix] at hhess
  have hell := hF hy₀ (u y₀) (∇ u y₀) (ellipticHessianMatrix_isSymm hφ)
    (ellipticHessianMatrix_isSymm (hu y₀ hy₀)) hhess
  have hpde := hclass y₀ hy₀
  rw [hgrad]
  exact hpde.trans hell

/-- Classical–viscosity equivalence for elliptic solutions on an open set `Ω`. -/
theorem isEllipticViscositySolutionOn_iff_classical {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : ∀ ⦃y⦄, y ∈ Ω →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N → F y r p N ≤ F y r p M)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y) :
    IsEllipticViscositySolutionOn Ω F u ↔
      ∀ y ∈ Ω, F y (u y) (∇ u y) (ellipticHessianMatrix u y) = 0 := by
  rw [isEllipticViscositySolutionOn_iff,
    isEllipticViscositySubsolutionOn_iff_classical hΩ hF hu,
    isEllipticViscositySupersolutionOn_iff_classical hΩ hF hu]
  exact ⟨fun ⟨hsub, hsup⟩ y hy ↦ le_antisymm (hsub y hy) (hsup y hy),
    fun heq ↦ ⟨fun y hy ↦ (heq y hy).le, fun y hy ↦ (heq y hy).ge⟩⟩

end EllipticViscosity

/-! ### Linear elliptic operator, Hopf barrier, and strong maximum principle -/

section LinearEllipticBasic

variable {ι : Type*} [Fintype ι]

/-- Linear second-order elliptic operator in non-divergence form:
`L[A, b](y, p, X) = tr(A(y) X) + ⟪b(y), p⟫`. -/
def linearEllipticOp (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) : ℝ :=
  (A y * X).trace + ⟪b y, p⟫

theorem linearEllipticOp_def (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) :
    linearEllipticOp A b y p X = (A y * X).trace + ⟪b y, p⟫ := by
  rw [linearEllipticOp]

@[simp, grind =]
theorem linearEllipticOp_apply (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) :
    linearEllipticOp A b y p X = (A y * X).trace + ⟪b y, p⟫ :=
  linearEllipticOp_def A b y p X

/-- Negated linear elliptic operator `-L[A, b](y, p, X) = -tr(A(y) X) - ⟪b(y), p⟫` in the
standard elliptic viscosity convention `F(y, r, p, X) ≤ 0`. -/
def negLinearEllipticOp (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ :=
  fun _ p X ↦ -linearEllipticOp A b y p X

theorem negLinearEllipticOp_def (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) :
    negLinearEllipticOp A b y r p X = -linearEllipticOp A b y p X := by
  rw [negLinearEllipticOp]

@[simp, grind =]
theorem negLinearEllipticOp_apply (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ ι) (r : ℝ) (p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) :
    negLinearEllipticOp A b y r p X = -linearEllipticOp A b y p X :=
  negLinearEllipticOp_def A b y r p X

private lemma linearEllipticOp_add (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (y p₁ p₂ : EuclideanSpace ℝ ι)
    (X₁ X₂ : Matrix ι ι ℝ) :
    linearEllipticOp A b y (p₁ + p₂) (X₁ + X₂) =
      linearEllipticOp A b y p₁ X₁ + linearEllipticOp A b y p₂ X₂ := by
  simp only [linearEllipticOp_apply, mul_add, trace_add, inner_add_right]; ring

private lemma linearEllipticOp_smul (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (c : ℝ) (y p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) :
    linearEllipticOp A b y (c • p) (c • X) = c * linearEllipticOp A b y p X := by
  simp only [linearEllipticOp_apply, Matrix.mul_smul, trace_smul, smul_eq_mul,
    real_inner_smul_right]; ring

private lemma gradient_add_of_differentiableAt {φ ψ : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ ι} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) :
    ∇ (φ + ψ) y = ∇ φ y + ∇ ψ y := by
  simp only [gradient, fderiv_add hφ hψ, map_add]

private lemma gradient_smul_of_differentiableAt (c : ℝ) {φ : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ ι} (hφ : DifferentiableAt ℝ φ y) :
    ∇ (c • φ) y = c • ∇ φ y := by
  simp only [gradient, fderiv_const_smul hφ, map_smul]

private lemma gradient_neg (φ : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    ∇ (-φ) y = -∇ φ y := by
  simp only [gradient, fderiv_neg, map_neg]

private lemma gradient_add_const (φ : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ ι) : ∇ (fun z ↦ φ z + c) y = ∇ φ y := by
  simp only [gradient, fderiv_add_const]

/-- Gradient of the Hopf exponential barrier `y ↦ exp (-α ‖y - z‖²) - exp (-α r²)`. -/
theorem gradient_hopfBarrier (α r : ℝ) (z y : EuclideanSpace ℝ ι) :
    ∇ (fun x ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)) y =
      (-2 * α * Real.exp (-α * ‖y - z‖ ^ 2)) • (y - z) := by
  have hsub :
      (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)) =
      fun x ↦ Real.exp (-α * ‖x - z‖ ^ 2) + (-Real.exp (-α * r ^ 2)) := by
    ext x; ring
  rw [hsub, gradient_add_const, gradient,
    (TauCeti.hasFDerivAt_exp_neg_mul_norm_sub_sq α z y).fderiv, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (innerSL ℝ (y - z)) =
      y - z := by
    rw [LinearIsometryEquiv.symm_apply_eq]; rfl
  rw [hdual]

end LinearEllipticBasic

section LinearElliptic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_eq_toQuadraticForm' (A : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    ⟪v, A.toEuclideanLin v⟫ = A.toQuadraticForm' v := by
  rw [PiLp.inner_apply, Matrix.toQuadraticForm'_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (A *ᵥ v.ofLp) i * v i = v i * (A *ᵥ v.ofLp) i
  ring

private lemma trace_mul_posSemidef_nonneg {A X : Matrix ι ι ℝ}
    (hA : ∀ v : EuclideanSpace ℝ ι, 0 ≤ ⟪v, A.toEuclideanLin v⟫) (hX : X.PosSemidef) :
    0 ≤ (A * X).trace := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  have htr : (A * X).trace =
      ∑ k, ⟪WithLp.toLp 2 (v k), A.toEuclideanLin (WithLp.toLp 2 (v k))⟫ := by
    rw [hv, Matrix.mul_sum, trace_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_toEuclideanLin_eq_toQuadraticForm', Matrix.toQuadraticForm'_apply]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec_apply,
      Matrix.row_apply, vecMulVec_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change A i j * (v k j * v k i) = v k i * (A i j * v k j)
    ring
  rw [htr]
  exact Finset.sum_nonneg fun k _ ↦ hA (WithLp.toLp 2 (v k))

private lemma trace_mul_diag_add_rankOne (A X : Matrix ι ι ℝ) (c₁ c₂ : ℝ)
    (v : EuclideanSpace ℝ ι)
    (hX : ∀ i j, X i j = c₁ * (if i = j then 1 else 0) + c₂ * (v i * v j)) :
    (A * X).trace = c₁ * A.trace + c₂ * ⟪v, A.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_toQuadraticForm', Matrix.toQuadraticForm'_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hX, mul_add, Finset.sum_add_distrib,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct,
    Matrix.mulVec_apply, Matrix.row_apply, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change A i j * (c₂ * (v.ofLp j * v.ofLp i)) = c₂ * (v.ofLp i * (A i j * v.ofLp j))
    ring

/-- Negation duality: `-u` is a viscosity subsolution of `negLinearEllipticOp A b` on `Ω` iff
`u` is a viscosity supersolution of `negLinearEllipticOp A b` on `Ω`. -/
theorem isEllipticViscositySubsolutionOn_neg_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySubsolutionOn Ω (negLinearEllipticOp A b) (-u) ↔
      IsEllipticViscositySupersolutionOn Ω (negLinearEllipticOp A b) u := by
  rw [isEllipticViscositySubsolutionOn_iff, isEllipticViscositySupersolutionOn_iff]
  constructor
  · intro hsub y₀ hy₀ φ hφ htouch
    have h := hsub hy₀ hφ.neg (touchesFromAbove_neg_iff.mpr htouch)
    have hD : ∇ (-φ) y₀ = -∇ φ y₀ := gradient_neg φ y₀
    have hH : ellipticHessianMatrix (-φ) y₀ = -ellipticHessianMatrix φ y₀ :=
      ellipticHessianMatrix_neg φ y₀
    change negLinearEllipticOp A b y₀ ((-u) y₀) (∇ (-φ) y₀) (ellipticHessianMatrix (-φ) y₀) ≤ 0
      at h
    rw [hD, hH] at h
    simp only [negLinearEllipticOp_apply, linearEllipticOp_apply, mul_neg, trace_neg,
      inner_neg_right] at h ⊢
    linarith
  · intro hsup y₀ hy₀ φ hφ htouch
    have htouch' : TouchesFromBelow Ω u (-φ) y₀ := by
      rw [← touchesFromAbove_neg_iff, neg_neg]; exact htouch
    have h := hsup hy₀ hφ.neg htouch'
    have hD : ∇ (-φ) y₀ = -∇ φ y₀ := gradient_neg φ y₀
    have hH : ellipticHessianMatrix (-φ) y₀ = -ellipticHessianMatrix φ y₀ :=
      ellipticHessianMatrix_neg φ y₀
    change 0 ≤ negLinearEllipticOp A b y₀ (u y₀) (∇ (-φ) y₀) (ellipticHessianMatrix (-φ) y₀)
      at h
    rw [hD, hH] at h
    simp only [negLinearEllipticOp_apply, linearEllipticOp_apply, mul_neg, trace_neg,
      inner_neg_right] at h ⊢
    linarith

/-- Negation duality: `-u` is a viscosity supersolution of `negLinearEllipticOp A b` on `Ω` iff
`u` is a viscosity subsolution of `negLinearEllipticOp A b` on `Ω`. -/
theorem isEllipticViscositySupersolutionOn_neg_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySupersolutionOn Ω (negLinearEllipticOp A b) (-u) ↔
      IsEllipticViscositySubsolutionOn Ω (negLinearEllipticOp A b) u := by
  rw [← isEllipticViscositySubsolutionOn_neg_iff, neg_neg]

/-- `negLinearEllipticOp A b` is antitone in symmetric matrix arguments whenever `A` has
nonnegative quadratic form on `Ω`. -/
theorem negLinearEllipticOp_antitone {Ω : Set (EuclideanSpace ℝ ι)}
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hA : ∀ y ∈ Ω, ∀ v : EuclideanSpace ℝ ι, 0 ≤ ⟪v, (A y).toEuclideanLin v⟫) :
    ∀ ⦃y⦄, y ∈ Ω →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N →
          negLinearEllipticOp A b y r p N ≤ negLinearEllipticOp A b y r p M := by
  intro y hy r p M N _ _ hMN
  simp only [negLinearEllipticOp_apply, linearEllipticOp_apply]
  have htr : 0 ≤ (A y * (N - M)).trace :=
    trace_mul_posSemidef_nonneg (hA y hy) (Matrix.le_iff.mp hMN)
  rw [mul_sub, trace_sub] at htr
  linarith

/-- Coordinate Hessian entry of the Hopf exponential barrier
`y ↦ exp (-α ‖y - z‖²) - exp (-α r²)`. -/
theorem ellipticHessianMatrix_hopfBarrier_apply (α r : ℝ) (z y : EuclideanSpace ℝ ι)
    (i j : ι) :
    ellipticHessianMatrix
        (fun x ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)) y i j =
      2 * α * Real.exp (-α * ‖y - z‖ ^ 2) *
        (2 * α * (y - z) i * (y - z) j - if i = j then 1 else 0) := by
  have hD : fderiv ℝ
      (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)) =
      fderiv ℝ (fun x : EuclideanSpace ℝ ι ↦ Real.exp (-α * ‖x - z‖ ^ 2)) :=
    funext fun _ ↦ fderiv_sub_const _
  rw [ellipticHessianMatrix_apply, hD, TauCeti.fderiv_fderiv_exp_neg_mul_norm_sub_sq_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [EuclideanSpace.inner_single_right]; ring
  · simp [EuclideanSpace.inner_single_right, hij, hij.symm]; ring

/-- Closed-form action of `TauCeti.PDE.linearEllipticOp` on the Hopf exponential barrier
`y ↦ exp (-α ‖y - z‖²) - exp (-α r²)`. -/
theorem linearEllipticOp_hopfBarrier (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (α r : ℝ) (z y : EuclideanSpace ℝ ι) :
    let w : EuclideanSpace ℝ ι → ℝ :=
      fun x ↦ Real.exp (-α * ‖x - z‖ ^ 2) - Real.exp (-α * r ^ 2)
    linearEllipticOp A b y (∇ w y) (ellipticHessianMatrix w y) =
      2 * α * Real.exp (-α * ‖y - z‖ ^ 2) *
        (2 * α * ⟪y - z, (A y).toEuclideanLin (y - z)⟫ - (A y).trace - ⟪b y, y - z⟫) := by
  intro w
  rw [linearEllipticOp_apply, gradient_hopfBarrier, real_inner_smul_right,
    trace_mul_diag_add_rankOne (A y) (ellipticHessianMatrix w y)
      (-2 * α * Real.exp (-α * ‖y - z‖ ^ 2)) (4 * α ^ 2 * Real.exp (-α * ‖y - z‖ ^ 2)) (y - z)
      (fun i j ↦ by rw [ellipticHessianMatrix_hopfBarrier_apply]; ring)]
  ring

omit [DecidableEq ι] in
private lemma exists_interior_hopf_config {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) {V : EuclideanSpace ℝ ι → ℝ}
    (hV_usc : UpperSemicontinuousOn V Ω) {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ Ω)
    (hmax : IsMaxOn V Ω y₀) (hnot : ∃ y ∈ Ω, V y ≠ V y₀) :
    ∃ z y₁ : EuclideanSpace ℝ ι, ∃ r : ℝ,
      0 < r ∧ r = dist z y₁ ∧ closedBall y₁ (r / 4) ⊆ Ω ∧
        V y₁ = V y₀ ∧ ∀ y ∈ closedBall (midpoint ℝ z y₁) (r / 2), y ≠ y₁ → V y < V y₀ := by
  set M := V y₀
  set U : Set (EuclideanSpace ℝ ι) := {y ∈ Ω | V y < M}
  set K_set : Set (EuclideanSpace ℝ ι) := {y ∈ Ω | V y = M}
  obtain ⟨y_ne, hy_neΩ, hVne⟩ := hnot
  have hU_open : IsOpen U := by
    obtain ⟨W, hW_open, hW_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.mp hV_usc M
    have : U = Ω ∩ W := hW_eq
    rw [this]; exact hΩ_open.inter hW_open
  have hK_not_open : ¬IsOpen K_set := fun hK_open ↦ by
    have hcov : Ω ⊆ U ∪ K_set := fun y hy ↦
      (lt_or_eq_of_le (hmax hy)).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩)
    obtain ⟨_, _, ⟨_, hlt⟩, ⟨_, heq⟩⟩ := hΩ_conn.isPreconnected U K_set hU_open hK_open hcov
      ⟨y_ne, hy_neΩ, hy_neΩ, lt_of_le_of_ne (hmax hy_neΩ) hVne⟩ ⟨y₀, hy₀, hy₀, rfl⟩
    exact hlt.ne heq
  rw [Metric.isOpen_iff] at hK_not_open
  push Not at hK_not_open
  obtain ⟨y_b, hy_bK, hnot_ball⟩ := hK_not_open
  obtain ⟨ρ, hρ_pos, hball_ρ⟩ := Metric.isOpen_iff.mp hΩ_open y_b hy_bK.1
  have hnot_sub : ¬ball y_b (ρ / 3) ⊆ K_set := hnot_ball (ρ / 3) (by positivity)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨z, hz_ball, hz_notK⟩ := hnot_sub
  have hzΩ : z ∈ Ω := hball_ρ (ball_subset_ball (by linarith) hz_ball)
  have hzU : z ∈ U := ⟨hzΩ, lt_of_le_of_ne (hmax hzΩ) (fun h ↦ hz_notK ⟨hzΩ, h⟩)⟩
  have hcb_sub : closedBall y_b (2 * ρ / 3) ⊆ Ω :=
    (closedBall_subset_ball (by linarith)).trans hball_ρ
  set K_loc : Set (EuclideanSpace ℝ ι) := closedBall y_b (2 * ρ / 3) ∩ V ⁻¹' Ici M
  have hK_loc_comp : IsCompact K_loc :=
    (hV_usc.mono hcb_sub).isCompact_inter_preimage_Ici (isCompact_closedBall _ _) M
  have hy_b_loc : y_b ∈ K_loc := ⟨mem_closedBall_self (by positivity), hy_bK.2.ge⟩
  obtain ⟨y₁, hy₁_loc, hy₁_dist⟩ := hK_loc_comp.exists_infDist_eq_dist ⟨y_b, hy_b_loc⟩ z
  set r := dist z y₁
  have hr_pos : 0 < r := by
    rw [← hy₁_dist]
    exact (hK_loc_comp.isClosed.notMem_iff_infDist_pos ⟨y_b, hy_b_loc⟩).mp
      fun h ↦ hzU.2.not_ge h.2
  have hr_lt : r < ρ / 3 :=
    hy₁_dist ▸ (infDist_le_dist_of_mem hy_b_loc).trans_lt (mem_ball.mp hz_ball)
  have hball_U : ∀ y ∈ ball z r, V y < M := fun y hy ↦ by
    have hy_cb : y ∈ closedBall y_b (2 * ρ / 3) := by
      rw [mem_closedBall]
      have htri : dist y y_b ≤ dist y z + dist z y_b := dist_triangle y z y_b
      have h1 : dist y z < r := mem_ball.mp hy
      have h2 : dist z y_b < ρ / 3 := mem_ball.mp hz_ball
      linarith
    by_contra hge
    push Not at hge
    have hle : r ≤ dist z y := hy₁_dist ▸ infDist_le_dist_of_mem ⟨hy_cb, hge⟩
    rw [dist_comm] at hle
    exact (mem_ball.mp hy).not_ge hle
  refine ⟨z, y₁, r, hr_pos, rfl, fun y hy ↦ hball_ρ ?_,
    le_antisymm (hmax (hcb_sub hy₁_loc.1)) hy₁_loc.2, fun y hy hne ↦ ?_⟩
  · rw [mem_ball]
    have hy1 : dist y y₁ ≤ r / 4 := mem_closedBall.mp hy
    have hz1 : dist z y_b < ρ / 3 := mem_ball.mp hz_ball
    have hyb1 : dist y₁ y_b ≤ dist z y₁ + dist z y_b := by
      rw [dist_comm z y₁]; exact dist_triangle y₁ z y_b
    linarith [dist_triangle y y₁ y_b]
  · have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      y z y₁
    have hdist_pos : 0 < dist y y₁ := dist_pos.mpr hne
    have hsq_z' : dist y (midpoint ℝ z y₁) ^ 2 ≤ (dist z y₁ / 2) ^ 2 := by
      exact sq_le_sq' (by linarith [dist_nonneg (x := y) (y := midpoint ℝ z y₁)])
        (mem_closedBall.mp hy)
    have hsq_lt : dist y z ^ 2 < dist z y₁ ^ 2 := by nlinarith [sq_pos_of_pos hdist_pos]
    exact hball_U y (mem_ball.mpr ((sq_lt_sq₀ dist_nonneg hr_pos.le).mp hsq_lt))

/-- **Viscosity strong maximum principle** for linear second-order elliptic operators in
non-divergence form: on a connected open set `Ω ⊆ EuclideanSpace ℝ ι` where `A` is locally
uniformly elliptic and `(A, b)` is locally bounded on compact subsets, every upper semicontinuous
viscosity subsolution `V` of `-tr(A D² V) - ⟪b, ∇ V⟫ ≤ 0` that attains a global maximum on
`Ω` at some `y₀ ∈ Ω` is constant on `Ω`. -/
theorem isConst_on_of_isMaxOn_of_isEllipticViscositySubsolutionOn
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hA_ell : ∀ K ⊆ Ω, IsCompact K → ∃ lam > 0, ∀ y ∈ K,
      ∀ v : EuclideanSpace ℝ ι, lam * ‖v‖ ^ 2 ≤ ⟪v, (A y).toEuclideanLin v⟫)
    (hAb_bdd : ∀ K ⊆ Ω, IsCompact K →
      ∃ C_A C_b : ℝ, ∀ y ∈ K, (A y).trace ≤ C_A ∧ ‖b y‖ ≤ C_b)
    {V : EuclideanSpace ℝ ι → ℝ} (hV_usc : UpperSemicontinuousOn V Ω)
    (hV_sub : IsEllipticViscositySubsolutionOn Ω (negLinearEllipticOp A b) V)
    {y₀ : EuclideanSpace ℝ ι} (hy₀ : y₀ ∈ Ω) (hmax : IsMaxOn V Ω y₀) :
    ∀ y ∈ Ω, V y = V y₀ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨z, y₁, r, hr_pos, hr_eq, hS_sub, hVy₁, hApollonius⟩ :=
    exists_interior_hopf_config hΩ_open hΩ_conn hV_usc hy₀ hmax hnot
  set M := V y₀
  set z' : EuclideanSpace ℝ ι := midpoint ℝ z y₁
  set r' : ℝ := r / 2
  set S : Set (EuclideanSpace ℝ ι) := closedBall y₁ (r' / 2)
  have hr'_pos : 0 < r' := by positivity
  have hS_sub' : S ⊆ Ω := by simpa [S, r', div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hS_sub
  have hy₁z' : dist y₁ z' = r' := by
    rw [dist_comm, dist_midpoint_right, Real.norm_two, ← hr_eq]
    change (2 : ℝ)⁻¹ * r = r / 2
    ring
  have hS_annulus : ∀ y ∈ S, r' / 2 ≤ ‖y - z'‖ ∧ ‖y - z'‖ ≤ 3 * r' / 2 := fun y hy ↦ by
    have hyy₁ : dist y y₁ ≤ r' / 2 := mem_closedBall.mp hy
    rw [← dist_eq_norm]
    exact ⟨by linarith [dist_triangle y₁ y z', dist_comm y₁ y, hy₁z'],
      by linarith [dist_triangle y y₁ z', hy₁z']⟩
  obtain ⟨lam, hlam_pos, hA_S⟩ := hA_ell S hS_sub' (isCompact_closedBall _ _)
  obtain ⟨C_A, C_b, hAb_S⟩ := hAb_bdd S hS_sub' (isCompact_closedBall _ _)
  have hCb_nonneg : 0 ≤ C_b :=
    (norm_nonneg (b y₁)).trans (hAb_S y₁ (mem_closedBall_self (by positivity))).2
  set α : ℝ := (max C_A 0 + C_b * (3 * r' / 2) + 1) / (2 * lam * (r' / 2) ^ 2)
  have hα_pos : 0 < α := by positivity
  set w : EuclideanSpace ℝ ι → ℝ :=
    fun x ↦ Real.exp (-α * ‖x - z'‖ ^ 2) - Real.exp (-α * r' ^ 2)
  have hw_cd : ContDiff ℝ 2 w :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hw_Lpos : ∀ y ∈ S, 0 < linearEllipticOp A b y (∇ w y) (ellipticHessianMatrix w y) := by
    intro y hy
    rw [linearEllipticOp_hopfBarrier]
    obtain ⟨hlo, hhi⟩ := hS_annulus y hy
    have hq : lam * (r' / 2) ^ 2 ≤ ⟪y - z', (A y).toEuclideanLin (y - z')⟫ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlo 2) hlam_pos.le).trans
        (hA_S y hy (y - z'))
    have htr : (A y).trace ≤ max C_A 0 := (hAb_S y hy).1.trans (le_max_left _ _)
    have hdrift : ⟪b y, y - z'⟫ ≤ C_b * (3 * r' / 2) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul (hAb_S y hy).2 hhi (norm_nonneg _) hCb_nonneg)
    have hα_mul : 2 * α * (lam * (r' / 2) ^ 2) = max C_A 0 + C_b * (3 * r' / 2) + 1 := by
      have hden : (2 * lam * (r' / 2) ^ 2) ≠ 0 := by positivity
      calc 2 * α * (lam * (r' / 2) ^ 2) = α * (2 * lam * (r' / 2) ^ 2) := by ring
        _ = max C_A 0 + C_b * (3 * r' / 2) + 1 := div_mul_cancel₀ _ hden
    exact mul_pos (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hq (by positivity)])
  set K_in : Set (EuclideanSpace ℝ ι) := sphere y₁ (r' / 2) ∩ closedBall z' r'
  have hmargin : ∃ η > 0, ∀ y ∈ K_in, V y ≤ M - η := by
    by_cases hne : K_in.Nonempty
    · have hK_in_sub : K_in ⊆ Ω := fun y hy ↦ hS_sub' (sphere_subset_closedBall hy.1)
      obtain ⟨y_in, hy_in, hmax_in⟩ := (hV_usc.mono hK_in_sub).exists_isMaxOn
        hne ((isCompact_sphere y₁ (r' / 2)).inter_right isClosed_closedBall)
      have hne1 : y_in ≠ y₁ := fun h ↦ by
        have hd := mem_sphere.mp hy_in.1; rw [h, dist_self] at hd; linarith
      refine ⟨M - V y_in, sub_pos.mpr (hApollonius y_in hy_in.2 hne1), fun y hy ↦ ?_⟩
      have hle : V y ≤ V y_in := hmax_in hy
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun y hy ↦ (hne ▸ hy).elim⟩
  obtain ⟨η, hη_pos, hV_Kin⟩ := hmargin
  set ε : ℝ := η / 2
  have hε_pos : 0 < ε := by positivity
  have hbdry_lt : ∀ y ∈ sphere y₁ (r' / 2), V y + ε * w y < M := fun y hy ↦ by
    by_cases hyz' : y ∈ closedBall z' r'
    · have hw1 : w y ≤ 1 := by
        have h1 : Real.exp (-α * ‖y - z'‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y - z'‖])
        linarith [Real.exp_pos (-α * r' ^ 2)]
      have hmul : ε * w y ≤ ε := mul_le_of_le_one_right hε_pos.le hw1
      have hhalf : ε < η := by change η / 2 < η; linarith
      linarith [hV_Kin y ⟨hy, hyz'⟩]
    · rw [mem_closedBall, not_le, dist_eq_norm] at hyz'
      have hsq : r' ^ 2 < ‖y - z'‖ ^ 2 := by nlinarith
      have hw_neg : w y < 0 := sub_neg.mpr (Real.exp_lt_exp.mpr (by nlinarith))
      have hVy : V y ≤ M := hmax (hS_sub' (sphere_subset_closedBall hy))
      nlinarith
  have hVε_usc : UpperSemicontinuousOn (fun y ↦ V y + ε * w y) S :=
    (hV_usc.mono hS_sub').add
      (continuousOn_const.mul hw_cd.continuous.continuousOn).upperSemicontinuousOn
  obtain ⟨y_star, hy_starS, hy_star_max⟩ := hVε_usc.exists_isMaxOn
    ⟨y₁, mem_closedBall_self (by positivity)⟩ (isCompact_closedBall _ _)
  have hw_y₁ : w y₁ = 0 := by simp only [w, ← dist_eq_norm, hy₁z', sub_self]
  have hmax_ge : M ≤ V y_star + ε * w y_star := by
    simpa [hw_y₁, hVy₁] using hy_star_max (mem_closedBall_self (by positivity))
  have hy_star_ball : y_star ∈ ball y₁ (r' / 2) :=
    mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hy_starS)
      fun heq ↦ (hbdry_lt y_star (mem_sphere.mpr heq)).not_ge hmax_ge)
  set φ : EuclideanSpace ℝ ι → ℝ := fun y ↦ (-ε) * w y + (V y_star + ε * w y_star)
  have htouch : TouchesFromAbove Ω V φ y_star := by
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y_star hy_star_ball
    refine touchesFromAbove_iff.mpr ⟨by simp [φ], δ, hδ_pos, fun y _ hy ↦ ?_⟩
    have hyS : y ∈ S := ball_subset_closedBall (hδ_sub (by rwa [mem_ball, dist_eq_norm]))
    have hle : V y + ε * w y ≤ V y_star + ε * w y_star := hy_star_max hyS
    simp only [φ]; linarith
  have hvisc := hV_sub (hS_sub' hy_starS)
    ((contDiffAt_const.mul hw_cd.contDiffAt).add contDiffAt_const) htouch
  simp only [negLinearEllipticOp_apply, neg_nonpos] at hvisc
  have hφ_grad : ∇ φ y_star = (-ε) • ∇ w y_star := by
    change ∇ (fun y ↦ ((-ε) • w) y + (V y_star + ε * w y_star)) y_star = (-ε) • ∇ w y_star
    rw [gradient_add_const, gradient_smul_of_differentiableAt (-ε)
      (hw_cd.differentiable (by norm_num) y_star)]
  have hφ_hess : ellipticHessianMatrix φ y_star = (-ε) • ellipticHessianMatrix w y_star := by
    change ellipticHessianMatrix (fun y ↦ ((-ε) • w) y + (V y_star + ε * w y_star)) y_star = _
    rw [ellipticHessianMatrix_add_const, ellipticHessianMatrix_smul]
  rw [hφ_grad, hφ_hess, linearEllipticOp_smul] at hvisc
  nlinarith [hw_Lpos y_star hy_starS]

end LinearElliptic

/-! ### Elliptic viscosity Liouville theorems with Lyapunov barriers -/

section Liouville

variable {ι : Type*} [Fintype ι]

private lemma tendsto_smul_cocompact {y : EuclideanSpace ℝ ι} (hy : 0 < ‖y‖) :
    Tendsto (fun t : ℝ ↦ t • y) atTop (cocompact (EuclideanSpace ℝ ι)) := by
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : EuclideanSpace ℝ ι) ?_
  refine (Filter.Tendsto.atTop_mul_const hy tendsto_id).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht, id_eq]

section LiouvilleTheorems

variable [DecidableEq ι]

/-- **Elliptic viscosity Liouville theorem (general subsolution form)**: let `A` be locally
uniformly elliptic and `(A, b)` locally bounded on compact subsets of `EuclideanSpace ℝ ι`. If
`ω` is globally `C²` with `L[A, b] ω ≤ 0` outside `‖y‖ > R₀`, and `V` is an upper semicontinuous
viscosity subsolution of `-L[A, b] V ≤ 0` on `EuclideanSpace ℝ ι` such that `V - ε • ω → -∞` at
infinity for every `ε > 0`, then `V` is constant. -/
theorem isConst_of_lyapunov_sub_tendsto_atBot_of_isEllipticViscositySubsolution
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hA_ell : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → ∃ lam > 0, ∀ y ∈ K,
      ∀ v : EuclideanSpace ℝ ι, lam * ‖v‖ ^ 2 ≤ ⟪v, (A y).toEuclideanLin v⟫)
    (hAb_bdd : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K →
      ∃ C_A C_b : ℝ, ∀ y ∈ K, (A y).trace ≤ C_A ∧ ‖b y‖ ≤ C_b)
    {ω : EuclideanSpace ℝ ι → ℝ} (hω_cd : ContDiff ℝ 2 ω) {R₀ : ℝ}
    (hω_lyap : ∀ y : EuclideanSpace ℝ ι, R₀ < ‖y‖ →
      linearEllipticOp A b y (∇ ω y) (ellipticHessianMatrix ω y) ≤ 0)
    {V : EuclideanSpace ℝ ι → ℝ} (hV_usc : UpperSemicontinuous V)
    (hV_sub : IsEllipticViscositySubsolutionOn univ (negLinearEllipticOp A b) V)
    (hV_bot : ∀ ε > 0,
      Tendsto (fun y ↦ V y - ε * ω y) (cocompact (EuclideanSpace ℝ ι)) atBot) :
    ∃ c : ℝ, ∀ y : EuclideanSpace ℝ ι, V y = c := by
  set R₁ : ℝ := max R₀ 0
  set K₀ : Set (EuclideanSpace ℝ ι) := closedBall 0 R₁
  have hK₀_comp : IsCompact K₀ := isCompact_closedBall _ _
  have hK₀_ne : K₀.Nonempty := ⟨0, mem_closedBall_self (le_max_right _ _)⟩
  obtain ⟨y_K, _, hmax_K⟩ := (hV_usc.upperSemicontinuousOn K₀).exists_isMaxOn hK₀_ne hK₀_comp
  obtain ⟨y_ω, _, hmin_ω⟩ := hK₀_comp.exists_isMinOn hK₀_ne hω_cd.continuous.continuousOn
  have hstep : ∀ ε > 0, ∀ y : EuclideanSpace ℝ ι, V y - ε * ω y ≤ V y_K - ε * ω y_ω := by
    intro ε hε
    set Vε : EuclideanSpace ℝ ι → ℝ := fun y ↦ V y - ε * ω y
    have hVε_usc : UpperSemicontinuous Vε := by
      have : Vε = fun y ↦ V y + (-ε) * ω y := by ext y; ring
      rw [this]; exact hV_usc.add (continuous_const.mul hω_cd.continuous).upperSemicontinuous
    have hglob : ∃ y_star : EuclideanSpace ℝ ι, IsMaxOn Vε univ y_star := by
      have hev : {y | Vε y ≤ Vε 0 - 1} ∈ cocompact (EuclideanSpace ℝ ι) :=
        Filter.tendsto_atBot.mp (hV_bot ε hε) (Vε 0 - 1)
      rw [Filter.mem_cocompact] at hev
      obtain ⟨K, hK_comp, hK_le⟩ := hev
      obtain ⟨y_star, _, hmax'⟩ := (hVε_usc.upperSemicontinuousOn (K ∪ {0})).exists_isMaxOn
        ⟨0, Or.inr rfl⟩ (hK_comp.union isCompact_singleton)
      refine ⟨y_star, fun y _ ↦ ?_⟩
      by_cases hyK' : y ∈ K ∪ {0}
      · exact hmax' hyK'
      · have h1 : Vε y ≤ Vε 0 - 1 := hK_le fun h ↦ hyK' (Or.inl h)
        have h2 : Vε 0 ≤ Vε y_star := hmax' (Or.inr rfl)
        exact h1.trans (by linarith)
    obtain ⟨y_star, hy_star_max⟩ := hglob
    have hy_star_K₀ : y_star ∈ K₀ := by
      rw [mem_closedBall, dist_zero_right]
      by_contra hgt
      push Not at hgt
      set W : Set (EuclideanSpace ℝ ι) := {y | R₁ < ‖y‖}
      have hW_open : IsOpen W := isOpen_lt continuous_const continuous_norm
      set Ω₀ : Set (EuclideanSpace ℝ ι) := connectedComponentIn W y_star
      have hΩ₀_open : IsOpen Ω₀ := hW_open.connectedComponentIn
      have hΩ₀_sub : Ω₀ ⊆ W := connectedComponentIn_subset W y_star
      have hVε_sub : IsEllipticViscositySubsolutionOn Ω₀ (negLinearEllipticOp A b) Vε := by
        rw [isEllipticViscositySubsolutionOn_iff]
        intro y hy φ hφ htouch
        set ψ : EuclideanSpace ℝ ι → ℝ := φ + ε • ω
        have htouch_V : TouchesFromAbove Ω₀ V ψ y := by
          obtain ⟨heq, δ, hδ, hle⟩ := touchesFromAbove_iff.mp htouch
          refine touchesFromAbove_iff.mpr ⟨by simp [ψ, Vε] at heq ⊢; linarith, δ, hδ,
            fun z hz hnorm ↦ ?_⟩
          have hz_le := hle hz hnorm
          change V z - ε * ω z ≤ φ z at hz_le
          change V z ≤ φ z + ε * ω z
          linarith
        have hvisc := (hV_sub.mono hΩ₀_open (subset_univ Ω₀)) hy
          (hφ.add (hω_cd.contDiffAt.const_smul ε)) htouch_V
        simp only [negLinearEllipticOp_apply, neg_nonpos] at hvisc ⊢
        have hgrad_ψ : ∇ ψ y = ∇ φ y + ε • ∇ ω y := by
          change ∇ (φ + ε • ω) y = ∇ φ y + ε • ∇ ω y
          rw [gradient_add_of_differentiableAt (hφ.differentiableAt (by norm_num))
            ((hω_cd.differentiable (by norm_num) y).const_smul ε),
            gradient_smul_of_differentiableAt ε (hω_cd.differentiable (by norm_num) y)]
        have hhess_ψ : ellipticHessianMatrix ψ y =
            ellipticHessianMatrix φ y + ε • ellipticHessianMatrix ω y := by
          change ellipticHessianMatrix (φ + ε • ω) y = _
          rw [ellipticHessianMatrix_add hφ
              (show ContDiffAt ℝ 2 (ε • ω) y from hω_cd.contDiffAt.const_smul ε),
            ellipticHessianMatrix_smul]
        change 0 ≤ linearEllipticOp A b y (∇ ψ y) (ellipticHessianMatrix ψ y) at hvisc
        rw [hgrad_ψ, hhess_ψ, linearEllipticOp_add, linearEllipticOp_smul] at hvisc
        have hlyap := hω_lyap y (lt_of_le_of_lt (le_max_left R₀ 0) (hΩ₀_sub hy))
        nlinarith
      have hconst := isConst_on_of_isMaxOn_of_isEllipticViscositySubsolutionOn
        hΩ₀_open (isConnected_connectedComponentIn_iff.mpr hgt)
        (fun K _ hK ↦ hA_ell K hK) (fun K _ hK ↦ hAb_bdd K hK)
        (hVε_usc.upperSemicontinuousOn Ω₀) hVε_sub (mem_connectedComponentIn hgt)
        (fun y _ ↦ hy_star_max (mem_univ y))
      have hray_sub : (fun t : ℝ ↦ t • y_star) '' Ici 1 ⊆ Ω₀ := by
        refine (isPreconnected_Ici.image _
            (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
          ⟨1, by simp, one_smul ℝ y_star⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        change R₁ < ‖t • y_star‖
        rw [norm_smul, Real.norm_of_nonneg (by linarith [mem_Ici.mp ht])]
        nlinarith [mem_Ici.mp ht, norm_nonneg y_star]
      have hray_bot : Tendsto (fun t : ℝ ↦ Vε (t • y_star)) atTop atBot :=
        (hV_bot ε hε).comp (tendsto_smul_cocompact (lt_of_le_of_lt (le_max_right R₀ 0) hgt))
      obtain ⟨T, hT⟩ :=
        Filter.eventually_atTop.mp (Filter.tendsto_atBot.mp hray_bot (Vε y_star - 1))
      have hle := hT (max T 1) (le_max_left _ _)
      rw [hconst (max T 1 • y_star) (hray_sub ⟨max T 1, le_max_right _ _, rfl⟩)] at hle
      linarith
    intro y
    have h1 : V y - ε * ω y ≤ V y_star - ε * ω y_star := hy_star_max (mem_univ y)
    have h2 : V y_star ≤ V y_K := hmax_K hy_star_K₀
    have h3 : ω y_ω ≤ ω y_star := hmin_ω hy_star_K₀
    nlinarith
  have hglobal_max : IsMaxOn V univ y_K := fun y _ ↦ by
    by_contra hgt
    push Not at hgt
    have hV_gt : V y_K < V y := lt_of_not_ge hgt
    set D : ℝ := |ω y - ω y_ω| + 1
    have hD_pos : 0 < D := by positivity
    set ε : ℝ := (V y - V y_K) / (2 * D)
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hV_gt) (by positivity)
    have hmul : ε * (ω y - ω y_ω) ≤ (V y - V y_K) / 2 := by
      have h1 : ε * (ω y - ω y_ω) ≤ ε * D :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hε_pos.le
      have h2 : ε * D = (V y - V y_K) / 2 := by
        simp only [ε]; field_simp [hD_pos.ne']
      linarith
    have hstep_y := hstep ε hε_pos y
    have hmul' : ε * ω y - ε * ω y_ω ≤ (V y - V y_K) / 2 := by nlinarith
    linarith
  refine ⟨V y_K, fun y ↦ ?_⟩
  exact isConst_on_of_isMaxOn_of_isEllipticViscositySubsolutionOn
    isOpen_univ ⟨⟨0, mem_univ 0⟩, isPreconnected_univ⟩ (fun K _ hK ↦ hA_ell K hK)
    (fun K _ hK ↦ hAb_bdd K hK) (hV_usc.upperSemicontinuousOn univ) hV_sub (mem_univ y_K)
    hglobal_max y (mem_univ y)

/-- **Elliptic viscosity Liouville theorem (subsolution form with `V / ω → 0`)**:
if `ω` is globally `C²`, coercive, and satisfies `L[A, b] ω ≤ 0` for `‖y‖ > R₀`, and `V` is an
upper semicontinuous viscosity subsolution of `-L[A, b] V ≤ 0` on `EuclideanSpace ℝ ι` with
`V(y) / ω(y) → 0` at infinity, then `V` is constant. -/
theorem isConst_of_lyapunov_of_isEllipticViscositySubsolution
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hA_ell : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → ∃ lam > 0, ∀ y ∈ K,
      ∀ v : EuclideanSpace ℝ ι, lam * ‖v‖ ^ 2 ≤ ⟪v, (A y).toEuclideanLin v⟫)
    (hAb_bdd : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K →
      ∃ C_A C_b : ℝ, ∀ y ∈ K, (A y).trace ≤ C_A ∧ ‖b y‖ ≤ C_b)
    {ω : EuclideanSpace ℝ ι → ℝ} (hω_cd : ContDiff ℝ 2 ω)
    (hω_coerc : Tendsto ω (cocompact (EuclideanSpace ℝ ι)) atTop) {R₀ : ℝ}
    (hω_lyap : ∀ y : EuclideanSpace ℝ ι, R₀ < ‖y‖ →
      linearEllipticOp A b y (∇ ω y) (ellipticHessianMatrix ω y) ≤ 0)
    {V : EuclideanSpace ℝ ι → ℝ} (hV_usc : UpperSemicontinuous V)
    (hV_sub : IsEllipticViscositySubsolutionOn univ (negLinearEllipticOp A b) V)
    (hV_ratio : Tendsto (fun y ↦ V y / ω y) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0)) :
    ∃ c : ℝ, ∀ y : EuclideanSpace ℝ ι, V y = c := by
  refine isConst_of_lyapunov_sub_tendsto_atBot_of_isEllipticViscositySubsolution
    hA_ell hAb_bdd hω_cd hω_lyap hV_usc hV_sub fun ε hε ↦ Filter.tendsto_atBot.mpr fun M ↦ ?_
  filter_upwards [hω_coerc.eventually (Filter.eventually_gt_atTop 0),
    hω_coerc.eventually (Filter.eventually_ge_atTop (-2 * M / ε)),
    hV_ratio.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 2))] with y hpos hbig hrat
  have hV_le : V y < (ε / 2) * ω y := (div_lt_iff₀ hpos).mp hrat
  have hM_le : -M ≤ (ε / 2) * ω y := by
    have hmul := mul_le_mul_of_nonneg_left hbig (by positivity : (0 : ℝ) ≤ ε / 2)
    have heq : ε / 2 * (-2 * M / ε) = -M := by field_simp
    linarith
  linarith

/-- **Elliptic viscosity Liouville theorem (supersolution form with `U / ω → 0`)**:
dual statement for a lower semicontinuous viscosity supersolution `U` of `-L[A, b] U ≥ 0` on
`EuclideanSpace ℝ ι`. -/
theorem isConst_of_lyapunov_of_isEllipticViscositySupersolution
    {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hA_ell : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K → ∃ lam > 0, ∀ y ∈ K,
      ∀ v : EuclideanSpace ℝ ι, lam * ‖v‖ ^ 2 ≤ ⟪v, (A y).toEuclideanLin v⟫)
    (hAb_bdd : ∀ K : Set (EuclideanSpace ℝ ι), IsCompact K →
      ∃ C_A C_b : ℝ, ∀ y ∈ K, (A y).trace ≤ C_A ∧ ‖b y‖ ≤ C_b)
    {ω : EuclideanSpace ℝ ι → ℝ} (hω_cd : ContDiff ℝ 2 ω)
    (hω_coerc : Tendsto ω (cocompact (EuclideanSpace ℝ ι)) atTop) {R₀ : ℝ}
    (hω_lyap : ∀ y : EuclideanSpace ℝ ι, R₀ < ‖y‖ →
      linearEllipticOp A b y (∇ ω y) (ellipticHessianMatrix ω y) ≤ 0)
    {U : EuclideanSpace ℝ ι → ℝ} (hU_lsc : LowerSemicontinuous U)
    (hU_sup : IsEllipticViscositySupersolutionOn univ (negLinearEllipticOp A b) U)
    (hU_ratio : Tendsto (fun y ↦ U y / ω y) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0)) :
    ∃ c : ℝ, ∀ y : EuclideanSpace ℝ ι, U y = c := by
  have hneg_ratio : Tendsto (fun y ↦ (-U) y / ω y) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
    have heq : (fun y ↦ (-U) y / ω y) = fun y ↦ -(U y / ω y) := by ext y; simp [neg_div]
    rw [heq, ← neg_zero]; exact hU_ratio.neg
  obtain ⟨c, hc⟩ := isConst_of_lyapunov_of_isEllipticViscositySubsolution hA_ell hAb_bdd hω_cd
    hω_coerc hω_lyap (upperSemiContinuous_neg_iff.mpr hU_lsc)
    (isEllipticViscositySubsolutionOn_neg_iff.mpr hU_sup) hneg_ratio
  exact ⟨-c, fun y ↦ by have h := hc y; simp only [Pi.neg_apply] at h; linarith⟩

end LiouvilleTheorems

end Liouville

/-! ### Smooth logarithmic-quadratic Lyapunov barrier -/

section LogQuadBarrierBasic

variable {ι : Type*} [Fintype ι]

/-- Globally smooth logarithmic-quadratic Lyapunov barrier
`ω(y) = (‖y‖² + 1) log(‖y‖² + 1)` on `EuclideanSpace ℝ ι`. -/
def logQuadBarrier (y : EuclideanSpace ℝ ι) : ℝ :=
  (‖y‖ ^ 2 + 1) * Real.log (‖y‖ ^ 2 + 1)

theorem logQuadBarrier_def (y : EuclideanSpace ℝ ι) :
    logQuadBarrier y = (‖y‖ ^ 2 + 1) * Real.log (‖y‖ ^ 2 + 1) := by
  rw [logQuadBarrier]

/-- Nonnegativity of `TauCeti.PDE.logQuadBarrier`: `0 ≤ logQuadBarrier y` everywhere. -/
theorem logQuadBarrier_nonneg (y : EuclideanSpace ℝ ι) : 0 ≤ logQuadBarrier y := by
  rw [logQuadBarrier_def]
  exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith [sq_nonneg ‖y‖]))

/-- `TauCeti.PDE.logQuadBarrier` is globally `C²` on `EuclideanSpace ℝ ι`. -/
theorem contDiff_logQuadBarrier : ContDiff ℝ 2 (logQuadBarrier (ι := ι)) := by
  have hs : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 + 1) :=
    (contDiff_norm_sq ℝ).add contDiff_const
  exact hs.mul (hs.log fun y ↦ by positivity)

/-- Coercivity of `TauCeti.PDE.logQuadBarrier`: `logQuadBarrier y → +∞` as `‖y‖ → ∞`. -/
theorem tendsto_logQuadBarrier_cocompact_atTop :
    Tendsto (logQuadBarrier (ι := ι)) (cocompact (EuclideanSpace ℝ ι)) atTop := by
  have hnorm : Tendsto (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2 + 1)
      (cocompact (EuclideanSpace ℝ ι)) atTop :=
    (Filter.tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by norm_num))).comp
      tendsto_norm_cocompact_atTop
  exact hnorm.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp hnorm)

/-- Any function of at most quadratic growth `|V y| ≤ C (1 + ‖y‖²)` decays relative to
`TauCeti.PDE.logQuadBarrier`: `V y / logQuadBarrier y → 0` at infinity. -/
theorem tendsto_div_logQuadBarrier_zero_of_quad_bound {V : EuclideanSpace ℝ ι → ℝ} {C : ℝ}
    (hV : ∀ y : EuclideanSpace ℝ ι, |V y| ≤ C * (1 + ‖y‖ ^ 2)) :
    Tendsto (fun y ↦ V y / logQuadBarrier y) (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (by simpa using hV 0)
  have hlog : Tendsto (fun y : EuclideanSpace ℝ ι ↦ Real.log (‖y‖ ^ 2 + 1))
      (cocompact (EuclideanSpace ℝ ι)) atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by norm_num))).comp
        tendsto_norm_cocompact_atTop)
  have hbound : Tendsto (fun y : EuclideanSpace ℝ ι ↦ C / Real.log (‖y‖ ^ 2 + 1))
      (cocompact (EuclideanSpace ℝ ι)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hlog.eventually (Filter.eventually_gt_atTop 0)] with y hlog_pos
  rw [Real.norm_eq_abs, abs_div, logQuadBarrier_def, abs_of_pos (mul_pos (by positivity) hlog_pos)]
  have hs_pos : 0 < ‖y‖ ^ 2 + 1 := by positivity
  calc |V y| / ((‖y‖ ^ 2 + 1) * Real.log (‖y‖ ^ 2 + 1))
      ≤ (C * (‖y‖ ^ 2 + 1)) / ((‖y‖ ^ 2 + 1) * Real.log (‖y‖ ^ 2 + 1)) := by
        gcongr; linarith [hV y]
    _ = C / Real.log (‖y‖ ^ 2 + 1) := by field_simp

private lemma hasDerivAt_s_mul_log {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log s + 1) s := by
  refine ((hasDerivAt_id s).mul (Real.hasDerivAt_log hs)).congr_deriv ?_
  simp only [id_eq, one_mul, mul_inv_cancel₀ hs]

/-- Exact gradient of `TauCeti.PDE.logQuadBarrier`:
`∇ logQuadBarrier y = (2 * (log (‖y‖² + 1) + 1)) • y`. -/
theorem gradient_logQuadBarrier (y : EuclideanSpace ℝ ι) :
    ∇ (logQuadBarrier (ι := ι)) y = (2 * (Real.log (‖y‖ ^ 2 + 1) + 1)) • y := by
  have hs_pos : 0 < ‖y‖ ^ 2 + 1 := by positivity
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1) ((2 : ℝ) • innerSL ℝ y) y := by
    refine (((hasFDerivAt_id y).norm_sq).add_const (1 : ℝ)).congr_fderiv ?_
    ext v; simp [two_smul]
  have hcomp : HasFDerivAt (logQuadBarrier (ι := ι))
      ((2 * (Real.log (‖y‖ ^ 2 + 1) + 1)) • innerSL ℝ y) y := by
    refine ((hasDerivAt_s_mul_log hs_pos.ne').comp_hasFDerivAt y hf).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [gradient, hcomp.fderiv, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (innerSL ℝ y) = y := by
    rw [LinearIsometryEquiv.symm_apply_eq]; rfl
  rw [hdual]

end LogQuadBarrierBasic

section LogQuadBarrierHessian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact coordinate Hessian entry of `TauCeti.PDE.logQuadBarrier`. -/
theorem ellipticHessianMatrix_logQuadBarrier_apply (y : EuclideanSpace ℝ ι) (i j : ι) :
    ellipticHessianMatrix (logQuadBarrier (ι := ι)) y i j =
      2 * (Real.log (‖y‖ ^ 2 + 1) + 1) * (if i = j then 1 else 0) +
        4 / (‖y‖ ^ 2 + 1) * (y i * y j) := by
  set s : ℝ := ‖y‖ ^ 2 + 1
  have hs_pos : 0 < s := by positivity
  set g : ℝ → ℝ := fun t ↦ t * Real.log t
  have hg_cd : ContDiffAt ℝ 2 g s := contDiffAt_id.mul (Real.contDiffAt_log.mpr hs_pos.ne')
  have hf_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1) y :=
    (contDiff_norm_sq ℝ).contDiffAt.add contDiffAt_const
  have hg1 : deriv g s = Real.log s + 1 := (hasDerivAt_s_mul_log hs_pos.ne').deriv
  have hg2 : iteratedDeriv 2 g s = s⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv g =ᶠ[𝓝 s] fun t ↦ Real.log t + 1 := by
      filter_upwards [Ioi_mem_nhds hs_pos] with t ht
      exact (hasDerivAt_s_mul_log (Set.mem_Ioi.mp ht).ne').deriv
    rw [hev.deriv_eq]
    exact ((Real.hasDerivAt_log hs_pos.ne').add_const (1 : ℝ)).deriv
  rw [ellipticHessianMatrix_apply,
    show logQuadBarrier (ι := ι) = g ∘ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1) from rfl,
    TauCeti.fderiv_fderiv_scalar_comp_apply (f := fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1)
      hg_cd hf_cd]
  have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1) y = (2 : ℝ) • innerSL ℝ y := by
    rw [fderiv_add_const, fderiv_norm_sq]; ext v; simp [two_smul]
  have hf2 : fderiv ℝ (fderiv ℝ fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * (if i = j then 1 else 0) := by
    have hD : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 + 1) =
        fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2) := funext fun _ ↦ fderiv_add_const 1
    rw [hD, TauCeti.fderiv_fderiv_norm_sq_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [EuclideanSpace.inner_single_right, hij, hij.symm]
  rw [hf1, hf2, hg1, hg2]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, one_mul, div_eq_mul_inv, starRingEnd_apply, star_trivial]
  ring

/-- Closed-form action of `TauCeti.PDE.linearEllipticOp` on `TauCeti.PDE.logQuadBarrier`. -/
theorem linearEllipticOp_logQuadBarrier (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ ι) :
    linearEllipticOp A b y (∇ (logQuadBarrier (ι := ι)) y)
        (ellipticHessianMatrix (logQuadBarrier (ι := ι)) y) =
      2 * (Real.log (‖y‖ ^ 2 + 1) + 1) * ((A y).trace + ⟪b y, y⟫) +
        4 / (‖y‖ ^ 2 + 1) * ⟪y, (A y).toEuclideanLin y⟫ := by
  rw [linearEllipticOp_apply, gradient_logQuadBarrier, real_inner_smul_right,
    trace_mul_diag_add_rankOne (A y) (ellipticHessianMatrix (logQuadBarrier (ι := ι)) y)
      (2 * (Real.log (‖y‖ ^ 2 + 1) + 1)) (4 / (‖y‖ ^ 2 + 1)) y
      (fun i j ↦ ellipticHessianMatrix_logQuadBarrier_apply y i j)]
  ring

/-- Drift-recurrence superharmonicity criterion for `TauCeti.PDE.logQuadBarrier`: if
`tr(A y) ≤ C_tr`, `⟪y, A(y) y⟫ ≤ C_A ‖y‖²`, and `⟪b y, y⟫ ≤ -r` for `‖y‖ > R₁` with
`C_tr < r`, then `L[A, b] logQuadBarrier ≤ 0` outside a sufficiently large ball `‖y‖ > R₀`. -/
theorem linearEllipticOp_logQuadBarrier_nonpos {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {R₁ C_tr C_A r : ℝ}
    (hA_tr : ∀ y : EuclideanSpace ℝ ι, R₁ < ‖y‖ → (A y).trace ≤ C_tr)
    (hA_quad : ∀ y : EuclideanSpace ℝ ι, R₁ < ‖y‖ →
      ⟪y, (A y).toEuclideanLin y⟫ ≤ C_A * ‖y‖ ^ 2)
    (hb_rec : ∀ y : EuclideanSpace ℝ ι, R₁ < ‖y‖ → ⟪b y, y⟫ ≤ -r)
    (hr : C_tr < r) :
    ∃ R₀ : ℝ, ∀ y : EuclideanSpace ℝ ι, R₀ < ‖y‖ →
      linearEllipticOp A b y (∇ (logQuadBarrier (ι := ι)) y)
        (ellipticHessianMatrix (logQuadBarrier (ι := ι)) y) ≤ 0 := by
  set δ : ℝ := r - C_tr
  have hδ_pos : 0 < δ := sub_pos.mpr hr
  set C_pos : ℝ := max C_A 0
  have hC_pos : 0 ≤ C_pos := le_max_right _ _
  refine ⟨max R₁ (Real.exp (2 * C_pos / δ)), fun y hy ↦ ?_⟩
  have hyR₁ : R₁ < ‖y‖ := (le_max_left _ _).trans_lt hy
  have hy_exp : Real.exp (2 * C_pos / δ) < ‖y‖ := (le_max_right _ _).trans_lt hy
  have hnorm_gt_one : 1 < ‖y‖ := (Real.one_le_exp (by positivity)).trans_lt hy_exp
  have hlog_gt : 2 * C_pos / δ < Real.log (‖y‖ ^ 2 + 1) := by
    rw [← Real.log_exp (2 * C_pos / δ)]
    exact Real.log_lt_log (Real.exp_pos _) (by nlinarith)
  rw [linearEllipticOp_logQuadBarrier]
  have hsum_le : (A y).trace + ⟪b y, y⟫ ≤ -δ := by linarith [hA_tr y hyR₁, hb_rec y hyR₁]
  have hquad_le : 4 / (‖y‖ ^ 2 + 1) * ⟪y, (A y).toEuclideanLin y⟫ ≤ 4 * C_pos := by
    have hs_pos : 0 < ‖y‖ ^ 2 + 1 := by positivity
    have hq1 : ⟪y, (A y).toEuclideanLin y⟫ ≤ C_pos * (‖y‖ ^ 2 + 1) := by
      calc ⟪y, (A y).toEuclideanLin y⟫ ≤ C_A * ‖y‖ ^ 2 := hA_quad y hyR₁
        _ ≤ C_pos * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        _ ≤ C_pos * (‖y‖ ^ 2 + 1) := by nlinarith
    calc 4 / (‖y‖ ^ 2 + 1) * ⟪y, (A y).toEuclideanLin y⟫
        ≤ 4 / (‖y‖ ^ 2 + 1) * (C_pos * (‖y‖ ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = 4 * C_pos := by field_simp
  have hlog_mul : 2 * C_pos < δ * Real.log (‖y‖ ^ 2 + 1) := by
    have h := (div_lt_iff₀ hδ_pos).mp hlog_gt; linarith
  have hlog_nonneg : 0 ≤ Real.log (‖y‖ ^ 2 + 1) := Real.log_nonneg (by nlinarith)
  nlinarith

end LogQuadBarrierHessian

/-! ### Nontrivial positive and hypothesis-sharpness witnesses -/

section Witnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma negLaplacian_antitone :
    ∀ ⦃y : EuclideanSpace ℝ ι⦄, y ∈ (univ : Set (EuclideanSpace ℝ ι)) →
      ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
        M.IsSymm → N.IsSymm → M ≤ N →
          negLinearEllipticOp (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ 0) y r p N ≤
            negLinearEllipticOp (fun _ ↦ (1 : Matrix ι ι ℝ)) (fun _ ↦ 0) y r p M :=
  negLinearEllipticOp_antitone fun _ _ v ↦ by
    rw [inner_toEuclideanLin_eq_toQuadraticForm', Matrix.toQuadraticForm'_apply, one_mulVec]
    simpa [dotProduct, sq] using Finset.sum_nonneg fun i _ ↦ sq_nonneg (v i)

section NonemptyWitnesses

variable [Nonempty ι]

/-- Positive and negative witnesses for `TauCeti.PDE.IsEllipticViscositySolutionOn` for the
Laplacian `-Δ V = 0` on `EuclideanSpace ℝ ι` (`[Nonempty ι]`): `V ≡ 1` is a solution while
`W(y) = ‖y‖²` is not. -/
theorem exists_isEllipticViscositySolutionOn_and_not_isEllipticViscositySolutionOn :
    let F := negLinearEllipticOp (ι := ι) (fun _ ↦ 1) (fun _ ↦ 0)
    (∃ V : EuclideanSpace ℝ ι → ℝ,
        (∃ y, V y ≠ 0) ∧ IsEllipticViscositySolutionOn univ F V) ∧
      ∃ W : EuclideanSpace ℝ ι → ℝ, ¬IsEllipticViscositySolutionOn univ F W := by
  intro F
  refine ⟨⟨fun _ ↦ 1, ⟨0, one_ne_zero⟩, ?_⟩, ⟨fun y ↦ ‖y‖ ^ 2, fun hsol ↦ ?_⟩⟩
  · rw [isEllipticViscositySolutionOn_iff_classical isOpen_univ negLaplacian_antitone
      (fun _ _ ↦ contDiffAt_const)]
    intro y _; simp [negLinearEllipticOp_apply, linearEllipticOp_apply]
  · have hclass := (isEllipticViscositySolutionOn_iff_classical isOpen_univ negLaplacian_antitone
      (fun _ _ ↦ (contDiff_norm_sq ℝ).contDiffAt)).mp hsol 0 (mem_univ 0)
    have hhess : ellipticHessianMatrix (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2) 0 =
        (2 : ℝ) • (1 : Matrix ι ι ℝ) := by
      ext i j
      rw [ellipticHessianMatrix_apply, TauCeti.fderiv_fderiv_norm_sq_apply]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · have h0 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
          simp [EuclideanSpace.inner_single_right, hij]
        simp [h0, hij]
    simp only [negLinearEllipticOp_apply, linearEllipticOp_apply, hhess, one_mul, trace_smul,
      trace_one, smul_eq_mul, inner_zero_left, add_zero, neg_eq_zero] at hclass
    have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    linarith

/-- Sharpness of the sub-Lyapunov growth condition in the Liouville theorem: on any nontrivial
`EuclideanSpace ℝ ι` (`[Nonempty ι]`), a coordinate projection `V(y) = y i₀` is a nonconstant
`C²` elliptic viscosity solution of `-Δ V = 0`. -/
theorem exists_nonconst_isEllipticViscositySolutionOn_negLaplacian :
    ∃ V : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ 2 V ∧
        IsEllipticViscositySolutionOn univ
          (negLinearEllipticOp (ι := ι) (fun _ ↦ 1) (fun _ ↦ 0)) V ∧
        ¬∃ c : ℝ, ∀ y, V y = c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))
  refine ⟨L, L.contDiff, ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [isEllipticViscositySolutionOn_iff_classical isOpen_univ negLaplacian_antitone
      (fun _ _ ↦ L.contDiff.contDiffAt)]
    intro y _
    have hhess : ellipticHessianMatrix L y = 0 := by
      ext i j
      have hf1 : fderiv ℝ (fun z : EuclideanSpace ℝ ι ↦ L z) = fun _ ↦ L :=
        funext fun _ ↦ L.fderiv
      simp [ellipticHessianMatrix_apply, hf1, fderiv_const_apply]
    simp [negLinearEllipticOp_apply, linearEllipticOp_apply, hhess]
  · have h0 := hc 0
    have h1 := hc (EuclideanSpace.single i₀ 1)
    have hL1 : L (EuclideanSpace.single i₀ 1) = 1 := by simp [L]
    simp only [L, map_zero] at h0
    change L (EuclideanSpace.single i₀ 1) = c at h1
    linarith

/-- Sharpness of uniform ellipticity in the Liouville theorem: for the degenerate operator
`A = 0, b = 0` on any nontrivial `EuclideanSpace ℝ ι` (`[Nonempty ι]`), `V(y) = sin (y i₀)` is
bounded, `C²`, and an elliptic viscosity solution of `-0 = 0`, yet nonconstant. -/
theorem exists_bounded_nonconst_isEllipticViscositySolutionOn_zero :
    ∃ V : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ 2 V ∧ (∀ y, |V y| ≤ 1) ∧
        IsEllipticViscositySolutionOn univ
          (negLinearEllipticOp (ι := ι) (fun _ ↦ 0) (fun _ ↦ 0)) V ∧
        ¬∃ c : ℝ, ∀ y, V y = c := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  set L : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i₀ (1 : ℝ))
  refine ⟨fun y ↦ Real.sin (L y), Real.contDiff_sin.comp L.contDiff,
    fun y ↦ Real.abs_sin_le_one (L y), ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [isEllipticViscositySolutionOn_iff, isEllipticViscositySubsolutionOn_iff,
      isEllipticViscositySupersolutionOn_iff]
    exact ⟨fun _ _ _ _ _ ↦ by simp [negLinearEllipticOp_apply, linearEllipticOp_apply],
      fun _ _ _ _ _ ↦ by simp [negLinearEllipticOp_apply, linearEllipticOp_apply]⟩
  · have h0 := hc 0
    have h1 := hc ((Real.pi / 2) • EuclideanSpace.single i₀ 1)
    have hL1 : L ((Real.pi / 2) • EuclideanSpace.single i₀ 1) = Real.pi / 2 := by
      simp [L, map_smul]
    simp only [L, map_zero, Real.sin_zero] at h0
    change Real.sin (L ((Real.pi / 2) • EuclideanSpace.single i₀ 1)) = c at h1
    rw [hL1, Real.sin_pi_div_two] at h1
    linarith

end NonemptyWitnesses

end Witnesses

end TauCeti.PDE
