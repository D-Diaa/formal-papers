module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Foundations for Elliptic Viscosity Solutions and Second-Order Semijets

This module develops the core pointwise calculus and second-order semijet infrastructure for
fully nonlinear elliptic PDEs `F(x, u(x), ∇ u(x), D² u(x)) = 0` on open subsets of
`EuclideanSpace ℝ ι`, following Crandall–Ishii–Lions.

## Main definitions

* `PaperLib.PDE.ellipticHessianMatrix`: coordinate Hessian matrix `D² φ(y)` in the standard basis
  of `EuclideanSpace ℝ ι`.
* `PaperLib.PDE.TouchesFromAbove`, `PaperLib.PDE.TouchesFromBelow`: local one-sided touching of a
  function by a smooth test function on a domain `Ω`.
* `PaperLib.PDE.IsEllipticViscositySubsolutionOn`,
  `PaperLib.PDE.IsEllipticViscositySupersolutionOn`,
  `PaperLib.PDE.IsEllipticViscositySolutionOn`: Crandall–Ishii–Lions viscosity subsolutions,
  supersolutions, and solutions via smooth test functions.
* `PaperLib.PDE.ellipticSuperjet`, `PaperLib.PDE.ellipticSubjet`,
  `PaperLib.PDE.ellipticSuperjetClosure`, `PaperLib.PDE.ellipticSubjetClosure`: second-order
  elliptic superjets, subjets, and their closures.
* `PaperLib.PDE.IsProperEllipticOpOn`: monotonicity in `r` with constant `γ ≥ 0` and degenerate
  ellipticity (antitonicity in the symmetric Hessian matrix).
* `PaperLib.PDE.quadraticTestFun`, `PaperLib.PDE.viscosityPerronEnvelope`: quadratic test
  functions for semijets and the pointwise Perron supremum envelope.

## Main results

* `PaperLib.PDE.isEllipticViscositySubsolutionOn_iff_classical`,
  `PaperLib.PDE.isEllipticViscositySupersolutionOn_iff_classical`,
  `PaperLib.PDE.isEllipticViscositySolutionOn_iff_classical`: equivalence with classical pointwise
  inequalities for `C²` functions under degenerate ellipticity.
* `PaperLib.PDE.mem_ellipticSuperjet_of_isLocalMax_sub`,
  `PaperLib.PDE.mem_ellipticSubjet_of_isLocalMin_sub`: second-order superjet/subjet membership
  from touching by a `C²` test function.
* `PaperLib.PDE.ellipticViscositySubsolution_superjetClosure_le`,
  `PaperLib.PDE.ellipticViscositySupersolution_subjetClosure_ge`: extension of viscosity
  inequalities from smooth test functions to semijet closures.
* `PaperLib.PDE.isEllipticViscositySubsolutionOn_sSup`: closure of viscosity subsolutions under
  pointwise suprema (Perron's lemma).

## References

* M. G. Crandall, H. Ishii, and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*, Bull. Amer. Math. Soc. (N.S.) 27 (1992), 1–67.
-/

namespace PaperLib.PDE

open Filter Matrix Metric Set Topology
open scoped Gradient MatrixOrder InnerProductSpace

public section

noncomputable section

section Hessian

variable {ι : Type*}

/-- Coordinate Hessian matrix of `φ : EuclideanSpace ℝ ι → ℝ` at `y` in the standard basis. -/
def ellipticHessianMatrix (φ : EuclideanSpace ℝ ι → ℝ) (y : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fderiv ℝ φ) y (@EuclideanSpace.single ι ℝ _ (Classical.decEq ι) i 1)
      (@EuclideanSpace.single ι ℝ _ (Classical.decEq ι) j 1)

theorem ellipticHessianMatrix_apply [DecidableEq ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) (i j : ι) :
    ellipticHessianMatrix φ y i j =
      fderiv ℝ (fderiv ℝ φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rw [ellipticHessianMatrix, Matrix.of_apply]
  cases hdec
  rfl

theorem ellipticHessianMatrix_isSymm [Fintype ι] {φ : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ y) :
    (ellipticHessianMatrix φ y).IsSymm := by
  classical
  ext i j
  simpa [ellipticHessianMatrix_apply, Matrix.transpose_apply] using
    hφ.isSymmSndFDerivAt (by simp) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

theorem ellipticHessianMatrix_add [Fintype ι] {φ ψ : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ y) (hψ : ContDiffAt ℝ 2 ψ y) :
    ellipticHessianMatrix (φ + ψ) y =
      ellipticHessianMatrix φ y + ellipticHessianMatrix ψ y := by
  classical
  have hφ_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ φ z := by
    filter_upwards [hφ.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hψ_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ ψ z := by
    filter_upwards [hψ.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have h_eq : fderiv ℝ (φ + ψ) =ᶠ[𝓝 y] fun z ↦ fderiv ℝ φ z + fderiv ℝ ψ z := by
    filter_upwards [hφ_diff, hψ_diff] with z h1 h2
    exact fderiv_add h1 h2
  have hφ2 : DifferentiableAt ℝ (fderiv ℝ φ) y := (hφ.hasFDerivAt_fderiv le_rfl).differentiableAt
  have hψ2 : DifferentiableAt ℝ (fderiv ℝ ψ) y := (hψ.hasFDerivAt_fderiv le_rfl).differentiableAt
  ext i j
  rw [ellipticHessianMatrix_apply, Matrix.add_apply, ellipticHessianMatrix_apply,
    ellipticHessianMatrix_apply, h_eq.fderiv_eq]
  exact congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) ↦
    L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (fderiv_add hφ2 hψ2)

theorem ellipticHessianMatrix_smul [Finite ι] (c : ℝ) (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (c • φ) y = c • ellipticHessianMatrix φ y := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext i j
  rw [ellipticHessianMatrix_apply, Matrix.smul_apply, ellipticHessianMatrix_apply,
    TauCeti.fderiv_fderiv_const_smul]
  rfl

@[simp]
theorem ellipticHessianMatrix_neg [Finite ι] (φ : EuclideanSpace ℝ ι → ℝ)
    (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (-φ) y = -ellipticHessianMatrix φ y := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext i j
  rw [ellipticHessianMatrix_apply, Matrix.neg_apply, ellipticHessianMatrix_apply,
    TauCeti.fderiv_fderiv_neg]
  rfl

@[simp]
theorem ellipticHessianMatrix_const (c : ℝ) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (fun _ ↦ c) y = 0 := by
  classical
  ext i j
  simp [ellipticHessianMatrix_apply]

theorem ellipticHessianMatrix_add_const [Finite ι] (φ : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (fun z ↦ φ z + c) y = ellipticHessianMatrix φ y := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  ext i j
  have hf : fderiv ℝ (fun z ↦ φ z + c) = fderiv ℝ φ := by
    ext z v
    exact congrArg (fun L : EuclideanSpace ℝ ι →L[ℝ] ℝ ↦ L v) (fderiv_add_const c)
  simp [ellipticHessianMatrix_apply, hf]

theorem ellipticHessianMatrix_sub [Fintype ι] {φ ψ : EuclideanSpace ℝ ι → ℝ}
    {y : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ y) (hψ : ContDiffAt ℝ 2 ψ y) :
    ellipticHessianMatrix (φ - ψ) y =
      ellipticHessianMatrix φ y - ellipticHessianMatrix ψ y := by
  have hψ' : ContDiffAt ℝ 2 (-ψ) y := hψ.neg
  change ellipticHessianMatrix (φ + (-ψ)) y = ellipticHessianMatrix φ y - ellipticHessianMatrix ψ y
  rw [ellipticHessianMatrix_add hφ hψ', ellipticHessianMatrix_neg, ← sub_eq_add_neg]

end Hessian

section Touching

variable {ι : Type*} [Fintype ι]

/-- `u` touches `φ` from above on `Ω` at `y₀`: `u y₀ = φ y₀` and `u ≤ φ` on an `Ω`-neighborhood
of `y₀`. -/
def TouchesFromAbove (Ω : Set (EuclideanSpace ℝ ι)) (u φ : EuclideanSpace ℝ ι → ℝ)
    (y₀ : EuclideanSpace ℝ ι) : Prop :=
  u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → u y ≤ φ y

theorem touchesFromAbove_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromAbove Ω u φ y₀ ↔
      u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → u y ≤ φ y :=
  Iff.rfl

/-- `u` touches `φ` from below on `Ω` at `y₀`: `u y₀ = φ y₀` and `φ ≤ u` on an `Ω`-neighborhood
of `y₀`. -/
def TouchesFromBelow (Ω : Set (EuclideanSpace ℝ ι)) (u φ : EuclideanSpace ℝ ι → ℝ)
    (y₀ : EuclideanSpace ℝ ι) : Prop :=
  u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → φ y ≤ u y

theorem touchesFromBelow_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromBelow Ω u φ y₀ ↔
      u y₀ = φ y₀ ∧ ∃ δ > 0, ∀ ⦃y⦄, y ∈ Ω → ‖y - y₀‖ < δ → φ y ≤ u y :=
  Iff.rfl

theorem TouchesFromAbove.of_isLocalMax_sub {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (heq : u y₀ = φ y₀) (hmax : IsLocalMax (fun y ↦ u y - φ y) y₀) :
    TouchesFromAbove Ω u φ y₀ := by
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  rcases hmax with ⟨δ, hδ, hle⟩
  refine ⟨heq, δ, hδ, fun y _ hy ↦ ?_⟩
  have hsub : u y - φ y ≤ u y₀ - φ y₀ := hle (by simpa [dist_eq_norm] using hy)
  linarith

theorem TouchesFromBelow.of_isLocalMin_sub {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (heq : u y₀ = φ y₀) (hmin : IsLocalMin (fun y ↦ u y - φ y) y₀) :
    TouchesFromBelow Ω u φ y₀ := by
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  rcases hmin with ⟨δ, hδ, hle⟩
  refine ⟨heq, δ, hδ, fun y _ hy ↦ ?_⟩
  have hsub : u y₀ - φ y₀ ≤ u y - φ y := hle (by simpa [dist_eq_norm] using hy)
  linarith

theorem TouchesFromAbove.add_const {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromAbove Ω u φ y₀) (c : ℝ) :
    TouchesFromAbove Ω (fun y ↦ u y + c) (fun y ↦ φ y + c) y₀ := by
  rcases h with ⟨heq, δ, hδ, hle⟩
  exact ⟨by linarith, δ, hδ, fun y hy hnorm ↦ by linarith [hle hy hnorm]⟩

theorem TouchesFromBelow.add_const {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromBelow Ω u φ y₀) (c : ℝ) :
    TouchesFromBelow Ω (fun y ↦ u y + c) (fun y ↦ φ y + c) y₀ := by
  rcases h with ⟨heq, δ, hδ, hle⟩
  exact ⟨by linarith, δ, hδ, fun y hy hnorm ↦ by linarith [hle hy hnorm]⟩

theorem touchesFromAbove_neg_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromAbove Ω (-u) (-φ) y₀ ↔ TouchesFromBelow Ω u φ y₀ := by
  simp only [touchesFromAbove_iff, touchesFromBelow_iff, Pi.neg_apply, neg_inj, neg_le_neg_iff]

theorem touchesFromBelow_neg_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι} :
    TouchesFromBelow Ω (-u) (-φ) y₀ ↔ TouchesFromAbove Ω u φ y₀ := by
  simp only [touchesFromAbove_iff, touchesFromBelow_iff, Pi.neg_apply, neg_inj, neg_le_neg_iff]

theorem TouchesFromAbove.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromAbove Ω u φ y₀) (hsub : Ω' ⊆ Ω) :
    TouchesFromAbove Ω' u φ y₀ := by
  rcases h with ⟨heq, δ, hδ, hle⟩
  exact ⟨heq, δ, hδ, fun y hy hnorm ↦ hle (hsub hy) hnorm⟩

theorem TouchesFromBelow.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (h : TouchesFromBelow Ω u φ y₀) (hsub : Ω' ⊆ Ω) :
    TouchesFromBelow Ω' u φ y₀ := by
  rcases h with ⟨heq, δ, hδ, hle⟩
  exact ⟨heq, δ, hδ, fun y hy hnorm ↦ hle (hsub hy) hnorm⟩

end Touching

section ViscosityDef

variable {ι : Type*} [Fintype ι]

/-- `u` is a viscosity subsolution of `F(x, u, ∇u, D²u) ≤ 0` on `Ω`: whenever a `C²` test
function `φ` touches `u` from above on `Ω` at `y₀ ∈ Ω`, `F y₀ (u y₀) (∇ φ y₀) (D² φ y₀) ≤ 0`. -/
def IsEllipticViscositySubsolutionOn (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
    ContDiffAt ℝ 2 φ y₀ → TouchesFromAbove Ω u φ y₀ →
      F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) ≤ 0

theorem isEllipticViscositySubsolutionOn_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySubsolutionOn Ω F u ↔
      ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
        ContDiffAt ℝ 2 φ y₀ → TouchesFromAbove Ω u φ y₀ →
          F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) ≤ 0 :=
  Iff.rfl

/-- `u` is a viscosity supersolution of `F(x, u, ∇u, D²u) ≥ 0` on `Ω`: whenever a `C²` test
function `φ` touches `u` from below on `Ω` at `y₀ ∈ Ω`, `0 ≤ F y₀ (u y₀) (∇ φ y₀) (D² φ y₀)`. -/
def IsEllipticViscositySupersolutionOn (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
    ContDiffAt ℝ 2 φ y₀ → TouchesFromBelow Ω u φ y₀ →
      0 ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀)

theorem isEllipticViscositySupersolutionOn_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySupersolutionOn Ω F u ↔
      ∀ ⦃y₀⦄, y₀ ∈ Ω → ∀ ⦃φ : EuclideanSpace ℝ ι → ℝ⦄,
        ContDiffAt ℝ 2 φ y₀ → TouchesFromBelow Ω u φ y₀ →
          0 ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) :=
  Iff.rfl

/-- `u` is a viscosity solution of `F(x, u, ∇u, D²u) = 0` on `Ω`. -/
def IsEllipticViscositySolutionOn (Ω : Set (EuclideanSpace ℝ ι))
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ)
    (u : EuclideanSpace ℝ ι → ℝ) : Prop :=
  IsEllipticViscositySubsolutionOn Ω F u ∧ IsEllipticViscositySupersolutionOn Ω F u

theorem isEllipticViscositySolutionOn_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ} :
    IsEllipticViscositySolutionOn Ω F u ↔
      IsEllipticViscositySubsolutionOn Ω F u ∧ IsEllipticViscositySupersolutionOn Ω F u :=
  Iff.rfl

theorem IsEllipticViscositySubsolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsEllipticViscositySubsolutionOn Ω F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsEllipticViscositySubsolutionOn Ω' F u := by
  intro y₀ hy₀ φ hφ htouch
  rcases Metric.isOpen_iff.mp hΩ' y₀ hy₀ with ⟨r, hr, hrsub⟩
  rcases htouch with ⟨heq, δ, hδ, hle⟩
  refine hu (hsub hy₀) hφ ⟨heq, min r δ, lt_min hr hδ, fun y _ hy ↦ ?_⟩
  have hyΩ' : y ∈ Ω' := hrsub (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_left r δ))
  exact hle hyΩ' (lt_of_lt_of_le hy (min_le_right r δ))

theorem IsEllipticViscositySupersolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsEllipticViscositySupersolutionOn Ω F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsEllipticViscositySupersolutionOn Ω' F u := by
  intro y₀ hy₀ φ hφ htouch
  rcases Metric.isOpen_iff.mp hΩ' y₀ hy₀ with ⟨r, hr, hrsub⟩
  rcases htouch with ⟨heq, δ, hδ, hle⟩
  refine hu (hsub hy₀) hφ ⟨heq, min r δ, lt_min hr hδ, fun y _ hy ↦ ?_⟩
  have hyΩ' : y ∈ Ω' := hrsub (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_left r δ))
  exact hle hyΩ' (lt_of_lt_of_le hy (min_le_right r δ))

theorem IsEllipticViscositySolutionOn.mono {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    {u : EuclideanSpace ℝ ι → ℝ}
    (hu : IsEllipticViscositySolutionOn Ω F u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsEllipticViscositySolutionOn Ω' F u :=
  ⟨hu.1.mono hΩ' hsub, hu.2.mono hΩ' hsub⟩

private theorem isLocalMax_sub_of_touchesFromAbove {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (hy₀ : y₀ ∈ Ω) (htouch : TouchesFromAbove Ω u φ y₀) :
    IsLocalMax (fun y ↦ u y - φ y) y₀ := by
  rcases Metric.isOpen_iff.mp hΩ y₀ hy₀ with ⟨r, hr, hrsub⟩
  rcases htouch with ⟨heq, δ, hδ, hle⟩
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff]
  refine ⟨min r δ, lt_min hr hδ, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have hyΩ : y ∈ Ω := hrsub (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_left r δ))
  have hle' := hle hyΩ (lt_of_lt_of_le hy (min_le_right r δ))
  linarith

private theorem isLocalMin_sub_of_touchesFromBelow {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (hy₀ : y₀ ∈ Ω) (htouch : TouchesFromBelow Ω u φ y₀) :
    IsLocalMin (fun y ↦ u y - φ y) y₀ := by
  rcases Metric.isOpen_iff.mp hΩ y₀ hy₀ with ⟨r, hr, hrsub⟩
  rcases htouch with ⟨heq, δ, hδ, hle⟩
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨min r δ, lt_min hr hδ, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  have hyΩ : y ∈ Ω := hrsub (by
    simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hy (min_le_left r δ))
  have hle' := hle hyΩ (lt_of_lt_of_le hy (min_le_right r δ))
  linarith

private theorem grad_eq_and_ellipticHessianMatrix_le_of_isLocalMax_sub
    {u φ : EuclideanSpace ℝ ι → ℝ} {y₀ : EuclideanSpace ℝ ι}
    (hu : ContDiffAt ℝ 2 u y₀) (hφ : ContDiffAt ℝ 2 φ y₀)
    (hmax : IsLocalMax (fun y ↦ u y - φ y) y₀) :
    ∇ u y₀ = ∇ φ y₀ ∧ ellipticHessianMatrix u y₀ ≤ ellipticHessianMatrix φ y₀ := by
  classical
  have hu1 : DifferentiableAt ℝ u y₀ := hu.differentiableAt (by simp)
  have hφ1 : DifferentiableAt ℝ φ y₀ := hφ.differentiableAt (by simp)
  have hgrad : ∇ u y₀ = ∇ φ y₀ := by
    have hfd : fderiv ℝ (fun y ↦ u y - φ y) y₀ = 0 := hmax.fderiv_eq_zero
    have hsub : fderiv ℝ (fun y ↦ u y - φ y) y₀ = fderiv ℝ u y₀ - fderiv ℝ φ y₀ :=
      fderiv_sub hu1 hφ1
    rw [hsub, sub_eq_zero] at hfd
    simp [gradient, hfd]
  have hdiff2 : ContDiffAt ℝ 2 (fun y ↦ u y - φ y) y₀ := hu.sub hφ
  have hdiff_ev : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ (fun y ↦ u y - φ y) y := by
    filter_upwards [hdiff2.eventually (by simp)] with y hy
    exact hy.differentiableAt (by simp)
  have hneg : ∀ w, fderiv ℝ (fderiv ℝ (fun y ↦ u y - φ y)) y₀ w w ≤ 0 := fun w ↦
    TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax hdiff_ev hmax w
  have hpsd : (Matrix.of fun i j ↦
      -fderiv ℝ (fderiv ℝ (fun y ↦ u y - φ y)) y₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).PosSemidef :=
    TauCeti.PDE.posSemidef_neg_fderiv_fderiv hdiff2 hneg
  have hmat_eq : (Matrix.of fun i j ↦
      -fderiv ℝ (fderiv ℝ (fun y ↦ u y - φ y)) y₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      ellipticHessianMatrix φ y₀ - ellipticHessianMatrix u y₀ := by
    have hsub := ellipticHessianMatrix_sub hu hφ
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hsub
    simp only [Matrix.sub_apply, ellipticHessianMatrix_apply] at hij
    change ((fderiv ℝ (fderiv ℝ (fun y ↦ u y - φ y)) y₀) (EuclideanSpace.single i 1))
        (EuclideanSpace.single j 1) = _ at hij
    simp only [Matrix.of_apply, Matrix.sub_apply, ellipticHessianMatrix_apply]
    linarith
  rw [hmat_eq] at hpsd
  exact ⟨hgrad, Matrix.le_iff.mpr hpsd⟩

theorem isEllipticViscositySubsolutionOn_iff_classical {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : ∀ ⦃y⦄, y ∈ Ω → ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
      M.IsSymm → N.IsSymm → M ≤ N → F y r p N ≤ F y r p M)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y) :
    IsEllipticViscositySubsolutionOn Ω F u ↔
      ∀ y ∈ Ω, F y (u y) (∇ u y) (ellipticHessianMatrix u y) ≤ 0 := by
  constructor
  · intro hvisc y hy
    exact hvisc hy (hu y hy) ⟨rfl, 1, one_pos, fun _ _ _ ↦ le_rfl⟩
  · intro hcl y₀ hy₀ φ hφ htouch
    have hmax := isLocalMax_sub_of_touchesFromAbove hΩ hy₀ htouch
    rcases grad_eq_and_ellipticHessianMatrix_le_of_isLocalMax_sub (hu y₀ hy₀) hφ hmax with
      ⟨hgrad, hhess⟩
    have hmono := hF hy₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix_isSymm (hu y₀ hy₀))
      (ellipticHessianMatrix_isSymm hφ) hhess
    calc
      F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀)
        ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix u y₀) := hmono
      _ = F y₀ (u y₀) (∇ u y₀) (ellipticHessianMatrix u y₀) := by rw [hgrad]
      _ ≤ 0 := hcl y₀ hy₀

theorem isEllipticViscositySupersolutionOn_iff_classical {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : ∀ ⦃y⦄, y ∈ Ω → ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
      M.IsSymm → N.IsSymm → M ≤ N → F y r p N ≤ F y r p M)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y) :
    IsEllipticViscositySupersolutionOn Ω F u ↔
      ∀ y ∈ Ω, 0 ≤ F y (u y) (∇ u y) (ellipticHessianMatrix u y) := by
  constructor
  · intro hvisc y hy
    exact hvisc hy (hu y hy) ⟨rfl, 1, one_pos, fun _ _ _ ↦ le_rfl⟩
  · intro hcl y₀ hy₀ φ hφ htouch
    have hmin := isLocalMin_sub_of_touchesFromBelow hΩ hy₀ htouch
    have hmax : IsLocalMax (fun y ↦ φ y - u y) y₀ := by
      simpa [neg_sub] using hmin.neg
    rcases grad_eq_and_ellipticHessianMatrix_le_of_isLocalMax_sub hφ (hu y₀ hy₀) hmax with
      ⟨hgrad, hhess⟩
    have hmono := hF hy₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix_isSymm hφ)
      (ellipticHessianMatrix_isSymm (hu y₀ hy₀)) hhess
    calc
      0 ≤ F y₀ (u y₀) (∇ u y₀) (ellipticHessianMatrix u y₀) := hcl y₀ hy₀
      _ = F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix u y₀) := by rw [hgrad]
      _ ≤ F y₀ (u y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀) := hmono

theorem isEllipticViscositySolutionOn_iff_classical {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF : ∀ ⦃y⦄, y ∈ Ω → ∀ (r : ℝ) (p : EuclideanSpace ℝ ι) ⦃M N : Matrix ι ι ℝ⦄,
      M.IsSymm → N.IsSymm → M ≤ N → F y r p N ≤ F y r p M)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : ∀ y ∈ Ω, ContDiffAt ℝ 2 u y) :
    IsEllipticViscositySolutionOn Ω F u ↔
      ∀ y ∈ Ω, F y (u y) (∇ u y) (ellipticHessianMatrix u y) = 0 := by
  rw [isEllipticViscositySolutionOn_iff, isEllipticViscositySubsolutionOn_iff_classical hΩ hF hu,
    isEllipticViscositySupersolutionOn_iff_classical hΩ hF hu]
  constructor
  · rintro ⟨hle, hge⟩ y hy
    exact le_antisymm (hle y hy) (hge y hy)
  · intro heq
    exact ⟨fun y hy ↦ (heq y hy).le, fun y hy ↦ (heq y hy).ge⟩

end ViscosityDef

section Semijets

variable {ι : Type*} [Fintype ι]

/-- Second-order elliptic superjet `J^{2,+}_Ω u(x₀)`. -/
def ellipticSuperjet (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | pX.2.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
    u x ≤ u x₀ + ⟪pX.1, x - x₀⟫_ℝ +
      (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ pX.2 *ᵥ (x - x₀).ofLp) + ε * ‖x - x₀‖ ^ 2}

theorem mem_ellipticSuperjet_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      X.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
        u x ≤ u x₀ + ⟪p, x - x₀⟫_ℝ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ X *ᵥ (x - x₀).ofLp) + ε * ‖x - x₀‖ ^ 2 :=
  Iff.rfl

theorem isSymm_of_mem_ellipticSuperjet {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSuperjet Ω u x₀) : X.IsSymm :=
  h.1

/-- Second-order elliptic subjet `J^{2,-}_Ω u(x₀) = -J^{2,+}_Ω (-u)(x₀)`. -/
def ellipticSubjet (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | (-pX.1, -pX.2) ∈ ellipticSuperjet Ω (-u) x₀}

theorem mem_ellipticSubjet_iff_neg {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔ (-p, -X) ∈ ellipticSuperjet Ω (-u) x₀ :=
  Iff.rfl

theorem mem_ellipticSubjet_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔
      X.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
        u x₀ + ⟪p, x - x₀⟫_ℝ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ X *ᵥ (x - x₀).ofLp) - ε * ‖x - x₀‖ ^ 2 ≤ u x := by
  rw [mem_ellipticSubjet_iff_neg, mem_ellipticSuperjet_iff]
  constructor
  · rintro ⟨hX, hbound⟩
    refine ⟨by simpa using hX.neg, fun ε hε ↦ ?_⟩
    rcases hbound ε hε with ⟨δ, hδ, hle⟩
    refine ⟨δ, hδ, fun x hx hnorm ↦ ?_⟩
    have h' := hle x hx hnorm
    simp only [Pi.neg_apply, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg, mul_neg] at h'
    linarith
  · rintro ⟨hX, hbound⟩
    refine ⟨hX.neg, fun ε hε ↦ ?_⟩
    rcases hbound ε hε with ⟨δ, hδ, hle⟩
    refine ⟨δ, hδ, fun x hx hnorm ↦ ?_⟩
    have h' := hle x hx hnorm
    simp only [Pi.neg_apply, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg, mul_neg]
    linarith

theorem isSymm_of_mem_ellipticSubjet {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSubjet Ω u x₀) : X.IsSymm :=
  (mem_ellipticSubjet_iff.mp h).1

/-- Closure of the second-order elliptic superjet `J̄^{2,+}_Ω u(x₀)`. -/
def ellipticSuperjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | pX.2.IsSymm ∧
    ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
      (XSeq : ℕ → Matrix ι ι ℝ),
      (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSuperjet Ω u (x n)) ∧
      Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
      Tendsto pSeq atTop (𝓝 pX.1) ∧ Tendsto XSeq atTop (𝓝 pX.2)}

theorem mem_ellipticSuperjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
          (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSuperjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) :=
  Iff.rfl

theorem isSymm_of_mem_ellipticSuperjetClosure {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSuperjetClosure Ω u x₀) : X.IsSymm :=
  h.1

/-- Closure of the second-order elliptic subjet `J̄^{2,-}_Ω u(x₀) = -J̄^{2,+}_Ω (-u)(x₀)`. -/
def ellipticSubjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | (-pX.1, -pX.2) ∈ ellipticSuperjetClosure Ω (-u) x₀}

theorem mem_ellipticSubjetClosure_iff_neg {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔ (-p, -X) ∈ ellipticSuperjetClosure Ω (-u) x₀ :=
  Iff.rfl

theorem mem_ellipticSubjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
          (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSubjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [mem_ellipticSubjetClosure_iff_neg, mem_ellipticSuperjetClosure_iff]
  constructor
  · rintro ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩
    refine ⟨by simpa using hX.neg, x, (fun n ↦ -pSeq n), (fun n ↦ -XSeq n), hx, fun n ↦ ?_,
      hxlim, ?_, ?_, ?_⟩
    · simpa [mem_ellipticSubjet_iff_neg] using hjet n
    · simpa [Function.comp_def] using hulim.neg
    · simpa using hplim.neg
    · simpa using hXlim.neg
  · rintro ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩
    refine ⟨hX.neg, x, (fun n ↦ -pSeq n), (fun n ↦ -XSeq n), hx, fun n ↦ ?_,
      hxlim, hulim.neg, hplim.neg, hXlim.neg⟩
    exact mem_ellipticSubjet_iff_neg.mp (hjet n)

theorem isSymm_of_mem_ellipticSubjetClosure {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSubjetClosure Ω u x₀) : X.IsSymm :=
  (mem_ellipticSubjetClosure_iff.mp h).1

theorem ellipticSuperjet_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} (hsub : Ω' ⊆ Ω)
    (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjet Ω u x₀ ⊆ ellipticSuperjet Ω' u x₀ := by
  rintro ⟨p, X⟩ ⟨hX, hbound⟩
  refine ⟨hX, fun ε hε ↦ ?_⟩
  rcases hbound ε hε with ⟨δ, hδ, hle⟩
  exact ⟨δ, hδ, fun x hx hnorm ↦ hle x (hsub hx) hnorm⟩

theorem ellipticSubjet_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} (hsub : Ω' ⊆ Ω)
    (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjet Ω u x₀ ⊆ ellipticSubjet Ω' u x₀ := by
  rintro ⟨p, X⟩ hpX
  exact ellipticSuperjet_mono hsub (-u) x₀ hpX

theorem ellipticSuperjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hEq : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r) :
    ellipticSuperjet Ω u x₀ = ellipticSuperjet Ω' u x₀ := by
  have hsub : ∀ {A B : Set (EuclideanSpace ℝ ι)},
      A ∩ Metric.ball x₀ r = B ∩ Metric.ball x₀ r →
        ellipticSuperjet A u x₀ ⊆ ellipticSuperjet B u x₀ := by
    intro A B hAB ⟨p, X⟩ ⟨hX, hbound⟩
    refine ⟨hX, fun ε hε ↦ ?_⟩
    rcases hbound ε hε with ⟨δ, hδ, hle⟩
    refine ⟨min r δ, lt_min hr hδ, fun x hxB hnorm ↦ ?_⟩
    have hxB_ball : x ∈ B ∩ Metric.ball x₀ r := ⟨hxB, by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hnorm (min_le_left r δ)⟩
    rw [← hAB] at hxB_ball
    exact hle x hxB_ball.1 (lt_of_lt_of_le hnorm (min_le_right r δ))
  exact Subset.antisymm (hsub hEq) (hsub hEq.symm)

theorem ellipticSubjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hEq : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r) :
    ellipticSubjet Ω u x₀ = ellipticSubjet Ω' u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSubjet_iff_neg]
  rw [ellipticSuperjet_congr_nhds hr hEq]

theorem mem_ellipticSuperjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (h : (p, X) ∈ ellipticSuperjet Ω u x₀) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ :=
  ⟨h.1, fun _ ↦ x₀, fun _ ↦ p, fun _ ↦ X, fun _ ↦ hx₀, fun _ ↦ h,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

theorem mem_ellipticSubjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (h : (p, X) ∈ ellipticSubjet Ω u x₀) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ :=
  mem_ellipticSuperjetClosure_of_mem hx₀ h

theorem mem_ellipticSuperjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {pSeq : ℕ → EuclideanSpace ℝ ι}
    {XSeq : ℕ → Matrix ι ι ℝ}
    (hx : ∀ n, xSeq n ∈ Ω) (hjet : ∀ n, (pSeq n, XSeq n) ∈ ellipticSuperjet Ω u (xSeq n))
    (hxlim : Tendsto xSeq atTop (𝓝 x₀)) (hulim : Tendsto (u ∘ xSeq) atTop (𝓝 (u x₀)))
    (hplim : Tendsto pSeq atTop (𝓝 p)) (hXlim : Tendsto XSeq atTop (𝓝 X)) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ := by
  have hsymm : X.IsSymm := by
    have hcont : Continuous (Matrix.transpose : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
      continuous_id.matrix_transpose
    have hT : Tendsto (fun n ↦ Matrix.transpose (XSeq n)) atTop (𝓝 (Matrix.transpose X)) :=
      hcont.continuousAt.tendsto.comp hXlim
    have hEq : (fun n ↦ Matrix.transpose (XSeq n)) = XSeq := funext fun n ↦ (hjet n).1.eq
    rw [hEq] at hT
    exact tendsto_nhds_unique hT hXlim
  exact ⟨hsymm, xSeq, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩

theorem mem_ellipticSubjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {pSeq : ℕ → EuclideanSpace ℝ ι}
    {XSeq : ℕ → Matrix ι ι ℝ}
    (hx : ∀ n, xSeq n ∈ Ω) (hjet : ∀ n, (pSeq n, XSeq n) ∈ ellipticSubjet Ω u (xSeq n))
    (hxlim : Tendsto xSeq atTop (𝓝 x₀)) (hulim : Tendsto (u ∘ xSeq) atTop (𝓝 (u x₀)))
    (hplim : Tendsto pSeq atTop (𝓝 p)) (hXlim : Tendsto XSeq atTop (𝓝 X)) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ := by
  have hmem := mem_ellipticSuperjetClosure_of_tendsto (u := -u) hx
    (fun n ↦ mem_ellipticSubjet_iff_neg.mp (hjet n)) hxlim
    (by simpa [Function.comp_def] using hulim.neg) hplim.neg hXlim.neg
  exact mem_ellipticSubjetClosure_iff_neg.mpr hmem

theorem ellipticSuperjet_add_const (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjet Ω (fun x ↦ u x + c) x₀ = ellipticSuperjet Ω u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSuperjet_iff]
  constructor <;> rintro ⟨hX, hbound⟩ <;> refine ⟨hX, fun ε hε ↦ ?_⟩ <;>
    obtain ⟨δ, hδ, hle⟩ := hbound ε hε <;> exact ⟨δ, hδ, fun x hx hn ↦ by linarith [hle x hx hn]⟩

theorem ellipticSubjet_add_const (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjet Ω (fun x ↦ u x + c) x₀ = ellipticSubjet Ω u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSubjet_iff]
  constructor <;> rintro ⟨hX, hbound⟩ <;> refine ⟨hX, fun ε hε ↦ ?_⟩ <;>
    obtain ⟨δ, hδ, hle⟩ := hbound ε hε <;> exact ⟨δ, hδ, fun x hx hn ↦ by linarith [hle x hx hn]⟩

theorem ellipticSuperjetClosure_add_const (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjetClosure Ω (fun x ↦ u x + c) x₀ = ellipticSuperjetClosure Ω u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSuperjetClosure_iff, ellipticSuperjet_add_const, Function.comp_def]
  constructor
  · rintro ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩
    exact ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, by simpa using hulim.sub_const c, hplim, hXlim⟩
  · rintro ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩
    exact ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim.add_const c, hplim, hXlim⟩

theorem ellipticSubjetClosure_add_const (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjetClosure Ω (fun x ↦ u x + c) x₀ = ellipticSubjetClosure Ω u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSubjetClosure_iff, ellipticSubjet_add_const, Function.comp_def]
  constructor
  · rintro ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩
    exact ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, by simpa using hulim.sub_const c, hplim, hXlim⟩
  · rintro ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim, hplim, hXlim⟩
    exact ⟨hX, x, pSeq, XSeq, hx, hjet, hxlim, hulim.add_const c, hplim, hXlim⟩

theorem ellipticSuperjetClosure_empty (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjetClosure ∅ u x₀ = ∅ := by
  ext ⟨p, X⟩
  simp [mem_ellipticSuperjetClosure_iff]

theorem ellipticSubjetClosure_empty (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjetClosure ∅ u x₀ = ∅ := by
  ext ⟨p, X⟩
  simp [mem_ellipticSubjetClosure_iff]

end Semijets

section ProperAndQuadratic

variable {ι : Type*}

/-- An operator `F` is proper with constant `γ ≥ 0` on `Ω` if it is nonincreasing in the
symmetric Hessian matrix and satisfies `γ * (s - r) ≤ F x s p M - F x r p M` for `r ≤ s`. -/
def IsProperEllipticOpOn (Ω : Set (EuclideanSpace ℝ ι)) (γ : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ) : Prop :=
  0 ≤ γ ∧
    (∀ ⦃x⦄, x ∈ Ω → ∀ ⦃r s : ℝ⦄, r ≤ s → ∀ p M, γ * (s - r) ≤ F x s p M - F x r p M) ∧
    (∀ ⦃x⦄, x ∈ Ω → ∀ r p ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm → M ≤ N →
      F x r p N ≤ F x r p M)

theorem isProperEllipticOpOn_iff {Ω : Set (EuclideanSpace ℝ ι)} {γ : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ} :
    IsProperEllipticOpOn Ω γ F ↔
      0 ≤ γ ∧
      (∀ ⦃x⦄, x ∈ Ω → ∀ ⦃r s : ℝ⦄, r ≤ s → ∀ p M, γ * (s - r) ≤ F x s p M - F x r p M) ∧
      (∀ ⦃x⦄, x ∈ Ω → ∀ r p ⦃M N : Matrix ι ι ℝ⦄, M.IsSymm → N.IsSymm → M ≤ N →
        F x r p N ≤ F x r p M) :=
  Iff.rfl

theorem IsProperEllipticOpOn.nonneg {Ω : Set (EuclideanSpace ℝ ι)} {γ : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (h : IsProperEllipticOpOn Ω γ F) : 0 ≤ γ :=
  h.1

theorem IsProperEllipticOpOn.proper {Ω : Set (EuclideanSpace ℝ ι)} {γ : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (h : IsProperEllipticOpOn Ω γ F) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω)
    {r s : ℝ} (hrs : r ≤ s) (p : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) :
    γ * (s - r) ≤ F x s p M - F x r p M :=
  h.2.1 hx hrs p M

theorem IsProperEllipticOpOn.degenerate_elliptic {Ω : Set (EuclideanSpace ℝ ι)} {γ : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (h : IsProperEllipticOpOn Ω γ F) {x : EuclideanSpace ℝ ι} (hx : x ∈ Ω)
    (r : ℝ) (p : EuclideanSpace ℝ ι) {M N : Matrix ι ι ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (hMN : M ≤ N) :
    F x r p N ≤ F x r p M :=
  h.2.2 hx r p hM hN hMN

/-- Quadratic polynomial test function `c + ⟪p, x - x₀⟫ + ½ (x - x₀)ᵀ X (x - x₀)`. -/
def quadraticTestFun [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  c + ⟪p, x - x₀⟫_ℝ +
    (1 / 2 : ℝ) * ∑ i, ∑ j, X i j * ((x i - x₀ i) * (x j - x₀ j))

theorem quadraticTestFun_apply [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticTestFun c x₀ p X x =
      c + ⟪p, x - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ∑ i, ∑ j, X i j * ((x i - x₀ i) * (x j - x₀ j)) := by
  rw [quadraticTestFun]

theorem quadraticTestFun_self [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) :
    quadraticTestFun c x₀ p X x₀ = c := by
  simp [quadraticTestFun_apply]

theorem quadraticTestFun_eq_dotProduct [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticTestFun c x₀ p X x =
      c + ⟪p, x - x₀⟫_ℝ + (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ X *ᵥ (x - x₀).ofLp) := by
  rw [quadraticTestFun_apply]
  congr 2
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, PiLp.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem quadraticTestFun_eq_inner [Fintype ι] [DecidableEq ι] (c : ℝ)
    (x₀ p : EuclideanSpace ℝ ι) (X : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticTestFun c x₀ p X x =
      c + ⟪p, x - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - x₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X (x - x₀)⟫_ℝ := by
  rw [quadraticTestFun_eq_dotProduct]
  congr 2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.toEuclideanCLM_apply_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem contDiff_quadraticTestFun [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    (X : Matrix ι ι ℝ) :
    ContDiff ℝ ⊤ (quadraticTestFun c x₀ p X) := by
  classical
  have hfun : quadraticTestFun c x₀ p X = fun x ↦
      c + ⟪p, x - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪x - x₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X (x - x₀)⟫_ℝ :=
    funext (quadraticTestFun_eq_inner c x₀ p X)
  rw [hfun]
  have hsub : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ ι ↦ x - x₀) := contDiff_id.sub contDiff_const
  exact (contDiff_const.add (contDiff_const.inner ℝ hsub)).add
    (contDiff_const.mul (hsub.inner ℝ
      ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X).contDiff.comp hsub)))

private theorem hasFDerivAt_quadraticTestFun_of_isSymm [Fintype ι] [DecidableEq ι]
    (c : ℝ) (x₀ p : EuclideanSpace ℝ ι) {X : Matrix ι ι ℝ} (hX : X.IsSymm)
    (x : EuclideanSpace ℝ ι) :
    HasFDerivAt (quadraticTestFun c x₀ p X)
      (innerSL ℝ (p + Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X (x - x₀))) x := by
  have hfun : quadraticTestFun c x₀ p X = fun z ↦
      c + ⟪p, z - x₀⟫_ℝ +
        (1 / 2 : ℝ) * ⟪z - x₀, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X (z - x₀)⟫_ℝ :=
    funext (quadraticTestFun_eq_inner c x₀ p X)
  rw [hfun]
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ z - x₀) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const x₀
  have h1 : HasFDerivAt (fun z ↦ c + ⟪p, z - x₀⟫_ℝ) (innerSL ℝ p) x := by
    convert (hasFDerivAt_const c x).add ((hasFDerivAt_const p x).inner ℝ hsub) using 1
    ext v
    simp
  have hT_adj : T.adjoint = T := by
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial, hX.eq]
  have h2 : HasFDerivAt (fun z ↦ ⟪z - x₀, T (z - x₀)⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (T (x - x₀))) x := by
    refine (hsub.inner ℝ (T.hasFDerivAt.comp x hsub)).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, two_smul, add_apply,
      innerSL_apply_apply, Function.comp_apply]
    have h_adj_inner : ⟪x - x₀, T v⟫_ℝ = ⟪T (x - x₀), v⟫_ℝ := by
      have h := (ContinuousLinearMap.adjoint_inner_left T v (x - x₀)).symm
      rwa [hT_adj] at h
    have h_comm : ⟪v, T (x - x₀)⟫_ℝ = ⟪T (x - x₀), v⟫_ℝ := real_inner_comm _ _
    rw [h_adj_inner, h_comm]
  have h3 : HasFDerivAt (fun z ↦ (1 / 2 : ℝ) * ⟪z - x₀, T (z - x₀)⟫_ℝ)
      (innerSL ℝ (T (x - x₀))) x := by
    have h := h2.const_mul (1 / 2 : ℝ)
    convert h using 1
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  convert h1.add h3 using 1
  ext v
  simp [map_add]

theorem gradient_quadraticTestFun_self [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) :
    ∇ (quadraticTestFun c x₀ p X) x₀ = p := by
  classical
  have hf := hasFDerivAt_quadraticTestFun_of_isSymm c x₀ p hX x₀
  simp only [sub_self, map_zero, add_zero] at hf
  exact HasGradientAt.gradient hf

theorem ellipticHessianMatrix_quadraticTestFun [Fintype ι] (c : ℝ) (x₀ p : EuclideanSpace ℝ ι)
    {X : Matrix ι ι ℝ} (hX : X.IsSymm) (y : EuclideanSpace ℝ ι) :
    ellipticHessianMatrix (quadraticTestFun c x₀ p X) y = X := by
  classical
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X
  let L : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) :=
    (innerSL ℝ : EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ)).comp T
  have hf : fderiv ℝ (quadraticTestFun c x₀ p X) =
      fun x ↦ innerSL ℝ p - innerSL ℝ (T x₀) + L x := by
    ext x v
    have hfd := (hasFDerivAt_quadraticTestFun_of_isSymm c x₀ p hX x).fderiv
    rw [hfd]
    simp only [add_apply, sub_apply, L, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      map_add, map_sub]
    ring
  have hd2 : HasFDerivAt (fderiv ℝ (quadraticTestFun c x₀ p X)) L y := by
    rw [hf]
    convert (hasFDerivAt_const (innerSL ℝ p - innerSL ℝ (T x₀)) y).add L.hasFDerivAt using 1
    simp
  ext i j
  rw [ellipticHessianMatrix_apply, hd2.fderiv]
  simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [real_inner_comm, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]
  change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) X (EuclideanSpace.single i 1)) j = X i j
  rw [Matrix.toEuclideanCLM_apply_apply]
  simp [PiLp.single_apply, hX.apply i j]

private theorem norm_sub_le_eps_mul_norm_sq_of_fderiv_zero [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hg : ContDiffAt ℝ 2 g x₀) (hg0 : g x₀ = 0)
    (hg1 : fderiv ℝ g x₀ = 0) (hg2 : ellipticHessianMatrix g x₀ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x, ‖x - x₀‖ < δ → |g x| ≤ ε * ‖x - x₀‖ ^ 2 := by
  classical
  have hg2_zero : fderiv ℝ (fderiv ℝ g) x₀ = 0 := by
    ext v w
    simp only [zero_apply]
    let b := EuclideanSpace.basisFun ι ℝ
    have hv : v = ∑ i, (b.repr v).ofLp i • EuclideanSpace.single i 1 := by
      simpa [b] using (b.sum_repr v).symm
    have hw : w = ∑ j, (b.repr w).ofLp j • EuclideanSpace.single j 1 := by
      simpa [b] using (b.sum_repr w).symm
    rw [hv, hw]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun i _ ↦ ?_))
    have hij := congrArg (fun M : Matrix ι ι ℝ ↦ M i j) hg2
    simp only [ellipticHessianMatrix_apply, Matrix.zero_apply] at hij
    simp [hij]
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) x₀ := hg.continuousAt_fderiv_fderiv le_rfl
  have hbound_ev : ∀ᶠ z in 𝓝 x₀, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ε := by
    have hlt := hcont2.eventually (Metric.ball_mem_nhds (fderiv ℝ (fderiv ℝ g) x₀) hε)
    filter_upwards [hlt] with z hz
    rw [dist_eq_norm (fderiv ℝ (fderiv ℝ g) z) (fderiv ℝ (fderiv ℝ g) x₀),
      hg2_zero, sub_zero] at hz
    exact hz.le
  have hdiff1_ev : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ g z := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact hz.differentiableAt (by simp)
  have hdiff2_ev : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ (fderiv ℝ g) z := by
    filter_upwards [hg.eventually (by simp)] with z hz
    exact (hz.hasFDerivAt_fderiv le_rfl).differentiableAt
  have h_all := (hbound_ev.and (hdiff1_ev.and hdiff2_ev))
  rw [Metric.eventually_nhds_iff] at h_all
  rcases h_all with ⟨δ, hδ, hprop⟩
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  set r := ‖x - x₀‖
  have hr_sub : closedBall x₀ r ⊆ ball x₀ δ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    exact hz.trans_lt hx
  have hgrad_bound : ∀ z ∈ closedBall x₀ r, ‖fderiv ℝ g z‖ ≤ ε * r := fun z hz ↦ by
    have hdiff_sub : ∀ w ∈ closedBall x₀ r, DifferentiableAt ℝ (fderiv ℝ g) w := fun w hw ↦
      (hprop (by simpa [mem_ball, dist_eq_norm] using hr_sub hw)).2.2
    have hnorm_sub : ∀ w ∈ closedBall x₀ r, ‖fderiv ℝ (fderiv ℝ g) w‖ ≤ ε := fun w hw ↦
      (hprop (by simpa [mem_ball, dist_eq_norm] using hr_sub hw)).1
    have hmv := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
      hdiff_sub hnorm_sub (mem_closedBall_self (norm_nonneg (x - x₀))) hz
    rw [hg1, sub_zero] at hmv
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hmv.trans (mul_le_mul_of_nonneg_left hz hε.le)
  have hg_diff_sub : ∀ z ∈ closedBall x₀ r, DifferentiableAt ℝ g z := fun z hz ↦
    (hprop (by simpa [mem_ball, dist_eq_norm] using hr_sub hz)).2.1
  have hx_mem : x ∈ closedBall x₀ r := by simp [mem_closedBall, dist_eq_norm, r]
  have hmv_g := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_fderiv_le
    hg_diff_sub hgrad_bound (mem_closedBall_self (norm_nonneg (x - x₀))) hx_mem
  rw [hg0, sub_zero, Real.norm_eq_abs] at hmv_g
  simpa [r, sq, mul_assoc] using hmv_g

theorem mem_ellipticSuperjet_of_isLocalMax_sub [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {u φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hmax : IsLocalMaxOn (fun x ↦ u x - φ x) Ω x₀) :
    (∇ φ x₀, ellipticHessianMatrix φ x₀) ∈ ellipticSuperjet Ω u x₀ := by
  classical
  have hsymm : (ellipticHessianMatrix φ x₀).IsSymm := ellipticHessianMatrix_isSymm hφ
  refine ⟨hsymm, fun ε hε ↦ ?_⟩
  set ψ := quadraticTestFun (φ x₀) x₀ (∇ φ x₀) (ellipticHessianMatrix φ x₀)
  have hψ2 : ContDiffAt ℝ 2 ψ x₀ := (contDiff_quadraticTestFun _ _ _ _).contDiffAt.of_le le_top
  have hg0 : (fun x ↦ φ x - ψ x) x₀ = 0 := by simp [ψ, quadraticTestFun_self]
  have hg1 : fderiv ℝ (fun x ↦ φ x - ψ x) x₀ = 0 := by
    have hφ1 : DifferentiableAt ℝ φ x₀ := hφ.differentiableAt (by simp)
    have hψ1 : DifferentiableAt ℝ ψ x₀ := hψ2.differentiableAt (by simp)
    change fderiv ℝ (φ - ψ) x₀ = 0
    rw [fderiv_sub hφ1 hψ1, sub_eq_zero]
    ext v
    have hgrad := gradient_quadraticTestFun_self (φ x₀) x₀ (∇ φ x₀) hsymm
    simpa [ψ, gradient] using congrArg (fun z ↦ ⟪z, v⟫_ℝ) hgrad.symm
  have hg2 : ellipticHessianMatrix (fun x ↦ φ x - ψ x) x₀ = 0 := by
    have hsub := ellipticHessianMatrix_sub hφ hψ2
    change ellipticHessianMatrix (fun x ↦ φ x - ψ x) x₀ = _ at hsub
    simpa [ψ, ellipticHessianMatrix_quadraticTestFun _ _ _ hsymm] using hsub
  rcases norm_sub_le_eps_mul_norm_sq_of_fderiv_zero (hφ.sub hψ2) hg0 hg1 hg2 hε with
    ⟨δ₁, hδ₁, hbound⟩
  rw [IsLocalMaxOn, IsMaxFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
  rcases hmax with ⟨δ₂, hδ₂, hle⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hnorm ↦ ?_⟩
  have h1 := hbound x (lt_of_lt_of_le hnorm (min_le_left δ₁ δ₂))
  have h2 : u x - φ x ≤ u x₀ - φ x₀ :=
    hle (by simpa [mem_ball, dist_eq_norm] using lt_of_lt_of_le hnorm (min_le_right δ₁ δ₂)) hx
  have h3 : φ x - ψ x ≤ ε * ‖x - x₀‖ ^ 2 := (abs_le.mp h1).2
  have hψ_eq : ψ x = φ x₀ + ⟪∇ φ x₀, x - x₀⟫_ℝ +
      (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ ellipticHessianMatrix φ x₀ *ᵥ (x - x₀).ofLp) :=
    quadraticTestFun_eq_dotProduct _ _ _ _ _
  linarith

theorem mem_ellipticSubjet_of_isLocalMin_sub [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ ι)} {u φ : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hφ : ContDiffAt ℝ 2 φ x₀) (hmin : IsLocalMinOn (fun x ↦ u x - φ x) Ω x₀) :
    (∇ φ x₀, ellipticHessianMatrix φ x₀) ∈ ellipticSubjet Ω u x₀ := by
  classical
  rw [mem_ellipticSubjet_iff_neg]
  have hmax : IsLocalMaxOn (fun x ↦ (-u) x - (-φ) x) Ω x₀ := by
    simpa [sub_eq_add_neg, add_comm] using hmin.neg
  have hgrad : ∇ (fun x ↦ -φ x) x₀ = -∇ φ x₀ := by
    simp [gradient]
  have hhess : ellipticHessianMatrix (fun x ↦ -φ x) x₀ = -ellipticHessianMatrix φ x₀ :=
    ellipticHessianMatrix_neg φ x₀
  have hmem := mem_ellipticSuperjet_of_isLocalMax_sub hφ.neg hmax
  change (∇ (fun x ↦ -φ x) x₀, ellipticHessianMatrix (fun x ↦ -φ x) x₀) ∈
    ellipticSuperjet Ω (-u) x₀ at hmem
  rwa [hgrad, hhess] at hmem

end ProperAndQuadratic

section JetClosureAndPerron

variable {ι : Type*} [Fintype ι]

private theorem dotProduct_one_mulVec_self [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ v.ofLp) = ‖v‖ ^ 2 := by
  rw [Matrix.one_mulVec, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [star_trivial]

private theorem ellipticViscositySubsolution_superjet_le
    {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : IsEllipticViscositySubsolutionOn Ω F u)
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} (hx₀ : x₀ ∈ Ω)
    (hjet : (p, X) ∈ ellipticSuperjet Ω u x₀) :
    F x₀ (u x₀) p X ≤ 0 := by
  classical
  rcases mem_ellipticSuperjet_iff.mp hjet with ⟨hX, hbound⟩
  have hseq : ∀ k : ℕ,
      F x₀ (u x₀) p (X + (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) ≤ 0 := by
    intro k
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rcases hbound ((k : ℝ) + 1)⁻¹ hk_pos with ⟨δ, hδ, hle⟩
    set Xk := X + (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)
    set φ := quadraticTestFun (u x₀) x₀ p Xk
    have hXk : Xk.IsSymm := hX.add ((Matrix.isSymm_one).smul _)
    have htouch : TouchesFromAbove Ω u φ x₀ := by
      refine ⟨(quadraticTestFun_self _ _ _ _).symm, δ, hδ, fun x hx hnorm ↦ ?_⟩
      have h1 := hle x hx hnorm
      have h2 : φ x = u x₀ + ⟪p, x - x₀⟫_ℝ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ Xk *ᵥ (x - x₀).ofLp) :=
        quadraticTestFun_eq_dotProduct _ _ _ _ _
      have hquad : (x - x₀).ofLp ⬝ᵥ Xk *ᵥ (x - x₀).ofLp =
          (x - x₀).ofLp ⬝ᵥ X *ᵥ (x - x₀).ofLp +
            (2 * ((k : ℝ) + 1)⁻¹) * ‖x - x₀‖ ^ 2 := by
        simp only [Xk, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, dotProduct_one_mulVec_self]
      rw [h2, hquad]
      linarith
    have hφ2 : ContDiffAt ℝ 2 φ x₀ := (contDiff_quadraticTestFun _ _ _ _).contDiffAt.of_le le_top
    have hvisc := hu hx₀ hφ2 htouch
    rw [gradient_quadraticTestFun_self _ _ _ hXk,
      ellipticHessianMatrix_quadraticTestFun _ _ _ hXk] at hvisc
    exact hvisc
  have hlim_eps : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_mat : Tendsto (fun k : ℕ ↦ X + (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ))
      atTop (𝓝 X) := by
    have hsmul : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) atTop
        (𝓝 ((0 : ℝ) • (1 : Matrix ι ι ℝ))) :=
      hlim_eps.smul (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ)))
    simpa using (tendsto_const_nhds (x := X)).add hsmul
  have hlim_F : Tendsto (fun k : ℕ ↦
      F x₀ (u x₀) p (X + (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)))
      atTop (𝓝 (F x₀ (u x₀) p X)) :=
    hF_cont.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_mat)))
  exact le_of_tendsto hlim_F (Eventually.of_forall hseq)

theorem ellipticViscositySubsolution_superjetClosure_le
    {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {u : EuclideanSpace ℝ ι → ℝ} (hu : IsEllipticViscositySubsolutionOn Ω F u)
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hjet : (p, X) ∈ ellipticSuperjetClosure Ω u x₀) :
    F x₀ (u x₀) p X ≤ 0 := by
  rcases mem_ellipticSuperjetClosure_iff.mp hjet with
    ⟨_, xSeq, pSeq, XSeq, hx, hj, hxlim, hulim, hplim, hXlim⟩
  have hseq : ∀ n, F (xSeq n) (u (xSeq n)) (pSeq n) (XSeq n) ≤ 0 := fun n ↦
    ellipticViscositySubsolution_superjet_le hF_cont hu (hx n) (hj n)
  have h_tuple : Tendsto (fun n ↦ (xSeq n, u (xSeq n), pSeq n, XSeq n)) atTop
      (𝓝 (x₀, u x₀, p, X)) :=
    hxlim.prodMk_nhds (hulim.prodMk_nhds (hplim.prodMk_nhds hXlim))
  have hlim : Tendsto (fun n ↦ F (xSeq n) (u (xSeq n)) (pSeq n) (XSeq n))
      atTop (𝓝 (F x₀ (u x₀) p X)) :=
    hF_cont.continuousAt.tendsto.comp h_tuple
  exact le_of_tendsto hlim (Eventually.of_forall hseq)

private theorem ellipticViscositySupersolution_subjet_ge
    {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {v : EuclideanSpace ℝ ι → ℝ} (hv : IsEllipticViscositySupersolutionOn Ω F v)
    {y₀ q : EuclideanSpace ℝ ι} {Y : Matrix ι ι ℝ} (hy₀ : y₀ ∈ Ω)
    (hjet : (q, Y) ∈ ellipticSubjet Ω v y₀) :
    0 ≤ F y₀ (v y₀) q Y := by
  classical
  rcases mem_ellipticSubjet_iff.mp hjet with ⟨hY, hbound⟩
  have hseq : ∀ k : ℕ,
      0 ≤ F y₀ (v y₀) q (Y - (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    rcases hbound ((k : ℝ) + 1)⁻¹ hk_pos with ⟨δ, hδ, hle⟩
    set Yk := Y - (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)
    set φ := quadraticTestFun (v y₀) y₀ q Yk
    have hYk : Yk.IsSymm := hY.sub ((Matrix.isSymm_one).smul _)
    have htouch : TouchesFromBelow Ω v φ y₀ := by
      refine ⟨(quadraticTestFun_self _ _ _ _).symm, δ, hδ, fun y hy hnorm ↦ ?_⟩
      have h1 := hle y hy hnorm
      have h2 : φ y = v y₀ + ⟪q, y - y₀⟫_ℝ +
          (1 / 2 : ℝ) * ((y - y₀).ofLp ⬝ᵥ Yk *ᵥ (y - y₀).ofLp) :=
        quadraticTestFun_eq_dotProduct _ _ _ _ _
      have hquad : (y - y₀).ofLp ⬝ᵥ Yk *ᵥ (y - y₀).ofLp =
          (y - y₀).ofLp ⬝ᵥ Y *ᵥ (y - y₀).ofLp -
            (2 * ((k : ℝ) + 1)⁻¹) * ‖y - y₀‖ ^ 2 := by
        simp only [Yk, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, dotProduct_one_mulVec_self]
      rw [h2, hquad]
      linarith
    have hφ2 : ContDiffAt ℝ 2 φ y₀ := (contDiff_quadraticTestFun _ _ _ _).contDiffAt.of_le le_top
    have hvisc := hv hy₀ hφ2 htouch
    rw [gradient_quadraticTestFun_self _ _ _ hYk,
      ellipticHessianMatrix_quadraticTestFun _ _ _ hYk] at hvisc
    exact hvisc
  have hlim_eps : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_mat : Tendsto (fun k : ℕ ↦ Y - (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ))
      atTop (𝓝 Y) := by
    have hsmul : Tendsto (fun k : ℕ ↦ (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) atTop
        (𝓝 ((0 : ℝ) • (1 : Matrix ι ι ℝ))) :=
      hlim_eps.smul (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ)))
    simpa using (tendsto_const_nhds (x := Y)).sub hsmul
  have hlim_F : Tendsto (fun k : ℕ ↦
      F y₀ (v y₀) q (Y - (2 * ((k : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)))
      atTop (𝓝 (F y₀ (v y₀) q Y)) :=
    hF_cont.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_mat)))
  exact ge_of_tendsto hlim_F (Eventually.of_forall hseq)

theorem ellipticViscositySupersolution_subjetClosure_ge
    {Ω : Set (EuclideanSpace ℝ ι)}
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {v : EuclideanSpace ℝ ι → ℝ} (hv : IsEllipticViscositySupersolutionOn Ω F v)
    {y₀ q : EuclideanSpace ℝ ι} {Y : Matrix ι ι ℝ}
    (hjet : (q, Y) ∈ ellipticSubjetClosure Ω v y₀) :
    0 ≤ F y₀ (v y₀) q Y := by
  rcases mem_ellipticSubjetClosure_iff.mp hjet with
    ⟨_, ySeq, qSeq, YSeq, hy, hj, hylim, hvlim, hqlim, hYlim⟩
  have hseq : ∀ n, 0 ≤ F (ySeq n) (v (ySeq n)) (qSeq n) (YSeq n) := fun n ↦
    ellipticViscositySupersolution_subjet_ge hF_cont hv (hy n) (hj n)
  have h_tuple : Tendsto (fun n ↦ (ySeq n, v (ySeq n), qSeq n, YSeq n)) atTop
      (𝓝 (y₀, v y₀, q, Y)) :=
    hylim.prodMk_nhds (hvlim.prodMk_nhds (hqlim.prodMk_nhds hYlim))
  have hlim : Tendsto (fun n ↦ F (ySeq n) (v (ySeq n)) (qSeq n) (YSeq n))
      atTop (𝓝 (F y₀ (v y₀) q Y)) :=
    hF_cont.continuousAt.tendsto.comp h_tuple
  exact ge_of_tendsto hlim (Eventually.of_forall hseq)

/-- Pointwise supremum envelope of a family `𝒮 : Set (X → ℝ)` (Perron's method). -/
def viscosityPerronEnvelope {X : Type*} (𝒮 : Set (X → ℝ)) (x : X) : ℝ :=
  sSup ((fun w : X → ℝ ↦ w x) '' 𝒮)

theorem viscosityPerronEnvelope_apply {X : Type*} (𝒮 : Set (X → ℝ)) (x : X) :
    viscosityPerronEnvelope 𝒮 x = sSup ((fun w : X → ℝ ↦ w x) '' 𝒮) := by
  rw [viscosityPerronEnvelope]

theorem le_viscosityPerronEnvelope {X : Type*} {𝒮 : Set (X → ℝ)} {x : X}
    (hbdd : BddAbove ((fun w : X → ℝ ↦ w x) '' 𝒮)) {w : X → ℝ} (hw : w ∈ 𝒮) :
    w x ≤ viscosityPerronEnvelope 𝒮 x :=
  le_csSup hbdd ⟨w, hw, rfl⟩

theorem viscosityPerronEnvelope_le {X : Type*} {𝒮 : Set (X → ℝ)} (hne : 𝒮.Nonempty)
    {x : X} {c : ℝ} (hc : ∀ w ∈ 𝒮, w x ≤ c) :
    viscosityPerronEnvelope 𝒮 x ≤ c :=
  csSup_le ⟨_, ⟨hne.some, hne.some_mem, rfl⟩⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hc w hw)

theorem isEllipticViscositySubsolutionOn_sSup_of_upperSemicontinuousOn
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {𝒮 : Set (EuclideanSpace ℝ ι → ℝ)} (h𝒮_ne : 𝒮.Nonempty)
    (hbdd : ∀ x ∈ Ω, BddAbove ((fun w : EuclideanSpace ℝ ι → ℝ ↦ w x) '' 𝒮))
    (h𝒮_usc : ∀ w ∈ 𝒮, UpperSemicontinuousOn w Ω)
    (h𝒮_sub : ∀ w ∈ 𝒮, IsEllipticViscositySubsolutionOn Ω F w) :
    IsEllipticViscositySubsolutionOn Ω F (viscosityPerronEnvelope 𝒮) := by
  classical
  intro y₀ hy₀ φ hφ htouch
  set U := viscosityPerronEnvelope 𝒮
  rcases htouch with ⟨heq_touch, δ, hδ, hle_touch⟩
  rcases Metric.isOpen_iff.mp hΩ y₀ hy₀ with ⟨r₁, hr₁, hr₁_sub⟩
  have hφ_ev : ∀ᶠ z in 𝓝 y₀, ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
  rcases Metric.eventually_nhds_iff.mp hφ_ev with ⟨r₂, hr₂, hr₂_cd⟩
  set r := min (r₁ / 2) (min (r₂ / 2) (δ / 2))
  have hr_pos : 0 < r := lt_min (half_pos hr₁) (lt_min (half_pos hr₂) (half_pos hδ))
  have hK_sub_Ω : closedBall y₀ r ⊆ Ω := fun z hz ↦ hr₁_sub (by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_eq_norm]
    exact hz.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁)))
  have hK_sub_cd : ∀ z ∈ closedBall y₀ r, ContDiffAt ℝ 2 φ z := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hr₂_cd (by
      simpa [dist_eq_norm] using
        hz.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
          (half_lt_self hr₂)))
  have hK_sub_δ : ∀ z ∈ closedBall y₀ r, ‖z - y₀‖ < δ := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    exact hz.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
      (half_lt_self hδ))
  have hφ_contK : ContinuousOn φ (closedBall y₀ r) := fun z hz ↦
    (hK_sub_cd z hz).continuousAt.continuousWithinAt
  have h_eps : ∀ η : ℝ, 0 < η →
      F y₀ (U y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀ + (2 * η) • 1) ≤ 0 := by
    intro η hη
    let qη : EuclideanSpace ℝ ι → ℝ :=
      quadraticTestFun 0 y₀ 0 ((2 * η) • (1 : Matrix ι ι ℝ))
    let ψ : EuclideanSpace ℝ ι → ℝ := fun z ↦ φ z + qη z
    have hqη_symm : ((2 * η) • (1 : Matrix ι ι ℝ)).IsSymm := (Matrix.isSymm_one).smul _
    have hqη_val : ∀ z, qη z = η * ‖z - y₀‖ ^ 2 := fun z ↦ by
      change quadraticTestFun 0 y₀ 0 ((2 * η) • (1 : Matrix ι ι ℝ)) z = η * ‖z - y₀‖ ^ 2
      rw [quadraticTestFun_eq_dotProduct]
      simp only [inner_zero_left, zero_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_one_mulVec_self]
      ring
    have hqη_cd : ContDiff ℝ ⊤ qη := contDiff_quadraticTestFun _ _ _ _
    have hψ_contK : ContinuousOn ψ (closedBall y₀ r) :=
      hφ_contK.add hqη_cd.continuous.continuousOn
    have hS_ne_y0 : ((fun w : EuclideanSpace ℝ ι → ℝ ↦ w y₀) '' 𝒮).Nonempty :=
      ⟨h𝒮_ne.some y₀, h𝒮_ne.some, h𝒮_ne.some_mem, rfl⟩
    have hchoose : ∀ k : ℕ, ∃ w ∈ 𝒮, U y₀ - ((k : ℝ) + 1)⁻¹ < w y₀ := fun k ↦ by
      have hk : U y₀ - ((k : ℝ) + 1)⁻¹ < sSup ((fun w : EuclideanSpace ℝ ι → ℝ ↦ w y₀) '' 𝒮) :=
        sub_lt_self _ (by positivity)
      rcases exists_lt_of_lt_csSup hS_ne_y0 hk with ⟨val, ⟨w, hw, rfl⟩, hlt⟩
      exact ⟨w, hw, hlt⟩
    choose wSeq hwSeq hw_gt using hchoose
    have hmax_pt : ∀ k : ℕ, ∃ y ∈ closedBall y₀ r,
        IsMaxOn (fun z ↦ wSeq k z - ψ z) (closedBall y₀ r) y := fun k ↦ by
      have husc : UpperSemicontinuousOn (fun z ↦ wSeq k z - ψ z) (closedBall y₀ r) :=
        ((h𝒮_usc (wSeq k) (hwSeq k)).mono hK_sub_Ω).add
          (hψ_contK.neg.upperSemicontinuousOn)
      exact husc.exists_isMaxOn ⟨y₀, mem_closedBall_self hr_pos.le⟩ (isCompact_closedBall y₀ r)
    choose ySeq hySeqK hySeq_max using hmax_pt
    have h_dist_sq : ∀ k : ℕ, η * ‖ySeq k - y₀‖ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := by
      intro k
      have hmax0 : wSeq k y₀ - ψ y₀ ≤ wSeq k (ySeq k) - ψ (ySeq k) :=
        hySeq_max k (mem_closedBall_self hr_pos.le)
      have hy0_eq : ψ y₀ = U y₀ := by simp [ψ, hqη_val, heq_touch]
      have hwk_le : wSeq k (ySeq k) ≤ φ (ySeq k) :=
        (le_viscosityPerronEnvelope (hbdd (ySeq k) (hK_sub_Ω (hySeqK k))) (hwSeq k)).trans
          (hle_touch (hK_sub_Ω (hySeqK k)) (hK_sub_δ (ySeq k) (hySeqK k)))
      have hsub_le : wSeq k (ySeq k) - ψ (ySeq k) ≤ -η * ‖ySeq k - y₀‖ ^ 2 := by
        simp only [ψ, hqη_val]
        linarith
      have h0_gt : -((k : ℝ) + 1)⁻¹ < wSeq k y₀ - ψ y₀ := by
        rw [hy0_eq]
        linarith [hw_gt k]
      linarith
    have hySeq_lim : Tendsto ySeq atTop (𝓝 y₀) := by
      have h_upper : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ / η) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const η
      have hsq_lim : Tendsto (fun k : ℕ ↦ ‖ySeq k - y₀‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ sq_nonneg _) (fun k ↦ (le_div_iff₀' hη).mpr (h_dist_sq k)) h_upper
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm_lim : Tendsto (fun k : ℕ ↦ √(‖ySeq k - y₀‖ ^ 2)) atTop (𝓝 √0) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
      simpa [Real.sqrt_sq (norm_nonneg _)] using hnorm_lim
    have hySeq_ball : ∀ᶠ k in atTop, ySeq k ∈ ball y₀ r :=
      hySeq_lim.eventually (Metric.ball_mem_nhds y₀ hr_pos)
    have hw_val_lim : Tendsto (fun k : ℕ ↦ wSeq k (ySeq k)) atTop (𝓝 (U y₀)) := by
      have h_lo : ∀ k : ℕ, φ (ySeq k) - ((k : ℝ) + 1)⁻¹ ≤ wSeq k (ySeq k) := fun k ↦ by
        have hmax0 : wSeq k y₀ - ψ y₀ ≤ wSeq k (ySeq k) - ψ (ySeq k) :=
          hySeq_max k (mem_closedBall_self hr_pos.le)
        have hy0_eq : ψ y₀ = U y₀ := by simp [ψ, hqη_val, heq_touch]
        have h0_gt : -((k : ℝ) + 1)⁻¹ < wSeq k y₀ - ψ y₀ := by
          rw [hy0_eq]
          linarith [hw_gt k]
        have hq_nn : 0 ≤ qη (ySeq k) := by rw [hqη_val]; positivity
        simp only [ψ] at hmax0
        linarith
      have h_hi : ∀ k : ℕ, wSeq k (ySeq k) ≤ φ (ySeq k) := fun k ↦
        (le_viscosityPerronEnvelope (hbdd (ySeq k) (hK_sub_Ω (hySeqK k))) (hwSeq k)).trans
          (hle_touch (hK_sub_Ω (hySeqK k)) (hK_sub_δ (ySeq k) (hySeqK k)))
      have hφ_lim : Tendsto (fun k : ℕ ↦ φ (ySeq k)) atTop (𝓝 (U y₀)) := by
        rw [heq_touch]
        exact hφ.continuousAt.tendsto.comp hySeq_lim
      have h_lo_lim : Tendsto (fun k : ℕ ↦ φ (ySeq k) - ((k : ℝ) + 1)⁻¹) atTop (𝓝 (U y₀)) := by
        simpa using hφ_lim.sub tendsto_one_div_add_atTop_nhds_zero_nat
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lo_lim hφ_lim h_lo h_hi
    have hgrad_lim : Tendsto (fun k : ℕ ↦ ∇ ψ (ySeq k)) atTop (𝓝 (∇ φ y₀)) := by
      have hf_lim : Tendsto (fun k : ℕ ↦ fderiv ℝ ψ (ySeq k)) atTop (𝓝 (fderiv ℝ ψ y₀)) := by
        have hψ_cd : ContDiffAt ℝ 2 ψ y₀ := hφ.add (hqη_cd.contDiffAt.of_le le_top)
        exact (hψ_cd.continuousAt_fderiv (by simp)).tendsto.comp hySeq_lim
      have hgrad_ψ : Tendsto (fun k : ℕ ↦ ∇ ψ (ySeq k)) atTop (𝓝 (∇ ψ y₀)) := by
        have htoDual : Continuous (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous
        exact htoDual.continuousAt.tendsto.comp hf_lim
      have hψ_y0 : ∇ ψ y₀ = ∇ φ y₀ := by
        have hq_grad : ∇ qη y₀ = 0 := gradient_quadraticTestFun_self _ _ _ hqη_symm
        have hφ1 : DifferentiableAt ℝ φ y₀ := hφ.differentiableAt (by simp)
        have hq1 : DifferentiableAt ℝ qη y₀ := hqη_cd.contDiffAt.differentiableAt (by simp)
        have hf_add : fderiv ℝ ψ y₀ = fderiv ℝ φ y₀ + fderiv ℝ qη y₀ := fderiv_add hφ1 hq1
        calc
          ∇ ψ y₀ = ∇ φ y₀ + ∇ qη y₀ := by
            simp [gradient, hf_add, map_add]
          _ = ∇ φ y₀ := by simp [hq_grad]
      rwa [hψ_y0] at hgrad_ψ
    have hhess_lim : Tendsto (fun k : ℕ ↦ ellipticHessianMatrix ψ (ySeq k)) atTop
        (𝓝 (ellipticHessianMatrix φ y₀ + (2 * η) • 1)) := by
      have hψ_cd : ContDiffAt ℝ 2 ψ y₀ := hφ.add (hqη_cd.contDiffAt.of_le le_top)
      have hf2_lim : Tendsto (fun k : ℕ ↦ fderiv ℝ (fderiv ℝ ψ) (ySeq k))
          atTop (𝓝 (fderiv ℝ (fderiv ℝ ψ) y₀)) :=
        (hψ_cd.continuousAt_fderiv_fderiv le_rfl).tendsto.comp hySeq_lim
      have hmat_cont : Continuous (fun L :
          EuclideanSpace ℝ ι →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] ℝ) ↦
            Matrix.of fun i j ↦ L (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) :=
        continuous_matrix fun i j ↦
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ)
              (EuclideanSpace.single i 1))).continuous
      have hmat_lim : Tendsto (fun k : ℕ ↦ ellipticHessianMatrix ψ (ySeq k)) atTop
          (𝓝 (ellipticHessianMatrix ψ y₀)) := by
        have hcomp := hmat_cont.continuousAt.tendsto.comp hf2_lim
        have heq_mat : ∀ z, ellipticHessianMatrix ψ z = Matrix.of fun i j ↦
            fderiv ℝ (fderiv ℝ ψ) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          intro z
          ext i j
          rw [ellipticHessianMatrix_apply, Matrix.of_apply]
        simpa [Function.comp_def, heq_mat] using hcomp
      have hψ_hess : ellipticHessianMatrix ψ y₀ =
          ellipticHessianMatrix φ y₀ + (2 * η) • 1 := by
        rw [show ψ = φ + qη from rfl,
          ellipticHessianMatrix_add hφ (hqη_cd.contDiffAt.of_le le_top),
          ellipticHessianMatrix_quadraticTestFun _ _ _ hqη_symm]
      rwa [hψ_hess] at hmat_lim
    have h_ineq : ∀ᶠ k in atTop,
        F (ySeq k) (wSeq k (ySeq k)) (∇ ψ (ySeq k)) (ellipticHessianMatrix ψ (ySeq k)) ≤ 0 := by
      filter_upwards [hySeq_ball] with k hball
      have hloc : IsLocalMax (fun z ↦ wSeq k z - ψ z) (ySeq k) :=
        (hySeq_max k).isLocalMax
          (Filter.mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)
      have hloc_c : IsLocalMax (fun z ↦ wSeq k z - (ψ z + (wSeq k (ySeq k) - ψ (ySeq k))))
          (ySeq k) := by
        rw [IsLocalMax, IsMaxFilter] at hloc ⊢
        filter_upwards [hloc] with z hz
        linarith
      have htouch_k : TouchesFromAbove Ω (wSeq k)
          (fun z ↦ ψ z + (wSeq k (ySeq k) - ψ (ySeq k))) (ySeq k) :=
        TouchesFromAbove.of_isLocalMax_sub (by ring) hloc_c
      have hψ_cd_k : ContDiffAt ℝ 2 (fun z ↦ ψ z + (wSeq k (ySeq k) - ψ (ySeq k))) (ySeq k) :=
        ((hK_sub_cd (ySeq k) (hySeqK k)).add (hqη_cd.contDiffAt.of_le le_top)).add contDiffAt_const
      have hvisc := h𝒮_sub (wSeq k) (hwSeq k) (hK_sub_Ω (hySeqK k)) hψ_cd_k htouch_k
      have hgrad_eq : ∇ (fun z ↦ ψ z + (wSeq k (ySeq k) - ψ (ySeq k))) (ySeq k) = ∇ ψ (ySeq k) := by
        simp [gradient, fderiv_add_const]
      rw [hgrad_eq, ellipticHessianMatrix_add_const] at hvisc
      exact hvisc
    have hF_lim : Tendsto (fun k : ℕ ↦
        F (ySeq k) (wSeq k (ySeq k)) (∇ ψ (ySeq k)) (ellipticHessianMatrix ψ (ySeq k)))
        atTop (𝓝 (F y₀ (U y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀ + (2 * η) • 1))) :=
      hF_cont.continuousAt.tendsto.comp
        (hySeq_lim.prodMk_nhds (hw_val_lim.prodMk_nhds (hgrad_lim.prodMk_nhds hhess_lim)))
    exact le_of_tendsto hF_lim h_ineq
  have hlim_eps : Tendsto (fun m : ℕ ↦ (2 * ((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_mat : Tendsto (fun m : ℕ ↦
      ellipticHessianMatrix φ y₀ + (2 * ((m : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ))
      atTop (𝓝 (ellipticHessianMatrix φ y₀)) := by
    have hsmul : Tendsto (fun m : ℕ ↦ (2 * ((m : ℝ) + 1)⁻¹) • (1 : Matrix ι ι ℝ)) atTop
        (𝓝 ((0 : ℝ) • (1 : Matrix ι ι ℝ))) :=
      hlim_eps.smul (tendsto_const_nhds (x := (1 : Matrix ι ι ℝ)))
    simpa using (tendsto_const_nhds (x := ellipticHessianMatrix φ y₀)).add hsmul
  have hlim_F : Tendsto (fun m : ℕ ↦
      F y₀ (U y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀ + (2 * ((m : ℝ) + 1)⁻¹) • 1))
      atTop (𝓝 (F y₀ (U y₀) (∇ φ y₀) (ellipticHessianMatrix φ y₀))) :=
    hF_cont.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hlim_mat)))
  exact le_of_tendsto hlim_F (Eventually.of_forall fun m ↦ h_eps _ (by positivity))

theorem isEllipticViscositySubsolutionOn_sSup
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω)
    {F : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ → ℝ}
    (hF_cont : Continuous fun q :
      EuclideanSpace ℝ ι × ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ ↦ F q.1 q.2.1 q.2.2.1 q.2.2.2)
    {𝒮 : Set (EuclideanSpace ℝ ι → ℝ)} (h𝒮_ne : 𝒮.Nonempty)
    (hbdd : ∀ x ∈ Ω, BddAbove ((fun w : EuclideanSpace ℝ ι → ℝ ↦ w x) '' 𝒮))
    (h𝒮_cont : ∀ w ∈ 𝒮, ContinuousOn w Ω)
    (h𝒮_sub : ∀ w ∈ 𝒮, IsEllipticViscositySubsolutionOn Ω F w) :
    IsEllipticViscositySubsolutionOn Ω F (viscosityPerronEnvelope 𝒮) :=
  isEllipticViscositySubsolutionOn_sSup_of_upperSemicontinuousOn hΩ hF_cont h𝒮_ne hbdd
    (fun w hw ↦ (h𝒮_cont w hw).upperSemicontinuousOn) h𝒮_sub

end JetClosureAndPerron

end

end

private example :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) →
        Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun _ r _ X ↦ r - X.trace
    IsProperEllipticOpOn Set.univ 1 F ∧
    IsEllipticViscositySolutionOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) F (fun _ ↦ 0) ∧
    (0, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      ellipticSuperjetClosure (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ 0) 0 := by
  intro F
  refine ⟨⟨zero_le_one, fun x _ r s _hrs p M ↦ by simp [F],
      fun x _ r p M N _hM _hN hMN ↦ ?_⟩, ?_, ?_⟩
  · have htr : 0 ≤ (N - M).trace := (Matrix.le_iff.mp hMN).trace_nonneg
    simp only [Matrix.trace_sub, sub_nonneg] at htr
    simp only [F]
    linarith
  · rw [isEllipticViscositySolutionOn_iff_classical isOpen_univ]
    · intro y _
      simp [F]
    · intro x _ r p M N _ _ hMN
      have htr : 0 ≤ (N - M).trace := (Matrix.le_iff.mp hMN).trace_nonneg
      simp only [Matrix.trace_sub, sub_nonneg] at htr
      simp only [F]
      linarith
    · intro _ _
      exact contDiff_const.contDiffAt
  · refine mem_ellipticSuperjetClosure_of_mem (mem_univ 0) ?_
    rw [mem_ellipticSuperjet_iff]
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ⟨1, one_pos, fun x _ _ ↦ ?_⟩⟩
    simp only [inner_zero_left, add_zero, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    positivity

end PaperLib.PDE
