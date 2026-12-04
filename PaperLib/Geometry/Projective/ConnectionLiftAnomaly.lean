/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Projective.HillCurve

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multidimensional Affine-Connection Miura Lift Anomaly and Covariant Gelfand–Fuchs Cocycle

Extends the one-dimensional affine-connection Miura correspondence of
`PaperLib.Geometry.Projective.HillCurve` to higher dimensions and to circle Lie algebra
cohomology:

1. **Yano's affine-connection Lie-derivative identity**: for any smooth torsion-free coordinate
   connection `Γ` on `ℝ^n` and smooth vector field `ξ`, the coordinate Lie derivative
   `connectionLieDeriv ξ Γ` equals the difference between the second covariant derivative
   `covariantHessianVec Γ ξ` and the Riemann curvature contraction `ξ^ρ R^μ_{νλρ}`
   (`connectionLieDeriv_eq_covariantHessianVec_sub_riemann`).
2. **Multidimensional quadratic connection lift anomaly and $n \ge 2$ obstruction theorem**:
   computes the exact second-order coordinate anomaly `rankTwoConnectionAnomaly` of the general
   six-parameter rank-two quadratic connection functional `rankTwoConnectionLift a b c d e f Γ`
   relative to the centrally extended rank-two Lie derivative of central charge `q = a + b + c`
   (`rankTwoConnectionLiftVar_eq_extendedLieDeriv_add_anomaly`), proves that in dimension `1` the
   anomaly vanishes universally if and only if `a + b + c + 2 (d + e + f) = 0`, and proves the
   complete multidimensional obstruction theorem (`rankTwoConnectionAnomaly_eq_zero_iff_of_two_le`):
   for `n ≥ 2`, universal vanishing holds if and only if `d = a ∧ e = -a ∧ f = 0 ∧ b + c = -a`,
   which forces `a + b + c = 0` and `d + e + f = 0`.
3. **Courant's covariant Gelfand–Fuchs cocycle**: proves that for any smooth circle connection
   `Γ ∈ SmoothCircleVect`, the skew-symmetrized third-order covariant operator
   `(∂ - Γ) ∂ (∂ + Γ)` defines a 2-cocycle `covariantGelfandFuchsCocycle Γ` cohomologous to
   `LieAlgebra.Virasoro.gelfandFuchsCocycle` via `ProjectiveGeometry.connectionMiura Γ`, coinciding
   with the centrally extended Virasoro Kirillov form at `(connectionMiura Γ, 1)`.

## Main declarations

* `ProjectiveGeometry.coordPartial`, `ProjectiveGeometry.riemannCoord`,
  `ProjectiveGeometry.ricciCoord`, `ProjectiveGeometry.covariantDerivVec`,
  `ProjectiveGeometry.covariantHessianVec`, `ProjectiveGeometry.connectionLieDeriv`,
  `ProjectiveGeometry.connectionLieDeriv_eq_covariantHessianVec_sub_riemann`.
* `ProjectiveGeometry.rankTwoConnectionLift`, `ProjectiveGeometry.rankTwoConnectionLiftVar`,
  `ProjectiveGeometry.rankTwoExtendedLieDeriv`, `ProjectiveGeometry.rankTwoConnectionAnomaly`,
  `ProjectiveGeometry.rankTwoConnectionLiftVar_eq_extendedLieDeriv_add_anomaly`,
  `ProjectiveGeometry.rankTwoConnectionAnomaly_dim_one_eq_zero_iff`,
  `ProjectiveGeometry.rankTwoConnectionAnomaly_eq_zero_iff_of_two_le`.
* `ProjectiveGeometry.covariantCircleOp`, `ProjectiveGeometry.covariantGelfandFuchsCocycle`,
  `ProjectiveGeometry.connectionMiuraVect`,
  `ProjectiveGeometry.covariantGelfandFuchsCocycle_eq_add_miura_pairing`,
  `ProjectiveGeometry.covariantGelfandFuchsCocycle_eq_kirillov`,
  `ProjectiveGeometry.covariantGelfandFuchsCocycle_jacobi`.
-/

public section

open Function MeasureTheory
open scoped ContDiff BigOperators Matrix Topology

namespace ProjectiveGeometry

/-! ### 1. Coordinate Partial Derivative Calculus on `ℝ^n` -/

/-- Coordinate partial derivative `(∂_μ f)(x)` along coordinate `μ : Fin n`. -/
noncomputable def coordPartial {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  deriv (fun s ↦ f (Function.update x μ s)) (x μ)

@[simp, grind =]
theorem coordPartial_apply {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordPartial μ f x = deriv (fun s ↦ f (Function.update x μ s)) (x μ) := by rfl

private lemma hasDerivAt_update_coord {n : ℕ} (x : Fin n → ℝ) (μ : Fin n) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ Function.update x μ s) (Pi.single μ 1) s₀ := by
  rw [hasDerivAt_pi]; intro k
  by_cases hk : k = μ
  · subst hk
    have hfun : (fun s ↦ Function.update x k s k) = id := by ext s; simp
    rw [hfun, Pi.single_eq_same]; exact hasDerivAt_id s₀
  · have hfun : (fun s ↦ Function.update x μ s k) = fun _ ↦ x k := by ext s; simp [hk]
    rw [hfun, Pi.single_eq_of_ne hk]; exact hasDerivAt_const s₀ (x k)

private lemma coordPartial_eq_fderiv_single {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    coordPartial μ f x = fderiv ℝ f x (Pi.single μ 1) := by
  rw [coordPartial_apply]
  have hx : Function.update x μ (x μ) = x := Function.update_eq_self μ x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ)) := by
    rw [hx]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x μ) (hasDerivAt_update_coord x μ (x μ))).deriv

private lemma hasDerivAt_update_coordPartial {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s ↦ f (Function.update x μ s)) (coordPartial μ f x) (x μ) := by
  have hx : Function.update x μ (x μ) = x := Function.update_eq_self μ x
  rw [coordPartial_apply]
  exact ((hx.symm ▸ hf : DifferentiableAt ℝ f _).hasFDerivAt.comp_hasDerivAt (x μ)
    (hasDerivAt_update_coord x μ (x μ))).differentiableAt.hasDerivAt

private lemma contDiff_coordPartial {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (coordPartial μ f) := by
  have hfun : coordPartial μ f =
      fun x ↦ (ContinuousLinearMap.apply ℝ ℝ
        (Pi.single (M := fun _ : Fin n ↦ ℝ) μ (1 : ℝ))) (fderiv ℝ f x) :=
    funext fun x ↦ coordPartial_eq_fderiv_single μ (hf.differentiable (by simp) x)
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ
    (Pi.single (M := fun _ : Fin n ↦ ℝ) μ (1 : ℝ))).contDiff.comp
      (hf.fderiv_right (m := ∞) (by simp))

private lemma coordPartial_comm {n : ℕ} (μ ν : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : Fin n → ℝ) :
    coordPartial μ (coordPartial ν f) x = coordPartial ν (coordPartial μ f) x := by
  have hf_fd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  have hdf_x : DifferentiableAt ℝ (fderiv ℝ f) x := hf_fd.differentiable (by simp) x
  have heval (a b : Fin n) : coordPartial a (coordPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    have hp_eq : coordPartial b f = fun y ↦ (ContinuousLinearMap.apply ℝ ℝ
        (Pi.single (M := fun _ : Fin n ↦ ℝ) b (1 : ℝ))) (fderiv ℝ f y) :=
      funext fun y ↦ coordPartial_eq_fderiv_single b (hf.differentiable (by simp) y)
    have hfd : HasFDerivAt (coordPartial b f)
        ((ContinuousLinearMap.apply ℝ ℝ
          (Pi.single (M := fun _ : Fin n ↦ ℝ) b (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ f) x)) x := by
      rw [hp_eq]
      exact ((ContinuousLinearMap.apply ℝ ℝ
        (Pi.single (M := fun _ : Fin n ↦ ℝ) b (1 : ℝ))).hasFDerivAt
          (x := fderiv ℝ f x)).comp x hdf_x.hasFDerivAt
    rw [coordPartial_eq_fderiv_single a hfd.differentiableAt, hfd.fderiv]; rfl
  rw [heval μ ν, heval ν μ]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (Pi.single μ 1) (Pi.single ν 1)

private lemma coordPartial_add {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial μ (fun y ↦ f y + g y) x = coordPartial μ f x + coordPartial μ g x := by
  rw [coordPartial_apply]
  exact ((hasDerivAt_update_coordPartial μ hf).fun_add
    (hasDerivAt_update_coordPartial μ hg)).deriv

private lemma coordPartial_sub {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial μ (fun y ↦ f y - g y) x = coordPartial μ f x - coordPartial μ g x := by
  rw [coordPartial_apply]
  exact ((hasDerivAt_update_coordPartial μ hf).fun_sub
    (hasDerivAt_update_coordPartial μ hg)).deriv

private lemma coordPartial_const_mul {n : ℕ} (μ : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : DifferentiableAt ℝ f x) :
    coordPartial μ (fun y ↦ c * f y) x = c * coordPartial μ f x := by
  rw [coordPartial_apply]; exact ((hasDerivAt_update_coordPartial μ hf).const_mul c).deriv

private lemma coordPartial_mul {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartial μ (fun y ↦ f y * g y) x =
      coordPartial μ f x * g x + f x * coordPartial μ g x := by
  rw [coordPartial_apply]
  have hx : Function.update x μ (x μ) = x := Function.update_eq_self μ x
  simpa only [hx] using
    ((hasDerivAt_update_coordPartial μ hf).fun_mul (hasDerivAt_update_coordPartial μ hg)).deriv

private lemma coordPartial_sum {n : ℕ} {ι : Type*} (μ : Fin n) (s : Finset ι)
    {F : ι → (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    coordPartial μ (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, coordPartial μ (F i) x := by
  rw [coordPartial_apply]
  exact (HasDerivAt.fun_sum (u := s) (A := fun i s' ↦ F i (Function.update x μ s'))
    fun i hi ↦ hasDerivAt_update_coordPartial μ (hF i hi)).deriv

private lemma diffAt_sum {n : ℕ} {ι : Type*} (s : Finset ι) {F : ι → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun y ↦ ∑ i ∈ insert a s, F i y) = fun y ↦ F a y + ∑ i ∈ s, F i y :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hF a (Finset.mem_insert_self a s)).fun_add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-! ### 2. Yano's Connection Lie-Derivative Curvature Identity -/

/-- Coordinate Riemann curvature tensor
`R^μ_{ν α β} = ∂_α Γ^μ_{β ν} - ∂_β Γ^μ_{α ν} + ∑_σ (Γ^μ_{α σ} Γ^σ_{β ν} - Γ^μ_{β σ} Γ^σ_{α ν})`. -/
noncomputable def riemannCoord {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ ν α β : Fin n) : ℝ :=
  coordPartial α (fun y ↦ Γ y μ β ν) x - coordPartial β (fun y ↦ Γ y μ α ν) x +
    ∑ sig : Fin n, (Γ x μ α sig * Γ x sig β ν - Γ x μ β sig * Γ x sig α ν)

theorem riemannCoord_def {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (μ ν α β : Fin n) :
    riemannCoord Γ x μ ν α β =
      coordPartial α (fun y ↦ Γ y μ β ν) x - coordPartial β (fun y ↦ Γ y μ α ν) x +
        ∑ sig : Fin n, (Γ x μ α sig * Γ x sig β ν - Γ x μ β sig * Γ x sig α ν) := by rfl

/-- Coordinate Ricci tensor `Ric_{α β} = ∑_ρ R^ρ_{α ρ β}`. -/
noncomputable def ricciCoord {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (α β : Fin n) : ℝ :=
  ∑ rho : Fin n, riemannCoord Γ x rho α rho β

theorem ricciCoord_def {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (α β : Fin n) :
    ricciCoord Γ x α β = ∑ rho : Fin n, riemannCoord Γ x rho α rho β := by rfl

/-- First covariant derivative `(∇_ν ξ)^μ = ∂_ν ξ^μ + ∑_ρ Γ^μ_{ν ρ} ξ^ρ` of a vector field. -/
noncomputable def covariantDerivVec {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (ν μ : Fin n) : ℝ :=
  coordPartial ν (fun y ↦ ξ y μ) x + ∑ rho : Fin n, Γ x μ ν rho * ξ x rho

theorem covariantDerivVec_def {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (ν μ : Fin n) :
    covariantDerivVec Γ ξ x ν μ =
      coordPartial ν (fun y ↦ ξ y μ) x + ∑ rho : Fin n, Γ x μ ν rho * ξ x rho := by rfl

/-- Second covariant derivative `(∇_λ ∇_ν ξ)^μ` of a vector field with respect to `Γ`. -/
noncomputable def covariantHessianVec {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (lam ν μ : Fin n) : ℝ :=
  coordPartial lam (fun y ↦ covariantDerivVec Γ ξ y ν μ) x +
    ∑ sig : Fin n, (Γ x μ lam sig * covariantDerivVec Γ ξ x ν sig -
      Γ x sig lam ν * covariantDerivVec Γ ξ x sig μ)

theorem covariantHessianVec_def {n : ℕ} (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (lam ν μ : Fin n) :
    covariantHessianVec Γ ξ x lam ν μ =
      coordPartial lam (fun y ↦ covariantDerivVec Γ ξ y ν μ) x +
        ∑ sig : Fin n, (Γ x μ lam sig * covariantDerivVec Γ ξ x ν sig -
          Γ x sig lam ν * covariantDerivVec Γ ξ x sig μ) := by rfl

/-- Coordinate Lie derivative `(L_ξ Γ)^μ_{ν λ}` of an affine connection along `ξ`:
`∂_ν ∂_λ ξ^μ + ∑_ρ (ξ^ρ ∂_ρ Γ^μ_{ν λ} - (∂_ρ ξ^μ) Γ^ρ_{ν λ} + (∂_ν ξ^ρ) Γ^μ_{ρ λ} +
(∂_λ ξ^ρ) Γ^μ_{ν ρ})`. -/
noncomputable def connectionLieDeriv {n : ℕ} (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν lam : Fin n) : ℝ :=
  coordPartial ν (coordPartial lam (fun y ↦ ξ y μ)) x +
    ∑ rho : Fin n, (ξ x rho * coordPartial rho (fun y ↦ Γ y μ ν lam) x -
      coordPartial rho (fun y ↦ ξ y μ) x * Γ x rho ν lam +
      coordPartial ν (fun y ↦ ξ y rho) x * Γ x μ rho lam +
      coordPartial lam (fun y ↦ ξ y rho) x * Γ x μ ν rho)

theorem connectionLieDeriv_def {n : ℕ} (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν lam : Fin n) :
    connectionLieDeriv ξ Γ x μ ν lam =
      coordPartial ν (coordPartial lam (fun y ↦ ξ y μ)) x +
        ∑ rho : Fin n, (ξ x rho * coordPartial rho (fun y ↦ Γ y μ ν lam) x -
          coordPartial rho (fun y ↦ ξ y μ) x * Γ x rho ν lam +
          coordPartial ν (fun y ↦ ξ y rho) x * Γ x μ rho lam +
          coordPartial lam (fun y ↦ ξ y rho) x * Γ x μ ν rho) := by rfl

/-- **Yano's affine-connection Lie-derivative identity**: for any smooth torsion-free connection
`Γ` (`Γ^μ_{α β} = Γ^μ_{β α}`) and smooth vector field `ξ`,
`(L_ξ Γ)^μ_{ν λ} = (∇_λ ∇_ν ξ)^μ - ∑_ρ ξ^ρ R^μ_{ν λ ρ}`. -/
theorem connectionLieDeriv_eq_covariantHessianVec_sub_riemann {n : ℕ}
    {Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΓ : ∀ μ α β : Fin n, ContDiff ℝ ∞ (fun y ↦ Γ y μ α β))
    (hsym : ∀ (y : Fin n → ℝ) (μ α β : Fin n), Γ y μ α β = Γ y μ β α)
    (hξ : ∀ k : Fin n, ContDiff ℝ ∞ (fun y ↦ ξ y k))
    (x : Fin n → ℝ) (μ ν lam : Fin n) :
    connectionLieDeriv ξ Γ x μ ν lam =
      covariantHessianVec Γ ξ x lam ν μ -
        ∑ rho : Fin n, ξ x rho * riemannCoord Γ x μ ν lam rho := by
  have hd_cov : coordPartial lam (fun y ↦ covariantDerivVec Γ ξ y ν μ) x =
      coordPartial ν (coordPartial lam (fun y ↦ ξ y μ)) x +
        ∑ rho : Fin n, (coordPartial lam (fun y ↦ Γ y μ ν rho) x * ξ x rho +
          Γ x μ ν rho * coordPartial lam (fun y ↦ ξ y rho) x) := by
    have hfn : (fun y ↦ covariantDerivVec Γ ξ y ν μ) =
        fun y ↦ coordPartial ν (fun z ↦ ξ z μ) y + ∑ rho : Fin n, Γ y μ ν rho * ξ y rho :=
      funext fun y ↦ covariantDerivVec_def Γ ξ y ν μ
    rw [hfn, coordPartial_add lam
      ((contDiff_coordPartial ν (hξ μ)).differentiable (by simp) x)
      (diffAt_sum Finset.univ fun rho _ ↦
        ((hΓ μ ν rho).differentiable (by simp) x).fun_mul ((hξ rho).differentiable (by simp) x)),
      coordPartial_comm lam ν (hξ μ) x,
      coordPartial_sum lam Finset.univ fun rho _ ↦
        ((hΓ μ ν rho).differentiable (by simp) x).fun_mul ((hξ rho).differentiable (by simp) x)]
    congr 1
    exact Finset.sum_congr rfl fun rho _ ↦
      coordPartial_mul lam ((hΓ μ ν rho).differentiable (by simp) x)
        ((hξ rho).differentiable (by simp) x)
  rw [covariantHessianVec_def, hd_cov, connectionLieDeriv_def]
  simp_rw [covariantDerivVec_def, riemannCoord_def]
  have hsym1 : ∀ rho : Fin n,
      coordPartial lam (fun y ↦ Γ y μ rho ν) x = coordPartial lam (fun y ↦ Γ y μ ν rho) x :=
    fun rho ↦ by rw [show (fun y ↦ Γ y μ rho ν) = fun y ↦ Γ y μ ν rho from
      funext fun y ↦ hsym y μ rho ν]
  have hsym2 : ∀ rho : Fin n,
      coordPartial rho (fun y ↦ Γ y μ lam ν) x = coordPartial rho (fun y ↦ Γ y μ ν lam) x :=
    fun rho ↦ by rw [show (fun y ↦ Γ y μ lam ν) = fun y ↦ Γ y μ ν lam from
      funext fun y ↦ hsym y μ lam ν]
  simp_rw [hsym1, hsym2]
  have hquad :
      (∑ sig : Fin n, (Γ x μ lam sig * (coordPartial ν (fun y ↦ ξ y sig) x +
          ∑ rho : Fin n, Γ x sig ν rho * ξ x rho) -
        Γ x sig lam ν * (coordPartial sig (fun y ↦ ξ y μ) x +
          ∑ rho : Fin n, Γ x μ sig rho * ξ x rho))) =
      (∑ rho : Fin n, (Γ x μ rho lam * coordPartial ν (fun y ↦ ξ y rho) x -
          Γ x rho ν lam * coordPartial rho (fun y ↦ ξ y μ) x)) +
      (∑ rho : Fin n, ξ x rho *
        ∑ sig : Fin n, (Γ x μ lam sig * Γ x sig rho ν - Γ x μ rho sig * Γ x sig lam ν)) := by
    have hsA : (∑ sig : Fin n, Γ x μ lam sig * ∑ rho : Fin n, Γ x sig ν rho * ξ x rho) =
        ∑ rho : Fin n, ∑ sig : Fin n, ξ x rho * (Γ x μ lam sig * Γ x sig rho ν) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun sig _ ↦ ?_
      rw [hsym x sig ν rho]; ring
    have hsB : (∑ sig : Fin n, Γ x sig lam ν * ∑ rho : Fin n, Γ x μ sig rho * ξ x rho) =
        ∑ rho : Fin n, ∑ sig : Fin n, ξ x rho * (Γ x μ rho sig * Γ x sig lam ν) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun sig _ ↦ ?_
      rw [hsym x μ sig rho]; ring
    simp only [mul_add, mul_sub, sub_add_eq_sub_sub,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hsA, hsB]
    simp only [Finset.mul_sum]
    have hlin1 : (∑ sig : Fin n, Γ x μ lam sig * coordPartial ν (fun y ↦ ξ y sig) x) =
        ∑ rho : Fin n, Γ x μ rho lam * coordPartial ν (fun y ↦ ξ y rho) x :=
      Finset.sum_congr rfl fun rho _ ↦ by rw [hsym x μ lam rho]
    have hlin2 : (∑ sig : Fin n, Γ x sig lam ν * coordPartial sig (fun y ↦ ξ y μ) x) =
        ∑ rho : Fin n, Γ x rho ν lam * coordPartial rho (fun y ↦ ξ y μ) x :=
      Finset.sum_congr rfl fun rho _ ↦ by rw [hsym x rho lam ν]
    rw [hlin1, hlin2]
    ring
  rw [hquad]
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hc1 : (∑ rho : Fin n, coordPartial lam (fun y ↦ Γ y μ ν rho) x * ξ x rho) =
      ∑ rho : Fin n, ξ x rho * coordPartial lam (fun y ↦ Γ y μ ν rho) x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc2 : (∑ rho : Fin n, Γ x μ ν rho * coordPartial lam (fun y ↦ ξ y rho) x) =
      ∑ rho : Fin n, coordPartial lam (fun y ↦ ξ y rho) x * Γ x μ ν rho :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc3 : (∑ rho : Fin n, Γ x μ rho lam * coordPartial ν (fun y ↦ ξ y rho) x) =
      ∑ rho : Fin n, coordPartial ν (fun y ↦ ξ y rho) x * Γ x μ rho lam :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hc4 : (∑ rho : Fin n, Γ x rho ν lam * coordPartial rho (fun y ↦ ξ y μ) x) =
      ∑ rho : Fin n, coordPartial rho (fun y ↦ ξ y μ) x * Γ x rho ν lam :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hc1, hc2, hc3, hc4]
  ring

/-! ### 3. Six-Parameter Rank-Two Connection Lift Anomaly and Multidimensional No-Go Theorem -/

/-- General six-parameter rank-two quadratic connection functional on `ℝ^n`:
`Σ_{μ ν} = ∑_λ (a ∂_λ Γ^λ_{μ ν} + b ∂_μ Γ^λ_{λ ν} + c ∂_ν Γ^λ_{μ λ}) +
∑_{λ, σ} (d Γ^λ_{μ ν} Γ^σ_{σ λ} + e Γ^λ_{μ σ} Γ^σ_{ν λ} + f Γ^λ_{μ λ} Γ^σ_{ν σ})`. -/
noncomputable def rankTwoConnectionLift {n : ℕ} (a b c d e f : ℝ)
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  (∑ lam : Fin n, (a * coordPartial lam (fun y ↦ Γ y lam μ ν) x +
    b * coordPartial μ (fun y ↦ Γ y lam lam ν) x +
    c * coordPartial ν (fun y ↦ Γ y lam μ lam) x)) +
  (∑ lam : Fin n, ∑ sig : Fin n, (d * Γ x lam μ ν * Γ x sig sig lam +
    e * Γ x lam μ sig * Γ x sig ν lam + f * Γ x lam μ lam * Γ x sig ν sig))

theorem rankTwoConnectionLift_def {n : ℕ} (a b c d e f : ℝ)
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    rankTwoConnectionLift a b c d e f Γ x μ ν =
      (∑ lam : Fin n, (a * coordPartial lam (fun y ↦ Γ y lam μ ν) x +
        b * coordPartial μ (fun y ↦ Γ y lam lam ν) x +
        c * coordPartial ν (fun y ↦ Γ y lam μ lam) x)) +
      (∑ lam : Fin n, ∑ sig : Fin n, (d * Γ x lam μ ν * Γ x sig sig lam +
        e * Γ x lam μ sig * Γ x sig ν lam + f * Γ x lam μ lam * Γ x sig ν sig)) := by rfl

/-- Induced first-order Lie variation of `rankTwoConnectionLift` obtained by substituting
`δ Γ = connectionLieDeriv ξ Γ`. -/
noncomputable def rankTwoConnectionLiftVar {n : ℕ} (a b c d e f : ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  (∑ lam : Fin n, (a * coordPartial lam (fun y ↦ connectionLieDeriv ξ Γ y lam μ ν) x +
    b * coordPartial μ (fun y ↦ connectionLieDeriv ξ Γ y lam lam ν) x +
    c * coordPartial ν (fun y ↦ connectionLieDeriv ξ Γ y lam μ lam) x)) +
  (∑ lam : Fin n, ∑ sig : Fin n,
    (d * (connectionLieDeriv ξ Γ x lam μ ν * Γ x sig sig lam +
        Γ x lam μ ν * connectionLieDeriv ξ Γ x sig sig lam) +
      e * (connectionLieDeriv ξ Γ x lam μ sig * Γ x sig ν lam +
        Γ x lam μ sig * connectionLieDeriv ξ Γ x sig ν lam) +
      f * (connectionLieDeriv ξ Γ x lam μ lam * Γ x sig ν sig +
        Γ x lam μ lam * connectionLieDeriv ξ Γ x sig ν sig)))

theorem rankTwoConnectionLiftVar_def {n : ℕ} (a b c d e f : ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    rankTwoConnectionLiftVar a b c d e f ξ Γ x μ ν =
      (∑ lam : Fin n, (a * coordPartial lam (fun y ↦ connectionLieDeriv ξ Γ y lam μ ν) x +
        b * coordPartial μ (fun y ↦ connectionLieDeriv ξ Γ y lam lam ν) x +
        c * coordPartial ν (fun y ↦ connectionLieDeriv ξ Γ y lam μ lam) x)) +
      (∑ lam : Fin n, ∑ sig : Fin n,
        (d * (connectionLieDeriv ξ Γ x lam μ ν * Γ x sig sig lam +
            Γ x lam μ ν * connectionLieDeriv ξ Γ x sig sig lam) +
          e * (connectionLieDeriv ξ Γ x lam μ sig * Γ x sig ν lam +
            Γ x lam μ sig * connectionLieDeriv ξ Γ x sig ν lam) +
          f * (connectionLieDeriv ξ Γ x lam μ lam * Γ x sig ν sig +
            Γ x lam μ lam * connectionLieDeriv ξ Γ x sig ν sig))) := by rfl

/-- Centrally extended rank-two covariant tensor Lie derivative of central charge `q`:
`∑_λ (ξ^λ ∂_λ D_{μ ν} + (∂_μ ξ^λ) D_{λ ν} + (∂_ν ξ^λ) D_{μ λ} + q ∂_μ ∂_ν ∂_λ ξ^λ)`. -/
noncomputable def rankTwoExtendedLieDeriv {n : ℕ} (q : ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  ∑ lam : Fin n, (ξ x lam * coordPartial lam (fun y ↦ D y μ ν) x +
    coordPartial μ (fun y ↦ ξ y lam) x * D x lam ν +
    coordPartial ν (fun y ↦ ξ y lam) x * D x μ lam +
    q * coordPartial μ (coordPartial ν (coordPartial lam (fun y ↦ ξ y lam))) x)

theorem rankTwoExtendedLieDeriv_def {n : ℕ} (q : ℝ) (ξ : (Fin n → ℝ) → (Fin n → ℝ))
    (D : (Fin n → ℝ) → Fin n → Fin n → ℝ) (x : Fin n → ℝ) (μ ν : Fin n) :
    rankTwoExtendedLieDeriv q ξ D x μ ν =
      ∑ lam : Fin n, (ξ x lam * coordPartial lam (fun y ↦ D y μ ν) x +
        coordPartial μ (fun y ↦ ξ y lam) x * D x lam ν +
        coordPartial ν (fun y ↦ ξ y lam) x * D x μ lam +
        q * coordPartial μ (coordPartial ν (coordPartial lam (fun y ↦ ξ y lam))) x) := by rfl

/-- Second-order coordinate-transformation anomaly tensor `Δ_{μ ν}` of `rankTwoConnectionLift`. -/
noncomputable def rankTwoConnectionAnomaly {n : ℕ} (a b c d e f : ℝ)
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (μ ν : Fin n) : ℝ :=
  ∑ rho : Fin n, ∑ sig : Fin n,
    ((-a + d) * Γ x rho μ ν * coordPartial rho (coordPartial sig (fun y ↦ ξ y sig)) x +
      (a + e) * (Γ x rho sig ν * coordPartial μ (coordPartial rho (fun y ↦ ξ y sig)) x +
        Γ x rho sig μ * coordPartial rho (coordPartial ν (fun y ↦ ξ y sig)) x) +
      f * (Γ x rho rho ν * coordPartial μ (coordPartial sig (fun y ↦ ξ y sig)) x +
        Γ x rho rho μ * coordPartial ν (coordPartial sig (fun y ↦ ξ y sig)) x) +
      (b + c + d) * Γ x rho rho sig *
        coordPartial μ (coordPartial ν (fun y ↦ ξ y sig)) x)

theorem rankTwoConnectionAnomaly_def {n : ℕ} (a b c d e f : ℝ)
    (Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ)
    (ξ : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (μ ν : Fin n) :
    rankTwoConnectionAnomaly a b c d e f Γ ξ x μ ν =
      ∑ rho : Fin n, ∑ sig : Fin n,
        ((-a + d) * Γ x rho μ ν * coordPartial rho (coordPartial sig (fun y ↦ ξ y sig)) x +
          (a + e) * (Γ x rho sig ν * coordPartial μ (coordPartial rho (fun y ↦ ξ y sig)) x +
            Γ x rho sig μ * coordPartial rho (coordPartial ν (fun y ↦ ξ y sig)) x) +
          f * (Γ x rho rho ν * coordPartial μ (coordPartial sig (fun y ↦ ξ y sig)) x +
            Γ x rho rho μ * coordPartial ν (coordPartial sig (fun y ↦ ξ y sig)) x) +
          (b + c + d) * Γ x rho rho sig *
            coordPartial μ (coordPartial ν (fun y ↦ ξ y sig)) x) := by rfl

private lemma connectionLieDeriv_trace_sum {n : ℕ}
    {Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {ξ : (Fin n → ℝ) → (Fin n → ℝ)} (y : Fin n → ℝ) (ν : Fin n) :
    (∑ lam : Fin n, connectionLieDeriv ξ Γ y lam lam ν) =
      ∑ rho : Fin n,
        (coordPartial rho (coordPartial ν (fun z ↦ ξ z rho)) y +
          ξ y rho * (∑ lam : Fin n, coordPartial rho (fun z ↦ Γ z lam lam ν) y) +
          coordPartial ν (fun z ↦ ξ z rho) y * (∑ lam : Fin n, Γ y lam lam rho)) := by
  simp_rw [connectionLieDeriv_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hcancel :
      (∑ x_1 : Fin n, ∑ rho : Fin n, coordPartial x_1 (fun z ↦ ξ z rho) y * Γ y x_1 rho ν) -
      (∑ x_1 : Fin n, ∑ rho : Fin n, coordPartial rho (fun z ↦ ξ z x_1) y * Γ y rho x_1 ν) = 0 := by
    rw [Finset.sum_comm (f := fun x_1 rho ↦ coordPartial rho (fun z ↦ ξ z x_1) y * Γ y rho x_1 ν)]
    ring
  have hs1 : (∑ lam : Fin n, ∑ rho : Fin n, ξ y rho * coordPartial rho (fun z ↦ Γ z lam lam ν) y) =
      ∑ rho : Fin n, ∑ lam : Fin n, ξ y rho * coordPartial rho (fun z ↦ Γ z lam lam ν) y :=
    Finset.sum_comm
  have hs2 : (∑ lam : Fin n, ∑ rho : Fin n, coordPartial ν (fun z ↦ ξ z rho) y * Γ y lam lam rho) =
      ∑ rho : Fin n, ∑ lam : Fin n, coordPartial ν (fun z ↦ ξ z rho) y * Γ y lam lam rho :=
    Finset.sum_comm
  linarith

/-- **Exact anomaly formula for the six-parameter rank-two connection lift**:
for every smooth torsion-free connection `Γ` and smooth vector field `ξ` on `ℝ^n`, the induced
connection Lie variation `rankTwoConnectionLiftVar` differs from `rankTwoExtendedLieDeriv` of
central charge `q = a + b + c` by `rankTwoConnectionAnomaly`. -/
theorem rankTwoConnectionLiftVar_eq_extendedLieDeriv_add_anomaly {n : ℕ}
    (a b c d e f : ℝ)
    {Γ : (Fin n → ℝ) → Fin n → Fin n → Fin n → ℝ}
    {ξ : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΓ : ∀ μ α β : Fin n, ContDiff ℝ ∞ (fun y ↦ Γ y μ α β))
    (hsym : ∀ (y : Fin n → ℝ) (μ α β : Fin n), Γ y μ α β = Γ y μ β α)
    (hξ : ∀ k : Fin n, ContDiff ℝ ∞ (fun y ↦ ξ y k))
    (x : Fin n → ℝ) (μ ν : Fin n) :
    rankTwoConnectionLiftVar a b c d e f ξ Γ x μ ν =
      rankTwoExtendedLieDeriv (a + b + c) ξ (rankTwoConnectionLift a b c d e f Γ) x μ ν +
        rankTwoConnectionAnomaly a b c d e f Γ ξ x μ ν := by
  have hdΓ (p q r : Fin n) (y : Fin n → ℝ) : DifferentiableAt ℝ (fun z ↦ Γ z p q r) y :=
    (hΓ p q r).differentiable (by simp) y
  have hd2Γ (k p q r : Fin n) (y : Fin n → ℝ) :
      DifferentiableAt ℝ (coordPartial k (fun z ↦ Γ z p q r)) y :=
    (contDiff_coordPartial k (hΓ p q r)).differentiable (by simp) y
  have hdξ (k : Fin n) (y : Fin n → ℝ) : DifferentiableAt ℝ (fun z ↦ ξ z k) y :=
    (hξ k).differentiable (by simp) y
  have hd2ξ (j k : Fin n) (y : Fin n → ℝ) :
      DifferentiableAt ℝ (coordPartial j (fun z ↦ ξ z k)) y :=
    (contDiff_coordPartial j (hξ k)).differentiable (by simp) y
  have hd3ξ (i j k : Fin n) (y : Fin n → ℝ) :
      DifferentiableAt ℝ (coordPartial i (coordPartial j (fun z ↦ ξ z k))) y :=
    (contDiff_coordPartial i (contDiff_coordPartial j (hξ k))).differentiable (by simp) y
  have hL_diff (p q r : Fin n) : DifferentiableAt ℝ (fun y ↦ connectionLieDeriv ξ Γ y p q r) x := by
    have hfn : (fun y ↦ connectionLieDeriv ξ Γ y p q r) = fun y ↦
        coordPartial q (coordPartial r (fun z ↦ ξ z p)) y +
          ∑ rho : Fin n, ((ξ y rho * coordPartial rho (fun z ↦ Γ z p q r) y -
              coordPartial rho (fun z ↦ ξ z p) y * Γ y rho q r) +
            coordPartial q (fun z ↦ ξ z rho) y * Γ y p rho r +
            coordPartial r (fun z ↦ ξ z rho) y * Γ y p q rho) :=
      funext fun y ↦ connectionLieDeriv_def ξ Γ y p q r
    rw [hfn]
    exact (hd3ξ q r p x).fun_add (diffAt_sum Finset.univ fun rho _ ↦
      ((((hdξ rho x).fun_mul (hd2Γ rho p q r x)).fun_sub
          ((hd2ξ rho p x).fun_mul (hdΓ rho q r x))).fun_add
        ((hd2ξ q rho x).fun_mul (hdΓ p rho r x))).fun_add
      ((hd2ξ r rho x).fun_mul (hdΓ p q rho x)))
  have hpart_b (α β : Fin n) :
      (∑ lam : Fin n, coordPartial α (fun y ↦ connectionLieDeriv ξ Γ y lam lam β) x) =
        rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial u (fun z ↦ Γ z lam lam v) y) x α β +
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho sig * coordPartial α (coordPartial β (fun z ↦ ξ z sig)) x := by
    rw [← coordPartial_sum α Finset.univ fun lam _ ↦ hL_diff lam lam β]
    have htr_fn : (fun y ↦ ∑ lam : Fin n, connectionLieDeriv ξ Γ y lam lam β) =
        fun y ↦ ∑ rho : Fin n,
          ((coordPartial rho (coordPartial β (fun z ↦ ξ z rho)) y +
              ξ y rho * ∑ lam : Fin n, coordPartial rho (fun z ↦ Γ z lam lam β) y) +
            coordPartial β (fun z ↦ ξ z rho) y * ∑ lam : Fin n, Γ y lam lam rho) :=
      funext fun y ↦ connectionLieDeriv_trace_sum y β
    rw [htr_fn, coordPartial_sum α Finset.univ fun rho _ ↦
      ((hd3ξ rho β rho x).fun_add
        ((hdξ rho x).fun_mul (diffAt_sum Finset.univ fun lam _ ↦ hd2Γ rho lam lam β x))).fun_add
      ((hd2ξ β rho x).fun_mul (diffAt_sum Finset.univ fun lam _ ↦ hdΓ lam lam rho x))]
    have hstep : ∀ rho : Fin n,
        coordPartial α (fun y ↦
          (coordPartial rho (coordPartial β (fun z ↦ ξ z rho)) y +
            ξ y rho * ∑ lam : Fin n, coordPartial rho (fun z ↦ Γ z lam lam β) y) +
          coordPartial β (fun z ↦ ξ z rho) y * ∑ lam : Fin n, Γ y lam lam rho) x =
        (coordPartial α (coordPartial β (coordPartial rho (fun z ↦ ξ z rho))) x +
          ξ x rho * coordPartial rho (fun y ↦ ∑ lam : Fin n,
            coordPartial α (fun z ↦ Γ z lam lam β) y) x +
          coordPartial α (fun z ↦ ξ z rho) x *
            (∑ lam : Fin n, coordPartial rho (fun z ↦ Γ z lam lam β) x) +
          coordPartial β (fun z ↦ ξ z rho) x *
            (∑ lam : Fin n, coordPartial α (fun z ↦ Γ z lam lam rho) x)) +
        (∑ lam : Fin n, Γ x lam lam rho *
          coordPartial α (coordPartial β (fun z ↦ ξ z rho)) x) := fun rho ↦ by
      rw [coordPartial_add α
          ((hd3ξ rho β rho x).fun_add
            ((hdξ rho x).fun_mul (diffAt_sum Finset.univ fun lam _ ↦ hd2Γ rho lam lam β x)))
          ((hd2ξ β rho x).fun_mul (diffAt_sum Finset.univ fun lam _ ↦ hdΓ lam lam rho x)),
        coordPartial_add α (hd3ξ rho β rho x)
          ((hdξ rho x).fun_mul (diffAt_sum Finset.univ fun lam _ ↦ hd2Γ rho lam lam β x)),
        coordPartial_mul α (hdξ rho x)
          (diffAt_sum Finset.univ fun lam _ ↦ hd2Γ rho lam lam β x),
        coordPartial_mul α (hd2ξ β rho x)
          (diffAt_sum Finset.univ fun lam _ ↦ hdΓ lam lam rho x),
        coordPartial_sum α Finset.univ (fun lam _ ↦ hd2Γ rho lam lam β x),
        coordPartial_sum rho Finset.univ (fun lam _ ↦ hd2Γ α lam lam β x),
        coordPartial_sum α Finset.univ (fun lam _ ↦ hdΓ lam lam rho x)]
      have hc_xi : coordPartial α (coordPartial rho (coordPartial β (fun z ↦ ξ z rho))) x =
          coordPartial α (coordPartial β (coordPartial rho (fun z ↦ ξ z rho))) x := by
        have hfn_xi : coordPartial rho (coordPartial β (fun z ↦ ξ z rho)) =
            coordPartial β (coordPartial rho (fun z ↦ ξ z rho)) :=
          funext (coordPartial_comm rho β (hξ rho))
        rw [hfn_xi]
      have hc_g : (∑ lam : Fin n, coordPartial α (coordPartial rho (fun z ↦ Γ z lam lam β)) x) =
          ∑ lam : Fin n, coordPartial rho (coordPartial α (fun z ↦ Γ z lam lam β)) x :=
        Finset.sum_congr rfl fun lam _ ↦ coordPartial_comm α rho (hΓ lam lam β) x
      have hc_m : coordPartial α (coordPartial β (fun z ↦ ξ z rho)) x *
            (∑ lam : Fin n, Γ x lam lam rho) =
          ∑ lam : Fin n, Γ x lam lam rho * coordPartial α (coordPartial β (fun z ↦ ξ z rho)) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hc_xi, hc_g, hc_m]
      ring
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, rankTwoExtendedLieDeriv_def,
      Finset.sum_comm (f := fun sig rho ↦
        Γ x rho rho sig * coordPartial α (coordPartial β (fun z ↦ ξ z sig)) x)]
    congr 1
    exact Finset.sum_congr rfl fun rho _ ↦ by ring
  have hpart_c :
      (∑ lam : Fin n, coordPartial ν (fun y ↦ connectionLieDeriv ξ Γ y lam μ lam) x) =
        rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial v (fun z ↦ Γ z lam u lam) y) x μ ν +
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho sig * coordPartial μ (coordPartial ν (fun z ↦ ξ z sig)) x := by
    have hL_sym : ∀ (y : Fin n → ℝ) (lam : Fin n),
        connectionLieDeriv ξ Γ y lam μ lam = connectionLieDeriv ξ Γ y lam lam μ := fun y lam ↦ by
      rw [connectionLieDeriv_def, connectionLieDeriv_def, coordPartial_comm μ lam (hξ lam) y]
      congr 1; refine Finset.sum_congr rfl fun rho _ ↦ ?_
      have hfn : (fun z ↦ Γ z lam μ lam) = fun z ↦ Γ z lam lam μ :=
        funext fun z ↦ hsym z lam μ lam
      have e1 : Γ y rho μ lam = Γ y rho lam μ := hsym y rho μ lam
      have e2 : Γ y lam rho lam = Γ y lam lam rho := hsym y lam rho lam
      have e3 : Γ y lam μ rho = Γ y lam rho μ := hsym y lam μ rho
      rw [hfn, e1]
      linear_combination
        coordPartial μ (fun z ↦ ξ z rho) y * e2 + coordPartial lam (fun z ↦ ξ z rho) y * e3
    simp_rw [show ∀ lam, (fun y ↦ connectionLieDeriv ξ Γ y lam μ lam) =
        fun y ↦ connectionLieDeriv ξ Γ y lam lam μ from fun lam ↦ funext fun y ↦ hL_sym y lam]
    rw [hpart_b ν μ, rankTwoExtendedLieDeriv_def, rankTwoExtendedLieDeriv_def]
    have hG_sym : ∀ (y : Fin n → ℝ) (u v : Fin n),
        (∑ lam : Fin n, coordPartial v (fun z ↦ Γ z lam u lam) y) =
          ∑ lam : Fin n, coordPartial v (fun z ↦ Γ z lam lam u) y := fun y u v ↦
      Finset.sum_congr rfl fun lam _ ↦ by
        rw [show (fun z ↦ Γ z lam u lam) = fun z ↦ Γ z lam lam u from
          funext fun z ↦ hsym z lam u lam]
    simp_rw [hG_sym, coordPartial_comm ν μ (contDiff_coordPartial _ (hξ _)) x,
      coordPartial_comm ν μ (hξ _) x]
    congr 1; exact Finset.sum_congr rfl fun lam _ ↦ by ring
  have hpart_a :
      (∑ lam : Fin n, coordPartial lam (fun y ↦ connectionLieDeriv ξ Γ y lam μ ν) x) =
        rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial lam (fun z ↦ Γ z lam u v) y) x μ ν +
        ∑ rho : Fin n, ∑ sig : Fin n,
          (-Γ x rho μ ν * coordPartial rho (coordPartial sig (fun z ↦ ξ z sig)) x +
            Γ x rho sig ν * coordPartial μ (coordPartial rho (fun z ↦ ξ z sig)) x +
            Γ x rho sig μ * coordPartial rho (coordPartial ν (fun z ↦ ξ z sig)) x) := by
    have hterm (lam : Fin n) :
        coordPartial lam (fun y ↦ connectionLieDeriv ξ Γ y lam μ ν) x =
          ((coordPartial μ (coordPartial ν (coordPartial lam (fun z ↦ ξ z lam))) x +
            ∑ rho : Fin n,
              (coordPartial lam (fun z ↦ ξ z rho) x * coordPartial rho (fun z ↦ Γ z lam μ ν) x -
                coordPartial rho (fun z ↦ ξ z lam) x * coordPartial lam (fun z ↦ Γ z rho μ ν) x)) +
            ∑ rho : Fin n,
              (ξ x rho * coordPartial rho (coordPartial lam (fun z ↦ Γ z lam μ ν)) x +
                coordPartial μ (fun z ↦ ξ z rho) x * coordPartial lam (fun z ↦ Γ z lam rho ν) x +
                coordPartial ν (fun z ↦ ξ z rho) x * coordPartial lam (fun z ↦ Γ z lam μ rho) x)) +
          ∑ rho : Fin n,
            (-Γ x rho μ ν * coordPartial rho (coordPartial lam (fun z ↦ ξ z lam)) x +
              Γ x lam rho ν * coordPartial μ (coordPartial lam (fun z ↦ ξ z rho)) x +
              Γ x lam rho μ * coordPartial lam (coordPartial ν (fun z ↦ ξ z rho)) x) := by
      have hfn : (fun y ↦ connectionLieDeriv ξ Γ y lam μ ν) = fun y ↦
          coordPartial μ (coordPartial ν (fun z ↦ ξ z lam)) y +
          ∑ rho : Fin n, (((ξ y rho * coordPartial rho (fun z ↦ Γ z lam μ ν) y -
              coordPartial rho (fun z ↦ ξ z lam) y * Γ y rho μ ν) +
            coordPartial μ (fun z ↦ ξ z rho) y * Γ y lam rho ν) +
            coordPartial ν (fun z ↦ ξ z rho) y * Γ y lam μ rho) :=
        funext fun y ↦ connectionLieDeriv_def ξ Γ y lam μ ν
      rw [hfn, coordPartial_add lam (hd3ξ μ ν lam x)
          (diffAt_sum Finset.univ fun rho _ ↦
            ((((hdξ rho x).fun_mul (hd2Γ rho lam μ ν x)).fun_sub
              ((hd2ξ rho lam x).fun_mul (hdΓ rho μ ν x))).fun_add
              ((hd2ξ μ rho x).fun_mul (hdΓ lam rho ν x))).fun_add
              ((hd2ξ ν rho x).fun_mul (hdΓ lam μ rho x))),
        coordPartial_sum lam Finset.univ fun rho _ ↦
          ((((hdξ rho x).fun_mul (hd2Γ rho lam μ ν x)).fun_sub
            ((hd2ξ rho lam x).fun_mul (hdΓ rho μ ν x))).fun_add
            ((hd2ξ μ rho x).fun_mul (hdΓ lam rho ν x))).fun_add
            ((hd2ξ ν rho x).fun_mul (hdΓ lam μ rho x))]
      have hc3 : coordPartial lam (coordPartial μ (coordPartial ν (fun z ↦ ξ z lam))) x =
          coordPartial μ (coordPartial ν (coordPartial lam (fun z ↦ ξ z lam))) x := by
        rw [coordPartial_comm lam μ (contDiff_coordPartial ν (hξ lam)) x]
        have hfn2 : coordPartial lam (coordPartial ν (fun z ↦ ξ z lam)) =
            coordPartial ν (coordPartial lam (fun z ↦ ξ z lam)) :=
          funext (coordPartial_comm lam ν (hξ lam))
        rw [hfn2]
      rw [hc3]
      have hsum_eq :
          (∑ rho : Fin n, coordPartial lam (fun y ↦
            (((ξ y rho * coordPartial rho (fun z ↦ Γ z lam μ ν) y -
              coordPartial rho (fun z ↦ ξ z lam) y * Γ y rho μ ν) +
              coordPartial μ (fun z ↦ ξ z rho) y * Γ y lam rho ν) +
              coordPartial ν (fun z ↦ ξ z rho) y * Γ y lam μ rho)) x) =
          ∑ rho : Fin n,
            (((coordPartial lam (fun z ↦ ξ z rho) x * coordPartial rho (fun z ↦ Γ z lam μ ν) x -
              coordPartial rho (fun z ↦ ξ z lam) x * coordPartial lam (fun z ↦ Γ z rho μ ν) x) +
              (ξ x rho * coordPartial rho (coordPartial lam (fun z ↦ Γ z lam μ ν)) x +
                coordPartial μ (fun z ↦ ξ z rho) x * coordPartial lam (fun z ↦ Γ z lam rho ν) x +
                coordPartial ν (fun z ↦ ξ z rho) x * coordPartial lam (fun z ↦ Γ z lam μ rho) x)) +
              (-Γ x rho μ ν * coordPartial rho (coordPartial lam (fun z ↦ ξ z lam)) x +
                Γ x lam rho ν * coordPartial μ (coordPartial lam (fun z ↦ ξ z rho)) x +
                Γ x lam rho μ * coordPartial lam (coordPartial ν (fun z ↦ ξ z rho)) x)) := by
        refine Finset.sum_congr rfl fun rho _ ↦ ?_
        have ht1 := ((hdξ rho x).fun_mul (hd2Γ rho lam μ ν x)).fun_sub
          ((hd2ξ rho lam x).fun_mul (hdΓ rho μ ν x))
        have ht2 := (hd2ξ μ rho x).fun_mul (hdΓ lam rho ν x)
        have ht3 := (hd2ξ ν rho x).fun_mul (hdΓ lam μ rho x)
        rw [coordPartial_add lam (ht1.fun_add ht2) ht3,
          coordPartial_add lam ht1 ht2,
          coordPartial_sub lam ((hdξ rho x).fun_mul (hd2Γ rho lam μ ν x))
            ((hd2ξ rho lam x).fun_mul (hdΓ rho μ ν x)),
          coordPartial_mul lam (hdξ rho x) (hd2Γ rho lam μ ν x),
          coordPartial_mul lam (hd2ξ rho lam x) (hdΓ rho μ ν x),
          coordPartial_mul lam (hd2ξ μ rho x) (hdΓ lam rho ν x),
          coordPartial_mul lam (hd2ξ ν rho x) (hdΓ lam μ rho x),
          coordPartial_comm lam rho (hΓ lam μ ν) x,
          coordPartial_comm lam rho (hξ lam) x,
          coordPartial_comm lam μ (hξ rho) x,
          hsym x lam μ rho]
        ring
      rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsw_zero :
        (∑ lam : Fin n, ∑ rho : Fin n,
          (coordPartial lam (fun z ↦ ξ z rho) x * coordPartial rho (fun z ↦ Γ z lam μ ν) x -
            coordPartial rho (fun z ↦ ξ z lam) x * coordPartial lam (fun z ↦ Γ z rho μ ν) x)) =
          0 := by
      simp_rw [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := fun lam rho ↦
        coordPartial rho (fun z ↦ ξ z lam) x * coordPartial lam (fun z ↦ Γ z rho μ ν) x)]
      ring
    rw [hsw_zero, add_zero]
    have hmid :
        (∑ lam : Fin n, coordPartial μ (coordPartial ν (coordPartial lam (fun z ↦ ξ z lam))) x) +
        (∑ lam : Fin n, ∑ rho : Fin n,
          (ξ x rho * coordPartial rho (coordPartial lam (fun z ↦ Γ z lam μ ν)) x +
            coordPartial μ (fun z ↦ ξ z rho) x * coordPartial lam (fun z ↦ Γ z lam rho ν) x +
            coordPartial ν (fun z ↦ ξ z rho) x * coordPartial lam (fun z ↦ Γ z lam μ rho) x)) =
        rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial lam (fun z ↦ Γ z lam u v) y) x μ ν := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), rankTwoExtendedLieDeriv_def]
      simp_rw [coordPartial_sum _ Finset.univ (fun lam _ ↦ hd2Γ lam lam μ ν x)]
      simp only [one_mul, Finset.mul_sum, Finset.sum_add_distrib]
      ring
    have hanom_a :
        (∑ lam : Fin n, ∑ rho : Fin n,
          (-Γ x rho μ ν * coordPartial rho (coordPartial lam (fun z ↦ ξ z lam)) x +
            Γ x lam rho ν * coordPartial μ (coordPartial lam (fun z ↦ ξ z rho)) x +
            Γ x lam rho μ * coordPartial lam (coordPartial ν (fun z ↦ ξ z rho)) x)) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          (-Γ x rho μ ν * coordPartial rho (coordPartial sig (fun z ↦ ξ z sig)) x +
            Γ x rho sig ν * coordPartial μ (coordPartial rho (fun z ↦ ξ z sig)) x +
            Γ x rho sig μ * coordPartial rho (coordPartial ν (fun z ↦ ξ z sig)) x) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun sig rho ↦
        -Γ x rho μ ν * coordPartial rho (coordPartial sig (fun z ↦ ξ z sig)) x)]
    rw [hanom_a, hmid]
  have hpart_d :
      (∑ lam : Fin n, ∑ sig : Fin n,
        (connectionLieDeriv ξ Γ x lam μ ν * Γ x sig sig lam +
          Γ x lam μ ν * connectionLieDeriv ξ Γ x sig sig lam)) =
      rankTwoExtendedLieDeriv 0 ξ
        (fun y u v ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u v * Γ y sig sig lam) x μ ν +
      ∑ rho : Fin n, ∑ sig : Fin n,
        (Γ x rho μ ν * coordPartial rho (coordPartial sig (fun y ↦ ξ y sig)) x +
          Γ x rho rho sig * coordPartial μ (coordPartial ν (fun y ↦ ξ y sig)) x) := by
    have htr_d : ∀ lam : Fin n,
        (∑ sig : Fin n, connectionLieDeriv ξ Γ x sig sig lam) =
          ∑ rho : Fin n, (coordPartial rho (coordPartial lam (fun z ↦ ξ z rho)) x +
            ξ x rho * (∑ sig : Fin n, coordPartial rho (fun z ↦ Γ z sig sig lam) x) +
            coordPartial lam (fun z ↦ ξ z rho) x * (∑ sig : Fin n, Γ x sig sig rho)) :=
      connectionLieDeriv_trace_sum x
    have hlhs_d :
        (∑ lam : Fin n, ∑ sig : Fin n,
          (connectionLieDeriv ξ Γ x lam μ ν * Γ x sig sig lam +
            Γ x lam μ ν * connectionLieDeriv ξ Γ x sig sig lam)) =
        (∑ lam : Fin n, ∑ sig : Fin n, connectionLieDeriv ξ Γ x lam μ ν * Γ x sig sig lam) +
        (∑ lam : Fin n, Γ x lam μ ν * ∑ rho : Fin n,
          (coordPartial rho (coordPartial lam (fun z ↦ ξ z rho)) x +
            ξ x rho * (∑ sig : Fin n, coordPartial rho (fun z ↦ Γ z sig sig lam) x) +
            coordPartial lam (fun z ↦ ξ z rho) x * (∑ sig : Fin n, Γ x sig sig rho))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum (a := Γ x lam μ ν), htr_d]
    rw [hlhs_d]
    have hdiff_D : ∀ rho : Fin n,
        coordPartial rho (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ ν * Γ y sig sig lam) x =
          ∑ lam : Fin n, ∑ sig : Fin n,
            (coordPartial rho (fun y ↦ Γ y lam μ ν) x * Γ x sig sig lam +
              Γ x lam μ ν * coordPartial rho (fun y ↦ Γ y sig sig lam) x) := fun rho ↦ by
      rw [coordPartial_sum rho Finset.univ fun lam _ ↦
        diffAt_sum Finset.univ fun sig _ ↦ (hdΓ lam μ ν x).fun_mul (hdΓ sig sig lam x)]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [coordPartial_sum rho Finset.univ fun sig _ ↦
        (hdΓ lam μ ν x).fun_mul (hdΓ sig sig lam x)]
      exact Finset.sum_congr rfl fun sig _ ↦
        coordPartial_mul rho (hdΓ lam μ ν x) (hdΓ sig sig lam x)
    simp_rw [connectionLieDeriv_def, rankTwoExtendedLieDeriv_def, hdiff_D]
    simp only [zero_mul, add_zero, add_mul, mul_add, sub_mul,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs_int : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial rho (fun y ↦ ξ y lam) x * Γ x rho μ ν * Γ x sig sig lam) =
        ∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x lam μ ν * (coordPartial lam (fun z ↦ ξ z rho) x * Γ x sig sig rho) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        coordPartial rho (fun y ↦ ξ y lam) x * Γ x rho μ ν * Γ x sig sig lam)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_x1 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          ξ x rho * coordPartial rho (fun y ↦ Γ y lam μ ν) x * Γ x sig sig lam) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          ξ x rho * (coordPartial rho (fun y ↦ Γ y lam μ ν) x * Γ x sig sig lam) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        ξ x rho * coordPartial rho (fun y ↦ Γ y lam μ ν) x * Γ x sig sig lam)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_x2 : (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x lam μ ν * (ξ x rho * coordPartial rho (fun z ↦ Γ z sig sig lam) x)) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          ξ x rho * (Γ x lam μ ν * coordPartial rho (fun y ↦ Γ y sig sig lam) x) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_m : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial μ (fun y ↦ ξ y rho) x * Γ x lam rho ν * Γ x sig sig lam) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          coordPartial μ (fun y ↦ ξ y rho) x * (Γ x lam rho ν * Γ x sig sig lam) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        coordPartial μ (fun y ↦ ξ y rho) x * Γ x lam rho ν * Γ x sig sig lam)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_n : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial ν (fun y ↦ ξ y rho) x * Γ x lam μ rho * Γ x sig sig lam) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          coordPartial ν (fun y ↦ ξ y rho) x * (Γ x lam μ rho * Γ x sig sig lam) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        coordPartial ν (fun y ↦ ξ y rho) x * Γ x lam μ rho * Γ x sig sig lam)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_a1 : (∑ lam : Fin n, ∑ sig : Fin n,
          coordPartial μ (coordPartial ν (fun y ↦ ξ y lam)) x * Γ x sig sig lam) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho sig * coordPartial μ (coordPartial ν (fun y ↦ ξ y sig)) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs_a2 : (∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho μ ν * coordPartial sig (coordPartial rho (fun z ↦ ξ z sig)) x) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho μ ν * coordPartial rho (coordPartial sig (fun y ↦ ξ y sig)) x :=
      Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun sig _ ↦ by
        rw [coordPartial_comm sig rho (hξ sig) x]
    rw [hs_int, hs_x1, hs_x2, hs_m, hs_n, hs_a1, hs_a2]
    ring
  have hpart_e :
      (∑ lam : Fin n, ∑ sig : Fin n,
        (connectionLieDeriv ξ Γ x lam μ sig * Γ x sig ν lam +
          Γ x lam μ sig * connectionLieDeriv ξ Γ x sig ν lam)) =
      rankTwoExtendedLieDeriv 0 ξ
        (fun y u v ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u sig * Γ y sig v lam) x μ ν +
      ∑ rho : Fin n, ∑ sig : Fin n,
        (Γ x rho sig ν * coordPartial μ (coordPartial rho (fun y ↦ ξ y sig)) x +
          Γ x rho sig μ * coordPartial rho (coordPartial ν (fun y ↦ ξ y sig)) x) := by
    have hdiff_E : ∀ rho : Fin n,
        coordPartial rho (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ sig * Γ y sig ν lam) x =
          ∑ lam : Fin n, ∑ sig : Fin n,
            (coordPartial rho (fun y ↦ Γ y lam μ sig) x * Γ x sig ν lam +
              Γ x lam μ sig * coordPartial rho (fun y ↦ Γ y sig ν lam) x) := fun rho ↦ by
      rw [coordPartial_sum rho Finset.univ fun lam _ ↦
        diffAt_sum Finset.univ fun sig _ ↦ (hdΓ lam μ sig x).fun_mul (hdΓ sig ν lam x)]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [coordPartial_sum rho Finset.univ fun sig _ ↦
        (hdΓ lam μ sig x).fun_mul (hdΓ sig ν lam x)]
      exact Finset.sum_congr rfl fun sig _ ↦
        coordPartial_mul rho (hdΓ lam μ sig x) (hdΓ sig ν lam x)
    simp_rw [connectionLieDeriv_def, rankTwoExtendedLieDeriv_def, hdiff_E]
    simp only [zero_mul, add_zero, add_mul, mul_add, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hc_int1 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial sig (fun y ↦ ξ y rho) x * Γ x lam μ rho * Γ x sig ν lam) =
        ∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          Γ x lam μ sig * (coordPartial rho (fun y ↦ ξ y sig) x * Γ x rho ν lam) := by
      refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun sig _ ↦ by ring
    have hc_int2 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          Γ x lam μ sig * (coordPartial lam (fun y ↦ ξ y rho) x * Γ x sig ν rho)) =
        ∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial rho (fun y ↦ ξ y lam) x * Γ x rho μ sig * Γ x sig ν lam := by
      have h1 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          Γ x lam μ sig * (coordPartial lam (fun y ↦ ξ y rho) x * Γ x sig ν rho)) =
          ∑ sig : Fin n, ∑ lam : Fin n, ∑ rho : Fin n,
            Γ x lam μ sig * (coordPartial lam (fun y ↦ ξ y rho) x * Γ x sig ν rho) :=
        Finset.sum_comm
      have h2 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial rho (fun y ↦ ξ y lam) x * Γ x rho μ sig * Γ x sig ν lam) =
          ∑ sig : Fin n, ∑ rho : Fin n, ∑ lam : Fin n,
            coordPartial rho (fun y ↦ ξ y lam) x * Γ x rho μ sig * Γ x sig ν lam := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [h1, h2]
      exact Finset.sum_congr rfl fun sig _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by ring
    have hx1 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          ξ x rho * coordPartial rho (fun y ↦ Γ y lam μ sig) x * Γ x sig ν lam) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          ξ x rho * (coordPartial rho (fun y ↦ Γ y lam μ sig) x * Γ x sig ν lam) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        ξ x rho * coordPartial rho (fun y ↦ Γ y lam μ sig) x * Γ x sig ν lam)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hx2 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          Γ x lam μ sig * (ξ x rho * coordPartial rho (fun y ↦ Γ y sig ν lam) x)) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          ξ x rho * (Γ x lam μ sig * coordPartial rho (fun y ↦ Γ y sig ν lam) x) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        Γ x lam μ sig * (ξ x rho * coordPartial rho (fun y ↦ Γ y sig ν lam) x))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hm1 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          coordPartial μ (fun y ↦ ξ y rho) x * Γ x lam rho sig * Γ x sig ν lam) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          coordPartial μ (fun y ↦ ξ y rho) x * (Γ x lam rho sig * Γ x sig ν lam) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        coordPartial μ (fun y ↦ ξ y rho) x * Γ x lam rho sig * Γ x sig ν lam)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have hn1 : (∑ lam : Fin n, ∑ sig : Fin n, ∑ rho : Fin n,
          Γ x lam μ sig * (coordPartial ν (fun y ↦ ξ y rho) x * Γ x sig rho lam)) =
        ∑ rho : Fin n, ∑ lam : Fin n, ∑ sig : Fin n,
          coordPartial ν (fun y ↦ ξ y rho) x * (Γ x lam μ sig * Γ x sig rho lam) := by
      trans (∑ lam : Fin n, ∑ rho : Fin n, ∑ sig : Fin n,
        Γ x lam μ sig * (coordPartial ν (fun y ↦ ξ y rho) x * Γ x sig rho lam))
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    have ha1 : (∑ lam : Fin n, ∑ sig : Fin n,
          coordPartial μ (coordPartial sig (fun y ↦ ξ y lam)) x * Γ x sig ν lam) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho sig ν * coordPartial μ (coordPartial rho (fun y ↦ ξ y sig)) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun sig _ ↦ by
        rw [hsym x rho ν sig]; ring
    have ha2 : (∑ lam : Fin n, ∑ sig : Fin n,
          Γ x lam μ sig * coordPartial ν (coordPartial lam (fun y ↦ ξ y sig)) x) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho sig μ * coordPartial rho (coordPartial ν (fun y ↦ ξ y sig)) x :=
      Finset.sum_congr rfl fun rho _ ↦ Finset.sum_congr rfl fun sig _ ↦ by
        rw [hsym x rho μ sig, coordPartial_comm ν rho (hξ sig) x]
    rw [hc_int1, hc_int2, hx1, hx2, hm1, hn1, ha1, ha2]; ring
  have hpart_f :
      (∑ lam : Fin n, ∑ sig : Fin n,
        (connectionLieDeriv ξ Γ x lam μ lam * Γ x sig ν sig +
          Γ x lam μ lam * connectionLieDeriv ξ Γ x sig ν sig)) =
      rankTwoExtendedLieDeriv 0 ξ
        (fun y u v ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u lam * Γ y sig v sig) x μ ν +
      ∑ rho : Fin n, ∑ sig : Fin n,
        (Γ x rho rho ν * coordPartial μ (coordPartial sig (fun y ↦ ξ y sig)) x +
          Γ x rho rho μ * coordPartial ν (coordPartial sig (fun y ↦ ξ y sig)) x) := by
    have htr_sym (y : Fin n → ℝ) (u : Fin n) :
        (∑ k : Fin n, Γ y k u k) = ∑ k : Fin n, Γ y k k u :=
      Finset.sum_congr rfl fun k _ ↦ hsym y k u k
    have hL_tr_sym (u : Fin n) :
        (∑ k : Fin n, connectionLieDeriv ξ Γ x k u k) =
          ∑ rho : Fin n, (coordPartial u (coordPartial rho (fun z ↦ ξ z rho)) x +
            ξ x rho * (∑ k : Fin n, coordPartial rho (fun z ↦ Γ z k u k) x) +
            coordPartial u (fun z ↦ ξ z rho) x * (∑ k : Fin n, Γ x k rho k)) := by
      have hsL : ∀ k : Fin n, connectionLieDeriv ξ Γ x k u k = connectionLieDeriv ξ Γ x k k u :=
        fun k ↦ by
          rw [connectionLieDeriv_def, connectionLieDeriv_def, coordPartial_comm u k (hξ k) x]
          congr 1; refine Finset.sum_congr rfl fun rho _ ↦ ?_
          have hfn : (fun z ↦ Γ z k u k) = fun z ↦ Γ z k k u := funext fun z ↦ hsym z k u k
          have e1 : Γ x rho u k = Γ x rho k u := hsym x rho u k
          have e2 : Γ x k rho k = Γ x k k rho := hsym x k rho k
          have e3 : Γ x k u rho = Γ x k rho u := hsym x k u rho
          rw [hfn, e1]
          linear_combination
            coordPartial u (fun z ↦ ξ z rho) x * e2 + coordPartial k (fun z ↦ ξ z rho) x * e3
      simp_rw [hsL]; rw [connectionLieDeriv_trace_sum]
      refine Finset.sum_congr rfl fun rho _ ↦ ?_
      rw [coordPartial_comm rho u (hξ rho) x, htr_sym x rho]
      have hd_s : ∀ k : Fin n,
          coordPartial rho (fun z ↦ Γ z k k u) x = coordPartial rho (fun z ↦ Γ z k u k) x :=
        fun k ↦ by rw [show (fun z ↦ Γ z k k u) = fun z ↦ Γ z k u k from
          funext fun z ↦ hsym z k k u]
      simp_rw [hd_s]
    have hdiff_F : ∀ rho : Fin n,
        coordPartial rho (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ lam * Γ y sig ν sig) x =
          (∑ k : Fin n, coordPartial rho (fun z ↦ Γ z k μ k) x) * (∑ k : Fin n, Γ x k ν k) +
            (∑ k : Fin n, Γ x k μ k) * (∑ k : Fin n, coordPartial rho (fun z ↦ Γ z k ν k) x) := by
      intro rho
      have hprod : (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ lam * Γ y sig ν sig) =
          fun y ↦ (∑ k : Fin n, Γ y k μ k) * (∑ k : Fin n, Γ y k ν k) :=
        funext fun y ↦ by simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [hprod, coordPartial_mul rho (diffAt_sum Finset.univ fun k _ ↦ hdΓ k μ k x)
        (diffAt_sum Finset.univ fun k _ ↦ hdΓ k ν k x),
        coordPartial_sum rho Finset.univ (fun k _ ↦ hdΓ k μ k x),
        coordPartial_sum rho Finset.univ (fun k _ ↦ hdΓ k ν k x)]
    have hlhs_f :
        (∑ lam : Fin n, ∑ sig : Fin n,
          (connectionLieDeriv ξ Γ x lam μ lam * Γ x sig ν sig +
            Γ x lam μ lam * connectionLieDeriv ξ Γ x sig ν sig)) =
        (∑ lam : Fin n, connectionLieDeriv ξ Γ x lam μ lam) * (∑ sig : Fin n, Γ x sig ν sig) +
          (∑ lam : Fin n, Γ x lam μ lam) * (∑ sig : Fin n, connectionLieDeriv ξ Γ x sig ν sig) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hlhs_f, hL_tr_sym μ, hL_tr_sym ν]
    simp_rw [rankTwoExtendedLieDeriv_def, hdiff_F]
    simp only [zero_mul, add_zero, Finset.sum_mul, Finset.mul_sum, add_mul, mul_add,
      Finset.sum_add_distrib]
    have hf1 :
        (∑ k : Fin n, ∑ rho : Fin n,
          coordPartial μ (coordPartial rho (fun z ↦ ξ z rho)) x * Γ x k ν k) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho ν * coordPartial μ (coordPartial sig (fun y ↦ ξ y sig)) x :=
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun sig _ ↦ by
        rw [hsym x k ν k]; ring
    have hf2 :
        (∑ rho : Fin n, ∑ k : Fin n,
          Γ x k μ k * coordPartial ν (coordPartial rho (fun z ↦ ξ z rho)) x) =
        ∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho μ * coordPartial ν (coordPartial sig (fun y ↦ ξ y sig)) x := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun sig _ ↦ by rw [hsym x k μ k]
    have hfx1 :
        (∑ k : Fin n, ∑ rho : Fin n, ∑ j : Fin n,
          ξ x rho * coordPartial rho (fun z ↦ Γ z j μ j) x * Γ x k ν k) =
        ∑ rho : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          ξ x rho * (coordPartial rho (fun z ↦ Γ z j μ j) x * Γ x k ν k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfx2 :
        (∑ rho : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          Γ x j μ j * (ξ x rho * coordPartial rho (fun z ↦ Γ z k ν k) x)) =
        ∑ rho : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          ξ x rho * (Γ x j μ j * coordPartial rho (fun z ↦ Γ z k ν k) x) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfm :
        (∑ k : Fin n, ∑ rho : Fin n, ∑ j : Fin n,
          coordPartial μ (fun z ↦ ξ z rho) x * Γ x j rho j * Γ x k ν k) =
        ∑ rho : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          coordPartial μ (fun y ↦ ξ y rho) x * (Γ x j rho j * Γ x k ν k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hfn_f :
        (∑ rho : Fin n, ∑ k : Fin n, ∑ j : Fin n,
          Γ x j μ j * (coordPartial ν (fun z ↦ ξ z rho) x * Γ x k rho k)) =
        ∑ rho : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          coordPartial ν (fun y ↦ ξ y rho) x * (Γ x j μ j * Γ x k rho k) := by
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hf1, hf2, hfx1, hfx2, hfm, hfn_f]
    ring
  have hcomb :
      rankTwoConnectionLiftVar a b c d e f ξ Γ x μ ν =
        a * (∑ lam : Fin n, coordPartial lam (fun y ↦ connectionLieDeriv ξ Γ y lam μ ν) x) +
        b * (∑ lam : Fin n, coordPartial μ (fun y ↦ connectionLieDeriv ξ Γ y lam lam ν) x) +
        c * (∑ lam : Fin n, coordPartial ν (fun y ↦ connectionLieDeriv ξ Γ y lam μ lam) x) +
        d * (∑ lam : Fin n, ∑ sig : Fin n,
          (connectionLieDeriv ξ Γ x lam μ ν * Γ x sig sig lam +
            Γ x lam μ ν * connectionLieDeriv ξ Γ x sig sig lam)) +
        e * (∑ lam : Fin n, ∑ sig : Fin n,
          (connectionLieDeriv ξ Γ x lam μ sig * Γ x sig ν lam +
            Γ x lam μ sig * connectionLieDeriv ξ Γ x sig ν lam)) +
        f * (∑ lam : Fin n, ∑ sig : Fin n,
          (connectionLieDeriv ξ Γ x lam μ lam * Γ x sig ν sig +
            Γ x lam μ lam * connectionLieDeriv ξ Γ x sig ν sig)) := by
    rw [rankTwoConnectionLiftVar_def]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    ring
  have hlie_lin :
      rankTwoExtendedLieDeriv (a + b + c) ξ (rankTwoConnectionLift a b c d e f Γ) x μ ν =
        a * rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial lam (fun z ↦ Γ z lam u v) y) x μ ν +
        b * rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial u (fun z ↦ Γ z lam lam v) y) x μ ν +
        c * rankTwoExtendedLieDeriv 1 ξ
          (fun y u v ↦ ∑ lam : Fin n, coordPartial v (fun z ↦ Γ z lam u lam) y) x μ ν +
        d * rankTwoExtendedLieDeriv 0 ξ
          (fun y u v ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u v * Γ y sig sig lam) x μ ν +
        e * rankTwoExtendedLieDeriv 0 ξ
          (fun y u v ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u sig * Γ y sig v lam) x μ ν +
        f * rankTwoExtendedLieDeriv 0 ξ
          (fun y u v ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u lam * Γ y sig v sig) x μ ν := by
    simp only [rankTwoExtendedLieDeriv_def]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rho _ ↦ ?_
    have hD_lin (y : Fin n → ℝ) (u v : Fin n) :
        rankTwoConnectionLift a b c d e f Γ y u v =
          a * (∑ lam : Fin n, coordPartial lam (fun z ↦ Γ z lam u v) y) +
          b * (∑ lam : Fin n, coordPartial u (fun z ↦ Γ z lam lam v) y) +
          c * (∑ lam : Fin n, coordPartial v (fun z ↦ Γ z lam u lam) y) +
          d * (∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u v * Γ y sig sig lam) +
          e * (∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u sig * Γ y sig v lam) +
          f * (∑ lam : Fin n, ∑ sig : Fin n, Γ y lam u lam * Γ y sig v sig) := by
      rw [rankTwoConnectionLift_def]
      simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
      ring
    have hd_full :
        coordPartial rho (fun y ↦ rankTwoConnectionLift a b c d e f Γ y μ ν) x =
          a * coordPartial rho (fun y ↦ ∑ lam : Fin n, coordPartial lam (fun z ↦ Γ z lam μ ν) y) x +
          b * coordPartial rho (fun y ↦ ∑ lam : Fin n, coordPartial μ (fun z ↦ Γ z lam lam ν) y) x +
          c * coordPartial rho (fun y ↦ ∑ lam : Fin n, coordPartial ν (fun z ↦ Γ z lam μ lam) y) x +
          d * coordPartial rho
            (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ ν * Γ y sig sig lam) x +
          e * coordPartial rho
            (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ sig * Γ y sig ν lam) x +
          f * coordPartial rho
            (fun y ↦ ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ lam * Γ y sig ν sig) x := by
      have hfn : (fun y ↦ rankTwoConnectionLift a b c d e f Γ y μ ν) = fun y ↦
          ((((a * ∑ lam : Fin n, coordPartial lam (fun z ↦ Γ z lam μ ν) y) +
            b * ∑ lam : Fin n, coordPartial μ (fun z ↦ Γ z lam lam ν) y) +
            c * ∑ lam : Fin n, coordPartial ν (fun z ↦ Γ z lam μ lam) y) +
            d * ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ ν * Γ y sig sig lam) +
            e * ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ sig * Γ y sig ν lam +
            f * ∑ lam : Fin n, ∑ sig : Fin n, Γ y lam μ lam * Γ y sig ν sig :=
        funext fun y ↦ hD_lin y μ ν
      have hda := diffAt_sum Finset.univ fun lam _ ↦ hd2Γ lam lam μ ν x
      have hdb := diffAt_sum Finset.univ fun lam _ ↦ hd2Γ μ lam lam ν x
      have hdc := diffAt_sum Finset.univ fun lam _ ↦ hd2Γ ν lam μ lam x
      have hdd := diffAt_sum Finset.univ fun lam _ ↦
        diffAt_sum Finset.univ fun sig _ ↦ (hdΓ lam μ ν x).fun_mul (hdΓ sig sig lam x)
      have hde := diffAt_sum Finset.univ fun lam _ ↦
        diffAt_sum Finset.univ fun sig _ ↦ (hdΓ lam μ sig x).fun_mul (hdΓ sig ν lam x)
      have hdf := diffAt_sum Finset.univ fun lam _ ↦
        diffAt_sum Finset.univ fun sig _ ↦ (hdΓ lam μ lam x).fun_mul (hdΓ sig ν sig x)
      have hs1 := (hda.const_mul a).fun_add (hdb.const_mul b)
      have hs2 := hs1.fun_add (hdc.const_mul c)
      have hs3 := hs2.fun_add (hdd.const_mul d)
      have hs4 := hs3.fun_add (hde.const_mul e)
      rw [hfn,
        coordPartial_add rho hs4 (hdf.const_mul f),
        coordPartial_add rho hs3 (hde.const_mul e),
        coordPartial_add rho hs2 (hdd.const_mul d),
        coordPartial_add rho hs1 (hdc.const_mul c),
        coordPartial_add rho (hda.const_mul a) (hdb.const_mul b),
        coordPartial_const_mul rho a hda, coordPartial_const_mul rho b hdb,
        coordPartial_const_mul rho c hdc, coordPartial_const_mul rho d hdd,
        coordPartial_const_mul rho e hde, coordPartial_const_mul rho f hdf]
    rw [hd_full, hD_lin x rho ν, hD_lin x μ rho]
    ring
  have hanom_comb :
      a * (∑ rho : Fin n, ∑ sig : Fin n,
          (-Γ x rho μ ν * coordPartial rho (coordPartial sig (fun z ↦ ξ z sig)) x +
            Γ x rho sig ν * coordPartial μ (coordPartial rho (fun z ↦ ξ z sig)) x +
            Γ x rho sig μ * coordPartial rho (coordPartial ν (fun z ↦ ξ z sig)) x)) +
      b * (∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho sig * coordPartial μ (coordPartial ν (fun z ↦ ξ z sig)) x) +
      c * (∑ rho : Fin n, ∑ sig : Fin n,
          Γ x rho rho sig * coordPartial μ (coordPartial ν (fun z ↦ ξ z sig)) x) +
      d * (∑ rho : Fin n, ∑ sig : Fin n,
          (Γ x rho μ ν * coordPartial rho (coordPartial sig (fun y ↦ ξ y sig)) x +
            Γ x rho rho sig * coordPartial μ (coordPartial ν (fun y ↦ ξ y sig)) x)) +
      e * (∑ rho : Fin n, ∑ sig : Fin n,
          (Γ x rho sig ν * coordPartial μ (coordPartial rho (fun y ↦ ξ y sig)) x +
            Γ x rho sig μ * coordPartial rho (coordPartial ν (fun y ↦ ξ y sig)) x)) +
      f * (∑ rho : Fin n, ∑ sig : Fin n,
          (Γ x rho rho ν * coordPartial μ (coordPartial sig (fun y ↦ ξ y sig)) x +
            Γ x rho rho μ * coordPartial ν (coordPartial sig (fun y ↦ ξ y sig)) x)) =
      rankTwoConnectionAnomaly a b c d e f Γ ξ x μ ν := by
    rw [rankTwoConnectionAnomaly_def]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun rho _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun sig _ ↦ by ring
  linear_combination hcomb + a * hpart_a + b * hpart_b μ ν + c * hpart_c +
    d * hpart_d + e * hpart_e + f * hpart_f - hlie_lin + hanom_comb

private lemma coordPartial2_quad_zero {n : ℕ} (sig₀ c₀ a b k : Fin n) :
    coordPartial a (coordPartial b
      (fun y : Fin n → ℝ ↦ if k = sig₀ then (1 / 2 : ℝ) * y c₀ ^ 2 else 0)) 0 =
      if k = sig₀ ∧ a = c₀ ∧ b = c₀ then 1 else 0 := by
  by_cases hk : k = sig₀
  · subst hk
    simp only [↓reduceIte, true_and]
    by_cases hb : b = c₀
    · subst hb
      have hin : coordPartial b (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * y b ^ 2) = fun y ↦ y b := by
        ext y; rw [coordPartial_apply]
        have hfn : (fun s ↦ (1 / 2 : ℝ) * Function.update y b s b ^ 2) =
            fun s ↦ (1 / 2 : ℝ) * s ^ 2 := by ext s; simp
        rw [hfn]
        exact ((((hasDerivAt_id' (y b)).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).deriv
      rw [hin]
      by_cases ha : a = b
      · subst ha
        simp only [and_self, ↓reduceIte, coordPartial_apply]
        have hfn : (fun s ↦ Function.update (0 : Fin n → ℝ) a s a) = id := by ext s; simp
        rw [hfn]; exact (hasDerivAt_id _).deriv
      · simp only [ha, false_and, ↓reduceIte, coordPartial_apply]
        have hfn : (fun s ↦ Function.update (0 : Fin n → ℝ) a s b) = fun _ ↦ 0 := by
          ext s; simp [Ne.symm ha]
        rw [hfn, deriv_const]
    · simp only [hb, and_false, ↓reduceIte]
      have hin : coordPartial b (fun y : Fin n → ℝ ↦ (1 / 2 : ℝ) * y c₀ ^ 2) = fun _ ↦ 0 := by
        ext y; rw [coordPartial_apply]
        have hfn : (fun s ↦ (1 / 2 : ℝ) * Function.update y b s c₀ ^ 2) =
            fun _ ↦ (1 / 2 : ℝ) * y c₀ ^ 2 := by ext s; simp [Ne.symm hb]
        rw [hfn, deriv_const]
      rw [hin, coordPartial_apply, deriv_const]
  · simp only [hk, false_and, ↓reduceIte]
    have hin : coordPartial b (fun _ : Fin n → ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      ext y; rw [coordPartial_apply, deriv_const]
    rw [hin, coordPartial_apply, deriv_const]

/-- **One-dimensional vanishing characterization of `rankTwoConnectionAnomaly`**:
on `ℝ¹`, `rankTwoConnectionAnomaly a b c d e f` vanishes for all smooth `Γ, ξ` if and only if
`a + b + c + 2 * (d + e + f) = 0`. -/
theorem rankTwoConnectionAnomaly_dim_one_eq_zero_iff (a b c d e f : ℝ) :
    (∀ (Γ : (Fin 1 → ℝ) → Fin 1 → Fin 1 → Fin 1 → ℝ) (ξ : (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (x : Fin 1 → ℝ), rankTwoConnectionAnomaly a b c d e f Γ ξ x 0 0 = 0) ↔
      a + b + c + 2 * (d + e + f) = 0 := by
  constructor
  · intro h
    have h0 := h (fun _ _ _ _ ↦ 1) (fun y _ ↦ (1 / 2 : ℝ) * y 0 ^ 2) 0
    rw [rankTwoConnectionAnomaly_def, Fin.sum_univ_one, Fin.sum_univ_one] at h0
    have hp := coordPartial2_quad_zero (n := 1) 0 0 0 0 0
    simp only [and_self, ↓reduceIte] at hp
    rw [hp] at h0
    linarith
  · intro hsum Γ ξ x
    rw [rankTwoConnectionAnomaly_def, Fin.sum_univ_one, Fin.sum_univ_one]
    linear_combination (Γ x 0 0 0 * coordPartial 0 (coordPartial 0 (fun y ↦ ξ y 0)) x) * hsum

/-- **Multidimensional no-go theorem for `rankTwoConnectionAnomaly`** (`n + 2 ≥ 2`):
in dimension at least `2`, `rankTwoConnectionAnomaly a b c d e f Γ ξ` vanishes for all smooth
torsion-free connections `Γ` and smooth vector fields `ξ` **if and only if**
`d = a ∧ e = -a ∧ f = 0 ∧ b + c = -a` (which forces both `a + b + c = 0` and `d + e + f = 0`). -/
theorem rankTwoConnectionAnomaly_eq_zero_iff_of_two_le {n : ℕ} (a b c d e f : ℝ) :
    (∀ (Γ : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ℝ),
      (∀ μ α β, ContDiff ℝ ∞ (fun y ↦ Γ y μ α β)) →
      (∀ y μ α β, Γ y μ α β = Γ y μ β α) →
      ∀ (ξ : (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)),
        (∀ k, ContDiff ℝ ∞ (fun y ↦ ξ y k)) →
        ∀ (x : Fin (n + 2) → ℝ) (μ ν : Fin (n + 2)),
          rankTwoConnectionAnomaly a b c d e f Γ ξ x μ ν = 0) ↔
      (d = a ∧ e = -a ∧ f = 0 ∧ b + c = -a) := by
  constructor
  · intro hvan
    let i0 : Fin (n + 2) := 0
    let i1 : Fin (n + 2) := 1
    have h01 : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [i0, i1, Nat.mod_eq_of_lt (by omega : 1 < n + 2)] at hv
    let ξQ (sig₀ c₀ : Fin (n + 2)) (y : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : ℝ :=
      if k = sig₀ then (1 / 2 : ℝ) * y c₀ ^ 2 else 0
    have hξQ (sig₀ c₀ k : Fin (n + 2)) : ContDiff ℝ ∞ (fun y ↦ ξQ sig₀ c₀ y k) := by
      by_cases hk : k = sig₀
      · simp only [ξQ, hk, ↓reduceIte]
        exact contDiff_const.mul
          ((contDiff_apply ℝ (fun _ : Fin (n + 2) ↦ ℝ) c₀).pow 2)
      · simp only [ξQ, hk, ↓reduceIte]; exact contDiff_const
    -- 1. Evaluate at `Γ^1_{00} = 1`, `ξ^1 = (1/2)(y^1)²`, `(μ, ν) = (0, 0)` -> `-a + d = 0`
    have hd_eq : d = a := by
      let Γ1 : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ℝ :=
        fun _ r u v ↦ if r = i1 ∧ u = i0 ∧ v = i0 then 1 else 0
      have h1 := hvan Γ1 (fun _ _ _ ↦ contDiff_const)
        (fun _ _ u v ↦ by dsimp [Γ1]; by_cases h : u = i0 ∧ v = i0 <;> aesop)
        (ξQ i1 i1) (hξQ i1 i1) 0 i0 i0
      rw [rankTwoConnectionAnomaly_def] at h1; simp_rw [ξQ, coordPartial2_quad_zero] at h1
      rw [Finset.sum_eq_single i1, Finset.sum_eq_single i1] at h1
      · simp only [Γ1, h01, h01.symm, and_self, false_and, and_false, ↓reduceIte] at h1; linarith
      · intro sig _ hsig; simp [hsig]
      · intro hi; exact absurd (Finset.mem_univ i1) hi
      · intro rho _ hrho; refine Finset.sum_eq_zero fun sig _ ↦ ?_
        by_cases hs : sig = i1
        · subst hs; simp [Γ1, hrho, h01]
        · simp [hs]
      · intro hi; exact absurd (Finset.mem_univ i1) hi
    -- 2. Evaluate at `Γ^0_{11} = 1`, `ξ^1 = (1/2)(y^0)²`, `(μ, ν) = (0, 1)` -> `a + e = 0`
    have he_eq : e = -a := by
      let Γ2 : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ℝ :=
        fun _ r u v ↦ if r = i0 ∧ u = i1 ∧ v = i1 then 1 else 0
      have h2 := hvan Γ2 (fun _ _ _ ↦ contDiff_const)
        (fun _ _ u v ↦ by dsimp [Γ2]; by_cases h : u = i1 ∧ v = i1 <;> aesop)
        (ξQ i1 i0) (hξQ i1 i0) 0 i0 i1
      rw [rankTwoConnectionAnomaly_def, hd_eq] at h2; simp_rw [ξQ, coordPartial2_quad_zero] at h2
      rw [Finset.sum_eq_single i0, Finset.sum_eq_single i1] at h2
      · simp only [Γ2, h01, h01.symm, and_self, false_and, and_false, ↓reduceIte] at h2; linarith
      · intro sig _ hsig; simp [hsig]
      · intro hi; exact absurd (Finset.mem_univ i1) hi
      · intro rho _ hrho; refine Finset.sum_eq_zero fun sig _ ↦ ?_
        by_cases hs : sig = i1
        · subst hs; simp [Γ2, hrho, h01, h01.symm]
        · simp [hs]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    -- 3. Evaluate at `Γ^1_{10} = Γ^1_{01} = 1`, `ξ^0 = (1/2)(y^1)²`, `(1, 1)` -> `b + c = -a`
    have hbc_eq : b + c = -a := by
      let Γ3 : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ℝ :=
        fun _ r u v ↦ if r = i1 ∧ ((u = i1 ∧ v = i0) ∨ (u = i0 ∧ v = i1)) then 1 else 0
      have h3 := hvan Γ3 (fun _ _ _ ↦ contDiff_const)
        (fun _ _ _ _ ↦ by dsimp [Γ3]; refine if_congr ?_ rfl rfl; tauto)
        (ξQ i0 i1) (hξQ i0 i1) 0 i1 i1
      rw [rankTwoConnectionAnomaly_def, hd_eq, he_eq] at h3
      simp_rw [ξQ, coordPartial2_quad_zero] at h3
      rw [Finset.sum_eq_single i1, Finset.sum_eq_single i0] at h3
      · simp only [Γ3, h01, h01.symm, true_or, and_self, false_and, and_false, ↓reduceIte] at h3
        linarith
      · intro sig _ hsig; simp [hsig]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
      · intro rho _ hrho; refine Finset.sum_eq_zero fun sig _ ↦ ?_
        by_cases hs : sig = i0
        · subst hs; simp [Γ3, hrho, h01.symm]
        · simp [hs]
      · intro hi; exact absurd (Finset.mem_univ i1) hi
    -- 4. Evaluate at `Γ^0_{00} = 1`, `ξ^0 = (1/2)(y^0)²`, `(μ, ν) = (0, 0)` -> `2 f = 0`
    have hf_eq : f = 0 := by
      let Γ4 : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → Fin (n + 2) → ℝ :=
        fun _ r u v ↦ if r = i0 ∧ u = i0 ∧ v = i0 then 1 else 0
      have h4 := hvan Γ4 (fun _ _ _ ↦ contDiff_const)
        (fun _ _ u v ↦ by dsimp [Γ4]; by_cases h : u = i0 ∧ v = i0 <;> aesop)
        (ξQ i0 i0) (hξQ i0 i0) 0 i0 i0
      have hbca : b + c + a = 0 := by linarith
      rw [rankTwoConnectionAnomaly_def, hd_eq, he_eq, hbca] at h4
      simp_rw [ξQ, coordPartial2_quad_zero] at h4
      rw [Finset.sum_eq_single i0, Finset.sum_eq_single i0] at h4
      · simp only [Γ4, and_self, ↓reduceIte] at h4; linarith
      · intro sig _ hsig; simp [hsig]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
      · intro rho _ hrho; refine Finset.sum_eq_zero fun sig _ ↦ ?_
        by_cases hs : sig = i0
        · subst hs; simp [Γ4, hrho]
        · simp [hs]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    exact ⟨hd_eq, he_eq, hf_eq, hbc_eq⟩
  · rintro ⟨hd, he, hf, hbc⟩ Γ _ _ ξ _ x μ ν
    have hbca : b + c + d = 0 := by linarith
    rw [rankTwoConnectionAnomaly_def, hbca, hd, he, hf]
    refine Finset.sum_eq_zero fun rho _ ↦ Finset.sum_eq_zero fun sig _ ↦ by ring

/-! ### 4. Courant's 1D Affine-Connection Covariant Gelfand–Fuchs Cocycle -/

/-- Third-order covariant circle differential operator `(∂ - Γ) ∂ (∂ + Γ) η`. -/
noncomputable def covariantCircleOp (Γ η : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun s ↦ deriv (fun u ↦ deriv η u + Γ u * η u) s) x -
    Γ x * deriv (fun u ↦ deriv η u + Γ u * η u) x

theorem covariantCircleOp_def (Γ η : ℝ → ℝ) (x : ℝ) :
    covariantCircleOp Γ η x =
      deriv (fun s ↦ deriv (fun u ↦ deriv η u + Γ u * η u) s) x -
        Γ x * deriv (fun u ↦ deriv η u + Γ u * η u) x := by rfl

/-- Smooth circle vector field `θ ↦ connectionMiura Γ θ` (`Γ' - (1/2) Γ²`) induced by a smooth
`2π`-periodic connection `Γ`. -/
noncomputable def connectionMiuraVect (Γ : LieAlgebra.Virasoro.SmoothCircleVect) :
    LieAlgebra.Virasoro.SmoothCircleVect where
  toFun := connectionMiura Γ
  contDiff := by
    have hfn : connectionMiura Γ = fun θ ↦ deriv Γ θ - (1 / 2 : ℝ) * Γ θ ^ 2 :=
      funext (connectionMiura_def Γ)
    rw [hfn]
    exact Γ.contDiff_deriv.sub (contDiff_const.mul (Γ.contDiff.pow 2))
  periodic θ := by
    rw [connectionMiura_def, connectionMiura_def, Γ.periodic_deriv θ, Γ.periodic θ]

@[simp, grind =]
theorem connectionMiuraVect_apply (Γ : LieAlgebra.Virasoro.SmoothCircleVect) (θ : ℝ) :
    connectionMiuraVect Γ θ = connectionMiura Γ θ := by rfl

/-- Courant's affine-connection covariant Gelfand–Fuchs 2-cocycle on `SmoothCircleVect`:
`c_Γ(ξ, η) = (1 / 4π) ∫_0^{2π} (ξ (∂ - Γ) ∂ (∂ + Γ) η - η (∂ - Γ) ∂ (∂ + Γ) ξ) dθ`. -/
noncomputable def covariantGelfandFuchsCocycle
    (Γ ξ η : LieAlgebra.Virasoro.SmoothCircleVect) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (ξ θ * covariantCircleOp Γ η θ - η θ * covariantCircleOp Γ ξ θ)

theorem covariantGelfandFuchsCocycle_def
    (Γ ξ η : LieAlgebra.Virasoro.SmoothCircleVect) :
    covariantGelfandFuchsCocycle Γ ξ η =
      (1 / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (ξ θ * covariantCircleOp Γ η θ - η θ * covariantCircleOp Γ ξ θ) := by rfl

private lemma skew_covariantCircleOp_eq (Γ ξ η : LieAlgebra.Virasoro.SmoothCircleVect) (θ : ℝ) :
    ξ θ * covariantCircleOp Γ η θ - η θ * covariantCircleOp Γ ξ θ =
      (ξ θ * iteratedDeriv 3 η θ - iteratedDeriv 3 ξ θ * η θ) +
        2 * connectionMiura Γ θ * ⁅ξ, η⁆ θ := by
  have hexp (u : LieAlgebra.Virasoro.SmoothCircleVect) :
      covariantCircleOp Γ u θ =
        iteratedDeriv 3 u θ + (2 * deriv Γ θ - Γ θ ^ 2) * deriv u θ +
          (deriv (deriv Γ) θ - Γ θ * deriv Γ θ) * u θ := by
    have hd1 : deriv (fun s ↦ deriv u s + Γ s * u s) =
        fun s ↦ iteratedDeriv 2 u s + (deriv Γ s * u s + Γ s * deriv u s) := by
      ext s
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (((u.contDiff_deriv.differentiable (by simp) s).hasDerivAt).fun_add
        (((Γ.differentiable s).hasDerivAt).fun_mul ((u.differentiable s).hasDerivAt))).deriv
    have hd2 : deriv (fun s ↦ iteratedDeriv 2 u s + (deriv Γ s * u s + Γ s * deriv u s)) θ =
        iteratedDeriv 3 u θ + ((deriv (deriv Γ) θ * u θ + deriv Γ θ * deriv u θ) +
          (deriv Γ θ * deriv u θ + Γ θ * iteratedDeriv 2 u θ)) := by
      have hu3 : HasDerivAt (iteratedDeriv 2 u) (iteratedDeriv 3 u θ) θ := by
        rw [show iteratedDeriv 3 u θ = deriv (iteratedDeriv 2 u) θ from
          congrFun iteratedDeriv_succ θ]
        exact ((u.contDiff_iteratedDeriv 2).differentiable (by simp) θ).hasDerivAt
      have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u θ) θ := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact (u.contDiff_deriv.differentiable (by simp) θ).hasDerivAt
      exact (hu3.fun_add
        ((((Γ.contDiff_deriv.differentiable (by simp) θ).hasDerivAt).fun_mul
          (u.differentiable θ).hasDerivAt).fun_add
        (((Γ.differentiable θ).hasDerivAt).fun_mul hu2))).deriv
    rw [covariantCircleOp_def, hd1, hd2]
    ring
  rw [hexp η, hexp ξ, connectionMiura_def, LieAlgebra.Virasoro.SmoothCircleVect.lie_apply]
  ring

/-- **Courant decomposition of `covariantGelfandFuchsCocycle`**:
`c_Γ(ξ, η) = c_GF(ξ, η) + (1 / 2π) ∫_0^{2π} Σ(Γ)(θ) [ξ, η](θ) dθ`. -/
theorem covariantGelfandFuchsCocycle_eq_add_miura_pairing
    (Γ ξ η : LieAlgebra.Virasoro.SmoothCircleVect) :
    covariantGelfandFuchsCocycle Γ ξ η =
      LieAlgebra.Virasoro.gelfandFuchsCocycle ξ η +
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          connectionMiura Γ θ * ⁅ξ, η⁆ θ := by
  rw [covariantGelfandFuchsCocycle_def, LieAlgebra.Virasoro.gelfandFuchsCocycle_eq_skew_integral]
  have hi1 : IntervalIntegrable
      (fun θ ↦ ξ θ * iteratedDeriv 3 η θ - iteratedDeriv 3 ξ θ * η θ)
      volume 0 (2 * Real.pi) :=
    ((ξ.continuous.mul (η.contDiff_iteratedDeriv 3).continuous).sub
      ((ξ.contDiff_iteratedDeriv 3).continuous.mul η.continuous)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ ↦ 2 * connectionMiura Γ θ * ⁅ξ, η⁆ θ)
      volume 0 (2 * Real.pi) :=
    ((continuous_const.mul (connectionMiuraVect Γ).continuous).mul
      ⁅ξ, η⁆.continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun θ _ ↦ skew_covariantCircleOp_eq Γ ξ η θ,
    intervalIntegral.integral_add hi1 hi2]
  have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi), 2 * connectionMiura Γ θ * ⁅ξ, η⁆ θ) =
      2 * ∫ θ in (0 : ℝ)..(2 * Real.pi), connectionMiura Γ θ * ⁅ξ, η⁆ θ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hpull]
  ring

/-- **Kirillov-form realization of `covariantGelfandFuchsCocycle`**:
`c_Γ(ξ, η)` equals the centrally extended Virasoro pairing of `(connectionMiura Γ, 1)` against
`⁅(ξ, 0), (η, 0)⁆`, while `c_Γ(ξ, η) - c_GF(ξ, η)` equals the centerless pairing at
`(connectionMiura Γ, 0)`. -/
theorem covariantGelfandFuchsCocycle_eq_kirillov
    (Γ ξ η : LieAlgebra.Virasoro.SmoothCircleVect) :
    covariantGelfandFuchsCocycle Γ ξ η =
      LieAlgebra.Virasoro.smoothPairing ⟨connectionMiuraVect Γ, 1⟩
        ⁅LieAlgebra.Virasoro.SmoothVirasoro.mk ξ 0,
          LieAlgebra.Virasoro.SmoothVirasoro.mk η 0⁆ ∧
    covariantGelfandFuchsCocycle Γ ξ η - LieAlgebra.Virasoro.gelfandFuchsCocycle ξ η =
      LieAlgebra.Virasoro.smoothPairing ⟨connectionMiuraVect Γ, 0⟩
        ⁅LieAlgebra.Virasoro.SmoothVirasoro.mk ξ 0,
          LieAlgebra.Virasoro.SmoothVirasoro.mk η 0⁆ := by
  rw [covariantGelfandFuchsCocycle_eq_add_miura_pairing,
    LieAlgebra.Virasoro.smoothPairing_def, LieAlgebra.Virasoro.smoothPairing_def]
  simp only [LieAlgebra.Virasoro.SmoothVirasoro.lie_central,
    LieAlgebra.Virasoro.SmoothVirasoro.lie_vect, connectionMiuraVect_apply, one_mul, zero_mul,
    zero_add]
  exact ⟨trivial, by ring⟩

/-- **Jacobi 2-cocycle identity for `covariantGelfandFuchsCocycle`**. -/
theorem covariantGelfandFuchsCocycle_jacobi
    (Γ ξ η ζ : LieAlgebra.Virasoro.SmoothCircleVect) :
    covariantGelfandFuchsCocycle Γ ⁅ξ, η⁆ ζ +
      covariantGelfandFuchsCocycle Γ ⁅η, ζ⁆ ξ +
      covariantGelfandFuchsCocycle Γ ⁅ζ, ξ⁆ η = 0 := by
  rw [covariantGelfandFuchsCocycle_eq_add_miura_pairing Γ ⁅ξ, η⁆ ζ,
    covariantGelfandFuchsCocycle_eq_add_miura_pairing Γ ⁅η, ζ⁆ ξ,
    covariantGelfandFuchsCocycle_eq_add_miura_pairing Γ ⁅ζ, ξ⁆ η]
  have hj_gf := LieAlgebra.Virasoro.gelfandFuchsCocycle_jacobi ξ η ζ
  have hint (u : LieAlgebra.Virasoro.SmoothCircleVect) :
      IntervalIntegrable (fun θ ↦ connectionMiura Γ θ * u θ) volume 0 (2 * Real.pi) :=
    ((connectionMiuraVect Γ).continuous.mul u.continuous).intervalIntegrable _ _
  have hsum_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), connectionMiura Γ θ * ⁅⁅ξ, η⁆, ζ⁆ θ) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), connectionMiura Γ θ * ⁅⁅η, ζ⁆, ξ⁆ θ) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), connectionMiura Γ θ * ⁅⁅ζ, ξ⁆, η⁆ θ) = 0 := by
    rw [← intervalIntegral.integral_add (hint ⁅⁅ξ, η⁆, ζ⁆) (hint ⁅⁅η, ζ⁆, ξ⁆),
      ← intervalIntegral.integral_add ((hint ⁅⁅ξ, η⁆, ζ⁆).add (hint ⁅⁅η, ζ⁆, ξ⁆))
        (hint ⁅⁅ζ, ξ⁆, η⁆)]
    have hjac (θ : ℝ) : ⁅⁅ξ, η⁆, ζ⁆ θ + ⁅⁅η, ζ⁆, ξ⁆ θ + ⁅⁅ζ, ξ⁆, η⁆ θ = 0 := by
      have hl := congrArg (fun v : LieAlgebra.Virasoro.SmoothCircleVect ↦ v θ) (leibniz_lie ξ η ζ)
      have hs1 := congrArg (fun v : LieAlgebra.Virasoro.SmoothCircleVect ↦ v θ) (lie_skew ξ ⁅η, ζ⁆)
      have hs2 : ⁅ζ, ξ⁆ = -⁅ξ, ζ⁆ := by rw [← lie_skew]
      have hs3 : ⁅⁅ζ, ξ⁆, η⁆ θ = ⁅η, ⁅ξ, ζ⁆⁆ θ := by rw [hs2, neg_lie, ← lie_skew, neg_neg]
      simp only [LieAlgebra.Virasoro.SmoothCircleVect.add_apply,
        LieAlgebra.Virasoro.SmoothCircleVect.neg_apply] at hl hs1
      linarith
    convert intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 2 * Real.pi) using 2
    ext θ; linear_combination connectionMiura Γ θ * hjac θ
  linear_combination hj_gf + (1 / (2 * Real.pi)) * hsum_int

end ProjectiveGeometry
