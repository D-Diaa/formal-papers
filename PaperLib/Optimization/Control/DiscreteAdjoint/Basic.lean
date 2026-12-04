module

public import PaperLib.Optimization.Control.DiscreteMaximumPrinciple
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-!
# First-Order Discrete-Time Adjoint Calculus and Pontryagin Gradient

This module develops the first-order adjoint sensitivity and gradient calculus for finite-horizon
discrete-time nonlinear optimal control problems on real Hilbert spaces, built on top of
`PaperLib.Dynamics.stateRollout` and `Dynamics.extendFinControl`:

1. **Finite-horizon trajectory and cost**: `PaperLib.Dynamics.finiteHorizonTrajectory` and
   `PaperLib.Dynamics.discreteCost` with `@[simp]` evaluation and strict-causality lemmas.
2. **Discrete inner-product Hamiltonian and backward costates**:
   `PaperLib.Dynamics.discreteInnerHamiltonian`,
   `PaperLib.Dynamics.discreteInnerHamiltonian_eq_discreteHamiltonian`,
   `PaperLib.Dynamics.discreteHamiltonianStateGrad`,
   `PaperLib.Dynamics.discreteHamiltonianControlGrad`,
   `PaperLib.Dynamics.discreteHamiltonianControlDeriv`, and `PaperLib.Dynamics.discreteCostate`
   with terminal condition `λ (N + 1) = 0` and backward recurrence `λ k = Ψ_k(x_k, u_k, λ_{k+1})`.
3. **Adjoint gradient theorem**: `PaperLib.Dynamics.hasFDerivAt_finiteHorizonTrajectory` and
   `PaperLib.Dynamics.hasFDerivAt_discreteCost_adjoint` over arbitrary real Hilbert spaces `E` and
   `U`, together with Euclidean specializations
   `PaperLib.Dynamics.hasGradientAt_discreteCost_euclidean` (`U = ℝ`) and
   `PaperLib.Dynamics.hasGradientAt_discreteCost_euclidean_prod`
   (`U = EuclideanSpace ℝ (Fin m)`).

## Main declarations

- `PaperLib.Dynamics.extendFinControl_apply_fin`, `PaperLib.Dynamics.finiteHorizonTrajectory`,
  `PaperLib.Dynamics.discreteCost`
- `PaperLib.Dynamics.discreteInnerHamiltonian`,
  `PaperLib.Dynamics.discreteInnerHamiltonian_eq_discreteHamiltonian`,
  `PaperLib.Dynamics.discreteHamiltonianStateGrad`,
  `PaperLib.Dynamics.discreteHamiltonianControlGrad`,
  `PaperLib.Dynamics.discreteHamiltonianControlDeriv`, `PaperLib.Dynamics.discreteCostate`
- `PaperLib.Dynamics.stateVariationMap`, `PaperLib.Dynamics.hasFDerivAt_finiteHorizonTrajectory`,
  `PaperLib.Dynamics.hasFDerivAt_discreteCost_adjoint`,
  `PaperLib.Dynamics.hasGradientAt_discreteCost_euclidean`,
  `PaperLib.Dynamics.gradient_discreteCost_euclidean_apply`,
  `PaperLib.Dynamics.euclideanProdToSeq`,
  `PaperLib.Dynamics.hasGradientAt_discreteCost_euclidean_prod`

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, Boston, 1997,
  `doi:10.1007/978-0-8176-4755-1`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer, New York, 2000, `doi:10.1007/978-1-4612-1394-9`.
- A. Griewank and A. Walther, *Evaluating Derivatives: Principles and Techniques of Algorithmic
  Differentiation*, 2nd ed., SIAM, Philadelphia, 2008, `doi:10.1137/1.9780898717761`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, New York, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Dynamics Filter Set

namespace PaperLib.Dynamics

/-! ### 1. Finite-Horizon Trajectory and Cost -/

section FiniteHorizon

/-- Evaluating `Dynamics.extendFinControl` at a `Fin T` index recovers `u k`. -/
lemma extendFinControl_apply_fin {U : Type*} [Zero U] {T : ℕ} (u : Fin T → U)
    (k : Fin T) :
    extendFinControl u k = u k :=
  extendFinControl_apply_of_lt u k.isLt

/-- Rolled-out discrete-time state trajectory for a finite control sequence `u : Fin (N + 1) → U`
starting at `x₀ : S`. -/
@[expose]
def finiteHorizonTrajectory {S U : Type*} [Zero U] (N : ℕ) (f : ℕ → S → U → S)
    (x₀ : S) (u : Fin (N + 1) → U) (k : ℕ) : S :=
  stateRollout f x₀ (extendFinControl u) k

lemma finiteHorizonTrajectory_def {S U : Type*} [Zero U] (N : ℕ) (f : ℕ → S → U → S)
    (x₀ : S) (u : Fin (N + 1) → U) :
    finiteHorizonTrajectory N f x₀ u = stateRollout f x₀ (extendFinControl u) :=
  rfl

@[simp, grind =]
lemma finiteHorizonTrajectory_zero {S U : Type*} [Zero U] (N : ℕ) (f : ℕ → S → U → S)
    (x₀ : S) (u : Fin (N + 1) → U) :
    finiteHorizonTrajectory N f x₀ u 0 = x₀ :=
  rfl

@[simp, grind =]
lemma finiteHorizonTrajectory_succ_of_lt {S U : Type*} [Zero U] (N : ℕ)
    (f : ℕ → S → U → S) (x₀ : S) (u : Fin (N + 1) → U) {k : ℕ} (hk : k < N + 1) :
    finiteHorizonTrajectory N f x₀ u (k + 1) =
      f k (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) := by
  simp [finiteHorizonTrajectory, extendFinControl_apply_of_lt u hk]

lemma finiteHorizonTrajectory_succ_fin {S U : Type*} [Zero U] (N : ℕ)
    (f : ℕ → S → U → S) (x₀ : S) (u : Fin (N + 1) → U) (k : Fin (N + 1)) :
    finiteHorizonTrajectory N f x₀ u (k + 1) =
      f k (finiteHorizonTrajectory N f x₀ u k) (u k) :=
  finiteHorizonTrajectory_succ_of_lt N f x₀ u k.isLt

/-- Strict causality of `finiteHorizonTrajectory` up to step `k ≤ N + 1`. -/
theorem finiteHorizonTrajectory_congr {S U : Type*} [Zero U] {N : ℕ}
    {f₁ f₂ : ℕ → S → U → S} {x₀ : S} {u₁ u₂ : Fin (N + 1) → U} {k : ℕ}
    (hk : k ≤ N + 1) (hf : ∀ t < k, f₁ t = f₂ t)
    (hu : ∀ t (ht : t < k), u₁ ⟨t, lt_of_lt_of_le ht hk⟩ = u₂ ⟨t, lt_of_lt_of_le ht hk⟩) :
    finiteHorizonTrajectory N f₁ x₀ u₁ k = finiteHorizonTrajectory N f₂ x₀ u₂ k := by
  refine stateRollout_congr hf fun t ht ↦ ?_
  have htN : t < N + 1 := lt_of_lt_of_le ht hk
  simp only [extendFinControl_apply_of_lt _ htN]
  exact hu t ht

/-- Finite-horizon Lagrange cost `∑ k : Fin (N + 1), L k (x_k) (u_k)`. -/
@[expose]
def discreteCost {S U : Type*} [Zero U] (N : ℕ) (L : ℕ → S → U → ℝ)
    (f : ℕ → S → U → S) (x₀ : S) (u : Fin (N + 1) → U) : ℝ :=
  ∑ k : Fin (N + 1), L k (finiteHorizonTrajectory N f x₀ u k) (u k)

lemma discreteCost_def {S U : Type*} [Zero U] (N : ℕ) (L : ℕ → S → U → ℝ)
    (f : ℕ → S → U → S) (x₀ : S) (u : Fin (N + 1) → U) :
    discreteCost N L f x₀ u =
      ∑ k : Fin (N + 1), L k (finiteHorizonTrajectory N f x₀ u k) (u k) :=
  rfl

@[simp, grind =]
lemma discreteCost_apply {S U : Type*} [Zero U] (N : ℕ) (L : ℕ → S → U → ℝ)
    (f : ℕ → S → U → S) (x₀ : S) (u : Fin (N + 1) → U) :
    discreteCost N L f x₀ u =
      ∑ k : Fin (N + 1), L k (finiteHorizonTrajectory N f x₀ u k) (u k) :=
  rfl

end FiniteHorizon

/-! ### 2. Discrete Pontryagin Hamiltonian and Backward Costates -/

section HamiltonianAndCostate

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner-product discrete-time Pontryagin Hamiltonian `L k x u + ⟪lam, f k x u⟫_ℝ`. -/
@[expose]
def discreteInnerHamiltonian (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam : E) : ℝ :=
  L k x u + inner ℝ lam (f k x u)

lemma discreteInnerHamiltonian_def (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E) (k : ℕ) :
    discreteInnerHamiltonian L f k = fun x u lam ↦ L k x u + inner ℝ lam (f k x u) :=
  rfl

@[simp, grind =]
lemma discreteInnerHamiltonian_apply (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam : E) :
    discreteInnerHamiltonian L f k x u lam = L k x u + inner ℝ lam (f k x u) :=
  rfl

/-- Compatibility of `discreteInnerHamiltonian` with the dual-space Hamiltonian
`Dynamics.discreteHamiltonian` via the Riesz dual functional `innerSL ℝ lam`. -/
lemma discreteInnerHamiltonian_eq_discreteHamiltonian (L : ℕ → E → U → ℝ)
    (f : ℕ → E → U → E) (k : ℕ) (x : E) (u : U) (lam : E) :
    discreteInnerHamiltonian L f k x u lam =
      discreteHamiltonian L f k x u (innerSL ℝ lam) := by
  simp [discreteInnerHamiltonian_apply, discreteHamiltonian_apply]

/-- State Riesz gradient `Ψ_k(x, u, λ) = ∇_x H_k(x, u, λ)` in `E`. -/
@[expose]
def discreteHamiltonianStateGrad [CompleteSpace E]
    (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E) (k : ℕ) (x : E) (u : U) (lam : E) : E :=
  gradient (fun y ↦ discreteInnerHamiltonian L f k y u lam) x

lemma discreteHamiltonianStateGrad_def [CompleteSpace E]
    (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E) (k : ℕ) (x : E) (u : U) (lam : E) :
    discreteHamiltonianStateGrad L f k x u lam =
      gradient (fun y ↦ discreteInnerHamiltonian L f k y u lam) x :=
  rfl

@[simp, grind =]
lemma discreteHamiltonianStateGrad_apply [CompleteSpace E]
    (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E) (k : ℕ) (x : E) (u : U) (lam : E) :
    discreteHamiltonianStateGrad L f k x u lam =
      gradient (fun y ↦ discreteInnerHamiltonian L f k y u lam) x :=
  rfl

/-- At zero costate `λ = 0`, `discreteHamiltonianStateGrad` reduces to `∇_x L_k(x, u)`. -/
lemma discreteHamiltonianStateGrad_zero_costate [CompleteSpace E]
    (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E) (k : ℕ) (x : E) (u : U) :
    discreteHamiltonianStateGrad L f k x u 0 = gradient (fun y ↦ L k y u) x := by
  simp

/-- Control Riesz gradient `Φ_k(x, u, λ) = ∇_u H_k(x, u, λ)` in `U`. -/
@[expose]
def discreteHamiltonianControlGrad [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam : E) : U :=
  gradient (fun v ↦ discreteInnerHamiltonian L f k x v lam) u

lemma discreteHamiltonianControlGrad_def [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam : E) :
    discreteHamiltonianControlGrad L f k x u lam =
      gradient (fun v ↦ discreteInnerHamiltonian L f k x v lam) u :=
  rfl

@[simp, grind =]
lemma discreteHamiltonianControlGrad_apply [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CompleteSpace U] (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam : E) :
    discreteHamiltonianControlGrad L f k x u lam =
      gradient (fun v ↦ discreteInnerHamiltonian L f k x v lam) u :=
  rfl

/-- Scalar control partial derivative `∂H_k/∂u(x, u, λ)` when `U = ℝ`. -/
@[expose]
def discreteHamiltonianControlDeriv (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) (x : E) (u : ℝ) (lam : E) : ℝ :=
  deriv (fun v ↦ discreteInnerHamiltonian L f k x v lam) u

lemma discreteHamiltonianControlDeriv_def (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) (x : E) (u : ℝ) (lam : E) :
    discreteHamiltonianControlDeriv L f k x u lam =
      deriv (fun v ↦ discreteInnerHamiltonian L f k x v lam) u :=
  rfl

@[simp, grind =]
lemma discreteHamiltonianControlDeriv_apply (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) (x : E) (u : ℝ) (lam : E) :
    discreteHamiltonianControlDeriv L f k x u lam =
      deriv (fun v ↦ discreteInnerHamiltonian L f k x v lam) u :=
  rfl

/-- Equivalence between `discreteHamiltonianControlGrad` and `discreteHamiltonianControlDeriv`
for scalar controls `U = ℝ`. -/
lemma discreteHamiltonianControlGrad_eq_deriv (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) (x : E) (u : ℝ) (lam : E) :
    discreteHamiltonianControlGrad L f k x u lam =
      discreteHamiltonianControlDeriv L f k x u lam :=
  gradient_eq_deriv'

/-- Backward discrete-time costate sequence `λ_k` satisfying `λ (N + 1) = 0` and
`λ k = discreteHamiltonianStateGrad L f k (x_k) (u_k) (λ (k + 1))` for `k ≤ N`. -/
@[expose]
def discreteCostate [CompleteSpace E] [Zero U]
    (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u : Fin (N + 1) → U) (k : ℕ) : E :=
  if k ≤ N + 1 then
    Nat.rec (motive := fun _ ↦ E) 0
      (fun d prev ↦
        if _ : d ≤ N then
          discreteHamiltonianStateGrad L f (N - d)
            (finiteHorizonTrajectory N f x₀ u (N - d))
            (u ⟨N - d, by omega⟩) prev
        else 0)
      (N + 1 - k)
  else 0

lemma discreteCostate_def [CompleteSpace E] [Zero U]
    (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u : Fin (N + 1) → U) (k : ℕ) :
    discreteCostate N L f x₀ u k =
      if k ≤ N + 1 then
        Nat.rec (motive := fun _ ↦ E) 0
          (fun d prev ↦
            if _ : d ≤ N then
              discreteHamiltonianStateGrad L f (N - d)
                (finiteHorizonTrajectory N f x₀ u (N - d))
                (u ⟨N - d, by omega⟩) prev
            else 0)
          (N + 1 - k)
      else 0 :=
  rfl

@[simp, grind =]
lemma discreteCostate_terminal [CompleteSpace E] [Zero U]
    (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u : Fin (N + 1) → U) :
    discreteCostate N L f x₀ u (N + 1) = 0 := by
  simp [discreteCostate]

@[simp, grind =]
lemma discreteCostate_of_gt [CompleteSpace E] [Zero U]
    (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u : Fin (N + 1) → U) {k : ℕ} (hk : N + 1 < k) :
    discreteCostate N L f x₀ u k = 0 := by
  simp [discreteCostate, Nat.not_le.mpr hk]

/-- Backward difference equation satisfied by `discreteCostate` for every stage `k ≤ N`. -/
lemma discreteCostate_step [CompleteSpace E] [Zero U]
    (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u : Fin (N + 1) → U) {k : ℕ} (hk : k ≤ N) :
    discreteCostate N L f x₀ u k =
      discreteHamiltonianStateGrad L f k
        (finiteHorizonTrajectory N f x₀ u k)
        (u ⟨k, Nat.lt_succ_of_le hk⟩)
        (discreteCostate N L f x₀ u (k + 1)) := by
  have hk1 : k ≤ N + 1 := Nat.le_succ_of_le hk
  have hk1' : k + 1 ≤ N + 1 := Nat.succ_le_succ hk
  have hsub : N + 1 - k = (N - k) + 1 := by omega
  have hsub' : N + 1 - (k + 1) = N - k := by omega
  have hrev : N - (N - k) = k := Nat.sub_sub_self hk
  have hd : N - k ≤ N := Nat.sub_le N k
  simp only [discreteCostate, ite_eq_left hk1, ite_eq_left hk1', hsub, hsub']
  rw [dite_eq_left hd]
  simp_rw [hrev]

lemma discreteCostate_step_fin [CompleteSpace E] [Zero U]
    (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u : Fin (N + 1) → U) (k : Fin (N + 1)) :
    discreteCostate N L f x₀ u k =
      discreteHamiltonianStateGrad L f k
        (finiteHorizonTrajectory N f x₀ u k)
        (u k)
        (discreteCostate N L f x₀ u (k + 1)) := by
  simpa using discreteCostate_step N L f x₀ u (Nat.lt_succ_iff.mp k.isLt)

end HamiltonianAndCostate

/-! ### 3. First-Order Trajectory Sensitivity and Adjoint Gradient Theorem -/

section FirstOrderAdjoint

section TrajectoryVariation

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Linearized first-order state variation operator `δu ↦ δx_k` along the rolled-out trajectory
from initial state `x₀` and control `u`. -/
@[expose]
def stateVariationMap (N : ℕ) (f : ℕ → E → U → E) (x₀ : E) (u : Fin (N + 1) → U) :
    ℕ → (Fin (N + 1) → U) →L[ℝ] E
  | 0 => 0
  | k + 1 =>
    if hk : k < N + 1 then
      let xk := finiteHorizonTrajectory N f x₀ u k
      (fderiv ℝ (fun y ↦ f k y (u ⟨k, hk⟩)) xk).comp (stateVariationMap N f x₀ u k) +
        (fderiv ℝ (fun v ↦ f k xk v) (u ⟨k, hk⟩)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) ⟨k, hk⟩)
    else 0

@[simp, grind =]
lemma stateVariationMap_zero (N : ℕ) (f : ℕ → E → U → E) (x₀ : E) (u : Fin (N + 1) → U) :
    stateVariationMap N f x₀ u 0 = 0 :=
  rfl

lemma stateVariationMap_succ_of_lt (N : ℕ) (f : ℕ → E → U → E) (x₀ : E)
    (u : Fin (N + 1) → U) {k : ℕ} (hk : k < N + 1) :
    stateVariationMap N f x₀ u (k + 1) =
      (fderiv ℝ (fun y ↦ f k y (u ⟨k, hk⟩)) (finiteHorizonTrajectory N f x₀ u k)).comp
          (stateVariationMap N f x₀ u k) +
        (fderiv ℝ (fun v ↦ f k (finiteHorizonTrajectory N f x₀ u k) v) (u ⟨k, hk⟩)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) ⟨k, hk⟩) :=
  dite_eq_left hk

private lemma hasFDerivAt_prod_uncurry {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {g : A → B → C} {x₀ : A} {y₀ : B}
    (hg : DifferentiableAt ℝ (fun p : A × B ↦ g p.1 p.2) (x₀, y₀)) :
    HasFDerivAt (fun p : A × B ↦ g p.1 p.2)
      ((fderiv ℝ (fun x ↦ g x y₀) x₀).comp (.fst ℝ A B) +
        (fderiv ℝ (fun y ↦ g x₀ y) y₀).comp (.snd ℝ A B))
      (x₀, y₀) := by
  have hin1 : HasFDerivAt (fun x : A ↦ (x, y₀)) (.inl ℝ A B) x₀ :=
    ((hasFDerivAt_id (𝕜 := ℝ) x₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) y₀ x₀)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ by simp)
  have h1 : HasFDerivAt (fun x ↦ g x y₀)
      ((fderiv ℝ (fun p : A × B ↦ g p.1 p.2) (x₀, y₀)).comp (.inl ℝ A B)) x₀ := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp x₀ hin1
  have hin2 : HasFDerivAt (fun y : B ↦ (x₀, y)) (.inr ℝ A B) y₀ :=
    ((hasFDerivAt_const (𝕜 := ℝ) x₀ y₀).prodMk (hasFDerivAt_id (𝕜 := ℝ) y₀)).congr_fderiv
      (ContinuousLinearMap.ext fun dy ↦ by simp)
  have h2 : HasFDerivAt (fun y ↦ g x₀ y)
      ((fderiv ℝ (fun p : A × B ↦ g p.1 p.2) (x₀, y₀)).comp (.inr ℝ A B)) y₀ := by
    simpa [Function.comp_def] using hg.hasFDerivAt.comp y₀ hin2
  rw [h1.fderiv, h2.fderiv]
  refine hg.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_)
  simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]

/-- Fréchet differentiability of the rolled-out trajectory `u ↦ x_k(u)` for `k ≤ N + 1`. -/
theorem hasFDerivAt_finiteHorizonTrajectory (N : ℕ) (f : ℕ → E → U → E) (x₀ : E)
    (u₀ : Fin (N + 1) → U)
    (hf : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × U ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀ k, u₀ k)) :
    ∀ k : ℕ, k ≤ N + 1 →
      HasFDerivAt (fun u ↦ finiteHorizonTrajectory N f x₀ u k)
        (stateVariationMap N f x₀ u₀ k) u₀ := by
  intro k hk
  induction k with
  | zero =>
    simpa [finiteHorizonTrajectory_zero, stateVariationMap_zero] using hasFDerivAt_const x₀ u₀
  | succ k ih =>
    have hk_lt : k < N + 1 := hk
    have hk_le : k ≤ N + 1 := Nat.le_of_lt hk_lt
    have ihk := ih hk_le
    let kFin : Fin (N + 1) := ⟨k, hk_lt⟩
    have hproj : HasFDerivAt (fun u : Fin (N + 1) → U ↦ u kFin)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) kFin) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) kFin).hasFDerivAt
    have hcomp := (hasFDerivAt_prod_uncurry (hf kFin)).comp u₀ (ihk.prodMk hproj)
    have heq : (fun u ↦ finiteHorizonTrajectory N f x₀ u (k + 1)) =
        fun u ↦ f kFin (finiteHorizonTrajectory N f x₀ u k) (u kFin) := by
      ext u
      exact finiteHorizonTrajectory_succ_of_lt N f x₀ u hk_lt
    rw [heq, stateVariationMap_succ_of_lt N f x₀ u₀ hk_lt]
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ by simp [kFin])

end TrajectoryVariation

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

omit [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] in
private lemma inner_costate_hamiltonianStateGrad (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam dx : E)
    (hL : DifferentiableAt ℝ (fun y ↦ L k y u) x)
    (hf : DifferentiableAt ℝ (fun y ↦ f k y u) x) :
    inner ℝ (discreteHamiltonianStateGrad L f k x u lam) dx =
      fderiv ℝ (fun y ↦ L k y u) x dx + inner ℝ lam (fderiv ℝ (fun y ↦ f k y u) x dx) := by
  rw [discreteHamiltonianStateGrad_apply, inner_gradient_left]
  have hinner : HasFDerivAt (fun y ↦ inner ℝ lam (f k y u))
      ((InnerProductSpace.toDual ℝ E lam).comp (fderiv ℝ (fun y ↦ f k y u) x)) x :=
    (InnerProductSpace.toDual ℝ E lam).hasFDerivAt.comp x hf.hasFDerivAt
  have hsum : HasFDerivAt (fun y ↦ discreteInnerHamiltonian L f k y u lam)
      (fderiv ℝ (fun y ↦ L k y u) x +
        (InnerProductSpace.toDual ℝ E lam).comp (fderiv ℝ (fun y ↦ f k y u) x)) x :=
    hL.hasFDerivAt.add hinner
  rw [hsum.fderiv]
  simp [InnerProductSpace.toDual_apply_apply]

private lemma inner_controlGrad_hamiltonian (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (k : ℕ) (x : E) (u : U) (lam : E) (du : U)
    (hL : DifferentiableAt ℝ (fun v ↦ L k x v) u)
    (hf : DifferentiableAt ℝ (fun v ↦ f k x v) u) :
    inner ℝ (discreteHamiltonianControlGrad L f k x u lam) du =
      fderiv ℝ (fun v ↦ L k x v) u du + inner ℝ lam (fderiv ℝ (fun v ↦ f k x v) u du) := by
  rw [discreteHamiltonianControlGrad_apply, inner_gradient_left]
  have hinner : HasFDerivAt (fun v ↦ inner ℝ lam (f k x v))
      ((InnerProductSpace.toDual ℝ E lam).comp (fderiv ℝ (fun v ↦ f k x v) u)) u :=
    (InnerProductSpace.toDual ℝ E lam).hasFDerivAt.comp u hf.hasFDerivAt
  have hsum : HasFDerivAt (fun v ↦ discreteInnerHamiltonian L f k x v lam)
      (fderiv ℝ (fun v ↦ L k x v) u +
        (InnerProductSpace.toDual ℝ E lam).comp (fderiv ℝ (fun v ↦ f k x v) u)) u :=
    hL.hasFDerivAt.add hinner
  rw [hsum.fderiv]
  simp [InnerProductSpace.toDual_apply_apply]

/-- **First-order discrete-time adjoint gradient theorem** on real Hilbert spaces `E`, `U`.
Under joint differentiability of `L k` and `f k` along the trajectory `(x_k, u₀ k)`, `discreteCost`
is Fréchet differentiable at `u₀` with directional derivative
`δu ↦ ∑ k, ⟪Φ_k(x_k, u₀ k, λ_{k+1}), δu_k⟫_U`. -/
theorem hasFDerivAt_discreteCost_adjoint (N : ℕ) (L : ℕ → E → U → ℝ) (f : ℕ → E → U → E)
    (x₀ : E) (u₀ : Fin (N + 1) → U)
    (hL : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × U ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀ k, u₀ k))
    (hf : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × U ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀ k, u₀ k)) :
    HasFDerivAt (fun u ↦ discreteCost N L f x₀ u)
      (∑ k : Fin (N + 1),
        (InnerProductSpace.toDual ℝ U
          (discreteHamiltonianControlGrad L f k
            (finiteHorizonTrajectory N f x₀ u₀ k) (u₀ k)
            (discreteCostate N L f x₀ u₀ (k + 1)))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) k))
      u₀ := by
  have hx := hasFDerivAt_finiteHorizonTrajectory N f x₀ u₀ hf
  have hterm : ∀ k : Fin (N + 1),
      HasFDerivAt (fun u ↦ L k (finiteHorizonTrajectory N f x₀ u k) (u k))
        ((fderiv ℝ (fun y ↦ L k y (u₀ k)) (finiteHorizonTrajectory N f x₀ u₀ k)).comp
            (stateVariationMap N f x₀ u₀ k) +
          (fderiv ℝ (fun v ↦ L k (finiteHorizonTrajectory N f x₀ u₀ k) v) (u₀ k)).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) k))
        u₀ := fun k ↦ by
    have hxk := hx k (Nat.le_of_lt k.isLt)
    have hproj : HasFDerivAt (fun u : Fin (N + 1) → U ↦ u k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) k) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ U) k).hasFDerivAt
    have hcomp := (hasFDerivAt_prod_uncurry (hL k)).comp u₀ (hxk.prodMk hproj)
    exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ by simp)
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    InnerProductSpace.toDual_apply_apply]
  have hstep : ∀ k : Fin (N + 1),
      fderiv ℝ (fun y ↦ L k y (u₀ k)) (finiteHorizonTrajectory N f x₀ u₀ k)
          (stateVariationMap N f x₀ u₀ k δu) +
        fderiv ℝ (fun v ↦ L k (finiteHorizonTrajectory N f x₀ u₀ k) v) (u₀ k) (δu k) =
      inner ℝ (discreteHamiltonianControlGrad L f k
          (finiteHorizonTrajectory N f x₀ u₀ k) (u₀ k)
          (discreteCostate N L f x₀ u₀ (k + 1))) (δu k) +
        inner ℝ (discreteCostate N L f x₀ u₀ k) (stateVariationMap N f x₀ u₀ k δu) -
        inner ℝ (discreteCostate N L f x₀ u₀ (k + 1))
          (stateVariationMap N f x₀ u₀ (k + 1) δu) := fun k ↦ by
    have hLk_x : DifferentiableAt ℝ (fun y ↦ L k y (u₀ k))
        (finiteHorizonTrajectory N f x₀ u₀ k) := by
      simpa [Function.comp_def] using (hL k).comp (finiteHorizonTrajectory N f x₀ u₀ k)
        ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (u₀ k)))
    have hLk_u : DifferentiableAt ℝ (fun v ↦ L k (finiteHorizonTrajectory N f x₀ u₀ k) v)
        (u₀ k) := by
      simpa [Function.comp_def] using (hL k).comp (u₀ k)
        ((differentiableAt_const _).prodMk (differentiableAt_id (𝕜 := ℝ)))
    have hfk_x : DifferentiableAt ℝ (fun y ↦ f k y (u₀ k))
        (finiteHorizonTrajectory N f x₀ u₀ k) := by
      simpa [Function.comp_def] using (hf k).comp (finiteHorizonTrajectory N f x₀ u₀ k)
        ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (u₀ k)))
    have hfk_u : DifferentiableAt ℝ (fun v ↦ f k (finiteHorizonTrajectory N f x₀ u₀ k) v)
        (u₀ k) := by
      simpa [Function.comp_def] using (hf k).comp (u₀ k)
        ((differentiableAt_const _).prodMk (differentiableAt_id (𝕜 := ℝ)))
    have hΨ := inner_costate_hamiltonianStateGrad L f k
      (finiteHorizonTrajectory N f x₀ u₀ k) (u₀ k)
      (discreteCostate N L f x₀ u₀ (k + 1)) (stateVariationMap N f x₀ u₀ k δu) hLk_x hfk_x
    have hΦ := inner_controlGrad_hamiltonian L f k
      (finiteHorizonTrajectory N f x₀ u₀ k) (u₀ k)
      (discreteCostate N L f x₀ u₀ (k + 1)) (δu k) hLk_u hfk_u
    rw [← discreteCostate_step_fin N L f x₀ u₀ k] at hΨ
    have hdx_succ : stateVariationMap N f x₀ u₀ (k + 1) δu =
        fderiv ℝ (fun y ↦ f k y (u₀ k)) (finiteHorizonTrajectory N f x₀ u₀ k)
            (stateVariationMap N f x₀ u₀ k δu) +
          fderiv ℝ (fun v ↦ f k (finiteHorizonTrajectory N f x₀ u₀ k) v) (u₀ k) (δu k) := by
      rw [stateVariationMap_succ_of_lt N f x₀ u₀ k.isLt]
      simp
    rw [hdx_succ, inner_add_right] at *
    linarith
  simp_rw [hstep]
  have hsplit : ∑ k : Fin (N + 1),
      (inner ℝ (discreteHamiltonianControlGrad L f k
          (finiteHorizonTrajectory N f x₀ u₀ k) (u₀ k)
          (discreteCostate N L f x₀ u₀ (k + 1))) (δu k) +
        inner ℝ (discreteCostate N L f x₀ u₀ k) (stateVariationMap N f x₀ u₀ k δu) -
        inner ℝ (discreteCostate N L f x₀ u₀ (k + 1))
          (stateVariationMap N f x₀ u₀ (k + 1) δu)) =
      (∑ k : Fin (N + 1), inner ℝ (discreteHamiltonianControlGrad L f k
          (finiteHorizonTrajectory N f x₀ u₀ k) (u₀ k)
          (discreteCostate N L f x₀ u₀ (k + 1))) (δu k)) +
        ∑ k : Fin (N + 1),
          (inner ℝ (discreteCostate N L f x₀ u₀ k) (stateVariationMap N f x₀ u₀ k δu) -
            inner ℝ (discreteCostate N L f x₀ u₀ (k + 1))
              (stateVariationMap N f x₀ u₀ (k + 1) δu)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  have htel : ∑ k : Fin (N + 1),
      (inner ℝ (discreteCostate N L f x₀ u₀ k) (stateVariationMap N f x₀ u₀ k δu) -
        inner ℝ (discreteCostate N L f x₀ u₀ (k + 1))
          (stateVariationMap N f x₀ u₀ (k + 1) δu)) = 0 := by
    let g : ℕ → ℝ := fun m ↦
      inner ℝ (discreteCostate N L f x₀ u₀ m) (stateVariationMap N f x₀ u₀ m δu)
    change ∑ k : Fin (N + 1), (g k - g (k + 1)) = 0
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g k - g (k + 1)), Finset.sum_range_sub']
    simp [g]
  rw [htel, add_zero]

/-- **Euclidean gradient theorem** for scalar stage controls
`u : EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem hasGradientAt_discreteCost_euclidean (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hL : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × ℝ ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (hf : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × ℝ ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ discreteCost N L f x₀ u.ofLp)
      (WithLp.toLp 2 fun k : Fin (N + 1) ↦
        discreteHamiltonianControlDeriv L f k
          (finiteHorizonTrajectory N f x₀ u₀.ofLp k) (u₀.ofLp k)
          (discreteCostate N L f x₀ u₀.ofLp (k + 1)))
      u₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let eqv := (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toContinuousLinearMap
  have hcomp := (hasFDerivAt_discreteCost_adjoint N L f x₀ u₀.ofLp hL hf).comp u₀
    eqv.hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, eqv, ContinuousLinearEquiv.coe_coe,
    EuclideanSpace.equiv, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply,
    discreteHamiltonianControlGrad_eq_deriv, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    PiLp.continuousLinearEquiv_apply]

/-- Coordinatewise Euclidean gradient formula `∇ J(u₀)_j = ∂H_j/∂u_j(x_j, u_j, λ_{j+1})`. -/
theorem gradient_discreteCost_euclidean_apply (N : ℕ) (L : ℕ → E → ℝ → ℝ)
    (f : ℕ → E → ℝ → E) (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hL : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × ℝ ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (hf : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × ℝ ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (j : Fin (N + 1)) :
    (gradient (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        discreteCost N L f x₀ u.ofLp) u₀).ofLp j =
      discreteHamiltonianControlDeriv L f j
        (finiteHorizonTrajectory N f x₀ u₀.ofLp j) (u₀.ofLp j)
        (discreteCostate N L f x₀ u₀.ofLp (j + 1)) := by
  rw [(hasGradientAt_discreteCost_euclidean N L f x₀ u₀ hL hf).gradient]

/-- Continuous linear map unpacking a flattened control vector
`u : EuclideanSpace ℝ (Fin (N + 1) × Fin m)` into `Fin (N + 1) → EuclideanSpace ℝ (Fin m)`. -/
@[expose]
def euclideanProdToSeq (N m : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1) × Fin m) →L[ℝ] (Fin (N + 1) → EuclideanSpace ℝ (Fin m)) where
  toFun u k := WithLp.toLp 2 (fun j ↦ u.ofLp (k, j))
  map_add' _ _ := by ext k j; rfl
  map_smul' _ _ := by ext k j; rfl
  cont := continuous_pi fun _ ↦ (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ (continuous_apply _).comp
      (EuclideanSpace.equiv (Fin (N + 1) × Fin m) ℝ).continuous)

lemma euclideanProdToSeq_def (N m : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1) × Fin m)) :
    euclideanProdToSeq N m u = fun k ↦ WithLp.toLp 2 (fun j ↦ u.ofLp (k, j)) :=
  rfl

@[simp, grind =]
lemma euclideanProdToSeq_apply (N m : ℕ) (u : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (k : Fin (N + 1)) (j : Fin m) :
    (euclideanProdToSeq N m u k).ofLp j = u.ofLp (k, j) :=
  rfl

/-- Multi-dimensional Euclidean control gradient theorem for
`u : EuclideanSpace ℝ (Fin (N + 1) × Fin m)`. -/
theorem hasGradientAt_discreteCost_euclidean_prod {m : ℕ} (N : ℕ)
    (L : ℕ → E → EuclideanSpace ℝ (Fin m) → ℝ)
    (f : ℕ → E → EuclideanSpace ℝ (Fin m) → E)
    (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1) × Fin m))
    (hL : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × EuclideanSpace ℝ (Fin m) ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ (euclideanProdToSeq N m u₀) k,
          euclideanProdToSeq N m u₀ k))
    (hf : ∀ k : Fin (N + 1),
      DifferentiableAt ℝ (fun p : E × EuclideanSpace ℝ (Fin m) ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ (euclideanProdToSeq N m u₀) k,
          euclideanProdToSeq N m u₀ k)) :
    HasGradientAt (fun u : EuclideanSpace ℝ (Fin (N + 1) × Fin m) ↦
        discreteCost N L f x₀ (euclideanProdToSeq N m u))
      (WithLp.toLp 2 fun p : Fin (N + 1) × Fin m ↦
        (discreteHamiltonianControlGrad L f p.1
          (finiteHorizonTrajectory N f x₀ (euclideanProdToSeq N m u₀) p.1)
          (euclideanProdToSeq N m u₀ p.1)
          (discreteCostate N L f x₀ (euclideanProdToSeq N m u₀) (p.1 + 1))).ofLp p.2)
      u₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := (hasFDerivAt_discreteCost_adjoint N L f x₀ (euclideanProdToSeq N m u₀) hL hf).comp
    u₀ (euclideanProdToSeq N m).hasFDerivAt
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun δu ↦ ?_)
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, euclideanProdToSeq_apply]
  rw [← Fintype.sum_prod_type']

end FirstOrderAdjoint

end PaperLib.Dynamics
