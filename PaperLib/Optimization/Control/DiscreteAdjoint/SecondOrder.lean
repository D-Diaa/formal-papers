module

public import PaperLib.Optimization.Control.DiscreteAdjoint.Basic
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Second-Order Discrete-Time Hamiltonian and Adjoint Hessian Calculus

This module develops the second-order discrete-time adjoint calculus via second-order Hamiltonians
and coupled forward-backward difference equations (FBDEs):

1. **Second-order Hamiltonian and costates**: `PaperLib.Dynamics.secondOrderHamiltonian`, forward
   sensitivity costate `PaperLib.Dynamics.secondOrderForwardCostate`, and backward adjoint costate
   `PaperLib.Dynamics.secondOrderBackwardCostate` with exact `@[simp]` / `_def` / `_step` APIs.
2. **Smoothness and Hessian theorem**: $C^n$ trajectory regularity
   `PaperLib.Dynamics.contDiffAt_finiteHorizonTrajectory`, $C^1$ costate regularity
   `PaperLib.Dynamics.contDiffAt_discreteCostate`, $C^n$ objective regularity
   `PaperLib.Dynamics.contDiffAt_discreteCost`, and the exact row-by-row Hessian formula
   `PaperLib.Dynamics.hessianMatrix_discreteCost_eq` expressing `Optimization.hessianMatrix` in
   terms of `PaperLib.Dynamics.secondOrderHamiltonian`.
3. **Nonlinear two-state benchmark**: `PaperLib.Dynamics.discreteAdjoint_nonlinear_benchmark`
   verifying all hypotheses and explicit gradient/Hessian formulas on a two-step nonlinear
   quadratic-state system on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Dynamics.secondOrderHamiltonian`, `PaperLib.Dynamics.secondOrderForwardCostate`,
  `PaperLib.Dynamics.secondOrderBackwardCostate`
- `PaperLib.Dynamics.contDiffAt_finiteHorizonTrajectory`,
  `PaperLib.Dynamics.contDiffAt_discreteCostate`,
  `PaperLib.Dynamics.contDiffAt_discreteCost`,
  `PaperLib.Dynamics.hessianMatrix_discreteCost_eq`
- `PaperLib.Dynamics.discreteAdjoint_nonlinear_benchmark`

## References

- M. Bardi and I. Capuzzo-Dolcetta, *Optimal Control and Viscosity Solutions of
  Hamilton-Jacobi-Bellman Equations*, Birkhäuser, 1997, `doi:10.1007/978-0-8176-4755-1`.
- J. F. Bonnans and A. Shapiro, *Perturbation Analysis of Optimization Problems*,
  Springer, 2000, `doi:10.1007/978-1-4612-1394-9`.
- A. Griewank and A. Walther, *Evaluating Derivatives*, 2nd ed., SIAM, 2008,
  `doi:10.1137/1.9780898717761`.
- J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006,
  `doi:10.1007/978-0-387-40065-5`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace PaperLib.Dynamics

/-! ### 1. Second-Order Hamiltonian and Coupled Costate Recurrences -/

section SecondOrderDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Second-order discrete Hamiltonian for row `j : Fin (N + 1)` at stage `k`:
`1_{j=k} * Φ_k(x, v, λ) + ⟪η, f_k(x, v)⟫ + ⟪μ, Ψ_k(x, v, λ)⟫`. -/
@[expose]
def secondOrderHamiltonian (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E) {N : ℕ}
    (j : Fin (N + 1)) (k : ℕ) (x : E) (v : ℝ) (lam eta mu : E) : ℝ :=
  (if (j : ℕ) = k then discreteHamiltonianControlDeriv L f k x v lam else 0) +
    inner ℝ eta (f k x v) +
    inner ℝ mu (discreteHamiltonianStateGrad L f k x v lam)

lemma secondOrderHamiltonian_def (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E) {N : ℕ}
    (j : Fin (N + 1)) (k : ℕ) :
    secondOrderHamiltonian L f j k = fun x v lam eta mu ↦
      (if (j : ℕ) = k then discreteHamiltonianControlDeriv L f k x v lam else 0) +
        inner ℝ eta (f k x v) +
        inner ℝ mu (discreteHamiltonianStateGrad L f k x v lam) :=
  rfl

@[simp, grind =]
lemma secondOrderHamiltonian_apply (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E) {N : ℕ}
    (j : Fin (N + 1)) (k : ℕ) (x : E) (v : ℝ) (lam eta mu : E) :
    secondOrderHamiltonian L f j k x v lam eta mu =
      (if (j : ℕ) = k then discreteHamiltonianControlDeriv L f k x v lam else 0) +
        inner ℝ eta (f k x v) +
        inner ℝ mu (discreteHamiltonianStateGrad L f k x v lam) :=
  rfl

/-- Forward second-order costate sequence `μ_k` for row `j` satisfying `μ_0 = 0` and
`μ_{k+1} = ∇_λ H^{(2)}_j(k, x_k, u_k, λ_{k+1}, η_{k+1}, μ_k)`. -/
@[expose]
def secondOrderForwardCostate (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) : ℕ → E
  | 0 => 0
  | k + 1 =>
    if hk : k < N + 1 then
      gradient
        (fun lam' ↦
          secondOrderHamiltonian L f j k
            (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) lam' 0
            (secondOrderForwardCostate N L f x₀ u j k))
        (discreteCostate N L f x₀ u (k + 1))
    else 0

lemma secondOrderForwardCostate_def (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (t : ℕ) :
    secondOrderForwardCostate N L f x₀ u j t =
      match t with
      | 0 => 0
      | k + 1 =>
        if hk : k < N + 1 then
          gradient
            (fun lam' ↦
              secondOrderHamiltonian L f j k
                (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) lam' 0
                (secondOrderForwardCostate N L f x₀ u j k))
            (discreteCostate N L f x₀ u (k + 1))
        else 0 := by
  cases t <;> rfl

@[simp, grind =]
lemma secondOrderForwardCostate_zero (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    secondOrderForwardCostate N L f x₀ u j 0 = 0 :=
  rfl

lemma secondOrderForwardCostate_succ_of_lt (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) {k : ℕ} (hk : k < N + 1) :
    secondOrderForwardCostate N L f x₀ u j (k + 1) =
      gradient
        (fun lam' ↦
          secondOrderHamiltonian L f j k
            (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) lam' 0
            (secondOrderForwardCostate N L f x₀ u j k))
        (discreteCostate N L f x₀ u (k + 1)) :=
  dite_eq_left hk

/-- Forward recursion identity `μ_{k+1} = ∇_λ H^{(2)}_j(k)` for arbitrary `eta : E`. -/
lemma secondOrderForwardCostate_succ_eq (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) {k : ℕ} (hk : k < N + 1) (eta : E) :
    secondOrderForwardCostate N L f x₀ u j (k + 1) =
      gradient
        (fun lam' ↦
          secondOrderHamiltonian L f j k
            (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) lam' eta
            (secondOrderForwardCostate N L f x₀ u j k))
        (discreteCostate N L f x₀ u (k + 1)) := by
  rw [secondOrderForwardCostate_succ_of_lt N L f x₀ u j hk]
  have heq :
      (fun lam' ↦
        secondOrderHamiltonian L f j k
          (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) lam' eta
          (secondOrderForwardCostate N L f x₀ u j k)) =
      fun lam' ↦
        (secondOrderHamiltonian L f j k
          (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩) lam' 0
          (secondOrderForwardCostate N L f x₀ u j k) +
          inner ℝ eta (f k (finiteHorizonTrajectory N f x₀ u k) (u ⟨k, hk⟩))) := by
    ext lam'
    simp only [secondOrderHamiltonian_apply, inner_zero_left]
    ring
  rw [heq]
  simp [gradient, fderiv_add_const]

/-- Backward second-order costate sequence `η_k` for row `j` satisfying `η_{N+1} = 0` and
`η_k = ∇_x H^{(2)}_j(k, x_k, u_k, λ_{k+1}, η_{k+1}, μ_k)` for `k ≤ N`. -/
@[expose]
def secondOrderBackwardCostate (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (k : ℕ) : E :=
  if k ≤ N + 1 then
    Nat.rec (motive := fun _ ↦ E) 0
      (fun d prev ↦
        if _ : d ≤ N then
          gradient
            (fun y ↦
              secondOrderHamiltonian L f j (N - d) y (u ⟨N - d, by omega⟩)
                (discreteCostate N L f x₀ u (N - d + 1))
                prev
                (secondOrderForwardCostate N L f x₀ u j (N - d)))
            (finiteHorizonTrajectory N f x₀ u (N - d))
        else 0)
      (N + 1 - k)
  else 0

lemma secondOrderBackwardCostate_def (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) (k : ℕ) :
    secondOrderBackwardCostate N L f x₀ u j k =
      if k ≤ N + 1 then
        Nat.rec (motive := fun _ ↦ E) 0
          (fun d prev ↦
            if _ : d ≤ N then
              gradient
                (fun y ↦
                  secondOrderHamiltonian L f j (N - d) y (u ⟨N - d, by omega⟩)
                    (discreteCostate N L f x₀ u (N - d + 1))
                    prev
                    (secondOrderForwardCostate N L f x₀ u j (N - d)))
                (finiteHorizonTrajectory N f x₀ u (N - d))
            else 0)
          (N + 1 - k)
      else 0 :=
  rfl

@[simp, grind =]
lemma secondOrderBackwardCostate_terminal (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    secondOrderBackwardCostate N L f x₀ u j (N + 1) = 0 := by
  simp [secondOrderBackwardCostate]

@[simp, grind =]
lemma secondOrderBackwardCostate_of_gt (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) {k : ℕ} (hk : N + 1 < k) :
    secondOrderBackwardCostate N L f x₀ u j k = 0 := by
  simp [secondOrderBackwardCostate, Nat.not_le.mpr hk]

/-- Backward difference equation satisfied by `secondOrderBackwardCostate` for `k ≤ N`. -/
lemma secondOrderBackwardCostate_step (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) {k : ℕ} (hk : k ≤ N) :
    secondOrderBackwardCostate N L f x₀ u j k =
      gradient
        (fun y ↦
          secondOrderHamiltonian L f j k y (u ⟨k, Nat.lt_succ_of_le hk⟩)
            (discreteCostate N L f x₀ u (k + 1))
            (secondOrderBackwardCostate N L f x₀ u j (k + 1))
            (secondOrderForwardCostate N L f x₀ u j k))
        (finiteHorizonTrajectory N f x₀ u k) := by
  have hk1 : k ≤ N + 1 := Nat.le_succ_of_le hk
  have hk1' : k + 1 ≤ N + 1 := Nat.succ_le_succ hk
  have hsub : N + 1 - k = (N - k) + 1 := by omega
  have hsub' : N + 1 - (k + 1) = N - k := by omega
  have hrev : N - (N - k) = k := Nat.sub_sub_self hk
  have hd : N - k ≤ N := Nat.sub_le N k
  simp only [secondOrderBackwardCostate, ite_eq_left hk1, ite_eq_left hk1', hsub, hsub']
  rw [dite_eq_left hd]
  simp_rw [hrev]

lemma secondOrderBackwardCostate_step_fin (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j k : Fin (N + 1)) :
    secondOrderBackwardCostate N L f x₀ u j k =
      gradient
        (fun y ↦
          secondOrderHamiltonian L f j k y (u k)
            (discreteCostate N L f x₀ u (k + 1))
            (secondOrderBackwardCostate N L f x₀ u j (k + 1))
            (secondOrderForwardCostate N L f x₀ u j k))
        (finiteHorizonTrajectory N f x₀ u k) := by
  simpa using secondOrderBackwardCostate_step N L f x₀ u j (Nat.lt_succ_iff.mp k.isLt)

end SecondOrderDefs

/-! ### 2. `C²` Trajectory, `C¹` Costate, and `C²` Cost Regularity -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `f_k` is `C^n` along the rolled-out trajectory at `u₀`, then each state `u ↦ x_k(u)`
is `C^n` at `u₀` for `k ≤ N + 1`. -/
theorem contDiffAt_finiteHorizonTrajectory {n : WithTop ℕ∞} (N : ℕ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hf : ∀ k : Fin (N + 1),
      ContDiffAt ℝ n (fun p : E × ℝ ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k)) :
    ∀ k : ℕ, k ≤ N + 1 →
      ContDiffAt ℝ n (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        finiteHorizonTrajectory N f x₀ u.ofLp k) u₀ := by
  intro k hk
  induction k with
  | zero =>
    simpa [finiteHorizonTrajectory_zero] using contDiffAt_const
  | succ k ih =>
    have hk_lt : k < N + 1 := hk
    have ihk := ih (Nat.le_of_lt hk_lt)
    let kFin : Fin (N + 1) := ⟨k, hk_lt⟩
    have hu_coord : ContDiffAt ℝ n
        (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ u.ofLp kFin) u₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) kFin).contDiff).contDiffAt
    have hcomp := (hf kFin).comp u₀ (ihk.prodMk hu_coord)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    exact finiteHorizonTrajectory_succ_of_lt N f x₀ u.ofLp hk_lt

private lemma contDiffAt_hamiltonian_joint (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) {x₀ : E} {v₀ : ℝ} (lam₀ : E)
    (hL : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ L k p.1 p.2) (x₀, v₀))
    (hf : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ f k p.1 p.2) (x₀, v₀)) :
    ContDiffAt ℝ 2
      (fun p : E × ℝ × E ↦ discreteInnerHamiltonian L f k p.1 p.2.1 p.2.2) (x₀, v₀, lam₀) := by
  let projXV : (E × ℝ × E) →L[ℝ] (E × ℝ) :=
    ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ E (ℝ × E))
      ((ContinuousLinearMap.fst ℝ ℝ E).comp (ContinuousLinearMap.snd ℝ E (ℝ × E)))
  have hL' : ContDiffAt ℝ 2 (fun p : E × ℝ × E ↦ L k p.1 p.2.1) (x₀, v₀, lam₀) := by
    simpa [Function.comp_def, projXV] using hL.comp (x₀, v₀, lam₀) projXV.contDiff.contDiffAt
  have hf' : ContDiffAt ℝ 2 (fun p : E × ℝ × E ↦ f k p.1 p.2.1) (x₀, v₀, lam₀) := by
    simpa [Function.comp_def, projXV] using hf.comp (x₀, v₀, lam₀) projXV.contDiff.contDiffAt
  have hlam : ContDiffAt ℝ 2 (fun p : E × ℝ × E ↦ p.2.2) (x₀, v₀, lam₀) :=
    ((ContinuousLinearMap.snd ℝ ℝ E).comp
      (ContinuousLinearMap.snd ℝ E (ℝ × E))).contDiff.contDiffAt
  exact hL'.add (hlam.inner ℝ hf')

private lemma contDiffAt_discreteHamiltonianControlDeriv (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) {x₀ : E} {v₀ : ℝ} (lam₀ : E)
    (hL : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ L k p.1 p.2) (x₀, v₀))
    (hf : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ f k p.1 p.2) (x₀, v₀)) :
    ContDiffAt ℝ 1
      (fun p : E × ℝ × E ↦ discreteHamiltonianControlDeriv L f k p.1 p.2.1 p.2.2)
      (x₀, v₀, lam₀) := by
  let H : E × ℝ × E → ℝ := fun p ↦ discreteInnerHamiltonian L f k p.1 p.2.1 p.2.2
  have hH : ContDiffAt ℝ 2 H (x₀, v₀, lam₀) :=
    contDiffAt_hamiltonian_joint L f k lam₀ hL hf
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ H) (x₀, v₀, lam₀) :=
    hH.fderiv_right (m := 1) le_rfl
  let evalV : StrongDual ℝ (E × ℝ × E) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ), (0 : E))
  have hsmooth : ContDiffAt ℝ 1 (fun p : E × ℝ × E ↦ evalV (fderiv ℝ H p)) (x₀, v₀, lam₀) := by
    simpa [Function.comp_def] using evalV.contDiff.contDiffAt.comp (x₀, v₀, lam₀) hfd
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hH.eventually (by simp)] with p hp
  have hdiff : DifferentiableAt ℝ H p := hp.differentiableAt two_ne_zero
  have hin : HasDerivAt (fun w : ℝ ↦ (p.1, w, p.2.2)) ((0 : E), (1 : ℝ), (0 : E)) p.2.1 :=
    (hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))
  have hcomp : HasDerivAt (fun w : ℝ ↦ H (p.1, w, p.2.2))
      (fderiv ℝ H p ((0 : E), (1 : ℝ), (0 : E))) p.2.1 := by
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp_hasDerivAt p.2.1 hin
  rw [discreteHamiltonianControlDeriv_apply]
  exact hcomp.deriv

/-- `C^2` regularity of the rolled-out objective `u ↦ discreteCost N L f x₀ u.ofLp` at `u₀`. -/
theorem contDiffAt_discreteCost (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hL : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun p : E × ℝ ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (hf : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun p : E × ℝ ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k)) :
    ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
      discreteCost N L f x₀ u.ofLp) u₀ := by
  have hx := contDiffAt_finiteHorizonTrajectory N f x₀ u₀ hf
  have hterm : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        L k (finiteHorizonTrajectory N f x₀ u.ofLp k) (u.ofLp k)) u₀ := fun k ↦ by
    simpa [Function.comp_def] using (hL k).comp u₀
      ((hx k (Nat.le_of_lt k.isLt)).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).contDiffAt)
  exact ContDiffAt.sum fun k _ ↦ hterm k

section CompleteRegularity

variable [CompleteSpace E]

private lemma contDiffAt_discreteHamiltonianStateGrad (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (k : ℕ) {x₀ : E} {v₀ : ℝ} (lam₀ : E)
    (hL : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ L k p.1 p.2) (x₀, v₀))
    (hf : ContDiffAt ℝ 2 (fun p : E × ℝ ↦ f k p.1 p.2) (x₀, v₀)) :
    ContDiffAt ℝ 1
      (fun p : E × ℝ × E ↦ discreteHamiltonianStateGrad L f k p.1 p.2.1 p.2.2)
      (x₀, v₀, lam₀) := by
  let H : E × ℝ × E → ℝ := fun p ↦ discreteInnerHamiltonian L f k p.1 p.2.1 p.2.2
  have hH : ContDiffAt ℝ 2 H (x₀, v₀, lam₀) :=
    contDiffAt_hamiltonian_joint L f k lam₀ hL hf
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ H) (x₀, v₀, lam₀) :=
    hH.fderiv_right (m := 1) le_rfl
  let toDualInv : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap
  let preInl : StrongDual ℝ (E × ℝ × E) →L[ℝ] StrongDual ℝ E :=
    ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ E (ℝ × E))
  have hsmooth : ContDiffAt ℝ 1 (fun p : E × ℝ × E ↦ toDualInv (preInl (fderiv ℝ H p)))
      (x₀, v₀, lam₀) := by
    simpa [Function.comp_def] using
      (toDualInv.comp preInl).contDiff.contDiffAt.comp (x₀, v₀, lam₀) hfd
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hH.eventually (by simp)] with p hp
  have hdiff : DifferentiableAt ℝ H p := hp.differentiableAt two_ne_zero
  have hin : HasFDerivAt (fun y : E ↦ (y, p.2.1, p.2.2)) (.inl ℝ E (ℝ × E)) p.1 :=
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1)).congr_fderiv
      (ContinuousLinearMap.ext fun dx ↦ by simp)
  have hcomp : HasFDerivAt (fun y : E ↦ H (y, p.2.1, p.2.2))
      ((fderiv ℝ H p).comp (.inl ℝ E (ℝ × E))) p.1 := by
    simpa [Function.comp_def] using hdiff.hasFDerivAt.comp p.1 hin
  rw [discreteHamiltonianStateGrad_apply, gradient, hcomp.fderiv]
  rfl

/-- `C^1` regularity of each backward costate `u ↦ λ_k(u)` at `u₀` for `k ≤ N + 1`. -/
theorem contDiffAt_discreteCostate (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hL : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun p : E × ℝ ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (hf : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun p : E × ℝ ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k)) :
    ∀ k : ℕ, k ≤ N + 1 →
      ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        discreteCostate N L f x₀ u.ofLp k) u₀ := by
  have hx := contDiffAt_finiteHorizonTrajectory N f x₀ u₀ hf
  suffices hrev : ∀ d : ℕ, d ≤ N + 1 →
      ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        discreteCostate N L f x₀ u.ofLp (N + 1 - d)) u₀ by
    intro k hk
    simpa [Nat.sub_sub_self hk] using hrev (N + 1 - k) (Nat.sub_le (N + 1) k)
  intro d hd
  induction d with
  | zero =>
    simpa [Nat.sub_zero, discreteCostate_terminal] using contDiffAt_const
  | succ d ih =>
    let k : ℕ := N - d
    have hk_le : k ≤ N := Nat.sub_le N d
    let kFin : Fin (N + 1) := ⟨k, Nat.lt_succ_of_le hk_le⟩
    have hsub1 : N + 1 - (d + 1) = k := by omega
    have hsub2 : N + 1 - d = k + 1 := by omega
    have ihd : ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        discreteCostate N L f x₀ u.ofLp (k + 1)) u₀ := by
      simpa [hsub2] using ih (Nat.le_of_lt hd)
    have hxk : ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦
        finiteHorizonTrajectory N f x₀ u.ofLp k) u₀ :=
      (hx k (Nat.le_succ_of_le hk_le)).of_le one_le_two
    have hu_k : ContDiffAt ℝ 1 (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ u.ofLp kFin) u₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) kFin).contDiff).contDiffAt
    have hΨ := contDiffAt_discreteHamiltonianStateGrad L f k
      (discreteCostate N L f x₀ u₀.ofLp (k + 1)) (hL kFin) (hf kFin)
    have hcomp := hΨ.comp u₀ (hxk.prodMk (hu_k.prodMk ihd))
    rw [hsub1]
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    simpa [Function.comp_def, kFin] using discreteCostate_step N L f x₀ u.ofLp hk_le

end CompleteRegularity

end Regularity

/-! ### 3. Second-Order Adjoint Hessian Matrix Theorem -/

section SecondOrderHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma prod₂_partials {A B D X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : A × B → D} {fA : X → A} {fB : X → B} {x₀ : X}
    (hg : DifferentiableAt ℝ g (fA x₀, fB x₀))
    (hfA : DifferentiableAt ℝ fA x₀) (hfB : DifferentiableAt ℝ fB x₀) (δ : X) :
    fderiv ℝ (fun x ↦ g (fA x, fB x)) x₀ δ =
      fderiv ℝ (fun y ↦ g (y, fB x₀)) (fA x₀) (fderiv ℝ fA x₀ δ) +
        fderiv ℝ (fun v ↦ g (fA x₀, v)) (fB x₀) (fderiv ℝ fB x₀ δ) := by
  set a₀ : A := fA x₀
  set b₀ : B := fB x₀
  have hcomp : HasFDerivAt (fun x ↦ g (fA x, fB x))
      ((fderiv ℝ g (a₀, b₀)).comp ((fderiv ℝ fA x₀).prod (fderiv ℝ fB x₀))) x₀ :=
    hg.hasFDerivAt.comp x₀ (hfA.hasFDerivAt.prodMk hfB.hasFDerivAt)
  have ha : HasFDerivAt (fun y : A ↦ g (y, b₀))
      ((fderiv ℝ g (a₀, b₀)).comp (.inl ℝ A B)) a₀ := by
    have hin : HasFDerivAt (fun y : A ↦ (y, b₀)) (.inl ℝ A B) a₀ :=
      ((hasFDerivAt_id (𝕜 := ℝ) a₀).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) b₀ a₀)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
    simpa [Function.comp_def] using hg.hasFDerivAt.comp a₀ hin
  have hb : HasFDerivAt (fun v : B ↦ g (a₀, v))
      ((fderiv ℝ g (a₀, b₀)).comp (.inr ℝ A B)) b₀ := by
    have hin : HasFDerivAt (fun v : B ↦ (a₀, v)) (.inr ℝ A B) b₀ :=
      ((hasFDerivAt_const (𝕜 := ℝ) a₀ b₀).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) b₀)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
    simpa [Function.comp_def] using hg.hasFDerivAt.comp b₀ hin
  rw [hcomp.fderiv, ha.fderiv, hb.fderiv]
  simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]

private lemma prod₃_partials {A B C D X : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : A × B × C → D} {fA : X → A} {fB : X → B} {fC : X → C} {x₀ : X}
    (hg : DifferentiableAt ℝ g (fA x₀, fB x₀, fC x₀))
    (hfA : DifferentiableAt ℝ fA x₀) (hfB : DifferentiableAt ℝ fB x₀)
    (hfC : DifferentiableAt ℝ fC x₀) (δ : X) :
    fderiv ℝ (fun x ↦ g (fA x, fB x, fC x)) x₀ δ =
      fderiv ℝ (fun y ↦ g (y, fB x₀, fC x₀)) (fA x₀) (fderiv ℝ fA x₀ δ) +
        fderiv ℝ (fun v ↦ g (fA x₀, v, fC x₀)) (fB x₀) (fderiv ℝ fB x₀ δ) +
        fderiv ℝ (fun l ↦ g (fA x₀, fB x₀, l)) (fC x₀) (fderiv ℝ fC x₀ δ) := by
  set a₀ : A := fA x₀
  set b₀ : B := fB x₀
  set c₀ : C := fC x₀
  have hcomp : HasFDerivAt (fun x ↦ g (fA x, fB x, fC x))
      ((fderiv ℝ g (a₀, b₀, c₀)).comp
        ((fderiv ℝ fA x₀).prod ((fderiv ℝ fB x₀).prod (fderiv ℝ fC x₀)))) x₀ :=
    hg.hasFDerivAt.comp x₀ (hfA.hasFDerivAt.prodMk (hfB.hasFDerivAt.prodMk hfC.hasFDerivAt))
  have ha : HasFDerivAt (fun y : A ↦ g (y, b₀, c₀))
      ((fderiv ℝ g (a₀, b₀, c₀)).comp (.inl ℝ A (B × C))) a₀ := by
    have hin : HasFDerivAt (fun y : A ↦ (y, b₀, c₀)) (.inl ℝ A (B × C)) a₀ :=
      ((hasFDerivAt_id (𝕜 := ℝ) a₀).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (b₀, c₀) a₀)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp)
    simpa [Function.comp_def] using hg.hasFDerivAt.comp a₀ hin
  have hb : HasFDerivAt (fun v : B ↦ g (a₀, v, c₀))
      ((fderiv ℝ g (a₀, b₀, c₀)).comp
        ((ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inl ℝ B C))) b₀ := by
    have hin : HasFDerivAt (fun v : B ↦ (a₀, v, c₀))
        ((ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inl ℝ B C)) b₀ :=
      ((hasFDerivAt_const (𝕜 := ℝ) a₀ b₀).prodMk
        ((hasFDerivAt_id (𝕜 := ℝ) b₀).prodMk
          (hasFDerivAt_const (𝕜 := ℝ) c₀ b₀))).congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp)
    simpa [Function.comp_def] using hg.hasFDerivAt.comp b₀ hin
  have hc : HasFDerivAt (fun l : C ↦ g (a₀, b₀, l))
      ((fderiv ℝ g (a₀, b₀, c₀)).comp
        ((ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inr ℝ B C))) c₀ := by
    have hin : HasFDerivAt (fun l : C ↦ (a₀, b₀, l))
        ((ContinuousLinearMap.inr ℝ A (B × C)).comp (ContinuousLinearMap.inr ℝ B C)) c₀ :=
      ((hasFDerivAt_const (𝕜 := ℝ) a₀ c₀).prodMk
        ((hasFDerivAt_const (𝕜 := ℝ) b₀ c₀).prodMk
          (hasFDerivAt_id (𝕜 := ℝ) c₀))).congr_fderiv
            (ContinuousLinearMap.ext fun _ ↦ by simp)
    simpa [Function.comp_def] using hg.hasFDerivAt.comp c₀ hin
  rw [hcomp.fderiv, ha.fderiv, hb.fderiv, hc.fderiv]
  simp [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]

private lemma secondOrderHamiltonian_part_x (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j m : Fin (N + 1)) (dxm : E)
    (hΦ : DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianControlDeriv L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u m, u m, discreteCostate N L f x₀ u (m + 1)))
    (hf : DifferentiableAt ℝ (fun p : E × ℝ ↦ f m p.1 p.2)
      (finiteHorizonTrajectory N f x₀ u m, u m))
    (hΨ : DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianStateGrad L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u m, u m, discreteCostate N L f x₀ u (m + 1))) :
    inner ℝ (secondOrderBackwardCostate N L f x₀ u j m) dxm =
      (if (j : ℕ) = m then
        fderiv ℝ (fun y ↦ discreteHamiltonianControlDeriv L f m y (u m)
          (discreteCostate N L f x₀ u (m + 1)))
          (finiteHorizonTrajectory N f x₀ u m) dxm
      else 0) +
      inner ℝ (secondOrderBackwardCostate N L f x₀ u j (m + 1))
        (fderiv ℝ (fun y ↦ f m y (u m)) (finiteHorizonTrajectory N f x₀ u m) dxm) +
      inner ℝ (secondOrderForwardCostate N L f x₀ u j m)
        (fderiv ℝ (fun y ↦ discreteHamiltonianStateGrad L f m y (u m)
          (discreteCostate N L f x₀ u (m + 1)))
          (finiteHorizonTrajectory N f x₀ u m) dxm) := by
  set xm := finiteHorizonTrajectory N f x₀ u m
  set lam1 := discreteCostate N L f x₀ u (m + 1)
  set μm := secondOrderForwardCostate N L f x₀ u j m
  set η1 := secondOrderBackwardCostate N L f x₀ u j (m + 1)
  have hinX : DifferentiableAt ℝ (fun y : E ↦ (y, u m, lam1)) xm :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (u m, lam1))
  have hΦx : DifferentiableAt ℝ
      (fun y ↦ discreteHamiltonianControlDeriv L f m y (u m) lam1) xm := by
    simpa [Function.comp_def] using hΦ.comp xm hinX
  have hfx : DifferentiableAt ℝ (fun y ↦ f m y (u m)) xm := by
    simpa [Function.comp_def] using hf.comp xm
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (u m)))
  have hΨx : DifferentiableAt ℝ
      (fun y ↦ discreteHamiltonianStateGrad L f m y (u m) lam1) xm := by
    simpa [Function.comp_def] using hΨ.comp xm hinX
  have h1 : DifferentiableAt ℝ (fun y ↦ if (j : ℕ) = m then
      discreteHamiltonianControlDeriv L f m y (u m) lam1 else 0) xm := by
    by_cases hjm : (j : ℕ) = m <;> simp only [hjm, ↓reduceIte]
    · exact hΦx
    · exact differentiableAt_const 0
  rw [secondOrderBackwardCostate_step_fin N L f x₀ u j m, inner_gradient_left]
  have hadd : fderiv ℝ (fun y ↦ secondOrderHamiltonian L f j m y (u m) lam1 η1 μm) xm =
      fderiv ℝ (fun y ↦ if (j : ℕ) = m then
        discreteHamiltonianControlDeriv L f m y (u m) lam1 else 0) xm +
      (InnerProductSpace.toDual ℝ E η1).comp (fderiv ℝ (fun y ↦ f m y (u m)) xm) +
      (InnerProductSpace.toDual ℝ E μm).comp
        (fderiv ℝ (fun y ↦ discreteHamiltonianStateGrad L f m y (u m) lam1) xm) :=
    ((h1.hasFDerivAt.add
      ((InnerProductSpace.toDual ℝ E η1).hasFDerivAt.comp xm hfx.hasFDerivAt)).add
      ((InnerProductSpace.toDual ℝ E μm).hasFDerivAt.comp xm hΨx.hasFDerivAt)).fderiv
  rw [hadd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  congr 2
  by_cases hjm : (j : ℕ) = m <;> simp [hjm]

private lemma secondOrderHamiltonian_part_lam (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j m : Fin (N + 1)) (dlam1 : E)
    (hΦ : DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianControlDeriv L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u m, u m, discreteCostate N L f x₀ u (m + 1)))
    (hΨ : DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianStateGrad L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u m, u m, discreteCostate N L f x₀ u (m + 1))) :
    inner ℝ (secondOrderForwardCostate N L f x₀ u j (m + 1)) dlam1 =
      (if (j : ℕ) = m then
        fderiv ℝ (fun l ↦ discreteHamiltonianControlDeriv L f m
          (finiteHorizonTrajectory N f x₀ u m) (u m) l)
          (discreteCostate N L f x₀ u (m + 1)) dlam1
      else 0) +
      inner ℝ (secondOrderForwardCostate N L f x₀ u j m)
        (fderiv ℝ (fun l ↦ discreteHamiltonianStateGrad L f m
          (finiteHorizonTrajectory N f x₀ u m) (u m) l)
          (discreteCostate N L f x₀ u (m + 1)) dlam1) := by
  set xm := finiteHorizonTrajectory N f x₀ u m
  set lam1 := discreteCostate N L f x₀ u (m + 1)
  set μm := secondOrderForwardCostate N L f x₀ u j m
  have hinL : DifferentiableAt ℝ (fun l : E ↦ (xm, u m, l)) lam1 :=
    (differentiableAt_const xm).prodMk
      ((differentiableAt_const (u m)).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have hΦl : DifferentiableAt ℝ
      (fun l ↦ discreteHamiltonianControlDeriv L f m xm (u m) l) lam1 := by
    simpa [Function.comp_def] using hΦ.comp lam1 hinL
  have hΨl : DifferentiableAt ℝ
      (fun l ↦ discreteHamiltonianStateGrad L f m xm (u m) l) lam1 := by
    simpa [Function.comp_def] using hΨ.comp lam1 hinL
  have h1 : DifferentiableAt ℝ (fun l ↦ if (j : ℕ) = m then
      discreteHamiltonianControlDeriv L f m xm (u m) l else 0) lam1 := by
    by_cases hjm : (j : ℕ) = m <;> simp only [hjm, ↓reduceIte]
    · exact hΦl
    · exact differentiableAt_const 0
  rw [secondOrderForwardCostate_succ_of_lt N L f x₀ u j m.isLt, inner_gradient_left]
  have heq_0 : (fun l ↦ secondOrderHamiltonian L f j m xm (u m) l 0 μm) =
      fun l ↦ (if (j : ℕ) = m then
          discreteHamiltonianControlDeriv L f m xm (u m) l else 0) +
        inner ℝ μm (discreteHamiltonianStateGrad L f m xm (u m) l) := by
    ext l; simp [secondOrderHamiltonian_apply]
  rw [heq_0]
  have hadd : fderiv ℝ (fun l ↦ (if (j : ℕ) = m then
        discreteHamiltonianControlDeriv L f m xm (u m) l else 0) +
        inner ℝ μm (discreteHamiltonianStateGrad L f m xm (u m) l)) lam1 =
      fderiv ℝ (fun l ↦ if (j : ℕ) = m then
        discreteHamiltonianControlDeriv L f m xm (u m) l else 0) lam1 +
      (InnerProductSpace.toDual ℝ E μm).comp
        (fderiv ℝ (fun l ↦ discreteHamiltonianStateGrad L f m xm (u m) l) lam1) :=
    (h1.hasFDerivAt.add ((InnerProductSpace.toDual ℝ E μm).hasFDerivAt.comp
      lam1 hΨl.hasFDerivAt)).fderiv
  rw [hadd]
  simp only [add_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
  congr 1
  by_cases hjm : (j : ℕ) = m <;> simp [hjm]

private lemma secondOrderHamiltonian_part_v (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u : Fin (N + 1) → ℝ) (j m : Fin (N + 1)) (dvm : ℝ)
    (hΦ : DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianControlDeriv L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u m, u m, discreteCostate N L f x₀ u (m + 1)))
    (hf : DifferentiableAt ℝ (fun p : E × ℝ ↦ f m p.1 p.2)
      (finiteHorizonTrajectory N f x₀ u m, u m))
    (hΨ : DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianStateGrad L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u m, u m, discreteCostate N L f x₀ u (m + 1))) :
    deriv (fun v : ℝ ↦
      secondOrderHamiltonian L f j m (finiteHorizonTrajectory N f x₀ u m) v
        (discreteCostate N L f x₀ u (m + 1))
        (secondOrderBackwardCostate N L f x₀ u j (m + 1))
        (secondOrderForwardCostate N L f x₀ u j m)) (u m) * dvm =
      (if (j : ℕ) = m then
        fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f m
          (finiteHorizonTrajectory N f x₀ u m) v (discreteCostate N L f x₀ u (m + 1)))
          (u m) dvm
      else 0) +
      inner ℝ (secondOrderBackwardCostate N L f x₀ u j (m + 1))
        (fderiv ℝ (fun v ↦ f m (finiteHorizonTrajectory N f x₀ u m) v) (u m) dvm) +
      inner ℝ (secondOrderForwardCostate N L f x₀ u j m)
        (fderiv ℝ (fun v ↦ discreteHamiltonianStateGrad L f m
          (finiteHorizonTrajectory N f x₀ u m) v (discreteCostate N L f x₀ u (m + 1)))
          (u m) dvm) := by
  set xm := finiteHorizonTrajectory N f x₀ u m
  set lam1 := discreteCostate N L f x₀ u (m + 1)
  set μm := secondOrderForwardCostate N L f x₀ u j m
  set η1 := secondOrderBackwardCostate N L f x₀ u j (m + 1)
  have hinV : DifferentiableAt ℝ (fun v : ℝ ↦ (xm, v, lam1)) (u m) :=
    (differentiableAt_const xm).prodMk
      ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const lam1))
  have hΦv : DifferentiableAt ℝ
      (fun v ↦ discreteHamiltonianControlDeriv L f m xm v lam1) (u m) := by
    simpa [Function.comp_def] using hΦ.comp (u m) hinV
  have hfv : DifferentiableAt ℝ (fun v ↦ f m xm v) (u m) := by
    simpa [Function.comp_def] using hf.comp (u m)
      ((differentiableAt_const xm).prodMk (differentiableAt_id (𝕜 := ℝ)))
  have hΨv : DifferentiableAt ℝ
      (fun v ↦ discreteHamiltonianStateGrad L f m xm v lam1) (u m) := by
    simpa [Function.comp_def] using hΨ.comp (u m) hinV
  have h1 : DifferentiableAt ℝ (fun v ↦ if (j : ℕ) = m then
      discreteHamiltonianControlDeriv L f m xm v lam1 else 0) (u m) := by
    by_cases hjm : (j : ℕ) = m <;> simp only [hjm, ↓reduceIte]
    · exact hΦv
    · exact differentiableAt_const 0
  have hderiv_sum : deriv (fun v : ℝ ↦ secondOrderHamiltonian L f j m xm v lam1 η1 μm) (u m) =
      deriv (fun v : ℝ ↦ if (j : ℕ) = m then
        discreteHamiltonianControlDeriv L f m xm v lam1 else 0) (u m) +
      inner ℝ η1 (deriv (fun v ↦ f m xm v) (u m)) +
      inner ℝ μm (deriv (fun v ↦ discreteHamiltonianStateGrad L f m xm v lam1) (u m)) := by
    have hf2 := (InnerProductSpace.toDual ℝ E η1).hasFDerivAt.comp_hasDerivAt (u m) hfv.hasDerivAt
    have hf3 := (InnerProductSpace.toDual ℝ E μm).hasFDerivAt.comp_hasDerivAt (u m) hΨv.hasDerivAt
    exact ((h1.hasDerivAt.add hf2).add hf3).deriv
  rw [hderiv_sum, add_mul, add_mul]
  have hsmul1 : deriv (fun v : ℝ ↦ if (j : ℕ) = m then
        discreteHamiltonianControlDeriv L f m xm v lam1 else 0) (u m) * dvm =
      if (j : ℕ) = m then
        fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f m xm v lam1) (u m) dvm
      else 0 := by
    by_cases hjm : (j : ℕ) = m
    · simp only [hjm, ↓reduceIte]; rw [fderiv_eq_deriv_mul]
    · simp [hjm]
  have hsmul2 : inner ℝ η1 (deriv (fun v ↦ f m xm v) (u m)) * dvm =
      inner ℝ η1 (fderiv ℝ (fun v ↦ f m xm v) (u m) dvm) := by
    rw [fderiv_eq_smul_deriv, real_inner_smul_right, mul_comm]
  have hsmul3 : inner ℝ μm (deriv (fun v ↦ discreteHamiltonianStateGrad L f m xm v lam1) (u m)) *
      dvm = inner ℝ μm (fderiv ℝ (fun v ↦ discreteHamiltonianStateGrad L f m xm v lam1) (u m)
        dvm) := by
    rw [fderiv_eq_smul_deriv, real_inner_smul_right, mul_comm]
  rw [hsmul1, hsmul2, hsmul3]

private lemma secondOrderHamiltonian_sum_eq (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u₀ δu : EuclideanSpace ℝ (Fin (N + 1))) (j : Fin (N + 1))
    (dx dlam : ℕ → E)
    (hdx0 : dx 0 = 0) (hdlam_term : dlam (N + 1) = 0)
    (hdx_succ : ∀ m : Fin (N + 1), dx (m + 1) =
      fderiv ℝ (fun y ↦ f m y (u₀.ofLp m)) (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (dx m) +
        fderiv ℝ (fun v ↦ f m (finiteHorizonTrajectory N f x₀ u₀.ofLp m) v) (u₀.ofLp m)
          (δu.ofLp m))
    (hdlam_step : ∀ m : Fin (N + 1), dlam m =
      fderiv ℝ (fun y ↦ discreteHamiltonianStateGrad L f m y (u₀.ofLp m)
          (discreteCostate N L f x₀ u₀.ofLp (m + 1)))
          (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (dx m) +
        fderiv ℝ (fun v ↦ discreteHamiltonianStateGrad L f m
          (finiteHorizonTrajectory N f x₀ u₀.ofLp m) v (discreteCostate N L f x₀ u₀.ofLp (m + 1)))
          (u₀.ofLp m) (δu.ofLp m) +
        fderiv ℝ (fun l ↦ discreteHamiltonianStateGrad L f m
          (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (u₀.ofLp m) l)
          (discreteCostate N L f x₀ u₀.ofLp (m + 1)) (dlam (m + 1)))
    (hΦ : ∀ m : Fin (N + 1), DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianControlDeriv L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u₀.ofLp m, u₀.ofLp m,
        discreteCostate N L f x₀ u₀.ofLp (m + 1)))
    (hf : ∀ m : Fin (N + 1), DifferentiableAt ℝ (fun p : E × ℝ ↦ f m p.1 p.2)
      (finiteHorizonTrajectory N f x₀ u₀.ofLp m, u₀.ofLp m))
    (hΨ : ∀ m : Fin (N + 1), DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianStateGrad L f m p.1 p.2.1 p.2.2)
      (finiteHorizonTrajectory N f x₀ u₀.ofLp m, u₀.ofLp m,
        discreteCostate N L f x₀ u₀.ofLp (m + 1))) :
    ∑ m : Fin (N + 1),
      deriv (fun v : ℝ ↦
        secondOrderHamiltonian L f j m (finiteHorizonTrajectory N f x₀ u₀.ofLp m) v
          (discreteCostate N L f x₀ u₀.ofLp (m + 1))
          (secondOrderBackwardCostate N L f x₀ u₀.ofLp j (m + 1))
          (secondOrderForwardCostate N L f x₀ u₀.ofLp j m)) (u₀.ofLp m) * δu.ofLp m =
      fderiv ℝ (fun y ↦ discreteHamiltonianControlDeriv L f j y (u₀.ofLp j)
          (discreteCostate N L f x₀ u₀.ofLp (j + 1)))
          (finiteHorizonTrajectory N f x₀ u₀.ofLp j) (dx j) +
        fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f j
          (finiteHorizonTrajectory N f x₀ u₀.ofLp j) v (discreteCostate N L f x₀ u₀.ofLp (j + 1)))
          (u₀.ofLp j) (δu.ofLp j) +
        fderiv ℝ (fun l ↦ discreteHamiltonianControlDeriv L f j
          (finiteHorizonTrajectory N f x₀ u₀.ofLp j) (u₀.ofLp j) l)
          (discreteCostate N L f x₀ u₀.ofLp (j + 1)) (dlam (j + 1)) := by
  let μ : ℕ → E := secondOrderForwardCostate N L f x₀ u₀.ofLp j
  let η : ℕ → E := secondOrderBackwardCostate N L f x₀ u₀.ofLp j
  have hstage : ∀ m : Fin (N + 1),
      deriv (fun v : ℝ ↦
        secondOrderHamiltonian L f j m (finiteHorizonTrajectory N f x₀ u₀.ofLp m) v
          (discreteCostate N L f x₀ u₀.ofLp (m + 1))
          (secondOrderBackwardCostate N L f x₀ u₀.ofLp j (m + 1))
          (secondOrderForwardCostate N L f x₀ u₀.ofLp j m))
          (u₀.ofLp m) * δu.ofLp m =
        (if (j : ℕ) = m then
          fderiv ℝ (fun y ↦ discreteHamiltonianControlDeriv L f m y (u₀.ofLp m)
              (discreteCostate N L f x₀ u₀.ofLp (m + 1)))
              (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (dx m) +
            fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f m
              (finiteHorizonTrajectory N f x₀ u₀.ofLp m) v
              (discreteCostate N L f x₀ u₀.ofLp (m + 1)))
              (u₀.ofLp m) (δu.ofLp m) +
            fderiv ℝ (fun l ↦ discreteHamiltonianControlDeriv L f m
              (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (u₀.ofLp m) l)
              (discreteCostate N L f x₀ u₀.ofLp (m + 1)) (dlam (m + 1))
        else 0) +
        (inner ℝ (η (m + 1)) (dx (m + 1)) - inner ℝ (η m) (dx m)) +
        (inner ℝ (μ m) (dlam m) - inner ℝ (μ (m + 1)) (dlam (m + 1))) := fun m ↦ by
    have hv := secondOrderHamiltonian_part_v N L f x₀ u₀.ofLp j m (δu.ofLp m)
      (hΦ m) (hf m) (hΨ m)
    have hx := secondOrderHamiltonian_part_x N L f x₀ u₀.ofLp j m (dx m) (hΦ m) (hf m) (hΨ m)
    have hl := secondOrderHamiltonian_part_lam N L f x₀ u₀.ofLp j m (dlam (m + 1)) (hΦ m) (hΨ m)
    have hdxs := congr_arg (inner ℝ (η (m + 1))) (hdx_succ m)
    rw [inner_add_right] at hdxs
    have hdlams := congr_arg (inner ℝ (μ m)) (hdlam_step m)
    rw [inner_add_right, inner_add_right] at hdlams
    dsimp only [η, μ] at hv hx hl hdxs hdlams ⊢
    by_cases hjm : (j : ℕ) = m <;> simp only [hjm, ↓reduceIte] at hv hx hl ⊢ <;> linarith
  simp_rw [hstage, Finset.sum_add_distrib]
  have hI : (∑ m : Fin (N + 1), if (j : ℕ) = m then
        fderiv ℝ (fun y ↦ discreteHamiltonianControlDeriv L f m y (u₀.ofLp m)
            (discreteCostate N L f x₀ u₀.ofLp (m + 1)))
            (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (dx m) +
          fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f m
            (finiteHorizonTrajectory N f x₀ u₀.ofLp m) v
            (discreteCostate N L f x₀ u₀.ofLp (m + 1)))
            (u₀.ofLp m) (δu.ofLp m) +
          fderiv ℝ (fun l ↦ discreteHamiltonianControlDeriv L f m
            (finiteHorizonTrajectory N f x₀ u₀.ofLp m) (u₀.ofLp m) l)
            (discreteCostate N L f x₀ u₀.ofLp (m + 1)) (dlam (m + 1))
      else 0) =
      fderiv ℝ (fun y ↦ discreteHamiltonianControlDeriv L f j y (u₀.ofLp j)
          (discreteCostate N L f x₀ u₀.ofLp (j + 1)))
          (finiteHorizonTrajectory N f x₀ u₀.ofLp j) (dx j) +
        fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f j
          (finiteHorizonTrajectory N f x₀ u₀.ofLp j) v (discreteCostate N L f x₀ u₀.ofLp (j + 1)))
          (u₀.ofLp j) (δu.ofLp j) +
        fderiv ℝ (fun l ↦ discreteHamiltonianControlDeriv L f j
          (finiteHorizonTrajectory N f x₀ u₀.ofLp j) (u₀.ofLp j) l)
          (discreteCostate N L f x₀ u₀.ofLp (j + 1)) (dlam (j + 1)) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; simp [show (j : ℕ) ≠ m from fun h ↦ hmj (Fin.ext h).symm]
    · intro hj_abs; exact (hj_abs (Finset.mem_univ j)).elim
  have htel_η : ∑ m : Fin (N + 1),
      (inner ℝ (η (m + 1)) (dx (m + 1)) - inner ℝ (η m) (dx m)) = 0 := by
    let g : ℕ → ℝ := fun m ↦ inner ℝ (η m) (dx m)
    change ∑ m : Fin (N + 1), (g (m + 1) - g m) = 0
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m), Finset.sum_range_sub]
    simp [g, η, hdx0]
  have htel_μ : ∑ m : Fin (N + 1),
      (inner ℝ (μ m) (dlam m) - inner ℝ (μ (m + 1)) (dlam (m + 1))) = 0 := by
    let g : ℕ → ℝ := fun m ↦ inner ℝ (μ m) (dlam m)
    change ∑ m : Fin (N + 1), (g m - g (m + 1)) = 0
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ g m - g (m + 1)), Finset.sum_range_sub']
    simp [g, μ, hdlam_term]
  rw [hI, htel_η, htel_μ, add_zero, add_zero]

/-- **Second-order discrete-time adjoint Hessian theorem**:
Under `C^2` regularity of `L k` and `f k` along the rolled-out trajectory at `u₀`, the `(j, k)`
entry of `Optimization.hessianMatrix` of `discreteCost` at `u₀` equals
`∂(H^{(2)}_j(k))/∂u_k` evaluated along the first-order trajectory `(x_k, u_k, λ_{k+1})` and
coupled second-order forward/backward costates `(μ_k, η_{k+1})`. -/
theorem hessianMatrix_discreteCost_eq (N : ℕ) (L : ℕ → E → ℝ → ℝ) (f : ℕ → E → ℝ → E)
    (x₀ : E) (u₀ : EuclideanSpace ℝ (Fin (N + 1)))
    (hL : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun p : E × ℝ ↦ L k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (hf : ∀ k : Fin (N + 1),
      ContDiffAt ℝ 2 (fun p : E × ℝ ↦ f k p.1 p.2)
        (finiteHorizonTrajectory N f x₀ u₀.ofLp k, u₀.ofLp k))
    (j k₀ : Fin (N + 1)) :
    Optimization.hessianMatrix
        (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ discreteCost N L f x₀ u.ofLp) u₀ j k₀ =
      deriv (fun v : ℝ ↦
        secondOrderHamiltonian L f j k₀
          (finiteHorizonTrajectory N f x₀ u₀.ofLp k₀) v
          (discreteCostate N L f x₀ u₀.ofLp (k₀ + 1))
          (secondOrderBackwardCostate N L f x₀ u₀.ofLp j (k₀ + 1))
          (secondOrderForwardCostate N L f x₀ u₀.ofLp j k₀))
        (u₀.ofLp k₀) := by
  let J : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun u ↦ discreteCost N L f x₀ u.ofLp
  have hJ_c2 : ContDiffAt ℝ 2 J u₀ := contDiffAt_discreteCost N L f x₀ u₀ hL hf
  have hsymm : (Optimization.hessianMatrix J u₀).IsSymm := Optimization.hessianMatrix_isSymm hJ_c2
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ J) u₀ :=
    (hJ_c2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let δu : EuclideanSpace ℝ (Fin (N + 1)) := EuclideanSpace.single k₀ (1 : ℝ)
  have hhess_jk : Optimization.hessianMatrix J u₀ j k₀ =
      (fderiv ℝ (gradient J) u₀ δu).ofLp j := by
    have hkj : Optimization.hessianMatrix J u₀ j k₀ = Optimization.hessianMatrix J u₀ k₀ j :=
      congr_fun (congr_fun hsymm k₀) j
    rw [hkj, Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd k₀ j]
  have hx_c2 := contDiffAt_finiteHorizonTrajectory N f x₀ u₀ hf
  have hlam_c1 := contDiffAt_discreteCostate N L f x₀ u₀ hL hf
  let xFn : ℕ → EuclideanSpace ℝ (Fin (N + 1)) → E :=
    fun m u ↦ finiteHorizonTrajectory N f x₀ u.ofLp m
  let lamFn : ℕ → EuclideanSpace ℝ (Fin (N + 1)) → E :=
    fun m u ↦ discreteCostate N L f x₀ u.ofLp m
  let Vj : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun u ↦ discreteHamiltonianControlDeriv L f j (xFn j u) (u.ofLp j) (lamFn (j + 1) u)
  have hgrad_ev : (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ (gradient J u).ofLp j) =ᶠ[𝓝 u₀] Vj := by
    have hev : ∀ m : Fin (N + 1), ∀ᶠ u in 𝓝 u₀,
        DifferentiableAt ℝ (fun p : E × ℝ ↦ L m p.1 p.2) (xFn m u, u.ofLp m) ∧
        DifferentiableAt ℝ (fun p : E × ℝ ↦ f m p.1 p.2) (xFn m u, u.ofLp m) := fun m ↦ by
      have hpair : ContinuousAt
          (fun u : EuclideanSpace ℝ (Fin (N + 1)) ↦ (xFn m u, u.ofLp m)) u₀ :=
        ((hx_c2 m (Nat.le_of_lt m.isLt)).continuousAt).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) m).continuous.continuousAt)
      filter_upwards [hpair.eventually ((hL m).eventually (by simp)),
        hpair.eventually ((hf m).eventually (by simp))] with u huL huf
      exact ⟨huL.differentiableAt two_ne_zero, huf.differentiableAt two_ne_zero⟩
    filter_upwards [Filter.eventually_all.2 hev] with u hu
    exact gradient_discreteCost_euclidean_apply N L f x₀ u (fun m ↦ (hu m).1) (fun m ↦ (hu m).2) j
  have hgrad_diff : DifferentiableAt ℝ (gradient J) u₀ :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (N + 1)))).symm.toLinearIsometry.toContinuousLinearMap
        |>.differentiableAt.comp u₀ hdiff_fd
  have hVj_deriv : (fderiv ℝ (gradient J) u₀ δu).ofLp j = fderiv ℝ Vj u₀ δu := by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp u₀ hgrad_diff.hasFDerivAt
    have h1 : (fderiv ℝ (gradient J) u₀ δu).ofLp j =
        fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ gradient J) u₀ δu := by
      rw [hcomp.fderiv]; rfl
    have hcomp_ev : (⇑(EuclideanSpace.proj (𝕜 := ℝ) j) ∘ gradient J) =ᶠ[𝓝 u₀] Vj := hgrad_ev
    rw [h1, hcomp_ev.fderiv_eq]
  rw [hhess_jk, hVj_deriv]
  let dx : ℕ → E := fun m ↦ fderiv ℝ (xFn m) u₀ δu
  let dlam : ℕ → E := fun m ↦ fderiv ℝ (lamFn m) u₀ δu
  have hΦ_diff : ∀ m : Fin (N + 1), DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianControlDeriv L f m p.1 p.2.1 p.2.2)
      (xFn m u₀, u₀.ofLp m, lamFn (m + 1) u₀) := fun m ↦
    (contDiffAt_discreteHamiltonianControlDeriv L f m (lamFn (m + 1) u₀)
      (hL m) (hf m)).differentiableAt one_ne_zero
  have hΨ_diff : ∀ m : Fin (N + 1), DifferentiableAt ℝ
      (fun p : E × ℝ × E ↦ discreteHamiltonianStateGrad L f m p.1 p.2.1 p.2.2)
      (xFn m u₀, u₀.ofLp m, lamFn (m + 1) u₀) := fun m ↦
    (contDiffAt_discreteHamiltonianStateGrad L f m (lamFn (m + 1) u₀)
      (hL m) (hf m)).differentiableAt one_ne_zero
  have hf_diff : ∀ m : Fin (N + 1), DifferentiableAt ℝ
      (fun p : E × ℝ ↦ f m p.1 p.2) (xFn m u₀, u₀.ofLp m) := fun m ↦
    (hf m).differentiableAt two_ne_zero
  have hdx0 : dx 0 = 0 := by
    have hconst : xFn 0 = fun _ ↦ x₀ := funext fun u ↦ finiteHorizonTrajectory_zero N f x₀ u.ofLp
    simp [dx, hconst]
  have hdlam_term : dlam (N + 1) = 0 := by
    have hconst : lamFn (N + 1) = fun _ ↦ 0 :=
      funext fun u ↦ discreteCostate_terminal N L f x₀ u.ofLp
    simp [dlam, hconst]
  have hdx_succ : ∀ m : Fin (N + 1), dx (m + 1) =
      fderiv ℝ (fun y ↦ f m y (u₀.ofLp m)) (xFn m u₀) (dx m) +
        fderiv ℝ (fun v ↦ f m (xFn m u₀) v) (u₀.ofLp m) (δu.ofLp m) := fun m ↦ by
    have hxm_diff := (hx_c2 m (Nat.le_of_lt m.isLt)).differentiableAt two_ne_zero
    have hfeq : xFn (m + 1) = fun u ↦ f m (xFn m u) (u.ofLp m) :=
      funext fun u ↦ finiteHorizonTrajectory_succ_fin N f x₀ u.ofLp m
    dsimp only [dx]; rw [hfeq]
    have hp := prod₂_partials (hf_diff m) hxm_diff
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt δu
    rw [((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt (x := u₀)).fderiv] at hp
    exact hp
  have hdlam_step : ∀ m : Fin (N + 1), dlam m =
      fderiv ℝ (fun y ↦ discreteHamiltonianStateGrad L f m y (u₀.ofLp m) (lamFn (m + 1) u₀))
          (xFn m u₀) (dx m) +
        fderiv ℝ (fun v ↦ discreteHamiltonianStateGrad L f m (xFn m u₀) v (lamFn (m + 1) u₀))
          (u₀.ofLp m) (δu.ofLp m) +
        fderiv ℝ (fun l ↦ discreteHamiltonianStateGrad L f m (xFn m u₀) (u₀.ofLp m) l)
          (lamFn (m + 1) u₀) (dlam (m + 1)) := fun m ↦ by
    have hxm_diff := (hx_c2 m (Nat.le_of_lt m.isLt)).differentiableAt two_ne_zero
    have hlm1_diff :=
      (hlam_c1 (m + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt))).differentiableAt one_ne_zero
    have hleq : lamFn m = fun u ↦
        discreteHamiltonianStateGrad L f m (xFn m u) (u.ofLp m) (lamFn (m + 1) u) :=
      funext fun u ↦ discreteCostate_step_fin N L f x₀ u.ofLp m
    dsimp only [dlam, dx]; rw [hleq]
    have hp := prod₃_partials (hΨ_diff m) hxm_diff
      (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt hlm1_diff δu
    rw [((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt (x := u₀)).fderiv] at hp
    exact hp
  have hVj_eval : fderiv ℝ Vj u₀ δu =
      fderiv ℝ (fun y ↦ discreteHamiltonianControlDeriv L f j y (u₀.ofLp j) (lamFn (j + 1) u₀))
          (xFn j u₀) (dx j) +
        fderiv ℝ (fun v ↦ discreteHamiltonianControlDeriv L f j (xFn j u₀) v (lamFn (j + 1) u₀))
          (u₀.ofLp j) (δu.ofLp j) +
        fderiv ℝ (fun l ↦ discreteHamiltonianControlDeriv L f j (xFn j u₀) (u₀.ofLp j) l)
          (lamFn (j + 1) u₀) (dlam (j + 1)) := by
    have hxj_diff := (hx_c2 j (Nat.le_of_lt j.isLt)).differentiableAt two_ne_zero
    have hlj1_diff :=
      (hlam_c1 (j + 1) (Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt))).differentiableAt one_ne_zero
    have hp := prod₃_partials (hΦ_diff j) hxj_diff
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt hlj1_diff δu
    rw [((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := u₀)).fderiv] at hp
    exact hp
  have hsum_id := secondOrderHamiltonian_sum_eq N L f x₀ u₀ δu j dx dlam hdx0 hdlam_term
    hdx_succ hdlam_step hΦ_diff hf_diff hΨ_diff
  rw [← hVj_eval] at hsum_id
  rw [← hsum_id, Finset.sum_eq_single k₀]
  · simp [δu]
  · intro m _ hmk; simp [show δu.ofLp m = 0 by simp [δu, hmk]]
  · intro hk_abs; exact (hk_abs (Finset.mem_univ k₀)).elim

end SecondOrderHessian

/-! ### 4. Concrete Two-State Nonlinear Two-Step Benchmark -/

section Benchmark

private def benchmarkPoly (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (u.ofLp 0) ^ 2 + (1 + (u.ofLp 0) ^ 2) ^ 2 + (1 / 2 : ℝ) * (u.ofLp 1) ^ 2

private lemma hasGradientAt_benchmarkPoly (u : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt benchmarkPoly
      (WithLp.toLp 2 ![u.ofLp 0 + 4 * (1 + (u.ofLp 0) ^ 2) * u.ofLp 0, u.ofLp 1]) u := by
  let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let q1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w.ofLp 0) ^ 2)
      ((u.ofLp 0) • q0) u := by
    refine (((q0.hasFDerivAt (x := u)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [q0]; ring
  have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 + (w.ofLp 0) ^ 2) ^ 2)
      ((4 * (1 + (u.ofLp 0) ^ 2) * u.ofLp 0) • q0) u := by
    have hi : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 1 + (w.ofLp 0) ^ 2)
        ((2 * u.ofLp 0) • q0) u :=
      (((q0.hasFDerivAt (x := u)).pow 2).const_add 1).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [q0])
    refine (hi.pow 2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [q0]; ring
  have h3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (w.ofLp 1) ^ 2)
      ((u.ofLp 1) • q1) u := by
    refine (((q1.hasFDerivAt (x := u)).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [q1]; ring
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [q0, q1, PiLp.inner_apply, Fin.sum_univ_two]; ring

private lemma hasFDerivAt_gradient_benchmarkPoly_zero :
    let q0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
    let q1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
    HasFDerivAt (gradient benchmarkPoly)
      (((5 : ℝ) • q0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        q1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) 0 := by
  intro q0 q1
  have hgrad_fn : gradient benchmarkPoly = fun u : EuclideanSpace ℝ (Fin 2) ↦
      (u.ofLp 0 + 4 * (1 + (u.ofLp 0) ^ 2) * u.ofLp 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (u.ofLp 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext u i; rw [(hasGradientAt_benchmarkPoly u).gradient]; fin_cases i <;> simp
  rw [hgrad_fn]
  have hq0 := q0.hasFDerivAt (x := (0 : EuclideanSpace ℝ (Fin 2)))
  have hpow : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u.ofLp 0) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
    simpa [q0] using hq0.pow 2
  have hg0 : HasFDerivAt
      (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0 + 4 * (1 + (u.ofLp 0) ^ 2) * u.ofLp 0)
      ((5 : ℝ) • q0) 0 := by
    refine (hq0.add ((hpow.const_add 1 |>.const_mul (4 : ℝ)).mul hq0)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [q0]; ring
  exact (hg0.smul_const _).add ((q1.hasFDerivAt (x := 0)).smul_const _)

/-- **Two-state nonlinear two-step benchmark**:
On `EuclideanSpace ℝ (Fin 2)` with horizon `N = 1`, `x₀ = (1, 0)`,
`f(x, v) = (x₀ + v, x₁ + x₀² + v²)`, and `L(x, v) = x₁² + v² / 2`, every $C^2$ regularity
hypothesis of `hasGradientAt_discreteCost_euclidean` and `hessianMatrix_discreteCost_eq` holds
at `u₀ = 0`, producing `λ₂ = 0`, `λ₁ = (0, 2)`, zero gradient, and `hessianMatrix = diag(5, 1)`
matching the second-order Hamiltonian formula. -/
theorem discreteAdjoint_nonlinear_benchmark :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ x v ↦
      WithLp.toLp 2 ![x.ofLp 0 + v, x.ofLp 1 + (x.ofLp 0) ^ 2 + v ^ 2]
    let L : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ x v ↦
      (x.ofLp 1) ^ 2 + (1 / 2 : ℝ) * v ^ 2
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    (∀ k : Fin 2, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ L k p.1 p.2)) ∧
    (∀ k : Fin 2, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f k p.1 p.2)) ∧
    discreteCostate 1 L f x₀ u₀.ofLp 2 = 0 ∧
    discreteCostate 1 L f x₀ u₀.ofLp 1 = WithLp.toLp 2 ![0, 2] ∧
    gradient (fun u : EuclideanSpace ℝ (Fin 2) ↦ discreteCost 1 L f x₀ u.ofLp) u₀ = 0 ∧
    Optimization.hessianMatrix
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ discreteCost 1 L f x₀ u.ofLp) u₀ =
      Matrix.of ![![(5 : ℝ), 0], ![0, 1]] ∧
    (∀ j k : Fin 2,
      Optimization.hessianMatrix
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ discreteCost 1 L f x₀ u.ofLp) u₀ j k =
        deriv (fun v : ℝ ↦
          secondOrderHamiltonian L f j k
            (finiteHorizonTrajectory 1 f x₀ u₀.ofLp k) v
            (discreteCostate 1 L f x₀ u₀.ofLp (k + 1))
            (secondOrderBackwardCostate 1 L f x₀ u₀.ofLp j (k + 1))
            (secondOrderForwardCostate 1 L f x₀ u₀.ofLp j k))
          (u₀.ofLp k)) := by
  intro x₀ f L u₀
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ discreteCost 1 L f x₀ u.ofLp
  let p0 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let p1 : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  let pv : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
  have hL_c2 : ∀ k : Fin 2, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ L k p.1 p.2) :=
    fun _ ↦ (p1.contDiff.pow 2).add (contDiff_const.mul (pv.contDiff.pow 2))
  have hf_eq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f 0 p.1 p.2) = fun p ↦
      (p0 p + pv p) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (p1 p + (p0 p) ^ 2 + (pv p) ^ 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext p i; fin_cases i <;> simp [p0, p1, pv, f]
  have hf_c2 : ∀ k : Fin 2, ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f k p.1 p.2) :=
    fun _ ↦ hf_eq ▸ ((p0.contDiff.add pv.contDiff).smul contDiff_const).add
      (((p1.contDiff.add (p0.contDiff.pow 2)).add (pv.contDiff.pow 2)).smul contDiff_const)
  have hJ_eq : J = benchmarkPoly := funext fun u ↦ by
    have hx0 : finiteHorizonTrajectory 1 f x₀ u.ofLp 0 = x₀ := rfl
    have hx1 : finiteHorizonTrajectory 1 f x₀ u.ofLp 1 =
        WithLp.toLp 2 ![1 + u.ofLp 0, 1 + (u.ofLp 0) ^ 2] := by
      rw [finiteHorizonTrajectory_succ_of_lt 1 f x₀ u.ofLp (by omega), hx0]
      ext i; fin_cases i <;> simp [f, x₀]
    rw [show J u = L 0 (finiteHorizonTrajectory 1 f x₀ u.ofLp 0) (u.ofLp 0) +
        L 1 (finiteHorizonTrajectory 1 f x₀ u.ofLp 1) (u.ofLp 1) from by
      simp [J, discreteCost_apply, Fin.sum_univ_two]]
    rw [hx0, hx1]; simp [L, x₀, benchmarkPoly]; ring
  have hlam2 : discreteCostate 1 L f x₀ u₀.ofLp 2 = 0 := discreteCostate_terminal 1 L f x₀ u₀.ofLp
  have hlam1 : discreteCostate 1 L f x₀ u₀.ofLp 1 = WithLp.toLp 2 ![0, 2] := by
    rw [discreteCostate_step 1 L f x₀ u₀.ofLp (le_rfl), hlam2,
      discreteHamiltonianStateGrad_zero_costate]
    have hx1_0 : finiteHorizonTrajectory 1 f x₀ u₀.ofLp 1 = WithLp.toLp 2 ![1, 1] := by
      rw [finiteHorizonTrajectory_succ_of_lt 1 f x₀ u₀.ofLp (by omega),
        finiteHorizonTrajectory_zero]
      ext i; fin_cases i <;> simp [f, x₀, u₀]
    rw [hx1_0]
    have hgrad1 : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ L 1 y (u₀.ofLp ⟨1, by omega⟩))
        (WithLp.toLp 2 ![0, 2]) (WithLp.toLp 2 ![1, 1]) := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hproj1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
        (x := WithLp.toLp 2 ![1, 1])
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 1) ^ 2)
          ((2 * (1 : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
          (WithLp.toLp 2 ![1, 1]) := by simpa [pow_one, mul_comm] using hproj1.pow 2
      refine (hsq.add_const ((1 / 2 : ℝ) * (0 : ℝ) ^ 2)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    simpa [L, u₀] using hgrad1.gradient
  have hgrad0 : gradient J u₀ = 0 := by
    rw [hJ_eq, (hasGradientAt_benchmarkPoly u₀).gradient]; ext i; fin_cases i <;> simp [u₀]
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ J) u₀ :=
    ((contDiffAt_discreteCost 1 L f x₀ u₀ (fun k ↦ (hL_c2 k).contDiffAt)
      (fun k ↦ (hf_c2 k).contDiffAt)).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hhess_mat : Optimization.hessianMatrix J u₀ = Matrix.of ![![(5 : ℝ), 0], ![0, 1]] := by
    ext j k
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff_fd j k, hJ_eq]
    change ((fderiv ℝ (gradient benchmarkPoly) 0) (EuclideanSpace.single j 1)).ofLp k = _
    rw [hasFDerivAt_gradient_benchmarkPoly_zero.fderiv]
    fin_cases j <;> fin_cases k <;> simp [ContinuousLinearMap.smulRight_apply]
  refine ⟨hL_c2, hf_c2, hlam2, hlam1, hgrad0, hhess_mat, fun j k ↦
    hessianMatrix_discreteCost_eq 1 L f x₀ u₀ (fun k ↦ (hL_c2 k).contDiffAt)
      (fun k ↦ (hf_c2 k).contDiffAt) j k⟩

end Benchmark

end PaperLib.Dynamics
