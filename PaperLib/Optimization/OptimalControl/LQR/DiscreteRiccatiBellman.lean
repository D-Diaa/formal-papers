/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.Riccati.FiniteHorizon
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Optimization.Control.Controllability.ReachabilityMatrix
import PaperLib.Optimization.Control.Riccati.Convergence
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import Mathlib.Probability.Independence.Integration
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Discrete-Time LQR: Bellman Dynamic Programming, Stochastic Certainty Equivalence, and DARE

This module develops discrete-time linear-quadratic regulator (LQR) synthesis over
finite-dimensional real state and input spaces under standard Lean axioms:

1. **Discrete Riccati operator and backward Bellman recursion**: backward Riccati value matrices,
   time-varying feedback gains, and quadratic Bellman value functions on canonical `Matrix` carriers
   over `ℝ`, with symmetry, positive semidefiniteness, stabilized Joseph form, and Loewner
   monotonicity.
2. **Finite-horizon Bellman dynamic programming**: single-step `IsLeast` characterization and
   complete finite-horizon value-function optimality and uniqueness of the optimal state-feedback
   law.
3. **Stochastic additive-noise LQR and certainty equivalence**: noisy affine trajectories, pathwise
   costs, trace-covariance evaluation, zero cross-expectation under independence, expected-cost
   completion of squares with additive noise penalty `∑ Tr(P_{t+1} Σ_w)`, and certainty-equivalence
   optimality.
4. **Infinite-horizon DARE monotone fixed-point and stabilization**: unified convergence, unique
   stabilizing solution, closed-loop Schur stability, and infinite-horizon optimal feedback.

## Main definitions

* `PaperLib.Optimization.OptimalControl.LQR.riccatiStep`: discrete-time Riccati operator
  $\mathcal{T}_{A, B, Q, R}(P)$.
* `PaperLib.Optimization.OptimalControl.LQR.backwardRiccati`: backward Riccati value-function
  matrices $P_t = P^{(N - t)}$ with terminal condition $P_N = P_f$.
* `PaperLib.Optimization.OptimalControl.LQR.backwardGain`: time-varying backward LQR feedback
  gain $K_t = (R + B^\top P_{t+1} B)^{-1} B^\top P_{t+1} A$.
* `PaperLib.Optimization.OptimalControl.LQR.bellmanValueQuad`: quadratic Bellman value function
  $V_P(x) = x^\top P x$.
* `PaperLib.Optimization.OptimalControl.LQR.stochasticTrajectory`: noisy affine state trajectory
  $x(t, \omega)$ under additive disturbance $w(t, \omega)$.
* `PaperLib.Optimization.OptimalControl.LQR.stochasticFiniteCost`: pathwise finite-horizon
  stochastic LQR cost $J_N(\omega)$.
* `PaperLib.Optimization.OptimalControl.LQR.stochasticOptimalTrajectory`,
  `PaperLib.Optimization.OptimalControl.LQR.stochasticOptimalControl`: certainty-equivalence
  closed-loop trajectory and state-feedback law.

## Main results

* `PaperLib.Optimization.OptimalControl.LQR.isSymm_riccatiStep`,
  `PaperLib.Optimization.OptimalControl.LQR.posSemidef_riccatiStep`,
  `PaperLib.Optimization.OptimalControl.LQR.riccatiStep_loewner_mono`,
  `PaperLib.Optimization.OptimalControl.LQR.riccatiStep_eq_joseph`,
  `PaperLib.Optimization.OptimalControl.LQR.backwardRiccati_step`,
  `PaperLib.Optimization.OptimalControl.LQR.posSemidef_backwardRiccati`,
  `PaperLib.Optimization.OptimalControl.LQR.bellmanValueQuad_nonneg`: structural, positivity,
  Joseph, and monotonicity properties of the backward Riccati recursion.
* `PaperLib.Optimization.OptimalControl.LQR.bellman_oneStep_isLeast`,
  `PaperLib.Optimization.OptimalControl.LQR.finiteHorizonLQR_bellman_optimalGain`: single-step and
  finite-horizon Bellman dynamic programming optimality and feedback uniqueness.
* `PaperLib.Optimization.OptimalControl.LQR.integral_quadForm_eq_trace_mul`,
  `PaperLib.Optimization.OptimalControl.LQR.integral_cross_quadForm_eq_zero_of_indep`: trace
  covariance identity and zero cross-expectation under independence.
* `PaperLib.Optimization.OptimalControl.LQR.stochasticLQR_pathwise_completionOfSquares`
* `PaperLib.Optimization.OptimalControl.LQR.stochasticLQR_completionOfSquares_expectedCost`
* `PaperLib.Optimization.OptimalControl.LQR.stochasticLQR_completionOfSquares_expectedCost_of_indep`
* `PaperLib.Optimization.OptimalControl.LQR.stochasticLQR_certaintyEquivalence_optimal`
* `PaperLib.Optimization.OptimalControl.LQR.stochasticLQR_certaintyEquivalence_optimal_of_indep`:
  stochastic LQR completion of squares and certainty-equivalence optimality.
* `PaperLib.Optimization.OptimalControl.LQR.dare_monotoneFixedPoint_stabilizing`,
  `PaperLib.Optimization.OptimalControl.LQR.dare_monotoneFixedPoint_stabilizing_of_posSemidef`:
  infinite-horizon DARE monotone convergence, unique stabilizing solution, and optimal feedback.

## References

* D. P. Bertsekas, *Dynamic Programming and Optimal Control*, Vol. I, 4th ed., Athena Scientific,
  2017, Sections 3.1 and 4.1.
* P. Lancaster and L. Rodman, *Algebraic Riccati Equations*, Oxford Science Publications, Clarendon
  Press, Oxford, 1995, Chapters 12 and 13.
* B. D. O. Anderson and J. B. Moore, *Optimal Control: Linear Quadratic Methods*, Prentice-Hall,
  Englewood Cliffs, NJ, 1990, Chapters 2--4.

## Tags

LQR, discrete Riccati equation, DARE, Bellman equation, dynamic programming, certainty equivalence
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix MatrixOrder

namespace PaperLib.Optimization.OptimalControl.LQR

/-! ### Private matrix and probability helpers -/

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma dotProduct_mulVec_eq_double_sum {n : Type*} [Fintype n] (P : Matrix n n ℝ)
    (u v : n → ℝ) : u ⬝ᵥ (P *ᵥ v) = ∑ i : n, ∑ j : n, P i j * (u i * v j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma trace_mul_eq_double_sum_of_symm {n : Type*} [Fintype n] (P covW : Matrix n n ℝ)
    (hSymm : covW.IsSymm) : (P * covW).trace = ∑ i : n, ∑ j : n, P i j * covW i j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hSymm.apply j i]

private lemma integrable_linear_combo_aux {Ω n m : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {x : Ω → n → ℝ} {u : Ω → m → ℝ}
    (hx : ∀ j : n, Integrable (fun ω ↦ x ω j) μ)
    (hu : ∀ r : m, Integrable (fun ω ↦ u ω r) μ) (i : n) :
    Integrable (fun ω ↦ (A *ᵥ x ω + B *ᵥ u ω) i) μ := by
  have heq : (fun ω ↦ (A *ᵥ x ω + B *ᵥ u ω) i) =
      fun ω ↦ (∑ j : n, A i j * x ω j) + ∑ r : m, B i r * u ω r := by
    ext ω
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun j _ ↦ (hx j).const_mul (A i j)).add
    (integrable_finsetSum Finset.univ fun r _ ↦ (hu r).const_mul (B i r))

private lemma indepFun_linear_combo {Ω n m : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {x : Ω → n → ℝ} {u : Ω → m → ℝ} {w : Ω → n → ℝ}
    (h : IndepFun (fun ω ↦ (x ω, u ω)) w μ) :
    IndepFun (fun ω ↦ A *ᵥ x ω + B *ᵥ u ω) w μ := by
  have hcont : Continuous fun p : (n → ℝ) × (m → ℝ) ↦ A *ᵥ p.1 + B *ᵥ p.2 :=
    continuous_pi fun i ↦ by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      fun_prop
  exact h.comp hcont.measurable measurable_id

end PrivateHelpers

/-! ### 1. Discrete Riccati Operator and Backward Bellman Recursion -/

section RiccatiAndBackwardRecursion

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The **discrete-time Riccati operator**
$\mathcal{T}_{A, B, Q, R}(P) = Q + A^\top P A - A^\top P B (R + B^\top P B)^{-1} B^\top P A$. -/
noncomputable def riccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.riccatiStep A B Q R P

/-- Explicit matrix formula for `riccatiStep`. -/
theorem riccatiStep_eq_matrix [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    riccatiStep A B Q R P =
      Q + Aᵀ * P * A - Aᵀ * P * B * (Matrix.lqrControlHessian B R P)⁻¹ * (Bᵀ * P * A) :=
  Matrix.riccatiStep_def A B Q R P

/-- `riccatiStep` preserves matrix symmetry whenever `Q`, `R`, and `P` are symmetric. -/
theorem isSymm_riccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) :
    (riccatiStep A B Q R P).IsSymm :=
  Matrix.isSymm_riccatiStep A B hQ hR hP

/-- `riccatiStep` preserves positive semidefiniteness when $Q \succeq 0$, $R \succ 0$, and
$P \succeq 0$. -/
theorem posSemidef_riccatiStep [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    (riccatiStep A B Q R P).PosSemidef :=
  Matrix.posSemidef_riccatiStep A B hQ hR hP

/-- Loewner monotonicity of `riccatiStep`: if $0 \preceq P_1 \preceq P_2$, then
$\mathcal{T}_{A, B, Q, R}(P_1) \preceq \mathcal{T}_{A, B, Q, R}(P_2)$. -/
theorem riccatiStep_loewner_mono [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP₁ : P₁.PosSemidef) (hP₂₁ : (P₂ - P₁).PosSemidef) :
    (riccatiStep A B Q R P₂ - riccatiStep A B Q R P₁).PosSemidef :=
  Matrix.posSemidef_riccatiStep_sub_riccatiStep A B hQ hR hP₁ hP₂₁

/-- Symmetric positive-semidefinite Joseph representation of `riccatiStep`. -/
theorem riccatiStep_eq_joseph [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef) :
    riccatiStep A B Q R P =
      Q + (Matrix.lqrGain A B R P)ᵀ * R * Matrix.lqrGain A B R P +
        (A - B * Matrix.lqrGain A B R P)ᵀ * P * (A - B * Matrix.lqrGain A B R P) :=
  Matrix.riccatiStep_eq_joseph A B hQ hR hP

/-- **Backward Riccati value-function matrices** $P_t = P^{(N - t)}$ indexed by forward time
$t \in \{0, \dots, N\}$, with terminal condition $P_N = P_f$. -/
noncomputable def backwardRiccati [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N t : ℕ) : Matrix n n ℝ :=
  Matrix.riccatiIter A B Q R Pf (N - t)

/-- Evaluation of `backwardRiccati` in terms of `Matrix.riccatiIter`. -/
theorem backwardRiccati_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N t : ℕ) :
    backwardRiccati A B Q R Pf N t = Matrix.riccatiIter A B Q R Pf (N - t) := by rfl

/-- Terminal boundary condition $P_N = P_f$ for `backwardRiccati`. -/
@[simp, grind =]
theorem backwardRiccati_terminal [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) :
    backwardRiccati A B Q R Pf N N = Pf := by
  rw [backwardRiccati_apply, Nat.sub_self, Matrix.riccatiIter_zero]

/-- For $t \ge N$, `backwardRiccati` equals the terminal matrix $P_f$. -/
theorem backwardRiccati_of_le [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) {N t : ℕ} (ht : N ≤ t) :
    backwardRiccati A B Q R Pf N t = Pf := by
  rw [backwardRiccati_apply, Nat.sub_eq_zero_of_le ht, Matrix.riccatiIter_zero]

/-- Backward Bellman recursion step: for $t < N$, $P_t = \mathcal{T}_{A, B, Q, R}(P_{t + 1})$. -/
theorem backwardRiccati_step [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) {N t : ℕ} (ht : t < N) :
    backwardRiccati A B Q R Pf N t =
      riccatiStep A B Q R (backwardRiccati A B Q R Pf N (t + 1)) := by
  have hsub : N - t = (N - (t + 1)) + 1 := by omega
  rw [backwardRiccati_apply, hsub, Matrix.riccatiIter_succ, riccatiStep, backwardRiccati_apply]

/-- Every backward Riccati matrix $P_t$ is positive semidefinite when $Q \succeq 0$, $R \succ 0$,
and $P_f \succeq 0$. -/
theorem posSemidef_backwardRiccati [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef) (N t : ℕ) :
    (backwardRiccati A B Q R Pf N t).PosSemidef :=
  Matrix.posSemidef_riccatiIter A B hQ hR hPf (N - t)

/-- **Time-varying backward LQR feedback gain**
$K_t = (R + B^\top P_{t + 1} B)^{-1} B^\top P_{t + 1} A$. -/
noncomputable def backwardGain [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N t : ℕ) : Matrix m n ℝ :=
  Matrix.lqrGain A B R (backwardRiccati A B Q R Pf N (t + 1))

/-- Evaluation of `backwardGain` in terms of `Matrix.lqrGain`. -/
theorem backwardGain_apply [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N t : ℕ) :
    backwardGain A B Q R Pf N t =
      Matrix.lqrGain A B R (backwardRiccati A B Q R Pf N (t + 1)) := by rfl

/-- **Quadratic Bellman value function** $V_P(x) = x^\top P x$. -/
def bellmanValueQuad (P : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (P *ᵥ x)

/-- Evaluation of `bellmanValueQuad`. -/
theorem bellmanValueQuad_apply (P : Matrix n n ℝ) (x : n → ℝ) :
    bellmanValueQuad P x = x ⬝ᵥ (P *ᵥ x) := by rfl

/-- The quadratic Bellman value vanishes at `x = 0`. -/
@[simp]
theorem bellmanValueQuad_zero (P : Matrix n n ℝ) : bellmanValueQuad P 0 = 0 := by
  simp only [bellmanValueQuad_apply, Matrix.mulVec_zero, dotProduct_zero]

/-- The quadratic Bellman value vanishes for the zero cost matrix. -/
@[simp]
theorem bellmanValueQuad_zero_matrix (x : n → ℝ) :
    bellmanValueQuad (0 : Matrix n n ℝ) x = 0 := by
  simp only [bellmanValueQuad_apply, Matrix.zero_mulVec, dotProduct_zero]

/-- Symmetry under negation: `bellmanValueQuad P (-x) = bellmanValueQuad P x`. -/
@[simp]
theorem bellmanValueQuad_neg (P : Matrix n n ℝ) (x : n → ℝ) :
    bellmanValueQuad P (-x) = bellmanValueQuad P x := by
  simp only [bellmanValueQuad_apply, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- Quadratic homogeneity: `bellmanValueQuad P (c • x) = c ^ 2 * bellmanValueQuad P x`. -/
theorem bellmanValueQuad_smul (P : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    bellmanValueQuad P (c • x) = c ^ 2 * bellmanValueQuad P x := by
  simp only [bellmanValueQuad_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

/-- Nonnegativity of `bellmanValueQuad P x` when `P.PosSemidef`. -/
theorem bellmanValueQuad_nonneg {P : Matrix n n ℝ} (hP : P.PosSemidef) (x : n → ℝ) :
    0 ≤ bellmanValueQuad P x :=
  posSemidef_quad_nonneg hP x

/-- Loewner monotonicity of `bellmanValueQuad`: if `(P₂ - P₁).PosSemidef`, then
`bellmanValueQuad P₁ x ≤ bellmanValueQuad P₂ x`. -/
theorem bellmanValueQuad_le_of_posSemidef_sub {P₁ P₂ : Matrix n n ℝ}
    (hP : (P₂ - P₁).PosSemidef) (x : n → ℝ) :
    bellmanValueQuad P₁ x ≤ bellmanValueQuad P₂ x := by
  have hnn : 0 ≤ x ⬝ᵥ ((P₂ - P₁) *ᵥ x) := posSemidef_quad_nonneg hP x
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  exact hnn

end RiccatiAndBackwardRecursion

/-! ### 2. Finite-Horizon Bellman Dynamic Programming & Optimality -/

section FiniteHorizonBellman

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- **One-step Bellman optimality characterization**: the one-step Bellman objective achieves
`IsLeast` at `bellmanValueQuad (riccatiStep A B Q R P) x`, with unique minimizer
`u = -(Matrix.lqrGain A B R P *ᵥ x)`. -/
theorem bellman_oneStep_isLeast (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.PosSemidef) (x : n → ℝ) :
    IsLeast
        (Set.range fun u : m → ℝ ↦
          x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + bellmanValueQuad P (A *ᵥ x + B *ᵥ u))
        (bellmanValueQuad (riccatiStep A B Q R P) x) ∧
      ∀ u : m → ℝ,
        (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + bellmanValueQuad P (A *ᵥ x + B *ᵥ u) =
          bellmanValueQuad (riccatiStep A B Q R P) x ↔ u = -(Matrix.lqrGain A B R P *ᵥ x)) := by
  have hiff : ∀ u : m → ℝ,
      (x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) + bellmanValueQuad P (A *ᵥ x + B *ᵥ u) =
        bellmanValueQuad (riccatiStep A B Q R P) x ↔ u = -(Matrix.lqrGain A B R P *ᵥ x)) := by
    intro u
    simpa only [bellmanValueQuad_apply, riccatiStep] using
      Matrix.lqr_step_cost_eq_iff A B Q hR hP x u
  refine ⟨⟨⟨-(Matrix.lqrGain A B R P *ᵥ x), (hiff _).mpr rfl⟩, ?_⟩, hiff⟩
  rintro _ ⟨u, rfl⟩
  simpa only [bellmanValueQuad_apply, riccatiStep] using
    Matrix.le_lqr_step_cost A B Q hR hP x u

/-- **Complete finite-horizon Bellman dynamic programming theorem**: bundles the backward Riccati
recursion, exact optimal value `bellmanValueQuad (backwardRiccati ... 0) x₀`, optimal feedback
realization `u* t = -(backwardGain ... t *ᵥ x* t)`, global optimality over all controls, and
uniqueness of the optimal state-feedback law. -/
theorem finiteHorizonLQR_bellman_optimalGain (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) :
    (backwardRiccati A B Q R Pf N N = Pf ∧
        ∀ t < N, backwardRiccati A B Q R Pf N t =
          riccatiStep A B Q R (backwardRiccati A B Q R Pf N (t + 1))) ∧
      (let ustar := Matrix.lqrOptimalControl A B Q R Pf N x₀
       let xstar := Matrix.controlTrajectory A B x₀ ustar
       Matrix.lqrFiniteCost A B Q R Pf N x₀ ustar =
           bellmanValueQuad (backwardRiccati A B Q R Pf N 0) x₀ ∧
         ∀ t < N, ustar t = -(backwardGain A B Q R Pf N t *ᵥ xstar t)) ∧
      (∀ u : ℕ → m → ℝ,
        bellmanValueQuad (backwardRiccati A B Q R Pf N 0) x₀ ≤
          Matrix.lqrFiniteCost A B Q R Pf N x₀ u) ∧
      (∀ u : ℕ → m → ℝ,
        Matrix.lqrFiniteCost A B Q R Pf N x₀ u =
            bellmanValueQuad (backwardRiccati A B Q R Pf N 0) x₀ ↔
          ∀ t < N, u t =
            -(backwardGain A B Q R Pf N t *ᵥ Matrix.controlTrajectory A B x₀ u t)) := by
  -- Step 1: Backward recursion, optimal value, and optimal feedback realization.
  have hrec : backwardRiccati A B Q R Pf N N = Pf ∧
      ∀ t < N, backwardRiccati A B Q R Pf N t =
        riccatiStep A B Q R (backwardRiccati A B Q R Pf N (t + 1)) :=
    ⟨backwardRiccati_terminal A B Q R Pf N, fun t ht ↦ backwardRiccati_step A B Q R Pf ht⟩
  have hval : Matrix.lqrFiniteCost A B Q R Pf N x₀
      (Matrix.lqrOptimalControl A B Q R Pf N x₀) =
      bellmanValueQuad (backwardRiccati A B Q R Pf N 0) x₀ := by
    rw [Matrix.lqrFiniteCost_lqrOptimalControl A B hQ hR hPf N x₀, bellmanValueQuad_apply,
      backwardRiccati_apply, Nat.sub_zero]
  have hidx : ∀ t < N, N - (t + 1) = N - 1 - t := fun t _ ↦ by omega
  have hfb : ∀ t < N, Matrix.lqrOptimalControl A B Q R Pf N x₀ t =
      -(backwardGain A B Q R Pf N t *ᵥ
        Matrix.controlTrajectory A B x₀ (Matrix.lqrOptimalControl A B Q R Pf N x₀) t) := by
    intro t ht
    rw [Matrix.lqrOptimalControl_of_lt A B Q R Pf N x₀ ht,
      Matrix.controlTrajectory_lqrOptimalControl, backwardGain_apply, backwardRiccati_apply,
      hidx t ht]
  -- Step 2: Global optimality lower bound.
  have hglob : ∀ u : ℕ → m → ℝ,
      bellmanValueQuad (backwardRiccati A B Q R Pf N 0) x₀ ≤
        Matrix.lqrFiniteCost A B Q R Pf N x₀ u := by
    intro u
    rw [← hval]
    exact Matrix.lqrFiniteCost_lqrOptimalControl_le A B hQ hR hPf N x₀ u
  -- Step 3: Uniqueness of the optimal state-feedback law.
  refine ⟨hrec, ⟨hval, hfb⟩, hglob, fun u ↦ ?_⟩
  rw [← hval, Matrix.lqrFiniteCost_eq_optimal_iff A B hQ hR hPf N x₀ u]
  refine ⟨fun hu t ht ↦ ?_, fun hu ↦ ?_⟩
  · have htraj : Matrix.controlTrajectory A B x₀ u t =
        Matrix.controlTrajectory A B x₀ (Matrix.lqrOptimalControl A B Q R Pf N x₀) t :=
      Matrix.controlTrajectory_congr fun j hj ↦ hu j (lt_trans hj ht)
    rw [hu t ht, htraj, hfb t ht]
  · have htraj : ∀ t ≤ N, Matrix.controlTrajectory A B x₀ u t =
        Matrix.controlTrajectory A B x₀ (Matrix.lqrOptimalControl A B Q R Pf N x₀) t := by
      intro t htN
      induction t with
      | zero => simp only [Matrix.controlTrajectory_zero]
      | succ t ih =>
        have ht_lt : t < N := Nat.lt_of_succ_le htN
        have iht := ih (Nat.le_of_lt ht_lt)
        rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, hu t ht_lt,
          hfb t ht_lt, iht]
    intro t ht
    rw [hu t ht, htraj t (Nat.le_of_lt ht), hfb t ht]

end FiniteHorizonBellman

/-! ### 3. Stochastic Additive-Noise LQR & Certainty Equivalence -/

section StochasticLQR

section Definitions

variable {Ω n m : Type*} [Fintype n] [Fintype m]

/-- Noisy state trajectory $x(t, \omega)$ starting from random initial state $x_0(\omega)$ under
control $u(t, \omega)$ and additive disturbance $w(t, \omega)$. -/
noncomputable def stochasticTrajectory (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) : n → ℝ :=
  Matrix.affineControlTrajectory A B (x₀ ω) (fun k ↦ u k ω) (fun k ↦ w k ω) t

/-- Initial state $x(0, \omega) = x_0(\omega)$ of `stochasticTrajectory`. -/
@[simp, grind =]
lemma stochasticTrajectory_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    stochasticTrajectory A B x₀ u w 0 ω = x₀ ω := by rfl

/-- One-step recursion $x(t + 1, \omega) = A x(t, \omega) + B u(t, \omega) + w(t, \omega)$. -/
@[simp, grind =]
lemma stochasticTrajectory_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (t : ℕ) (ω : Ω) :
    stochasticTrajectory A B x₀ u w (t + 1) ω =
      A *ᵥ stochasticTrajectory A B x₀ u w t ω + B *ᵥ u t ω + w t ω := by rfl

/-- With zero disturbance $w = 0$, `stochasticTrajectory` agrees pathwise with deterministic
`Matrix.controlTrajectory`. -/
theorem stochasticTrajectory_zero_noise (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (t : ℕ) (ω : Ω) :
    stochasticTrajectory A B x₀ u 0 t ω =
      Matrix.controlTrajectory A B (x₀ ω) (fun k ↦ u k ω) t := by
  dsimp only [stochasticTrajectory]
  change Matrix.affineControlTrajectory A B (x₀ ω) (fun k ↦ u k ω) 0 t = _
  exact congrFun (Matrix.affineControlTrajectory_zero_noise A B (x₀ ω) (fun k ↦ u k ω)) t

/-- Pathwise finite-horizon stochastic LQR cost functional $J_N(\omega)$ along
`stochasticTrajectory`. -/
noncomputable def stochasticFiniteCost (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) : ℝ :=
  (∑ k ∈ Finset.range N,
      (stochasticTrajectory A B x₀ u w k ω ⬝ᵥ (Q *ᵥ stochasticTrajectory A B x₀ u w k ω) +
        u k ω ⬝ᵥ (R *ᵥ u k ω))) +
    stochasticTrajectory A B x₀ u w N ω ⬝ᵥ (Pf *ᵥ stochasticTrajectory A B x₀ u w N ω)

/-- At horizon $0$, `stochasticFiniteCost` reduces to the terminal quadratic cost at $x_0(\omega)$.
-/
@[simp, grind =]
lemma stochasticFiniteCost_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    stochasticFiniteCost A B Q R Pf 0 x₀ u w ω = x₀ ω ⬝ᵥ (Pf *ᵥ x₀ ω) := by
  simp only [stochasticFiniteCost, Finset.range_zero, Finset.sum_empty, zero_add,
    stochasticTrajectory_zero]

/-- One-step horizon extension formula for `stochasticFiniteCost` at `N + 1`. -/
theorem stochasticFiniteCost_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ) (x₀ : Ω → n → ℝ)
    (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    stochasticFiniteCost A B Q R Pf (N + 1) x₀ u w ω =
      (∑ k ∈ Finset.range N,
          (stochasticTrajectory A B x₀ u w k ω ⬝ᵥ (Q *ᵥ stochasticTrajectory A B x₀ u w k ω) +
            u k ω ⬝ᵥ (R *ᵥ u k ω))) +
        (stochasticTrajectory A B x₀ u w N ω ⬝ᵥ (Q *ᵥ stochasticTrajectory A B x₀ u w N ω) +
          u N ω ⬝ᵥ (R *ᵥ u N ω) +
          stochasticTrajectory A B x₀ u w (N + 1) ω ⬝ᵥ
            (Pf *ᵥ stochasticTrajectory A B x₀ u w (N + 1) ω)) := by
  dsimp only [stochasticFiniteCost]
  rw [Finset.sum_range_succ, add_assoc]

/-- Certainty-equivalence closed-loop state trajectory under the backward-Riccati gain
$-K_k = -\mathrm{backwardGain}(A, B, Q, R, P_f, N, k)$ for $k < N$. -/
noncomputable def stochasticOptimalTrajectory [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) : ℕ → Ω → n → ℝ
  | 0 => x₀
  | k + 1 => fun ω ↦
      let xk := stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω
      if k < N then
        A *ᵥ xk + B *ᵥ (-(backwardGain A B Q R Pf N k *ᵥ xk)) + w k ω
      else A *ᵥ xk + w k ω

/-- Initial state $x^\star(0, \omega) = x_0(\omega)$ of `stochasticOptimalTrajectory`. -/
@[simp, grind =]
lemma stochasticOptimalTrajectory_zero [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    stochasticOptimalTrajectory A B Q R Pf N x₀ w 0 ω = x₀ ω := by rfl

/-- One-step recursion for `stochasticOptimalTrajectory`. -/
@[simp, grind =]
lemma stochasticOptimalTrajectory_succ [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) (ω : Ω) :
    stochasticOptimalTrajectory A B Q R Pf N x₀ w (k + 1) ω =
      if k < N then
        A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω +
          B *ᵥ (-(backwardGain A B Q R Pf N k *ᵥ
            stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω)) + w k ω
      else A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω + w k ω := by rfl

/-- **Certainty-equivalence optimal state-feedback control law**
$u^\star_k(\omega) = -K_k x^\star_k(\omega)$ for $k < N$ and $0$ for $k \ge N$. -/
noncomputable def stochasticOptimalControl [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) (ω : Ω) : m → ℝ :=
  if k < N then
    -(backwardGain A B Q R Pf N k *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω)
  else 0

/-- For $k < N$, `stochasticOptimalControl` applies the backward gain to
`stochasticOptimalTrajectory`. -/
@[simp, grind =]
lemma stochasticOptimalControl_of_lt [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) {k : ℕ} (hk : k < N) (ω : Ω) :
    stochasticOptimalControl A B Q R Pf N x₀ w k ω =
      -(backwardGain A B Q R Pf N k *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω) := by
  simp only [stochasticOptimalControl, hk, ↓reduceIte]

/-- For $k \ge N$, `stochasticOptimalControl` vanishes. -/
@[simp, grind =]
lemma stochasticOptimalControl_of_le [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ) (N : ℕ)
    (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) {k : ℕ} (hk : N ≤ k) (ω : Ω) :
    stochasticOptimalControl A B Q R Pf N x₀ w k ω = 0 := by
  simp only [stochasticOptimalControl, not_lt_of_ge hk, ↓reduceIte]

/-- `stochasticTrajectory` under `stochasticOptimalControl` equals `stochasticOptimalTrajectory`.
-/
theorem stochasticTrajectory_stochasticOptimalControl [DecidableEq m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Pf : Matrix n n ℝ)
    (N : ℕ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (k : ℕ) (ω : Ω) :
    stochasticTrajectory A B x₀ (stochasticOptimalControl A B Q R Pf N x₀ w) w k ω =
      stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω := by
  induction k with
  | zero => simp only [stochasticTrajectory_zero, stochasticOptimalTrajectory_zero]
  | succ k ih =>
    rw [stochasticTrajectory_succ, ih, stochasticOptimalTrajectory_succ]
    by_cases hk : k < N
    · simp only [hk, ↓reduceIte, stochasticOptimalControl_of_lt A B Q R Pf N x₀ w hk]
    · simp only [hk, ↓reduceIte, stochasticOptimalControl_of_le A B Q R Pf N x₀ w (not_lt.mp hk),
        Matrix.mulVec_zero, add_zero]

end Definitions

section IntegralIdentities

variable {Ω n : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype n]

/-- Integrability of a quadratic form `w ω ⬝ᵥ (P *ᵥ w ω)` from second-moment integrability of
the entries of `w`. -/
theorem integrable_quadForm {w : Ω → n → ℝ} (P : Matrix n n ℝ)
    (hw : ∀ i j : n, Integrable (fun ω ↦ w ω i * w ω j) μ) :
    Integrable (fun ω ↦ w ω ⬝ᵥ (P *ᵥ w ω)) μ := by
  have heq : (fun ω ↦ w ω ⬝ᵥ (P *ᵥ w ω)) = fun ω ↦ ∑ i : n, ∑ j : n, P i j * (w ω i * w ω j) :=
    funext fun ω ↦ dotProduct_mulVec_eq_double_sum P (w ω) (w ω)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hw i j).const_mul (P i j)

/-- **Trace-covariance identity**: if `∫ ω, w ω i * w ω j ∂μ = covW i j` with integrable second
moments, then `∫ ω, w ω ⬝ᵥ (P *ᵥ w ω) ∂μ = (P * covW).trace`. -/
theorem integral_quadForm_eq_trace_mul {w : Ω → n → ℝ} (P covW : Matrix n n ℝ)
    (hw : ∀ i j : n, Integrable (fun ω ↦ w ω i * w ω j) μ)
    (hcov : ∀ i j : n, ∫ ω, w ω i * w ω j ∂μ = covW i j) :
    ∫ ω, w ω ⬝ᵥ (P *ᵥ w ω) ∂μ = (P * covW).trace := by
  have hCovSymm : covW.IsSymm := by
    ext i j
    rw [Matrix.transpose_apply, ← hcov j i, ← hcov i j]
    simp_rw [mul_comm]
  simp_rw [dotProduct_mulVec_eq_double_sum P (w _) (w _)]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hw i j).const_mul (P i j)]
  rw [trace_mul_eq_double_sum_of_symm P covW hCovSymm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hw i j).const_mul (P i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, hcov i j]

/-- Integrability of a cross quadratic form `z ω ⬝ᵥ (P *ᵥ w ω)` when `z ⟂ᵢ[μ] w` and each
coordinate is integrable. -/
theorem integrable_cross_quadForm_of_indep {z w : Ω → n → ℝ} (P : Matrix n n ℝ)
    (hzw : IndepFun z w μ)
    (hz : ∀ i : n, Integrable (fun ω ↦ z ω i) μ)
    (hw : ∀ j : n, Integrable (fun ω ↦ w ω j) μ) :
    Integrable (fun ω ↦ z ω ⬝ᵥ (P *ᵥ w ω)) μ := by
  have heq : (fun ω ↦ z ω ⬝ᵥ (P *ᵥ w ω)) = fun ω ↦ ∑ i : n, ∑ j : n, P i j * (z ω i * w ω j) :=
    funext fun ω ↦ dotProduct_mulVec_eq_double_sum P (z ω) (w ω)
  rw [heq]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  have hij : IndepFun (fun ω ↦ z ω i) (fun ω ↦ w ω j) μ :=
    hzw.comp (measurable_pi_apply i) (measurable_pi_apply j)
  exact (hij.integrable_mul (hz i) (hw j)).const_mul (P i j)

/-- **Zero cross-expectation under independence**: if `z ⟂ᵢ[μ] w`, `w` has zero mean
(`∀ j, ∫ ω, w ω j ∂μ = 0`), and all coordinates are integrable, then
`∫ ω, z ω ⬝ᵥ (P *ᵥ w ω) ∂μ = 0`. -/
theorem integral_cross_quadForm_eq_zero_of_indep {z w : Ω → n → ℝ} (P : Matrix n n ℝ)
    (hzw : IndepFun z w μ)
    (hz : ∀ i : n, Integrable (fun ω ↦ z ω i) μ)
    (hw : ∀ j : n, Integrable (fun ω ↦ w ω j) μ)
    (hmean : ∀ j : n, ∫ ω, w ω j ∂μ = 0) :
    ∫ ω, z ω ⬝ᵥ (P *ᵥ w ω) ∂μ = 0 := by
  have hij : ∀ i j : n, IndepFun (fun ω ↦ z ω i) (fun ω ↦ w ω j) μ := fun i j ↦
    hzw.comp (measurable_pi_apply i) (measurable_pi_apply j)
  have hint : ∀ i j : n, Integrable (fun ω ↦ P i j * (z ω i * w ω j)) μ := fun i j ↦
    ((hij i j).integrable_mul (hz i) (hw j)).const_mul (P i j)
  simp_rw [dotProduct_mulVec_eq_double_sum P (z _) (w _)]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul,
    (hij i j).integral_fun_mul_eq_mul_integral (hz i).aestronglyMeasurable
      (hw j).aestronglyMeasurable,
    hmean j, mul_zero, mul_zero]

end IntegralIdentities

section CertaintyEquivalence

variable {Ω n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
private lemma integrable_cross_quadForm_linear_combo_of_indep [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ)
    {x : Ω → n → ℝ} {u : Ω → m → ℝ} {w : Ω → n → ℝ}
    (h : IndepFun (fun ω ↦ (x ω, u ω)) w μ)
    (hx : ∀ i : n, Integrable (fun ω ↦ x ω i) μ)
    (hu : ∀ r : m, Integrable (fun ω ↦ u ω r) μ)
    (hw : ∀ j : n, Integrable (fun ω ↦ w ω j) μ) :
    Integrable (fun ω ↦ (A *ᵥ x ω + B *ᵥ u ω) ⬝ᵥ (P *ᵥ w ω)) μ :=
  integrable_cross_quadForm_of_indep P (indepFun_linear_combo A B h)
    (integrable_linear_combo_aux A B hx hu) hw

omit [DecidableEq m] in
private lemma integral_cross_quadForm_linear_combo_eq_zero_of_indep [MeasurableSpace Ω]
    {μ : Measure Ω} (A : Matrix n n ℝ) (B : Matrix n m ℝ) (P : Matrix n n ℝ)
    {x : Ω → n → ℝ} {u : Ω → m → ℝ} {w : Ω → n → ℝ}
    (h : IndepFun (fun ω ↦ (x ω, u ω)) w μ)
    (hx : ∀ i : n, Integrable (fun ω ↦ x ω i) μ)
    (hu : ∀ r : m, Integrable (fun ω ↦ u ω r) μ)
    (hw : ∀ j : n, Integrable (fun ω ↦ w ω j) μ)
    (hmean : ∀ j : n, ∫ ω, w ω j ∂μ = 0) :
    ∫ ω, (A *ᵥ x ω + B *ᵥ u ω) ⬝ᵥ (P *ᵥ w ω) ∂μ = 0 :=
  integral_cross_quadForm_eq_zero_of_indep P (indepFun_linear_combo A B h)
    (integrable_linear_combo_aux A B hx hu) hw hmean

/-- **Pathwise stochastic LQR completion-of-squares identity**: holds sample-by-sample for every
disturbance realization `ω : Ω` with zero measurability or independence assumptions. -/
theorem stochasticLQR_pathwise_completionOfSquares (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ) (ω : Ω) :
    let x := stochasticTrajectory A B x₀ u w
    let P := backwardRiccati A B Q R Pf N
    let K := backwardGain A B Q R Pf N
    stochasticFiniteCost A B Q R Pf N x₀ u w ω =
      x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) +
        (∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
        (2 * ∑ k ∈ Finset.range N,
          (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
        ∑ k ∈ Finset.range N,
          (u k ω + K k *ᵥ x k ω) ⬝ᵥ ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) := by
  intro x P K
  -- Step 1: One-step noisy completion of squares at each stage `k < N`.
  have hstep : ∀ k < N,
      (x k ω ⬝ᵥ (Q *ᵥ x k ω) + u k ω ⬝ᵥ (R *ᵥ u k ω)) =
        (x k ω ⬝ᵥ (P k *ᵥ x k ω) - x (k + 1) ω ⬝ᵥ (P (k + 1) *ᵥ x (k + 1) ω)) +
          w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω) +
          2 * ((A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
          (u k ω + K k *ᵥ x k ω) ⬝ᵥ ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) := by
    intro k hk
    have hP_psd := posSemidef_backwardRiccati A B hQ hR hPf N (k + 1)
    have hPsymm : (P (k + 1)).IsSymm := hP_psd.isHermitian.isSymm
    have hcomp := Matrix.lqr_step_completion_of_squares A B Q hR hP_psd (x k ω) (u k ω)
    have hPstep : P k = Matrix.riccatiStep A B Q R (P (k + 1)) :=
      backwardRiccati_step A B Q R Pf hk
    have hxsucc : x (k + 1) ω = (A *ᵥ x k ω + B *ᵥ u k ω) + w k ω :=
      stochasticTrajectory_succ A B x₀ u w k ω
    have hexp : x (k + 1) ω ⬝ᵥ (P (k + 1) *ᵥ x (k + 1) ω) =
        (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ (A *ᵥ x k ω + B *ᵥ u k ω)) +
          2 * ((A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
          w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω) := by
      rw [hxsucc, hPsymm.add_dotProduct_mulVec_add]; ring
    have hK : Matrix.lqrGain A B R (P (k + 1)) = K k := rfl
    have hS : Matrix.lqrControlHessian B R (P (k + 1)) = R + Bᵀ * P (k + 1) * B := rfl
    rw [← hPstep, hK, hS] at hcomp
    linarith
  -- Step 2: Telescope quadratic value differences over `0 ≤ k < N`.
  have htele : ∀ M ≤ N,
      (∑ k ∈ Finset.range M,
          (x k ω ⬝ᵥ (P k *ᵥ x k ω) - x (k + 1) ω ⬝ᵥ (P (k + 1) *ᵥ x (k + 1) ω))) =
        x 0 ω ⬝ᵥ (P 0 *ᵥ x 0 ω) - x M ω ⬝ᵥ (P M *ᵥ x M ω) := by
    intro M hMN
    induction M with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hMN)]
      ring
  -- Step 3: Aggregate stage costs and substitute terminal condition `P N = Pf`.
  have hsum_eq :
      (∑ k ∈ Finset.range N, (x k ω ⬝ᵥ (Q *ᵥ x k ω) + u k ω ⬝ᵥ (R *ᵥ u k ω))) =
        (∑ k ∈ Finset.range N,
            (x k ω ⬝ᵥ (P k *ᵥ x k ω) - x (k + 1) ω ⬝ᵥ (P (k + 1) *ᵥ x (k + 1) ω))) +
          (∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
          (2 * ∑ k ∈ Finset.range N, (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
          ∑ k ∈ Finset.range N,
            (u k ω + K k *ᵥ x k ω) ⬝ᵥ ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ hstep k (Finset.mem_range.mp hk)
  dsimp only [stochasticFiniteCost]
  change (∑ k ∈ Finset.range N, (x k ω ⬝ᵥ (Q *ᵥ x k ω) + u k ω ⬝ᵥ (R *ᵥ u k ω))) +
      x N ω ⬝ᵥ (Pf *ᵥ x N ω) = _
  rw [hsum_eq, htele N le_rfl]
  have hx0 : x 0 ω = x₀ ω := stochasticTrajectory_zero A B x₀ u w ω
  have hPN : P N = Pf := backwardRiccati_terminal A B Q R Pf N
  rw [hx0, hPN]
  ring

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Expected-cost completion-of-squares identity (uncorrelated disturbances)**: when each
disturbance `w k` has covariance `covW k` and is uncorrelated with `P_{k+1} (A x_k + B u_k)`,
the expected finite-horizon cost equals the initial-state value plus the trace noise penalty
`∑ Tr(P_{k+1} covW k)` plus the expected control-deviation quadratic penalties. -/
theorem stochasticLQR_completionOfSquares_expectedCost (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ)
    (covW : ℕ → Matrix n n ℝ)
    (hx₀_int : Integrable (fun ω ↦ x₀ ω ⬝ᵥ (backwardRiccati A B Q R Pf N 0 *ᵥ x₀ ω)) μ)
    (hw_cov : ∀ k < N,
      (∀ i j : n, Integrable (fun ω ↦ w k ω i * w k ω j) μ) ∧
        (∀ i j : n, ∫ ω, w k ω i * w k ω j ∂μ = covW k i j))
    (hcross_int : ∀ k < N,
      Integrable (fun ω ↦
        (A *ᵥ stochasticTrajectory A B x₀ u w k ω + B *ᵥ u k ω) ⬝ᵥ
          (backwardRiccati A B Q R Pf N (k + 1) *ᵥ w k ω)) μ)
    (hcross : ∀ k < N,
      ∫ ω, (A *ᵥ stochasticTrajectory A B x₀ u w k ω + B *ᵥ u k ω) ⬝ᵥ
        (backwardRiccati A B Q R Pf N (k + 1) *ᵥ w k ω) ∂μ = 0)
    (hdev_int : ∀ k < N,
      Integrable (fun ω ↦
        (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀ u w k ω) ⬝ᵥ
          ((R + Bᵀ * backwardRiccati A B Q R Pf N (k + 1) * B) *ᵥ
            (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀ u w k ω))) μ) :
    let x := stochasticTrajectory A B x₀ u w
    let P := backwardRiccati A B Q R Pf N
    let K := backwardGain A B Q R Pf N
    ∫ ω, stochasticFiniteCost A B Q R Pf N x₀ u w ω ∂μ =
      (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) ∂μ) +
        (∑ k ∈ Finset.range N, (P (k + 1) * covW k).trace) +
        ∑ k ∈ Finset.range N,
          ∫ ω, (u k ω + K k *ᵥ x k ω) ⬝ᵥ
            ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) ∂μ := by
  intro x P K
  -- Step 1: Rewrite pathwise cost and establish integrability of each summed term.
  have hpath : (fun ω ↦ stochasticFiniteCost A B Q R Pf N x₀ u w ω) = fun ω ↦
      x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) +
        (∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
        (2 * ∑ k ∈ Finset.range N, (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
        ∑ k ∈ Finset.range N,
          (u k ω + K k *ᵥ x k ω) ⬝ᵥ ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) :=
    funext fun ω ↦ stochasticLQR_pathwise_completionOfSquares A B hQ hR hPf N x₀ u w ω
  have hw_quad_int : ∀ k ∈ Finset.range N,
      Integrable (fun ω ↦ w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) μ := fun k hk ↦
    integrable_quadForm (P (k + 1)) (hw_cov k (Finset.mem_range.mp hk)).1
  have hsum_w_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) μ :=
    integrable_finsetSum (Finset.range N) hw_quad_int
  have hsum_cross_int : Integrable
      (fun ω ↦ 2 * ∑ k ∈ Finset.range N,
        (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) μ :=
    (integrable_finsetSum (Finset.range N) fun k hk ↦
      hcross_int k (Finset.mem_range.mp hk)).const_mul 2
  have hsum_dev_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range N,
        (u k ω + K k *ᵥ x k ω) ⬝ᵥ ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω))) μ :=
    integrable_finsetSum (Finset.range N) fun k hk ↦ hdev_int k (Finset.mem_range.mp hk)
  -- Step 2: Split the Bochner integral across the four components.
  rw [hpath,
    integral_add (f := fun ω ↦ x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) +
      (∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) +
      (2 * ∑ k ∈ Finset.range N, (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)))
      ((hx₀_int.add hsum_w_int).add hsum_cross_int) hsum_dev_int,
    integral_add (f := fun ω ↦ x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) +
      (∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)))
      (hx₀_int.add hsum_w_int) hsum_cross_int,
    integral_add hx₀_int hsum_w_int]
  -- Step 3: Evaluate disturbance trace sum, zero cross-term sum, and deviation integral sum.
  have hw_tr : ∫ ω, (∑ k ∈ Finset.range N, w k ω ⬝ᵥ (P (k + 1) *ᵥ w k ω)) ∂μ =
      ∑ k ∈ Finset.range N, (P (k + 1) * covW k).trace := by
    rw [integral_finsetSum (Finset.range N) hw_quad_int]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hcov_k := hw_cov k (Finset.mem_range.mp hk)
    exact integral_quadForm_eq_trace_mul (P (k + 1)) (covW k) hcov_k.1 hcov_k.2
  have hcross_zero :
      ∫ ω, (2 * ∑ k ∈ Finset.range N, (A *ᵥ x k ω + B *ᵥ u k ω) ⬝ᵥ (P (k + 1) *ᵥ w k ω)) ∂μ =
        0 := by
    rw [integral_const_mul,
      integral_finsetSum (Finset.range N) fun k hk ↦ hcross_int k (Finset.mem_range.mp hk)]
    simp only [Finset.sum_eq_zero fun k hk ↦ hcross k (Finset.mem_range.mp hk), mul_zero]
  have hdev_sum :
      ∫ ω, (∑ k ∈ Finset.range N,
          (u k ω + K k *ᵥ x k ω) ⬝ᵥ ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω))) ∂μ =
        ∑ k ∈ Finset.range N, ∫ ω, (u k ω + K k *ᵥ x k ω) ⬝ᵥ
          ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) ∂μ :=
    integral_finsetSum (Finset.range N) fun k hk ↦ hdev_int k (Finset.mem_range.mp hk)
  rw [hw_tr, hcross_zero, add_zero, hdev_sum]

/-- **Expected-cost completion-of-squares identity under causal independence**: if each zero-mean
disturbance `w k` is independent of `(x_k, u_k)`, then all cross-expectations vanish and the
exact completion-of-squares identity holds. -/
theorem stochasticLQR_completionOfSquares_expectedCost_of_indep (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : Ω → n → ℝ) (u : ℕ → Ω → m → ℝ) (w : ℕ → Ω → n → ℝ)
    (covW : ℕ → Matrix n n ℝ)
    (hx₀_int : Integrable (fun ω ↦ x₀ ω ⬝ᵥ (backwardRiccati A B Q R Pf N 0 *ᵥ x₀ ω)) μ)
    (hw_cov : ∀ k < N,
      (∀ i j : n, Integrable (fun ω ↦ w k ω i * w k ω j) μ) ∧
        (∀ i j : n, ∫ ω, w k ω i * w k ω j ∂μ = covW k i j))
    (hindep : ∀ k < N,
      IndepFun (fun ω ↦ (stochasticTrajectory A B x₀ u w k ω, u k ω)) (w k) μ)
    (hmean : ∀ k < N, ∀ j : n, ∫ ω, w k ω j ∂μ = 0)
    (hx_int : ∀ k < N, ∀ i : n, Integrable (fun ω ↦ stochasticTrajectory A B x₀ u w k ω i) μ)
    (hu_int : ∀ k < N, ∀ r : m, Integrable (fun ω ↦ u k ω r) μ)
    (hw_int : ∀ k < N, ∀ j : n, Integrable (fun ω ↦ w k ω j) μ)
    (hdev_int : ∀ k < N,
      Integrable (fun ω ↦
        (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀ u w k ω) ⬝ᵥ
          ((R + Bᵀ * backwardRiccati A B Q R Pf N (k + 1) * B) *ᵥ
            (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀ u w k ω))) μ) :
    let x := stochasticTrajectory A B x₀ u w
    let P := backwardRiccati A B Q R Pf N
    let K := backwardGain A B Q R Pf N
    ∫ ω, stochasticFiniteCost A B Q R Pf N x₀ u w ω ∂μ =
      (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) ∂μ) +
        (∑ k ∈ Finset.range N, (P (k + 1) * covW k).trace) +
        ∑ k ∈ Finset.range N,
          ∫ ω, (u k ω + K k *ᵥ x k ω) ⬝ᵥ
            ((R + Bᵀ * P (k + 1) * B) *ᵥ (u k ω + K k *ᵥ x k ω)) ∂μ :=
  stochasticLQR_completionOfSquares_expectedCost A B hQ hR hPf N x₀ u w covW hx₀_int hw_cov
    (fun k hk ↦ integrable_cross_quadForm_linear_combo_of_indep A B _ (hindep k hk)
      (hx_int k hk) (hu_int k hk) (hw_int k hk))
    (fun k hk ↦ integral_cross_quadForm_linear_combo_eq_zero_of_indep A B _ (hindep k hk)
      (hx_int k hk) (hu_int k hk) (hw_int k hk) (hmean k hk))
    hdev_int

/-- **Certainty-equivalence optimality theorem**: under additive disturbances with covariance
`covW k`, the deterministic backward-Riccati state-feedback law `u* = stochasticOptimalControl`
achieves exact expected cost `E[x₀ᵀ P₀ x₀] + ∑ Tr(P_{k+1} covW k)` and minimizes expected cost
over all admissible controls whose pre-noise next states are uncorrelated with `P_{k+1} w_k`
(or causally independent of zero-mean `w_k`). -/
theorem stochasticLQR_certaintyEquivalence_optimal (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : Ω → n → ℝ) (w : ℕ → Ω → n → ℝ) (covW : ℕ → Matrix n n ℝ)
    (hx₀_int : Integrable (fun ω ↦ x₀ ω ⬝ᵥ (backwardRiccati A B Q R Pf N 0 *ᵥ x₀ ω)) μ)
    (hw_cov : ∀ k < N,
      (∀ i j : n, Integrable (fun ω ↦ w k ω i * w k ω j) μ) ∧
        (∀ i j : n, ∫ ω, w k ω i * w k ω j ∂μ = covW k i j))
    (hcross_star_int : ∀ k < N,
      Integrable (fun ω ↦
        (A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω +
            B *ᵥ stochasticOptimalControl A B Q R Pf N x₀ w k ω) ⬝ᵥ
          (backwardRiccati A B Q R Pf N (k + 1) *ᵥ w k ω)) μ)
    (hcross_star : ∀ k < N,
      ∫ ω, (A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀ w k ω +
          B *ᵥ stochasticOptimalControl A B Q R Pf N x₀ w k ω) ⬝ᵥ
        (backwardRiccati A B Q R Pf N (k + 1) *ᵥ w k ω) ∂μ = 0) :
    let ustar := stochasticOptimalControl A B Q R Pf N x₀ w
    let P := backwardRiccati A B Q R Pf N
    (∫ ω, stochasticFiniteCost A B Q R Pf N x₀ ustar w ω ∂μ =
        (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) ∂μ) + ∑ k ∈ Finset.range N, (P (k + 1) * covW k).trace) ∧
      (∀ u : ℕ → Ω → m → ℝ,
        (∀ k < N, Integrable (fun ω ↦
          (A *ᵥ stochasticTrajectory A B x₀ u w k ω + B *ᵥ u k ω) ⬝ᵥ
            (P (k + 1) *ᵥ w k ω)) μ) →
        (∀ k < N, ∫ ω,
          (A *ᵥ stochasticTrajectory A B x₀ u w k ω + B *ᵥ u k ω) ⬝ᵥ
            (P (k + 1) *ᵥ w k ω) ∂μ = 0) →
        (∀ k < N, Integrable (fun ω ↦
          (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀ u w k ω) ⬝ᵥ
            ((R + Bᵀ * P (k + 1) * B) *ᵥ
              (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀ u w k ω))) μ) →
        ∫ ω, stochasticFiniteCost A B Q R Pf N x₀ ustar w ω ∂μ ≤
          ∫ ω, stochasticFiniteCost A B Q R Pf N x₀ u w ω ∂μ) := by
  intro ustar P
  -- Step 1: Deviation terms vanish identically along `ustar`, yielding the exact expected cost.
  have hdev_star_zero : ∀ k < N, ∀ ω : Ω,
      ustar k ω + backwardGain A B Q R Pf N k *ᵥ
        stochasticTrajectory A B x₀ ustar w k ω = 0 := fun k hk ω ↦ by
    dsimp only [ustar]
    rw [stochasticTrajectory_stochasticOptimalControl,
      stochasticOptimalControl_of_lt A B Q R Pf N x₀ w hk, neg_add_cancel]
  have hval : ∫ ω, stochasticFiniteCost A B Q R Pf N x₀ ustar w ω ∂μ =
      (∫ ω, x₀ ω ⬝ᵥ (P 0 *ᵥ x₀ ω) ∂μ) + ∑ k ∈ Finset.range N, (P (k + 1) * covW k).trace := by
    have hexp := stochasticLQR_completionOfSquares_expectedCost A B hQ hR hPf N x₀ ustar w covW
      hx₀_int hw_cov
      (fun k hk ↦ by
        simpa only [ustar, stochasticTrajectory_stochasticOptimalControl] using
          hcross_star_int k hk)
      (fun k hk ↦ by
        simpa only [ustar, stochasticTrajectory_stochasticOptimalControl] using
          hcross_star k hk)
      (fun k hk ↦ by
        simp_rw [hdev_star_zero k hk, Matrix.mulVec_zero, dotProduct_zero]
        exact integrable_zero _ _ _)
    rw [hexp]
    have hsum0 : ∑ k ∈ Finset.range N, ∫ ω,
        (ustar k ω + backwardGain A B Q R Pf N k *ᵥ
          stochasticTrajectory A B x₀ ustar w k ω) ⬝ᵥ
          ((R + Bᵀ * P (k + 1) * B) *ᵥ
            (ustar k ω + backwardGain A B Q R Pf N k *ᵥ
              stochasticTrajectory A B x₀ ustar w k ω)) ∂μ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp_rw [hdev_star_zero k (Finset.mem_range.mp hk), Matrix.mulVec_zero, dotProduct_zero,
        integral_zero]
    rw [hsum0, add_zero]
  -- Step 2: Any admissible control adds nonnegative deviation expectations.
  refine ⟨hval, fun u hcross_u_int hcross_u hdev_u_int ↦ ?_⟩
  rw [hval, stochasticLQR_completionOfSquares_expectedCost A B hQ hR hPf N x₀ u w covW
    hx₀_int hw_cov hcross_u_int hcross_u hdev_u_int]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k hk ↦ integral_nonneg fun ω ↦ ?_)
  have hS : (R + Bᵀ * P (k + 1) * B).PosDef :=
    Matrix.posDef_lqrControlHessian B hR (posSemidef_backwardRiccati A B hQ hR hPf N (k + 1))
  exact posSemidef_quad_nonneg hS.posSemidef _

/-- **Deterministic initial-state certainty-equivalence optimality under causal independence**:
when `x₀ : n → ℝ` is deterministic on a probability space `[IsProbabilityMeasure μ]`, the
optimal expected cost is `x₀ ⬝ᵥ (P₀ *ᵥ x₀) + ∑ Tr(P_{k+1} covW k)` and beats every causally
independent admissible control `u`. -/
theorem stochasticLQR_certaintyEquivalence_optimal_of_indep [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hPf : Pf.PosSemidef)
    (N : ℕ) (x₀ : n → ℝ) (w : ℕ → Ω → n → ℝ) (covW : ℕ → Matrix n n ℝ)
    (hw_cov : ∀ k < N,
      (∀ i j : n, Integrable (fun ω ↦ w k ω i * w k ω j) μ) ∧
        (∀ i j : n, ∫ ω, w k ω i * w k ω j ∂μ = covW k i j))
    (hmean : ∀ k < N, ∀ j : n, ∫ ω, w k ω j ∂μ = 0)
    (hw_int : ∀ k < N, ∀ j : n, Integrable (fun ω ↦ w k ω j) μ)
    (hindep_star : ∀ k < N,
      IndepFun (stochasticOptimalTrajectory A B Q R Pf N (fun _ ↦ x₀) w k) (w k) μ)
    (hx_star_int : ∀ k < N, ∀ i : n,
      Integrable (fun ω ↦ stochasticOptimalTrajectory A B Q R Pf N (fun _ ↦ x₀) w k ω i) μ) :
    let x₀_rv : Ω → n → ℝ := fun _ ↦ x₀
    let ustar := stochasticOptimalControl A B Q R Pf N x₀_rv w
    let P := backwardRiccati A B Q R Pf N
    (∫ ω, stochasticFiniteCost A B Q R Pf N x₀_rv ustar w ω ∂μ =
        x₀ ⬝ᵥ (P 0 *ᵥ x₀) + ∑ k ∈ Finset.range N, (P (k + 1) * covW k).trace) ∧
      (∀ u : ℕ → Ω → m → ℝ,
        (∀ k < N, IndepFun (fun ω ↦ (stochasticTrajectory A B x₀_rv u w k ω, u k ω)) (w k) μ) →
        (∀ k < N, ∀ i : n, Integrable (fun ω ↦ stochasticTrajectory A B x₀_rv u w k ω i) μ) →
        (∀ k < N, ∀ r : m, Integrable (fun ω ↦ u k ω r) μ) →
        (∀ k < N, Integrable (fun ω ↦
          (u k ω + backwardGain A B Q R Pf N k *ᵥ stochasticTrajectory A B x₀_rv u w k ω) ⬝ᵥ
            ((R + Bᵀ * P (k + 1) * B) *ᵥ
              (u k ω + backwardGain A B Q R Pf N k *ᵥ
                stochasticTrajectory A B x₀_rv u w k ω))) μ) →
        ∫ ω, stochasticFiniteCost A B Q R Pf N x₀_rv ustar w ω ∂μ ≤
          ∫ ω, stochasticFiniteCost A B Q R Pf N x₀_rv u w ω ∂μ) := by
  intro x₀_rv ustar P
  have hx₀_int : Integrable (fun ω ↦ x₀_rv ω ⬝ᵥ (P 0 *ᵥ x₀_rv ω)) μ :=
    integrable_const (x₀ ⬝ᵥ (P 0 *ᵥ x₀))
  -- Step 1: Verify independence and integrability of the closed-loop pre-noise state along `ustar`.
  have hcl_indep : ∀ k < N,
      IndepFun
        (fun ω ↦ A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀_rv w k ω +
          B *ᵥ ustar k ω)
        (w k) μ := by
    intro k hk
    have hEq : (fun ω ↦ A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀_rv w k ω +
        B *ᵥ ustar k ω) =
        fun ω ↦ (A - B * backwardGain A B Q R Pf N k) *ᵥ
          stochasticOptimalTrajectory A B Q R Pf N x₀_rv w k ω := by
      ext ω i
      dsimp only [ustar]
      rw [stochasticOptimalControl_of_lt A B Q R Pf N x₀_rv w hk, Matrix.mulVec_neg,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec, sub_eq_add_neg]
    rw [hEq]
    have hcont : Continuous fun v : n → ℝ ↦ (A - B * backwardGain A B Q R Pf N k) *ᵥ v :=
      continuous_pi fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact (hindep_star k hk).comp hcont.measurable measurable_id
  have hcl_int : ∀ k < N, ∀ i : n,
      Integrable (fun ω ↦ (A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀_rv w k ω +
        B *ᵥ ustar k ω) i) μ := by
    intro k hk i
    have hEq : (fun ω ↦ (A *ᵥ stochasticOptimalTrajectory A B Q R Pf N x₀_rv w k ω +
        B *ᵥ ustar k ω) i) =
        fun ω ↦ ∑ j : n, (A - B * backwardGain A B Q R Pf N k) i j *
          stochasticOptimalTrajectory A B Q R Pf N x₀_rv w k ω j := by
      ext ω
      dsimp only [ustar]
      rw [stochasticOptimalControl_of_lt A B Q R Pf N x₀_rv w hk, Matrix.mulVec_neg,
        ← sub_eq_add_neg, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec, Matrix.mulVec, dotProduct]
    rw [hEq]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hx_star_int k hk j).const_mul _
  -- Step 2: Apply the general uncorrelated certainty-equivalence theorem.
  have hce := stochasticLQR_certaintyEquivalence_optimal A B hQ hR hPf N x₀_rv w covW hx₀_int hw_cov
    (fun k hk ↦ integrable_cross_quadForm_of_indep (P (k + 1)) (hcl_indep k hk)
      (hcl_int k hk) (hw_int k hk))
    (fun k hk ↦ integral_cross_quadForm_eq_zero_of_indep (P (k + 1)) (hcl_indep k hk)
      (hcl_int k hk) (hw_int k hk) (hmean k hk))
  have hx₀_const : ∫ ω, x₀_rv ω ⬝ᵥ (P 0 *ᵥ x₀_rv ω) ∂μ = x₀ ⬝ᵥ (P 0 *ᵥ x₀) := by
    simp only [x₀_rv, integral_const, probReal_univ, one_smul]
  refine ⟨by rw [hce.1, hx₀_const], fun u hindep_u hx_u hu_u hdev_u ↦ hce.2 u ?_ ?_ hdev_u⟩
  · intro k hk
    exact integrable_cross_quadForm_linear_combo_of_indep A B (P (k + 1)) (hindep_u k hk)
      (hx_u k hk) (hu_u k hk) (hw_int k hk)
  · intro k hk
    exact integral_cross_quadForm_linear_combo_eq_zero_of_indep A B (P (k + 1)) (hindep_u k hk)
      (hx_u k hk) (hu_u k hk) (hw_int k hk) (hmean k hk)

end CertaintyEquivalence

end StochasticLQR

/-! ### 4. Infinite-Horizon DARE Monotone Fixed-Point and Stabilization -/

section InfiniteHorizonDARE

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Infinite-horizon DARE monotone fixed-point and stabilization theorem** for $Q = C^\top C$
with stabilizable $(A, B)$, detectable $(A, C)$, and $R \succ 0$. Bundles:
1. Loewner monotonicity and convergence of zero-initialized Riccati iteration to `P*`.
2. Unique stabilizing PSD solution `P*` of the DARE with Schur-stable closed loop `A - B K*`.
3. Global convergence of `riccatiIter` and induced LQR gains from every `P₀.PosSemidef`.
4. Exact evaluation and global infinite-horizon optimality of the stationary feedback `u*_k`. -/
theorem dare_monotoneFixedPoint_stabilizing {p : Type*} [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B) (hdet : Matrix.IsDetectable A C) :
    let Q := Cᵀ * C
    let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
    let Kstar := Matrix.lqrGain A B R Pstar
    let Astar := A - B * Kstar
    ((∀ k : ℕ,
        (Matrix.riccatiIter A B Q R 0 (k + 1) - Matrix.riccatiIter A B Q R 0 k).PosSemidef) ∧
        Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 Pstar)) ∧
      (Matrix.IsStabilizingDARE A B Q R Pstar ∧
        riccatiStep A B Q R Pstar = Pstar ∧
        (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P)) ∧
      (∀ {P₀ : Matrix n n ℝ}, P₀.PosSemidef →
        Tendsto (Matrix.riccatiIter A B Q R P₀) atTop (𝓝 Pstar) ∧
        Tendsto (fun k ↦ Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R P₀ k)) atTop
          (𝓝 Kstar)) ∧
      (∀ x₀ : n → ℝ,
        (let ustar : ℕ → m → ℝ := fun k ↦ -(Kstar *ᵥ ((Astar ^ k) *ᵥ x₀))
         (∑' k : ℕ,
           (Matrix.controlTrajectory A B x₀ ustar k ⬝ᵥ
               (Q *ᵥ Matrix.controlTrajectory A B x₀ ustar k) +
             ustar k ⬝ᵥ (R *ᵥ ustar k))) = bellmanValueQuad Pstar x₀) ∧
        (∀ u : ℕ → m → ℝ,
          Tendsto (Matrix.controlTrajectory A B x₀ u) atTop (𝓝 0) →
          Summable (fun k : ℕ ↦
            Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
              u k ⬝ᵥ (R *ᵥ u k)) →
          bellmanValueQuad Pstar x₀ ≤ ∑' k : ℕ,
            (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
              u k ⬝ᵥ (R *ᵥ u k)))) := by
  intro Q Pstar Kstar Astar
  have hQ : Q.PosSemidef := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self C
  have hPstar_stab : Matrix.IsStabilizingDARE A B Q R Pstar :=
    Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet
  have huniq : ∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P :=
    Matrix.existsUnique_isStabilizingDARE hR hstab hdet
  have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  have hCsqrt : Matrix.IsDetectable A (CFC.sqrt Q) :=
    Matrix.isDetectable_of_posSemidef_sub
      (by rw [hfac, sub_self]; exact Matrix.PosSemidef.zero) hdet
  refine ⟨⟨Matrix.posSemidef_riccatiIter_succ_sub A B hQ hR,
    Matrix.tendsto_riccatiIter_zero hQ hR hstab⟩, ?_, ?_, ?_⟩
  · exact ⟨hPstar_stab, (Matrix.isStabilizingDARE_iff.mp hPstar_stab).2.1, huniq⟩
  · intro P₀ hP₀
    exact ⟨Matrix.tendsto_riccatiIter hQ hR hP₀ hstab hCsqrt hPstar_stab,
      Matrix.tendsto_lqrGain_riccatiIter hQ hR hP₀ hstab hCsqrt hPstar_stab⟩
  · intro x₀
    refine ⟨?_, fun u hx hu ↦ Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hPstar_stab hx hu⟩
    have htraj : ∀ k : ℕ,
        Matrix.controlTrajectory A B x₀ (fun j ↦ -(Kstar *ᵥ ((Astar ^ j) *ᵥ x₀))) k =
          (Astar ^ k) *ᵥ x₀ :=
      Matrix.controlTrajectory_closedLoop_feedback A B Kstar x₀
    simp_rw [htraj]
    exact Matrix.tsum_stageCost_of_isStabilizingDARE hQ hR hPstar_stab x₀

/-- **Infinite-horizon DARE monotone fixed-point and stabilization theorem** for arbitrary
positive-semidefinite state weights `Q.PosSemidef` with `Matrix.IsDetectable A (CFC.sqrt Q)`. -/
theorem dare_monotoneFixedPoint_stabilizing_of_posSemidef
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hstab : Matrix.IsStabilizable A B)
    (hdet : Matrix.IsDetectable A (CFC.sqrt Q)) :
    let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
    let Kstar := Matrix.lqrGain A B R Pstar
    let Astar := A - B * Kstar
    ((∀ k : ℕ,
        (Matrix.riccatiIter A B Q R 0 (k + 1) - Matrix.riccatiIter A B Q R 0 k).PosSemidef) ∧
        Tendsto (Matrix.riccatiIter A B Q R 0) atTop (𝓝 Pstar)) ∧
      (Matrix.IsStabilizingDARE A B Q R Pstar ∧
        riccatiStep A B Q R Pstar = Pstar ∧
        (∃! P : Matrix n n ℝ, Matrix.IsStabilizingDARE A B Q R P)) ∧
      (∀ {P₀ : Matrix n n ℝ}, P₀.PosSemidef →
        Tendsto (Matrix.riccatiIter A B Q R P₀) atTop (𝓝 Pstar) ∧
        Tendsto (fun k ↦ Matrix.lqrGain A B R (Matrix.riccatiIter A B Q R P₀ k)) atTop
          (𝓝 Kstar)) ∧
      (∀ x₀ : n → ℝ,
        (let ustar : ℕ → m → ℝ := fun k ↦ -(Kstar *ᵥ ((Astar ^ k) *ᵥ x₀))
         (∑' k : ℕ,
           (Matrix.controlTrajectory A B x₀ ustar k ⬝ᵥ
               (Q *ᵥ Matrix.controlTrajectory A B x₀ ustar k) +
             ustar k ⬝ᵥ (R *ᵥ ustar k))) = bellmanValueQuad Pstar x₀) ∧
        (∀ u : ℕ → m → ℝ,
          Tendsto (Matrix.controlTrajectory A B x₀ u) atTop (𝓝 0) →
          Summable (fun k : ℕ ↦
            Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
              u k ⬝ᵥ (R *ᵥ u k)) →
          bellmanValueQuad Pstar x₀ ≤ ∑' k : ℕ,
            (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
              u k ⬝ᵥ (R *ᵥ u k)))) := by
  intro Pstar Kstar Astar
  have hfac : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  simpa only [hfac] using
    dare_monotoneFixedPoint_stabilizing (A := A) (B := B) (C := CFC.sqrt Q) hR hstab hdet

end InfiniteHorizonDARE

/-! ### 5. Non-Degenerate Witnesses -/

section Witnesses

-- Non-degenerate `2 × 2` golden-ratio DARE positive and negative root witness: for the unstable
-- plant `(A, B, Q, R) = (I₂, I₂, I₂, I₂)`, `((1 + √5) / 2) • 1` is the unique stabilizing DARE
-- solution, whereas the conjugate root `((1 - √5) / 2) • 1` solves `riccatiStep 1 1 1 1 P_neg =
-- P_neg` yet fails `Matrix.IsStabilizingDARE`.
example :
    let One2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_pos : Matrix (Fin 2) (Fin 2) ℝ := ((1 + √5) / 2 : ℝ) • One2
    let P_neg : Matrix (Fin 2) (Fin 2) ℝ := ((1 - √5) / 2 : ℝ) • One2
    Matrix.IsStabilizingDARE One2 One2 One2 One2 P_pos ∧
      riccatiStep One2 One2 One2 One2 P_neg = P_neg ∧
      ¬ Matrix.IsStabilizingDARE One2 One2 One2 One2 P_neg :=
  ⟨Matrix.isStabilizingDARE_goldenRatio_smul_one_fin_two,
    Matrix.riccatiStep_conjGoldenRatio_smul_one_fin_two,
    Matrix.not_isStabilizingDARE_conjGoldenRatio_smul_one_fin_two⟩

-- Concrete finite-horizon stochastic certainty-equivalence witness on `Fin 1` with
-- `A = B = Q = R = P_f = 1`, horizon `N = 1`, deterministic `x₀ = 1`, and symmetric `±1`
-- Rademacher disturbance under `TauCeti.Probability.rademacherMeasure`: `E[w] = 0`, covariance
-- `covW = 1`, strictly positive noise cost `(P₁ * covW).trace = 1 > 0`, and optimal expected cost
-- `5 / 2`.
example :
    let One1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let w : ℕ → ℝ → Fin 1 → ℝ := fun _ ω _ ↦ ω
    let P := backwardRiccati One1 One1 One1 One1 One1 1
    let ustar := stochasticOptimalControl One1 One1 One1 One1 One1 1 (fun _ ↦ x₀) w
    (∀ j : Fin 1, ∫ ω, w 0 ω j ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      (∀ i j : Fin 1,
        ∫ ω, w 0 ω i * w 0 ω j ∂TauCeti.Probability.rademacherMeasure = One1 i j) ∧
      0 < (P 1 * One1).trace ∧
      (P 1 * One1).trace = 1 ∧
      ∫ ω, stochasticFiniteCost One1 One1 One1 One1 One1 1 (fun _ ↦ x₀) ustar w ω
        ∂TauCeti.Probability.rademacherMeasure = 5 / 2 := by
  intro One1 x₀ w P ustar
  have hmean : ∀ k < 1, ∀ j : Fin 1,
      ∫ ω, w k ω j ∂TauCeti.Probability.rademacherMeasure = 0 := fun _ _ _ ↦
    TauCeti.Probability.integral_id_rademacherMeasure
  have hcov : ∀ k < 1,
      (∀ i j : Fin 1,
          Integrable (fun ω ↦ w k ω i * w k ω j) TauCeti.Probability.rademacherMeasure) ∧
        (∀ i j : Fin 1,
          ∫ ω, w k ω i * w k ω j ∂TauCeti.Probability.rademacherMeasure = One1 i j) := by
    intro k _
    refine ⟨fun _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _, fun i j ↦ ?_⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simpa [w, One1, sq] using TauCeti.Probability.integral_pow_rademacherMeasure 2
  have hP1 : P 1 = One1 := backwardRiccati_terminal One1 One1 One1 One1 One1 1
  have htr : (P 1 * One1).trace = 1 := by
    simp only [hP1, mul_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, One1]
  have hP0 : P 0 = (3 / 2 : ℝ) • One1 := by
    dsimp only [P]
    rw [backwardRiccati_step One1 One1 One1 One1 One1 (by omega : 0 < 1)]
    change riccatiStep One1 One1 One1 One1 (P 1) = (3 / 2 : ℝ) • One1
    have hinv : (Matrix.lqrControlHessian One1 One1 One1)⁻¹ = (2⁻¹ : ℝ) • One1 := by
      refine Matrix.inv_eq_right_inv ?_
      ext a b
      rw [Fin.eq_zero a, Fin.eq_zero b]
      simp only [One1, Matrix.lqrControlHessian_def, Matrix.transpose_one, Matrix.mul_one,
        Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
      norm_num
    rw [hP1, riccatiStep_eq_matrix, hinv]
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [One1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    norm_num
  have hopt := stochasticLQR_certaintyEquivalence_optimal_of_indep
    (μ := TauCeti.Probability.rademacherMeasure)
    (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    Matrix.PosDef.one.posSemidef Matrix.PosDef.one Matrix.PosDef.one.posSemidef
    1 x₀ w (fun _ ↦ One1) hcov hmean
    (fun _ _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _)
    (fun k hk ↦ by
      obtain rfl : k = 0 := by omega
      have hconst : stochasticOptimalTrajectory (1 : Matrix (Fin 1) (Fin 1) ℝ)
          (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 (fun _ ↦ x₀) w 0 = fun _ ↦ x₀ := rfl
      rw [hconst]
      exact ProbabilityTheory.indepFun_const_left x₀ (w 0))
    (fun _ _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _)
  refine ⟨hmean 0 (by omega), (hcov 0 (by omega)).2, by rw [htr]; norm_num, htr, ?_⟩
  change ∫ ω, stochasticFiniteCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 1 1 1 (fun _ ↦ x₀)
      (stochasticOptimalControl 1 1 1 1 1 1 (fun _ ↦ x₀) w) w ω
      ∂TauCeti.Probability.rademacherMeasure = 5 / 2
  rw [hopt.1, Finset.sum_range_one]
  change x₀ ⬝ᵥ (P 0 *ᵥ x₀) + (P 1 * One1).trace = 5 / 2
  rw [hP0, htr]
  simp only [One1, Matrix.smul_mulVec, Matrix.one_mulVec, x₀, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  norm_num

end Witnesses

end PaperLib.Optimization.OptimalControl.LQR
