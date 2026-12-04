module

public import PaperLib.Probability.LinearQuadraticGaussian.LinearLyapODE
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed

/-!
# Continuous-Time Stochastic Control Riccati Differential Equations

This module defines the operators, solution predicates, algebraic Joseph/completion-of-squares
identities, matrix Loewner/resolvent bounds, Carathéodory uniqueness, and symmetry preservation
under standard Lean axioms for the continuous-time stochastic linear-quadratic Riccati differential
equation (SRDE) on $[a, b]$:
$$-\dot{P}(t) = Q(t) + A(t)^\top P(t) + P(t) A(t) + \sum_{k \in \iota} C_k(t)^\top P(t) C_k(t)
  - \mathcal{L}(t, P(t))\,\mathcal{R}(t, P(t))^{-1}\,\mathcal{G}(t, P(t)),
  \qquad P(b) = F,$$
where
- $\mathcal{R}(t, P) = R(t) + \sum_{k \in \iota} D_k(t)^\top P D_k(t)$,
- $\mathcal{G}(t, P) = B(t)^\top P + \sum_{k \in \iota} D_k(t)^\top P C_k(t) + M(t)^\top$,
- $\mathcal{L}(t, P) = P B(t) + \sum_{k \in \iota} C_k(t)^\top P D_k(t) + M(t)$.

## Main declarations

- `ProbabilityTheory.stochRiccatiHessian`, `ProbabilityTheory.stochRiccatiCrossLeft`,
  `ProbabilityTheory.stochRiccatiCross`, `ProbabilityTheory.stochRiccatiGain`,
  `ProbabilityTheory.stochRiccatiRHS`, `ProbabilityTheory.stochRiccatiClosedLoopQ`,
  `ProbabilityTheory.stochRiccatiClosedLoopRHS` and their `_def` / `_apply` lemmas.
- `ProbabilityTheory.stochRiccati_vector_completion_of_squares`,
  `ProbabilityTheory.stochRiccatiClosedLoopRHS_sub_stochRiccatiRHS`,
  `ProbabilityTheory.stochRiccatiRHS_eq_closedLoopRHS`.
- `ProbabilityTheory.posSemidef_fromBlocks_zero_iff`,
  `ProbabilityTheory.posSemidef_stochRiccatiClosedLoopQ`.
- `ProbabilityTheory.IsStochRiccatiSolOn`, `ProbabilityTheory.isStochRiccatiSolOn_def`,
  `ProbabilityTheory.isStochRiccatiSolOn_iff`,
  `ProbabilityTheory.IsStochRiccatiSolOn.hasDerivWithinAt_of_continuousOn`,
  `ProbabilityTheory.isStochRiccatiSolOn_of_hasDerivWithinAt`,
  `ProbabilityTheory.stochRiccatiRev`, `ProbabilityTheory.isStochRiccatiSolOn_iff_reverse`.
- `ProbabilityTheory.posDef_of_smul_one_le`,
  `ProbabilityTheory.abs_entry_inv_le_of_smul_one_le`,
  `ProbabilityTheory.linfty_opNorm_inv_le_of_smul_one_le`,
  `ProbabilityTheory.matrix_inv_sub_inv`.
- `ProbabilityTheory.eqOn_of_isStochRiccatiSolOn`,
  `ProbabilityTheory.isSymm_of_isStochRiccatiSolOn`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti ODE
open scoped Topology Matrix MatrixOrder NNReal

namespace ProbabilityTheory

/-! ### 1. Stochastic Riccati Algebraic Operators and Joseph Completion of Squares -/

section StochasticRiccatiAlgebra

section Operators

/-- Control Hessian operator for the stochastic Riccati equation:
$$\mathcal{R}(R, D, P) = R + \sum_{k \in \iota} D_k^\top P D_k.$$ -/
def stochRiccatiHessian {n q ι : Type*} [Fintype n] [Fintype ι]
    (R : Matrix q q ℝ) (D : ι → Matrix n q ℝ) (P : Matrix n n ℝ) :
    Matrix q q ℝ :=
  R + ∑ k : ι, (D k)ᵀ * P * D k

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiHessian`. -/
theorem stochRiccatiHessian_def {n q ι : Type*} [Fintype n] [Fintype ι]
    (R : Matrix q q ℝ) (D : ι → Matrix n q ℝ) (P : Matrix n n ℝ) :
    stochRiccatiHessian R D P = R + ∑ k : ι, (D k)ᵀ * P * D k := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiHessian`. -/
@[simp, grind =]
theorem stochRiccatiHessian_apply {n q ι : Type*} [Fintype n] [Fintype ι]
    (R : Matrix q q ℝ) (D : ι → Matrix n q ℝ) (P : Matrix n n ℝ) (i j : q) :
    stochRiccatiHessian R D P i j = (R + ∑ k : ι, (D k)ᵀ * P * D k) i j := rfl

/-- Left cross-coupling matrix for the stochastic Riccati equation:
$$\mathcal{L}(B, C, D, M, P) = P B + \sum_{k \in \iota} C_k^\top P D_k + M.$$ -/
def stochRiccatiCrossLeft {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) : Matrix n q ℝ :=
  P * B + ∑ k : ι, (C k)ᵀ * P * D k + M

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiCrossLeft`. -/
theorem stochRiccatiCrossLeft_def {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) :
    stochRiccatiCrossLeft B C D M P = P * B + ∑ k : ι, (C k)ᵀ * P * D k + M := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiCrossLeft`. -/
@[simp, grind =]
theorem stochRiccatiCrossLeft_apply {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) (i : n) (j : q) :
    stochRiccatiCrossLeft B C D M P i j = (P * B + ∑ k : ι, (C k)ᵀ * P * D k + M) i j := rfl

/-- Right cross-coupling matrix for the stochastic Riccati equation:
$$\mathcal{G}(B, C, D, M, P) = B^\top P + \sum_{k \in \iota} D_k^\top P C_k + M^\top.$$ -/
def stochRiccatiCross {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) : Matrix q n ℝ :=
  Bᵀ * P + ∑ k : ι, (D k)ᵀ * P * C k + Mᵀ

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiCross`. -/
theorem stochRiccatiCross_def {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) :
    stochRiccatiCross B C D M P = Bᵀ * P + ∑ k : ι, (D k)ᵀ * P * C k + Mᵀ := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiCross`. -/
@[simp, grind =]
theorem stochRiccatiCross_apply {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) (i : q) (j : n) :
    stochRiccatiCross B C D M P i j = (Bᵀ * P + ∑ k : ι, (D k)ᵀ * P * C k + Mᵀ) i j := rfl

/-- Optimal feedback gain matrix for the stochastic Riccati equation:
$$K(P) = \mathcal{R}(R, D, P)^{-1} \mathcal{G}(B, C, D, M, P).$$ -/
def stochRiccatiGain {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (R : Matrix q q ℝ) (P : Matrix n n ℝ) : Matrix q n ℝ :=
  (stochRiccatiHessian R D P)⁻¹ * stochRiccatiCross B C D M P

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiGain`. -/
theorem stochRiccatiGain_def {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (R : Matrix q q ℝ) (P : Matrix n n ℝ) :
    stochRiccatiGain B C D M R P =
      (stochRiccatiHessian R D P)⁻¹ * stochRiccatiCross B C D M P := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiGain`. -/
@[simp, grind =]
theorem stochRiccatiGain_apply {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (R : Matrix q q ℝ) (P : Matrix n n ℝ) (i : q) (j : n) :
    stochRiccatiGain B C D M R P i j =
      ((stochRiccatiHessian R D P)⁻¹ * stochRiccatiCross B C D M P) i j := rfl

/-- Right-hand side of the backward stochastic Riccati ODE $-\dot{P} = \Phi(P)$:
$$\Phi(P) = Q + A^\top P + P A + \sum_{k \in \iota} C_k^\top P C_k
  - \mathcal{L}(P)\,\mathcal{R}(P)^{-1}\,\mathcal{G}(P).$$ -/
def stochRiccatiRHS {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Q + Aᵀ * P + P * A + ∑ k : ι, (C k)ᵀ * P * C k -
    stochRiccatiCrossLeft B C D M P * (stochRiccatiHessian R D P)⁻¹ *
      stochRiccatiCross B C D M P

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiRHS`. -/
theorem stochRiccatiRHS_def {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (P : Matrix n n ℝ) :
    stochRiccatiRHS A B C D Q R M P =
      Q + Aᵀ * P + P * A + ∑ k : ι, (C k)ᵀ * P * C k -
        stochRiccatiCrossLeft B C D M P * (stochRiccatiHessian R D P)⁻¹ *
          stochRiccatiCross B C D M P := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiRHS`. -/
@[simp, grind =]
theorem stochRiccatiRHS_apply {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (P : Matrix n n ℝ) (i j : n) :
    stochRiccatiRHS A B C D Q R M P i j =
      (Q + Aᵀ * P + P * A + ∑ k : ι, (C k)ᵀ * P * C k -
        stochRiccatiCrossLeft B C D M P * (stochRiccatiHessian R D P)⁻¹ *
          stochRiccatiCross B C D M P) i j := rfl

/-- Closed-loop state weight matrix for state feedback $u = -K x$:
$$Q_{\mathrm{cl}}(K) = Q + K^\top R K - M K - K^\top M^\top.$$ -/
def stochRiccatiClosedLoopQ {n q : Type*} [Fintype q]
    (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (K : Matrix q n ℝ) : Matrix n n ℝ :=
  Q + Kᵀ * R * K - M * K - Kᵀ * Mᵀ

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiClosedLoopQ`. -/
theorem stochRiccatiClosedLoopQ_def {n q : Type*} [Fintype q]
    (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (K : Matrix q n ℝ) :
    stochRiccatiClosedLoopQ Q R M K = Q + Kᵀ * R * K - M * K - Kᵀ * Mᵀ := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiClosedLoopQ`. -/
@[simp, grind =]
theorem stochRiccatiClosedLoopQ_apply {n q : Type*} [Fintype q]
    (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (K : Matrix q n ℝ) (i j : n) :
    stochRiccatiClosedLoopQ Q R M K i j = (Q + Kᵀ * R * K - M * K - Kᵀ * Mᵀ) i j := rfl

/-- Closed-loop Lyapunov–Itô operator for state feedback $u = -K x$:
$$\Phi_{\mathrm{cl}}(K, P) = Q_{\mathrm{cl}}(K) + (A - B K)^\top P + P (A - B K)
  + \sum_{k \in \iota} (C_k - D_k K)^\top P (C_k - D_k K).$$ -/
def stochRiccatiClosedLoopRHS {n q ι : Type*} [Fintype n] [Fintype q] [Fintype ι]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ)
    (K : Matrix q n ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  stochRiccatiClosedLoopQ Q R M K + (A - B * K)ᵀ * P + P * (A - B * K) +
    ∑ k : ι, (C k - D k * K)ᵀ * P * (C k - D k * K)

/-- Definitional unfolding of `ProbabilityTheory.stochRiccatiClosedLoopRHS`. -/
theorem stochRiccatiClosedLoopRHS_def {n q ι : Type*} [Fintype n] [Fintype q] [Fintype ι]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ) (K : Matrix q n ℝ)
    (P : Matrix n n ℝ) :
    stochRiccatiClosedLoopRHS A B C D Q R M K P =
      stochRiccatiClosedLoopQ Q R M K + (A - B * K)ᵀ * P + P * (A - B * K) +
        ∑ k : ι, (C k - D k * K)ᵀ * P * (C k - D k * K) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.stochRiccatiClosedLoopRHS`. -/
@[simp, grind =]
theorem stochRiccatiClosedLoopRHS_apply {n q ι : Type*} [Fintype n] [Fintype q] [Fintype ι]
    (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ) (K : Matrix q n ℝ)
    (P : Matrix n n ℝ) (i j : n) :
    stochRiccatiClosedLoopRHS A B C D Q R M K P i j =
      (stochRiccatiClosedLoopQ Q R M K + (A - B * K)ᵀ * P + P * (A - B * K) +
        ∑ k : ι, (C k - D k * K)ᵀ * P * (C k - D k * K)) i j := rfl

/-- Identification of `stochRiccatiClosedLoopRHS` with `linearLyapItoRHS`. -/
theorem stochRiccatiClosedLoopRHS_eq_linearLyapItoRHS {n q ι : Type*} [Fintype n] [Fintype q]
    [Fintype ι] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n q ℝ) (C : ι → ℝ → Matrix n n ℝ)
    (D : ι → ℝ → Matrix n q ℝ) (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix q q ℝ)
    (M : ℝ → Matrix n q ℝ) (K : ℝ → Matrix q n ℝ) (t : ℝ) (P : Matrix n n ℝ) :
    stochRiccatiClosedLoopRHS (A t) (B t) (fun k ↦ C k t) (fun k ↦ D k t)
        (Q t) (R t) (M t) (K t) P =
      linearLyapItoRHS (fun s ↦ A s - B s * K s) (fun k s ↦ C k s - D k s * K s)
        (fun s ↦ stochRiccatiClosedLoopQ (Q s) (R s) (M s) (K s)) t P := rfl

end Operators

section AlgebraIdentities

theorem stochRiccatiCrossLeft_transpose {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) :
    (stochRiccatiCrossLeft B C D M P)ᵀ = stochRiccatiCross B C D M Pᵀ := by
  simp only [stochRiccatiCrossLeft, stochRiccatiCross, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum, Matrix.mul_assoc]

theorem stochRiccatiCross_transpose {n q ι : Type*} [Fintype n] [Fintype ι]
    (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ) (D : ι → Matrix n q ℝ)
    (M : Matrix n q ℝ) (P : Matrix n n ℝ) :
    (stochRiccatiCross B C D M P)ᵀ = stochRiccatiCrossLeft B C D M Pᵀ := by
  simp only [stochRiccatiCrossLeft, stochRiccatiCross, Matrix.transpose_add,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_sum, Matrix.mul_assoc]

theorem stochRiccatiHessian_transpose {n q ι : Type*} [Fintype n] [Fintype ι]
    {R : Matrix q q ℝ} (hR : R.IsSymm) (D : ι → Matrix n q ℝ) (P : Matrix n n ℝ) :
    (stochRiccatiHessian R D P)ᵀ = stochRiccatiHessian R D Pᵀ := by
  simp only [stochRiccatiHessian, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.transpose_mul, Matrix.transpose_transpose, hR.eq, Matrix.mul_assoc]

theorem isSymm_stochRiccatiHessian {n q ι : Type*} [Fintype n] [Fintype ι]
    {R : Matrix q q ℝ} (hR : R.IsSymm) (D : ι → Matrix n q ℝ)
    {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (stochRiccatiHessian R D P).IsSymm := by
  rw [Matrix.IsSymm, stochRiccatiHessian_transpose hR, hP.eq]

theorem posSemidef_stochRiccatiHessian {n q ι : Type*} [Fintype n] [Finite q] [Fintype ι]
    {R : Matrix q q ℝ} (hR : R.PosSemidef) (D : ι → Matrix n q ℝ)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (stochRiccatiHessian R D P).PosSemidef := by
  rw [stochRiccatiHessian_def]
  exact hR.add (posSemidef_sum Finset.univ fun k _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.conjTranspose_mul_mul_same (D k))

theorem posDef_stochRiccatiHessian {n q ι : Type*} [Fintype n] [Finite q] [Fintype ι]
    {R : Matrix q q ℝ} (hR : R.PosDef) (D : ι → Matrix n q ℝ)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (stochRiccatiHessian R D P).PosDef :=
  hR.add_posSemidef (posSemidef_sum Finset.univ fun k _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.conjTranspose_mul_mul_same (D k))

theorem stochRiccatiHessian_mono {n q ι : Type*} [Fintype n] [Finite q] [Fintype ι]
    {R : Matrix q q ℝ} (D : ι → Matrix n q ℝ) {P₁ P₂ : Matrix n n ℝ} (hP : P₁ ≤ P₂) :
    stochRiccatiHessian R D P₁ ≤ stochRiccatiHessian R D P₂ := by
  rw [Matrix.le_iff]
  have hdiff : stochRiccatiHessian R D P₂ - stochRiccatiHessian R D P₁ =
      ∑ k : ι, (D k)ᵀ * (P₂ - P₁) * D k := by
    simp only [stochRiccatiHessian, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact posSemidef_sum Finset.univ fun k _ ↦ by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.le_iff.mp hP).conjTranspose_mul_mul_same (D k)

theorem stochRiccatiRHS_transpose {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    [Fintype ι] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) {Q : Matrix n n ℝ} {R : Matrix q q ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (M : Matrix n q ℝ) (P : Matrix n n ℝ) :
    (stochRiccatiRHS A B C D Q R M P)ᵀ = stochRiccatiRHS A B C D Q R M Pᵀ := by
  simp only [stochRiccatiRHS, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_sum, Matrix.transpose_nonsing_inv,
    hQ.eq, stochRiccatiCross_transpose, stochRiccatiCrossLeft_transpose,
    stochRiccatiHessian_transpose hR, Matrix.mul_assoc]
  abel

theorem isSymm_stochRiccatiRHS {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    [Fintype ι] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) {Q : Matrix n n ℝ} {R : Matrix q q ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (M : Matrix n q ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (stochRiccatiRHS A B C D Q R M P).IsSymm := by
  rw [Matrix.IsSymm, stochRiccatiRHS_transpose A B C D hQ hR M P, hP.eq]

theorem isSymm_stochRiccatiClosedLoopQ {n q : Type*} [Fintype q]
    {Q : Matrix n n ℝ} {R : Matrix q q ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (M : Matrix n q ℝ) (K : Matrix q n ℝ) :
    (stochRiccatiClosedLoopQ Q R M K).IsSymm := by
  rw [Matrix.IsSymm, stochRiccatiClosedLoopQ_def]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, hQ.eq, hR.eq, Matrix.mul_assoc]
  abel

private lemma fromBlocks_dotProduct_mulVec_sumElim {n q : Type*} [Fintype n] [Fintype q]
    (Q : Matrix n n ℝ) (R : Matrix q q ℝ) (M : Matrix n q ℝ) (x : n → ℝ) (u : q → ℝ) :
    Sum.elim x u ⬝ᵥ (Matrix.fromBlocks Q M Mᵀ R *ᵥ Sum.elim x u) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) := by
  have hmv : Matrix.fromBlocks Q M Mᵀ R *ᵥ Sum.elim x u =
      Sum.elim (Q *ᵥ x + M *ᵥ u) (Mᵀ *ᵥ x + R *ᵥ u) := by
    ext i; rcases i with i | j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hmv]
  have hdot (a c : n → ℝ) (b d : q → ℝ) :
      Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
    simp [dotProduct, Fintype.sum_sum_type]
  have hmx : u ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ u) := by
    rw [dotProduct_mulVec u Mᵀ x, vecMul_transpose, dotProduct_comm]
  rw [hdot, dotProduct_add, dotProduct_add, hmx]
  ring

/-- When cross-term $M = 0$, positive semidefiniteness of the joint block cost matrix
`fromBlocks Q 0 0 R` is equivalent to `Q.PosSemidef ∧ R.PosSemidef`. -/
theorem posSemidef_fromBlocks_zero_iff {n q : Type*} [Finite n] [Finite q]
    {Q : Matrix n n ℝ} {R : Matrix q q ℝ} :
    (Matrix.fromBlocks Q 0 0 R).PosSemidef ↔ Q.PosSemidef ∧ R.PosSemidef := by
  let _ := Fintype.ofFinite n
  let _ := Fintype.ofFinite q
  constructor
  · intro h
    have hh : (Matrix.fromBlocks Q 0 0 R)ᴴ = Matrix.fromBlocks Q 0 0 R := h.isHermitian.eq
    rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero] at hh
    refine ⟨?_, ?_⟩
    · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
      · exact congrArg Matrix.toBlocks₁₁ hh
      · have h0 := h.dotProduct_mulVec_nonneg (Sum.elim x 0)
        rw [star_trivial, ← Matrix.transpose_zero (α := ℝ) (m := n) (n := q),
          fromBlocks_dotProduct_mulVec_sumElim] at h0
        simpa only [Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, mul_zero, add_zero,
          star_trivial] using h0
    · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
      · exact congrArg Matrix.toBlocks₂₂ hh
      · have h0 := h.dotProduct_mulVec_nonneg (Sum.elim 0 u)
        rw [star_trivial, ← Matrix.transpose_zero (α := ℝ) (m := n) (n := q),
          fromBlocks_dotProduct_mulVec_sumElim] at h0
        simpa only [Matrix.zero_mulVec, dotProduct_zero, zero_dotProduct, mul_zero, add_zero,
          zero_add, star_trivial] using h0
  · rintro ⟨hQ, hR⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_zero, hQ.1, hR.1]
    · have hz : z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) := by
        ext i; rcases i with i | j <;> rfl
      rw [hz, star_trivial, ← Matrix.transpose_zero (α := ℝ) (m := n) (n := q),
        fromBlocks_dotProduct_mulVec_sumElim]
      simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero]
      exact add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg _)
        (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg _)

/-- Positivity of the closed-loop state weight `stochRiccatiClosedLoopQ Q R M K` whenever the
joint state-control cost block matrix `fromBlocks Q M Mᵀ R` is positive semidefinite. -/
theorem posSemidef_stochRiccatiClosedLoopQ {n q : Type*} [Finite n] [Fintype q]
    {Q : Matrix n n ℝ} {R : Matrix q q ℝ} {M : Matrix n q ℝ}
    (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hblock : (Matrix.fromBlocks Q M Mᵀ R).PosSemidef) (K : Matrix q n ℝ) :
    (stochRiccatiClosedLoopQ Q R M K).PosSemidef := by
  let _ := Fintype.ofFinite n
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_stochRiccatiClosedLoopQ hQ hR M K)) fun x ↦ ?_
  have h0 := hblock.dotProduct_mulVec_nonneg (Sum.elim x (-(K *ᵥ x)))
  rw [star_trivial, fromBlocks_dotProduct_mulVec_sumElim] at h0
  have heq : x ⬝ᵥ (stochRiccatiClosedLoopQ Q R M K *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ -(K *ᵥ x))) + (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ -(K *ᵥ x)) := by
    simp only [stochRiccatiClosedLoopQ, sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    have hKTRK : x ⬝ᵥ (Kᵀ *ᵥ (R *ᵥ (K *ᵥ x))) = (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    have hKM : x ⬝ᵥ (Kᵀ *ᵥ (Mᵀ *ᵥ x)) = (M *ᵥ (K *ᵥ x)) ⬝ᵥ x := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose]
    rw [hKTRK, hKM, dotProduct_comm (M *ᵥ (K *ᵥ x)) x]
    ring
  rw [star_trivial, heq]
  exact h0

private lemma isSymm_ext_of_dotProduct_mulVec {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : n → ℝ, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (B *ᵥ x)) : A = B := by
  classical
  ext i j
  have h1 := h (Pi.single i 1 + Pi.single j 1)
  have hi := h (Pi.single i 1)
  have hj := h (Pi.single j 1)
  have hsingle (M : Matrix n n ℝ) (a b : n) :
      Pi.single a (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsingle] at h1 hi hj
  rw [hA.apply i j, hB.apply i j] at h1
  linarith

private lemma isSymm_dotProduct_mulVec_comm {m : Type*} [Fintype m]
    {S : Matrix m m ℝ} (hS : S.IsSymm) (a b : m → ℝ) :
    a ⬝ᵥ (S *ᵥ b) = b ⬝ᵥ (S *ᵥ a) := by
  have h1 : a ᵥ* S = S *ᵥ a := by
    conv_lhs => rw [← hS.eq]
    exact vecMul_transpose S a
  rw [dotProduct_mulVec, h1, dotProduct_comm]

/-- **Pointwise Hamiltonian completion-of-squares identity** for the stochastic Riccati operator:
for symmetric `P`, `R` and invertible $\mathcal{R}(R, D, P)$,
$$\begin{aligned}
x^\top Q x + 2\,x^\top M u + u^\top R u
  &+ 2\,x^\top P (A x + B u)
  + \sum_{k \in \iota} (C_k x + D_k u)^\top P (C_k x + D_k u) \\
  &= x^\top \Phi(P) x
  + (u + K(P) x)^\top \mathcal{R}(P) (u + K(P) x).
\end{aligned}$$ -/
theorem stochRiccati_vector_completion_of_squares {n q ι : Type*} [Fintype n] [Fintype q]
    [DecidableEq q] [Fintype ι] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) (Q : Matrix n n ℝ) {R : Matrix q q ℝ} (hR : R.IsSymm)
    (M : Matrix n q ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (hH : IsUnit (stochRiccatiHessian R D P)) (x : n → ℝ) (u : q → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ u)) + u ⬝ᵥ (R *ᵥ u) +
        2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) +
        ∑ k : ι, (C k *ᵥ x + D k *ᵥ u) ⬝ᵥ (P *ᵥ (C k *ᵥ x + D k *ᵥ u)) =
      x ⬝ᵥ (stochRiccatiRHS A B C D Q R M P *ᵥ x) +
        (u + stochRiccatiGain B C D M R P *ᵥ x) ⬝ᵥ
          (stochRiccatiHessian R D P *ᵥ (u + stochRiccatiGain B C D M R P *ᵥ x)) := by
  let H := stochRiccatiHessian R D P
  let L := stochRiccatiCrossLeft B C D M P
  let G := stochRiccatiCross B C D M P
  let K := stochRiccatiGain B C D M R P
  have hH_symm : H.IsSymm := isSymm_stochRiccatiHessian hR D hP
  have hH_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH
  have hHK : H * K = G := by
    dsimp only [K, stochRiccatiGain, H, G]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv H hH_det, Matrix.one_mul]
  have hL_eq : L = Gᵀ := by
    dsimp only [L, G]
    rw [stochRiccatiCross_transpose, hP.eq]
  have hKTHK : Kᵀ * H * K = L * H⁻¹ * G := by
    have hHinv_symm : H⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hH_symm.eq]
    dsimp only [K, stochRiccatiGain]
    change (H⁻¹ * G)ᵀ * H * (H⁻¹ * G) = L * H⁻¹ * G
    rw [Matrix.transpose_mul, ← hL_eq, hHinv_symm.eq, Matrix.mul_assoc L,
      Matrix.nonsing_inv_mul H hH_det, Matrix.mul_one, Matrix.mul_assoc]
  have hcross : u ⬝ᵥ (H *ᵥ (K *ᵥ x)) =
      x ⬝ᵥ (P *ᵥ (B *ᵥ u)) + ∑ k : ι, (C k *ᵥ x) ⬝ᵥ (P *ᵥ (D k *ᵥ u)) + x ⬝ᵥ (M *ᵥ u) := by
    rw [Matrix.mulVec_mulVec, hHK]
    dsimp only [G, stochRiccatiCross]
    simp only [add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
      ← Matrix.mulVec_mulVec]
    have h1 : u ⬝ᵥ (Bᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (B *ᵥ u)) := by
      rw [dotProduct_mulVec, vecMul_transpose, isSymm_dotProduct_mulVec_comm hP]
    have h2 (k : ι) : u ⬝ᵥ ((D k)ᵀ *ᵥ (P *ᵥ (C k *ᵥ x))) =
        (C k *ᵥ x) ⬝ᵥ (P *ᵥ (D k *ᵥ u)) := by
      rw [dotProduct_mulVec, vecMul_transpose, isSymm_dotProduct_mulVec_comm hP]
    have h3 : u ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ u) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    rw [h1, h3]; simp_rw [h2]
  have hSu : u ⬝ᵥ (H *ᵥ u) =
      u ⬝ᵥ (R *ᵥ u) + ∑ k : ι, (D k *ᵥ u) ⬝ᵥ (P *ᵥ (D k *ᵥ u)) := by
    dsimp only [H, stochRiccatiHessian]
    simp only [add_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sum,
      ← Matrix.mulVec_mulVec]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dotProduct_mulVec, vecMul_transpose]
  have hS_quad : (u + K *ᵥ x) ⬝ᵥ (H *ᵥ (u + K *ᵥ x)) =
      u ⬝ᵥ (H *ᵥ u) + 2 * (u ⬝ᵥ (H *ᵥ (K *ᵥ x))) + x ⬝ᵥ ((Kᵀ * H * K) *ᵥ x) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      isSymm_dotProduct_mulVec_comm hH_symm (K *ᵥ x) u]
    have hkt : (K *ᵥ x) ⬝ᵥ (H *ᵥ (K *ᵥ x)) = x ⬝ᵥ ((Kᵀ * H * K) *ᵥ x) := by
      conv_rhs =>
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
          ← Matrix.mulVec_mulVec]
    rw [hkt]; ring
  have hP_sum (k : ι) : (C k *ᵥ x + D k *ᵥ u) ⬝ᵥ (P *ᵥ (C k *ᵥ x + D k *ᵥ u)) =
      (C k *ᵥ x) ⬝ᵥ (P *ᵥ (C k *ᵥ x)) + 2 * ((C k *ᵥ x) ⬝ᵥ (P *ᵥ (D k *ᵥ u))) +
        (D k *ᵥ u) ⬝ᵥ (P *ᵥ (D k *ᵥ u)) := by
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      isSymm_dotProduct_mulVec_comm hP (D k *ᵥ u) (C k *ᵥ x)]
    ring
  have hPhi : x ⬝ᵥ (stochRiccatiRHS A B C D Q R M P *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) +
        ∑ k : ι, (C k *ᵥ x) ⬝ᵥ (P *ᵥ (C k *ᵥ x)) - x ⬝ᵥ ((Kᵀ * H * K) *ᵥ x) := by
    rw [stochRiccatiRHS_def]
    change x ⬝ᵥ ((Q + Aᵀ * P + P * A + ∑ k : ι, (C k)ᵀ * P * C k - L * H⁻¹ * G) *ᵥ x) = _
    rw [← hKTHK, sub_mulVec, add_mulVec, add_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
      dotProduct_add, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    have hAT : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
        isSymm_dotProduct_mulVec_comm hP]
    have hPA : x ⬝ᵥ ((P * A) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec]
    have hCT (k : ι) : x ⬝ᵥ (((C k)ᵀ * P * C k) *ᵥ x) = (C k *ᵥ x) ⬝ᵥ (P *ᵥ (C k *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hAT, hPA]; simp_rw [hCT]; ring
  rw [hS_quad, hSu, hcross, hPhi, mulVec_add, dotProduct_add]
  simp_rw [hP_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- **Matrix Joseph completion-of-squares difference**: for any feedback gain matrix
`K : Matrix q n ℝ`,
$$\Phi_{\mathrm{cl}}(K, P) - \Phi(P) = (K - K(P))^\top\,\mathcal{R}(P)\,(K - K(P)).$$ -/
theorem stochRiccatiClosedLoopRHS_sub_stochRiccatiRHS {n q ι : Type*} [Fintype n] [Fintype q]
    [DecidableEq q] [Fintype ι] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) {Q : Matrix n n ℝ} {R : Matrix q q ℝ} (hQ : Q.IsSymm)
    (hR : R.IsSymm) (M : Matrix n q ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (hH : IsUnit (stochRiccatiHessian R D P)) (K : Matrix q n ℝ) :
    stochRiccatiClosedLoopRHS A B C D Q R M K P - stochRiccatiRHS A B C D Q R M P =
      (K - stochRiccatiGain B C D M R P)ᵀ * stochRiccatiHessian R D P *
        (K - stochRiccatiGain B C D M R P) := by
  let Kstar := stochRiccatiGain B C D M R P
  let H := stochRiccatiHessian R D P
  have hH_symm : H.IsSymm := isSymm_stochRiccatiHessian hR D hP
  have hdiff_symm : (stochRiccatiClosedLoopRHS A B C D Q R M K P -
      stochRiccatiRHS A B C D Q R M P).IsSymm := by
    have hcl_symm : (stochRiccatiClosedLoopRHS A B C D Q R M K P).IsSymm := by
      simp only [stochRiccatiClosedLoopRHS, Matrix.IsSymm, Matrix.transpose_add,
        (isSymm_stochRiccatiClosedLoopQ hQ hR M K).eq, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_sum, hP.eq, Matrix.mul_assoc]
      abel
    exact hcl_symm.sub (isSymm_stochRiccatiRHS A B C D hQ hR M hP)
  have hrhs_symm : ((K - Kstar)ᵀ * H * (K - Kstar)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hH_symm.eq, Matrix.mul_assoc]
  refine isSymm_ext_of_dotProduct_mulVec hdiff_symm hrhs_symm fun x ↦ ?_
  have hvec := stochRiccati_vector_completion_of_squares A B C D Q hR M hP hH x (-(K *ᵥ x))
  have hlhs : x ⬝ᵥ (stochRiccatiClosedLoopRHS A B C D Q R M K P *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ -(K *ᵥ x))) + (-(K *ᵥ x)) ⬝ᵥ (R *ᵥ -(K *ᵥ x)) +
        2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ -(K *ᵥ x)))) +
        ∑ k : ι, (C k *ᵥ x + D k *ᵥ -(K *ᵥ x)) ⬝ᵥ
          (P *ᵥ (C k *ᵥ x + D k *ᵥ -(K *ᵥ x))) := by
    simp only [stochRiccatiClosedLoopRHS, stochRiccatiClosedLoopQ, add_mulVec, sub_mulVec,
      dotProduct_add, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    have hKTRK : x ⬝ᵥ (Kᵀ *ᵥ (R *ᵥ (K *ᵥ x))) = (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
      rw [dotProduct_mulVec, vecMul_transpose]
    have hKM : x ⬝ᵥ (Kᵀ *ᵥ (Mᵀ *ᵥ x)) = x ⬝ᵥ (M *ᵥ (K *ᵥ x)) := by
      rw [dotProduct_mulVec, vecMul_transpose, dotProduct_mulVec, vecMul_transpose,
        dotProduct_comm]
    have hABK : x ⬝ᵥ ((Aᵀ - (B * K)ᵀ) *ᵥ (P *ᵥ x)) =
        x ⬝ᵥ (P *ᵥ (A *ᵥ x)) - x ⬝ᵥ (P *ᵥ (B *ᵥ (K *ᵥ x))) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]
      have ha1 : x ⬝ᵥ (Aᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) := by
        rw [dotProduct_mulVec, vecMul_transpose, isSymm_dotProduct_mulVec_comm hP]
      have ha2 : x ⬝ᵥ ((B * K)ᵀ *ᵥ (P *ᵥ x)) = x ⬝ᵥ (P *ᵥ (B *ᵥ (K *ᵥ x))) := by
        rw [dotProduct_mulVec, vecMul_transpose, isSymm_dotProduct_mulVec_comm hP,
          ← Matrix.mulVec_mulVec]
      rw [ha1, ha2]
    have hCDK (k : ι) : x ⬝ᵥ (((C k)ᵀ - (D k * K)ᵀ) *ᵥ (P *ᵥ (C k *ᵥ x - D k *ᵥ (K *ᵥ x)))) =
        (C k *ᵥ x - D k *ᵥ (K *ᵥ x)) ⬝ᵥ (P *ᵥ (C k *ᵥ x - D k *ᵥ (K *ᵥ x))) := by
      have h1 : x ⬝ᵥ ((C k)ᵀ *ᵥ (P *ᵥ (C k *ᵥ x - D k *ᵥ (K *ᵥ x)))) =
          (C k *ᵥ x) ⬝ᵥ (P *ᵥ (C k *ᵥ x - D k *ᵥ (K *ᵥ x))) := by
        rw [dotProduct_mulVec, vecMul_transpose]
      have h2 : x ⬝ᵥ ((D k * K)ᵀ *ᵥ (P *ᵥ (C k *ᵥ x - D k *ᵥ (K *ᵥ x)))) =
          (D k *ᵥ (K *ᵥ x)) ⬝ᵥ (P *ᵥ (C k *ᵥ x - D k *ᵥ (K *ᵥ x))) := by
        rw [dotProduct_mulVec, vecMul_transpose, Matrix.mulVec_mulVec]
      rw [Matrix.sub_mulVec, dotProduct_sub, h1, h2, ← sub_dotProduct]
    simp only [Matrix.transpose_sub] at hABK hCDK ⊢
    have hsub_add (k : ι) :
        C k *ᵥ x + -(D k *ᵥ (K *ᵥ x)) = C k *ᵥ x - D k *ᵥ (K *ᵥ x) := (sub_eq_add_neg _ _).symm
    have hsub_A : A *ᵥ x + -(B *ᵥ (K *ᵥ x)) = A *ᵥ x - B *ᵥ (K *ᵥ x) := (sub_eq_add_neg _ _).symm
    simp_rw [hsub_add, hsub_A, hKTRK, hKM, hABK, hCDK, mulVec_sub, dotProduct_sub, sub_dotProduct]
    have hCDc (k : ι) :
        (C k *ᵥ x) ⬝ᵥ (P *ᵥ (D k *ᵥ (K *ᵥ x))) = (D k *ᵥ (K *ᵥ x)) ⬝ᵥ (P *ᵥ (C k *ᵥ x)) :=
      isSymm_dotProduct_mulVec_comm hP _ _
    simp_rw [hCDc]; ring
  have hrhs_v : -(K *ᵥ x) + Kstar *ᵥ x = -((K - Kstar) *ᵥ x) := by
    rw [sub_mulVec]; abel
  rw [sub_mulVec, dotProduct_sub, hlhs, hvec, hrhs_v, mulVec_neg, neg_dotProduct, dotProduct_neg,
    neg_neg, add_sub_cancel_left]
  dsimp only [Kstar, H]
  conv_rhs =>
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      ← Matrix.mulVec_mulVec]

/-- Joseph representation of `stochRiccatiRHS` at the optimal gain $K(P)$:
$\Phi(P) = \Phi_{\mathrm{cl}}(K(P), P)$. -/
theorem stochRiccatiRHS_eq_closedLoopRHS {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q]
    [Fintype ι] (A : Matrix n n ℝ) (B : Matrix n q ℝ) (C : ι → Matrix n n ℝ)
    (D : ι → Matrix n q ℝ) {Q : Matrix n n ℝ} {R : Matrix q q ℝ} (hQ : Q.IsSymm)
    (hR : R.IsSymm) (M : Matrix n q ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm)
    (hH : IsUnit (stochRiccatiHessian R D P)) :
    stochRiccatiRHS A B C D Q R M P =
      stochRiccatiClosedLoopRHS A B C D Q R M (stochRiccatiGain B C D M R P) P := by
  have hd := stochRiccatiClosedLoopRHS_sub_stochRiccatiRHS A B C D hQ hR M hP hH
    (stochRiccatiGain B C D M R P)
  rw [sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at hd
  exact hd.symm

end AlgebraIdentities

end StochasticRiccatiAlgebra

/-! ### 2. Stochastic Riccati Solution Predicate and Time-Reversal Equivalence -/

section RiccatiSolutions

private lemma continuousOn_matMul {α r s t : Type*} [TopologicalSpace α]
    [Finite r] [Fintype s] [Finite t] {u : Set α}
    {X : α → Matrix r s ℝ} {Y : α → Matrix s t ℝ}
    (hX : ContinuousOn X u) (hY : ContinuousOn Y u) :
    ContinuousOn (fun a ↦ X a * Y a) u := by
  let _ := Fintype.ofFinite r
  let _ := Fintype.ofFinite t
  exact (continuous_fst.matrix_mul continuous_snd).comp_continuousOn (hX.prodMk hY)

private lemma continuousOn_sum_univ {α β ι : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β] [Fintype ι]
    {f : ι → α → β} {s : Set α} (hf : ∀ k, ContinuousOn (f k) s) :
    ContinuousOn (fun t ↦ ∑ k : ι, f k t) s := by
  classical
  have hfin : ∀ T : Finset ι, ContinuousOn (fun t ↦ ∑ k ∈ T, f k t) s := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | @insert a T ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hf a).add ih
  exact hfin Finset.univ

variable {n q ι : Type*} [Fintype n] [Fintype q] [DecidableEq q] [Fintype ι]

/-- Solution predicate for the backward stochastic Riccati differential equation on `[a, b]`:
`P` is continuous on `[a, b]`, each entry of $\Phi(s, P(s))$ is integrable on `[a, b]`, and
$$P(t)_{ij} = F_{ij} + \int_t^b \Phi\bigl(s, P(s)\bigr)_{ij}\,ds
  \qquad \forall t \in [a, b],\; \forall i, j \in n.$$ -/
def IsStochRiccatiSolOn (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n q ℝ)
    (C : ι → ℝ → Matrix n n ℝ) (D : ι → ℝ → Matrix n q ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix q q ℝ) (M : ℝ → Matrix n q ℝ)
    (F : Matrix n n ℝ) (a b : ℝ) (P : ℝ → Matrix n n ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn P (Set.Icc a b) ∧
    (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
      (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.Icc a b)) ∧
    ∀ t ∈ Set.Icc a b, ∀ i j : n,
      P t i j = F i j + ∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j

/-- Definitional unfolding of `ProbabilityTheory.IsStochRiccatiSolOn`. -/
theorem isStochRiccatiSolOn_def (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n q ℝ)
    (C : ι → ℝ → Matrix n n ℝ) (D : ι → ℝ → Matrix n q ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix q q ℝ) (M : ℝ → Matrix n q ℝ)
    (F : Matrix n n ℝ) (a b : ℝ) (P : ℝ → Matrix n n ℝ) :
    IsStochRiccatiSolOn A B C D Q R M F a b P ↔
      a ≤ b ∧ ContinuousOn P (Set.Icc a b) ∧
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.Icc a b)) ∧
      ∀ t ∈ Set.Icc a b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
          (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j := Iff.rfl

/-- Characterization equivalence for `ProbabilityTheory.IsStochRiccatiSolOn`. -/
@[simp, grind =]
theorem isStochRiccatiSolOn_iff (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n q ℝ)
    (C : ι → ℝ → Matrix n n ℝ) (D : ι → ℝ → Matrix n q ℝ)
    (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix q q ℝ) (M : ℝ → Matrix n q ℝ)
    (F : Matrix n n ℝ) (a b : ℝ) (P : ℝ → Matrix n n ℝ) :
    IsStochRiccatiSolOn A B C D Q R M F a b P ↔
      a ≤ b ∧ ContinuousOn P (Set.Icc a b) ∧
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.Icc a b)) ∧
      ∀ t ∈ Set.Icc a b, ∀ i j : n,
        P t i j = F i j + ∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
          (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j := Iff.rfl

theorem IsStochRiccatiSolOn.terminal {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ}
    {C : ι → ℝ → Matrix n n ℝ} {D : ι → ℝ → Matrix n q ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ} {M : ℝ → Matrix n q ℝ}
    {F : Matrix n n ℝ} {a b : ℝ} {P : ℝ → Matrix n n ℝ}
    (h : IsStochRiccatiSolOn A B C D Q R M F a b P) : P b = F := by
  ext i j
  simpa only [intervalIntegral.integral_same, add_zero] using h.2.2.2 b ⟨h.1, le_rfl⟩ i j

theorem IsStochRiccatiSolOn.absolutelyContinuousOnInterval {A : ℝ → Matrix n n ℝ}
    {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ} {D : ι → ℝ → Matrix n q ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ} {M : ℝ → Matrix n q ℝ}
    {F : Matrix n n ℝ} {a b : ℝ} {P : ℝ → Matrix n n ℝ}
    (h : IsStochRiccatiSolOn A B C D Q R M F a b P) (i j : n) :
    AbsolutelyContinuousOnInterval (fun t ↦ P t i j) a b := by
  refine ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    h.1 (h.2.2.1 i j).neg).mpr fun t ht ↦ ?_).1
  have hPb : P b i j = F i j := congrFun (congrFun h.terminal i) j
  have hneg : (∫ s in t..b,
      (-fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (P s) i j) s) =
      -∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (P s) i j :=
    intervalIntegral.integral_neg
  rw [hPb, hneg, sub_neg_eq_add]
  exact h.2.2.2 t ht i j

theorem IsStochRiccatiSolOn.ae_hasDerivAt {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ}
    {C : ι → ℝ → Matrix n n ℝ} {D : ι → ℝ → Matrix n q ℝ}
    {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ} {M : ℝ → Matrix n q ℝ}
    {F : Matrix n n ℝ} {a b : ℝ} {P : ℝ → Matrix n n ℝ}
    (h : IsStochRiccatiSolOn A B C D Q R M F a b P) (i j : n) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      HasDerivAt (fun u ↦ P u i j)
        (-stochRiccatiRHS (A t) (B t) (fun k ↦ C k t) (fun k ↦ D k t)
          (Q t) (R t) (M t) (P t) i j) t :=
  ((absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
    h.1 (h.2.2.1 i j).neg).mpr fun t ht ↦ by
      have hPb : P b i j = F i j := congrFun (congrFun h.terminal i) j
      have hneg : (∫ s in t..b,
          (-fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
            (Q s) (R s) (M s) (P s) i j) s) =
          -∫ s in t..b, stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
            (Q s) (R s) (M s) (P s) i j :=
        intervalIntegral.integral_neg
      rw [hPb, hneg, sub_neg_eq_add]
      exact h.2.2.2 t ht i j).2

private lemma continuousOn_stochRiccatiRHS_comp
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {P : ℝ → Matrix n n ℝ} {a b : ℝ}
    (hA : ContinuousOn A (Set.Icc a b)) (hB : ContinuousOn B (Set.Icc a b))
    (hC : ∀ k, ContinuousOn (C k) (Set.Icc a b)) (hD : ∀ k, ContinuousOn (D k) (Set.Icc a b))
    (hQ : ContinuousOn Q (Set.Icc a b)) (hR : ContinuousOn R (Set.Icc a b))
    (hM : ContinuousOn M (Set.Icc a b)) (hP : ContinuousOn P (Set.Icc a b))
    (hunit : ∀ t ∈ Set.Icc a b, IsUnit (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t))) :
    ContinuousOn (fun t ↦ stochRiccatiRHS (A t) (B t) (fun k ↦ C k t) (fun k ↦ D k t)
      (Q t) (R t) (M t) (P t)) (Set.Icc a b) := by
  have hH_cont : ContinuousOn (fun t ↦ stochRiccatiHessian (R t) (fun k ↦ D k t) (P t))
      (Set.Icc a b) :=
    hR.add (continuousOn_sum_univ fun k ↦
      continuousOn_matMul (continuousOn_matMul
        ((Continuous.matrix_transpose continuous_id).comp_continuousOn (hD k)) hP) (hD k))
  have hHinv_cont : ContinuousOn (fun t ↦ (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t))⁻¹)
      (Set.Icc a b) := by
    have hinv_eq : (fun t ↦ (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t))⁻¹) =
        fun t ↦ (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)).det⁻¹ •
          (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)).adjugate := by
      ext t i j; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [hinv_eq]
    have hdet_inv : ContinuousOn
        (fun t ↦ (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)).det⁻¹) (Set.Icc a b) := by
      intro t ht
      have hdet_ne : (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)).det ≠ 0 :=
        ((Matrix.isUnit_iff_isUnit_det _).mp (hunit t ht)).ne_zero
      have hdet_cont : Continuous (fun X : Matrix q q ℝ ↦ X.det) := continuous_id.matrix_det
      exact (hdet_cont.continuousAt.comp_continuousWithinAt (hH_cont t ht)).inv₀ hdet_ne
    exact hdet_inv.smul ((Continuous.matrix_adjugate continuous_id).comp_continuousOn hH_cont)
  have hL_cont : ContinuousOn (fun t ↦ stochRiccatiCrossLeft (B t) (fun k ↦ C k t)
      (fun k ↦ D k t) (M t) (P t)) (Set.Icc a b) :=
    ((continuousOn_matMul hP hB).add (continuousOn_sum_univ fun k ↦
      continuousOn_matMul (continuousOn_matMul
        ((Continuous.matrix_transpose continuous_id).comp_continuousOn (hC k)) hP) (hD k))).add hM
  have hG_cont : ContinuousOn (fun t ↦ stochRiccatiCross (B t) (fun k ↦ C k t)
      (fun k ↦ D k t) (M t) (P t)) (Set.Icc a b) :=
    ((continuousOn_matMul
        ((Continuous.matrix_transpose continuous_id).comp_continuousOn hB) hP).add
      (continuousOn_sum_univ fun k ↦ continuousOn_matMul (continuousOn_matMul
        ((Continuous.matrix_transpose continuous_id).comp_continuousOn (hD k)) hP) (hC k))).add
      ((Continuous.matrix_transpose continuous_id).comp_continuousOn hM)
  have hlin_cont : ContinuousOn (fun t ↦ Q t + (A t)ᵀ * P t + P t * A t +
      ∑ k : ι, (C k t)ᵀ * P t * C k t) (Set.Icc a b) :=
    ((hQ.add (continuousOn_matMul
        ((Continuous.matrix_transpose continuous_id).comp_continuousOn hA) hP)).add
      (continuousOn_matMul hP hA)).add (continuousOn_sum_univ fun k ↦
        continuousOn_matMul (continuousOn_matMul
          ((Continuous.matrix_transpose continuous_id).comp_continuousOn (hC k)) hP) (hC k))
  exact hlin_cont.sub (continuousOn_matMul (continuousOn_matMul hL_cont hHinv_cont) hG_cont)

/-- When the coefficients are continuous on `[a, b]` and the control Hessian is pointwise
invertible, every `IsStochRiccatiSolOn` is a classical $C^1$ solution on `[a, b]`. -/
theorem IsStochRiccatiSolOn.hasDerivWithinAt_of_continuousOn
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b : ℝ} {P : ℝ → Matrix n n ℝ}
    (hsol : IsStochRiccatiSolOn A B C D Q R M F a b P)
    (hA : ContinuousOn A (Set.Icc a b)) (hB : ContinuousOn B (Set.Icc a b))
    (hC : ∀ k, ContinuousOn (C k) (Set.Icc a b)) (hD : ∀ k, ContinuousOn (D k) (Set.Icc a b))
    (hQ : ContinuousOn Q (Set.Icc a b)) (hR : ContinuousOn R (Set.Icc a b))
    (hM : ContinuousOn M (Set.Icc a b))
    (hunit : ∀ t ∈ Set.Icc a b, IsUnit (stochRiccatiHessian (R t) (fun k ↦ D k t) (P t))) :
    ∀ t ∈ Set.Icc a b, ∀ i j : n,
      HasDerivWithinAt (fun u ↦ P u i j)
        (-stochRiccatiRHS (A t) (B t) (fun k ↦ C k t) (fun k ↦ D k t)
          (Q t) (R t) (M t) (P t) i j) (Set.Icc a b) t := by
  have hrhs_cont := continuousOn_stochRiccatiRHS_comp hA hB hC hD hQ hR hM hsol.2.1 hunit
  intro t ht i j
  let g : ℝ → ℝ := fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
    (Q s) (R s) (M s) (P s) i j
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hrhs_cont)
  let g_ext : ℝ → ℝ := (Set.Icc a b).indicator g
  have hg_ext_meas : Measurable g_ext := by
    classical
    refine measurable_of_isClosed fun U hU ↦ ?_
    have h1 : IsClosed (Set.Icc a b ∩ g ⁻¹' U) :=
      hg_cont.preimage_isClosed_of_isClosed isClosed_Icc hU
    have heq : g_ext ⁻¹' U =
        (Set.Icc a b ∩ g ⁻¹' U) ∪ (if (0 : ℝ) ∈ U then (Set.Icc a b)ᶜ else ∅) := by
      ext x; by_cases hx : x ∈ Set.Icc a b <;> by_cases h0 : (0 : ℝ) ∈ U <;> simp [g_ext, hx, h0]
    rw [heq]
    exact h1.measurableSet.union (by split_ifs <;> simp [measurableSet_Icc])
  have hg_ext_eq : Set.EqOn g g_ext (Set.Icc a b) := fun u hu ↦ by
    simp [g_ext, hu]
  have hg_ext_cont : ContinuousWithinAt g_ext (Set.Icc a b) t :=
    (hg_cont t ht).congr (fun u hu ↦ (hg_ext_eq hu).symm) (hg_ext_eq ht).symm
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hsol.1
  have hg_ext_int : IntervalIntegrable g_ext volume a b :=
    (hg_cont.congr fun u hu ↦ (hg_ext_eq hu).symm).intervalIntegrable_of_Icc hsol.1
  have hderiv : HasDerivWithinAt (fun u ↦ F i j + ∫ s in u..b, g s) (-g t) (Set.Icc a b) t := by
    have hsplit (u : ℝ) (hu : u ∈ Set.Icc a b) :
        F i j + ∫ s in u..b, g s = (F i j + ∫ s in a..b, g s) - ∫ s in a..u, g_ext s := by
      have hcongr : ∫ s in a..u, g s = ∫ s in a..u, g_ext s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hu.1] at hs
          exact hg_ext_eq ⟨hs.1, hs.2.trans hu.2⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals (a := a) (b := u) (c := b)
        (hg_int.mono_set (by rw [Set.uIcc_of_le hsol.1, Set.uIcc_of_le hu.1]
                             exact Set.Icc_subset_Icc_right hu.2))
        (hg_int.mono_set (by rw [Set.uIcc_of_le hsol.1, Set.uIcc_of_le hu.2]
                             exact Set.Icc_subset_Icc_left hu.1))
      rw [← hcongr]; linarith
    have hprim : HasDerivWithinAt (fun u ↦ (F i j + ∫ s in a..b, g s) - ∫ s in a..u, g_ext s)
        (-g_ext t) (Set.Icc a b) t := by
      refine HasDerivWithinAt.const_sub _ ?_
      have : Fact (t ∈ Set.Icc a b) := ⟨ht⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        (hg_ext_int.mono_set (by rw [Set.uIcc_of_le hsol.1, Set.uIcc_of_le ht.1]
                                 exact Set.Icc_subset_Icc_right ht.2))
        hg_ext_meas.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter
        hg_ext_cont
    rw [← hg_ext_eq ht] at hprim
    exact hprim.congr (fun u hu ↦ hsplit u hu) (hsplit t ht)
  exact hderiv.congr (fun u hu ↦ hsol.2.2.2 u hu i j) (hsol.2.2.2 t ht i j)

/-- Converse: any classical $C^1$ solution on `[a, b]` with terminal value `P b = F` and
integrable right-hand side satisfies `IsStochRiccatiSolOn`. -/
theorem isStochRiccatiSolOn_of_hasDerivWithinAt
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b : ℝ} {P : ℝ → Matrix n n ℝ}
    (hab : a ≤ b) (hPb : P b = F)
    (hderiv : ∀ t ∈ Set.Icc a b, ∀ i j : n,
      HasDerivWithinAt (fun u ↦ P u i j)
        (-stochRiccatiRHS (A t) (B t) (fun k ↦ C k t) (fun k ↦ D k t)
          (Q t) (R t) (M t) (P t) i j) (Set.Icc a b) t)
    (hrhs_int : ∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
      (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.Icc a b)) :
    IsStochRiccatiSolOn A B C D Q R M F a b P := by
  have hP_cont : ContinuousOn P (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      fun t ht ↦ (hderiv t ht i j).continuousWithinAt
  refine ⟨hab, hP_cont, hrhs_int, fun t ht i j ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
    (Q s) (R s) (M s) (P s) i j
  have hint_tb : IntervalIntegrable (fun s ↦ -g s) volume t b :=
    (_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      ((hrhs_int i j).neg.mono_set (Set.Icc_subset_Icc ht.1 le_rfl))
  have hPij_cont : ContinuousOn (fun u ↦ P u i j) (Set.Icc t b) :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn
      (hP_cont.mono (Set.Icc_subset_Icc ht.1 le_rfl)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.2 hPij_cont
    (fun s hs ↦ ((hderiv s ⟨ht.1.trans hs.1.le, hs.2.le⟩ i j).hasDerivAt
      (Icc_mem_nhds (ht.1.trans_lt hs.1) (hs.2.trans_le le_rfl))).hasDerivWithinAt)
    hint_tb
  have hFij : P b i j = F i j := congrFun (congrFun hPb i) j
  rw [intervalIntegral.integral_neg] at hftc
  linarith

/-- Time-reversal reparametrization on `[a, b]`: `stochRiccatiRev a b P s = P (a + b - s)`. -/
def stochRiccatiRev {α : Type*} (a b : ℝ) (P : ℝ → α) (s : ℝ) : α := P (a + b - s)

/-- Unfolding identity for `ProbabilityTheory.stochRiccatiRev`. -/
@[simp, grind =]
theorem stochRiccatiRev_apply {α : Type*} (a b : ℝ) (P : ℝ → α) (s : ℝ) :
    stochRiccatiRev a b P s = P (a + b - s) := rfl

/-- Backward-to-forward equivalence for `IsStochRiccatiSolOn` under `s ↦ a + b - s`. -/
theorem isStochRiccatiSolOn_iff_reverse
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n q ℝ) (C : ι → ℝ → Matrix n n ℝ)
    (D : ι → ℝ → Matrix n q ℝ) (Q : ℝ → Matrix n n ℝ) (R : ℝ → Matrix q q ℝ)
    (M : ℝ → Matrix n q ℝ) (F : Matrix n n ℝ) (a b : ℝ) (P : ℝ → Matrix n n ℝ) :
    IsStochRiccatiSolOn A B C D Q R M F a b P ↔
      a ≤ b ∧ ContinuousOn (stochRiccatiRev a b P) (Set.Icc a b) ∧
        (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A (a + b - s)) (B (a + b - s))
          (fun k ↦ C k (a + b - s)) (fun k ↦ D k (a + b - s)) (Q (a + b - s)) (R (a + b - s))
          (M (a + b - s)) (stochRiccatiRev a b P s) i j) (Set.Icc a b)) ∧
        ∀ t ∈ Set.Icc a b, ∀ i j : n,
          stochRiccatiRev a b P t i j = F i j + ∫ s in a..t,
            stochRiccatiRHS (A (a + b - s)) (B (a + b - s)) (fun k ↦ C k (a + b - s))
              (fun k ↦ D k (a + b - s)) (Q (a + b - s)) (R (a + b - s)) (M (a + b - s))
              (stochRiccatiRev a b P s) i j := by
  have hpre : (fun s ↦ a + b - s) ⁻¹' Set.Icc a b = Set.Icc a b := by
    ext u; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcont_rev : ContinuousOn P (Set.Icc a b) ↔
      ContinuousOn (stochRiccatiRev a b P) (Set.Icc a b) := by
    have hm : ContinuousOn (fun s : ℝ ↦ a + b - s) (Set.Icc a b) :=
      (continuous_const.sub continuous_id).continuousOn
    refine ⟨fun hP ↦ hP.comp hm fun s hs ↦ ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩,
      fun hR ↦ ?_⟩
    rw [show P = fun u ↦ stochRiccatiRev a b P (a + b - u) from by ext u i j; simp]
    exact hR.comp hm fun s hs ↦ ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩
  have hint_rev :
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P s) i j) (Set.Icc a b)) ↔
      (∀ i j : n, IntegrableOn (fun s ↦ stochRiccatiRHS (A (a + b - s)) (B (a + b - s))
        (fun k ↦ C k (a + b - s)) (fun k ↦ D k (a + b - s)) (Q (a + b - s)) (R (a + b - s))
        (M (a + b - s)) (stochRiccatiRev a b P s) i j) (Set.Icc a b)) := by
    have hmp := volume.measurePreserving_sub_left (a + b)
    have hme := (Homeomorph.subLeft (a + b)).measurableEmbedding
    constructor <;> intro h i j
    · simpa only [stochRiccatiRev_apply, hpre, Function.comp_def] using
        (hmp.integrableOn_comp_preimage hme).mpr (h i j)
    · simpa only [stochRiccatiRev_apply, hpre, Function.comp_def, sub_sub_cancel] using
        (hmp.integrableOn_comp_preimage hme).mpr (h i j)
  constructor
  · rintro ⟨hab, hP_cont, hP_int, hP_eq⟩
    refine ⟨hab, hcont_rev.mp hP_cont, hint_rev.mp hP_int, fun t ht i j ↦ ?_⟩
    have hmem : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ stochRiccatiRHS (A u) (B u)
      (fun k ↦ C k u) (fun k ↦ D k u) (Q u) (R u) (M u) (P u) i j) (a + b) (a := a) (b := t)
    rw [show a + b - a = b by ring] at hcomp
    simp only [stochRiccatiRev_apply]
    rw [hcomp, hP_eq (a + b - t) hmem i j]
  · rintro ⟨hab, hR_cont, hR_int, hR_eq⟩
    refine ⟨hab, hcont_rev.mpr hR_cont, hint_rev.mpr hR_int, fun t ht i j ↦ ?_⟩
    have hmem : a + b - t ∈ Set.Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ stochRiccatiRHS (A u) (B u)
      (fun k ↦ C k u) (fun k ↦ D k u) (Q u) (R u) (M u) (P u) i j) (a + b) (a := a)
      (b := a + b - t)
    have ht_eq : a + b - (a + b - t) = t := by ring
    rw [show a + b - a = b by ring, ht_eq] at hcomp
    have hrew := hR_eq (a + b - t) hmem i j
    simp only [stochRiccatiRev_apply, ht_eq] at hrew
    rw [← hcomp]; exact hrew

end RiccatiSolutions

/-! ### 3. Elementary Matrix Loewner and Resolvent Bounds -/

section MatrixBounds

open scoped Matrix.Norms.Operator

/-- If `0 < δ` and `δ • 1 ≤ H`, then `H` is positive definite. -/
theorem posDef_of_smul_one_le {q : Type*} [Finite q] [DecidableEq q]
    {H : Matrix q q ℝ} {δ : ℝ} (hδ : 0 < δ) (hle : δ • (1 : Matrix q q ℝ) ≤ H) :
    H.PosDef := by
  let _ : Fintype q := Fintype.ofFinite q
  have hsub : (H - δ • (1 : Matrix q q ℝ)).PosSemidef := Matrix.le_iff.mp hle
  have hH_symm : H.IsSymm := by
    have hs := hsub.isHermitian
    simpa using (isHermitian_iff_isSymm.mp hs).add (Matrix.isSymm_one.smul δ)
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hH_symm) fun x hx ↦ ?_
  have h0 := hsub.dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at h0
  have hxx : 0 < x ⬝ᵥ x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  exact (mul_pos hδ hxx).trans_le h0

/-- Entrywise bound on `H⁻¹` from a uniform lower Loewner bound `δ • 1 ≤ H` (`0 < δ`). -/
theorem abs_entry_inv_le_of_smul_one_le {q : Type*} [Fintype q] [DecidableEq q]
    {H : Matrix q q ℝ} {δ : ℝ} (hδ : 0 < δ) (hle : δ • (1 : Matrix q q ℝ) ≤ H)
    (i j : q) : |H⁻¹ i j| ≤ δ⁻¹ := by
  have hH_pd := posDef_of_smul_one_le hδ hle
  have hdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH_pd.isUnit
  let y : q → ℝ := Pi.single j 1
  let x : q → ℝ := H⁻¹ *ᵥ y
  have hx_eq : x i = H⁻¹ i j := by
    simp [x, y]
  have hHx : H *ᵥ x = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet, Matrix.one_mulVec]
  have hsub : δ * (x ⬝ᵥ x) ≤ x ⬝ᵥ y := by
    have h0 := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg x
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at h0
    rwa [← hHx]
  have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
    simpa only [dotProduct, sq] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset q) x y
  have hyy : y ⬝ᵥ y = 1 := by simp [y, dotProduct, Pi.single_apply]
  rw [hyy, mul_one] at hcs
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
  have hxx_le : x ⬝ᵥ x ≤ δ⁻¹ ^ 2 := by
    by_cases h0 : x ⬝ᵥ x = 0
    · rw [h0]; exact sq_nonneg _
    · have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne hxx_nn (Ne.symm h0)
      have hsq : (δ * (x ⬝ᵥ x)) ^ 2 ≤ x ⬝ᵥ x := (pow_le_pow_left₀ (by positivity) hsub 2).trans hcs
      have h2 : δ ^ 2 * (x ⬝ᵥ x) ≤ 1 := by
        nlinarith [sq_nonneg (x ⬝ᵥ x)]
      calc x ⬝ᵥ x = δ⁻¹ ^ 2 * (δ ^ 2 * (x ⬝ᵥ x)) := by field_simp
        _ ≤ δ⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = δ⁻¹ ^ 2 := mul_one _
  have hxi_sq : (H⁻¹ i j) ^ 2 ≤ δ⁻¹ ^ 2 := by
    rw [← hx_eq]
    have hle_sum : x i ^ 2 ≤ ∑ k : q, x k * x k := by
      simpa only [sq] using
        Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (x k)) (Finset.mem_univ i)
    exact hle_sum.trans hxx_le
  exact abs_le.mpr (abs_le_of_sq_le_sq' hxi_sq (inv_nonneg.mpr hδ.le))

/-- `L∞` operator norm bound on `H⁻¹` from `δ • 1 ≤ H` (`0 < δ`). -/
theorem linfty_opNorm_inv_le_of_smul_one_le {q : Type*} [Fintype q] [DecidableEq q]
    {H : Matrix q q ℝ} {δ : ℝ} (hδ : 0 < δ) (hle : δ • (1 : Matrix q q ℝ) ≤ H) :
    ‖H⁻¹‖ ≤ (Fintype.card q : ℝ) * δ⁻¹ := by
  have hb : 0 ≤ (Fintype.card q : ℝ) * δ⁻¹ := by positivity
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : q) : ∑ j : q, ‖H⁻¹ i j‖ ≤ (Fintype.card q : ℝ) * δ⁻¹ :=
    calc ∑ j : q, ‖H⁻¹ i j‖
        ≤ ∑ _j : q, δ⁻¹ := Finset.sum_le_sum fun j _ ↦ by
            simpa only [Real.norm_eq_abs] using abs_entry_inv_le_of_smul_one_le hδ hle i j
      _ = (Fintype.card q : ℝ) * δ⁻¹ := by simp
  have hnn : (Finset.univ.sup fun i : q ↦ ∑ j : q, ‖H⁻¹ i j‖₊) ≤
      Real.toNNReal ((Fintype.card q : ℝ) * δ⁻¹) :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb]
      push_cast
      exact hrow i
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal _ hb)

/-- Matrix resolvent identity for invertible square matrices:
`H₁⁻¹ - H₂⁻¹ = H₁⁻¹ * (H₂ - H₁) * H₂⁻¹`. -/
theorem matrix_inv_sub_inv {q : Type*} [Fintype q] [DecidableEq q] {H₁ H₂ : Matrix q q ℝ}
    (h₁ : IsUnit H₁) (h₂ : IsUnit H₂) :
    H₁⁻¹ - H₂⁻¹ = H₁⁻¹ * (H₂ - H₁) * H₂⁻¹ := by
  have hd₁ : IsUnit H₁.det := (Matrix.isUnit_iff_isUnit_det H₁).mp h₁
  have hd₂ : IsUnit H₂.det := (Matrix.isUnit_iff_isUnit_det H₂).mp h₂
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc H₁⁻¹ H₂ H₂⁻¹,
    Matrix.mul_nonsing_inv H₂ hd₂, Matrix.mul_one, Matrix.nonsing_inv_mul H₁ hd₁, Matrix.one_mul]

end MatrixBounds
/-! ### 4. Local Lipschitz Bound, Carathéodory Uniqueness, and Symmetry -/

section UniquenessAndSymmetry

open scoped Matrix.Norms.Operator

private lemma continuousOn_linfty_opNorm {α r s : Type*} [TopologicalSpace α]
    [Fintype r] [Fintype s] {u : Set α} {M : α → Matrix r s ℝ}
    (hM : ContinuousOn M u) : ContinuousOn (fun t ↦ ‖M t‖) u := by
  classical
  have hrow (i : r) : ContinuousOn (fun t ↦ ∑ j : s, ‖M t i j‖₊) u :=
    Finset.univ.induction_on (by simp only [Finset.sum_empty]; exact continuousOn_const)
      fun a T ha ih ↦ by
        simp only [Finset.sum_insert ha]
        exact ((continuous_apply a).comp_continuousOn
          ((continuous_apply i).comp_continuousOn hM)).nnNorm.add ih
  have hsup : ContinuousOn (fun t ↦ Finset.univ.sup fun i : r ↦ ∑ j : s, ‖M t i j‖₊) u :=
    Finset.univ.induction_on (by simp only [Finset.sup_empty]; exact continuousOn_const)
      fun a T _ ih ↦ by simp only [Finset.sup_insert]; exact (hrow a).sup ih
  simp_rw [Matrix.linfty_opNorm_def]
  exact continuous_subtype_val.comp_continuousOn hsup

variable {n q ι : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q] [Fintype ι]

private lemma linfty_opNorm_transpose_rect {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) : ‖Mᵀ‖ ≤ (Fintype.card r : ℝ) * ‖M‖ := by
  have hb : 0 ≤ (Fintype.card r : ℝ) * ‖M‖ := by positivity
  rw [Matrix.linfty_opNorm_def]
  have hrow (i : s) : ∑ j : r, ‖Mᵀ i j‖ ≤ (Fintype.card r : ℝ) * ‖M‖ :=
    (Finset.sum_le_sum fun j _ ↦ by
      simpa only [Matrix.transpose_apply] using Matrix.norm_apply_le_linfty_opNorm M j i).trans_eq
      (by simp)
  have hnn : (Finset.univ.sup fun i : s ↦ ∑ j : r, ‖Mᵀ i j‖₊) ≤
      Real.toNNReal ((Fintype.card r : ℝ) * ‖M‖) :=
    Finset.sup_le fun i _ ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hb]; push_cast; exact hrow i
  exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal _ hb)

private lemma linfty_opNorm_mul₃ {r s t u : Type*} [Fintype r] [Fintype s] [Fintype t] [Fintype u]
    (X : Matrix r s ℝ) (Y : Matrix s t ℝ) (Z : Matrix t u ℝ) :
    ‖X * Y * Z‖ ≤ ‖X‖ * ‖Y‖ * ‖Z‖ :=
  (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _))

/-- Quantitative Lipschitz estimate for `stochRiccatiRHS` on any ball `‖P₁‖, ‖P₂‖ ≤ R_bnd`
under uniform control-Hessian coercivity `δ • 1 ≤ stochRiccatiHessian R D Pᵢ`. -/
theorem norm_stochRiccatiRHS_sub_le
    {A : Matrix n n ℝ} {B : Matrix n q ℝ} {C : ι → Matrix n n ℝ} {D : ι → Matrix n q ℝ}
    {Q : Matrix n n ℝ} {R : Matrix q q ℝ} {M : Matrix n q ℝ}
    {P₁ P₂ : Matrix n n ℝ} {δ R_bnd : ℝ} (hδ : 0 < δ)
    (hH₁ : δ • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian R D P₁)
    (hH₂ : δ • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian R D P₂)
    (hP₁ : ‖P₁‖ ≤ R_bnd) (hP₂ : ‖P₂‖ ≤ R_bnd) :
    let c_n : ℝ := Fintype.card n
    let c_q : ℝ := Fintype.card q
    let K_lin : ℝ := c_n * ‖A‖ + ‖A‖ + ∑ k : ι, c_n * ‖C k‖ * ‖C k‖
    let K_L : ℝ := ‖B‖ + ∑ k : ι, c_n * ‖C k‖ * ‖D k‖
    let K_G : ℝ := c_n * ‖B‖ + ∑ k : ι, c_n * ‖D k‖ * ‖C k‖
    let K_H : ℝ := ∑ k : ι, c_n * ‖D k‖ * ‖D k‖
    let B_L : ℝ := R_bnd * ‖B‖ + (∑ k : ι, c_n * ‖C k‖ * R_bnd * ‖D k‖) + ‖M‖
    let B_G : ℝ := c_n * ‖B‖ * R_bnd + (∑ k : ι, c_n * ‖D k‖ * R_bnd * ‖C k‖) + c_n * ‖M‖
    let C_inv : ℝ := c_q * δ⁻¹
    ‖stochRiccatiRHS A B C D Q R M P₁ - stochRiccatiRHS A B C D Q R M P₂‖ ≤
      (K_lin + K_L * C_inv * B_G + B_L * (C_inv * K_H * C_inv) * B_G + B_L * C_inv * K_G) *
        ‖P₁ - P₂‖ := by
  intro c_n c_q K_lin K_L K_G K_H B_L B_G C_inv
  let H₁ := stochRiccatiHessian R D P₁
  let H₂ := stochRiccatiHessian R D P₂
  let L₁ := stochRiccatiCrossLeft B C D M P₁
  let L₂ := stochRiccatiCrossLeft B C D M P₂
  let G₁ := stochRiccatiCross B C D M P₁
  let G₂ := stochRiccatiCross B C D M P₂
  have hR_nn : 0 ≤ R_bnd := (norm_nonneg P₁).trans hP₁
  have hinv₁ : ‖H₁⁻¹‖ ≤ C_inv := linfty_opNorm_inv_le_of_smul_one_le hδ hH₁
  have hinv₂ : ‖H₂⁻¹‖ ≤ C_inv := linfty_opNorm_inv_le_of_smul_one_le hδ hH₂
  have hu₁ : IsUnit H₁ := (posDef_of_smul_one_le hδ hH₁).isUnit
  have hu₂ : IsUnit H₂ := (posDef_of_smul_one_le hδ hH₂).isUnit
  have hlin_diff :
      ‖Aᵀ * (P₁ - P₂) + (P₁ - P₂) * A + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * C k‖ ≤
        K_lin * ‖P₁ - P₂‖ := by
    have h1 : ‖Aᵀ * (P₁ - P₂)‖ ≤ c_n * ‖A‖ * ‖P₁ - P₂‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (linfty_opNorm_transpose_rect A) (norm_nonneg _))
    have h2 : ‖(P₁ - P₂) * A‖ ≤ ‖A‖ * ‖P₁ - P₂‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans (by rw [mul_comm])
    have h3 (k : ι) : ‖(C k)ᵀ * (P₁ - P₂) * C k‖ ≤ c_n * ‖C k‖ * ‖C k‖ * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ (C k)ᵀ (P₁ - P₂) (C k)).trans (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linfty_opNorm_transpose_rect (C k)) (norm_nonneg _))
        (norm_nonneg _)) (le_of_eq (by ring)))
    calc ‖Aᵀ * (P₁ - P₂) + (P₁ - P₂) * A + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * C k‖
        ≤ (‖Aᵀ * (P₁ - P₂)‖ + ‖(P₁ - P₂) * A‖) + ∑ k : ι, ‖(C k)ᵀ * (P₁ - P₂) * C k‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))
      _ ≤ c_n * ‖A‖ * ‖P₁ - P₂‖ + ‖A‖ * ‖P₁ - P₂‖ + ∑ k : ι, c_n * ‖C k‖ * ‖C k‖ * ‖P₁ - P₂‖ :=
          add_le_add (add_le_add h1 h2) (Finset.sum_le_sum fun k _ ↦ h3 k)
      _ = K_lin * ‖P₁ - P₂‖ := by simp only [K_lin, add_mul, ← Finset.sum_mul]
  have hL_diff : ‖L₁ - L₂‖ ≤ K_L * ‖P₁ - P₂‖ := by
    have heq : L₁ - L₂ = (P₁ - P₂) * B + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * D k := by
      have hsum : (∑ k : ι, (C k)ᵀ * P₁ * D k) - ∑ k : ι, (C k)ᵀ * P₂ * D k =
          ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * D k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
      dsimp only [L₁, L₂, stochRiccatiCrossLeft]
      calc P₁ * B + ∑ k : ι, (C k)ᵀ * P₁ * D k + M - (P₂ * B + ∑ k : ι, (C k)ᵀ * P₂ * D k + M)
          = (P₁ * B - P₂ * B) + ((∑ k : ι, (C k)ᵀ * P₁ * D k) - ∑ k : ι, (C k)ᵀ * P₂ * D k) := by
            abel
        _ = (P₁ - P₂) * B + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * D k := by rw [hsum, Matrix.sub_mul]
    rw [heq]
    have h1 : ‖(P₁ - P₂) * B‖ ≤ ‖B‖ * ‖P₁ - P₂‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans (by rw [mul_comm])
    have h2 (k : ι) : ‖(C k)ᵀ * (P₁ - P₂) * D k‖ ≤ c_n * ‖C k‖ * ‖D k‖ * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ (C k)ᵀ (P₁ - P₂) (D k)).trans (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linfty_opNorm_transpose_rect (C k)) (norm_nonneg _))
        (norm_nonneg _)) (le_of_eq (by ring)))
    calc ‖(P₁ - P₂) * B + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * D k‖
        ≤ ‖(P₁ - P₂) * B‖ + ∑ k : ι, ‖(C k)ᵀ * (P₁ - P₂) * D k‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ‖B‖ * ‖P₁ - P₂‖ + ∑ k : ι, c_n * ‖C k‖ * ‖D k‖ * ‖P₁ - P₂‖ :=
          add_le_add h1 (Finset.sum_le_sum fun k _ ↦ h2 k)
      _ = K_L * ‖P₁ - P₂‖ := by simp only [K_L, add_mul, ← Finset.sum_mul]
  have hG_diff : ‖G₁ - G₂‖ ≤ K_G * ‖P₁ - P₂‖ := by
    have heq : G₁ - G₂ = Bᵀ * (P₁ - P₂) + ∑ k : ι, (D k)ᵀ * (P₁ - P₂) * C k := by
      have hsum : (∑ k : ι, (D k)ᵀ * P₁ * C k) - ∑ k : ι, (D k)ᵀ * P₂ * C k =
          ∑ k : ι, (D k)ᵀ * (P₁ - P₂) * C k := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
      dsimp only [G₁, G₂, stochRiccatiCross]
      calc Bᵀ * P₁ + ∑ k : ι, (D k)ᵀ * P₁ * C k + Mᵀ -
              (Bᵀ * P₂ + ∑ k : ι, (D k)ᵀ * P₂ * C k + Mᵀ)
          = (Bᵀ * P₁ - Bᵀ * P₂) + ((∑ k : ι, (D k)ᵀ * P₁ * C k) - ∑ k : ι, (D k)ᵀ * P₂ * C k) := by
            abel
        _ = Bᵀ * (P₁ - P₂) + ∑ k : ι, (D k)ᵀ * (P₁ - P₂) * C k := by rw [hsum, Matrix.mul_sub]
    rw [heq]
    have h1 : ‖Bᵀ * (P₁ - P₂)‖ ≤ c_n * ‖B‖ * ‖P₁ - P₂‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (linfty_opNorm_transpose_rect B) (norm_nonneg _))
    have h2 (k : ι) : ‖(D k)ᵀ * (P₁ - P₂) * C k‖ ≤ c_n * ‖D k‖ * ‖C k‖ * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ (D k)ᵀ (P₁ - P₂) (C k)).trans (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linfty_opNorm_transpose_rect (D k)) (norm_nonneg _))
        (norm_nonneg _)) (le_of_eq (by ring)))
    calc ‖Bᵀ * (P₁ - P₂) + ∑ k : ι, (D k)ᵀ * (P₁ - P₂) * C k‖
        ≤ ‖Bᵀ * (P₁ - P₂)‖ + ∑ k : ι, ‖(D k)ᵀ * (P₁ - P₂) * C k‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ c_n * ‖B‖ * ‖P₁ - P₂‖ + ∑ k : ι, c_n * ‖D k‖ * ‖C k‖ * ‖P₁ - P₂‖ :=
          add_le_add h1 (Finset.sum_le_sum fun k _ ↦ h2 k)
      _ = K_G * ‖P₁ - P₂‖ := by simp only [K_G, add_mul, ← Finset.sum_mul]
  have hH_diff : ‖H₂ - H₁‖ ≤ K_H * ‖P₁ - P₂‖ := by
    have heq : H₂ - H₁ = ∑ k : ι, (D k)ᵀ * (P₂ - P₁) * D k := by
      simp only [H₁, H₂, stochRiccatiHessian, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
        Matrix.mul_sub, Matrix.sub_mul]
    rw [heq]
    have h2 (k : ι) : ‖(D k)ᵀ * (P₂ - P₁) * D k‖ ≤ c_n * ‖D k‖ * ‖D k‖ * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ (D k)ᵀ (P₂ - P₁) (D k)).trans (le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (linfty_opNorm_transpose_rect (D k)) (norm_nonneg _))
        (norm_nonneg _)) (by rw [norm_sub_rev P₂ P₁]; exact le_of_eq (by ring)))
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ h2 k).trans_eq
      (by simp only [K_H, Finset.sum_mul]))
  have hL₂_bnd : ‖L₂‖ ≤ B_L := by
    have h1 : ‖P₂ * B‖ ≤ R_bnd * ‖B‖ :=
      (Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hP₂ (norm_nonneg _))
    have h2 (k : ι) : ‖(C k)ᵀ * P₂ * D k‖ ≤ c_n * ‖C k‖ * R_bnd * ‖D k‖ :=
      (linfty_opNorm_mul₃ (C k)ᵀ P₂ (D k)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (linfty_opNorm_transpose_rect (C k)) hP₂ (norm_nonneg _) (by positivity))
        (norm_nonneg _))
    calc ‖L₂‖ ≤ (‖P₂ * B‖ + ∑ k : ι, ‖(C k)ᵀ * P₂ * D k‖) + ‖M‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add le_rfl (norm_sum_le _ _))) le_rfl)
      _ ≤ R_bnd * ‖B‖ + (∑ k : ι, c_n * ‖C k‖ * R_bnd * ‖D k‖) + ‖M‖ :=
          add_le_add (add_le_add h1 (Finset.sum_le_sum fun k _ ↦ h2 k)) le_rfl
  have hG₁_bnd : ‖G₁‖ ≤ B_G := by
    have h1 : ‖Bᵀ * P₁‖ ≤ c_n * ‖B‖ * R_bnd :=
      (Matrix.linfty_opNorm_mul _ _).trans
        (mul_le_mul (linfty_opNorm_transpose_rect B) hP₁ (norm_nonneg _) (by positivity))
    have h2 (k : ι) : ‖(D k)ᵀ * P₁ * C k‖ ≤ c_n * ‖D k‖ * R_bnd * ‖C k‖ :=
      (linfty_opNorm_mul₃ (D k)ᵀ P₁ (C k)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (linfty_opNorm_transpose_rect (D k)) hP₁ (norm_nonneg _) (by positivity))
        (norm_nonneg _))
    calc ‖G₁‖ ≤ (‖Bᵀ * P₁‖ + ∑ k : ι, ‖(D k)ᵀ * P₁ * C k‖) + ‖Mᵀ‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add le_rfl (norm_sum_le _ _))) le_rfl)
      _ ≤ c_n * ‖B‖ * R_bnd + (∑ k : ι, c_n * ‖D k‖ * R_bnd * ‖C k‖) + c_n * ‖M‖ :=
          add_le_add (add_le_add h1 (Finset.sum_le_sum fun k _ ↦ h2 k))
            (linfty_opNorm_transpose_rect M)
  have hinv_diff : ‖H₁⁻¹ - H₂⁻¹‖ ≤ C_inv * K_H * C_inv * ‖P₁ - P₂‖ := by
    rw [matrix_inv_sub_inv hu₁ hu₂]
    exact (linfty_opNorm_mul₃ H₁⁻¹ (H₂ - H₁) H₂⁻¹).trans ((mul_le_mul
      (mul_le_mul hinv₁ hH_diff (norm_nonneg _) (by positivity))
      hinv₂ (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hnonlin : ‖L₁ * H₁⁻¹ * G₁ - L₂ * H₂⁻¹ * G₂‖ ≤
      (K_L * C_inv * B_G + B_L * (C_inv * K_H * C_inv) * B_G + B_L * C_inv * K_G) *
        ‖P₁ - P₂‖ := by
    have hsplit : L₁ * H₁⁻¹ * G₁ - L₂ * H₂⁻¹ * G₂ =
        (L₁ - L₂) * H₁⁻¹ * G₁ + L₂ * (H₁⁻¹ - H₂⁻¹) * G₁ + L₂ * H₂⁻¹ * (G₁ - G₂) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    have t1 : ‖(L₁ - L₂) * H₁⁻¹ * G₁‖ ≤ K_L * C_inv * B_G * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ (L₁ - L₂) H₁⁻¹ G₁).trans ((mul_le_mul
        (mul_le_mul hL_diff hinv₁ (norm_nonneg _) (by positivity))
        hG₁_bnd (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have t2 : ‖L₂ * (H₁⁻¹ - H₂⁻¹) * G₁‖ ≤ B_L * (C_inv * K_H * C_inv) * B_G * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ L₂ (H₁⁻¹ - H₂⁻¹) G₁).trans ((mul_le_mul
        (mul_le_mul hL₂_bnd hinv_diff (norm_nonneg _) (by positivity))
        hG₁_bnd (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have t3 : ‖L₂ * H₂⁻¹ * (G₁ - G₂)‖ ≤ B_L * C_inv * K_G * ‖P₁ - P₂‖ :=
      (linfty_opNorm_mul₃ L₂ H₂⁻¹ (G₁ - G₂)).trans ((mul_le_mul
        (mul_le_mul hL₂_bnd hinv₂ (norm_nonneg _) (by positivity))
        hG_diff (norm_nonneg _) (by positivity)).trans_eq (by ring))
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add t1 t2) t3).trans (le_of_eq (by ring)))
  have hRHS_diff : stochRiccatiRHS A B C D Q R M P₁ - stochRiccatiRHS A B C D Q R M P₂ =
      (Aᵀ * (P₁ - P₂) + (P₁ - P₂) * A + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * C k) -
        (L₁ * H₁⁻¹ * G₁ - L₂ * H₂⁻¹ * G₂) := by
    have hsum : (∑ k : ι, (C k)ᵀ * P₁ * C k) - ∑ k : ι, (C k)ᵀ * P₂ * C k =
        ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * C k := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mul_sub, Matrix.sub_mul]
    have hlin : (Q + Aᵀ * P₁ + P₁ * A + ∑ k : ι, (C k)ᵀ * P₁ * C k) -
          (Q + Aᵀ * P₂ + P₂ * A + ∑ k : ι, (C k)ᵀ * P₂ * C k) =
        Aᵀ * (P₁ - P₂) + (P₁ - P₂) * A + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * C k := by
      calc (Q + Aᵀ * P₁ + P₁ * A + ∑ k : ι, (C k)ᵀ * P₁ * C k) -
              (Q + Aᵀ * P₂ + P₂ * A + ∑ k : ι, (C k)ᵀ * P₂ * C k)
          = (Aᵀ * P₁ - Aᵀ * P₂) + (P₁ * A - P₂ * A) +
              ((∑ k : ι, (C k)ᵀ * P₁ * C k) - ∑ k : ι, (C k)ᵀ * P₂ * C k) := by abel
        _ = Aᵀ * (P₁ - P₂) + (P₁ - P₂) * A + ∑ k : ι, (C k)ᵀ * (P₁ - P₂) * C k := by
            rw [hsum, Matrix.mul_sub, Matrix.sub_mul]
    dsimp only [stochRiccatiRHS, L₁, L₂, G₁, G₂, H₁, H₂]
    rw [← hlin]; abel
  rw [hRHS_diff]
  exact (norm_sub_le _ _).trans ((add_le_add hlin_diff hnonlin).trans (le_of_eq (by ring)))

/-- **Carathéodory uniqueness for continuous stochastic Riccati solutions** on `[a, b]`:
any two continuous solutions `P₁, P₂` of `IsStochRiccatiSolOn` with bounded coefficients and
uniformly coercive control Hessians `δ • 1 ≤ stochRiccatiHessian (R t) (D · t) (Pᵢ t)` coincide
on `[a, b]`. -/
theorem eqOn_of_isStochRiccatiSolOn
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b : ℝ}
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    {P₁ P₂ : ℝ → Matrix n n ℝ}
    (hP₁ : IsStochRiccatiSolOn A B C D Q R M F a b P₁)
    (hP₂ : IsStochRiccatiSolOn A B C D Q R M F a b P₂)
    {δ : ℝ} (hδ : 0 < δ)
    (hH₁ : ∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
      stochRiccatiHessian (R t) (fun k ↦ D k t) (P₁ t))
    (hH₂ : ∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
      stochRiccatiHessian (R t) (fun k ↦ D k t) (P₂ t)) :
    Set.EqOn P₁ P₂ (Set.Icc a b) := by
  have hP₁_cont : ContinuousOn P₁ (Set.Icc a b) := hP₁.2.1
  have hP₂_cont : ContinuousOn P₂ (Set.Icc a b) := hP₂.2.1
  obtain ⟨R₁, hR₁⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_linfty_opNorm hP₁_cont)).bddAbove
  obtain ⟨R₂, hR₂⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuousOn_linfty_opNorm hP₂_cont)).bddAbove
  let R_bnd : ℝ := max (max 0 R₁) R₂
  let MA : ℝ := max 0 (sSup ((fun s ↦ ‖A s‖) '' Set.Icc a b))
  let MB : ℝ := max 0 (sSup ((fun s ↦ ‖B s‖) '' Set.Icc a b))
  let MC (k : ι) : ℝ := max 0 (sSup ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
  let MD (k : ι) : ℝ := max 0 (sSup ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
  let MM : ℝ := max 0 (sSup ((fun s ↦ ‖M s‖) '' Set.Icc a b))
  let c_n : ℝ := Fintype.card n
  let c_q : ℝ := Fintype.card q
  let K_lin : ℝ := c_n * MA + MA + ∑ k : ι, c_n * MC k * MC k
  let K_L : ℝ := MB + ∑ k : ι, c_n * MC k * MD k
  let K_G : ℝ := c_n * MB + ∑ k : ι, c_n * MD k * MC k
  let K_H : ℝ := ∑ k : ι, c_n * MD k * MD k
  let B_L : ℝ := R_bnd * MB + (∑ k : ι, c_n * MC k * R_bnd * MD k) + MM
  let B_G : ℝ := c_n * MB * R_bnd + (∑ k : ι, c_n * MD k * R_bnd * MC k) + c_n * MM
  let C_inv : ℝ := c_q * δ⁻¹
  let K_ric : ℝ := K_lin + K_L * C_inv * B_G + B_L * (C_inv * K_H * C_inv) * B_G +
    B_L * C_inv * K_G
  have h1_nn : 0 ≤ MA := le_max_left 0 _
  have h2_nn : 0 ≤ MB := le_max_left 0 _
  have h3_nn (k : ι) : 0 ≤ MC k := le_max_left 0 _
  have h4_nn (k : ι) : 0 ≤ MD k := le_max_left 0 _
  have h5_nn : 0 ≤ MM := le_max_left 0 _
  have h6_nn : 0 ≤ R_bnd := (le_max_left 0 _).trans (le_max_left _ _)
  have hK_nn : 0 ≤ K_ric := by positivity
  have hlip (s : ℝ) (hs : s ∈ Set.Icc a b) :
      ‖stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (P₁ s) -
        stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s)
          (P₂ s)‖ ≤ K_ric * ‖P₁ s - P₂ s‖ := by
    have hA_le : ‖A s‖ ≤ MA := (le_csSup hA_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
    have hB_le : ‖B s‖ ≤ MB := (le_csSup hB_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
    have hC_le (k : ι) : ‖C k s‖ ≤ MC k :=
      (le_csSup (hC_bdd k) ⟨s, hs, rfl⟩).trans (le_max_right _ _)
    have hD_le (k : ι) : ‖D k s‖ ≤ MD k :=
      (le_csSup (hD_bdd k) ⟨s, hs, rfl⟩).trans (le_max_right _ _)
    have hM_le : ‖M s‖ ≤ MM := (le_csSup hM_bdd ⟨s, hs, rfl⟩).trans (le_max_right _ _)
    have hP₁_le : ‖P₁ s‖ ≤ R_bnd :=
      (hR₁ ⟨s, hs, rfl⟩).trans ((le_max_right 0 _).trans (le_max_left _ _))
    have hP₂_le : ‖P₂ s‖ ≤ R_bnd := (hR₂ ⟨s, hs, rfl⟩).trans (le_max_right _ _)
    refine (norm_stochRiccatiRHS_sub_le (A := A s) (B := B s) (C := fun k ↦ C k s)
      (D := fun k ↦ D k s) (Q := Q s) (R := R s) (M := M s) hδ (hH₁ s hs) (hH₂ s hs)
      hP₁_le hP₂_le).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hcn_nn : 0 ≤ c_n := Nat.cast_nonneg _
    have hm2 {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) (hyn : 0 ≤ y) (hun : 0 ≤ u) :
        c_n * x * y ≤ c_n * u * v :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx hcn_nn) hy hyn (mul_nonneg hcn_nn hun)
    have hm3 {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) (hyn : 0 ≤ y) (hun : 0 ≤ u) :
        c_n * x * R_bnd * y ≤ c_n * u * R_bnd * v :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hcn_nn) h6_nn) hy hyn
        (mul_nonneg (mul_nonneg hcn_nn hun) h6_nn)
    have hb_Klin : c_n * ‖A s‖ + ‖A s‖ + ∑ k : ι, c_n * ‖C k s‖ * ‖C k s‖ ≤ K_lin :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hA_le hcn_nn) hA_le)
        (Finset.sum_le_sum fun k _ ↦ hm2 (hC_le k) (hC_le k) (norm_nonneg _) (h3_nn k))
    have hb_KL : ‖B s‖ + ∑ k : ι, c_n * ‖C k s‖ * ‖D k s‖ ≤ K_L :=
      add_le_add hB_le
        (Finset.sum_le_sum fun k _ ↦ hm2 (hC_le k) (hD_le k) (norm_nonneg _) (h3_nn k))
    have hb_KG : c_n * ‖B s‖ + ∑ k : ι, c_n * ‖D k s‖ * ‖C k s‖ ≤ K_G :=
      add_le_add (mul_le_mul_of_nonneg_left hB_le hcn_nn)
        (Finset.sum_le_sum fun k _ ↦ hm2 (hD_le k) (hC_le k) (norm_nonneg _) (h4_nn k))
    have hb_KH : ∑ k : ι, c_n * ‖D k s‖ * ‖D k s‖ ≤ K_H :=
      Finset.sum_le_sum fun k _ ↦ hm2 (hD_le k) (hD_le k) (norm_nonneg _) (h4_nn k)
    have hb_BL : R_bnd * ‖B s‖ + ∑ k : ι, c_n * ‖C k s‖ * R_bnd * ‖D k s‖ + ‖M s‖ ≤ B_L :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hB_le h6_nn)
        (Finset.sum_le_sum fun k _ ↦ hm3 (hC_le k) (hD_le k) (norm_nonneg _) (h3_nn k))) hM_le
    have hb_BG :
        c_n * ‖B s‖ * R_bnd + ∑ k : ι, c_n * ‖D k s‖ * R_bnd * ‖C k s‖ + c_n * ‖M s‖ ≤ B_G :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB_le hcn_nn)
        h6_nn) (Finset.sum_le_sum fun k _ ↦ hm3 (hD_le k) (hC_le k) (norm_nonneg _) (h4_nn k)))
        (mul_le_mul_of_nonneg_left hM_le hcn_nn)
    have hCinv_nn : 0 ≤ C_inv := by positivity
    refine add_le_add (add_le_add (add_le_add hb_Klin
      (mul_le_mul (mul_le_mul_of_nonneg_right hb_KL hCinv_nn) hb_BG
        (by positivity) (by positivity)))
      (mul_le_mul (mul_le_mul hb_BL (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hb_KH hCinv_nn) hCinv_nn) (by positivity) (by positivity))
        hb_BG (by positivity) (by positivity)))
      (mul_le_mul (mul_le_mul_of_nonneg_right hb_BL hCinv_nn) hb_KG (by positivity) (by positivity))
  have hdiff_int (i j : n) :
      IntegrableOn (fun s ↦ stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (Q s) (R s) (M s) (P₁ s) i j - stochRiccatiRHS (A s) (B s) (fun k ↦ C k s)
        (fun k ↦ D k s) (Q s) (R s) (M s) (P₂ s) i j) (Set.Icc a b) :=
    (hP₁.2.2.1 i j).sub (hP₂.2.2.1 i j)
  have hentry_bound (t : ℝ) (ht : t ∈ Set.Icc a b) (i j : n) :
      |P₁ t i j - P₂ t i j| ≤ ∫ s in t..b, K_ric * ‖P₁ s - P₂ s‖ := by
    have hsub_eq : P₁ t i j - P₂ t i j = ∫ s in t..b,
        (stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (P₁ s)
          i j - stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s)
          (P₂ s) i j) := by
      rw [intervalIntegral.integral_sub
        ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((hP₁.2.2.1 i j).mono_set (Set.Icc_subset_Icc ht.1 le_rfl)))
        ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          ((hP₂.2.2.1 i j).mono_set (Set.Icc_subset_Icc ht.1 le_rfl))),
        hP₁.2.2.2 t ht i j, hP₂.2.2.2 t ht i j]; ring
    rw [hsub_eq]
    have h_ii : IntervalIntegrable (fun s ↦ K_ric * ‖P₁ s - P₂ s‖) volume t b :=
      ((continuousOn_const.mul (continuousOn_linfty_opNorm (hP₁_cont.sub hP₂_cont))).mono
        (Set.Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc ht.2
    refine (intervalIntegral.abs_integral_le_integral_abs ht.2).trans
      (intervalIntegral.integral_mono_on ht.2
        ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (IntegrableOn.mono_set (hdiff_int i j).abs (Set.Icc_subset_Icc ht.1 le_rfl)))
        h_ii fun s hs ↦ ?_)
    let r₁ := stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (P₁ s)
    let r₂ := stochRiccatiRHS (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s) (Q s) (R s) (M s) (P₂ s)
    have h1 : |r₁ i j - r₂ i j| ≤ ‖r₁ - r₂‖ := by
      simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
        Matrix.norm_apply_le_linfty_opNorm (r₁ - r₂) i j
    exact h1.trans (hlip s ⟨ht.1.trans hs.1, hs.2⟩)
  have hnorm_bound (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ‖P₁ t - P₂ t‖ ≤ 0 + ∫ s in t..b, (c_n * K_ric) * ‖P₁ s - P₂ s‖ := by
    rw [zero_add]
    have hnn_int : 0 ≤ c_n * ∫ s in t..b, K_ric * ‖P₁ s - P₂ s‖ := mul_nonneg (Nat.cast_nonneg _)
      (intervalIntegral.integral_nonneg ht.2 fun s _ ↦ mul_nonneg hK_nn (norm_nonneg _))
    have hrow (i : n) : ∑ j : n, ‖(P₁ t - P₂ t) i j‖ ≤ c_n * ∫ s in t..b, K_ric * ‖P₁ s - P₂ s‖ :=
      (Finset.sum_le_sum fun j _ ↦ by
        simpa only [Real.norm_eq_abs, Matrix.sub_apply] using hentry_bound t ht i j).trans_eq
        (by simp [c_n])
    have h_op : ‖P₁ t - P₂ t‖ ≤ c_n * ∫ s in t..b, K_ric * ‖P₁ s - P₂ s‖ := by
      rw [Matrix.linfty_opNorm_def]
      exact (NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn_int]; push_cast; exact hrow i)).trans_eq
        (Real.coe_toNNReal _ hnn_int)
    simpa only [← intervalIntegral.integral_const_mul, mul_assoc] using h_op
  have hgron := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right (C := 0)
    (u := fun t ↦ ‖P₁ t - P₂ t‖) (k := fun _ ↦ c_n * K_ric) (a := a) (b := b)
    (continuousOn_linfty_opNorm (hP₁_cont.sub hP₂_cont))
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ mul_nonneg (Nat.cast_nonneg _) hK_nn) hnorm_bound
  exact fun t ht ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [zero_mul] using hgron t ht))

/-- **Symmetry preservation** for continuous stochastic Riccati solutions: if `F`, `Q s`, and
`R s` are symmetric on `[a, b]` and `P` solves `IsStochRiccatiSolOn` with uniformly coercive
control Hessian `δ • 1 ≤ stochRiccatiHessian (R t) (D · t) (P t)`, then `P t` is symmetric for
all `t ∈ [a, b]`. -/
theorem isSymm_of_isStochRiccatiSolOn
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n q ℝ} {C : ι → ℝ → Matrix n n ℝ}
    {D : ι → ℝ → Matrix n q ℝ} {Q : ℝ → Matrix n n ℝ} {R : ℝ → Matrix q q ℝ}
    {M : ℝ → Matrix n q ℝ} {F : Matrix n n ℝ} {a b : ℝ}
    (hA_bdd : BddAbove ((fun s ↦ ‖A s‖) '' Set.Icc a b))
    (hB_bdd : BddAbove ((fun s ↦ ‖B s‖) '' Set.Icc a b))
    (hC_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖C k s‖) '' Set.Icc a b))
    (hD_bdd : ∀ k : ι, BddAbove ((fun s ↦ ‖D k s‖) '' Set.Icc a b))
    (hM_bdd : BddAbove ((fun s ↦ ‖M s‖) '' Set.Icc a b))
    (hF_symm : F.IsSymm) (hQ_symm : ∀ s ∈ Set.Icc a b, (Q s).IsSymm)
    (hR_symm : ∀ s ∈ Set.Icc a b, (R s).IsSymm)
    {P : ℝ → Matrix n n ℝ} (hP : IsStochRiccatiSolOn A B C D Q R M F a b P)
    {δ : ℝ} (hδ : 0 < δ)
    (hH : ∀ t ∈ Set.Icc a b, δ • (1 : Matrix q q ℝ) ≤
      stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)) :
    ∀ t ∈ Set.Icc a b, (P t).IsSymm := by
  have hPt : IsStochRiccatiSolOn A B C D Q R M F a b (fun t ↦ (P t)ᵀ) := by
    refine ⟨hP.1, (Continuous.matrix_transpose continuous_id).comp_continuousOn hP.2.1,
      fun i j ↦ ?_, fun t ht i j ↦ ?_⟩
    · refine (hP.2.2.1 j i).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
      rw [← stochRiccatiRHS_transpose (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (hQ_symm s hs) (hR_symm s hs) (M s) (P s), Matrix.transpose_apply]
    · dsimp only; rw [Matrix.transpose_apply, hP.2.2.2 t ht j i, hF_symm.apply j i]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Icc a b := by
        rw [Set.uIcc_of_le ht.2] at hs; exact ⟨ht.1.trans hs.1, hs.2⟩
      rw [← stochRiccatiRHS_transpose (A s) (B s) (fun k ↦ C k s) (fun k ↦ D k s)
        (hQ_symm s hs_mem) (hR_symm s hs_mem) (M s) (P s), Matrix.transpose_apply]
  have hHt (t : ℝ) (ht : t ∈ Set.Icc a b) :
      δ • (1 : Matrix q q ℝ) ≤ stochRiccatiHessian (R t) (fun k ↦ D k t) (P t)ᵀ := by
    rw [← stochRiccatiHessian_transpose (hR_symm t ht), Matrix.le_iff]
    have htr : ((stochRiccatiHessian (R t) (fun k ↦ D k t) (P t) -
        δ • (1 : Matrix q q ℝ))ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.le_iff.mp (hH t ht)).conjTranspose
    rwa [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one] at htr
  exact fun t ht ↦
    eqOn_of_isStochRiccatiSolOn hA_bdd hB_bdd hC_bdd hD_bdd hM_bdd hPt hP hδ hHt hH ht
end UniquenessAndSymmetry
end ProbabilityTheory
end
end
