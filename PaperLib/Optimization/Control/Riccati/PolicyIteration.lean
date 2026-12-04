/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.Riccati.Basic

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.Topology.Instances.Matrix

/-!
# Discrete-Time Riccati Policy Iteration

This module develops Howard–Hewer policy iteration for discrete-time linear-quadratic regulation
(LQR) and the discrete-time algebraic Riccati equation (DARE) on canonical `Matrix` carriers over
$\mathbb{R}$, handling empty index types (`IsEmpty n`, `IsEmpty m`, `IsEmpty p`) without extra
hypotheses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Matrix.hewerPolicyIter`: coupled policy-iteration recursion `(K_j, P_j)` alternating Stein
  policy evaluation with Kalman–LQR greedy gain updates.
* `Matrix.hewerGainIter`: feedback gain iterate $K_j$.
* `Matrix.hewerCostIter`: cost-to-go matrix iterate $P_j$.

## Main results

* `Matrix.isSchurStable_hewerGainIter`: inductive preservation of closed-loop Schur stability
  along policy iteration under `R.PosDef`, detectability of `(A, C)`, and initial stability of
  `A - B * K₀`.
* `Matrix.posSemidef_hewerCostIter`, `Matrix.isSymm_hewerCostIter`: symmetry and positive
  semidefiniteness of every cost-to-go iterate $P_j$.
* `Matrix.posSemidef_hewerCostIter_sub_succ`: Loewner monotone decrease $P_{j+1} \preceq P_j$.
* `Matrix.posSemidef_hewerCostIter_sub_loewnerLim`: lower dominance $P_\star \preceq P_j$ by the
  stabilizing DARE solution.
* `Matrix.tendsto_hewerCostIter`, `Matrix.tendsto_hewerGainIter`: global entrywise convergence of
  $(P_j)$ and $(K_j)$ to the unique stabilizing DARE solution $P_\star$ and optimal feedback gain
  $K_\star$.
* `Matrix.hewerPolicyIter_fin_two_witness`: concrete `Fin 2` non-vacuity and sharpness witness for
  the unstable identity plant converging to the golden-ratio DARE solution.

## References

* G. A. Hewer, *Periodicity, Detectability and the Matrix Riccati Equation*, SIAM Journal on
  Control (1975), `doi:10.1137/0313077`.
* H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank, *Matrix Riccati Equations in Control and
  Systems Theory*, Systems & Control: Foundations & Applications, Birkhäuser Basel, 2003,
  `doi:10.1007/978-3-0348-8081-7`.
-/

public section

open Filter
open scoped Topology Matrix

namespace Matrix

/-! ### Private positivity, block-detectability, and continuity helpers -/

section PrivateHelpers

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma posSemidef_transpose_mul_self {n m : Type*} [Fintype m]
    (M : Matrix m n ℝ) : (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self M

private lemma exists_pos_posSemidef_sub_smul_one {n : Type*} [Finite n] [DecidableEq n]
    {R : Matrix n n ℝ} (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ (R - μ • (1 : Matrix n n ℝ)).PosSemidef := by
  have := Fintype.ofFinite n
  obtain ⟨μ, _, hμ, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨μ, hμ, PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (hR.isHermitian.isSymm.sub (isSymm_one.smul μ))) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : μ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo

private lemma isSchurStable_of_steinLinearMap_ge_output_and_gain
    {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (K : Matrix m n ℝ)
    (hR : R.PosDef) (hdet : IsDetectable A C) (hP : P.PosSemidef)
    (hstein : (steinLinearMap (A - B * K) P - (Cᵀ * C + Kᵀ * R * K)).PosSemidef) :
    (A - B * K).IsSchurStable := by
  classical
  obtain ⟨μ, hμ_pos, hRμ⟩ := exists_pos_posSemidef_sub_smul_one hR
  have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ_pos).ne'
  let D : Matrix (p ⊕ m) n ℝ := fromRows C (√μ • K)
  have hDTD : Dᵀ * D = Cᵀ * C + μ • (Kᵀ * K) := by
    dsimp only [D]
    rw [transpose_fromRows, fromCols_mul_fromRows, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ_pos.le]
  have hdiff : steinLinearMap (A - B * K) P - Dᵀ * D =
      (steinLinearMap (A - B * K) P - (Cᵀ * C + Kᵀ * R * K)) + Kᵀ * (R - μ • 1) * K := by
    rw [hDTD, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    abel
  have hsteinD : (steinLinearMap (A - B * K) P - Dᵀ * D).PosSemidef := by
    rw [hdiff]
    exact hstein.add (posSemidef_transpose_mul_mul K hRμ)
  obtain ⟨L, hL⟩ := isDetectable_iff.mp hdet
  have hdetD : IsDetectable (A - B * K) D := by
    rw [isDetectable_iff]
    refine ⟨fromCols L (-(√μ)⁻¹ • B), ?_⟩
    have hLD : fromCols L (-(√μ)⁻¹ • B) * D = L * C - B * K := by
      dsimp only [D]
      rw [fromCols_mul_fromRows, Matrix.smul_mul, Matrix.mul_smul, smul_smul, neg_mul,
        inv_mul_cancel₀ hsqrt_ne, neg_one_smul, sub_eq_add_neg]
    have hcl : (A - B * K) - fromCols L (-(√μ)⁻¹ • B) * D = A - L * C := by
      rw [hLD]; abel
    rwa [hcl]
  exact isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable hP hsteinD hdetD

private lemma continuousAt_inv_lqrControlHessian
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (B : Matrix n m ℝ) {R : Matrix m m ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) :
    ContinuousAt (fun M ↦ (lqrControlHessian B R M)⁻¹) Pstar := by
  simp only [lqrControlHessian_def]
  exact (continuous_const.add ((continuous_const.matrix_mul continuous_id).matrix_mul
    continuous_const)).continuousAt.matrix_inv (posDef_lqrControlHessian B hR hPstar).det_pos.ne'

private lemma tendsto_lqrGain_of_tendsto
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ lqrGain A B R (P k)) atTop (𝓝 (lqrGain A B R Pstar)) := by
  have hSinv := continuousAt_inv_lqrControlHessian B hR hPstar
  have hg : Continuous fun p : Matrix n n ℝ × Matrix m m ℝ ↦ p.2 * (Bᵀ * p.1 * A) :=
    continuous_snd.matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)
  simpa only [Function.comp_def, lqrGain_def] using
    (hg.tendsto (Pstar, (lqrControlHessian B R Pstar)⁻¹)).comp
      (hlim.prodMk_nhds (hSinv.tendsto.comp hlim))

private lemma tendsto_riccatiStep_of_tendsto
    {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    {P : ℕ → Matrix n n ℝ} {Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hPstar : Pstar.PosSemidef) (hlim : Tendsto P atTop (𝓝 Pstar)) :
    Tendsto (fun k ↦ riccatiStep A B Q R (P k)) atTop (𝓝 (riccatiStep A B Q R Pstar)) := by
  have hSinv := continuousAt_inv_lqrControlHessian B hR hPstar
  have hg : Continuous fun p : Matrix n n ℝ × Matrix m m ℝ ↦
      Q + Aᵀ * p.1 * A - Aᵀ * p.1 * B * p.2 * (Bᵀ * p.1 * A) :=
    (continuous_const.add ((continuous_const.matrix_mul continuous_fst).matrix_mul
      continuous_const)).sub
      ((((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).matrix_mul
        continuous_snd).matrix_mul ((continuous_const.matrix_mul continuous_fst).matrix_mul
          continuous_const))
  simpa only [Function.comp_def, riccatiStep_def] using
    (hg.tendsto (Pstar, (lqrControlHessian B R Pstar)⁻¹)).comp
      (hlim.prodMk_nhds (hSinv.tendsto.comp hlim))

end PrivateHelpers

/-! ### Policy iteration definitions and structural recursion API -/

section Definitions

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- **Discrete-time Riccati policy iteration** starting from an initial feedback gain `K₀`:
at stage `0` it evaluates the Stein cost-to-go $P_0 = \sum_{k=0}^\infty (A - B K_0)^{\top k}
(Q + K_0^\top R K_0) (A - B K_0)^k$, and at stage `j + 1` it updates the gain to
$K_{j+1} = (R + B^\top P_j B)^{-1} B^\top P_j A$ and evaluates the corresponding cost-to-go
$P_{j+1} = \sum_{k=0}^\infty (A - B K_{j+1})^{\top k} (Q + K_{j+1}^\top R K_{j+1})
(A - B K_{j+1})^k$. -/
@[expose] noncomputable def hewerPolicyIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ × Matrix n n ℝ :=
  Nat.rec (K₀, steinSeries (A - B * K₀) (Q + K₀ᵀ * R * K₀)) fun _ prev ↦
    let K_next := lqrGain A B R prev.2
    (K_next, steinSeries (A - B * K_next) (Q + K_nextᵀ * R * K_next))

/-- Definitional recursion formula for `Matrix.hewerPolicyIter`. -/
theorem hewerPolicyIter_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    hewerPolicyIter A B Q R K₀ =
      Nat.rec (K₀, steinSeries (A - B * K₀) (Q + K₀ᵀ * R * K₀)) fun _ prev ↦
        let K_next := lqrGain A B R prev.2
        (K_next, steinSeries (A - B * K_next) (Q + K_nextᵀ * R * K_next)) := rfl

/-- Feedback gain iterate $K_j = (\mathrm{hewerPolicyIter}(A, B, Q, R, K_0, j))_1$. -/
@[expose] noncomputable def hewerGainIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) : Matrix m n ℝ :=
  (hewerPolicyIter A B Q R K₀ j).1

/-- Definitional projection formula for `Matrix.hewerGainIter`. -/
theorem hewerGainIter_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) :
    hewerGainIter A B Q R K₀ j = (hewerPolicyIter A B Q R K₀ j).1 := rfl

/-- Cost-to-go iterate $P_j = (\mathrm{hewerPolicyIter}(A, B, Q, R, K_0, j))_2$. -/
@[expose] noncomputable def hewerCostIter (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) : Matrix n n ℝ :=
  (hewerPolicyIter A B Q R K₀ j).2

/-- Definitional projection formula for `Matrix.hewerCostIter`. -/
theorem hewerCostIter_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) :
    hewerCostIter A B Q R K₀ j = (hewerPolicyIter A B Q R K₀ j).2 := rfl

/-- Stage-`0` evaluation of `Matrix.hewerPolicyIter`. -/
@[simp]
theorem hewerPolicyIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    hewerPolicyIter A B Q R K₀ 0 = (K₀, steinSeries (A - B * K₀) (Q + K₀ᵀ * R * K₀)) := rfl

/-- Stage-`j + 1` recursion of `Matrix.hewerPolicyIter`. -/
@[simp]
theorem hewerPolicyIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) :
    hewerPolicyIter A B Q R K₀ (j + 1) =
      (lqrGain A B R (hewerCostIter A B Q R K₀ j),
        steinSeries (A - B * lqrGain A B R (hewerCostIter A B Q R K₀ j))
          (Q + (lqrGain A B R (hewerCostIter A B Q R K₀ j))ᵀ * R *
            lqrGain A B R (hewerCostIter A B Q R K₀ j))) := rfl

/-- Stage-`0` feedback gain `hewerGainIter A B Q R K₀ 0 = K₀`. -/
@[simp]
theorem hewerGainIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    hewerGainIter A B Q R K₀ 0 = K₀ := rfl

/-- Stage-`j + 1` feedback gain update `hewerGainIter A B Q R K₀ (j + 1) = lqrGain A B R P_j`. -/
@[simp]
theorem hewerGainIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) :
    hewerGainIter A B Q R K₀ (j + 1) = lqrGain A B R (hewerCostIter A B Q R K₀ j) := rfl

/-- Stage-`0` cost-to-go matrix `hewerCostIter A B Q R K₀ 0`. -/
@[simp]
theorem hewerCostIter_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) :
    hewerCostIter A B Q R K₀ 0 = steinSeries (A - B * K₀) (Q + K₀ᵀ * R * K₀) := rfl

/-- Stage-`j + 1` cost-to-go matrix `hewerCostIter A B Q R K₀ (j + 1)` expressed via
`hewerGainIter A B Q R K₀ (j + 1)`. -/
@[simp]
theorem hewerCostIter_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) :
    hewerCostIter A B Q R K₀ (j + 1) =
      steinSeries (A - B * hewerGainIter A B Q R K₀ (j + 1))
        (Q + (hewerGainIter A B Q R K₀ (j + 1))ᵀ * R *
          hewerGainIter A B Q R K₀ (j + 1)) := rfl

end Definitions

/-! ### Stability preservation, Loewner monotonicity, and convergence -/

section Convergence

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

private lemma hewerCostIter_eq_steinSeries (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) (j : ℕ) :
    hewerCostIter A B Q R K₀ j =
      steinSeries (A - B * hewerGainIter A B Q R K₀ j)
        (Q + (hewerGainIter A B Q R K₀ j)ᵀ * R * hewerGainIter A B Q R K₀ j) := by
  cases j <;> simp

private lemma hewer_step_aux {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK : (A - B * K).IsSchurStable) :
    let Q := Cᵀ * C
    let P := steinSeries (A - B * K) (Q + Kᵀ * R * K)
    let K' := lqrGain A B R P
    let P' := steinSeries (A - B * K') (Q + K'ᵀ * R * K')
    (A - B * K').IsSchurStable ∧
      (P - P').PosSemidef ∧
      P - riccatiStep A B Q R P = (K - K')ᵀ * lqrControlHessian B R P * (K - K') ∧
      ((P - P') - (P - riccatiStep A B Q R P)).PosSemidef := by
  intro Q P K' P'
  -- Step 1: Positivity and Stein identity for the current policy evaluation `P`.
  have hQ : Q.PosSemidef := posSemidef_transpose_mul_self C
  have hQK : (Q + Kᵀ * R * K).PosSemidef :=
    hQ.add (posSemidef_transpose_mul_mul K hR.posSemidef)
  have hP_psd : P.PosSemidef := hK.posSemidef_steinSeries hQK
  have hsteinP : steinLinearMap (A - B * K) P = Q + Kᵀ * R * K :=
    hK.steinLinearMap_steinSeries (Q + Kᵀ * R * K)
  -- Step 2: Joseph completion of squares gives the Stein identity for `A - B * K'`.
  have hjoseph := lqr_matrix_joseph_completion_of_squares A B hQ hR hP_psd K
  have hricc := riccatiStep_eq_joseph A B hQ hR hP_psd
  have hP_ricc : P =
      riccatiStep A B Q R P + (K - K')ᵀ * lqrControlHessian B R P * (K - K') := by
    calc P = Q + Kᵀ * R * K + (A - B * K)ᵀ * P * (A - B * K) := by
          rw [← hsteinP, steinLinearMap_apply]; abel
      _ = riccatiStep A B Q R P + (K - K')ᵀ * lqrControlHessian B R P * (K - K') := hjoseph
  have hdiff_ricc : P - riccatiStep A B Q R P =
      (K - K')ᵀ * lqrControlHessian B R P * (K - K') :=
    sub_eq_of_eq_add' hP_ricc
  have hsteinP' : steinLinearMap (A - B * K') P =
      (Q + K'ᵀ * R * K') + (K - K')ᵀ * lqrControlHessian B R P * (K - K') := by
    rw [steinLinearMap_apply]
    conv_lhs => arg 1; rw [hP_ricc, hricc]
    change (Q + K'ᵀ * R * K' + (A - B * K')ᵀ * P * (A - B * K')) +
        (K - K')ᵀ * lqrControlHessian B R P * (K - K') -
        (A - B * K')ᵀ * P * (A - B * K') = _
    abel
  -- Step 3: Detectability + Stein inequality yield Schur stability of `A - B * K'` and decrease.
  have hquad_psd : ((K - K')ᵀ * lqrControlHessian B R P * (K - K')).PosSemidef :=
    posSemidef_transpose_mul_mul (K - K') (posDef_lqrControlHessian B hR hP_psd).posSemidef
  have hstein_ge : (steinLinearMap (A - B * K') P - (Q + K'ᵀ * R * K')).PosSemidef := by
    rwa [sub_eq_of_eq_add' hsteinP']
  have hK' : (A - B * K').IsSchurStable :=
    isSchurStable_of_steinLinearMap_ge_output_and_gain K' hR hdet hP_psd hstein_ge
  have hstein_diff : steinLinearMap (A - B * K') (P - P') =
      (K - K')ᵀ * lqrControlHessian B R P * (K - K') := by
    rw [map_sub, hsteinP', hK'.steinLinearMap_steinSeries (Q + K'ᵀ * R * K'), add_sub_cancel_left]
  have hPP' : P - P' =
      steinSeries (A - B * K') ((K - K')ᵀ * lqrControlHessian B R P * (K - K')) :=
    hK'.eq_steinSeries_of_steinLinearMap_eq hstein_diff
  refine ⟨hK', ?_, hdiff_ricc, ?_⟩
  · rw [hPP']; exact hK'.posSemidef_steinSeries hquad_psd
  · rw [hPP', hdiff_ricc]; exact hK'.posSemidef_steinSeries_sub_self hquad_psd

/-- **Closed-loop Schur stability along policy iteration**: if `R.PosDef`, `(A, C)` is
detectable, and `A - B * K₀` is Schur stable, then every iterate `A - B * hewerGainIter A B
(Cᵀ * C) R K₀ j` is Schur stable. -/
theorem isSchurStable_hewerGainIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) (j : ℕ) :
    (A - B * hewerGainIter A B (Cᵀ * C) R K₀ j).IsSchurStable := by
  induction j with
  | zero => simpa using hK₀
  | succ j ih =>
    have hstep := (hewer_step_aux hR hdet ih).1
    rw [hewerGainIter_succ, hewerCostIter_eq_steinSeries]
    exact hstep

/-- Every policy-iteration cost-to-go matrix `hewerCostIter A B (Cᵀ * C) R K₀ j` is positive
semidefinite when `R.PosDef`, `(A, C)` is detectable, and `A - B * K₀` is Schur stable. -/
theorem posSemidef_hewerCostIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) (j : ℕ) :
    (hewerCostIter A B (Cᵀ * C) R K₀ j).PosSemidef := by
  rw [hewerCostIter_eq_steinSeries]
  exact (isSchurStable_hewerGainIter hR hdet hK₀ j).posSemidef_steinSeries
    ((posSemidef_transpose_mul_self C).add (posSemidef_transpose_mul_mul _ hR.posSemidef))

/-- Every policy-iteration cost-to-go matrix `hewerCostIter A B (Cᵀ * C) R K₀ j` is symmetric
when `R.PosDef`, `(A, C)` is detectable, and `A - B * K₀` is Schur stable. -/
theorem isSymm_hewerCostIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) (j : ℕ) :
    (hewerCostIter A B (Cᵀ * C) R K₀ j).IsSymm :=
  (posSemidef_hewerCostIter hR hdet hK₀ j).isHermitian.isSymm

/-- **Loewner monotone decrease of policy iteration**: $P_{j+1} \preceq P_j$ for every $j \in
\mathbb{N}$ whenever `R.PosDef`, `(A, C)` is detectable, and `A - B * K₀` is Schur stable. -/
theorem posSemidef_hewerCostIter_sub_succ {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) (j : ℕ) :
    (hewerCostIter A B (Cᵀ * C) R K₀ j - hewerCostIter A B (Cᵀ * C) R K₀ (j + 1)).PosSemidef := by
  have hstep := (hewer_step_aux hR hdet (isSchurStable_hewerGainIter hR hdet hK₀ j)).2.1
  rw [hewerCostIter_succ, hewerGainIter_succ, hewerCostIter_eq_steinSeries]
  exact hstep

/-- **Lower Loewner bound by the stabilizing DARE solution**: $P_\star \preceq P_j$ for every
$j \in \mathbb{N}$, where $P_\star = \mathrm{loewnerLim}(\mathrm{riccatiIter}(A, B, C^\top C, R,
0))$. -/
theorem posSemidef_hewerCostIter_sub_loewnerLim {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {C : Matrix p n ℝ} {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) (j : ℕ) :
    (hewerCostIter A B (Cᵀ * C) R K₀ j -
      loewnerLim (riccatiIter A B (Cᵀ * C) R 0)).PosSemidef := by
  have hQ : (Cᵀ * C).PosSemidef := posSemidef_transpose_mul_self C
  rw [hewerCostIter_eq_steinSeries]
  exact posSemidef_sub_loewnerLim (posSemidef_riccatiIter_succ_sub A B hQ hR)
    (posSemidef_sub_riccatiIter_zero_of_isSchurStable hQ hR
      (isSchurStable_hewerGainIter hR hdet hK₀ j))

/-- **Convergence of policy-iteration cost-to-go matrices**: `hewerCostIter A B (Cᵀ * C) R K₀`
converges entrywise as $j \to \infty$ to `loewnerLim (riccatiIter A B (Cᵀ * C) R 0)`. -/
theorem tendsto_hewerCostIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) :
    Tendsto (hewerCostIter A B (Cᵀ * C) R K₀) atTop
      (𝓝 (loewnerLim (riccatiIter A B (Cᵀ * C) R 0))) := by
  -- Step 1: Loewner monotone convergence of `S j := P 0 - P j` yields a PSD limit `Pinf`.
  let Q : Matrix n n ℝ := Cᵀ * C
  let P : ℕ → Matrix n n ℝ := hewerCostIter A B Q R K₀
  let S : ℕ → Matrix n n ℝ := fun j ↦ P 0 - P j
  have hS_mono : ∀ j, (S (j + 1) - S j).PosSemidef := fun j ↦ by
    have heq : S (j + 1) - S j = P j - P (j + 1) := by dsimp only [S]; abel
    rw [heq]; exact posSemidef_hewerCostIter_sub_succ hR hdet hK₀ j
  have hS_bdd : ∀ j, (P 0 - S j).PosSemidef := fun j ↦ by
    have heq : P 0 - S j = P j := by dsimp only [S]; abel
    rw [heq]; exact posSemidef_hewerCostIter hR hdet hK₀ j
  let Pinf : Matrix n n ℝ := P 0 - loewnerLim S
  have hP_lim : Tendsto P atTop (𝓝 Pinf) := by
    have hsub : Tendsto (fun j ↦ P 0 - S j) atTop (𝓝 Pinf) :=
      tendsto_const_nhds.sub (tendsto_loewnerLim hS_mono hS_bdd)
    exact hsub.congr fun j ↦ by dsimp only [S]; abel
  have hPinf_psd : Pinf.PosSemidef :=
    isClosed_setOfPred_posSemidef.mem_of_tendsto hP_lim
      (Eventually.of_forall (posSemidef_hewerCostIter hR hdet hK₀))
  -- Step 2: Squeeze `0 ⪯ P j - riccatiStep (P j) ⪯ P j - P (j + 1) → 0` to solve the DARE.
  have hdiff_lim : Tendsto (fun j ↦ P j - riccatiStep A B Q R (P j)) atTop
      (𝓝 (Pinf - riccatiStep A B Q R Pinf)) :=
    hP_lim.sub (tendsto_riccatiStep_of_tendsto A B Q hR hPinf_psd hP_lim)
  have hstep_lim : Tendsto (fun j ↦ P j - P (j + 1)) atTop (𝓝 0) := by
    simpa using hP_lim.sub (hP_lim.comp (tendsto_add_atTop_nat 1))
  have hlim_psd : (Pinf - riccatiStep A B Q R Pinf).PosSemidef := by
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto hdiff_lim (Eventually.of_forall fun j ↦ ?_)
    have hst := hewer_step_aux hR hdet (isSchurStable_hewerGainIter hR hdet hK₀ j)
    have hricc_eq : P j - riccatiStep A B Q R (P j) =
        (hewerGainIter A B Q R K₀ j - lqrGain A B R (P j))ᵀ *
          lqrControlHessian B R (P j) *
          (hewerGainIter A B Q R K₀ j - lqrGain A B R (P j)) := by
      dsimp only [P]
      rw [hewerCostIter_eq_steinSeries]
      exact hst.2.2.1
    rw [hricc_eq]
    exact posSemidef_transpose_mul_mul _
      (posDef_lqrControlHessian B hR (posSemidef_hewerCostIter hR hdet hK₀ j)).posSemidef
  have hlim_neg_psd : (0 - (Pinf - riccatiStep A B Q R Pinf)).PosSemidef := by
    refine isClosed_setOfPred_posSemidef.mem_of_tendsto (hstep_lim.sub hdiff_lim)
      (Eventually.of_forall fun j ↦ ?_)
    have hst := (hewer_step_aux hR hdet (isSchurStable_hewerGainIter hR hdet hK₀ j)).2.2.2
    dsimp only [P]
    rw [hewerCostIter_succ, hewerGainIter_succ, hewerCostIter_eq_steinSeries]
    exact hst
  have hdare : riccatiStep A B Q R Pinf = Pinf := by
    open scoped MatrixOrder in
    exact le_antisymm
      (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hlim_psd))
      (sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr (by simpa using hlim_neg_psd)))
  -- Step 3: Detectability implies `Pinf` is stabilizing, so uniqueness identifies it with `Pstar`.
  have hQ : Q.PosSemidef := posSemidef_transpose_mul_self C
  have hstein_inf : steinLinearMap (A - B * lqrGain A B R Pinf) Pinf =
      Cᵀ * C + (lqrGain A B R Pinf)ᵀ * R * lqrGain A B R Pinf :=
    steinLinearMap_of_dare hQ hR hPinf_psd hdare
  have hstab_inf : (A - B * lqrGain A B R Pinf).IsSchurStable :=
    isSchurStable_of_steinLinearMap_ge_output_and_gain (lqrGain A B R Pinf) hR hdet hPinf_psd
      (by rw [hstein_inf, sub_self]; exact PosSemidef.zero)
  have hPinf_dare : IsStabilizingDARE A B (Cᵀ * C) R Pinf :=
    isStabilizingDARE_iff.mpr ⟨hPinf_psd, hdare, hstab_inf⟩
  have hPstar_dare : IsStabilizingDARE A B (Cᵀ * C) R
      (loewnerLim (riccatiIter A B (Cᵀ * C) R 0)) :=
    isStabilizingDARE_loewnerLim_riccatiIter hR ⟨K₀, hK₀⟩ hdet
  have heq_star : Pinf = loewnerLim (riccatiIter A B (Cᵀ * C) R 0) :=
    eq_of_isStabilizingDARE hQ hR hPinf_dare hPstar_dare
  rwa [heq_star] at hP_lim

/-- **Convergence of policy-iteration feedback gains**: `hewerGainIter A B (Cᵀ * C) R K₀`
converges entrywise as $j \to \infty$ to the optimal Kalman–LQR gain
`lqrGain A B R (loewnerLim (riccatiIter A B (Cᵀ * C) R 0))`. -/
theorem tendsto_hewerGainIter {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K₀ : Matrix m n ℝ}
    (hR : R.PosDef) (hdet : IsDetectable A C) (hK₀ : (A - B * K₀).IsSchurStable) :
    Tendsto (hewerGainIter A B (Cᵀ * C) R K₀) atTop
      (𝓝 (lqrGain A B R (loewnerLim (riccatiIter A B (Cᵀ * C) R 0)))) := by
  have hPstar_psd : (loewnerLim (riccatiIter A B (Cᵀ * C) R 0)).PosSemidef :=
    (isStabilizingDARE_iff.mp (isStabilizingDARE_loewnerLim_riccatiIter hR ⟨K₀, hK₀⟩ hdet)).1
  have hgain_lim := tendsto_lqrGain_of_tendsto A B hR hPstar_psd
    (tendsto_hewerCostIter hR hdet hK₀)
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [hewerGainIter_succ] using hgain_lim

end Convergence

/-! ### Concrete `Fin 2` non-vacuity and sharpness witness -/

section FinTwoWitness

private lemma steinSeries_zero_eq {n : Type*} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) :
    steinSeries (0 : Matrix n n ℝ) Q = Q := by
  refine (isSchurStable_zero.eq_steinSeries_of_steinLinearMap_eq ?_).symm
  simp [steinLinearMap_apply]

private lemma steinSeries_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n]
    {a c : ℝ} (ha : |a| < 1) :
    steinSeries (a • (1 : Matrix n n ℝ)) (c • (1 : Matrix n n ℝ)) =
      ((1 - a ^ 2)⁻¹ * c) • (1 : Matrix n n ℝ) := by
  have ha2_lt : a ^ 2 < 1 := by nlinarith [abs_lt.mp ha]
  have h1a2_ne : 1 - a ^ 2 ≠ 0 := by linarith
  refine ((isSchurStable_smul_one ha).eq_steinSeries_of_steinLinearMap_eq ?_).symm
  ext i j
  simp only [steinLinearMap_apply, Matrix.sub_apply, transpose_smul, transpose_one,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Matrix.smul_apply, smul_eq_mul]
  field_simp [h1a2_ne]

private lemma hewerCostIter_one_fin_two_zero :
    hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 0 = (2 : ℝ) • 1 := by
  rw [hewerCostIter_zero]
  have h0 : (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * 1 = 0 := by simp
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 + 1ᵀ * 1 * 1 = (2 : ℝ) • 1 := by
    simp [two_smul]
  rw [h0, h2, steinSeries_zero_eq]

private lemma hewerGainIter_one_fin_two_one :
    hewerGainIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 1 = (2 / 3 : ℝ) • 1 := by
  rw [hewerGainIter_succ, hewerCostIter_one_fin_two_zero, lqrGain_def, lqrControlHessian_def]
  let : Invertible (3 : ℝ) := invertibleOfNonzero (by norm_num)
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ) + 1ᵀ * ((2 : ℝ) • 1) * 1 = (3 : ℝ) • 1 := by
    ext i j; simp [Matrix.smul_apply]; ring
  rw [hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (3 : ℝ) (by simp), inv_one, invOf_eq_inv]
  simp only [transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
  norm_num

private lemma hewerCostIter_one_fin_two_one :
    hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 1 = (13 / 8 : ℝ) • 1 := by
  rw [hewerCostIter_succ, hewerGainIter_one_fin_two_one]
  have hA₁ : (1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * ((2 / 3 : ℝ) • 1) = (1 / 3 : ℝ) • 1 := by
    ext i j; simp [Matrix.smul_apply]; ring
  have hQ₁ : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 +
      ((2 / 3 : ℝ) • 1)ᵀ * 1 * ((2 / 3 : ℝ) • 1) = (13 / 9 : ℝ) • 1 := by
    ext i j; simp [Matrix.smul_apply]; ring
  rw [hA₁, hQ₁, steinSeries_smul_one_eq (by norm_num)]
  norm_num

private lemma lqrGain_one_goldenRatio_fin_two :
    lqrGain (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
      (((1 + √5) / 2 : ℝ) • 1) = ((√5 - 1) / 2 : ℝ) • 1 := by
  set p : ℝ := (1 + √5) / 2
  have hsqrt_pos : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have h1p_ne : 1 + p ≠ 0 := by dsimp [p]; linarith
  have hp_sq : p ^ 2 = p + 1 := by
    dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  let : Invertible (1 + p) := invertibleOfNonzero h1p_ne
  have hS : lqrControlHessian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (p • 1) = (1 + p) • 1 := by
    rw [lqrControlHessian_def, transpose_one, Matrix.one_mul, Matrix.mul_one, add_smul, one_smul]
  rw [lqrGain_def, hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 + p) (by simp),
    inv_one, invOf_eq_inv]
  simp only [transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
  congr 1
  field_simp [h1p_ne]
  dsimp [p] at hp_sq ⊢
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- **Concrete `Fin 2` non-vacuity and sharpness witness for Riccati policy iteration**:
for the unstable open-loop system $(A, B, C, R) = (I_2, I_2, I_2, I_2)$ initialized at the
deadbeat gain $K_0 = I_2$:
1. $A = I_2$ is not Schur stable, $(A, C) = (I_2, I_2)$ is detectable, $R = I_2 \succ 0$, and
   $A - B K_0 = 0$ is Schur stable;
2. $P_0 = 2 I_2$, $K_1 = \frac{2}{3} I_2$, and $P_1 = \frac{13}{8} I_2$;
3. Both the initial decrease $P_0 - P_1 = \frac{3}{8} I_2 \succ 0$ and the residual gap above the
   golden-ratio DARE limit $P_1 - P_\star = \frac{9 - 4\sqrt{5}}{8} I_2 \succ 0$ are strictly
   positive definite;
4. $P_j \to \frac{1 + \sqrt{5}}{2} I_2$ and $K_j \to \frac{\sqrt{5} - 1}{2} I_2$
   as $j \to \infty$. -/
theorem hewerPolicyIter_fin_two_witness :
    ¬ (1 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable ∧
      IsDetectable (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * 1).IsSchurStable ∧
      hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 0 = (2 : ℝ) • 1 ∧
      hewerGainIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 1 = (2 / 3 : ℝ) • 1 ∧
      hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 1 = (13 / 8 : ℝ) • 1 ∧
      (hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 0 -
        hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
          ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 1).PosDef ∧
      (hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1 1 -
        loewnerLim (riccatiIter (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 0)).PosDef ∧
      Tendsto (hewerCostIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1) atTop
        (𝓝 (((1 + √5) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      Tendsto (hewerGainIter (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 1) atTop
        (𝓝 (((√5 - 1) / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  have hdet : IsDetectable (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    isDetectable_iff.mpr ⟨1, by
      simpa using (isSchurStable_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable)⟩
  have hK₀ : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - 1 * 1).IsSchurStable := by
    simpa using (isSchurStable_zero : (0 : Matrix (Fin 2) (Fin 2) ℝ).IsSchurStable)
  have hPstar_eq :
      loewnerLim (riccatiIter (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1 0) =
      ((1 + √5) / 2 : ℝ) • 1 := by
    have hid : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1 = 1 := by simp
    have hdare_gold : IsStabilizingDARE (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * 1) 1
        (((1 + √5) / 2 : ℝ) • 1) := by
      simpa [hid] using isStabilizingDARE_goldenRatio_smul_one_fin_two
    exact eq_of_isStabilizingDARE (posSemidef_transpose_mul_self _) PosDef.one
      (isStabilizingDARE_loewnerLim_riccatiIter (C := (1 : Matrix (Fin 2) (Fin 2) ℝ))
        PosDef.one ⟨1, hK₀⟩ hdet)
      hdare_gold
  have hsqrt_lt : 4 * √5 < 9 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  refine ⟨not_isSchurStable_one_fin_two, hdet, hK₀,
    hewerCostIter_one_fin_two_zero, hewerGainIter_one_fin_two_one,
    hewerCostIter_one_fin_two_one, ?_, ?_, ?_, ?_⟩
  · rw [hewerCostIter_one_fin_two_zero, hewerCostIter_one_fin_two_one, ← sub_smul]
    exact PosDef.one.smul (by norm_num)
  · rw [hewerCostIter_one_fin_two_one, hPstar_eq, ← sub_smul]
    exact PosDef.one.smul (by linarith)
  · have hclim := tendsto_hewerCostIter (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (C := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      PosDef.one hdet hK₀
    rwa [hPstar_eq] at hclim
  · have hglim := tendsto_hewerGainIter (A := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (B := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (C := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      PosDef.one hdet hK₀
    rwa [hPstar_eq, lqrGain_one_goldenRatio_fin_two] at hglim

end FinTwoWitness

end Matrix
