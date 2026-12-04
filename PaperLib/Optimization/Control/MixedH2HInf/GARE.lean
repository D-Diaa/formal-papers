module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Normed.Algebra.Exponential

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Generalized Algebraic Riccati Equations, Zero-Sum LQ Games, Policy Gradient, and Kleinman

Game-theoretic generalized algebraic Riccati equations (GARE) for continuous-time mixed
$\mathcal{H}_2/\mathcal{H}_\infty$ state-feedback synthesis over `ℝ` (under standard Lean axioms):
1. GARE definitions (`PaperLib.Matrix.gareResidual`, `PaperLib.Matrix.gareControlGain`,
   `PaperLib.Matrix.gareDisturbGain`, `PaperLib.Matrix.gareClosedLoop`,
   `PaperLib.Matrix.IsGARE`, `PaperLib.Matrix.IsStabilizingGARE`), closed-loop evaluation
   (`PaperLib.Matrix.gameClosedLoopDrift`, `PaperLib.Matrix.gameClosedLoopWeight`,
   `PaperLib.Matrix.gameClosedLoopResidual`, `PaperLib.Matrix.closedLoopGareResidual`), and
   `PaperLib.Matrix.gameClosedLoopResidual_optimal_eq_gareResidual`.
2. Uniqueness (`PaperLib.Matrix.gareClosedLoop_sub_sylvester_eq_zero`,
   `PaperLib.Matrix.eq_of_isStabilizingGARE`), Hurwitz–Lyapunov positivity
   (`PaperLib.Matrix.posSemidef_of_isHurwitzStable_lyapunov`,
   `PaperLib.Matrix.posDef_of_isHurwitzStable_lyapunov`), GARE positivity
   (`PaperLib.Matrix.posDef_of_isGARE_of_controlClosedLoop_isHurwitzStable`,
   `PaperLib.Matrix.posDef_of_isStabilizingGARE`,
   `PaperLib.Matrix.posDef_of_isStabilizingGARE_of_posSemidef_quad`), and counterexample
   (`PaperLib.Matrix.not_posDef_of_isStabilizingGARE_counterexample`).
3. Infinite-horizon zero-sum LQ differential game saddle point (`PaperLib.Matrix.gareGameCost`,
   `PaperLib.Matrix.hasDerivAt_quadForm_gare`,
   `PaperLib.Matrix.gareGameCost_eq_completion_of_squares`,
   `PaperLib.Matrix.tendsto_gareGameCost_of_feedback`,
   `PaperLib.Matrix.gareGameCost_le_of_controlFeedback`,
   `PaperLib.Matrix.gareGameCost_le_of_controlFeedback_posSemidef`,
   `PaperLib.Matrix.lim_gareGameCost_le_of_controlFeedback`,
   `PaperLib.Matrix.le_gareGameCost_of_disturbFeedback`,
   `PaperLib.Matrix.le_lim_gareGameCost_of_disturbFeedback`).
4. Policy gradient of $J(K) = \mathrm{tr}(P_K B_2 B_2^\top)$
   (`PaperLib.Matrix.existsUnique_isSymm_dualLyapunov_of_isHurwitzStable`,
   `PaperLib.Matrix.hasDerivAt_trace_mul_disturbCov_eq`).
5. Kleinman–Lyapunov monotone policy iteration
   (`PaperLib.Matrix.posSemidef_sub_of_kleinman_control_update`,
   `PaperLib.Matrix.posSemidef_sub_of_kleinman_disturb_update`,
   `PaperLib.Matrix.posSemidef_sub_of_closedLoopGare_isStabilizingGARE`,
   `PaperLib.Matrix.not_posSemidef_sub_of_closedLoopGare_counterexample`).

## Main definitions

- `PaperLib.Matrix.gareResidual`, `PaperLib.Matrix.gareControlGain`,
  `PaperLib.Matrix.gareDisturbGain`, `PaperLib.Matrix.gareClosedLoop`,
  `PaperLib.Matrix.IsGARE`, `PaperLib.Matrix.IsStabilizingGARE`,
  `PaperLib.Matrix.gameClosedLoopDrift`, `PaperLib.Matrix.gameClosedLoopWeight`,
  `PaperLib.Matrix.gameClosedLoopResidual`, `PaperLib.Matrix.closedLoopGareResidual`,
  `PaperLib.Matrix.gareGameCost`.

## Main results

- `PaperLib.Matrix.gameClosedLoopResidual_disturbGain_eq_closedLoopGareResidual`,
  `PaperLib.Matrix.gameClosedLoopResidual_optimal_eq_gareResidual`.
- `PaperLib.Matrix.gareClosedLoop_sub_sylvester_eq_zero`,
  `PaperLib.Matrix.eq_of_isStabilizingGARE`,
  `PaperLib.Matrix.posSemidef_of_isHurwitzStable_lyapunov`,
  `PaperLib.Matrix.posDef_of_isHurwitzStable_lyapunov`,
  `PaperLib.Matrix.posDef_of_isGARE_of_controlClosedLoop_isHurwitzStable`,
  `PaperLib.Matrix.posDef_of_isStabilizingGARE`,
  `PaperLib.Matrix.posDef_of_isStabilizingGARE_of_posSemidef_quad`,
  `PaperLib.Matrix.not_posDef_of_isStabilizingGARE_counterexample`.
- `PaperLib.Matrix.hasDerivAt_quadForm_gare`,
  `PaperLib.Matrix.gareGameCost_eq_completion_of_squares`,
  `PaperLib.Matrix.tendsto_gareGameCost_of_feedback`,
  `PaperLib.Matrix.gareGameCost_le_of_controlFeedback`,
  `PaperLib.Matrix.gareGameCost_le_of_controlFeedback_posSemidef`,
  `PaperLib.Matrix.lim_gareGameCost_le_of_controlFeedback`,
  `PaperLib.Matrix.le_gareGameCost_of_disturbFeedback`,
  `PaperLib.Matrix.le_lim_gareGameCost_of_disturbFeedback`.
- `PaperLib.Matrix.existsUnique_isSymm_dualLyapunov_of_isHurwitzStable`,
  `PaperLib.Matrix.hasDerivAt_trace_mul_disturbCov_eq`.
- `PaperLib.Matrix.posSemidef_sub_of_kleinman_control_update`,
  `PaperLib.Matrix.posSemidef_sub_of_kleinman_disturb_update`,
  `PaperLib.Matrix.posSemidef_sub_of_closedLoopGare_isStabilizingGARE`,
  `PaperLib.Matrix.not_posSemidef_sub_of_closedLoopGare_counterexample`.

## References

- H. Abou-Kandil, G. Freiling, V. Ionescu, and G. Jank (2003),
  *Matrix Riccati Equations in Control and Systems Theory*, Birkhäuser, Basel,
  `doi:10.1007/978-3-0348-8081-7`.
- R. A. Horn and C. R. Johnson (2012), *Matrix Analysis*, Cambridge University Press,
  `doi:10.1017/cbo9781139020411`.
-/

public section

open Filter MeasureTheory Set _root_.Matrix
open scoped Matrix Topology

namespace PaperLib.Matrix

section PrivateHelpers
private lemma dotProduct_mulVec_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) : x ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ (M *ᵥ x) := by
  rw [dotProduct_mulVec, ← hM.eq, vecMul_transpose, dotProduct_comm, hM.eq]
private lemma transpose_mulVec_dotProduct {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix n m ℝ) (x : n → ℝ) (y : m → ℝ) : Mᵀ *ᵥ x ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [dotProduct_mulVec, ← vecMul_transpose, transpose_transpose]
private lemma posDef_mul_inv {m : Type*} [Fintype m] [DecidableEq m] {R : Matrix m m ℝ}
    (hR : R.PosDef) : R * R⁻¹ = 1 :=
  mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
private lemma posDef_inv_mul {m : Type*} [Fintype m] [DecidableEq m] {R : Matrix m m ℝ}
    (hR : R.PosDef) : R⁻¹ * R = 1 :=
  nonsing_inv_mul R ((isUnit_iff_isUnit_det R).mp hR.isUnit)
private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg v
private lemma hasDerivAt_dotProduct {n : Type*} [Fintype n] {f g : ℝ → n → ℝ} {df dg : n → ℝ}
    {t : ℝ} (hf : HasDerivAt f df t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun τ ↦ f τ ⬝ᵥ g τ) (df ⬝ᵥ g t + f t ⬝ᵥ dg) t := by
  simpa only [dotProduct, Pi.mul_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)
private lemma hasDerivAt_quadForm_const {n : Type*} [Fintype n] {z : ℝ → n → ℝ} {dz : n → ℝ}
    {P : Matrix n n ℝ} {t : ℝ} (hPsymm : P.IsSymm) (hz : HasDerivAt z dz t) :
    HasDerivAt (fun τ ↦ z τ ⬝ᵥ (P *ᵥ z τ)) (2 * (dz ⬝ᵥ (P *ᵥ z t))) t := by
  have hPz : HasDerivAt (fun τ ↦ P *ᵥ z τ) (P *ᵥ dz) t :=
    hasDerivAt_pi.mpr fun i ↦ by
      simpa only [mulVec, dotProduct] using
        HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp hz j).const_mul (P i j)
  convert hasDerivAt_dotProduct hz hPz using 1
  rw [dotProduct_mulVec_symm hPsymm (z t) dz]; ring
private lemma hasDerivAt_matrix_const {n m : Type*} [Finite n] [Finite m]
    (C : Matrix n m ℝ) (s : ℝ) : HasDerivAt (fun _ : ℝ ↦ C) 0 s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const s _

private lemma hasDerivAt_matrix_mul {n m p : Type*} [Finite n] [Fintype m] [Finite p]
    {M : ℝ → Matrix n m ℝ} {N : ℝ → Matrix m p ℝ} {M' : Matrix n m ℝ} {N' : Matrix m p ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t * N t) (M' * N s + M s * N') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite p
  refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ ?_
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).fun_mul
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN j) k)

private lemma hasDerivAt_matrix_transpose {n m : Type*} [Finite n] [Finite m]
    {M : ℝ → Matrix n m ℝ} {M' : Matrix n m ℝ} {s : ℝ} (hM : HasDerivAt M M' s) :
    HasDerivAt (fun t ↦ (M t)ᵀ) M'ᵀ s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun j ↦ hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j

private lemma hasDerivAt_matrix_mul_const {n m p : Type*} [Finite n] [Fintype m] [Finite p]
    {M : ℝ → Matrix n m ℝ} {M' : Matrix n m ℝ} {s : ℝ} (hM : HasDerivAt M M' s)
    (C : Matrix m p ℝ) : HasDerivAt (fun t ↦ M t * C) (M' * C) s := by
  simpa [Matrix.mul_zero, add_zero] using hasDerivAt_matrix_mul hM (hasDerivAt_matrix_const C s)

private lemma hasDerivAt_const_matrix_mul {n m p : Type*} [Finite n] [Fintype m] [Finite p]
    (C : Matrix n m ℝ) {N : ℝ → Matrix m p ℝ} {N' : Matrix m p ℝ} {s : ℝ}
    (hN : HasDerivAt N N' s) : HasDerivAt (fun t ↦ C * N t) (C * N') s := by
  simpa [Matrix.zero_mul, zero_add] using hasDerivAt_matrix_mul (hasDerivAt_matrix_const C s) hN

private lemma hasDerivAt_matrix_add {n m : Type*} [Finite n] [Finite m]
    {M N : ℝ → Matrix n m ℝ} {M' N' : Matrix n m ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t + N t) (M' + N') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).add (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j)

private lemma hasDerivAt_matrix_sub {n m : Type*} [Finite n] [Finite m]
    {M N : ℝ → Matrix n m ℝ} {M' N' : Matrix n m ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (hN : HasDerivAt N N' s) :
    HasDerivAt (fun t ↦ M t - N t) (M' - N') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).sub (hasDerivAt_pi.mp (hasDerivAt_pi.mp hN i) j)

private lemma hasDerivAt_matrix_const_smul {n m : Type*} [Finite n] [Finite m]
    (c : ℝ) {M : ℝ → Matrix n m ℝ} {M' : Matrix n m ℝ} {s : ℝ} (hM : HasDerivAt M M' s) :
    HasDerivAt (fun t ↦ c • M t) (c • M') s := by
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  exact hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) j).const_mul c

private lemma hasDerivAt_matrix_trace {n : Type*} [Fintype n]
    {M : ℝ → Matrix n n ℝ} {M' : Matrix n n ℝ} {s : ℝ} (hM : HasDerivAt M M' s) :
    HasDerivAt (fun t ↦ (M t).trace) M'.trace s := by
  simpa only [Matrix.trace, Matrix.diag_apply] using
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pi.mp (hasDerivAt_pi.mp hM i) i

private lemma hasDerivAt_exp_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ v)
      (M *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) t := by
  open scoped _root_.Matrix.Norms.L2Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp (t • M)) t := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' M t
  open scoped _root_.Matrix.Norms.L2Operator in
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    { toFun := fun X ↦ X *ᵥ v
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y v
      map_smul' := fun c X ↦ Matrix.smul_mulVec c X v
      cont := continuous_id.matrix_mulVec continuous_const }
  refine (L.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv ?_
  simp [L, Matrix.mulVec_mulVec]

private lemma tendsto_quadForm_atTop_zero {n : Type*} [Fintype n] {x : ℝ → n → ℝ}
    (P : Matrix n n ℝ) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ x T ⬝ᵥ (P *ᵥ x T)) atTop (𝓝 0) := by
  have hcont : Continuous fun y : n → ℝ ↦ y ⬝ᵥ (P *ᵥ y) :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  simpa only [Function.comp_def, Matrix.mulVec_zero, zero_dotProduct] using
    hcont.continuousAt.tendsto.comp hx

private lemma tendsto_sub_quadForm_atTop {n : Type*} [Fintype n] {x : ℝ → n → ℝ}
    (P : Matrix n n ℝ) (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T))
      atTop (𝓝 (x 0 ⬝ᵥ (P *ᵥ x 0))) := by
  simpa only [sub_zero] using tendsto_const_nhds.sub (tendsto_quadForm_atTop_zero P hx)

private lemma tendsto_exp_smul_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (v : n → ℝ) :
    Tendsto (fun T : ℝ ↦ NormedSpace.exp (T • M) *ᵥ v) atTop (𝓝 0) := by
  have hL : Continuous fun A : Matrix n n ℝ ↦ A *ᵥ v :=
    continuous_id.matrix_mulVec continuous_const
  simpa only [Function.comp_def, Matrix.zero_mulVec] using
    hL.continuousAt.tendsto.comp hM.tendsto_exp_smul_atTop_zero

private lemma lyapunov_quadForm_integral_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M X S : Matrix n n ℝ} (hX : X.IsSymm) (hlyap : Mᵀ * X + X * M = -S)
    (v : n → ℝ) (T : ℝ) :
    v ⬝ᵥ (X *ᵥ v) =
      (NormedSpace.exp (T • M) *ᵥ v) ⬝ᵥ (X *ᵥ (NormedSpace.exp (T • M) *ᵥ v)) +
        ∫ t in (0 : ℝ)..T,
          (NormedSpace.exp (t • M) *ᵥ v) ⬝ᵥ (S *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) := by
  let y : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • M) *ᵥ v
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (M *ᵥ y t) t := hasDerivAt_exp_smul_mulVec M v
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ y s ⬝ᵥ (X *ᵥ y s)) (-(y t ⬝ᵥ (S *ᵥ y t))) t := fun t _ ↦ by
    refine (hasDerivAt_quadForm_const hX (hy_deriv t)).congr_deriv ?_
    have h1 : y t ⬝ᵥ ((Mᵀ * X) *ᵥ y t) = (M *ᵥ y t) ⬝ᵥ (X *ᵥ y t) := by
      rw [← mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
    have h2 : y t ⬝ᵥ ((X * M) *ᵥ y t) = (M *ᵥ y t) ⬝ᵥ (X *ᵥ y t) := by
      rw [← mulVec_mulVec, dotProduct_mulVec_symm hX]
    have h3 : y t ⬝ᵥ ((Mᵀ * X + X * M) *ᵥ y t) = -(y t ⬝ᵥ (S *ᵥ y t)) := by
      rw [hlyap, neg_mulVec, dotProduct_neg]
    rw [add_mulVec, dotProduct_add, h1, h2] at h3; linarith
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy_deriv t).continuousAt
  have hint : IntervalIntegrable (fun t ↦ -(y t ⬝ᵥ (S *ᵥ y t))) volume 0 T :=
    (hy_cont.dotProduct (continuous_const.matrix_mulVec hy_cont)).neg.intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hftc
  have hy0 : y 0 = v := by simp [y]
  rw [hy0] at hftc; linarith

end PrivateHelpers

/-! ### 1. GARE Definitions, Gains, and Closed-Loop Policy Evaluation -/

section GARECoreDefs
variable {n p q : Type*} [Fintype n] [Fintype p] [DecidableEq p] [Fintype q]

/-- The **generalized algebraic Riccati equation (GARE) residual**
`P * A + Aᵀ * P - P * (B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)) * P + Q`. -/
@[expose] noncomputable def gareResidual (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  P * A + Aᵀ * P - P * (B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)) * P + Q

/-- Definitional formula for `PaperLib.Matrix.gareResidual`. -/
theorem gareResidual_def (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    gareResidual A B₁ B₂ R Q γ P =
      P * A + Aᵀ * P - P * (B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)) * P + Q := rfl

/-- Entrywise formula for `PaperLib.Matrix.gareResidual`. -/
@[grind =] lemma gareResidual_apply (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (P : Matrix n n ℝ)
    (i j : n) :
    gareResidual A B₁ B₂ R Q γ P i j =
      (P * A + Aᵀ * P - P * (B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)) * P + Q) i j := rfl

/-- Symmetry preservation of `PaperLib.Matrix.gareResidual` when `R`, `Q`, and `P` are
symmetric. -/
theorem isSymm_gareResidual (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    {R : Matrix p p ℝ} {Q P : Matrix n n ℝ} (γ : ℝ)
    (hR : R.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (gareResidual A B₁ B₂ R Q γ P).IsSymm := by
  have hRinv : R⁻¹.IsSymm := hR.inv
  rw [gareResidual_def, IsSymm, transpose_add, transpose_sub, transpose_add]
  simp only [transpose_mul, transpose_sub, transpose_smul, transpose_transpose,
    hP.eq, hQ.eq, hRinv.eq, Matrix.mul_assoc]; abel

end GARECoreDefs

section GainDefs
variable {n p q : Type*} [Fintype n]

/-- Optimal state-feedback **control gain** `R⁻¹ * B₁ᵀ * P` associated with `P`. -/
@[expose] noncomputable def gareControlGain [Fintype p] [DecidableEq p]
    (B₁ : Matrix n p ℝ) (R : Matrix p p ℝ) (P : Matrix n n ℝ) : Matrix p n ℝ :=
  R⁻¹ * B₁ᵀ * P

/-- Definitional formula for `PaperLib.Matrix.gareControlGain`. -/
theorem gareControlGain_def [Fintype p] [DecidableEq p]
    (B₁ : Matrix n p ℝ) (R : Matrix p p ℝ) (P : Matrix n n ℝ) :
    gareControlGain B₁ R P = R⁻¹ * B₁ᵀ * P := rfl

/-- Entrywise formula for `PaperLib.Matrix.gareControlGain`. -/
@[grind =] lemma gareControlGain_apply [Fintype p] [DecidableEq p]
    (B₁ : Matrix n p ℝ) (R : Matrix p p ℝ) (P : Matrix n n ℝ) (i : p) (j : n) :
    gareControlGain B₁ R P i j = (R⁻¹ * B₁ᵀ * P) i j := rfl

/-- Optimal **disturbance gain** `(γ ^ 2)⁻¹ • (B₂ᵀ * P)` associated with `P` and `γ`. -/
@[expose] noncomputable def gareDisturbGain (B₂ : Matrix n q ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    Matrix q n ℝ := (γ ^ 2)⁻¹ • (B₂ᵀ * P)

/-- Definitional formula for `PaperLib.Matrix.gareDisturbGain`. -/
theorem gareDisturbGain_def (B₂ : Matrix n q ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    gareDisturbGain B₂ γ P = (γ ^ 2)⁻¹ • (B₂ᵀ * P) := rfl

/-- Entrywise formula for `PaperLib.Matrix.gareDisturbGain`. -/
@[grind =] lemma gareDisturbGain_apply (B₂ : Matrix n q ℝ) (γ : ℝ) (P : Matrix n n ℝ)
    (i : q) (j : n) :
    gareDisturbGain B₂ γ P i j = ((γ ^ 2)⁻¹ • (B₂ᵀ * P)) i j := rfl

end GainDefs

section PredDefs
variable {n p q : Type*} [Fintype n] [Fintype p] [DecidableEq p] [Fintype q]

/-- Closed-loop saddle-point drift matrix
`A - B₁ * gareControlGain B₁ R P + B₂ * gareDisturbGain B₂ γ P`. -/
@[expose] noncomputable def gareClosedLoop (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (γ : ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A - B₁ * gareControlGain B₁ R P + B₂ * gareDisturbGain B₂ γ P

/-- Definitional formula for `PaperLib.Matrix.gareClosedLoop`. -/
theorem gareClosedLoop_def (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (R : Matrix p p ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    gareClosedLoop A B₁ B₂ R γ P =
      A - B₁ * gareControlGain B₁ R P + B₂ * gareDisturbGain B₂ γ P := rfl

/-- Entrywise formula for `PaperLib.Matrix.gareClosedLoop`. -/
@[grind =] lemma gareClosedLoop_apply (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (γ : ℝ) (P : Matrix n n ℝ) (i j : n) :
    gareClosedLoop A B₁ B₂ R γ P i j =
      (A - B₁ * gareControlGain B₁ R P + B₂ * gareDisturbGain B₂ γ P) i j := rfl

/-- `P` is a **symmetric GARE solution** if `P.IsSymm` and `gareResidual A B₁ B₂ R Q γ P = 0`. -/
@[expose] def IsGARE (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (P : Matrix n n ℝ) : Prop :=
  P.IsSymm ∧ gareResidual A B₁ B₂ R Q γ P = 0

/-- Definitional unfolding of `PaperLib.Matrix.IsGARE`. -/
theorem isGARE_def (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ)
    (Q : Matrix n n ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    IsGARE A B₁ B₂ R Q γ P = (P.IsSymm ∧ gareResidual A B₁ B₂ R Q γ P = 0) := rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsGARE`. -/
@[grind =] lemma isGARE_iff {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ}
    {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ} :
    IsGARE A B₁ B₂ R Q γ P ↔ P.IsSymm ∧ gareResidual A B₁ B₂ R Q γ P = 0 := Iff.rfl

/-- `P` is a **stabilizing GARE solution** if `IsGARE A B₁ B₂ R Q γ P` and
`(gareClosedLoop A B₁ B₂ R γ P).IsHurwitzStable`. -/
@[expose] def IsStabilizingGARE [DecidableEq n] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ)
    (P : Matrix n n ℝ) : Prop :=
  IsGARE A B₁ B₂ R Q γ P ∧ (gareClosedLoop A B₁ B₂ R γ P).IsHurwitzStable

/-- Definitional unfolding of `PaperLib.Matrix.IsStabilizingGARE`. -/
theorem isStabilizingGARE_def [DecidableEq n] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (P : Matrix n n ℝ) :
    IsStabilizingGARE A B₁ B₂ R Q γ P =
      (IsGARE A B₁ B₂ R Q γ P ∧ (gareClosedLoop A B₁ B₂ R γ P).IsHurwitzStable) := rfl

/-- Equivalence characterization of `PaperLib.Matrix.IsStabilizingGARE`. -/
@[grind =] lemma isStabilizingGARE_iff [DecidableEq n] {A : Matrix n n ℝ}
    {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ}
    {γ : ℝ} {P : Matrix n n ℝ} :
    IsStabilizingGARE A B₁ B₂ R Q γ P ↔
      IsGARE A B₁ B₂ R Q γ P ∧ (gareClosedLoop A B₁ B₂ R γ P).IsHurwitzStable := Iff.rfl

end PredDefs

section ClosedLoopDefs
variable {n p q : Type*} [Fintype p]

/-- Closed-loop drift matrix `A - B₁ * K + B₂ * L`. -/
@[expose] def gameClosedLoopDrift [Fintype q] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (K : Matrix p n ℝ) (L : Matrix q n ℝ) : Matrix n n ℝ :=
  A - B₁ * K + B₂ * L

/-- Definitional formula for `PaperLib.Matrix.gameClosedLoopDrift`. -/
theorem gameClosedLoopDrift_def [Fintype q] (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (K : Matrix p n ℝ) (L : Matrix q n ℝ) :
    gameClosedLoopDrift A B₁ B₂ K L = A - B₁ * K + B₂ * L := rfl

/-- Entrywise formula for `PaperLib.Matrix.gameClosedLoopDrift`. -/
@[grind =] lemma gameClosedLoopDrift_apply [Fintype q] (A : Matrix n n ℝ)
    (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ) (K : Matrix p n ℝ) (L : Matrix q n ℝ) (i j : n) :
    gameClosedLoopDrift A B₁ B₂ K L i j = (A - B₁ * K + B₂ * L) i j := rfl

/-- Closed-loop stage-cost matrix `Q + Kᵀ * R * K`. -/
@[expose] def gameClosedLoopWeight (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (K : Matrix p n ℝ) :
    Matrix n n ℝ :=
  Q + Kᵀ * R * K

/-- Definitional formula for `PaperLib.Matrix.gameClosedLoopWeight`. -/
theorem gameClosedLoopWeight_def (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (K : Matrix p n ℝ) :
    gameClosedLoopWeight Q R K = Q + Kᵀ * R * K := rfl

/-- Entrywise formula for `PaperLib.Matrix.gameClosedLoopWeight`. -/
@[grind =] lemma gameClosedLoopWeight_apply (Q : Matrix n n ℝ) (R : Matrix p p ℝ)
    (K : Matrix p n ℝ) (i j : n) :
    gameClosedLoopWeight Q R K i j = (Q + Kᵀ * R * K) i j := rfl

/-- Symmetry preservation of `PaperLib.Matrix.gameClosedLoopWeight` when `Q` and `R` are
symmetric. -/
theorem isSymm_gameClosedLoopWeight {Q : Matrix n n ℝ} {R : Matrix p p ℝ} (K : Matrix p n ℝ)
    (hQ : Q.IsSymm) (hR : R.IsSymm) : (gameClosedLoopWeight Q R K).IsSymm := by
  rw [gameClosedLoopWeight_def, IsSymm, transpose_add]
  simp only [transpose_mul, transpose_transpose, hQ.eq, hR.eq, Matrix.mul_assoc]

end ClosedLoopDefs

section ResidualDefs
variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

/-- Closed-loop Lyapunov residual
`(A - B₁ * K + B₂ * L)ᵀ * P + P * (A - B₁ * K + B₂ * L) + (Q + Kᵀ * R * K) - γ^2 • (Lᵀ * L)`. -/
@[expose] def gameClosedLoopResidual (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (K : Matrix p n ℝ) (L : Matrix q n ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  (gameClosedLoopDrift A B₁ B₂ K L)ᵀ * P + P * gameClosedLoopDrift A B₁ B₂ K L +
    gameClosedLoopWeight Q R K - (γ ^ 2) • (Lᵀ * L)

/-- Definitional formula for `PaperLib.Matrix.gameClosedLoopResidual`. -/
theorem gameClosedLoopResidual_def (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (K : Matrix p n ℝ) (L : Matrix q n ℝ)
    (P : Matrix n n ℝ) :
    gameClosedLoopResidual A B₁ B₂ R Q γ K L P =
      (gameClosedLoopDrift A B₁ B₂ K L)ᵀ * P + P * gameClosedLoopDrift A B₁ B₂ K L +
        gameClosedLoopWeight Q R K - (γ ^ 2) • (Lᵀ * L) := rfl

/-- Entrywise formula for `PaperLib.Matrix.gameClosedLoopResidual`. -/
@[grind =] lemma gameClosedLoopResidual_apply (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (K : Matrix p n ℝ)
    (L : Matrix q n ℝ) (P : Matrix n n ℝ) (i j : n) :
    gameClosedLoopResidual A B₁ B₂ R Q γ K L P i j =
      ((gameClosedLoopDrift A B₁ B₂ K L)ᵀ * P + P * gameClosedLoopDrift A B₁ B₂ K L +
        gameClosedLoopWeight Q R K - (γ ^ 2) • (Lᵀ * L)) i j := rfl

/-- Symmetry preservation of `PaperLib.Matrix.gameClosedLoopResidual` when `R`, `Q`, and `P` are
symmetric. -/
theorem isSymm_gameClosedLoopResidual (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    {R : Matrix p p ℝ} {Q P : Matrix n n ℝ} (γ : ℝ) (K : Matrix p n ℝ) (L : Matrix q n ℝ)
    (hR : R.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (gameClosedLoopResidual A B₁ B₂ R Q γ K L P).IsSymm := by
  have hW := isSymm_gameClosedLoopWeight K hQ hR
  rw [gameClosedLoopResidual_def, IsSymm, transpose_sub, transpose_add, transpose_add]
  simp only [transpose_mul, transpose_smul, transpose_transpose, hP.eq, hW.eq]; abel

/-- Closed-loop Riccati residual for fixed control gain `K`:
`(A - B₁ * K)ᵀ * P + P * (A - B₁ * K) + (Q + Kᵀ * R * K) + (γ^2)⁻¹ • (P * B₂ * B₂ᵀ * P)`. -/
@[expose] noncomputable def closedLoopGareResidual (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  (A - B₁ * K)ᵀ * P + P * (A - B₁ * K) + gameClosedLoopWeight Q R K +
    (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P)

/-- Definitional formula for `PaperLib.Matrix.closedLoopGareResidual`. -/
theorem closedLoopGareResidual_def (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (K : Matrix p n ℝ) (P : Matrix n n ℝ) :
    closedLoopGareResidual A B₁ B₂ R Q γ K P =
      (A - B₁ * K)ᵀ * P + P * (A - B₁ * K) + gameClosedLoopWeight Q R K +
        (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P) := rfl

/-- Entrywise formula for `PaperLib.Matrix.closedLoopGareResidual`. -/
@[grind =] lemma closedLoopGareResidual_apply (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ)
    (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) (γ : ℝ) (K : Matrix p n ℝ)
    (P : Matrix n n ℝ) (i j : n) :
    closedLoopGareResidual A B₁ B₂ R Q γ K P i j =
      ((A - B₁ * K)ᵀ * P + P * (A - B₁ * K) + gameClosedLoopWeight Q R K +
        (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P)) i j := rfl

/-- Symmetry preservation of `PaperLib.Matrix.closedLoopGareResidual` when `R`, `Q`, and `P` are
symmetric. -/
theorem isSymm_closedLoopGareResidual (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    {R : Matrix p p ℝ} {Q P : Matrix n n ℝ} (γ : ℝ) (K : Matrix p n ℝ)
    (hR : R.IsSymm) (hQ : Q.IsSymm) (hP : P.IsSymm) :
    (closedLoopGareResidual A B₁ B₂ R Q γ K P).IsSymm := by
  have hW := isSymm_gameClosedLoopWeight K hQ hR
  rw [closedLoopGareResidual_def, IsSymm, transpose_add, transpose_add, transpose_add]
  simp only [transpose_mul, transpose_smul, transpose_transpose, hP.eq, hW.eq, Matrix.mul_assoc]
  abel

/-- At `L = gareDisturbGain B₂ γ P`, `gameClosedLoopResidual` equals `closedLoopGareResidual`. -/
theorem gameClosedLoopResidual_disturbGain_eq_closedLoopGareResidual (A : Matrix n n ℝ)
    (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ) (R : Matrix p p ℝ) (Q : Matrix n n ℝ) {γ : ℝ}
    (K : Matrix p n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) (hγ : γ ≠ 0) :
    gameClosedLoopResidual A B₁ B₂ R Q γ K (gareDisturbGain B₂ γ P) P =
      closedLoopGareResidual A B₁ B₂ R Q γ K P := by
  have hγ2 : γ ^ 2 ≠ 0 := pow_ne_zero 2 hγ
  have hL : (γ ^ 2) • ((gareDisturbGain B₂ γ P)ᵀ * gareDisturbGain B₂ γ P) =
      (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P) := by
    rw [gareDisturbGain_def, transpose_smul, transpose_mul, transpose_transpose, hP.eq,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_inv_cancel₀ hγ2, one_mul]
    simp only [Matrix.mul_assoc]
  have hB2L : B₂ * gareDisturbGain B₂ γ P = (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ * P) := by
    rw [gareDisturbGain_def, Matrix.mul_smul, Matrix.mul_assoc]
  have hB2Lt : (B₂ * gareDisturbGain B₂ γ P)ᵀ = (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ) := by
    rw [hB2L, transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hP.eq,
      Matrix.mul_assoc]
  rw [gameClosedLoopResidual_def, closedLoopGareResidual_def, gameClosedLoopDrift_def,
    transpose_add, add_mul, mul_add, hB2Lt, hB2L, hL, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.mul_assoc]; abel

/-- **Closed-loop GARE equivalence**: at `K = gareControlGain B₁ R P` and
`L = gareDisturbGain B₂ γ P`, `PaperLib.Matrix.gameClosedLoopResidual` reduces identically to
`PaperLib.Matrix.gareResidual`. -/
theorem gameClosedLoopResidual_optimal_eq_gareResidual [DecidableEq p] (A : Matrix n n ℝ)
    (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ) {R : Matrix p p ℝ} (Q : Matrix n n ℝ) {γ : ℝ}
    {P : Matrix n n ℝ} (hP : P.IsSymm) (hR : R.PosDef) (hγ : γ ≠ 0) :
    gameClosedLoopResidual A B₁ B₂ R Q γ (gareControlGain B₁ R P) (gareDisturbGain B₂ γ P) P =
      gareResidual A B₁ B₂ R Q γ P := by
  have hRinvSymm : R⁻¹.IsSymm := hR.isHermitian.isSymm.inv
  rw [gameClosedLoopResidual_disturbGain_eq_closedLoopGareResidual A B₁ B₂ R Q
    (gareControlGain B₁ R P) hP hγ, closedLoopGareResidual_def, gameClosedLoopWeight_def,
    gareResidual_def, gareControlGain_def]
  have hKt : (R⁻¹ * B₁ᵀ * P)ᵀ = P * B₁ * R⁻¹ := by
    rw [transpose_mul, transpose_mul, transpose_transpose, hP.eq, hRinvSymm.eq, Matrix.mul_assoc]
  have hKRK : (R⁻¹ * B₁ᵀ * P)ᵀ * R * (R⁻¹ * B₁ᵀ * P) = P * B₁ * R⁻¹ * B₁ᵀ * P := by
    rw [hKt]
    calc P * B₁ * R⁻¹ * R * (R⁻¹ * B₁ᵀ * P)
        = P * B₁ * (R⁻¹ * R) * R⁻¹ * B₁ᵀ * P := by simp only [Matrix.mul_assoc]
      _ = P * B₁ * R⁻¹ * B₁ᵀ * P := by rw [posDef_inv_mul hR, Matrix.mul_one]
  have hB1K : (B₁ * (R⁻¹ * B₁ᵀ * P))ᵀ * P = P * B₁ * R⁻¹ * B₁ᵀ * P := by
    rw [transpose_mul, hKt]
  have hPB1K : P * (B₁ * (R⁻¹ * B₁ᵀ * P)) = P * B₁ * R⁻¹ * B₁ᵀ * P := by
    simp only [Matrix.mul_assoc]
  rw [transpose_sub, sub_mul, mul_sub, hB1K, hPB1K, hKRK, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel

end ResidualDefs

/-! ### 2. Uniqueness and Hurwitz–Lyapunov Positivity -/

section UniquenessAndPositivity
variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

/-- **Closed-loop difference Sylvester identity** for two GARE solutions (`R.IsSymm`). -/
theorem gareClosedLoop_sub_sylvester_eq_zero [DecidableEq p] {A : Matrix n n ℝ}
    {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ}
    {P₁ P₂ : Matrix n n ℝ} (hR : R.IsSymm)
    (h₁ : IsGARE A B₁ B₂ R Q γ P₁) (h₂ : IsGARE A B₁ B₂ R Q γ P₂) :
    (gareClosedLoop A B₁ B₂ R γ P₁)ᵀ * (P₁ - P₂) +
      (P₁ - P₂) * gareClosedLoop A B₁ B₂ R γ P₂ = 0 := by
  obtain ⟨hP₁, hres₁⟩ := h₁; obtain ⟨_, hres₂⟩ := h₂
  set W : Matrix n n ℝ := B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)
  have hW : W.IsSymm := by
    rw [IsSymm, transpose_sub, transpose_smul, transpose_mul, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, hR.inv.eq, ← Matrix.mul_assoc]
  have hr₁ : P₁ * A + Aᵀ * P₁ - P₁ * W * P₁ + Q = 0 := by
    simpa only [gareResidual_def, W, Matrix.mul_assoc] using hres₁
  have hr₂ : P₂ * A + Aᵀ * P₂ - P₂ * W * P₂ + Q = 0 := by
    simpa only [gareResidual_def, W, Matrix.mul_assoc] using hres₂
  have hcl_eq : ∀ P : Matrix n n ℝ, gareClosedLoop A B₁ B₂ R γ P = A - W * P := fun P ↦ by
    rw [gareClosedLoop_def, gareControlGain_def, gareDisturbGain_def]
    simp only [W, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel
  rw [hcl_eq P₁, hcl_eq P₂, transpose_sub, transpose_mul, hP₁.eq, hW.eq]
  calc (Aᵀ - P₁ * W) * (P₁ - P₂) + (P₁ - P₂) * (A - W * P₂)
      = (P₁ * A + Aᵀ * P₁ - P₁ * W * P₁ + Q) - (P₂ * A + Aᵀ * P₂ - P₂ * W * P₂ + Q) := by
          noncomm_ring
    _ = 0 := by rw [hr₁, hr₂, sub_self]

/-- **Uniqueness of stabilizing GARE solutions** when `R.IsSymm`. -/
theorem eq_of_isStabilizingGARE [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ}
    {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ}
    {P₁ P₂ : Matrix n n ℝ} (hR : R.IsSymm)
    (h₁ : IsStabilizingGARE A B₁ B₂ R Q γ P₁) (h₂ : IsStabilizingGARE A B₁ B₂ R Q γ P₂) :
    P₁ = P₂ := by
  have hsylv := gareClosedLoop_sub_sylvester_eq_zero hR h₁.1 h₂.1
  set A₁ := gareClosedLoop A B₁ B₂ R γ P₁; set A₂ := gareClosedLoop A B₁ B₂ R γ P₂; set D := P₁ - P₂
  open scoped _root_.Matrix.Norms.L2Operator in
  let Φ : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • A₁ᵀ) * D * NormedSpace.exp (t • A₂)
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ 0 t := fun t ↦ by
    open scoped _root_.Matrix.Norms.L2Operator in
    have hd₁ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₁ᵀ))
        (NormedSpace.exp (t • A₁ᵀ) * A₁ᵀ) t := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const A₁ᵀ t
    open scoped _root_.Matrix.Norms.L2Operator in
    have hd₂ : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A₂))
        (A₂ * NormedSpace.exp (t • A₂)) t := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A₂ t
    refine (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul hd₁ (hasDerivAt_matrix_const D t)) hd₂).congr_deriv ?_
    have hmid : (NormedSpace.exp (t • A₁ᵀ) * A₁ᵀ * D + NormedSpace.exp (t • A₁ᵀ) * 0) *
          NormedSpace.exp (t • A₂) + NormedSpace.exp (t • A₁ᵀ) * D *
          (A₂ * NormedSpace.exp (t • A₂)) =
        NormedSpace.exp (t • A₁ᵀ) * (A₁ᵀ * D + D * A₂) * NormedSpace.exp (t • A₂) := by noncomm_ring
    rw [hmid, hsylv, Matrix.mul_zero, Matrix.zero_mul]
  have hΦ_const : ∀ t : ℝ, Φ t = D := fun t ↦ by
    simpa [Φ] using is_const_of_deriv_eq_zero (fun s ↦ (hΦ_deriv s).differentiableAt)
      (fun s ↦ (hΦ_deriv s).deriv) t 0
  have hΦ_lim : Tendsto Φ atTop (𝓝 0) := by
    simpa [Φ, Matrix.zero_mul, Matrix.mul_zero] using
      (h₁.2.transpose.tendsto_exp_smul_atTop_zero.mul tendsto_const_nhds).mul
        h₂.2.tendsto_exp_smul_atTop_zero
  exact sub_eq_zero.mp (tendsto_const_nhds_iff.mp (hΦ_lim.congr hΦ_const))

/-- **Hurwitz–Lyapunov positive semidefiniteness**: if `M` is Hurwitz stable, `X` is symmetric,
`S` is positive semidefinite, and `Mᵀ * X + X * M = -S`, then `X.PosSemidef`. -/
theorem posSemidef_of_isHurwitzStable_lyapunov [DecidableEq n] {M X S : Matrix n n ℝ}
    (hM : M.IsHurwitzStable) (hX : X.IsSymm) (hS : S.PosSemidef)
    (hlyap : Mᵀ * X + X * M = -S) : X.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr hX, fun v ↦ ?_⟩
  rw [star_trivial]
  refine le_of_tendsto (tendsto_quadForm_atTop_zero X (tendsto_exp_smul_mulVec_zero hM v)) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have heq := lyapunov_quadForm_integral_eq hX hlyap v T
  have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
      (NormedSpace.exp (t • M) *ᵥ v) ⬝ᵥ (S *ᵥ (NormedSpace.exp (t • M) *ᵥ v)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ posSemidef_quad_nonneg hS _
  linarith

/-- **Hurwitz–Lyapunov positive definiteness**: if `M` is Hurwitz stable, `X` is symmetric,
`S` is positive definite, and `Mᵀ * X + X * M = -S`, then `X.PosDef`. -/
theorem posDef_of_isHurwitzStable_lyapunov [DecidableEq n] {M X S : Matrix n n ℝ}
    (hM : M.IsHurwitzStable) (hX : X.IsSymm) (hS : S.PosDef)
    (hlyap : Mᵀ * X + X * M = -S) : X.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hX) fun v hv ↦ ?_
  rw [star_trivial]
  let y : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • M) *ᵥ v
  let φ : ℝ → ℝ := fun t ↦ y t ⬝ᵥ (S *ᵥ y t)
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_mulVec M v t).continuousAt
  have hφ_cont : Continuous φ := hy_cont.dotProduct (continuous_const.matrix_mulVec hy_cont)
  have hφ0_pos : 0 < φ 0 := by
    have hy0 : y 0 = v := by simp [y]
    simpa [φ, hy0, star_trivial] using hS.dotProduct_mulVec_pos hv
  have hI1_pos : 0 < ∫ t in (0 : ℝ)..1, φ t := by
    simpa using intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hφ_cont.continuousOn
      (fun t _ ↦ posSemidef_quad_nonneg hS.posSemidef (y t)) ⟨0, ⟨le_rfl, zero_le_one⟩, hφ0_pos⟩
  have hlim_q : Tendsto (fun T : ℝ ↦ y T ⬝ᵥ (X *ᵥ y T) + ∫ t in (0 : ℝ)..1, φ t)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, φ t)) := by
    have hq := tendsto_quadForm_atTop_zero X (tendsto_exp_smul_mulVec_zero hM v)
    simpa only [y, zero_add] using hq.add tendsto_const_nhds
  have hge : ∫ t in (0 : ℝ)..1, φ t ≤ v ⬝ᵥ (X *ᵥ v) := by
    refine le_of_tendsto hlim_q ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have heq := lyapunov_quadForm_integral_eq hX hlyap v T
    have hsplit : (∫ t in (0 : ℝ)..T, φ t) = (∫ t in (0 : ℝ)..1, φ t) + ∫ t in (1 : ℝ)..T, φ t :=
      (intervalIntegral.integral_add_adjacent_intervals (hφ_cont.intervalIntegrable 0 1)
        (hφ_cont.intervalIntegrable 1 T)).symm
    have htail : 0 ≤ ∫ t in (1 : ℝ)..T, φ t :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ posSemidef_quad_nonneg hS.posSemidef (y t)
    dsimp only [y, φ] at hsplit htail ⊢; linarith
  exact lt_of_lt_of_le hI1_pos hge

/-- **Positive definiteness of GARE solutions under control-closed-loop Hurwitz stability**:
if `P` solves `IsGARE A B₁ B₂ R Q γ P` with `R.PosDef`, `Q.PosDef`, and
`(A - B₁ * gareControlGain B₁ R P).IsHurwitzStable`, then `P.PosDef`. -/
theorem posDef_of_isGARE_of_controlClosedLoop_isHurwitzStable [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ}
    {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ} (hP : IsGARE A B₁ B₂ R Q γ P)
    (hctrl : (A - B₁ * gareControlGain B₁ R P).IsHurwitzStable)
    (hR : R.PosDef) (hQ : Q.PosDef) : P.PosDef := by
  obtain ⟨hPsymm, hres⟩ := hP
  set K := gareControlGain B₁ R P
  set S : Matrix n n ℝ := Q + Kᵀ * R * K + (γ ^ 2)⁻¹ • ((B₂ᵀ * P)ᵀ * (B₂ᵀ * P))
  have hKt : Kᵀ = P * B₁ * R⁻¹ := by
    rw [show K = gareControlGain B₁ R P from rfl, gareControlGain_def, transpose_mul, transpose_mul,
      transpose_transpose, hPsymm.eq, hR.isHermitian.isSymm.inv.eq, Matrix.mul_assoc]
  have hKRK : Kᵀ * R * K = P * B₁ * R⁻¹ * B₁ᵀ * P := by
    rw [hKt, show K = gareControlGain B₁ R P from rfl, gareControlGain_def]
    calc P * B₁ * R⁻¹ * R * (R⁻¹ * B₁ᵀ * P)
        = P * B₁ * (R⁻¹ * R) * R⁻¹ * B₁ᵀ * P := by simp only [Matrix.mul_assoc]
      _ = P * B₁ * R⁻¹ * B₁ᵀ * P := by rw [posDef_inv_mul hR, Matrix.mul_one]
  have hB2P : (B₂ᵀ * P)ᵀ * (B₂ᵀ * P) = P * B₂ * B₂ᵀ * P := by
    rw [transpose_mul, transpose_transpose, hPsymm.eq]; simp only [Matrix.mul_assoc]
  have hlyap : (A - B₁ * K)ᵀ * P + P * (A - B₁ * K) = -S := by
    have hgare : P * A + Aᵀ * P - P * B₁ * R⁻¹ * B₁ᵀ * P +
        (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P) + Q = 0 := by
      rw [gareResidual_def, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
        smul_mul_assoc] at hres
      simp only [Matrix.mul_assoc] at hres ⊢
      rw [← hres]; abel
    have h1 : (B₁ * K)ᵀ * P = P * B₁ * R⁻¹ * B₁ᵀ * P := by
      rw [transpose_mul, hKt]
    have h2 : P * (B₁ * K) = P * B₁ * R⁻¹ * B₁ᵀ * P := by
      simp only [K, gareControlGain_def, Matrix.mul_assoc]
    rw [transpose_sub, sub_mul, mul_sub, h1, h2]
    dsimp only [S]
    rw [hKRK, hB2P]
    calc Aᵀ * P - P * B₁ * R⁻¹ * B₁ᵀ * P + (P * A - P * B₁ * R⁻¹ * B₁ᵀ * P)
        = (P * A + Aᵀ * P - P * B₁ * R⁻¹ * B₁ᵀ * P + (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P) + Q) -
            (Q + P * B₁ * R⁻¹ * B₁ᵀ * P + (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P)) := by abel
      _ = -(Q + P * B₁ * R⁻¹ * B₁ᵀ * P + (γ ^ 2)⁻¹ • (P * B₂ * B₂ᵀ * P)) := by
            rw [hgare, zero_sub]
  have hKRK_psd : (Kᵀ * R * K).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same K
  have hB2_psd : ((γ ^ 2)⁻¹ • ((B₂ᵀ * P)ᵀ * (B₂ᵀ * P))).PosSemidef := by
    have h0 : ((B₂ᵀ * P)ᵀ * (B₂ᵀ * P)).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (B₂ᵀ * P)
    exact h0.smul (inv_nonneg.mpr (sq_nonneg γ))
  exact posDef_of_isHurwitzStable_lyapunov hctrl hPsymm
    ((hQ.add_posSemidef hKRK_psd).add_posSemidef hB2_psd) hlyap

/-- **Positive definiteness of admissible stabilizing GARE solutions**: if
`IsStabilizingGARE A B₁ B₂ R Q γ P`, `(A - B₁ * gareControlGain B₁ R P).IsHurwitzStable`,
`R.PosDef`, and `Q.PosDef`, then `P.PosDef`. -/
theorem posDef_of_isStabilizingGARE [DecidableEq n] [DecidableEq p] {A : Matrix n n ℝ}
    {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ}
    {P : Matrix n n ℝ} (hP : IsStabilizingGARE A B₁ B₂ R Q γ P)
    (hctrl : (A - B₁ * gareControlGain B₁ R P).IsHurwitzStable)
    (hR : R.PosDef) (hQ : Q.PosDef) : P.PosDef :=
  posDef_of_isGARE_of_controlClosedLoop_isHurwitzStable hP.1 hctrl hR hQ

/-- **Positive definiteness of stabilizing GARE solutions when the quadratic Riccati weight is
positive semidefinite**: if `IsStabilizingGARE A B₁ B₂ R Q γ P`, `Q.PosDef`, and
`(B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)).PosSemidef`, then `P.PosDef`. -/
theorem posDef_of_isStabilizingGARE_of_posSemidef_quad [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ}
    {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ} (hP : IsStabilizingGARE A B₁ B₂ R Q γ P)
    (hQ : Q.PosDef) (hW : (B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)).PosSemidef) : P.PosDef := by
  obtain ⟨⟨hPsymm, hres⟩, hHurw⟩ := hP
  set W : Matrix n n ℝ := B₁ * R⁻¹ * B₁ᵀ - (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)
  have hWsymm : W.IsSymm := isHermitian_iff_isSymm.mp hW.isHermitian
  have hAcl : gareClosedLoop A B₁ B₂ R γ P = A - W * P := by
    rw [gareClosedLoop_def, gareControlGain_def, gareDisturbGain_def]
    simp only [W, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]; abel
  have hlyap : (gareClosedLoop A B₁ B₂ R γ P)ᵀ * P + P * gareClosedLoop A B₁ B₂ R γ P =
      -(Q + Pᵀ * W * P) := by
    have hgare : P * A + Aᵀ * P - P * W * P + Q = 0 := by
      simpa only [gareResidual_def, W, Matrix.mul_assoc] using hres
    rw [hAcl, transpose_sub, transpose_mul, hPsymm.eq, hWsymm.eq]
    calc (Aᵀ - P * W) * P + P * (A - W * P)
        = (P * A + Aᵀ * P - P * W * P + Q) - (Q + P * W * P) := by noncomm_ring
      _ = -(Q + P * W * P) := by rw [hgare, zero_sub]
  have hPWP : (Pᵀ * W * P).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hW.conjTranspose_mul_mul_same P
  exact posDef_of_isHurwitzStable_lyapunov hHurw hPsymm (hQ.add_posSemidef hPWP) hlyap

/-- **Hypothesis-sharpness counterexample to unconditional positivity of stabilizing GARE
solutions**: on `Fin 2`, `A = 2 • 1`, `B₁ = 1`, `B₂ = 2 • 1`, `R = 1`, `Q = 1`, `γ = 1` satisfy
`R.PosDef`, `Q.PosDef`, `0 < γ`, and `IsStabilizingGARE ... (-1)`, yet
`¬ (-1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef`. -/
theorem not_posDef_of_isStabilizingGARE_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 1; let B₂ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
    R.PosDef ∧ Q.PosDef ∧ (0 : ℝ) < 1 ∧ IsStabilizingGARE A B₁ B₂ R Q 1 P ∧ ¬ P.PosDef := by
  intro A B₁ B₂ R Q P
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, zero_lt_one, ⟨⟨isSymm_one.neg, ?_⟩, ?_⟩, ?_⟩
  · rw [gareResidual_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, Q, P] <;> norm_num
  · rw [show gareClosedLoop A B₁ B₂ R 1 P = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [gareClosedLoop_def, gareControlGain_def, gareDisturbGain_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, P] <;> norm_num,
      isHurwitzStable_smul_one_iff]; norm_num
  · intro hpd
    have hpos : (0 : ℝ) < (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ (P *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) := by
      simpa [star_trivial] using hpd.dotProduct_mulVec_pos (x := fun _ : Fin 2 ↦ (1 : ℝ))
        (fun h ↦ one_ne_zero (congr_fun h 0))
    have hval : (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ (P *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) = -2 := by
      simp [P, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    linarith

end UniquenessAndPositivity

/-! ### 3. Infinite-Horizon Two-Player Zero-Sum LQ Differential Game Saddle Point -/

section DifferentialGameSaddlePoint
variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

/-- Finite-horizon two-player zero-sum LQ game cost on `[0, T]` with GARE weights `(Q, R, γ)`:
`∫ t in 0..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) - γ ^ 2 * (w t ⬝ᵥ w t))`. -/
@[expose] noncomputable def gareGameCost (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ) (T : ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (w : ℝ → q → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) - γ ^ 2 * (w t ⬝ᵥ w t))

/-- Definitional formula for `PaperLib.Matrix.gareGameCost`. -/
theorem gareGameCost_def (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ) (T : ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (w : ℝ → q → ℝ) :
    gareGameCost Q R γ T x u w =
      ∫ t in (0 : ℝ)..T, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) - γ ^ 2 * (w t ⬝ᵥ w t)) := rfl

@[simp, grind =] lemma gareGameCost_zero (Q : Matrix n n ℝ) (R : Matrix p p ℝ) (γ : ℝ)
    (x : ℝ → n → ℝ) (u : ℝ → p → ℝ) (w : ℝ → q → ℝ) :
    gareGameCost Q R γ 0 x u w = 0 := by simp [gareGameCost_def]

section WithDecidablePGame
variable [DecidableEq p]

/-- **Pointwise along-trajectory GARE completion of squares** along
`HasDerivAt x (A *ᵥ x t + B₁ *ᵥ u t + B₂ *ᵥ w t) t`. -/
theorem hasDerivAt_quadForm_gare (A : Matrix n n ℝ) (B₁ : Matrix n p ℝ) (B₂ : Matrix n q ℝ)
    (Q : Matrix n n ℝ) {R : Matrix p p ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : P.IsSymm) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {u : ℝ → p → ℝ} {w : ℝ → q → ℝ} {t : ℝ}
    (hx : HasDerivAt x (A *ᵥ x t + B₁ *ᵥ u t + B₂ *ᵥ w t) t) :
    HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
      (x t ⬝ᵥ (gareResidual A B₁ B₂ R Q γ P *ᵥ x t) -
        (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) - γ ^ 2 * (w t ⬝ᵥ w t)) +
        ((u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ
            (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t)) -
          γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
            (w t - gareDisturbGain B₂ γ P *ᵥ x t)))) t := by
  refine (hasDerivAt_quadForm_const hP hx).congr_deriv ?_
  set xt := x t; set ut := u t; set wt := w t
  set Kx := gareControlGain B₁ R P *ᵥ xt; set Lx := gareDisturbGain B₂ γ P *ᵥ xt
  have hRKx : R *ᵥ Kx = B₁ᵀ *ᵥ (P *ᵥ xt) := by
    simp only [Kx, gareControlGain_def, mulVec_mulVec, ← Matrix.mul_assoc, posDef_mul_inv hR,
      Matrix.one_mul]
  have hcross_u : ut ⬝ᵥ (R *ᵥ Kx) = (B₁ *ᵥ ut) ⬝ᵥ (P *ᵥ xt) := by
    rw [hRKx, dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm]
  have hquad_u : Kx ⬝ᵥ (R *ᵥ Kx) = xt ⬝ᵥ ((P * (B₁ * R⁻¹ * B₁ᵀ) * P) *ᵥ xt) := by
    rw [hRKx]; dsimp only [Kx]
    rw [gareControlGain_def, dotProduct_comm _ (B₁ᵀ *ᵥ (P *ᵥ xt)), transpose_mulVec_dotProduct,
      dotProduct_comm, dotProduct_mulVec_symm hP]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hu_sq : (ut + Kx) ⬝ᵥ (R *ᵥ (ut + Kx)) =
      ut ⬝ᵥ (R *ᵥ ut) + 2 * ((B₁ *ᵥ ut) ⬝ᵥ (P *ᵥ xt)) +
        xt ⬝ᵥ ((P * (B₁ * R⁻¹ * B₁ᵀ) * P) *ᵥ xt) := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_mulVec_symm hR.isHermitian.isSymm Kx ut, hcross_u, hquad_u]; ring
  have hγLx : (γ ^ 2) • Lx = B₂ᵀ *ᵥ (P *ᵥ xt) := by
    rw [show Lx = (γ ^ 2)⁻¹ • (B₂ᵀ *ᵥ (P *ᵥ xt)) by
      simp only [Lx, gareDisturbGain_def, smul_mulVec, mulVec_mulVec]]
    rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hγ), one_smul]
  have hcross_w : γ ^ 2 * (wt ⬝ᵥ Lx) = (B₂ *ᵥ wt) ⬝ᵥ (P *ᵥ xt) := by
    rw [← smul_eq_mul, ← dotProduct_smul, hγLx, dotProduct_comm, transpose_mulVec_dotProduct,
      dotProduct_comm]
  have hquad_w : γ ^ 2 * (Lx ⬝ᵥ Lx) = xt ⬝ᵥ ((P * ((γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)) * P) *ᵥ xt) := by
    rw [← smul_eq_mul, ← dotProduct_smul, hγLx]; dsimp only [Lx]
    rw [gareDisturbGain_def, smul_mulVec, dotProduct_comm _ (B₂ᵀ *ᵥ (P *ᵥ xt)),
      transpose_mulVec_dotProduct, dotProduct_comm, dotProduct_mulVec_symm hP]
    simp only [mul_smul_comm, smul_mul_assoc, mulVec_smul, smul_mulVec, dotProduct_smul,
      mulVec_mulVec, Matrix.mul_assoc]
  have hw_sq : γ ^ 2 * ((wt - Lx) ⬝ᵥ (wt - Lx)) =
      γ ^ 2 * (wt ⬝ᵥ wt) - 2 * ((B₂ *ᵥ wt) ⬝ᵥ (P *ᵥ xt)) +
        xt ⬝ᵥ ((P * ((γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)) * P) *ᵥ xt) := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm Lx wt, mul_sub, mul_sub,
      mul_sub, hcross_w, hquad_w]; ring
  have hPA : xt ⬝ᵥ ((P * A) *ᵥ xt) = (A *ᵥ xt) ⬝ᵥ (P *ᵥ xt) := by
    rw [← mulVec_mulVec, dotProduct_mulVec_symm hP]
  have hAtP : xt ⬝ᵥ ((Aᵀ * P) *ᵥ xt) = (A *ᵥ xt) ⬝ᵥ (P *ᵥ xt) := by
    rw [← mulVec_mulVec, dotProduct_comm xt _, transpose_mulVec_dotProduct, dotProduct_comm]
  rw [gareResidual_def, Matrix.mul_sub, Matrix.sub_mul, add_mulVec, sub_mulVec, add_mulVec,
    sub_mulVec, dotProduct_add, dotProduct_sub, dotProduct_add, dotProduct_sub, hPA, hAtP,
    hu_sq, hw_sq, add_dotProduct, add_dotProduct]; ring

/-- **Finite-horizon `[0, T]` integral completion of squares along a GARE solution**. -/
theorem gareGameCost_eq_completion_of_squares {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsGARE A B₁ B₂ R Q γ P) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {u : ℝ → p → ℝ} {w : ℝ → q → ℝ} {T : ℝ}
    (hx : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B₁ *ᵥ u t + B₂ *ᵥ w t) t)
    (hint_cost : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) - γ ^ 2 * (w t ⬝ᵥ w t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦
        (u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t)) -
          γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
            (w t - gareDisturbGain B₂ γ P *ᵥ x t))) volume 0 T) :
    gareGameCost Q R γ T x u w =
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) +
        ∫ t in (0 : ℝ)..T,
          ((u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t)) -
            γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
              (w t - gareDisturbGain B₂ γ P *ᵥ x t))) := by
  obtain ⟨hPsymm, hres0⟩ := hP
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ x τ ⬝ᵥ (P *ᵥ x τ))
        (((u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t)) -
            γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
              (w t - gareDisturbGain B₂ γ P *ᵥ x t))) -
          (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) - γ ^ 2 * (w t ⬝ᵥ w t))) t := fun t ht ↦ by
    have hd := hasDerivAt_quadForm_gare A B₁ B₂ Q hPsymm hR hγ (hx t ht)
    rw [hres0, zero_mulVec, dotProduct_zero, zero_sub] at hd
    exact hd.congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_res.sub hint_cost)
  rw [intervalIntegral.integral_sub hint_res hint_cost] at hftc
  rw [gareGameCost_def]; linarith

/-- **Infinite-horizon saddle-point value under optimal GARE feedback**: along
`x t = exp (t • gareClosedLoop ...) *ᵥ x₀` with `u* t = -(K* *ᵥ x t)` and `w* t = L* *ᵥ x t`,
the finite-horizon cost tends to `x₀ ⬝ᵥ (P *ᵥ x₀)` as `T → +∞`. -/
theorem tendsto_gareGameCost_of_feedback [DecidableEq n] {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsStabilizingGARE A B₁ B₂ R Q γ P) (hR : R.PosDef) (hγ : γ ≠ 0) (x₀ : n → ℝ) :
    let x : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • gareClosedLoop A B₁ B₂ R γ P) *ᵥ x₀
    Tendsto (fun T : ℝ ↦ gareGameCost Q R γ T x
        (fun t ↦ -(gareControlGain B₁ R P *ᵥ x t)) (fun t ↦ gareDisturbGain B₂ γ P *ᵥ x t))
      atTop (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
  intro x
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (A *ᵥ x t + B₁ *ᵥ (-(gareControlGain B₁ R P *ᵥ x t)) +
        B₂ *ᵥ (gareDisturbGain B₂ γ P *ᵥ x t)) t := fun t ↦ by
    refine (hasDerivAt_exp_smul_mulVec (gareClosedLoop A B₁ B₂ R γ P) x₀ t).congr_deriv ?_
    simp only [x, gareClosedLoop_def, sub_eq_add_neg, Matrix.add_mul, Matrix.neg_mul,
      Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hx_cont : Continuous x :=
    continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hcost_eq : ∀ T : ℝ, gareGameCost Q R γ T x (fun t ↦ -(gareControlGain B₁ R P *ᵥ x t))
        (fun t ↦ gareDisturbGain B₂ γ P *ᵥ x t) = x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T) := fun T ↦ by
    have hint_cost : IntervalIntegrable
        (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) +
          (-(gareControlGain B₁ R P *ᵥ x t)) ⬝ᵥ (R *ᵥ (-(gareControlGain B₁ R P *ᵥ x t))) -
          γ ^ 2 * ((gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ (gareDisturbGain B₂ γ P *ᵥ x t)))
        volume 0 T := by
      have hc1 := hx_cont.dotProduct ((continuous_const (y := Q)).matrix_mulVec hx_cont)
      have hu := ((continuous_const (y := gareControlGain B₁ R P)).matrix_mulVec hx_cont).neg
      have hw := (continuous_const (y := gareDisturbGain B₂ γ P)).matrix_mulVec hx_cont
      exact ((hc1.add (hu.dotProduct ((continuous_const (y := R)).matrix_mulVec hu))).sub
        (continuous_const.mul (hw.dotProduct hw))).intervalIntegrable 0 T
    have hcomp := gareGameCost_eq_completion_of_squares hP.1 hR hγ (fun t _ ↦ hx_deriv t)
      hint_cost (by simp)
    have hx0 : x 0 = x₀ := by simp [x]
    simpa [hx0] using hcomp
  have hlim : Tendsto (fun T : ℝ ↦ x₀ ⬝ᵥ (P *ᵥ x₀) - x T ⬝ᵥ (P *ᵥ x T))
      atTop (𝓝 (x₀ ⬝ᵥ (P *ᵥ x₀))) := by
    have h0 := tendsto_sub_quadForm_atTop P (tendsto_exp_smul_mulVec_zero hP.2 x₀)
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] using h0
  exact hlim.congr fun T ↦ (hcost_eq T).symm

/-- **Finite-horizon upper saddle inequality under optimal control feedback**: when `0 ≤ T` and
`u t = -(gareControlGain B₁ R P *ᵥ x t)`, any disturbance `w` yields cost at most
`x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T)`. -/
theorem gareGameCost_le_of_controlFeedback {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsGARE A B₁ B₂ R Q γ P) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {w : ℝ → q → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt x (A *ᵥ x t + B₁ *ᵥ (-(gareControlGain B₁ R P *ᵥ x t)) + B₂ *ᵥ w t) t)
    (hint_cost : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) +
        (-(gareControlGain B₁ R P *ᵥ x t)) ⬝ᵥ (R *ᵥ (-(gareControlGain B₁ R P *ᵥ x t))) -
        γ ^ 2 * (w t ⬝ᵥ w t)) volume 0 T)
    (hint_res_w : IntervalIntegrable
      (fun t ↦ (w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
        (w t - gareDisturbGain B₂ γ P *ᵥ x t)) volume 0 T) :
    gareGameCost Q R γ T x (fun t ↦ -(gareControlGain B₁ R P *ᵥ x t)) w ≤
      x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) := by
  have hint_res : IntervalIntegrable
      (fun t ↦
        (-(gareControlGain B₁ R P *ᵥ x t) + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ
            (R *ᵥ (-(gareControlGain B₁ R P *ᵥ x t) + gareControlGain B₁ R P *ᵥ x t)) -
          γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
            (w t - gareDisturbGain B₂ γ P *ᵥ x t))) volume 0 T := by
    have heq : (fun t ↦
        (-(gareControlGain B₁ R P *ᵥ x t) + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ
            (R *ᵥ (-(gareControlGain B₁ R P *ᵥ x t) + gareControlGain B₁ R P *ᵥ x t)) -
          γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
            (w t - gareDisturbGain B₂ γ P *ᵥ x t))) =
        (-fun t ↦ γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
          (w t - gareDisturbGain B₂ γ P *ᵥ x t))) :=
      funext fun t ↦ by simp only [Pi.neg_apply, neg_add_cancel, zero_dotProduct, zero_sub]
    exact heq ▸ (hint_res_w.const_mul (γ ^ 2)).neg
  rw [gareGameCost_eq_completion_of_squares hP hR hγ hx hint_cost hint_res]
  simp only [neg_add_cancel, zero_dotProduct, zero_sub, intervalIntegral.integral_neg]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T,
      γ ^ 2 * ((w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
        (w t - gareDisturbGain B₂ γ P *ᵥ x t)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦
      mul_nonneg (sq_nonneg γ) (Matrix.dotProduct_self_nonneg _)
  linarith

/-- **Finite-horizon upper saddle bound when `P.PosSemidef`**: under optimal control feedback,
the `[0, T]` game cost is at most `x 0 ⬝ᵥ (P *ᵥ x 0)`. -/
theorem gareGameCost_le_of_controlFeedback_posSemidef {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsGARE A B₁ B₂ R Q γ P) (hPpsd : P.PosSemidef) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {w : ℝ → q → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt x (A *ᵥ x t + B₁ *ᵥ (-(gareControlGain B₁ R P *ᵥ x t)) + B₂ *ᵥ w t) t)
    (hint_cost : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) +
        (-(gareControlGain B₁ R P *ᵥ x t)) ⬝ᵥ (R *ᵥ (-(gareControlGain B₁ R P *ᵥ x t))) -
        γ ^ 2 * (w t ⬝ᵥ w t)) volume 0 T)
    (hint_res_w : IntervalIntegrable
      (fun t ↦ (w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
        (w t - gareDisturbGain B₂ γ P *ᵥ x t)) volume 0 T) :
    gareGameCost Q R γ T x (fun t ↦ -(gareControlGain B₁ R P *ᵥ x t)) w ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
  have hle := gareGameCost_le_of_controlFeedback hP hR hγ hT hx hint_cost hint_res_w
  have hTnn : 0 ≤ x T ⬝ᵥ (P *ᵥ x T) := posSemidef_quad_nonneg hPpsd (x T)
  linarith

/-- **Infinite-horizon upper saddle inequality under optimal control feedback**: if `x T → 0`
and the `[0, T]` cost converges to `J` as `T → +∞`, then `J ≤ x 0 ⬝ᵥ (P *ᵥ x 0)`. -/
theorem lim_gareGameCost_le_of_controlFeedback {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsGARE A B₁ B₂ R Q γ P) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {w : ℝ → q → ℝ} {J : ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt x (A *ᵥ x t + B₁ *ᵥ (-(gareControlGain B₁ R P *ᵥ x t)) + B₂ *ᵥ w t) t)
    (hint_cost : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) +
        (-(gareControlGain B₁ R P *ᵥ x t)) ⬝ᵥ (R *ᵥ (-(gareControlGain B₁ R P *ᵥ x t))) -
        γ ^ 2 * (w t ⬝ᵥ w t)) volume 0 T)
    (hint_res_w : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ (w t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
        (w t - gareDisturbGain B₂ γ P *ᵥ x t)) volume 0 T)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hJ : Tendsto (fun T : ℝ ↦ gareGameCost Q R γ T x (fun t ↦ -(gareControlGain B₁ R P *ᵥ x t)) w)
      atTop (𝓝 J)) :
    J ≤ x 0 ⬝ᵥ (P *ᵥ x 0) := by
  refine le_of_tendsto_of_tendsto hJ (tendsto_sub_quadForm_atTop P hx_lim) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact gareGameCost_le_of_controlFeedback hP hR hγ hT
    (fun t ht ↦ hx t (uIcc_of_le hT ▸ ht).1) (hint_cost T hT) (hint_res_w T hT)

/-- **Finite-horizon lower saddle inequality under optimal disturbance feedback**: when `0 ≤ T` and
`w t = gareDisturbGain B₂ γ P *ᵥ x t`, any control `u` incurs cost at least
`x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T)`. -/
theorem le_gareGameCost_of_disturbFeedback {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsGARE A B₁ B₂ R Q γ P) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {u : ℝ → p → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hx : ∀ t ∈ uIcc (0 : ℝ) T,
      HasDerivAt x (A *ᵥ x t + B₁ *ᵥ u t + B₂ *ᵥ (gareDisturbGain B₂ γ P *ᵥ x t)) t)
    (hint_cost : IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) -
        γ ^ 2 * ((gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ (gareDisturbGain B₂ γ P *ᵥ x t))) volume 0 T)
    (hint_res_u : IntervalIntegrable
      (fun t ↦ (u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ
        (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t))) volume 0 T) :
    x 0 ⬝ᵥ (P *ᵥ x 0) - x T ⬝ᵥ (P *ᵥ x T) ≤
      gareGameCost Q R γ T x u (fun t ↦ gareDisturbGain B₂ γ P *ᵥ x t) := by
  have hint_res : IntervalIntegrable
      (fun t ↦
        (u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t)) -
          γ ^ 2 * ((gareDisturbGain B₂ γ P *ᵥ x t - gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ
            (gareDisturbGain B₂ γ P *ᵥ x t - gareDisturbGain B₂ γ P *ᵥ x t))) volume 0 T := by
    simpa only [sub_self, dotProduct_zero, mul_zero, sub_zero] using hint_res_u
  rw [gareGameCost_eq_completion_of_squares hP hR hγ hx hint_cost hint_res]
  simp only [sub_self, dotProduct_zero, mul_zero, sub_zero]
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..T,
      (u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t)) :=
    intervalIntegral.integral_nonneg hT fun t _ ↦ posSemidef_quad_nonneg hR.posSemidef _
  linarith

/-- **Infinite-horizon lower saddle inequality under optimal disturbance feedback**: if `x T → 0`
and the `[0, T]` cost converges to `J` as `T → +∞`, then `x 0 ⬝ᵥ (P *ᵥ x 0) ≤ J`. -/
theorem le_lim_gareGameCost_of_disturbFeedback {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ} {P : Matrix n n ℝ}
    (hP : IsGARE A B₁ B₂ R Q γ P) (hR : R.PosDef) (hγ : γ ≠ 0)
    {x : ℝ → n → ℝ} {u : ℝ → p → ℝ} {J : ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t →
      HasDerivAt x (A *ᵥ x t + B₁ *ᵥ u t + B₂ *ᵥ (gareDisturbGain B₂ γ P *ᵥ x t)) t)
    (hint_cost : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t) -
        γ ^ 2 * ((gareDisturbGain B₂ γ P *ᵥ x t) ⬝ᵥ (gareDisturbGain B₂ γ P *ᵥ x t))) volume 0 T)
    (hint_res_u : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable
      (fun t ↦ (u t + gareControlGain B₁ R P *ᵥ x t) ⬝ᵥ
        (R *ᵥ (u t + gareControlGain B₁ R P *ᵥ x t))) volume 0 T)
    (hx_lim : Tendsto x atTop (𝓝 0))
    (hJ : Tendsto (fun T : ℝ ↦ gareGameCost Q R γ T x u (fun t ↦ gareDisturbGain B₂ γ P *ᵥ x t))
      atTop (𝓝 J)) :
    x 0 ⬝ᵥ (P *ᵥ x 0) ≤ J := by
  refine le_of_tendsto_of_tendsto (tendsto_sub_quadForm_atTop P hx_lim) hJ ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact le_gareGameCost_of_disturbFeedback hP hR hγ hT
    (fun t ht ↦ hx t (uIcc_of_le hT ▸ ht).1) (hint_cost T hT) (hint_res_u T hT)

end WithDecidablePGame

end DifferentialGameSaddlePoint

/-! ### 4. Policy Gradient of $J(K) = \mathrm{tr}(P_K B_2 B_2^\top)$ -/

section PolicyGradient
variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

/-- **Existence and uniqueness of the symmetric dual Lyapunov solution**: for Hurwitz-stable `M`,
there exists a unique symmetric `Λ` solving `M * Λ + Λ * Mᵀ + B₂ * B₂ᵀ = 0`. -/
theorem existsUnique_isSymm_dualLyapunov_of_isHurwitzStable [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHurwitzStable) (B₂ : Matrix n q ℝ) :
    ∃! Λ : Matrix n n ℝ, Λ.IsSymm ∧ M * Λ + Λ * Mᵀ + B₂ * B₂ᵀ = 0 := by
  refine ⟨infiniteControllabilityGramian M B₂,
    ⟨isSymm_infiniteControllabilityGramian M B₂, ?_⟩, fun Λ ⟨_, hΛ⟩ ↦ ?_⟩
  · rw [hM.mul_infiniteControllabilityGramian_add_mul_transpose B₂, neg_add_cancel]
  · exact hM.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
      (eq_neg_of_add_eq_zero_left hΛ)

/-- **Policy gradient of $J(K) = \mathrm{tr}(P_K B_2 B_2^\top)$**: along differentiable curves
`K` and `P` solving `closedLoopGareResidual A B₁ B₂ R Q γ (K t) (P t) = 0` with `(P s).IsSymm`,
`R.IsSymm`, and symmetric `Λ` solving `A_K * Λ + Λ * A_Kᵀ + B₂ * B₂ᵀ = 0`, the derivative of
`t ↦ (P t * (B₂ * B₂ᵀ)).trace` at `s` equals
`(((2 : ℝ) • ((R * K s - B₁ᵀ * P s) * Λ))ᵀ * ΔK).trace`. -/
theorem hasDerivAt_trace_mul_disturbCov_eq {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ}
    {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ} {Q : Matrix n n ℝ} {γ : ℝ}
    {K : ℝ → Matrix p n ℝ} {ΔK : Matrix p n ℝ} {P : ℝ → Matrix n n ℝ} {P' : Matrix n n ℝ}
    {Λ : Matrix n n ℝ} {s : ℝ}
    (hK : HasDerivAt K ΔK s) (hP : HasDerivAt P P' s)
    (hPs : (P s).IsSymm) (hR : R.IsSymm) (hΛ : Λ.IsSymm)
    (hres : ∀ t : ℝ, closedLoopGareResidual A B₁ B₂ R Q γ (K t) (P t) = 0)
    (hdual :
      let A_K := gameClosedLoopDrift A B₁ B₂ (K s) (gareDisturbGain B₂ γ (P s))
      A_K * Λ + Λ * A_Kᵀ + B₂ * B₂ᵀ = 0) :
    HasDerivAt (fun t ↦ (P t * (B₂ * B₂ᵀ)).trace)
      (((2 : ℝ) • ((R * K s - B₁ᵀ * P s) * Λ))ᵀ * ΔK).trace s := by
  dsimp only at hdual
  set A_K := gameClosedLoopDrift A B₁ B₂ (K s) (gareDisturbGain B₂ γ (P s))
  set G : Matrix p n ℝ := R * K s - B₁ᵀ * P s
  have hAK_eq : A_K = A - B₁ * K s + (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ * P s) := by
    rw [show A_K = gameClosedLoopDrift A B₁ B₂ (K s) (gareDisturbGain B₂ γ (P s)) from rfl,
      gameClosedLoopDrift_def, gareDisturbGain_def, Matrix.mul_smul, Matrix.mul_assoc]
  have hAKt_eq : A_Kᵀ = (A - B₁ * K s)ᵀ + (γ ^ 2)⁻¹ • (P s * B₂ * B₂ᵀ) := by
    rw [hAK_eq, transpose_add, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
      hPs.eq, Matrix.mul_assoc]
  have hd_AK : HasDerivAt (fun t ↦ A - B₁ * K t) (-(B₁ * ΔK)) s := by
    simpa [zero_sub] using
      hasDerivAt_matrix_sub (hasDerivAt_matrix_const A s) (hasDerivAt_const_matrix_mul B₁ hK)
  have hd_t1 := hasDerivAt_matrix_mul (hasDerivAt_matrix_transpose hd_AK) hP
  have hd_t2 := hasDerivAt_matrix_mul hP hd_AK
  have hd_t3 : HasDerivAt (fun t ↦ Q + (K t)ᵀ * R * K t) (ΔKᵀ * R * K s + (K s)ᵀ * R * ΔK) s := by
    simpa [zero_add] using hasDerivAt_matrix_add (hasDerivAt_matrix_const Q s)
      (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul_const (hasDerivAt_matrix_transpose hK) R) hK)
  have hd_t4 : HasDerivAt (fun t ↦ (γ ^ 2)⁻¹ • (P t * B₂ * B₂ᵀ * P t))
      ((γ ^ 2)⁻¹ • (P' * B₂ * B₂ᵀ * P s + P s * B₂ * B₂ᵀ * P')) s :=
    hasDerivAt_matrix_const_smul (γ ^ 2)⁻¹ (hasDerivAt_matrix_mul
      (hasDerivAt_matrix_mul_const (hasDerivAt_matrix_mul_const hP B₂) B₂ᵀ) hP)
  have hd_res : HasDerivAt (fun t ↦ closedLoopGareResidual A B₁ B₂ R Q γ (K t) (P t))
      (((-(B₁ * ΔK))ᵀ * P s + (A - B₁ * K s)ᵀ * P') +
        (P' * (A - B₁ * K s) + P s * (-(B₁ * ΔK))) +
        (ΔKᵀ * R * K s + (K s)ᵀ * R * ΔK) +
        (γ ^ 2)⁻¹ • (P' * B₂ * B₂ᵀ * P s + P s * B₂ * B₂ᵀ * P')) s := by
    simpa only [closedLoopGareResidual_def, gameClosedLoopWeight_def] using
      hasDerivAt_matrix_add (hasDerivAt_matrix_add (hasDerivAt_matrix_add hd_t1 hd_t2) hd_t3) hd_t4
  have hd_zero : HasDerivAt (fun t ↦ closedLoopGareResidual A B₁ B₂ R Q γ (K t) (P t)) 0 s :=
    (funext hres) ▸ hasDerivAt_matrix_const (0 : Matrix n n ℝ) s
  have hderiv0 := Matrix.ext fun i j ↦
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_res i) j).unique
      (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd_zero i) j)
  have hGt : Gᵀ = (K s)ᵀ * R - P s * B₁ := by
    rw [show G = R * K s - B₁ᵀ * P s from rfl, transpose_sub, transpose_mul, transpose_mul,
      transpose_transpose, hR.eq, hPs.eq]
  have hP'_lyap : A_Kᵀ * P' + P' * A_K = -(ΔKᵀ * G + Gᵀ * ΔK) := by
    rw [hAKt_eq, hAK_eq, hGt, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [transpose_neg, transpose_mul, neg_mul, mul_neg, smul_add] at hderiv0
    have hsimp : (A - B₁ * K s)ᵀ * P' + (γ ^ 2)⁻¹ • (P s * B₂ * B₂ᵀ * P') +
        (P' * (A - B₁ * K s) + (γ ^ 2)⁻¹ • (P' * B₂ * B₂ᵀ * P s)) +
        (ΔKᵀ * (R * K s - B₁ᵀ * P s) + ((K s)ᵀ * R - P s * B₁) * ΔK) =
      (-(ΔKᵀ * B₁ᵀ * P s) + (A - B₁ * K s)ᵀ * P') +
        (P' * (A - B₁ * K s) + -(P s * (B₁ * ΔK))) +
        (ΔKᵀ * R * K s + (K s)ᵀ * R * ΔK) +
        ((γ ^ 2)⁻¹ • (P' * B₂ * B₂ᵀ * P s) + (γ ^ 2)⁻¹ • (P s * B₂ * B₂ᵀ * P')) := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [hderiv0] at hsimp
    exact eq_neg_of_add_eq_zero_left (by simpa only [Matrix.mul_assoc] using hsimp)
  have hd_tr : HasDerivAt (fun t ↦ (P t * (B₂ * B₂ᵀ)).trace) (P' * (B₂ * B₂ᵀ)).trace s :=
    hasDerivAt_matrix_trace (hasDerivAt_matrix_mul_const hP (B₂ * B₂ᵀ))
  refine hd_tr.congr_deriv ?_
  have htr1 : (P' * (B₂ * B₂ᵀ)).trace = -((A_Kᵀ * P' + P' * A_K) * Λ).trace := by
    rw [eq_neg_of_add_eq_zero_right hdual, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_add,
      Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
    have hcyc : (P' * (Λ * A_Kᵀ)).trace = (A_Kᵀ * P' * Λ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (P' * Λ) A_Kᵀ, Matrix.mul_assoc]
    rw [hcyc, ← Matrix.mul_assoc P' A_K Λ, add_comm]
  have htr2 : (ΔKᵀ * G * Λ).trace = (Λ * Gᵀ * ΔK).trace := by
    rw [← Matrix.trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hΛ.eq,
      Matrix.mul_assoc]
  have htr3 : (Gᵀ * ΔK * Λ).trace = (Λ * Gᵀ * ΔK).trace := by
    rw [Matrix.trace_mul_comm (Gᵀ * ΔK) Λ, Matrix.mul_assoc]
  rw [htr1, hP'_lyap, Matrix.neg_mul, Matrix.trace_neg, neg_neg, Matrix.add_mul, Matrix.trace_add,
    htr2, htr3]
  have h2 : (((2 : ℝ) • (G * Λ))ᵀ * ΔK).trace = 2 * (Λ * Gᵀ * ΔK).trace := by
    rw [transpose_smul, transpose_mul, hΛ.eq, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h2]; ring

end PolicyGradient

/-! ### 5. Kleinman–Lyapunov Monotone Policy Iteration -/

section KleinmanIteration
variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]

/-- **Kleinman control-update monotonicity (fixed disturbance gain `L`)**: if `P` solves
`gameClosedLoopResidual A B₁ B₂ R Q γ K L P = 0`, `K' = gareControlGain B₁ R P`, `P'` solves
`gameClosedLoopResidual A B₁ B₂ R Q γ K' L P' = 0`, and `gameClosedLoopDrift A B₁ B₂ K' L` is
Hurwitz stable, then `(P - P').PosSemidef`. -/
theorem posSemidef_sub_of_kleinman_control_update [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ}
    {Q : Matrix n n ℝ} {γ : ℝ} {K : Matrix p n ℝ} {L : Matrix q n ℝ} {P P' : Matrix n n ℝ}
    (hR : R.PosDef) (hP : P.IsSymm) (hP' : P'.IsSymm)
    (hres : gameClosedLoopResidual A B₁ B₂ R Q γ K L P = 0)
    (hres' : gameClosedLoopResidual A B₁ B₂ R Q γ (gareControlGain B₁ R P) L P' = 0)
    (hHurw : (gameClosedLoopDrift A B₁ B₂ (gareControlGain B₁ R P) L).IsHurwitzStable) :
    (P - P').PosSemidef := by
  set K' := gareControlGain B₁ R P; set Acl' := gameClosedLoopDrift A B₁ B₂ K' L
  have hRK' : R * K' = B₁ᵀ * P := by
    rw [show K' = R⁻¹ * B₁ᵀ * P from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      posDef_mul_inv hR, Matrix.one_mul]
  have hK'R : K'ᵀ * R = P * B₁ := by
    have h := congr_arg Matrix.transpose hRK'
    simpa only [transpose_mul, transpose_transpose, hR.isHermitian.isSymm.eq, hP.eq] using h
  have hAcl_eq : gameClosedLoopDrift A B₁ B₂ K L = Acl' - B₁ * (K - K') := by
    rw [gameClosedLoopDrift_def, show Acl' = A - B₁ * K' + B₂ * L from rfl, Matrix.mul_sub]; abel
  have hlyap : Acl'ᵀ * (P - P') + (P - P') * Acl' = -((K - K')ᵀ * R * (K - K')) := by
    have hdiff : gameClosedLoopResidual A B₁ B₂ R Q γ K L P -
        gameClosedLoopResidual A B₁ B₂ R Q γ K' L P' = 0 := by rw [hres, hres', sub_self]
    rw [gameClosedLoopResidual_def, gameClosedLoopResidual_def, gameClosedLoopWeight_def,
      gameClosedLoopWeight_def, hAcl_eq] at hdiff
    change (Acl' - B₁ * (K - K'))ᵀ * P + P * (Acl' - B₁ * (K - K')) + (Q + Kᵀ * R * K) -
        (γ ^ 2) • (Lᵀ * L) -
      (Acl'ᵀ * P' + P' * Acl' + (Q + K'ᵀ * R * K') - (γ ^ 2) • (Lᵀ * L)) = 0 at hdiff
    rw [transpose_sub, transpose_mul, sub_mul, mul_sub] at hdiff
    have h1 : (K - K')ᵀ * (B₁ᵀ * P) = (K - K')ᵀ * R * K' := by rw [← hRK', Matrix.mul_assoc]
    have h2 : P * (B₁ * (K - K')) = K'ᵀ * R * (K - K') := by rw [← Matrix.mul_assoc, ← hK'R]
    simp only [Matrix.mul_assoc] at hdiff h1 h2
    rw [h1, h2] at hdiff
    have hquad : (K - K')ᵀ * (R * (K - K')) =
        Kᵀ * (R * K) - (K - K')ᵀ * (R * K') - K'ᵀ * (R * (K - K')) - K'ᵀ * (R * K') := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hmul : Acl'ᵀ * (P - P') + (P - P') * Acl' =
        (Acl'ᵀ * P - Acl'ᵀ * P') + (P * Acl' - P' * Acl') := by rw [mul_sub, sub_mul]
    rw [Matrix.mul_assoc (K - K')ᵀ R (K - K'), hquad, hmul]
    refine eq_neg_of_add_eq_zero_left ?_
    abel_nf at hdiff ⊢
    exact hdiff
  have hS_psd : ((K - K')ᵀ * R * (K - K')).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same (K - K')
  exact posSemidef_of_isHurwitzStable_lyapunov hHurw (hP.sub hP') hS_psd hlyap

/-- **Kleinman disturbance-ascent monotonicity (fixed control gain `K`)**: if `P` solves
`gameClosedLoopResidual A B₁ B₂ R Q γ K L P = 0`, `L' = gareDisturbGain B₂ γ P`, `P'` solves
`gameClosedLoopResidual A B₁ B₂ R Q γ K L' P' = 0`, `γ ≠ 0`, and
`gameClosedLoopDrift A B₁ B₂ K L'` is Hurwitz stable, then `(P' - P).PosSemidef`. -/
theorem posSemidef_sub_of_kleinman_disturb_update [DecidableEq n]
    {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ}
    {Q : Matrix n n ℝ} {γ : ℝ} {K : Matrix p n ℝ} {L : Matrix q n ℝ} {P P' : Matrix n n ℝ}
    (hγ : γ ≠ 0) (hP : P.IsSymm) (hP' : P'.IsSymm)
    (hres : gameClosedLoopResidual A B₁ B₂ R Q γ K L P = 0)
    (hres' : gameClosedLoopResidual A B₁ B₂ R Q γ K (gareDisturbGain B₂ γ P) P' = 0)
    (hHurw : (gameClosedLoopDrift A B₁ B₂ K (gareDisturbGain B₂ γ P)).IsHurwitzStable) :
    (P' - P).PosSemidef := by
  set L' := gareDisturbGain B₂ γ P; set Acl' := gameClosedLoopDrift A B₁ B₂ K L'
  have hB2P : B₂ᵀ * P = (γ ^ 2) • L' := by
    rw [show L' = (γ ^ 2)⁻¹ • (B₂ᵀ * P) from rfl, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hγ), one_smul]
  have hPB2 : P * B₂ = (γ ^ 2) • L'ᵀ := by
    simpa only [transpose_mul, transpose_transpose, transpose_smul, hP.eq] using
      congr_arg Matrix.transpose hB2P
  have hAcl_eq : gameClosedLoopDrift A B₁ B₂ K L = Acl' - B₂ * (L' - L) := by
    rw [gameClosedLoopDrift_def, show Acl' = A - B₁ * K + B₂ * L' from rfl, Matrix.mul_sub]; abel
  have hlyap : Acl'ᵀ * (P' - P) + (P' - P) * Acl' = -((γ ^ 2) • ((L' - L)ᵀ * (L' - L))) := by
    have hdiff : gameClosedLoopResidual A B₁ B₂ R Q γ K L' P' -
        gameClosedLoopResidual A B₁ B₂ R Q γ K L P = 0 := by rw [hres', hres, sub_self]
    rw [gameClosedLoopResidual_def, gameClosedLoopResidual_def, hAcl_eq] at hdiff
    change (Acl'ᵀ * P' + P' * Acl' + gameClosedLoopWeight Q R K - (γ ^ 2) • (L'ᵀ * L')) -
      ((Acl' - B₂ * (L' - L))ᵀ * P + P * (Acl' - B₂ * (L' - L)) + gameClosedLoopWeight Q R K -
        (γ ^ 2) • (Lᵀ * L)) = 0 at hdiff
    rw [transpose_sub, transpose_mul, sub_mul, mul_sub] at hdiff
    have h1 : (L' - L)ᵀ * (B₂ᵀ * P) = (γ ^ 2) • ((L' - L)ᵀ * L') := by rw [hB2P, Matrix.mul_smul]
    have h2 : P * (B₂ * (L' - L)) = (γ ^ 2) • (L'ᵀ * (L' - L)) := by
      rw [← Matrix.mul_assoc, hPB2, Matrix.smul_mul]
    simp only [Matrix.mul_assoc] at hdiff h1 h2
    rw [h1, h2] at hdiff
    have hquad : (L' - L)ᵀ * (L' - L) =
        (L' - L)ᵀ * L' + L'ᵀ * (L' - L) - L'ᵀ * L' + Lᵀ * L := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hsmul : (γ ^ 2) • ((L' - L)ᵀ * (L' - L)) =
        (γ ^ 2) • ((L' - L)ᵀ * L') + (γ ^ 2) • (L'ᵀ * (L' - L)) -
          (γ ^ 2) • (L'ᵀ * L') + (γ ^ 2) • (Lᵀ * L) := by
      rw [hquad, smul_add, smul_sub, smul_add]
    have hmul : Acl'ᵀ * (P' - P) + (P' - P) * Acl' =
        (Acl'ᵀ * P' - Acl'ᵀ * P) + (P' * Acl' - P * Acl') := by rw [mul_sub, sub_mul]
    have halg : Acl'ᵀ * (P' - P) + (P' - P) * Acl' + (γ ^ 2) • ((L' - L)ᵀ * (L' - L)) =
        (Acl'ᵀ * P' + P' * Acl' + gameClosedLoopWeight Q R K - (γ ^ 2) • (L'ᵀ * L')) -
        (Acl'ᵀ * P - (γ ^ 2) • ((L' - L)ᵀ * L') + (P * Acl' - (γ ^ 2) • (L'ᵀ * (L' - L))) +
          gameClosedLoopWeight Q R K - (γ ^ 2) • (Lᵀ * L)) := by
      rw [hsmul, hmul]; abel
    exact eq_neg_of_add_eq_zero_left (halg.trans hdiff)
  have hS_psd : ((γ ^ 2) • ((L' - L)ᵀ * (L' - L))).PosSemidef := by
    have h0 : ((L' - L)ᵀ * (L' - L)).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (L' - L)
    exact h0.smul (sq_nonneg γ)
  exact posSemidef_of_isHurwitzStable_lyapunov hHurw (hP'.sub hP) hS_psd hlyap

/-- **Lower bound by the stabilizing GARE solution**: if `P*` is a stabilizing GARE solution,
`P` is symmetric solving `closedLoopGareResidual A B₁ B₂ R Q γ K P = 0`, `R.PosDef`, `γ ≠ 0`,
and the mixed drift `gameClosedLoopDrift A B₁ B₂ K (gareDisturbGain B₂ γ P*)` is Hurwitz stable,
then `(P - P*).PosSemidef`. -/
theorem posSemidef_sub_of_closedLoopGare_isStabilizingGARE [DecidableEq n] [DecidableEq p]
    {A : Matrix n n ℝ} {B₁ : Matrix n p ℝ} {B₂ : Matrix n q ℝ} {R : Matrix p p ℝ}
    {Q : Matrix n n ℝ} {γ : ℝ} {K : Matrix p n ℝ} {P Pstar : Matrix n n ℝ}
    (hR : R.PosDef) (hγ : γ ≠ 0) (hP : P.IsSymm)
    (hres : closedLoopGareResidual A B₁ B₂ R Q γ K P = 0)
    (hPstar : IsStabilizingGARE A B₁ B₂ R Q γ Pstar)
    (hHurw : (gameClosedLoopDrift A B₁ B₂ K (gareDisturbGain B₂ γ Pstar)).IsHurwitzStable) :
    (P - Pstar).PosSemidef := by
  set Kstar := gareControlGain B₁ R Pstar; set Lstar := gareDisturbGain B₂ γ Pstar
  set Amix := gameClosedLoopDrift A B₁ B₂ K Lstar; set S2 : Matrix n n ℝ := (γ ^ 2)⁻¹ • (B₂ * B₂ᵀ)
  have hPstar_symm : Pstar.IsSymm := hPstar.1.1
  have hRKstar : R * Kstar = B₁ᵀ * Pstar := by
    rw [show Kstar = R⁻¹ * B₁ᵀ * Pstar from rfl, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      posDef_mul_inv hR, Matrix.one_mul]
  have hKstarR : Kstarᵀ * R = Pstar * B₁ := by
    simpa only [transpose_mul, transpose_transpose, hR.isHermitian.isSymm.eq,
      hPstar_symm.eq] using congr_arg Matrix.transpose hRKstar
  have hPstar_cl : closedLoopGareResidual A B₁ B₂ R Q γ Kstar Pstar = 0 := by
    rw [← gameClosedLoopResidual_disturbGain_eq_closedLoopGareResidual A B₁ B₂ R Q Kstar
        hPstar_symm hγ,
      gameClosedLoopResidual_optimal_eq_gareResidual A B₁ B₂ Q hPstar_symm hR hγ]
    exact hPstar.1.2
  have hS2_symm : S2.IsSymm := by rw [IsSymm, transpose_smul, transpose_mul, transpose_transpose]
  have hAmix_eq : Amix = (A - B₁ * K) + S2 * Pstar := by
    rw [show Amix = gameClosedLoopDrift A B₁ B₂ K Lstar from rfl, gameClosedLoopDrift_def,
      show Lstar = (γ ^ 2)⁻¹ • (B₂ᵀ * Pstar) from rfl, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← Matrix.smul_mul]
  have hAmixt_eq : Amixᵀ = (A - B₁ * K)ᵀ + Pstar * S2 := by
    rw [hAmix_eq, transpose_add, transpose_mul, hPstar_symm.eq, hS2_symm.eq]
  have hB2_rew : ∀ M : Matrix n n ℝ, (γ ^ 2)⁻¹ • (M * B₂ * B₂ᵀ * M) = M * (S2 * M) := fun M ↦ by
    simp only [S2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hlyap : Amixᵀ * (P - Pstar) + (P - Pstar) * Amix =
      -((K - Kstar)ᵀ * R * (K - Kstar) +
        (γ ^ 2)⁻¹ • ((B₂ᵀ * (P - Pstar))ᵀ * (B₂ᵀ * (P - Pstar)))) := by
    have hdiff : closedLoopGareResidual A B₁ B₂ R Q γ K P -
        closedLoopGareResidual A B₁ B₂ R Q γ Kstar Pstar = 0 := by rw [hres, hPstar_cl, sub_self]
    rw [closedLoopGareResidual_def, closedLoopGareResidual_def, gameClosedLoopWeight_def,
      gameClosedLoopWeight_def, hB2_rew P, hB2_rew Pstar] at hdiff
    have hABKstar : A - B₁ * Kstar = (A - B₁ * K) + B₁ * (K - Kstar) := by rw [Matrix.mul_sub]; abel
    rw [hABKstar, transpose_add, transpose_mul, add_mul, mul_add] at hdiff
    have h1 : (K - Kstar)ᵀ * (B₁ᵀ * Pstar) = (K - Kstar)ᵀ * R * Kstar := by
      rw [← hRKstar, Matrix.mul_assoc]
    have h2 : Pstar * (B₁ * (K - Kstar)) = Kstarᵀ * R * (K - Kstar) := by
      rw [← Matrix.mul_assoc, ← hKstarR]
    simp only [Matrix.mul_assoc] at hdiff h1 h2
    rw [h1, h2] at hdiff
    have hD2 : (γ ^ 2)⁻¹ • ((B₂ᵀ * (P - Pstar))ᵀ * (B₂ᵀ * (P - Pstar))) =
        (P - Pstar) * (S2 * (P - Pstar)) := by
      rw [transpose_mul, transpose_transpose, (hP.sub hPstar_symm).eq]
      simp only [S2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [hD2, hAmixt_eq, hAmix_eq]
    have h_AS2 : ((A - B₁ * K)ᵀ + Pstar * S2) * (P - Pstar) +
          (P - Pstar) * ((A - B₁ * K) + S2 * Pstar) + (P - Pstar) * (S2 * (P - Pstar)) =
        ((A - B₁ * K)ᵀ * P - (A - B₁ * K)ᵀ * Pstar) +
          (P * (A - B₁ * K) - Pstar * (A - B₁ * K)) + (P * (S2 * P) - Pstar * (S2 * Pstar)) := by
      rw [add_mul, mul_add, Matrix.mul_assoc Pstar S2 (P - Pstar)]
      simp only [mul_sub, sub_mul]; abel
    have h_R : (K - Kstar)ᵀ * (R * (K - Kstar)) =
        Kᵀ * (R * K) - (K - Kstar)ᵀ * (R * Kstar) -
          Kstarᵀ * (R * (K - Kstar)) - Kstarᵀ * (R * Kstar) := by
      simp only [transpose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel
    have halg : ((A - B₁ * K)ᵀ + Pstar * S2) * (P - Pstar) +
          (P - Pstar) * ((A - B₁ * K) + S2 * Pstar) +
          ((K - Kstar)ᵀ * R * (K - Kstar) + (P - Pstar) * (S2 * (P - Pstar))) =
        ((A - B₁ * K)ᵀ * P + P * (A - B₁ * K) + (Q + Kᵀ * (R * K)) + P * (S2 * P)) -
        ((A - B₁ * K)ᵀ * Pstar + (K - Kstar)ᵀ * (R * Kstar) +
          (Pstar * (A - B₁ * K) + Kstarᵀ * (R * (K - Kstar))) +
          (Q + Kstarᵀ * (R * Kstar)) + Pstar * (S2 * Pstar)) := by
      rw [Matrix.mul_assoc (K - Kstar)ᵀ R (K - Kstar), h_R]
      calc ((A - B₁ * K)ᵀ + Pstar * S2) * (P - Pstar) +
            (P - Pstar) * ((A - B₁ * K) + S2 * Pstar) +
            ((Kᵀ * (R * K) - (K - Kstar)ᵀ * (R * Kstar) -
              Kstarᵀ * (R * (K - Kstar)) - Kstarᵀ * (R * Kstar)) +
              (P - Pstar) * (S2 * (P - Pstar)))
          = (((A - B₁ * K)ᵀ + Pstar * S2) * (P - Pstar) +
              (P - Pstar) * ((A - B₁ * K) + S2 * Pstar) +
              (P - Pstar) * (S2 * (P - Pstar))) +
            (Kᵀ * (R * K) - (K - Kstar)ᵀ * (R * Kstar) -
              Kstarᵀ * (R * (K - Kstar)) - Kstarᵀ * (R * Kstar)) := by abel
        _ = ((A - B₁ * K)ᵀ * P + P * (A - B₁ * K) + (Q + Kᵀ * (R * K)) + P * (S2 * P)) -
            ((A - B₁ * K)ᵀ * Pstar + (K - Kstar)ᵀ * (R * Kstar) +
              (Pstar * (A - B₁ * K) + Kstarᵀ * (R * (K - Kstar))) +
              (Q + Kstarᵀ * (R * Kstar)) + Pstar * (S2 * Pstar)) := by rw [h_AS2]; abel
    exact eq_neg_of_add_eq_zero_left (halg.trans hdiff)
  have hS1_psd : ((K - Kstar)ᵀ * R * (K - Kstar)).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same (K - Kstar)
  have hS2_psd : ((γ ^ 2)⁻¹ • ((B₂ᵀ * (P - Pstar))ᵀ * (B₂ᵀ * (P - Pstar)))).PosSemidef := by
    have h0 : ((B₂ᵀ * (P - Pstar))ᵀ * (B₂ᵀ * (P - Pstar))).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self (B₂ᵀ * (P - Pstar))
    exact h0.smul (inv_nonneg.mpr (sq_nonneg γ))
  exact posSemidef_of_isHurwitzStable_lyapunov hHurw (hP.sub hPstar_symm)
    (hS1_psd.add hS2_psd) hlyap

/-- **Hypothesis-sharpness counterexample to the lower-bound claim under Hurwitz stability of `A_K`
alone**: on `Fin 2`, `A = 0`, `B₁ = 2 • 1`, `B₂ = 1`, `R = 1`, `Q = 3 • 1`, `γ = 1` satisfy
`R.PosDef`, `Q.PosDef`, `0 < γ`, and admit `P* = 1` (`IsStabilizingGARE`), while `K = -2 • 1` and
`P = -7 • 1` solve `closedLoopGareResidual ... K P = 0` with Hurwitz `A_K = -3 • 1`, yet
`¬ (P - P*).PosSemidef`. -/
theorem not_posSemidef_sub_of_closedLoopGare_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0; let B₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let Pstar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let K : Matrix (Fin 2) (Fin 2) ℝ := (-2 : ℝ) • 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := (-7 : ℝ) • 1
    R.PosDef ∧ Q.PosDef ∧ (0 : ℝ) < 1 ∧ IsStabilizingGARE A B₁ B₂ R Q 1 Pstar ∧ P.IsSymm ∧
      closedLoopGareResidual A B₁ B₂ R Q 1 K P = 0 ∧
      (gameClosedLoopDrift A B₁ B₂ K (gareDisturbGain B₂ 1 P)).IsHurwitzStable ∧
      ¬ (P - Pstar).PosSemidef := by
  intro A B₂ R Pstar B₁ Q K P
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), zero_lt_one,
    ⟨⟨isSymm_one, ?_⟩, ?_⟩, isSymm_one.smul (-7 : ℝ), ?_, ?_, ?_⟩
  · rw [gareResidual_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, Q, Pstar] <;> norm_num
  · rw [show gareClosedLoop A B₁ B₂ R 1 Pstar = (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [gareClosedLoop_def, gareControlGain_def, gareDisturbGain_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, Pstar] <;> norm_num,
      isHurwitzStable_smul_one_iff]; norm_num
  · rw [closedLoopGareResidual_def, gameClosedLoopWeight_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, Q, K, P] <;> norm_num
  · rw [show gameClosedLoopDrift A B₁ B₂ K (gareDisturbGain B₂ 1 P) =
        (-3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [gameClosedLoopDrift_def, gareDisturbGain_def]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, K, P] <;> norm_num,
      isHurwitzStable_smul_one_iff]; norm_num
  · intro hpsd
    have hnn := posSemidef_quad_nonneg hpsd (fun _ : Fin 2 ↦ (1 : ℝ))
    have hval : (fun _ : Fin 2 ↦ (1 : ℝ)) ⬝ᵥ ((P - Pstar) *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ))) = -16 := by
      simp [P, Pstar, dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    linarith

end KleinmanIteration

/-! ### 6. Concrete `Fin 2` Stabilizing GARE and Strict Kleinman Improvement Witness -/

section FinTwoWitness
/- Concrete `Fin 2` GARE and strict Kleinman policy-iteration witness: on
`A = 0`, `B₁ = 2 • 1`, `B₂ = 1`, `R = 1`, `Q = 3 • 1`, `γ = 1`,
`P* = 1` satisfies `IsStabilizingGARE` and `P*.PosDef` (via `posDef_of_isStabilizingGARE`), and at
fixed `L = 1`, starting from `K₀ = 3 • 1` (`P₀ = (11 / 10) • 1`), the Kleinman update
`K₁ = gareControlGain B₁ R P₀ = (11 / 5) • 1` (`P₁ = (171 / 170) • 1`) yields a strict
positive-definite decrease `(P₀ - P₁).PosDef` with `P₀ - P₁ = (8 / 85) • 1` and `P₁ ≠ P₀`. -/
private theorem gare_kleinman_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0; let B₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1; let Pstar : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let K₀ : Matrix (Fin 2) (Fin 2) ℝ := (3 : ℝ) • 1
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := (11 / 10 : ℝ) • 1
    let K₁ : Matrix (Fin 2) (Fin 2) ℝ := gareControlGain B₁ R P₀
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := (171 / 170 : ℝ) • 1
    IsStabilizingGARE A B₁ B₂ R Q 1 Pstar ∧ Pstar.PosDef ∧
      gameClosedLoopResidual A B₁ B₂ R Q 1 K₀ L P₀ = 0 ∧
      gameClosedLoopResidual A B₁ B₂ R Q 1 K₁ L P₁ = 0 ∧
      (gameClosedLoopDrift A B₁ B₂ K₁ L).IsHurwitzStable ∧
      (P₀ - P₁).PosSemidef ∧ (P₀ - P₁).PosDef ∧ P₁ ≠ P₀ := by
  intro A B₂ R Pstar L B₁ Q K₀ P₀ K₁ P₁
  have hGARE := not_posSemidef_sub_of_closedLoopGare_counterexample.2.2.2.1
  have hctrl : (A - B₁ * gareControlGain B₁ R Pstar).IsHurwitzStable := by
    rw [show A - B₁ * gareControlGain B₁ R Pstar = (-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [gareControlGain_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, R, Pstar]
      <;> norm_num, isHurwitzStable_smul_one_iff]; norm_num
  have hPstar_pd : Pstar.PosDef := posDef_of_isStabilizingGARE hGARE hctrl Matrix.PosDef.one
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 3))
  have hK₁_eq : K₁ = (11 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show K₁ = gareControlGain B₁ R P₀ from rfl, gareControlGain_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [B₁, R, P₀] <;> norm_num
  have hres₀ : gameClosedLoopResidual A B₁ B₂ R Q 1 K₀ L P₀ = 0 := by
    rw [gameClosedLoopResidual_def, gameClosedLoopDrift_def, gameClosedLoopWeight_def]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, Q, K₀, L, P₀] <;> norm_num
  have hres₁ : gameClosedLoopResidual A B₁ B₂ R Q 1 K₁ L P₁ = 0 := by
    rw [hK₁_eq, gameClosedLoopResidual_def, gameClosedLoopDrift_def, gameClosedLoopWeight_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B₁, B₂, R, Q, L, P₁] <;> norm_num
  have hHurw₁ : (gameClosedLoopDrift A B₁ B₂ K₁ L).IsHurwitzStable := by
    rw [show gameClosedLoopDrift A B₁ B₂ K₁ L = (-17 / 5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      rw [hK₁_eq, gameClosedLoopDrift_def]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B₁, B₂, L] <;> norm_num, isHurwitzStable_smul_one_iff]; norm_num
  have hpsd := posSemidef_sub_of_kleinman_control_update Matrix.PosDef.one (isSymm_one.smul _)
    (isSymm_one.smul _) hres₀ hres₁ hHurw₁
  have hdiff_pd : (P₀ - P₁).PosDef :=
    (show P₀ - P₁ = (8 / 85 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) by
      simp only [P₀, P₁, ← sub_smul]; congr 1; norm_num) ▸
    Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 8 / 85)
  have hne : P₁ ≠ P₀ := fun h ↦ by
    have h00 : (171 / 170 : ℝ) = 11 / 10 := by simpa [P₁, P₀] using congr_fun₂ h 0 0
    norm_num at h00
  exact ⟨hGARE, hPstar_pd, hres₀, hres₁, hHurw₁, hpsd, hdiff_pd, hne⟩

end FinTwoWitness

end PaperLib.Matrix
