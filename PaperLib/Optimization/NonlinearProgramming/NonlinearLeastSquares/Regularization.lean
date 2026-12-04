/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonlinearProgramming.NonlinearLeastSquares.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Regularized Nonlinear Least Squares and Levenberg–Marquardt Convergence

Coordinate-free Tikhonov / Levenberg–Marquardt regularization theory for nonlinear least-squares
minimization `f(v) = (1 / 2) * ‖r(v)‖ ^ 2` between real Hilbert spaces `E` and `F`, proved
under standard Lean axioms and requiring no full-rank or injectivity assumptions on the residual
Jacobian `J(v)`.

## Main definitions

* `PaperLib.Optimization.nlsRegOp`, `PaperLib.Optimization.IsRegGaussNewtonStep`,
  `PaperLib.Optimization.regGaussNewtonStep`: regularized Gauss–Newton normal operator
  `J.adjoint ∘L J + γ • id`, regularized normal-equation predicate, and selected step.
* `PaperLib.Optimization.nlsRegModel`, `PaperLib.Optimization.nlsRegRatio`: regularized quadratic
  model and actual-to-predicted reduction ratio.
* `PaperLib.Optimization.RegGNState`, `PaperLib.Optimization.regGNNext`,
  `PaperLib.Optimization.regGNSeq`, `PaperLib.Optimization.levenbergMarquardtSeq`: adaptive
  regularized Gauss–Newton state machine and its classical Levenberg–Marquardt specialization
  (`σ₁ = 1 / 2`, `σ₂ = 2`).

## Main results

* `PaperLib.Optimization.existsUnique_isRegGaussNewtonStep`,
  `PaperLib.Optimization.regGaussNewtonStep_zero_eq_nlsGaussNewtonStep`,
  `PaperLib.Optimization.regGaussNewtonStep_eq_zero_iff`,
  `PaperLib.Optimization.norm_regGaussNewtonStep_le`,
  `PaperLib.Optimization.norm_smul_regGaussNewtonStep_add_grad_le`: Lax–Milgram step existence and
  uniqueness for `γ > 0`, norm bound, and asymptotic steepest-descent interpolation.
* `PaperLib.Optimization.nlsRegModel_eq_expansion`,
  `PaperLib.Optimization.nlsRegModel_sub_of_isRegGaussNewtonStep`,
  `PaperLib.Optimization.isMinOn_nlsRegModel_regGaussNewtonStep`,
  `PaperLib.Optimization.nlsObjective_sub_nlsRegModel_of_isRegGaussNewtonStep`,
  `PaperLib.Optimization.nlsObjective_sub_nlsRegModel_pos`,
  `PaperLib.Optimization.div_norm_nlsGrad_sq_le_predictedDecrease`: global model optimality,
  exact predicted decrease, and Cauchy gradient lower bound.
* `PaperLib.Optimization.regParam_regGNSeq_pos`,
  `PaperLib.Optimization.nlsObjective_regGNSeq_antitone`,
  `PaperLib.Optimization.one_le_nlsRegRatio_of_hasLipschitzGrad`,
  `PaperLib.Optimization.regParam_regGNSeq_le_max`: adaptive parameter positivity, objective
  monotonicity, guaranteed step acceptance, and uniform regularization upper bound.
* `PaperLib.Optimization.tendsto_nlsGrad_regGNSeq_zero`,
  `PaperLib.Optimization.tendsto_nlsGrad_levenbergMarquardtSeq_zero`: global stationarity
  convergence without full-rank or coercivity assumptions on `J`.
* `PaperLib.Optimization.exists_rankDeficient_levenbergMarquardtSeq_converges`,
  `PaperLib.Optimization.not_existsUnique_isRegGaussNewtonStep_zero`,
  `PaperLib.Optimization.exists_regGNSeq_not_tendsto_zero_of_sigma_two_eq_one`: rank-deficient
  convergence witness and hypothesis-sharpness witnesses for `γ > 0` and `σ₂ > 1`.

## References

* K. Levenberg, *A method for the solution of certain non-linear problems in least squares*, Quart.
  Appl. Math. **2** (1944), 164–168, `doi:10.1090/qam/10666`.
* D. W. Marquardt, *An algorithm for least-squares estimation of nonlinear parameters*, J. Soc.
  Indust. Appl. Math. **11** (1963), 431–441, `doi:10.1137/0111030`.
* G. H. Golub and V. Pereyra, *The differentiation of pseudo-inverses and nonlinear least squares
  problems whose variables separate*, SIAM J. Numer. Anal. **10** (1973), 413–432,
  `doi:10.1137/0710036`.
* J. J. Moré, *The Levenberg–Marquardt algorithm: Implementation and theory*, in *Numerical
  Analysis*, Lecture Notes in Mathematics **630**, Springer, 1978, 105–116,
  `doi:10.1007/bfb0067700`.
* Å. Björck, *Numerical Methods for Least Squares Problems*, SIAM, 1996,
  `doi:10.1137/1.9781611971484`.
* H. W. Engl, M. Hanke, and A. Neubauer, *Regularization of Inverse Problems*, Mathematics and Its
  Applications **375**, Springer, 1996, `doi:10.1007/978-94-009-1740-8`.
* C. Cartis, N. I. M. Gould, and Ph. L. Toint, *Adaptive cubic regularisation methods for
  unconstrained optimization. Part I: motivation, convergence and numerical results*, Math. Program.
  **127** (2011), 245–295, `doi:10.1007/s10107-009-0286-5`.
-/

public section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

/-! ### Regularized normal operator, step, and steepest-descent interpolation -/

section RegOperator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Regularized Gauss–Newton (Tikhonov / Levenberg–Marquardt) normal operator
`nlsGaussNewtonOp J + γ • id` associated with `J : E →L[ℝ] F` and regularization parameter
`γ : ℝ`. -/
noncomputable def nlsRegOp (J : E →L[ℝ] F) (γ : ℝ) : E →L[ℝ] E :=
  nlsGaussNewtonOp J + γ • ContinuousLinearMap.id ℝ E

/-- Defining formula for `PaperLib.Optimization.nlsRegOp`. -/
theorem nlsRegOp_def (J : E →L[ℝ] F) (γ : ℝ) :
    nlsRegOp J γ = nlsGaussNewtonOp J + γ • ContinuousLinearMap.id ℝ E := by rfl

/-- At `γ = 0`, `nlsRegOp` reduces to the unregularized `nlsGaussNewtonOp`. -/
theorem nlsRegOp_zero (J : E →L[ℝ] F) : nlsRegOp J 0 = nlsGaussNewtonOp J := by
  rw [nlsRegOp_def, zero_smul, add_zero]

/-- Pointwise evaluation of `PaperLib.Optimization.nlsRegOp`. -/
@[simp, grind =]
theorem nlsRegOp_apply (J : E →L[ℝ] F) (γ : ℝ) (u : E) :
    nlsRegOp J γ u = J.adjoint (J u) + γ • u := by
  rw [nlsRegOp_def, add_apply, nlsGaussNewtonOp_apply, smul_apply, ContinuousLinearMap.id_apply]

/-- Bilinear form identity for the regularized normal operator:
`⟪nlsRegOp J γ u, w⟫ = ⟪J u, J w⟫ + γ * ⟪u, w⟫`. -/
@[grind =]
theorem inner_nlsRegOp (J : E →L[ℝ] F) (γ : ℝ) (u w : E) :
    ⟪nlsRegOp J γ u, w⟫ = ⟪J u, J w⟫ + γ * ⟪u, w⟫ := by
  rw [nlsRegOp_def, add_apply, inner_add_left, inner_nlsGaussNewtonOp, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left]

/-- Symmetry of the regularized normal operator with respect to the real inner product. -/
theorem inner_nlsRegOp_symm (J : E →L[ℝ] F) (γ : ℝ) (u w : E) :
    ⟪nlsRegOp J γ u, w⟫ = ⟪u, nlsRegOp J γ w⟫ := by
  rw [inner_nlsRegOp, real_inner_comm (nlsRegOp J γ w) u, inner_nlsRegOp,
    real_inner_comm (J w) (J u), real_inner_comm w u]

/-- Quadratic form identity for the regularized normal operator:
`⟪nlsRegOp J γ u, u⟫ = ‖J u‖ ^ 2 + γ * ‖u‖ ^ 2`. -/
@[grind =]
theorem inner_nlsRegOp_self_eq (J : E →L[ℝ] F) (γ : ℝ) (u : E) :
    ⟪nlsRegOp J γ u, u⟫ = ‖J u‖ ^ 2 + γ * ‖u‖ ^ 2 := by
  rw [inner_nlsRegOp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Unconditional quadratic lower bound `γ * ‖u‖ ^ 2 ≤ ⟪nlsRegOp J γ u, u⟫`, valid for every
`γ : ℝ` and `u : E` since `0 ≤ ‖J u‖ ^ 2`. -/
theorem mul_norm_sq_le_inner_nlsRegOp_self (J : E →L[ℝ] F) (γ : ℝ) (u : E) :
    γ * ‖u‖ ^ 2 ≤ ⟪nlsRegOp J γ u, u⟫ := by
  rw [inner_nlsRegOp_self_eq]
  linarith [sq_nonneg ‖J u‖]

/-- Predicate characterizing a regularized Gauss–Newton step `s : E` for Jacobian `J : E →L[ℝ] F`,
residual `r : F`, and regularization parameter `γ : ℝ`: `nlsRegOp J γ s = -J.adjoint r`. -/
def IsRegGaussNewtonStep (J : E →L[ℝ] F) (r : F) (γ : ℝ) (s : E) : Prop :=
  nlsRegOp J γ s = -J.adjoint r

/-- Defining formula for `PaperLib.Optimization.IsRegGaussNewtonStep`. -/
theorem isRegGaussNewtonStep_def (J : E →L[ℝ] F) (r : F) (γ : ℝ) (s : E) :
    IsRegGaussNewtonStep J r γ s = (nlsRegOp J γ s = -J.adjoint r) := by rfl

/-- Characterization of `PaperLib.Optimization.IsRegGaussNewtonStep` as the regularized normal
equation `nlsRegOp J γ s = -J.adjoint r`. -/
@[simp, grind =]
theorem isRegGaussNewtonStep_iff (J : E →L[ℝ] F) (r : F) (γ : ℝ) (s : E) :
    IsRegGaussNewtonStep J r γ s ↔ nlsRegOp J γ s = -J.adjoint r := by rfl

/-- At `γ = 0`, `IsRegGaussNewtonStep` coincides with the unregularized `IsGaussNewtonStep`. -/
theorem isRegGaussNewtonStep_zero_iff (J : E →L[ℝ] F) (r : F) (s : E) :
    IsRegGaussNewtonStep J r 0 s ↔ IsGaussNewtonStep J r s := by
  rw [isRegGaussNewtonStep_iff, isGaussNewtonStep_iff, nlsRegOp_zero]

/-- Existence and uniqueness of the regularized Gauss–Newton step for every `γ > 0`, with no
full-rank or injectivity assumption on `J`, proved via Lax–Milgram coercivity. -/
theorem existsUnique_isRegGaussNewtonStep {J : E →L[ℝ] F} {r : F} {γ : ℝ} (hγ : 0 < γ) :
    ∃! s : E, IsRegGaussNewtonStep J r γ s := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ (E := E)).comp (nlsRegOp J γ)
  have hB_apply : ∀ u w : E, B u w = ⟪nlsRegOp J γ u, w⟫ := fun u w ↦ by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hcoerc : IsCoercive B := by
    refine ⟨γ, hγ, fun u ↦ ?_⟩
    rw [hB_apply, mul_assoc, ← sq]
    exact mul_norm_sq_le_inner_nlsRegOp_self J γ u
  let e : E ≃L[ℝ] E := hcoerc.continuousLinearEquivOfBilin
  have he_eq : ∀ u : E, e u = nlsRegOp J γ u := fun u ↦ by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [hcoerc.continuousLinearEquivOfBilin_apply, hB_apply]
  refine ⟨e.symm (-J.adjoint r), ?_, ?_⟩
  · dsimp only
    rw [isRegGaussNewtonStep_iff, ← he_eq]
    exact e.apply_symm_apply (-J.adjoint r)
  · intro s hs
    rw [isRegGaussNewtonStep_iff, ← he_eq] at hs
    calc
      s = e.symm (e s) := (e.symm_apply_apply s).symm
      _ = e.symm (-J.adjoint r) := congrArg e.symm hs

/-- Selected regularized Gauss–Newton step solving `nlsRegOp J γ s = -J.adjoint r`, defaulting
to `0` when no solution exists. -/
noncomputable def regGaussNewtonStep (J : E →L[ℝ] F) (r : F) (γ : ℝ) : E := by
  classical
  exact if h : ∃ s : E, IsRegGaussNewtonStep J r γ s then h.choose else 0

/-- Defining formula for `PaperLib.Optimization.regGaussNewtonStep`. -/
theorem regGaussNewtonStep_def (J : E →L[ℝ] F) (r : F) (γ : ℝ) :
    regGaussNewtonStep J r γ =
      @dite E (∃ s : E, IsRegGaussNewtonStep J r γ s) (Classical.propDecidable _)
        (fun h ↦ h.choose) (fun _ ↦ 0) := by
  rfl

/-- When a regularized Gauss–Newton step exists, `regGaussNewtonStep J r γ` equals `h.choose`. -/
theorem regGaussNewtonStep_eq_choose {J : E →L[ℝ] F} {r : F} {γ : ℝ}
    (h : ∃ s : E, IsRegGaussNewtonStep J r γ s) :
    regGaussNewtonStep J r γ = h.choose := by
  rw [regGaussNewtonStep_def, dite_eq_left h]

/-- When no regularized Gauss–Newton step exists, `regGaussNewtonStep J r γ` defaults to `0`. -/
theorem regGaussNewtonStep_of_not_exists {J : E →L[ℝ] F} {r : F} {γ : ℝ}
    (h : ¬ ∃ s : E, IsRegGaussNewtonStep J r γ s) :
    regGaussNewtonStep J r γ = 0 := by
  rw [regGaussNewtonStep_def, dite_eq_right h]

/-- For every `γ > 0`, `regGaussNewtonStep J r γ` satisfies the regularized normal equation. -/
theorem isRegGaussNewtonStep_regGaussNewtonStep {J : E →L[ℝ] F} {r : F} {γ : ℝ} (hγ : 0 < γ) :
    IsRegGaussNewtonStep J r γ (regGaussNewtonStep J r γ) := by
  have hex : ∃ s : E, IsRegGaussNewtonStep J r γ s :=
    (existsUnique_isRegGaussNewtonStep hγ).exists
  rw [regGaussNewtonStep_eq_choose hex]
  exact hex.choose_spec

/-- For every `γ > 0`, any solution `s` of `IsRegGaussNewtonStep J r γ s` equals
`regGaussNewtonStep J r γ`. -/
theorem eq_regGaussNewtonStep_of_isRegGaussNewtonStep {J : E →L[ℝ] F} {r : F} {γ : ℝ} {s : E}
    (hγ : 0 < γ) (hs : IsRegGaussNewtonStep J r γ s) :
    s = regGaussNewtonStep J r γ :=
  (existsUnique_isRegGaussNewtonStep hγ).unique hs (isRegGaussNewtonStep_regGaussNewtonStep hγ)

/-- At `γ = 0`, `regGaussNewtonStep` coincides with the unregularized `nlsGaussNewtonStep`. -/
theorem regGaussNewtonStep_zero_eq_nlsGaussNewtonStep (J : E →L[ℝ] F) (r : F) :
    regGaussNewtonStep J r 0 = nlsGaussNewtonStep J r := by
  let sel (P : E → Prop) : E :=
    @dite E (∃ s : E, P s) (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ 0)
  have hpred : IsRegGaussNewtonStep J r 0 = IsGaussNewtonStep J r :=
    funext fun s ↦ propext (isRegGaussNewtonStep_zero_iff J r s)
  rw [regGaussNewtonStep_def, nlsGaussNewtonStep_def]
  change sel (IsRegGaussNewtonStep J r 0) = sel (IsGaussNewtonStep J r)
  rw [hpred]

/-- Directional derivative identity along a regularized Gauss–Newton step:
`⟪J.adjoint r, s⟫ = -(‖J s‖ ^ 2 + γ * ‖s‖ ^ 2)`. -/
theorem inner_grad_eq_neg_of_isRegGaussNewtonStep {J : E →L[ℝ] F} {r : F} {γ : ℝ} {s : E}
    (hs : IsRegGaussNewtonStep J r γ s) :
    ⟪J.adjoint r, s⟫ = -(‖J s‖ ^ 2 + γ * ‖s‖ ^ 2) := by
  rw [isRegGaussNewtonStep_iff] at hs
  have hneg : J.adjoint r = -nlsRegOp J γ s := by
    rw [hs, neg_neg]
  rw [hneg, inner_neg_left, inner_nlsRegOp_self_eq]

/-- For `γ > 0`, the regularized Gauss–Newton step vanishes if and only if `J.adjoint r = 0`. -/
theorem regGaussNewtonStep_eq_zero_iff {J : E →L[ℝ] F} {r : F} {γ : ℝ} (hγ : 0 < γ) :
    regGaussNewtonStep J r γ = 0 ↔ J.adjoint r = 0 := by
  constructor
  · intro h0
    have hs := isRegGaussNewtonStep_regGaussNewtonStep (J := J) (r := r) hγ
    rw [isRegGaussNewtonStep_iff, h0, map_zero] at hs
    exact neg_eq_zero.1 hs.symm
  · intro hg
    symm
    refine eq_regGaussNewtonStep_of_isRegGaussNewtonStep hγ ?_
    rw [isRegGaussNewtonStep_iff, map_zero, hg, neg_zero]

/-- Norm bound `‖regGaussNewtonStep J r γ‖ ≤ ‖J.adjoint r‖ / γ` for `γ > 0`. -/
theorem norm_regGaussNewtonStep_le {J : E →L[ℝ] F} {r : F} {γ : ℝ} (hγ : 0 < γ) :
    ‖regGaussNewtonStep J r γ‖ ≤ ‖J.adjoint r‖ / γ := by
  set s := regGaussNewtonStep J r γ
  have hs : IsRegGaussNewtonStep J r γ s := isRegGaussNewtonStep_regGaussNewtonStep hγ
  have h1 : γ * ‖s‖ ^ 2 ≤ ‖J.adjoint r‖ * ‖s‖ := by
    have hcoerc := mul_norm_sq_le_inner_nlsRegOp_self J γ s
    rw [isRegGaussNewtonStep_iff] at hs
    rw [hs] at hcoerc
    have hcs : ⟪-J.adjoint r, s⟫ ≤ ‖J.adjoint r‖ * ‖s‖ := by
      simpa [norm_neg] using real_inner_le_norm (-J.adjoint r) s
    linarith
  have h2 : γ * ‖s‖ ≤ ‖J.adjoint r‖ := by
    by_cases hs0 : ‖s‖ = 0
    · simp [hs0]
    · have hspos : 0 < ‖s‖ := lt_of_le_of_ne (norm_nonneg s) (Ne.symm hs0)
      exact le_of_mul_le_mul_right (by nlinarith) hspos
  exact (le_div_iff₀' hγ).2 h2

/-- Asymptotic steepest-descent interpolation for `γ > 0`:
`‖γ • regGaussNewtonStep J r γ + J.adjoint r‖ ≤ ‖J‖ ^ 2 * ‖J.adjoint r‖ / γ`, showing that
`regGaussNewtonStep J r γ` approaches `-(1 / γ) • J.adjoint r` at rate `O(1 / γ ^ 2)` as
`γ → ∞`. -/
theorem norm_smul_regGaussNewtonStep_add_grad_le {J : E →L[ℝ] F} {r : F} {γ : ℝ} (hγ : 0 < γ) :
    ‖γ • regGaussNewtonStep J r γ + J.adjoint r‖ ≤ ‖J‖ ^ 2 * ‖J.adjoint r‖ / γ := by
  set s := regGaussNewtonStep J r γ
  have hs : J.adjoint (J s) + γ • s = -J.adjoint r := by
    have h : IsRegGaussNewtonStep J r γ s := isRegGaussNewtonStep_regGaussNewtonStep hγ
    rwa [isRegGaussNewtonStep_iff, nlsRegOp_apply] at h
  have hdiff : γ • s + J.adjoint r = -J.adjoint (J s) := by
    rw [show γ • s + J.adjoint r = (J.adjoint (J s) + γ • s) + J.adjoint r - J.adjoint (J s) by
      abel, hs]
    abel
  have hJs : ‖J.adjoint (J s)‖ ≤ ‖J‖ ^ 2 * ‖s‖ := by
    calc
      ‖J.adjoint (J s)‖ ≤ ‖J.adjoint‖ * ‖J s‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖J‖ * ‖J s‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ ‖J‖ * (‖J‖ * ‖s‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm J s) (norm_nonneg J)
      _ = ‖J‖ ^ 2 * ‖s‖ := by ring
  rw [hdiff, norm_neg]
  exact hJs.trans
    ((mul_le_mul_of_nonneg_left (norm_regGaussNewtonStep_le hγ) (sq_nonneg ‖J‖)).trans_eq
      (mul_div_assoc _ _ _).symm)

end RegOperator

/-! ### Regularized quadratic model and Cauchy predicted-decrease bound -/

section RegModelNormed

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Regularized Gauss–Newton quadratic model
`m_{v,γ}(s) = (1 / 2) * ‖J v s + r v‖ ^ 2 + (1 / 2) * γ * ‖s‖ ^ 2` at `v : E` with regularization
parameter `γ : ℝ`. -/
noncomputable def nlsRegModel (r : E → F) (J : E → E →L[ℝ] F) (v : E) (γ : ℝ) (s : E) : ℝ :=
  (1 / 2 : ℝ) * ‖J v s + r v‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖s‖ ^ 2

/-- Defining formula for `PaperLib.Optimization.nlsRegModel`. -/
theorem nlsRegModel_def (r : E → F) (J : E → E →L[ℝ] F) (v : E) (γ : ℝ) (s : E) :
    nlsRegModel r J v γ s = (1 / 2 : ℝ) * ‖J v s + r v‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖s‖ ^ 2 := by rfl

/-- At zero step `s = 0`, the regularized quadratic model equals `nlsObjective r v`. -/
@[simp, grind =]
theorem nlsRegModel_zero (r : E → F) (J : E → E →L[ℝ] F) (v : E) (γ : ℝ) :
    nlsRegModel r J v γ 0 = nlsObjective r v := by
  rw [nlsRegModel_def, nlsObjective_def, map_zero, zero_add, norm_zero]
  ring

/-- Actual-to-predicted reduction ratio
`(nlsObjective r v - nlsObjective r (v + s)) / (nlsObjective r v - nlsRegModel r J v γ s)` for a
trial step `s` at iterate `v` with regularization parameter `γ`. -/
noncomputable def nlsRegRatio (r : E → F) (J : E → E →L[ℝ] F) (v : E) (γ : ℝ) (s : E) : ℝ :=
  (nlsObjective r v - nlsObjective r (v + s)) / (nlsObjective r v - nlsRegModel r J v γ s)

/-- Defining formula for `PaperLib.Optimization.nlsRegRatio`. -/
theorem nlsRegRatio_def (r : E → F) (J : E → E →L[ℝ] F) (v : E) (γ : ℝ) (s : E) :
    nlsRegRatio r J v γ s =
      (nlsObjective r v - nlsObjective r (v + s)) /
        (nlsObjective r v - nlsRegModel r J v γ s) := by rfl

end RegModelNormed

section RegModelHilbert

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Second-order Taylor-like expansion of the regularized quadratic model around `s = 0`:
`nlsRegModel r J v γ s = nlsObjective r v + ⟪nlsGrad r J v, s⟫ + (1 / 2) * ‖J v s‖ ^ 2 +
(1 / 2) * γ * ‖s‖ ^ 2`. -/
theorem nlsRegModel_eq_expansion (r : E → F) (J : E → E →L[ℝ] F) (v : E) (γ : ℝ) (s : E) :
    nlsRegModel r J v γ s =
      nlsObjective r v + ⟪nlsGrad r J v, s⟫ + (1 / 2 : ℝ) * ‖J v s‖ ^ 2 +
        (1 / 2 : ℝ) * γ * ‖s‖ ^ 2 := by
  rw [nlsRegModel_def, nlsObjective_def, norm_add_sq_real, real_inner_comm (r v) (J v s),
    ← inner_nlsGrad_eq]
  ring

/-- Exact quadratic excess identity around any solution `s` of the regularized normal equation:
`nlsRegModel r J v γ u - nlsRegModel r J v γ s = (1 / 2) * ‖J v (u - s)‖ ^ 2 +
(1 / 2) * γ * ‖u - s‖ ^ 2`. -/
theorem nlsRegModel_sub_of_isRegGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F} {v : E}
    {γ : ℝ} {s : E} (hs : IsRegGaussNewtonStep (J v) (r v) γ s) (u : E) :
    nlsRegModel r J v γ u - nlsRegModel r J v γ s =
      (1 / 2 : ℝ) * ‖J v (u - s)‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖u - s‖ ^ 2 := by
  set d := u - s
  have hu : u = s + d := (add_sub_cancel s u).symm
  have hg : ⟪nlsGrad r J v, d⟫ = -(⟪J v s, J v d⟫ + γ * ⟪s, d⟫) := by
    have hgrad : nlsGrad r J v = -nlsRegOp (J v) γ s := by
      have hstep := hs
      rw [isRegGaussNewtonStep_iff] at hstep
      rw [nlsGrad_def, hstep, neg_neg]
    rw [hgrad, inner_neg_left, inner_nlsRegOp]
  have hJu : ‖J v u‖ ^ 2 = ‖J v s‖ ^ 2 + 2 * ⟪J v s, J v d⟫ + ‖J v d‖ ^ 2 := by
    rw [hu, map_add, norm_add_sq_real]
  have hsu : ‖u‖ ^ 2 = ‖s‖ ^ 2 + 2 * ⟪s, d⟫ + ‖d‖ ^ 2 := by
    rw [hu, norm_add_sq_real]
  rw [nlsRegModel_eq_expansion r J v γ u, nlsRegModel_eq_expansion r J v γ s, hJu, hsu]
  have hinner_diff : ⟪nlsGrad r J v, u⟫ - ⟪nlsGrad r J v, s⟫ = ⟪nlsGrad r J v, d⟫ := by
    rw [← inner_sub_right]
  linarith

/-- Any regularized Gauss–Newton step with `0 ≤ γ` is a global minimizer of `nlsRegModel r J v γ`
over `E`. -/
theorem isMinOn_nlsRegModel_of_isRegGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F} {v : E}
    {γ : ℝ} {s : E} (hγ : 0 ≤ γ) (hs : IsRegGaussNewtonStep (J v) (r v) γ s) :
    IsMinOn (nlsRegModel r J v γ) univ s := by
  rw [isMinOn_iff]
  intro u _
  have hdiff := nlsRegModel_sub_of_isRegGaussNewtonStep hs u
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖J v (u - s)‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖u - s‖ ^ 2 := by
    positivity
  linarith

/-- For `γ > 0`, `regGaussNewtonStep (J v) (r v) γ` globally minimizes `nlsRegModel r J v γ` over
`E`. -/
theorem isMinOn_nlsRegModel_regGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F} {v : E} {γ : ℝ}
    (hγ : 0 < γ) :
    IsMinOn (nlsRegModel r J v γ) univ (regGaussNewtonStep (J v) (r v) γ) :=
  isMinOn_nlsRegModel_of_isRegGaussNewtonStep hγ.le (isRegGaussNewtonStep_regGaussNewtonStep hγ)

/-- Exact predicted decrease along any regularized Gauss–Newton step:
`nlsObjective r v - nlsRegModel r J v γ s = (1 / 2) * ‖J v s‖ ^ 2 + (1 / 2) * γ * ‖s‖ ^ 2`. -/
theorem nlsObjective_sub_nlsRegModel_of_isRegGaussNewtonStep {r : E → F} {J : E → E →L[ℝ] F}
    {v : E} {γ : ℝ} {s : E} (hs : IsRegGaussNewtonStep (J v) (r v) γ s) :
    nlsObjective r v - nlsRegModel r J v γ s =
      (1 / 2 : ℝ) * ‖J v s‖ ^ 2 + (1 / 2 : ℝ) * γ * ‖s‖ ^ 2 := by
  have h0 := nlsRegModel_sub_of_isRegGaussNewtonStep hs 0
  simpa [zero_sub, map_neg, norm_neg] using h0

/-- Strict positivity of the predicted model decrease at every non-stationary point for `γ > 0`. -/
theorem nlsObjective_sub_nlsRegModel_pos {r : E → F} {J : E → E →L[ℝ] F} {v : E} {γ : ℝ}
    (hγ : 0 < γ) (hg : nlsGrad r J v ≠ 0) :
    0 < nlsObjective r v - nlsRegModel r J v γ (regGaussNewtonStep (J v) (r v) γ) := by
  set s := regGaussNewtonStep (J v) (r v) γ
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hg0 : (J v).adjoint (r v) = 0 := (regGaussNewtonStep_eq_zero_iff hγ).1 hs0
    exact hg (by rw [nlsGrad_def, hg0])
  rw [nlsObjective_sub_nlsRegModel_of_isRegGaussNewtonStep
    (isRegGaussNewtonStep_regGaussNewtonStep hγ)]
  have hs_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hs_ne)
  nlinarith

/-- Cauchy gradient lower bound on the predicted model decrease for `γ > 0`:
`‖nlsGrad r J v‖ ^ 2 / (2 * (‖J v‖ ^ 2 + γ)) ≤ nlsObjective r v -
nlsRegModel r J v γ (regGaussNewtonStep (J v) (r v) γ)`. -/
theorem div_norm_nlsGrad_sq_le_predictedDecrease {r : E → F} {J : E → E →L[ℝ] F} {v : E}
    {γ : ℝ} (hγ : 0 < γ) :
    ‖nlsGrad r J v‖ ^ 2 / (2 * (‖J v‖ ^ 2 + γ)) ≤
      nlsObjective r v - nlsRegModel r J v γ (regGaussNewtonStep (J v) (r v) γ) := by
  set s := regGaussNewtonStep (J v) (r v) γ
  have hs : IsRegGaussNewtonStep (J v) (r v) γ s := isRegGaussNewtonStep_regGaussNewtonStep hγ
  have hgrad_eq : nlsGrad r J v = -((J v).adjoint (J v s) + γ • s) := by
    have h := hs
    rw [isRegGaussNewtonStep_iff, nlsRegOp_apply] at h
    rw [nlsGrad_def, ← neg_neg ((J v).adjoint (r v)), ← h]
  have hnorm_grad : ‖nlsGrad r J v‖ ≤ ‖J v‖ * ‖J v s‖ + γ * ‖s‖ := by
    rw [hgrad_eq, norm_neg]
    calc
      ‖(J v).adjoint (J v s) + γ • s‖
          ≤ ‖(J v).adjoint (J v s)‖ + ‖γ • s‖ := norm_add_le _ _
      _ ≤ ‖(J v).adjoint‖ * ‖J v s‖ + ‖γ‖ * ‖s‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (norm_smul γ s).le
      _ = ‖J v‖ * ‖J v s‖ + γ * ‖s‖ := by
        rw [LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hγ.le]
  have hsq_grad : ‖nlsGrad r J v‖ ^ 2 ≤ (‖J v‖ * ‖J v s‖ + γ * ‖s‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_grad 2
  have hcs : (‖J v‖ * ‖J v s‖ + γ * ‖s‖) ^ 2 ≤
      (‖J v‖ ^ 2 + γ) * (‖J v s‖ ^ 2 + γ * ‖s‖ ^ 2) := by
    linarith [mul_nonneg hγ.le (sq_nonneg (‖J v‖ * ‖s‖ - ‖J v s‖))]
  rw [div_le_iff₀' (by linarith [sq_nonneg ‖J v‖]),
    nlsObjective_sub_nlsRegModel_of_isRegGaussNewtonStep hs]
  linarith

end RegModelHilbert

/-! ### Adaptive regularization state machine and parameter bound -/

section RegState

/-- State of the adaptive regularized Gauss–Newton (Levenberg–Marquardt) method, pairing the
current iterate `iterate : E` with the regularization parameter `regParam : ℝ`. -/
@[ext]
structure RegGNState (E : Type*) where
  /-- Current iterate in parameter space `E`. -/
  iterate : E
  /-- Current regularization parameter `γ_k`. -/
  regParam : ℝ

end RegState

section AdaptiveRegGN

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One step of the adaptive regularized Gauss–Newton method with step-acceptance thresholds
`η₁, η₂` and regularization scaling factors `σ₁, σ₂`. -/
noncomputable def regGNNext (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ)
    (st : RegGNState E) : RegGNState E :=
  let s := regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam
  let ρ := nlsRegRatio r J st.iterate st.regParam s
  { iterate := if η₁ ≤ ρ then st.iterate + s else st.iterate
    regParam :=
      if η₂ ≤ ρ then σ₁ * st.regParam
      else if η₁ ≤ ρ then st.regParam
      else σ₂ * st.regParam }

/-- Defining formula for `PaperLib.Optimization.regGNNext`. -/
theorem regGNNext_def (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ) (st : RegGNState E) :
    regGNNext r J η₁ η₂ σ₁ σ₂ st =
      let s := regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam
      let ρ := nlsRegRatio r J st.iterate st.regParam s
      { iterate := if η₁ ≤ ρ then st.iterate + s else st.iterate
        regParam :=
          if η₂ ≤ ρ then σ₁ * st.regParam
          else if η₁ ≤ ρ then st.regParam
          else σ₂ * st.regParam } := by rfl

/-- Next-iterate formula for `PaperLib.Optimization.regGNNext`. -/
@[simp, grind =]
theorem regGNNext_iterate (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ)
    (st : RegGNState E) :
    (regGNNext r J η₁ η₂ σ₁ σ₂ st).iterate =
      if η₁ ≤ nlsRegRatio r J st.iterate st.regParam
          (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam) then
        st.iterate + regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam
      else st.iterate := by rfl

/-- Next-regularization-parameter formula for `PaperLib.Optimization.regGNNext`. -/
@[simp, grind =]
theorem regGNNext_regParam (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ)
    (st : RegGNState E) :
    (regGNNext r J η₁ η₂ σ₁ σ₂ st).regParam =
      if η₂ ≤ nlsRegRatio r J st.iterate st.regParam
          (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam) then
        σ₁ * st.regParam
      else if η₁ ≤ nlsRegRatio r J st.iterate st.regParam
          (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam) then
        st.regParam
      else σ₂ * st.regParam := by rfl

/-- Stationary iterate invariance: if `0 < st.regParam` and `nlsGrad r J st.iterate = 0`, then
`regGNNext` leaves `st.iterate` unchanged regardless of acceptance thresholds. -/
theorem regGNNext_iterate_of_grad_eq_zero {r : E → F} {J : E → E →L[ℝ] F}
    {η₁ η₂ σ₁ σ₂ : ℝ} {st : RegGNState E} (hγ : 0 < st.regParam)
    (hg : nlsGrad r J st.iterate = 0) :
    (regGNNext r J η₁ η₂ σ₁ σ₂ st).iterate = st.iterate := by
  have hs0 : regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam = 0 :=
    (regGaussNewtonStep_eq_zero_iff hγ).2 (by rwa [← nlsGrad_def])
  rw [regGNNext_iterate, hs0]
  split_ifs <;> simp

/-- Positivity preservation of `regParam` across `regGNNext` when `0 < σ₁` and `0 < σ₂`. -/
theorem regGNNext_regParam_pos {r : E → F} {J : E → E →L[ℝ] F} {η₁ η₂ σ₁ σ₂ : ℝ}
    {st : RegGNState E} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hγ : 0 < st.regParam) :
    0 < (regGNNext r J η₁ η₂ σ₁ σ₂ st).regParam := by
  rw [regGNNext_regParam]
  split_ifs <;> positivity

/-- Accepted-step sufficient decrease: when `0 < st.regParam` and the reduction ratio meets `η₁`,
actual objective decrease is at least `η₁` times predicted model decrease. -/
theorem mul_predictedDecrease_le_sub_of_le_nlsRegRatio {r : E → F} {J : E → E →L[ℝ] F}
    {η₁ η₂ σ₁ σ₂ : ℝ} {st : RegGNState E} (hγ : 0 < st.regParam)
    (hacc : η₁ ≤ nlsRegRatio r J st.iterate st.regParam
      (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam)) :
    η₁ * (nlsObjective r st.iterate - nlsRegModel r J st.iterate st.regParam
        (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam)) ≤
      nlsObjective r st.iterate - nlsObjective r (regGNNext r J η₁ η₂ σ₁ σ₂ st).iterate := by
  rw [regGNNext_iterate, ite_eq_left hacc]
  by_cases hg : nlsGrad r J st.iterate = 0
  · have hs0 : regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam = 0 :=
      (regGaussNewtonStep_eq_zero_iff hγ).2 (by rwa [← nlsGrad_def])
    simp [hs0]
  · have hpred : 0 < nlsObjective r st.iterate - nlsRegModel r J st.iterate st.regParam
        (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam) :=
      nlsObjective_sub_nlsRegModel_pos hγ hg
    rw [nlsRegRatio_def] at hacc
    exact (le_div_iff₀ hpred).1 hacc

/-- Monotonicity of objective values across a single `regGNNext` transition for `0 ≤ η₁` and
`0 < st.regParam`. -/
theorem nlsObjective_regGNNext_le {r : E → F} {J : E → E →L[ℝ] F} {η₁ η₂ σ₁ σ₂ : ℝ}
    {st : RegGNState E} (hη₁ : 0 ≤ η₁) (hγ : 0 < st.regParam) :
    nlsObjective r (regGNNext r J η₁ η₂ σ₁ σ₂ st).iterate ≤ nlsObjective r st.iterate := by
  set s := regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam
  by_cases hacc : η₁ ≤ nlsRegRatio r J st.iterate st.regParam s
  · have hdec := mul_predictedDecrease_le_sub_of_le_nlsRegRatio
      (η₂ := η₂) (σ₁ := σ₁) (σ₂ := σ₂) hγ hacc
    have hpred_nonneg : 0 ≤ nlsObjective r st.iterate -
        nlsRegModel r J st.iterate st.regParam s := by
      rw [nlsObjective_sub_nlsRegModel_of_isRegGaussNewtonStep
        (isRegGaussNewtonStep_regGaussNewtonStep hγ)]
      positivity
    linarith [mul_nonneg hη₁ hpred_nonneg]
  · rw [regGNNext_iterate, ite_eq_right hacc]

/-- Adaptive regularized Gauss–Newton state sequence starting at `(v₀, γ₀)`. -/
noncomputable def regGNSeq (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ)
    (v₀ : E) (γ₀ : ℝ) : ℕ → RegGNState E
  | 0 => ⟨v₀, γ₀⟩
  | k + 1 => regGNNext r J η₁ η₂ σ₁ σ₂ (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k)

/-- Initial state of `PaperLib.Optimization.regGNSeq`. -/
@[simp, grind =]
theorem regGNSeq_zero (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ) (v₀ : E) (γ₀ : ℝ) :
    regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ 0 = ⟨v₀, γ₀⟩ := by rfl

/-- One-step recurrence for `PaperLib.Optimization.regGNSeq`. -/
@[simp, grind =]
theorem regGNSeq_succ (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ σ₁ σ₂ : ℝ) (v₀ : E) (γ₀ : ℝ)
    (k : ℕ) :
    regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ (k + 1) =
      regGNNext r J η₁ η₂ σ₁ σ₂ (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k) := by rfl

/-- Classical Levenberg–Marquardt state sequence specializing `PaperLib.Optimization.regGNSeq`
to halving and doubling regularization updates (`σ₁ = 1 / 2`, `σ₂ = 2`). -/
noncomputable def levenbergMarquardtSeq (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ : ℝ)
    (v₀ : E) (γ₀ : ℝ) : ℕ → RegGNState E :=
  regGNSeq r J η₁ η₂ (1 / 2) 2 v₀ γ₀

/-- Defining formula for `PaperLib.Optimization.levenbergMarquardtSeq`. -/
theorem levenbergMarquardtSeq_def (r : E → F) (J : E → E →L[ℝ] F) (η₁ η₂ : ℝ)
    (v₀ : E) (γ₀ : ℝ) :
    levenbergMarquardtSeq r J η₁ η₂ v₀ γ₀ = regGNSeq r J η₁ η₂ (1 / 2) 2 v₀ γ₀ := by rfl

/-- Every regularization parameter along `regGNSeq` stays strictly positive when `0 < σ₁`,
`0 < σ₂`, and `0 < γ₀`. -/
theorem regParam_regGNSeq_pos {r : E → F} {J : E → E →L[ℝ] F} {η₁ η₂ σ₁ σ₂ : ℝ}
    {v₀ : E} {γ₀ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hγ₀ : 0 < γ₀) (k : ℕ) :
    0 < (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k).regParam := by
  induction k with
  | zero => exact hγ₀
  | succ k ih =>
    rw [regGNSeq_succ]
    exact regGNNext_regParam_pos hσ₁ hσ₂ ih

/-- Objective values along `regGNSeq` form an antitone sequence when `0 < η₁`, `0 < σ₁`, `0 < σ₂`,
and `0 < γ₀`. -/
theorem nlsObjective_regGNSeq_antitone {r : E → F} {J : E → E →L[ℝ] F} {η₁ η₂ σ₁ σ₂ : ℝ}
    {v₀ : E} {γ₀ : ℝ} (hη₁ : 0 < η₁) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hγ₀ : 0 < γ₀) :
    Antitone (fun k : ℕ ↦ nlsObjective r (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k).iterate) :=
  antitone_nat_of_succ_le fun k ↦
    nlsObjective_regGNNext_le hη₁.le (regParam_regGNSeq_pos hσ₁ hσ₂ hγ₀ k)

/-- Model majorization under gradient Lipschitz smoothness: whenever `nlsObjective r` has
`L_g`-Lipschitz gradient `nlsGrad r J` and `L_g ≤ γ`, `nlsRegModel r J v γ s` majorizes
`nlsObjective r (v + s)` for every `v s : E`. -/
theorem nlsObjective_add_le_nlsRegModel_of_hasLipschitzGrad {r : E → F} {J : E → E →L[ℝ] F}
    {L_g γ : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L_g (nlsObjective r) (nlsGrad r J))
    (hLγ : L_g ≤ γ) (v s : E) :
    nlsObjective r (v + s) ≤ nlsRegModel r J v γ s := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq v (v + s)
  rw [add_sub_cancel_left] at hdesc
  rw [nlsRegModel_eq_expansion]
  have hquad : L_g / 2 * ‖s‖ ^ 2 ≤ (1 / 2 : ℝ) * γ * ‖s‖ ^ 2 := by
    have hhalf : L_g / 2 ≤ (1 / 2 : ℝ) * γ := by linarith
    exact mul_le_mul_of_nonneg_right hhalf (sq_nonneg ‖s‖)
  linarith [sq_nonneg ‖J v s‖]

/-- Whenever `nlsObjective r` has `L_g`-Lipschitz gradient `nlsGrad r J`, `0 < γ`, `L_g ≤ γ`, and
`nlsGrad r J v ≠ 0`, the reduction ratio at `regGaussNewtonStep (J v) (r v) γ` is at least `1`. -/
theorem one_le_nlsRegRatio_of_hasLipschitzGrad {r : E → F} {J : E → E →L[ℝ] F} {L_g γ : ℝ}
    {v : E} (hsmooth : TauCeti.HasLipschitzGrad L_g (nlsObjective r) (nlsGrad r J))
    (hγ : 0 < γ) (hLγ : L_g ≤ γ) (hg : nlsGrad r J v ≠ 0) :
    1 ≤ nlsRegRatio r J v γ (regGaussNewtonStep (J v) (r v) γ) := by
  set s := regGaussNewtonStep (J v) (r v) γ
  have hpred : 0 < nlsObjective r v - nlsRegModel r J v γ s :=
    nlsObjective_sub_nlsRegModel_pos hγ hg
  have hmaj : nlsObjective r (v + s) ≤ nlsRegModel r J v γ s :=
    nlsObjective_add_le_nlsRegModel_of_hasLipschitzGrad hsmooth hLγ v s
  rw [nlsRegRatio_def, one_le_div hpred]
  linarith

/-- Uniform upper bound on the adaptive regularization parameter: along any non-stationary prefix
`(∀ j < k, nlsGrad r J (regGNSeq ... j).iterate ≠ 0)` under `η₂ < 1`, `0 < σ₁ ≤ 1`, `0 < σ₂`,
`0 < γ₀`, and `L_g`-Lipschitz gradient, `(regGNSeq ... k).regParam ≤ max γ₀ (σ₂ * L_g)`. -/
theorem regParam_regGNSeq_le_max {r : E → F} {J : E → E →L[ℝ] F} {η₁ η₂ σ₁ σ₂ L_g : ℝ}
    {v₀ : E} {γ₀ : ℝ} {k : ℕ}
    (hη₂ : η₂ < 1) (hσ₁ : 0 < σ₁) (hσ₁_le : σ₁ ≤ 1) (hσ₂ : 0 < σ₂) (hγ₀ : 0 < γ₀)
    (hsmooth : TauCeti.HasLipschitzGrad L_g (nlsObjective r) (nlsGrad r J))
    (hg : ∀ j < k, nlsGrad r J (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ j).iterate ≠ 0) :
    (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k).regParam ≤ max γ₀ (σ₂ * L_g) := by
  induction k with
  | zero => exact le_max_left γ₀ (σ₂ * L_g)
  | succ k ih =>
    have ih_k : (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k).regParam ≤ max γ₀ (σ₂ * L_g) :=
      ih fun j hj ↦ hg j (Nat.lt_succ_of_lt hj)
    set st := regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k
    have hγk : 0 < st.regParam := regParam_regGNSeq_pos hσ₁ hσ₂ hγ₀ k
    have hgk : nlsGrad r J st.iterate ≠ 0 := hg k (Nat.lt_succ_self k)
    have hshrink : σ₁ * st.regParam ≤ max γ₀ (σ₂ * L_g) :=
      (mul_le_of_le_one_left hγk.le hσ₁_le).trans ih_k
    rw [regGNSeq_succ, regGNNext_regParam]
    by_cases hL : L_g ≤ st.regParam
    · have hρ : 1 ≤ nlsRegRatio r J st.iterate st.regParam
          (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam) :=
        one_le_nlsRegRatio_of_hasLipschitzGrad hsmooth hγk hL hgk
      rw [ite_eq_left (hη₂.le.trans hρ)]
      exact hshrink
    · have hlt : st.regParam < L_g := not_le.1 hL
      split_ifs
      · exact hshrink
      · exact ih_k
      · exact (mul_le_mul_of_nonneg_left hlt.le hσ₂.le).trans (le_max_right γ₀ (σ₂ * L_g))

/-! ### Global convergence to stationarity -/

private noncomputable abbrev regStateRatio (r : E → F) (J : E → E →L[ℝ] F)
    (st : RegGNState E) : ℝ :=
  nlsRegRatio r J st.iterate st.regParam
    (regGaussNewtonStep (J st.iterate) (r st.iterate) st.regParam)

private lemma exists_first_succ_iterate_eq {r : E → F} {J : E → E →L[ℝ] F}
    {η₁ η₂ σ₁ σ₂ : ℝ} {v₀ : E} {γ₀ : ℝ} :
    ∀ d k : ℕ,
      η₁ ≤ regStateRatio r J (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ (k + d)) →
      ∃ j ≥ k,
        η₁ ≤ regStateRatio r J (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ j) ∧
        (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ j).iterate =
          (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k).iterate
  | 0, k, h => ⟨k, le_rfl, by simpa using h, rfl⟩
  | d + 1, k, h => by
    set seq := regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀
    by_cases hk : η₁ ≤ regStateRatio r J (seq k)
    · exact ⟨k, le_rfl, hk, rfl⟩
    · have h_next : η₁ ≤ regStateRatio r J (seq ((k + 1) + d)) := by
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using h
      obtain ⟨j, hjk1, hj_acc, hj_eq⟩ := exists_first_succ_iterate_eq d (k + 1) h_next
      have h_iter : (seq (k + 1)).iterate = (seq k).iterate := by
        dsimp only [seq]
        rw [regGNSeq_succ, regGNNext_iterate, ite_eq_right hk]
      exact ⟨j, Nat.le_of_succ_le hjk1, hj_acc, hj_eq.trans h_iter⟩

/-- Global stationarity convergence of the adaptive regularized Gauss–Newton method on real
Hilbert spaces, with **no full-rank or injectivity hypothesis on `J`**: if `0 < η₁ ≤ η₂ < 1`,
`0 < σ₁ ≤ 1 < σ₂`, `0 < γ₀`, `r` is globally bounded (`‖r v‖ ≤ ω`) and `L_r`-Lipschitz with
`L_J`-Lipschitz Fréchet derivative `J`, then `nlsGrad r J (regGNSeq ... k).iterate → 0`. -/
theorem tendsto_nlsGrad_regGNSeq_zero {r : E → F} {J : E → E →L[ℝ] F}
    {η₁ η₂ σ₁ σ₂ ω L_r L_J γ₀ : ℝ} {v₀ : E}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1)
    (hσ₁ : 0 < σ₁) (hσ₁_le : σ₁ ≤ 1) (hσ₂ : 1 < σ₂) (hγ₀ : 0 < γ₀)
    (hω : 0 ≤ ω) (hLr : 0 ≤ L_r) (hLJ : 0 ≤ L_J)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖) :
    Tendsto (fun k : ℕ ↦ nlsGrad r J (regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀ k).iterate)
      atTop (𝓝 0) := by
  set seq := regGNSeq r J η₁ η₂ σ₁ σ₂ v₀ γ₀
  have hσ₂_pos : 0 < σ₂ := zero_lt_one.trans hσ₂
  have hγ_pos : ∀ k : ℕ, 0 < (seq k).regParam := regParam_regGNSeq_pos hσ₁ hσ₂_pos hγ₀
  by_cases hex : ∃ k₀ : ℕ, nlsGrad r J (seq k₀).iterate = 0
  · obtain ⟨k₀, hk₀⟩ := hex
    have hconst : ∀ m : ℕ, (seq (k₀ + m)).iterate = (seq k₀).iterate := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        have hstep : (seq ((k₀ + m) + 1)).iterate = (seq (k₀ + m)).iterate := by
          dsimp only [seq]; rw [regGNSeq_succ]
          exact regGNNext_iterate_of_grad_eq_zero (hγ_pos (k₀ + m)) (ih.symm ▸ hk₀)
        exact Nat.add_assoc k₀ m 1 ▸ hstep.trans ih
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    rw [show (seq k).iterate = (seq k₀).iterate by
      simpa [Nat.add_sub_of_le hk] using hconst (k - k₀), hk₀]
  · push Not at hex
    have hsmooth : TauCeti.HasLipschitzGrad (L_r ^ 2 + ω * L_J) (nlsObjective r) (nlsGrad r J) :=
      hasLipschitzGrad_nlsObjective hω hLr hLJ hr_bdd hr_deriv hr_lip hJ_lip
    set γ_max : ℝ := max γ₀ (σ₂ * (L_r ^ 2 + ω * L_J))
    have hγ_max_pos : 0 < γ_max := hγ₀.trans_le (le_max_left _ _)
    have hγ_le : ∀ k : ℕ, (seq k).regParam ≤ γ_max := fun k ↦
      regParam_regGNSeq_le_max hη₂ hσ₁ hσ₁_le hσ₂_pos hγ₀ hsmooth fun j _ ↦ hex j
    have h_unbdd_succ : ∀ k : ℕ, ∃ j ≥ k, η₁ ≤ regStateRatio r J (seq j) := fun k ↦ by
      by_contra! hno
      have hpow : ∀ m : ℕ, (seq (k + m)).regParam = σ₂ ^ m * (seq k).regParam := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hm : ¬ η₁ ≤ regStateRatio r J (seq (k + m)) :=
            not_le.2 (hno (k + m) (Nat.le_add_right k m))
          have hm₂ : ¬ η₂ ≤ regStateRatio r J (seq (k + m)) := fun h₂ ↦ hm (hη₁₂.trans h₂)
          have hstep : (seq ((k + m) + 1)).regParam = σ₂ * (seq (k + m)).regParam := by
            dsimp only [seq]
            rw [regGNSeq_succ, regGNNext_regParam, ite_eq_right hm₂, ite_eq_right hm]
          rw [← Nat.add_assoc, hstep, ih]; ring
      obtain ⟨m, hm⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hσ₂).atTop_mul_const
        (hγ_pos k)).eventually_gt_atTop γ_max).exists
      linarith [hpow m, hγ_le (k + m)]
    set fSeq : ℕ → ℝ := fun k ↦ nlsObjective r (seq k).iterate
    have hf_lim : Tendsto fSeq atTop (𝓝 (⨅ k, fSeq k)) :=
      tendsto_atTop_ciInf (nlsObjective_regGNSeq_antitone hη₁ hσ₁ hσ₂_pos hγ₀)
        ⟨0, by rintro _ ⟨k, rfl⟩; exact nlsObjective_nonneg _ _⟩
    have hf_diff : Tendsto (fun j : ℕ ↦ fSeq j - fSeq (j + 1)) atTop (𝓝 0) := by
      simpa [sub_self] using hf_lim.sub ((tendsto_add_atTop_iff_nat 1).2 hf_lim)
    set c : ℝ := η₁ / (2 * (L_r ^ 2 + γ_max))
    have hc_pos : 0 < c := div_pos hη₁ (by linarith [sq_nonneg L_r])
    have hstep_grad : ∀ j : ℕ, η₁ ≤ regStateRatio r J (seq j) →
        c * ‖nlsGrad r J (seq j).iterate‖ ^ 2 ≤ fSeq j - fSeq (j + 1) := fun j hj ↦ by
      have hJ_sq : ‖J (seq j).iterate‖ ^ 2 ≤ L_r ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_fderiv_le_of_lipschitz hLr (hr_deriv (seq j).iterate) hr_lip) 2
      have hden_j_pos : 0 < 2 * (‖J (seq j).iterate‖ ^ 2 + (seq j).regParam) := by
        linarith [sq_nonneg ‖J (seq j).iterate‖, hγ_pos j]
      have hcauchy := (div_le_div_of_nonneg_left (sq_nonneg ‖nlsGrad r J (seq j).iterate‖)
        hden_j_pos (by linarith [hγ_le j] : 2 * (‖J (seq j).iterate‖ ^ 2 + (seq j).regParam) ≤
          2 * (L_r ^ 2 + γ_max))).trans (div_norm_nlsGrad_sq_le_predictedDecrease (hγ_pos j))
      have hstep_dec : η₁ * (nlsObjective r (seq j).iterate -
          nlsRegModel r J (seq j).iterate (seq j).regParam
            (regGaussNewtonStep (J (seq j).iterate) (r (seq j).iterate) (seq j).regParam)) ≤
          fSeq j - fSeq (j + 1) := by
        dsimp only [fSeq, seq]; rw [regGNSeq_succ]
        exact mul_predictedDecrease_le_sub_of_le_nlsRegRatio (hγ_pos j) hj
      have hmul := (mul_le_mul_of_nonneg_left hcauchy hη₁.le).trans hstep_dec
      rwa [show c * ‖nlsGrad r J (seq j).iterate‖ ^ 2 =
        η₁ * (‖nlsGrad r J (seq j).iterate‖ ^ 2 / (2 * (L_r ^ 2 + γ_max))) by dsimp [c]; ring]
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 hf_diff) (c * ε ^ 2)
      (mul_pos hc_pos (sq_pos_of_pos hε))
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨j₀, hj₀k, hj₀_acc⟩ := h_unbdd_succ k
    obtain ⟨j, hjk, hj_acc, hj_eq⟩ := exists_first_succ_iterate_eq (j₀ - k) k
      (by simpa [Nat.add_sub_of_le hj₀k] using hj₀_acc)
    have hf_lt : fSeq j - fSeq (j + 1) < c * ε ^ 2 := by
      have hdist := hK j (hk.trans hjk)
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hsq_lt : ‖nlsGrad r J (seq k).iterate‖ ^ 2 < ε ^ 2 :=
      lt_of_mul_lt_mul_left ((hj_eq ▸ hstep_grad j hj_acc).trans_lt hf_lt) hc_pos.le
    have hnorm_lt : ‖nlsGrad r J (seq k).iterate‖ < ε := by
      by_contra! hge; linarith [pow_le_pow_left₀ hε.le hge 2]
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hnorm_lt

/-- Global stationarity convergence of the classical Levenberg–Marquardt sequence (`σ₁ = 1 / 2`,
`σ₂ = 2`) from any `v₀ : E` and `γ₀ > 0`, requiring no full-rank assumption on `J`. -/
theorem tendsto_nlsGrad_levenbergMarquardtSeq_zero {r : E → F} {J : E → E →L[ℝ] F}
    {η₁ η₂ ω L_r L_J γ₀ : ℝ} {v₀ : E}
    (hη₁ : 0 < η₁) (hη₁₂ : η₁ ≤ η₂) (hη₂ : η₂ < 1) (hγ₀ : 0 < γ₀)
    (hω : 0 ≤ ω) (hLr : 0 ≤ L_r) (hLJ : 0 ≤ L_J)
    (hr_bdd : ∀ v : E, ‖r v‖ ≤ ω)
    (hr_deriv : ∀ v : E, HasFDerivAt r (J v) v)
    (hr_lip : ∀ x y : E, ‖r x - r y‖ ≤ L_r * ‖x - y‖)
    (hJ_lip : ∀ x y : E, ‖J x - J y‖ ≤ L_J * ‖x - y‖) :
    Tendsto (fun k : ℕ ↦ nlsGrad r J (levenbergMarquardtSeq r J η₁ η₂ v₀ γ₀ k).iterate)
      atTop (𝓝 0) := by
  rw [levenbergMarquardtSeq_def]
  exact tendsto_nlsGrad_regGNSeq_zero hη₁ hη₁₂ hη₂ (by norm_num) (by norm_num) (by norm_num)
    hγ₀ hω hLr hLJ hr_bdd hr_deriv hr_lip hJ_lip

end AdaptiveRegGN

/-! ### Rank-deficient convergence and hypothesis-sharpness witnesses -/

section Witnesses

private noncomputable def sinShiftResidual (c v : ℝ) : ℝ := Real.sin v + c

private noncomputable def rankDefJacobian (v : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (Real.cos v)

private lemma norm_sinShiftResidual_le {c : ℝ} (hc : 0 ≤ c) (v : ℝ) :
    ‖sinShiftResidual c v‖ ≤ c + 1 := by
  rw [sinShiftResidual, Real.norm_eq_abs]
  linarith [abs_add_le (Real.sin v) c, Real.abs_sin_le_one v, abs_of_nonneg hc]

private lemma hasFDerivAt_sinShiftResidual (c v : ℝ) :
    HasFDerivAt (sinShiftResidual c) (rankDefJacobian v) v :=
  ((Real.hasDerivAt_sin v).add_const c).hasFDerivAt.congr_fderiv (by ext; simp [rankDefJacobian])

private lemma norm_rankDefJacobian_le_one (v : ℝ) : ‖rankDefJacobian v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simp only [rankDefJacobian, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_mul]
  linarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one v) (abs_nonneg z)]

private lemma norm_sinShiftResidual_sub_le (c x y : ℝ) :
    ‖sinShiftResidual c x - sinShiftResidual c y‖ ≤ 1 * ‖x - y‖ :=
  Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun t _ ↦ (hasFDerivAt_sinShiftResidual c t).hasFDerivWithinAt)
    (fun t _ ↦ norm_rankDefJacobian_le_one t) convex_univ (mem_univ y) (mem_univ x)

private lemma norm_rankDefJacobian_sub_le (x y : ℝ) :
    ‖rankDefJacobian x - rankDefJacobian y‖ ≤ 1 * ‖x - y‖ := by
  have hcos : ‖Real.cos x - Real.cos y‖ ≤ 1 * ‖x - y‖ := by
    have hd : ∀ t : ℝ, HasFDerivAt Real.cos
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (-Real.sin t)) t := fun t ↦
      (Real.hasDerivAt_cos t).hasFDerivAt.congr_fderiv (by ext; simp)
    have hbd : ∀ t : ℝ, ‖ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (-Real.sin t)‖ ≤ 1 := fun t ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_neg]
      linarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg z)]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun t _ ↦ (hd t).hasFDerivWithinAt) (fun t _ ↦ hbd t) convex_univ (mem_univ y) (mem_univ x)
  rw [one_mul] at hcos ⊢
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have hsub : (rankDefJacobian x - rankDefJacobian y) z = z * (Real.cos x - Real.cos y) := by
    simp [rankDefJacobian, mul_sub]
  rw [hsub, Real.norm_eq_abs, abs_mul, mul_comm]
  rw [Real.norm_eq_abs] at hcos ⊢
  exact mul_le_mul_of_nonneg_right hcos (abs_nonneg z)

private lemma real_inner_eq_mul (x y : ℝ) : ⟪x, y⟫ = x * y := by
  calc
    ⟪x, y⟫ = ⟪x • (1 : ℝ), y • (1 : ℝ)⟫ := by simp
    _ = x * (y * ⟪(1 : ℝ), (1 : ℝ)⟫) := by rw [real_inner_smul_left, real_inner_smul_right]
    _ = x * y := by simp

private lemma nlsGrad_sinShiftResidual_zero (c : ℝ) :
    nlsGrad (sinShiftResidual c) rankDefJacobian 0 = c := by
  have h1 : ⟪nlsGrad (sinShiftResidual c) rankDefJacobian 0, (1 : ℝ)⟫ = c := by
    rw [inner_nlsGrad_eq]; simp [sinShiftResidual, rankDefJacobian]
  simpa [real_inner_eq_mul] using h1

/-- Positive rank-deficient convergence witness: there exist a smooth, strictly positive, bounded
residual `r : ℝ → ℝ` (`1 ≤ ‖r v‖ ≤ 3`) and its Fréchet derivative `J : ℝ → ℝ →L[ℝ] ℝ` such that
`J (π / 2) = 0` (violating uniform Jacobian coercivity), `nlsGrad r J 0 ≠ 0`, and yet the
classical Levenberg–Marquardt sequence drives `nlsGrad` to `0` from every initial iterate `v₀ : ℝ`
and every `γ₀ > 0`. -/
theorem exists_rankDeficient_levenbergMarquardtSeq_converges :
    ∃ (r : ℝ → ℝ) (J : ℝ → ℝ →L[ℝ] ℝ),
      (∀ v : ℝ, 1 ≤ ‖r v‖ ∧ ‖r v‖ ≤ 3) ∧
      (∀ v : ℝ, HasFDerivAt r (J v) v) ∧
      (∀ x y : ℝ, ‖r x - r y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ, ‖J x - J y‖ ≤ 1 * ‖x - y‖) ∧
      J (Real.pi / 2) = 0 ∧
      (¬ ∃ ν : ℝ, 0 < ν ∧ ∀ v z : ℝ, ν * ‖z‖ ≤ ‖J v z‖) ∧
      nlsGrad r J 0 ≠ 0 ∧
      ∀ (v₀ : ℝ) {γ₀ : ℝ}, 0 < γ₀ →
        Tendsto
          (fun k : ℕ ↦ nlsGrad r J (levenbergMarquardtSeq r J (1 / 10) (9 / 10) v₀ γ₀ k).iterate)
          atTop (𝓝 0) := by
  have hbdd3 : ∀ v : ℝ, ‖sinShiftResidual 2 v‖ ≤ 3 := fun v ↦ by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using norm_sinShiftResidual_le zero_le_two v
  refine ⟨sinShiftResidual 2, rankDefJacobian, ?_, hasFDerivAt_sinShiftResidual 2,
    norm_sinShiftResidual_sub_le 2, norm_rankDefJacobian_sub_le, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, hbdd3 v⟩
    rw [Real.norm_eq_abs]
    have hsin : -1 ≤ Real.sin v := neg_le_of_abs_le (Real.abs_sin_le_one v)
    exact (by linarith : 1 ≤ Real.sin v + 2).trans (le_abs_self _)
  · ext; simp [rankDefJacobian, Real.cos_pi_div_two]
  · rintro ⟨ν, hν, hcoerc⟩
    have h0 := hcoerc (Real.pi / 2) 1
    simp [rankDefJacobian, Real.cos_pi_div_two] at h0
    linarith
  · rw [nlsGrad_sinShiftResidual_zero]; norm_num
  · intro v₀ γ₀ hγ₀
    exact tendsto_nlsGrad_levenbergMarquardtSeq_zero (by norm_num) (by norm_num) (by norm_num)
      hγ₀ (by norm_num) zero_le_one zero_le_one hbdd3 (hasFDerivAt_sinShiftResidual 2)
      (norm_sinShiftResidual_sub_le 2) norm_rankDefJacobian_sub_le

/-- Sharpness of `0 < γ` for step uniqueness: on any nontrivial real Hilbert space `E`, at `γ = 0`
with `J = 0`, `IsRegGaussNewtonStep 0 r 0` fails to have a unique solution. -/
theorem not_existsUnique_isRegGaussNewtonStep_zero
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (r : F) :
    ¬ ∃! s : E, IsRegGaussNewtonStep (0 : E →L[ℝ] F) r 0 s := by
  rintro ⟨_, _, huniq⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne E
  exact huv ((huniq u (by simp)).trans (huniq v (by simp)).symm)

private lemma stallStep_zero :
    regGaussNewtonStep (rankDefJacobian 0) (sinShiftResidual (2 * Real.pi) 0) 1 = -Real.pi := by
  symm
  refine eq_regGaussNewtonStep_of_isRegGaussNewtonStep zero_lt_one ?_
  rw [isRegGaussNewtonStep_iff]
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_nlsRegOp, inner_neg_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
  simp only [rankDefJacobian, sinShiftResidual, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, real_inner_eq_mul, Real.cos_zero, Real.sin_zero]
  ring

private lemma stallNext_fixed :
    regGNNext (sinShiftResidual (2 * Real.pi)) rankDefJacobian (1 / 10) (9 / 10) (1 / 2) 1
        ⟨0, 1⟩ = ⟨0, 1⟩ := by
  have hres : sinShiftResidual (2 * Real.pi) (0 + -Real.pi) = sinShiftResidual (2 * Real.pi) 0 := by
    simp [sinShiftResidual]
  have hratio : nlsRegRatio (sinShiftResidual (2 * Real.pi)) rankDefJacobian 0 1
      (regGaussNewtonStep (rankDefJacobian 0) (sinShiftResidual (2 * Real.pi) 0) 1) = 0 := by
    rw [stallStep_zero, nlsRegRatio_def, nlsObjective_def, nlsObjective_def, hres, sub_self,
      zero_div]
  ext <;> [rw [regGNNext_iterate, hratio]; rw [regGNNext_regParam, hratio]] <;> norm_num

/-- Sharpness of `1 < σ₂` in `tendsto_nlsGrad_regGNSeq_zero`: when `σ₂ = 1` (failing to increase
`γ` on rejected steps), there exist a bounded smooth residual `r : ℝ → ℝ` and its Fréchet
derivative `J : ℝ → ℝ →L[ℝ] ℝ` satisfying every remaining hypothesis of
`tendsto_nlsGrad_regGNSeq_zero` such that `regGNSeq r J (1 / 10) (9 / 10) (1 / 2) 1 0 1` stalls
permanently at `(0, 1)` with constant nonzero gradient `2π`. -/
theorem exists_regGNSeq_not_tendsto_zero_of_sigma_two_eq_one :
    ∃ (r : ℝ → ℝ) (J : ℝ → ℝ →L[ℝ] ℝ),
      (∀ v : ℝ, ‖r v‖ ≤ 2 * Real.pi + 1) ∧
      (∀ v : ℝ, HasFDerivAt r (J v) v) ∧
      (∀ x y : ℝ, ‖r x - r y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ x y : ℝ, ‖J x - J y‖ ≤ 1 * ‖x - y‖) ∧
      (∀ k : ℕ, regGNSeq r J (1 / 10) (9 / 10) (1 / 2) 1 0 1 k = ⟨0, 1⟩) ∧
      ¬ Tendsto
          (fun k : ℕ ↦ nlsGrad r J (regGNSeq r J (1 / 10) (9 / 10) (1 / 2) 1 0 1 k).iterate)
          atTop (𝓝 0) := by
  have hseq : ∀ k : ℕ,
      regGNSeq (sinShiftResidual (2 * Real.pi)) rankDefJacobian (1 / 10) (9 / 10) (1 / 2) 1
        0 1 k = ⟨0, 1⟩ := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [regGNSeq_succ, ih, stallNext_fixed]
  refine ⟨sinShiftResidual (2 * Real.pi), rankDefJacobian,
    norm_sinShiftResidual_le (by positivity), hasFDerivAt_sinShiftResidual (2 * Real.pi),
    norm_sinShiftResidual_sub_le (2 * Real.pi), norm_rankDefJacobian_sub_le, hseq, fun htend ↦ ?_⟩
  have hconst : (fun k : ℕ ↦ nlsGrad (sinShiftResidual (2 * Real.pi)) rankDefJacobian
      (regGNSeq (sinShiftResidual (2 * Real.pi)) rankDefJacobian (1 / 10) (9 / 10) (1 / 2) 1
        0 1 k).iterate) = fun _ : ℕ ↦ 2 * Real.pi :=
    funext fun k ↦ by rw [hseq k, nlsGrad_sinShiftResidual_zero]
  rw [hconst] at htend
  linarith [tendsto_nhds_unique tendsto_const_nhds htend, Real.pi_pos]

end Witnesses

end PaperLib.Optimization
