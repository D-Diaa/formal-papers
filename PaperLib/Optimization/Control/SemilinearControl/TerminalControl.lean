module

public import PaperLib.Optimization.Control.VariationalDiscretization
public import PaperLib.Optimization.Control.SemilinearControl.LinearGramian

import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Terminal Linear-Quadratic Optimal Control, Adjoint Characterization, and Parametric Continuity

Hilbert-space adjoint characterization, residual-based a posteriori error estimation, reduced-basis
Galerkin projection, parametric continuity, and modal diagonal coefficient bounds for terminal
linear-quadratic optimal control driven by a $C_0$-semigroup $S$ on a real Hilbert space $X$ with
bounded input $B \in \mathcal{L}(U, X)$:
$$\min_{u \in L^2(0, T; U)} \frac{1}{2} \left( \alpha \|y(T) - y_T\|_X^2 +
  \|u\|_{L^2(0, T; U)}^2 \right), \qquad y(T) = S_{\mathbb{R}}(T) y_0 + \Phi_T u.$$

## Main declarations

* `PaperLib.SemilinearControl.terminalControlCost`,
  `PaperLib.SemilinearControl.IsOptimalTerminalControl`,
  `PaperLib.SemilinearControl.existsUnique_isOptimalTerminalControl`.
* `PaperLib.SemilinearControl.finalAdjointOperator`,
  `PaperLib.SemilinearControl.isCoercive_finalAdjointOperator`,
  `PaperLib.SemilinearControl.isUnit_finalAdjointOperator`,
  `PaperLib.SemilinearControl.norm_ringInverse_finalAdjointOperator_le`,
  `PaperLib.SemilinearControl.optimalTerminalAdjoint`,
  `PaperLib.SemilinearControl.optimalTerminalAdjoint_shift_zero`.
* `PaperLib.SemilinearControl.adjointTrajectory`,
  `PaperLib.SemilinearControl.adjointInducedControl`,
  `PaperLib.SemilinearControl.adjointInducedControlLp`,
  `PaperLib.SemilinearControl.adjointInducedState_final`,
  `PaperLib.SemilinearControl.isOptimalTerminalControl_iff_eq_adjointInducedControlLp`,
  `PaperLib.SemilinearControl.optimalTerminalAdjoint_eq_smul_sub_target`.
* `PaperLib.SemilinearControl.terminalAdjointResidual`,
  `PaperLib.SemilinearControl.terminalAdjointEstimator`,
  `PaperLib.SemilinearControl.norm_optimalTerminalAdjoint_sub_le_estimator`,
  `PaperLib.SemilinearControl.estimator_le_opNorm_mul_norm_sub`,
  `PaperLib.SemilinearControl.norm_sq_adjointInducedControlLp_sub_le`,
  `PaperLib.SemilinearControl.norm_adjointInducedState_sub_le`,
  `PaperLib.SemilinearControl.reducedTerminalAdjoint`,
  `PaperLib.SemilinearControl.reducedTerminalAdjoint_isMinOn`,
  `PaperLib.SemilinearControl.apply_reducedTerminalAdjoint_eq_starProjection`,
  `PaperLib.SemilinearControl.basis_expansion_eq_reducedTerminalAdjoint_iff_normal`.
* `PaperLib.SemilinearControl.uniform_opNorm_bound_of_tendstoUniformlyOn`,
  `PaperLib.SemilinearControl.continuous_controllabilityGramian_apply_of_uniform`,
  `PaperLib.SemilinearControl.continuous_optimalTerminalAdjoint_of_uniform`.
* `PaperLib.SemilinearControl.modalGramianWeight`,
  `PaperLib.SemilinearControl.isSymmetric_of_hilbertBasis_modal`,
  `PaperLib.SemilinearControl.controllabilityGramian_apply_of_hilbertBasis_modal`,
  `PaperLib.SemilinearControl.inner_optimalTerminalAdjoint_of_hilbertBasis_modal`,
  `PaperLib.SemilinearControl.abs_inner_optimalTerminalAdjoint_bounds`,
  `PaperLib.SemilinearControl.abs_inner_optimalTerminalAdjoint_bounds_of_spectralGap`.
-/

public section

noncomputable section

open ContinuousLinearMap (adjoint)
open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.SemilinearControl

/-! ### 1. Terminal LQ Tracking Cost Functional and Existence of Optimal Controls -/

section TerminalCost

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U]
variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)

/-- Terminal LQ tracking functional
`J(u) = (1 / 2) * (α * ‖(S(T) y₀ + Φ_T u) - yT‖ ^ 2 + ‖u‖ ^ 2)` on `L²(0, T; U)`. -/
def terminalControlCost (T α : ℝ) (y₀ yT : X) (u : Lp U 2 (volume.restrict (Ioc 0 T))) : ℝ :=
  (1 / 2 : ℝ) *
    (α * ‖(S.realOperator T y₀ + linearReachMap S B (ContinuousLinearMap.id ℝ X) T u) - yT‖ ^ 2 +
      ‖u‖ ^ 2)

theorem terminalControlCost_def (T α : ℝ) (y₀ yT : X) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    terminalControlCost S B T α y₀ yT u = (1 / 2 : ℝ) * (α * ‖(S.realOperator T y₀ +
      linearReachMap S B (ContinuousLinearMap.id ℝ X) T u) - yT‖ ^ 2 + ‖u‖ ^ 2) := by rfl

theorem terminalControlCost_apply (T α : ℝ) (y₀ yT : X) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    terminalControlCost S B T α y₀ yT u = (1 / 2 : ℝ) * (α * ‖(S.realOperator T y₀ +
      linearReachMap S B (ContinuousLinearMap.id ℝ X) T u) - yT‖ ^ 2 + ‖u‖ ^ 2) := by rfl

/-- For `0 ≤ α`, `terminalControlCost` is nonnegative everywhere. -/
theorem terminalControlCost_nonneg (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : X)
    (u : Lp U 2 (volume.restrict (Ioc 0 T))) : 0 ≤ terminalControlCost S B T α y₀ yT u := by
  rw [terminalControlCost_apply]; positivity

/-- Evaluation of `terminalControlCost` on `hu.toLp u` for `0 ≤ T` via `linearMildSolution`. -/
theorem terminalControlCost_toLp {T : ℝ} (hT : 0 ≤ T) (α : ℝ) (y₀ yT : X) {u : ℝ → U}
    (hu : MemLp u 2 (volume.restrict (Ioc 0 T))) :
    terminalControlCost S B T α y₀ yT (hu.toLp u) = (1 / 2 : ℝ) *
      (α * ‖linearMildSolution S B y₀ u T - yT‖ ^ 2 + ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2) := by
  have hmild := map_linearMildSolution_eq_add_linearReachMap S B
    (ContinuousLinearMap.id ℝ X) hT y₀ hu
  simp only [ContinuousLinearMap.id_apply] at hmild
  have hnorm : ‖hu.toLp u‖ ^ 2 = ∫ s in (0 : ℝ)..T, ‖u s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hT, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.coeFn_toLp.mono fun _ hs ↦ by
      dsimp only; rw [hs, real_inner_self_eq_norm_sq])
  rw [terminalControlCost_apply, ← hmild, hnorm]

/-- For `0 < α`, `terminalControlCost` scales `OptimalControl.reducedTrackingCost` at `α⁻¹`. -/
theorem terminalControlCost_eq_mul_reducedTrackingCost (T : ℝ) {α : ℝ} (hα : 0 < α) (y₀ yT : X)
    (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    terminalControlCost S B T α y₀ yT u = α * OptimalControl.reducedTrackingCost
      (linearReachMap S B (ContinuousLinearMap.id ℝ X) T) (S.realOperator T y₀) yT α⁻¹ u := by
  rw [terminalControlCost_apply, OptimalControl.reducedTrackingCost_apply]; field_simp [hα.ne']

/-- Global optimality predicate for `terminalControlCost` over `L²(0, T; U)`. -/
def IsOptimalTerminalControl (T α : ℝ) (y₀ yT : X)
    (u : Lp U 2 (volume.restrict (Ioc 0 T))) : Prop :=
  ∀ v, terminalControlCost S B T α y₀ yT u ≤ terminalControlCost S B T α y₀ yT v

theorem isOptimalTerminalControl_def (T α : ℝ) (y₀ yT : X)
    (u : Lp U 2 (volume.restrict (Ioc 0 T))) : IsOptimalTerminalControl S B T α y₀ yT u =
      ∀ v, terminalControlCost S B T α y₀ yT u ≤ terminalControlCost S B T α y₀ yT v := by rfl

theorem isOptimalTerminalControl_iff {T α : ℝ} {y₀ yT : X}
    {u : Lp U 2 (volume.restrict (Ioc 0 T))} : IsOptimalTerminalControl S B T α y₀ yT u ↔
      ∀ v, terminalControlCost S B T α y₀ yT u ≤ terminalControlCost S B T α y₀ yT v := Iff.rfl

/-- For `0 < α`, `IsOptimalTerminalControl` coincides with `OptimalControl.IsReducedOptimalControl`
on `Set.univ` with weight `α⁻¹`. -/
theorem isOptimalTerminalControl_iff_isReducedOptimalControl (T : ℝ) {α : ℝ} (hα : 0 < α)
    (y₀ yT : X) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    IsOptimalTerminalControl S B T α y₀ yT u ↔ OptimalControl.IsReducedOptimalControl
      (linearReachMap S B (ContinuousLinearMap.id ℝ X) T) (S.realOperator T y₀) yT α⁻¹
      Set.univ u := by
  rw [isOptimalTerminalControl_iff, OptimalControl.isReducedOptimalControl_iff]
  simp only [Set.mem_univ, true_implies, true_and]
  exact forall_congr' fun v ↦ by
    rw [terminalControlCost_eq_mul_reducedTrackingCost S B T hα,
      terminalControlCost_eq_mul_reducedTrackingCost S B T hα, mul_le_mul_iff_right₀ hα]

/-- Existence and uniqueness of the optimal terminal control whenever `0 < α`. -/
theorem existsUnique_isOptimalTerminalControl [CompleteSpace U] (T : ℝ) {α : ℝ} (hα : 0 < α)
    (y₀ yT : X) : ∃! u, IsOptimalTerminalControl S B T α y₀ yT u := by
  simp_rw [isOptimalTerminalControl_iff_isReducedOptimalControl S B T hα]
  exact OptimalControl.existsUnique_isReducedOptimalControl _ _ _ (inv_pos.mpr hα)
    Set.univ_nonempty isClosed_univ convex_univ

end TerminalCost

/-! ### 2. Final-Time Adjoint Operator and Optimal Terminal Adjoint -/

section FinalAdjoint

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)

/-- The **final-time adjoint operator** `A_T = I + α W(T) ∈ ℒ(X)`. -/
def finalAdjointOperator (T α : ℝ) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X + α • controllabilityGramian S B T

theorem finalAdjointOperator_def (T α : ℝ) : finalAdjointOperator S B T α =
    ContinuousLinearMap.id ℝ X + α • controllabilityGramian S B T := by rfl

@[simp, grind =]
theorem finalAdjointOperator_apply (T α : ℝ) (z : X) :
    finalAdjointOperator S B T α z = z + α • controllabilityGramian S B T z := by rfl

/-- `finalAdjointOperator S B T α` is self-adjoint for every `T, α : ℝ`. -/
theorem isSelfAdjoint_finalAdjointOperator (T α : ℝ) :
    IsSelfAdjoint (finalAdjointOperator S B T α) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', finalAdjointOperator_def, map_add,
    ContinuousLinearMap.adjoint_id, LinearIsometryEquiv.map_smulₛₗ, starRingEnd_apply,
    star_trivial, (isSelfAdjoint_controllabilityGramian S B T).adjoint_eq]

/-- Quadratic-form lower bound `‖z‖ ^ 2 ≤ ⟪A_T z, z⟫_ℝ` for `0 ≤ α`. -/
theorem inner_finalAdjointOperator_ge (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (z : X) :
    ‖z‖ ^ 2 ≤ ⟪finalAdjointOperator S B T α z, z⟫_ℝ := by
  rw [finalAdjointOperator_apply, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  linarith [mul_nonneg hα (inner_controllabilityGramian_nonneg S B T z)]

/-- For `0 ≤ α`, the bilinear form `(x, y) ↦ ⟪A_T x, y⟫_ℝ` is coercive with constant `1`. -/
theorem isCoercive_finalAdjointOperator (T : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsCoercive ((innerSL ℝ : X →L[ℝ] X →L[ℝ] ℝ).comp (finalAdjointOperator S B T α)) :=
  ⟨1, one_pos, fun z ↦ by
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, one_mul, sq] using
      inner_finalAdjointOperator_ge S B T hα z⟩

/-- For `0 ≤ α`, `finalAdjointOperator S B T α` is boundedly invertible in `ℒ(X)`. -/
theorem isUnit_finalAdjointOperator (T : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsUnit (finalAdjointOperator S B T α) :=
  ContinuousLinearMap.isUnit_of_coercive (finalAdjointOperator S B T α) (c := 1) one_pos
    fun z ↦ by
      simpa only [RCLike.re_to_real, one_mul] using inner_finalAdjointOperator_ge S B T hα z

/-- For `0 ≤ α`, `‖(I + α W(T))⁻¹‖ ≤ 1`. -/
theorem norm_ringInverse_finalAdjointOperator_le (T : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ‖Ring.inverse (finalAdjointOperator S B T α)‖ ≤ 1 :=
  ContinuousLinearMap.norm_ringInverse_le_of_forall_norm_le zero_le_one fun z ↦ by
    simpa only [one_mul] using ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive
      (finalAdjointOperator S B T α) (c := 1) (fun w ↦ by
        simpa only [RCLike.re_to_real, one_mul] using inner_finalAdjointOperator_ge S B T hα w) z

/-- The **optimal final-time adjoint** `p* = (I + α W(T))⁻¹ (α (S(T) y₀ - yT))`. -/
def optimalTerminalAdjoint (T α : ℝ) (y₀ yT : X) : X :=
  Ring.inverse (finalAdjointOperator S B T α) (α • (S.realOperator T y₀ - yT))

theorem optimalTerminalAdjoint_def (T α : ℝ) (y₀ yT : X) : optimalTerminalAdjoint S B T α y₀ yT =
    Ring.inverse (finalAdjointOperator S B T α) (α • (S.realOperator T y₀ - yT)) := by rfl

theorem finalAdjointOperator_optimalTerminalAdjoint (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : X) :
    finalAdjointOperator S B T α (optimalTerminalAdjoint S B T α y₀ yT) =
      α • (S.realOperator T y₀ - yT) :=
  ContinuousLinearMap.apply_ringInverse_apply (isUnit_finalAdjointOperator S B T hα) _

/-- Uniqueness of the solution to `A_T p = α (S(T) y₀ - yT)` for `0 ≤ α`. -/
theorem eq_optimalTerminalAdjoint_of_apply (T : ℝ) {α : ℝ} (hα : 0 ≤ α) {y₀ yT p : X}
    (hp : finalAdjointOperator S B T α p = α • (S.realOperator T y₀ - yT)) :
    p = optimalTerminalAdjoint S B T α y₀ yT := by
  rw [optimalTerminalAdjoint_def, ← hp,
    ContinuousLinearMap.ringInverse_apply_apply (isUnit_finalAdjointOperator S B T hα)]

/-- Shifting nonzero initial data `y₀` to `0` replaces `yT` by `yT - S(T) y₀`. -/
theorem optimalTerminalAdjoint_shift_zero (T α : ℝ) (y₀ yT : X) :
    optimalTerminalAdjoint S B T α y₀ yT =
      optimalTerminalAdjoint S B T α 0 (yT - S.realOperator T y₀) := by
  simp only [optimalTerminalAdjoint_def, map_zero, zero_sub, neg_sub]

end FinalAdjoint

/-! ### 3. Adjoint Optimality System and Control/State Recovery -/

section OptimalitySystem

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- The **adjoint state trajectory** `φ(t) = S†(T - t) p`. -/
def adjointTrajectory (S : StronglyContinuousSemigroup X) (T : ℝ) (p : X) (t : ℝ) : X :=
  S.hilbertAdjoint.realOperator (T - t) p

theorem adjointTrajectory_def (S : StronglyContinuousSemigroup X) (T : ℝ) (p : X) :
    adjointTrajectory S T p = fun t ↦ S.hilbertAdjoint.realOperator (T - t) p := by rfl

@[simp, grind =]
theorem adjointTrajectory_apply (S : StronglyContinuousSemigroup X) (T : ℝ) (p : X) (t : ℝ) :
    adjointTrajectory S T p t = S.hilbertAdjoint.realOperator (T - t) p := by rfl

/-- Global continuity of `adjointTrajectory S T p` on `ℝ`. -/
theorem continuous_adjointTrajectory (S : StronglyContinuousSemigroup X) (T : ℝ) (p : X) :
    Continuous (adjointTrajectory S T p) :=
  (S.hilbertAdjoint.continuous_realOperator_apply p).comp (continuous_const.sub continuous_id)

variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)

/-- The **adjoint-induced control** `u^p(t) = - B† S†(T - t) p` as a continuous map `ℝ → U`. -/
def adjointInducedControl (T : ℝ) (p : X) (t : ℝ) : U :=
  -adjoint B (S.hilbertAdjoint.realOperator (T - t) p)

theorem adjointInducedControl_def (T : ℝ) (p : X) : adjointInducedControl S B T p =
    fun t ↦ -adjoint B (S.hilbertAdjoint.realOperator (T - t) p) := by rfl

@[simp, grind =]
theorem adjointInducedControl_apply (T : ℝ) (p : X) (t : ℝ) :
    adjointInducedControl S B T p t = -adjoint B (S.hilbertAdjoint.realOperator (T - t) p) := by rfl

/-- Global continuity of `adjointInducedControl S B T p` on `ℝ`. -/
theorem continuous_adjointInducedControl (T : ℝ) (p : X) :
    Continuous (adjointInducedControl S B T p) :=
  (adjoint B).continuous.neg.comp (continuous_adjointTrajectory S T p)

/-- `adjointInducedControl S B T p` belongs to `L²(0, T; U)`. -/
theorem memLp_adjointInducedControl (T : ℝ) (p : X) :
    MemLp (adjointInducedControl S B T p) 2 (volume.restrict (Ioc 0 T)) := by
  have hcont := continuous_adjointInducedControl S B T p
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  exact MemLp.of_bound hcont.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hC s (Ioc_subset_Icc_self hs))

/-- The **`L²(0, T; U)` adjoint-induced control** `u^p = - Φ_T† p`. -/
def adjointInducedControlLp (T : ℝ) (p : X) : Lp U 2 (volume.restrict (Ioc 0 T)) :=
  -adjoint (linearReachMap S B (ContinuousLinearMap.id ℝ X) T) p

theorem adjointInducedControlLp_def (T : ℝ) (p : X) : adjointInducedControlLp S B T p =
    -adjoint (linearReachMap S B (ContinuousLinearMap.id ℝ X) T) p := by rfl

/-- Subtraction linearity of `adjointInducedControlLp` in `p`. -/
theorem adjointInducedControlLp_sub (T : ℝ) (p₁ p₂ : X) :
    adjointInducedControlLp S B T p₁ - adjointInducedControlLp S B T p₂ =
      adjointInducedControlLp S B T (p₁ - p₂) := by
  simp only [adjointInducedControlLp_def, map_sub]; abel

/-- Explicit almost-everywhere formula for `adjointInducedControlLp S B T p` on `(0, T]`. -/
theorem adjointInducedControlLp_coeFn (T : ℝ) (p : X) :
    (adjointInducedControlLp S B T p : ℝ → U) =ᵐ[volume.restrict (Ioc 0 T)]
      adjointInducedControl S B T p := by
  filter_upwards [Lp.coeFn_neg (adjoint (linearReachMap S B (ContinuousLinearMap.id ℝ X) T) p),
    adjoint_linearReachMap_coeFn S B (ContinuousLinearMap.id ℝ X) T p] with s hs1 hs2
  rw [adjointInducedControlLp_def, hs1, Pi.neg_apply, hs2, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, adjointInducedControl_apply]

/-- Identification of `adjointInducedControlLp` with `MemLp.toLp (adjointInducedControl ...)`. -/
theorem adjointInducedControlLp_eq_toLp (T : ℝ) (p : X) : adjointInducedControlLp S B T p =
    (memLp_adjointInducedControl S B T p).toLp (adjointInducedControl S B T p) :=
  Lp.ext ((adjointInducedControlLp_coeFn S B T p).trans
    (memLp_adjointInducedControl S B T p).coeFn_toLp.symm)

@[simp]
theorem linearReachMap_adjointInducedControlLp (T : ℝ) (p : X) :
    linearReachMap S B (ContinuousLinearMap.id ℝ X) T (adjointInducedControlLp S B T p) =
      -controllabilityGramian S B T p := by
  rw [adjointInducedControlLp_def, map_neg, ← ContinuousLinearMap.comp_apply,
    linearReachMap_comp_adjoint, partialGramian_id]

/-- For `0 ≤ T`, `linearMildSolution S B y₀ (adjointInducedControl S B T p) T = S(T) y₀ - W(T) p`.
-/
theorem adjointInducedState_final {T : ℝ} (hT : 0 ≤ T) (y₀ p : X) :
    linearMildSolution S B y₀ (adjointInducedControl S B T p) T =
      S.realOperator T y₀ - controllabilityGramian S B T p := by
  have h1 := map_linearMildSolution_eq_add_linearReachMap S B (ContinuousLinearMap.id ℝ X) hT y₀
    (memLp_adjointInducedControl S B T p)
  rwa [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
    ← adjointInducedControlLp_eq_toLp, linearReachMap_adjointInducedControlLp,
    ← sub_eq_add_neg] at h1

/-- **Adjoint optimality characterization**: for `0 < α`, `u ∈ L²(0, T; U)` minimizes
`terminalControlCost` iff `u = adjointInducedControlLp S B T (optimalTerminalAdjoint ...)`. -/
theorem isOptimalTerminalControl_iff_eq_adjointInducedControlLp (T : ℝ) {α : ℝ} (hα : 0 < α)
    (y₀ yT : X) (u : Lp U 2 (volume.restrict (Ioc 0 T))) :
    IsOptimalTerminalControl S B T α y₀ yT u ↔
      u = adjointInducedControlLp S B T (optimalTerminalAdjoint S B T α y₀ yT) := by
  let Φ := linearReachMap S B (ContinuousLinearMap.id ℝ X) T
  rw [isOptimalTerminalControl_iff_isReducedOptimalControl S B T hα,
    OptimalControl.isReducedOptimalControl_iff_vi _ _ _ (inv_pos.mpr hα).le convex_univ,
    GameTheory.isVariationalInequalitySol_iff]
  simp only [Set.mem_univ, true_implies, true_and]
  have hgrad_zero : (∀ v, 0 ≤ ⟪OptimalControl.reducedTrackingGrad Φ (S.realOperator T y₀) yT α⁻¹ u,
        v - u⟫_ℝ) ↔
      OptimalControl.reducedTrackingGrad Φ (S.realOperator T y₀) yT α⁻¹ u = 0 := by
    refine ⟨fun hvi ↦ ?_, fun h0 v ↦ by rw [h0, inner_zero_left]⟩
    set g := OptimalControl.reducedTrackingGrad Φ (S.realOperator T y₀) yT α⁻¹ u
    have h1 := hvi (u - g)
    rw [sub_sub_cancel_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_nonneg] at h1
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg g])
  rw [hgrad_zero]; refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [OptimalControl.reducedTrackingGrad_apply, add_eq_zero_iff_eq_neg] at hg
    set p := α • (S.realOperator T y₀ + Φ u - yT)
    have hu : u = adjointInducedControlLp S B T p := by
      have hscaled := congrArg (fun z ↦ α • z) hg.symm
      rw [smul_neg, smul_smul, mul_inv_cancel₀ hα.ne', one_smul, ← map_smul] at hscaled
      exact (neg_eq_iff_eq_neg.mpr hscaled.symm).symm
    have hp_eq : finalAdjointOperator S B T α p = α • (S.realOperator T y₀ - yT) := by
      have hΦu : Φ u = -controllabilityGramian S B T p := by
        rw [hu]; exact linearReachMap_adjointInducedControlLp S B T p
      rw [finalAdjointOperator_apply]
      nth_rw 1 [show p = α • (S.realOperator T y₀ + Φ u - yT) from rfl]
      rw [hΦu, smul_sub, smul_add, smul_neg, smul_sub]; abel
    rw [hu, eq_optimalTerminalAdjoint_of_apply S B T hα.le hp_eq]
  · rintro rfl
    set pStar := optimalTerminalAdjoint S B T α y₀ yT
    have hfin := finalAdjointOperator_optimalTerminalAdjoint S B T hα.le y₀ yT
    rw [finalAdjointOperator_apply] at hfin
    have hrhs : α • (S.realOperator T y₀ + Φ (adjointInducedControlLp S B T pStar) - yT) = pStar :=
      by rw [linearReachMap_adjointInducedControlLp, show S.realOperator T y₀ +
        -controllabilityGramian S B T pStar - yT =
        (S.realOperator T y₀ - yT) - controllabilityGramian S B T pStar by abel,
        smul_sub, ← hfin]; abel
    have hinv : S.realOperator T y₀ + Φ (adjointInducedControlLp S B T pStar) - yT = α⁻¹ • pStar :=
      by have h1 := congrArg (fun z ↦ α⁻¹ • z) hrhs
         rwa [smul_smul, inv_mul_cancel₀ hα.ne', one_smul] at h1
    rw [OptimalControl.reducedTrackingGrad_apply, hinv, adjointInducedControlLp_def, map_smul,
      smul_neg, add_neg_cancel]

/-- **Terminal optimality relation**: for `0 ≤ α` and `0 ≤ T`, `p* = α • (y*(T) - yT)`. -/
theorem optimalTerminalAdjoint_eq_smul_sub_target {T α : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T)
    (y₀ yT : X) :
    optimalTerminalAdjoint S B T α y₀ yT = α • (linearMildSolution S B y₀
      (adjointInducedControl S B T (optimalTerminalAdjoint S B T α y₀ yT)) T - yT) := by
  set pStar := optimalTerminalAdjoint S B T α y₀ yT
  have hfin := finalAdjointOperator_optimalTerminalAdjoint S B T hα y₀ yT
  rw [finalAdjointOperator_apply] at hfin
  rw [adjointInducedState_final S B hT,
    show (S.realOperator T y₀ - controllabilityGramian S B T pStar) - yT =
      (S.realOperator T y₀ - yT) - controllabilityGramian S B T pStar by abel, smul_sub, ← hfin]
  abel

end OptimalitySystem

/-! ### 4. A Posteriori Residual Estimator and Reduced-Basis Galerkin Projection -/

section EstimatorAndReducedBasis

variable {X U : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable (S : StronglyContinuousSemigroup X) (B : U →L[ℝ] X)

/-- The **terminal adjoint residual** `r(p) = A_T p - α (S(T) y₀ - yT)`. -/
def terminalAdjointResidual (T α : ℝ) (y₀ yT p : X) : X :=
  finalAdjointOperator S B T α p - α • (S.realOperator T y₀ - yT)

theorem terminalAdjointResidual_def (T α : ℝ) (y₀ yT p : X) :
    terminalAdjointResidual S B T α y₀ yT p =
      finalAdjointOperator S B T α p - α • (S.realOperator T y₀ - yT) := by rfl

theorem terminalAdjointResidual_apply (T α : ℝ) (y₀ yT p : X) :
    terminalAdjointResidual S B T α y₀ yT p =
      finalAdjointOperator S B T α p - α • (S.realOperator T y₀ - yT) := by rfl

/-- Residual identity `r(p) = A_T (p - p*)` for `0 ≤ α`. -/
theorem terminalAdjointResidual_eq_apply_sub (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT p : X) :
    terminalAdjointResidual S B T α y₀ yT p =
      finalAdjointOperator S B T α (p - optimalTerminalAdjoint S B T α y₀ yT) := by
  rw [terminalAdjointResidual_apply, map_sub, finalAdjointOperator_optimalTerminalAdjoint S B T hα]

/-- The **residual-based a posteriori error estimator** `η(p) = ‖A_T p - α (S(T) y₀ - yT)‖`. -/
def terminalAdjointEstimator (T α : ℝ) (y₀ yT p : X) : ℝ :=
  ‖terminalAdjointResidual S B T α y₀ yT p‖

theorem terminalAdjointEstimator_def (T α : ℝ) (y₀ yT p : X) :
    terminalAdjointEstimator S B T α y₀ yT p = ‖terminalAdjointResidual S B T α y₀ yT p‖ := by rfl

theorem terminalAdjointEstimator_apply (T α : ℝ) (y₀ yT p : X) :
    terminalAdjointEstimator S B T α y₀ yT p = ‖terminalAdjointResidual S B T α y₀ yT p‖ := by rfl

/-- Nonnegativity of `terminalAdjointEstimator`. -/
theorem terminalAdjointEstimator_nonneg (T α : ℝ) (y₀ yT p : X) :
    0 ≤ terminalAdjointEstimator S B T α y₀ yT p := norm_nonneg _

theorem terminalAdjointEstimator_optimalTerminalAdjoint (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : X) :
    terminalAdjointEstimator S B T α y₀ yT (optimalTerminalAdjoint S B T α y₀ yT) = 0 := by
  rw [terminalAdjointEstimator_apply, terminalAdjointResidual_apply,
    finalAdjointOperator_optimalTerminalAdjoint S B T hα, sub_self, norm_zero]

/-- **Reliability of the a posteriori error estimator**: `‖p* - p‖ ≤ η(p)` for `0 ≤ α`. -/
theorem norm_optimalTerminalAdjoint_sub_le_estimator (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT p : X) :
    ‖optimalTerminalAdjoint S B T α y₀ yT - p‖ ≤ terminalAdjointEstimator S B T α y₀ yT p := by
  have h1 := ContinuousLinearMap.mul_norm_le_norm_apply_of_coercive
    (finalAdjointOperator S B T α) (c := 1) (fun z ↦ by
      simpa only [RCLike.re_to_real, one_mul] using inner_finalAdjointOperator_ge S B T hα z)
    (p - optimalTerminalAdjoint S B T α y₀ yT)
  rwa [one_mul, norm_sub_rev, ← terminalAdjointResidual_eq_apply_sub S B T hα] at h1

/-- **Efficiency of the a posteriori error estimator**: `η(p) ≤ ‖I + α W(T)‖ * ‖p* - p‖`. -/
theorem estimator_le_opNorm_mul_norm_sub (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT p : X) :
    terminalAdjointEstimator S B T α y₀ yT p ≤
      ‖finalAdjointOperator S B T α‖ * ‖optimalTerminalAdjoint S B T α y₀ yT - p‖ := by
  rw [terminalAdjointEstimator_apply, terminalAdjointResidual_eq_apply_sub S B T hα]
  simpa only [norm_sub_rev] using
    (finalAdjointOperator S B T α).le_opNorm (p - optimalTerminalAdjoint S B T α y₀ yT)

/-- Exact Gramian quadratic-form identity for `‖u^{p₁} - u^{p₂}‖²`. -/
theorem norm_sq_adjointInducedControlLp_sub_eq (T : ℝ) (p₁ p₂ : X) :
    ‖adjointInducedControlLp S B T p₁ - adjointInducedControlLp S B T p₂‖ ^ 2 =
      ⟪p₁ - p₂, controllabilityGramian S B T (p₁ - p₂)⟫_ℝ := by
  rw [adjointInducedControlLp_sub, adjointInducedControlLp_def, norm_neg,
    norm_adjoint_linearReachMap_sq, partialGramian_id, real_inner_comm]

/-- **A posteriori control error bound**: `‖u* - u^p‖² ≤ ‖W(T)‖ * η(p)²` for `0 ≤ α`. -/
theorem norm_sq_adjointInducedControlLp_sub_le (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT p : X) :
    ‖adjointInducedControlLp S B T (optimalTerminalAdjoint S B T α y₀ yT) -
        adjointInducedControlLp S B T p‖ ^ 2 ≤
      ‖controllabilityGramian S B T‖ * terminalAdjointEstimator S B T α y₀ yT p ^ 2 := by
  set e := optimalTerminalAdjoint S B T α y₀ yT - p
  rw [norm_sq_adjointInducedControlLp_sub_eq]
  have h1 : ⟪e, controllabilityGramian S B T e⟫_ℝ ≤ ‖controllabilityGramian S B T‖ * ‖e‖ ^ 2 :=
    (real_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left
      ((controllabilityGramian S B T).le_opNorm e) (norm_nonneg _)).trans_eq (by ring)
  exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (norm_optimalTerminalAdjoint_sub_le_estimator S B T hα y₀ yT p) 2) (norm_nonneg _))

/-- Interval-integral energy identity for `u^{p₁} - u^{p₂}` when `0 ≤ T`. -/
theorem integral_norm_sq_adjointInducedControl_sub_eq {T : ℝ} (hT : 0 ≤ T) (p₁ p₂ : X) :
    ∫ s in (0 : ℝ)..T, ‖adjointInducedControl S B T p₁ s - adjointInducedControl S B T p₂ s‖ ^ 2 =
      ⟪p₁ - p₂, controllabilityGramian S B T (p₁ - p₂)⟫_ℝ := by
  rw [← norm_sq_adjointInducedControlLp_sub_eq S B T p₁ p₂, intervalIntegral.integral_of_le hT,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae
    (((Lp.coeFn_sub (adjointInducedControlLp S B T p₁) (adjointInducedControlLp S B T p₂)).and
      ((adjointInducedControlLp_coeFn S B T p₁).and
        (adjointInducedControlLp_coeFn S B T p₂))).mono fun s ⟨hsub, h1, h2⟩ ↦ ?_)
  dsimp only; rw [hsub, Pi.sub_apply, h1, h2, real_inner_self_eq_norm_sq]

/-- **A posteriori final-state error bound**: `‖y*(T) - y^p(T)‖ ≤ ‖W(T)‖ * η(p)`. -/
theorem norm_adjointInducedState_sub_le {T α : ℝ} (hα : 0 ≤ α) (hT : 0 ≤ T) (y₀ yT p : X) :
    ‖linearMildSolution S B y₀
          (adjointInducedControl S B T (optimalTerminalAdjoint S B T α y₀ yT)) T -
        linearMildSolution S B y₀ (adjointInducedControl S B T p) T‖ ≤
      ‖controllabilityGramian S B T‖ * terminalAdjointEstimator S B T α y₀ yT p := by
  rw [adjointInducedState_final S B hT, adjointInducedState_final S B hT,
    sub_sub_sub_cancel_left, norm_sub_rev, ← map_sub]
  exact ((controllabilityGramian S B T).le_opNorm _).trans <| mul_le_mul_of_nonneg_left
    (norm_optimalTerminalAdjoint_sub_le_estimator S B T hα y₀ yT p) (norm_nonneg _)

/-- **Reduced-basis least-squares terminal adjoint** `p_N ∈ V` onto a finite-dimensional
subspace `V : Submodule ℝ X`, satisfying `A_T p_N = P_{A_T(V)}(α (S(T) y₀ - yT))`. -/
def reducedTerminalAdjoint (T α : ℝ) (y₀ yT : X) (V : Submodule ℝ X) [FiniteDimensional ℝ V] : X :=
  Ring.inverse (finalAdjointOperator S B T α)
    ((V.map (finalAdjointOperator S B T α).toLinearMap).starProjection
      (α • (S.realOperator T y₀ - yT)))

theorem reducedTerminalAdjoint_def (T α : ℝ) (y₀ yT : X) (V : Submodule ℝ X)
    [FiniteDimensional ℝ V] : reducedTerminalAdjoint S B T α y₀ yT V =
      Ring.inverse (finalAdjointOperator S B T α)
        ((V.map (finalAdjointOperator S B T α).toLinearMap).starProjection
          (α • (S.realOperator T y₀ - yT))) := by rfl

@[simp]
theorem reducedTerminalAdjoint_mem (T α : ℝ) (y₀ yT : X) (V : Submodule ℝ X)
    [FiniteDimensional ℝ V] : reducedTerminalAdjoint S B T α y₀ yT V ∈ V := by
  rw [reducedTerminalAdjoint_def]
  by_cases hunit : IsUnit (finalAdjointOperator S B T α)
  · obtain ⟨p, hpV, hp⟩ := Submodule.mem_map.mp
      ((V.map (finalAdjointOperator S B T α).toLinearMap).starProjection_apply_mem
        (α • (S.realOperator T y₀ - yT)))
    change finalAdjointOperator S B T α p = _ at hp
    rwa [← hp, ContinuousLinearMap.ringInverse_apply_apply hunit]
  · rw [Ring.inverse_non_unit _ hunit, zero_apply]; exact V.zero_mem

/-- For `0 ≤ α`, `finalAdjointOperator` maps `reducedTerminalAdjoint` to the projection onto
`A_T(V)`. -/
theorem apply_reducedTerminalAdjoint_eq_starProjection (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : X)
    (V : Submodule ℝ X) [FiniteDimensional ℝ V] :
    finalAdjointOperator S B T α (reducedTerminalAdjoint S B T α y₀ yT V) =
      (V.map (finalAdjointOperator S B T α).toLinearMap).starProjection
        (α • (S.realOperator T y₀ - yT)) :=
  ContinuousLinearMap.apply_ringInverse_apply (isUnit_finalAdjointOperator S B T hα) _

/-- **Least-squares residual optimality**: for `0 ≤ α`, `reducedTerminalAdjoint` minimizes
`terminalAdjointEstimator` over all `p ∈ V`. -/
theorem reducedTerminalAdjoint_isMinOn (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : X)
    (V : Submodule ℝ X) [FiniteDimensional ℝ V] : IsMinOn (terminalAdjointEstimator S B T α y₀ yT)
      V (reducedTerminalAdjoint S B T α y₀ yT V) := by
  rw [isMinOn_iff]; intro p hp
  let W := V.map (finalAdjointOperator S B T α).toLinearMap
  let b := α • (S.realOperator T y₀ - yT)
  have hle : ‖b - W.starProjection b‖ ≤ ‖b - finalAdjointOperator S B T α p‖ := by
    rw [W.starProjection_minimal b]
    exact ciInf_le (f := fun w : ↥W ↦ ‖b - (w : X)‖)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      ⟨finalAdjointOperator S B T α p, Submodule.mem_map_of_mem hp⟩
  rw [terminalAdjointEstimator_apply, terminalAdjointResidual_apply,
    apply_reducedTerminalAdjoint_eq_starProjection S B T hα, norm_sub_rev]
  simpa only [terminalAdjointEstimator_apply, terminalAdjointResidual_apply, norm_sub_rev, W, b]
    using hle

/-- Image of `V` under `finalAdjointOperator` equals the span of its basis images. -/
theorem map_submodule_eq_span_basis_image (T α : ℝ) {V : Submodule ℝ X} {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V) :
    V.map (finalAdjointOperator S B T α).toLinearMap =
      Submodule.span ℝ (Set.range fun i : Fin N ↦ finalAdjointOperator S B T α (φ i : X)) := by
  have hV : V = Submodule.span ℝ (Set.range fun i : Fin N ↦ (φ i : X)) := by
    have h1 := congrArg (Submodule.map V.subtype) φ.span_eq
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp] at h1
    exact h1.symm
  nth_rw 1 [hV]; rw [Submodule.map_span, ← Set.range_comp]; rfl

/-- Basis-expansion projection characterization of `reducedTerminalAdjoint` for `0 ≤ α`. -/
theorem basis_expansion_eq_reducedTerminalAdjoint_iff (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : X)
    {V : Submodule ℝ X} [FiniteDimensional ℝ V] {N : ℕ} (φ : Module.Basis (Fin N) ℝ V)
    (γ : Fin N → ℝ) :
    (∑ i : Fin N, γ i • (φ i : X)) = reducedTerminalAdjoint S B T α y₀ yT V ↔
      (∑ i : Fin N, γ i • finalAdjointOperator S B T α (φ i : X)) =
        (V.map (finalAdjointOperator S B T α).toLinearMap).starProjection
          (α • (S.realOperator T y₀ - yT)) := by
  let A_T := finalAdjointOperator S B T α
  rw [← apply_reducedTerminalAdjoint_eq_starProjection S B T hα y₀ yT V]
  refine ⟨fun h ↦ by rw [← h, map_sum]; simp_rw [map_smul], fun h ↦ ?_⟩
  have hinj := congrArg (fun z : X ↦ Ring.inverse A_T z)
    (by rw [map_sum]; simp_rw [map_smul]; exact h :
      A_T (∑ i : Fin N, γ i • (φ i : X)) = A_T (reducedTerminalAdjoint S B T α y₀ yT V))
  rwa [ContinuousLinearMap.ringInverse_apply_apply (isUnit_finalAdjointOperator S B T hα),
    ContinuousLinearMap.ringInverse_apply_apply (isUnit_finalAdjointOperator S B T hα)] at hinj

/-- **Galerkin normal equations equivalence**: for `0 ≤ α` and any basis `φ` of `V`,
`∑ i, γ i • φ i = reducedTerminalAdjoint ... V` iff `⟪∑ i, γ i • A_T (φ i) - b, A_T (φ j)⟫ = 0`
for all `j : Fin N`. -/
theorem basis_expansion_eq_reducedTerminalAdjoint_iff_normal (T : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (y₀ yT : X) {V : Submodule ℝ X} [FiniteDimensional ℝ V] {N : ℕ}
    (φ : Module.Basis (Fin N) ℝ V) (γ : Fin N → ℝ) :
    (∑ i : Fin N, γ i • (φ i : X)) = reducedTerminalAdjoint S B T α y₀ yT V ↔
      ∀ j : Fin N, ⟪(∑ i : Fin N, γ i • finalAdjointOperator S B T α (φ i : X)) -
          α • (S.realOperator T y₀ - yT), finalAdjointOperator S B T α (φ j : X)⟫_ℝ = 0 := by
  rw [basis_expansion_eq_reducedTerminalAdjoint_iff S B T hα y₀ yT φ γ]
  let W := V.map (finalAdjointOperator S B T α).toLinearMap
  let y : Fin N → X := fun i ↦ finalAdjointOperator S B T α (φ i : X)
  let b := α • (S.realOperator T y₀ - yT)
  have hy_mem : ∀ j : Fin N, y j ∈ W := fun j ↦ Submodule.mem_map_of_mem (φ j).2
  have hw_mem : ∑ i : Fin N, γ i • y i ∈ W :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hy_mem i)
  refine ⟨fun h j ↦ ?_, fun hnorm ↦ ?_⟩
  · have hzero := W.starProjection_inner_eq_zero b (y j) (hy_mem j)
    rwa [← h, ← neg_sub, inner_neg_left, neg_eq_zero] at hzero
  · symm; refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hw_mem fun z hz ↦ ?_
    rw [map_submodule_eq_span_basis_image S B T α φ] at hz
    refine Submodule.span_induction (p := fun w _ ↦ ⟪b - ∑ i : Fin N, γ i • y i, w⟫_ℝ = 0)
      ?_ (inner_zero_right _) (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
      (fun r u _ hu ↦ by rw [real_inner_smul_right, hu, mul_zero]) hz
    rintro _ ⟨j, rfl⟩; rw [← neg_sub, inner_neg_left, hnorm j, neg_zero]

end EstimatorAndReducedBasis

/-! ### 5. Parametric Continuity via Banach–Steinhaus and Uniform Approximation -/

section ParametricNormHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma norm_semigroup_inner_sub_le {S₁ S₀ : X →L[ℝ] X} {g₁ g₀ z : X} {M δ : ℝ}
    (h1 : ‖S₁‖ ≤ M) (h0 : ‖S₀‖ ≤ M) (hg : ‖g₁ - g₀‖ < δ / (2 * M))
    (hz : ‖g₀ - z‖ < δ / (6 * M)) (hS : ‖S₀ z - S₁ z‖ < δ / 6) (hM : 0 < M) :
    ‖S₁ g₁ - S₀ g₀‖ ≤ δ := by
  have bound {A : X →L[ℝ] X} {v : X} {d : ℝ} (hA : ‖A‖ ≤ M) (hv : ‖v‖ < d / M) : ‖A v‖ < d :=
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hv hM).trans_eq (by field_simp))
  have ha := bound h1 (by rw [← div_div] at hg; exact hg)
  have hb := bound h1 (by rw [← div_div] at hz; exact hz)
  have hc : ‖S₁ z - S₀ z‖ < δ / 6 := by rw [norm_sub_rev]; exact hS
  have hd := bound h0 (by rw [norm_sub_rev]; rw [← div_div] at hz; exact hz)
  rw [show S₁ g₁ - S₀ g₀ =
      (S₁ (g₁ - g₀) + S₁ (g₀ - z)) + ((S₁ z - S₀ z) + S₀ (z - g₀)) by simp only [map_sub]; abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))).trans
    (by linarith)

end ParametricNormHelpers

section ParametricContinuity

variable {P X U : Type*} [TopologicalSpace P] [CompactSpace P]

/-- **Banach–Steinhaus uniform operator-norm bound** for a parameter-dependent family of strongly
continuous semigroups on compact `P` with uniform-on-`[0, T]` strong continuity. -/
theorem uniform_opNorm_bound_of_tendstoUniformlyOn [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (S : P → StronglyContinuousSemigroup X) (T : ℝ)
    (hS : ∀ (μ₀ : P) (z : X), TendstoUniformlyOn (fun μ t ↦ (S μ).realOperator t z)
      (fun t ↦ (S μ₀).realOperator t z) (𝓝 μ₀) (Icc 0 T)) :
    ∃ M : ℝ, ∀ (μ : P), ∀ t ∈ Icc 0 T, ‖(S μ).realOperator t‖ ≤ M := by
  let K := Set.Icc (0 : ℝ) T
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont (z : X) : Continuous (fun p : P × K ↦ (S p.1).realOperator p.2.1 z) := by
    rw [continuous_iff_continuousAt]; rintro ⟨μ₀, ⟨t₀, ht₀⟩⟩
    rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(continuous_fst.continuousAt (x := (μ₀, (⟨t₀, ht₀⟩ : K)))).eventually
        (Metric.tendstoUniformlyOn_iff.mp (hS μ₀ z) (ε / 2) (half_pos hε)),
      ((continuous_subtype_val.comp continuous_snd).continuousAt
        (x := (μ₀, (⟨t₀, ht₀⟩ : K)))).eventually (Metric.tendsto_nhds.mp
          (((S μ₀).continuous_realOperator_apply z).continuousAt (x := t₀)) (ε / 2)
          (half_pos hε))] with ⟨μ, ⟨t, ht⟩⟩ hμ ht_dist
    have hμt : dist ((S μ).realOperator t z) ((S μ₀).realOperator t z) < ε / 2 := by
      rw [dist_comm]; exact hμ t ht
    have ht' : dist ((S μ₀).realOperator t z) ((S μ₀).realOperator t₀ z) < ε / 2 := ht_dist
    exact (dist_triangle ((S μ).realOperator t z) ((S μ₀).realOperator t z)
      ((S μ₀).realOperator t₀ z)).trans_lt (by linarith)
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun p : P × K ↦ (S p.1).realOperator p.2.1) fun z ↦ by
    obtain ⟨C, hC⟩ := (isCompact_univ.image (hcont z).norm).bddAbove
    exact ⟨C, fun p ↦ hC (Set.mem_image_of_mem _ (Set.mem_univ p))⟩
  exact ⟨M, fun μ t ht ↦ hM ⟨μ, ⟨t, ht⟩⟩⟩

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

private lemma integrableOn_gramianIntegrand_param (S : StronglyContinuousSemigroup X)
    (B : U →L[ℝ] X) (T : ℝ) (v : X) :
    IntegrableOn (fun s ↦ S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s v))))
      (Ioc 0 T) volume := by
  have hcont : Continuous
      (fun s ↦ S.realOperator s (B (adjoint B (S.hilbertAdjoint.realOperator s v)))) := by
    rw [continuous_iff_continuousAt]; intro s₀
    obtain ⟨M, hM1, hM⟩ := exists_norm_realOperator_le_on_Icc S (max s₀ 0 + 1)
    refine ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (C := M) ?_
      (S.continuous_realOperator_apply _).continuousAt
      (B.continuous.comp ((adjoint B).continuous.comp
        (S.hilbertAdjoint.continuous_realOperator_apply v))).continuousAt
    filter_upwards [Iio_mem_nhds (show s₀ < max s₀ 0 + 1 by linarith [le_max_left s₀ 0])] with s hs
    rcases le_total s 0 with hle | hge
    · rw [S.realOperator_of_nonpos hle]; exact ContinuousLinearMap.norm_id_le.trans hM1
    · exact hM s ⟨hge, hs.le⟩
  exact hcont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private lemma norm_gramianInner_sub_lt {B B₀ : U →L[ℝ] X} {w w₀ : X} {M₂ η : ℝ}
    (hw₀ : ‖w₀‖ ≤ M₂) (hM₂ : 0 < M₂) (hB1 : ‖B - B₀‖ < 1)
    (hB : ‖B - B₀‖ < η / (2 * (‖B₀‖ + 1 + ‖B₀‖) * M₂))
    (hw : ‖w - w₀‖ < η / (2 * ((‖B₀‖ + 1) ^ 2 + 1))) :
    ‖B (adjoint B w) - B₀ (adjoint B₀ w₀)‖ < η := by
  have hBnorm : ‖B‖ ≤ ‖B₀‖ + 1 := by have := norm_sub_norm_le B B₀; linarith
  have hB_pos : 0 < ‖B₀‖ + 1 + ‖B₀‖ := by positivity
  have hBB_diff : ‖B ∘L adjoint B - B₀ ∘L adjoint B₀‖ < η / (2 * M₂) := by
    rw [show B ∘L adjoint B - B₀ ∘L adjoint B₀ =
        (B - B₀) ∘L adjoint B + B₀ ∘L adjoint (B - B₀) by ext x; simp [map_sub]]
    have h1 := (ContinuousLinearMap.opNorm_comp_le (B - B₀) (adjoint B)).trans
      (mul_le_mul_of_nonneg_left (by rw [LinearIsometryEquiv.norm_map]) (norm_nonneg _))
    have h2 := (ContinuousLinearMap.opNorm_comp_le B₀ (adjoint (B - B₀))).trans
      (mul_le_mul_of_nonneg_left (by rw [LinearIsometryEquiv.norm_map]) (norm_nonneg _))
    have h3 := mul_le_mul_of_nonneg_left hBnorm (norm_nonneg (B - B₀))
    calc _ ≤ ‖(B - B₀) ∘L adjoint B‖ + ‖B₀ ∘L adjoint (B - B₀)‖ := norm_add_le _ _
      _ ≤ ‖B - B₀‖ * (‖B₀‖ + 1 + ‖B₀‖) := (add_le_add h1 h2).trans (by linarith)
      _ < _ := mul_lt_mul_of_pos_right hB hB_pos
      _ = η / (2 * M₂) := by field_simp
  have hBB_norm : ‖B ∘L adjoint B‖ < (‖B₀‖ + 1) ^ 2 + 1 :=
    (ContinuousLinearMap.opNorm_comp_le B (adjoint B)).trans_lt <| by
      rw [LinearIsometryEquiv.norm_map, ← sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) hBnorm 2).trans_lt (lt_add_one _)
  have ht1 : ‖(B ∘L adjoint B) (w - w₀)‖ < η / 2 := ((B ∘L adjoint B).le_opNorm _).trans_lt <|
    ((mul_le_mul_of_nonneg_right hBB_norm.le (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hw (by positivity))).trans_eq (by field_simp)
  have ht2 : ‖(B ∘L adjoint B - B₀ ∘L adjoint B₀) w₀‖ < η / 2 :=
    ((B ∘L adjoint B - B₀ ∘L adjoint B₀).le_opNorm _).trans_lt <|
      ((mul_le_mul_of_nonneg_left hw₀ (norm_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right hBB_diff hM₂)).trans_eq (by field_simp)
  rw [show B (adjoint B w) - B₀ (adjoint B₀ w₀) =
      (B ∘L adjoint B) (w - w₀) + (B ∘L adjoint B - B₀ ∘L adjoint B₀) w₀ by
    simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]; abel]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Strong parametric continuity of the controllability Gramian**: if `P` is compact, `B` is
continuous on `P`, and both `S` and `S.hilbertAdjoint` are uniformly strongly continuous on
`[0, T]`, then `μ ↦ controllabilityGramian (S μ) (B μ) T v` is continuous on `P`. -/
theorem continuous_controllabilityGramian_apply_of_uniform (S : P → StronglyContinuousSemigroup X)
    (B : P → U →L[ℝ] X) (T : ℝ) (hB : Continuous B)
    (hS : ∀ (μ₀ : P) (z : X), TendstoUniformlyOn (fun μ t ↦ (S μ).realOperator t z)
      (fun t ↦ (S μ₀).realOperator t z) (𝓝 μ₀) (Icc 0 T))
    (hSadj : ∀ (μ₀ : P) (z : X),
      TendstoUniformlyOn (fun μ t ↦ (S μ).hilbertAdjoint.realOperator t z)
        (fun t ↦ (S μ₀).hilbertAdjoint.realOperator t z) (𝓝 μ₀) (Icc 0 T))
    (v : X) : Continuous (fun μ : P ↦ controllabilityGramian (S μ) (B μ) T v) := by
  obtain ⟨M₀, hM₀⟩ := uniform_opNorm_bound_of_tendstoUniformlyOn S T hS
  set M := max M₀ 1
  have hM : ∀ (μ : P), ∀ t ∈ Icc 0 T, ‖(S μ).realOperator t‖ ≤ M :=
    fun μ t ht ↦ (hM₀ μ t ht).trans (le_max_left _ _)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases le_or_gt T 0 with hT | hT
  · rw [show (fun μ : P ↦ controllabilityGramian (S μ) (B μ) T v) = fun _ ↦ 0 from by
      ext1 μ; rw [controllabilityGramian_of_nonpos _ _ hT, zero_apply]]; exact continuous_const
  · rw [continuous_iff_continuousAt]; intro μ₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
    set δ := ε / (2 * T); have hδ : 0 < δ := by positivity
    have hK₀ : IsCompact ((fun s ↦
        B μ₀ (adjoint (B μ₀) ((S μ₀).hilbertAdjoint.realOperator s v))) '' Icc 0 T) :=
      isCompact_Icc.image ((B μ₀).continuous.comp ((adjoint (B μ₀)).continuous.comp
        ((S μ₀).hilbertAdjoint.continuous_realOperator_apply v)))
    obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover (fun z : X ↦ Metric.ball z (δ / (6 * M)))
      (fun _ ↦ Metric.isOpen_ball)
      (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
    filter_upwards [Metric.tendsto_nhds.mp (hB.continuousAt (x := μ₀)) 1 one_pos,
      Metric.tendsto_nhds.mp (hB.continuousAt (x := μ₀))
        ((δ / (2 * M)) / (2 * (‖B μ₀‖ + 1 + ‖B μ₀‖) * (M * (‖v‖ + 1)))) (by positivity),
      Metric.tendstoUniformlyOn_iff.mp (hSadj μ₀ v)
        ((δ / (2 * M)) / (2 * ((‖B μ₀‖ + 1) ^ 2 + 1))) (by positivity),
      Filter.eventually_all_finset t |>.mpr fun z _ ↦ by
        simpa only [dist_eq_norm] using
          Metric.tendstoUniformlyOn_iff.mp (hS μ₀ z) (δ / 6) (by positivity)]
      with μ hμB1 hμB hμadj hμS
    rw [dist_eq_norm, controllabilityGramian_def, controllabilityGramian_def,
      ← integral_sub (integrableOn_gramianIntegrand_param (S μ) (B μ) T v)
        (integrableOn_gramianIntegrand_param (S μ₀) (B μ₀) T v)]
    have hpt : ∀ s ∈ Ioc 0 T,
        ‖(S μ).realOperator s (B μ (adjoint (B μ) ((S μ).hilbertAdjoint.realOperator s v))) -
          (S μ₀).realOperator s
            (B μ₀ (adjoint (B μ₀) ((S μ₀).hilbertAdjoint.realOperator s v)))‖ ≤ δ := by
      intro s hs; have hsIcc := Ioc_subset_Icc_self hs
      have hmem : B μ₀ (adjoint (B μ₀) ((S μ₀).hilbertAdjoint.realOperator s v)) ∈
          ⋃ z ∈ t, Metric.ball z (δ / (6 * M)) := ht ⟨s, hsIcc, rfl⟩
      simp only [Set.mem_iUnion, exists_prop] at hmem; obtain ⟨z, hzt, hzball⟩ := hmem
      have hnorm_adj : ‖(S μ₀).hilbertAdjoint.realOperator s‖ ≤ M := by
        rw [StronglyContinuousSemigroup.hilbertAdjoint_realOperator,
          LinearIsometryEquiv.norm_map]; exact hM μ₀ s hsIcc
      have hw₀ : ‖(S μ₀).hilbertAdjoint.realOperator s v‖ ≤ M * (‖v‖ + 1) :=
        (((S μ₀).hilbertAdjoint.realOperator s).le_opNorm v).trans
          (mul_le_mul hnorm_adj (lt_add_one _).le (norm_nonneg _) hMpos.le)
      have hadj_s : ‖(S μ).hilbertAdjoint.realOperator s v -
          (S μ₀).hilbertAdjoint.realOperator s v‖ <
          (δ / (2 * M)) / (2 * ((‖B μ₀‖ + 1) ^ 2 + 1)) := by
        rw [← dist_eq_norm, dist_comm]; exact hμadj s hsIcc
      exact norm_semigroup_inner_sub_le (hM μ s hsIcc) (hM μ₀ s hsIcc)
        (norm_gramianInner_sub_lt hw₀ (by positivity) (by simpa only [dist_eq_norm] using hμB1)
          (by simpa only [dist_eq_norm] using hμB) hadj_s)
        (by simpa only [Metric.mem_ball, dist_eq_norm] using hzball) (hμS z hzt s hsIcc) hMpos
    have hint_diff := (integrableOn_gramianIntegrand_param (S μ) (B μ) T v).sub
      (integrableOn_gramianIntegrand_param (S μ₀) (B μ₀) T v)
    calc _ ≤ ∫ s in Ioc 0 T,
            ‖(S μ).realOperator s (B μ (adjoint (B μ) ((S μ).hilbertAdjoint.realOperator s v))) -
              (S μ₀).realOperator s
                (B μ₀ (adjoint (B μ₀) ((S μ₀).hilbertAdjoint.realOperator s v)))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc 0 T, δ := setIntegral_mono_on hint_diff.norm
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hpt
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hT.le]; dsimp only [δ]; field_simp
      _ < ε := half_lt_self hε

/-- **Parametric continuity of the optimal terminal adjoint**: on compact `P`, when `0 ≤ α`,
`B`, `y₀`, `yT` are continuous, and both `S` and `S.hilbertAdjoint` are uniformly strongly
continuous on `[0, T]`, `μ ↦ optimalTerminalAdjoint (S μ) (B μ) T α (y₀ μ) (yT μ)` is
continuous on `P`. -/
theorem continuous_optimalTerminalAdjoint_of_uniform (S : P → StronglyContinuousSemigroup X)
    (B : P → U →L[ℝ] X) (T : ℝ) {α : ℝ} (hα : 0 ≤ α) (y₀ yT : P → X)
    (hB : Continuous B) (hy₀ : Continuous y₀) (hyT : Continuous yT)
    (hS : ∀ (μ₀ : P) (z : X), TendstoUniformlyOn (fun μ t ↦ (S μ).realOperator t z)
      (fun t ↦ (S μ₀).realOperator t z) (𝓝 μ₀) (Icc 0 T))
    (hSadj : ∀ (μ₀ : P) (z : X),
      TendstoUniformlyOn (fun μ t ↦ (S μ).hilbertAdjoint.realOperator t z)
        (fun t ↦ (S μ₀).hilbertAdjoint.realOperator t z) (𝓝 μ₀) (Icc 0 T)) :
    Continuous (fun μ : P ↦ optimalTerminalAdjoint (S μ) (B μ) T α (y₀ μ) (yT μ)) := by
  obtain ⟨M₀, hM₀⟩ := uniform_opNorm_bound_of_tendstoUniformlyOn S T hS
  let A : P → X →L[ℝ] X := fun μ ↦ finalAdjointOperator (S μ) (B μ) T α
  let b : P → X := fun μ ↦ α • ((S μ).realOperator T (y₀ μ) - yT μ)
  let p : P → X := fun μ ↦ optimalTerminalAdjoint (S μ) (B μ) T α (y₀ μ) (yT μ)
  have hS_eval_cont : Continuous (fun μ : P ↦ (S μ).realOperator T (y₀ μ)) := by
    rw [continuous_iff_continuousAt]; intro μ₀
    rcases le_or_gt T 0 with hT | hT
    · rw [show (fun μ : P ↦ (S μ).realOperator T (y₀ μ)) = y₀ from by
        ext1 μ; rw [StronglyContinuousSemigroup.realOperator_of_nonpos _ hT,
          ContinuousLinearMap.id_apply]]; exact hy₀.continuousAt
    · refine ContinuousLinearMap.tendsto_apply_of_eventually_norm_le (C := M₀)
        (Eventually.of_forall fun μ ↦ hM₀ μ T ⟨hT.le, le_rfl⟩) ?_ hy₀.continuousAt
      exact Metric.tendsto_nhds.mpr fun ε hε ↦ by
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hS μ₀ (y₀ μ₀)) ε hε] with μ hμ
        simpa only [dist_comm] using hμ T ⟨hT.le, le_rfl⟩
  have hb_cont : Continuous b := continuous_const.smul (hS_eval_cont.sub hyT)
  have hgram_cont := continuous_controllabilityGramian_apply_of_uniform S B T hB hS hSadj
  rw [continuous_iff_continuousAt]; intro μ₀; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hA_cont : ContinuousAt (fun μ ↦ A μ (p μ₀)) μ₀ :=
    (continuous_const.add (continuous_const.smul (hgram_cont (p μ₀)))).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp hb_cont.continuousAt (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hA_cont (ε / 2) (half_pos hε)] with μ hbμ hAμ
  rw [dist_eq_norm] at hbμ hAμ ⊢
  have hres : A μ (p μ - p μ₀) = (b μ - b μ₀) + (A μ₀ (p μ₀) - A μ (p μ₀)) := by
    have h1 := finalAdjointOperator_optimalTerminalAdjoint (S μ) (B μ) T hα (y₀ μ) (yT μ)
    have h0 := finalAdjointOperator_optimalTerminalAdjoint (S μ₀) (B μ₀) T hα (y₀ μ₀) (yT μ₀)
    change A μ (p μ) = b μ at h1; change A μ₀ (p μ₀) = b μ₀ at h0; rw [map_sub, h1, h0]; abel
  have hp_diff : p μ - p μ₀ = Ring.inverse (A μ) ((b μ - b μ₀) + (A μ₀ (p μ₀) - A μ (p μ₀))) := by
    rw [← hres, ContinuousLinearMap.ringInverse_apply_apply
      (isUnit_finalAdjointOperator (S μ) (B μ) T hα)]
  calc ‖p μ - p μ₀‖
      = ‖Ring.inverse (A μ) ((b μ - b μ₀) + (A μ₀ (p μ₀) - A μ (p μ₀)))‖ := by rw [hp_diff]
    _ ≤ ‖Ring.inverse (A μ)‖ * ‖(b μ - b μ₀) + (A μ₀ (p μ₀) - A μ (p μ₀))‖ :=
        (Ring.inverse (A μ)).le_opNorm _
    _ ≤ 1 * (‖b μ - b μ₀‖ + ‖A μ₀ (p μ₀) - A μ (p μ₀)‖) :=
        mul_le_mul (norm_ringInverse_finalAdjointOperator_le (S μ) (B μ) T hα)
          (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ = ‖b μ - b μ₀‖ + ‖A μ (p μ₀) - A μ₀ (p μ₀)‖ := by
        rw [one_mul, norm_sub_rev (A μ₀ (p μ₀))]
    _ < ε / 2 + ε / 2 := add_lt_add hbμ hAμ
    _ = ε := add_halves ε

end ParametricContinuity

/-! ### 6. Modal Diagonal Gramian and Fourier Coefficient Comparison -/

section ModalDiagonal

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Scalar modal controllability Gramian eigenvalue `(1 - exp (-2 * lam * T)) / (2 * lam)`. -/
def modalGramianWeight (lam T : ℝ) : ℝ := (1 - Real.exp (-2 * lam * T)) / (2 * lam)

theorem modalGramianWeight_def (lam T : ℝ) :
    modalGramianWeight lam T = (1 - Real.exp (-2 * lam * T)) / (2 * lam) := by rfl

@[simp, grind =]
theorem modalGramianWeight_zero (lam : ℝ) : modalGramianWeight lam 0 = 0 := by
  simp [modalGramianWeight_def]

/-- Nonnegativity of `modalGramianWeight lam T` for `0 < lam` and `0 ≤ T`. -/
theorem modalGramianWeight_nonneg {lam T : ℝ} (hlam : 0 < lam) (hT : 0 ≤ T) :
    0 ≤ modalGramianWeight lam T :=
  div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))) (by linarith)

/-- Spectral upper bound `modalGramianWeight lam T ≤ (2 * lam)⁻¹` for `0 < lam`. -/
theorem modalGramianWeight_le_inv {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    modalGramianWeight lam T ≤ (2 * lam)⁻¹ := by
  rw [modalGramianWeight_def, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (by linarith [Real.exp_pos (-2 * lam * T)] : 1 - Real.exp (-2 * lam * T) ≤ 1)
    (inv_nonneg.mpr (by linarith))

/-- Horizon upper bound `modalGramianWeight lam T ≤ T` for `0 < lam`. -/
theorem modalGramianWeight_le_self {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    modalGramianWeight lam T ≤ T := by
  rw [modalGramianWeight_def, div_le_iff₀ (by linarith)]
  linarith [Real.add_one_le_exp (-2 * lam * T)]

/-- Exact integral formula `∫ s in (0 : ℝ)..T, exp (-2 * lam * s) = modalGramianWeight lam T`. -/
theorem intervalIntegral_exp_neg_two_mul {lam : ℝ} (hlam : lam ≠ 0) (T : ℝ) :
    ∫ s in (0 : ℝ)..T, Real.exp (-2 * lam * s) = modalGramianWeight lam T := by
  have hderiv : ∀ s ∈ uIcc 0 T,
      HasDerivAt (fun r ↦ -Real.exp (-2 * lam * r) / (2 * lam)) (Real.exp (-2 * lam * s)) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * lam * r) (-2 * lam) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-2 * lam)
      convert (hlin.exp.neg).div_const (2 * lam) using 1; field_simp [hlam]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T),
    mul_zero, Real.exp_zero, modalGramianWeight_def]; ring

private lemma abs_modal_coeff_bounds {α ω M y : ℝ} (hα : 0 ≤ α) (hω0 : 0 ≤ ω) (hωM : ω ≤ M) :
    (α / (1 + α * M)) * |y| ≤ |-(α / (1 + α * ω)) * y| ∧
      |-(α / (1 + α * ω)) * y| ≤ α * |y| := by
  have hden : 0 < 1 + α * ω := by nlinarith
  rw [abs_mul, abs_neg, abs_of_nonneg (div_nonneg hα hden.le)]
  exact ⟨mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hα hden (by nlinarith))
    (abs_nonneg _), mul_le_mul_of_nonneg_right
    (div_le_self hα (by linarith [mul_nonneg hα hω0])) (abs_nonneg _)⟩

section ModalSemigroup

variable (b : HilbertBasis ℕ ℝ X) (κ : ℕ → ℝ) (S : StronglyContinuousSemigroup X)
  (hS : ∀ (t : ℝ≥0) (k : ℕ), S t (b k) = Real.exp (-(t : ℝ) * κ k) • b k)

include hS in
/-- Every operator `S t` of a diagonal modal semigroup on a `HilbertBasis` is self-adjoint. -/
theorem isSelfAdjoint_of_hilbertBasis_modal (t : ℝ≥0) : IsSelfAdjoint (S t) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine HilbertBasis.ext_inner_apply b b fun i j ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hS t i, hS t j, real_inner_smul_left,
    real_inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j]
  split_ifs with hij
  · subst hij; rfl
  · simp

include hS in
/-- Every operator `S t` of a diagonal modal semigroup on a `HilbertBasis` is symmetric. -/
theorem isSymmetric_of_hilbertBasis_modal (t : ℝ≥0) : (S t : X →ₗ[ℝ] X).IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (isSelfAdjoint_of_hilbertBasis_modal b κ S hS t)

include hS in
/-- For a diagonal modal semigroup, `S.hilbertAdjoint t (b k) = S t (b k)`. -/
theorem hilbertAdjoint_apply_of_hilbertBasis_modal (t : ℝ≥0) (k : ℕ) :
    S.hilbertAdjoint t (b k) = Real.exp (-(t : ℝ) * κ k) • b k := by
  rw [S.hilbertAdjoint_apply, (isSelfAdjoint_of_hilbertBasis_modal b κ S hS t).adjoint_eq, hS t k]

include hS in
omit [CompleteSpace X] in
private lemma realOperator_apply_of_hilbertBasis_modal {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    S.realOperator s (b k) = Real.exp (-s * κ k) • b k := by
  rw [StronglyContinuousSemigroup.realOperator_def, hS, Real.coe_toNNReal s hs]

include hS in
private lemma hilbertAdjoint_realOperator_apply_of_hilbertBasis_modal {s : ℝ} (hs : 0 ≤ s)
    (k : ℕ) : S.hilbertAdjoint.realOperator s (b k) = Real.exp (-s * κ k) • b k := by
  rw [StronglyContinuousSemigroup.realOperator_def,
    hilbertAdjoint_apply_of_hilbertBasis_modal b κ S hS, Real.coe_toNNReal s hs]

include hS in
/-- **Modal diagonalization of the controllability Gramian**: for `B = id` and `0 ≤ T`,
`controllabilityGramian S id T (b k) = modalGramianWeight (κ k) T • b k` whenever `0 < κ k`. -/
theorem controllabilityGramian_apply_of_hilbertBasis_modal (hκ : ∀ k, 0 < κ k) {T : ℝ}
    (hT : 0 ≤ T) (k : ℕ) :
    controllabilityGramian S (ContinuousLinearMap.id ℝ X) T (b k) =
      modalGramianWeight (κ k) T • b k := by
  rw [controllabilityGramian_apply S _ hT]
  have hint : (∫ s in (0 : ℝ)..T, S.realOperator s (ContinuousLinearMap.id ℝ X
        (adjoint (ContinuousLinearMap.id ℝ X) (S.hilbertAdjoint.realOperator s (b k))))) =
      ∫ s in (0 : ℝ)..T, Real.exp (-2 * κ k * s) • b k :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hT] at hs
      rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.id_apply,
        hilbertAdjoint_realOperator_apply_of_hilbertBasis_modal b κ S hS hs.1, map_smul,
        realOperator_apply_of_hilbertBasis_modal b κ S hS hs.1, smul_smul, ← Real.exp_add]
      congr 2; ring
  rw [hint, intervalIntegral.integral_smul_const, intervalIntegral_exp_neg_two_mul (hκ k).ne' T]

include hS in
/-- **Exact mode-by-mode Fourier formula** for `optimalTerminalAdjoint` when `y₀ = 0` and
`B = id`: `⟪b k, p*⟫ = -(α / (1 + α * ω_k(T))) * ⟪b k, yT⟫`. -/
theorem inner_optimalTerminalAdjoint_of_hilbertBasis_modal (hκ : ∀ k, 0 < κ k) {T α : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (yT : X) (k : ℕ) :
    ⟪b k, optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T α 0 yT⟫_ℝ =
      -(α / (1 + α * modalGramianWeight (κ k) T)) * ⟪b k, yT⟫_ℝ := by
  have hAT : finalAdjointOperator S (ContinuousLinearMap.id ℝ X) T α (b k) =
      (1 + α * modalGramianWeight (κ k) T) • b k := by
    rw [finalAdjointOperator_apply,
      controllabilityGramian_apply_of_hilbertBasis_modal b κ S hS hκ hT k, smul_smul, add_smul,
      one_smul]
  have hfin := finalAdjointOperator_optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T hα 0 yT
  rw [map_zero, zero_sub, smul_neg] at hfin
  have hinner := congrArg (fun z : X ↦ ⟪b k, z⟫_ℝ) hfin
  rw [inner_neg_right, real_inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
    (isSelfAdjoint_finalAdjointOperator S (ContinuousLinearMap.id ℝ X) T α).adjoint_eq,
    hAT, real_inner_smul_left] at hinner
  have hpos : 0 < 1 + α * modalGramianWeight (κ k) T :=
    by linarith [mul_nonneg hα (modalGramianWeight_nonneg (hκ k) hT)]
  field_simp [hpos.ne']; linarith

include hS in
/-- Hilbert-basis series representation of `optimalTerminalAdjoint` for a diagonal modal
semigroup with `y₀ = 0` and `B = id`. -/
theorem hasSum_optimalTerminalAdjoint_of_hilbertBasis_modal (hκ : ∀ k, 0 < κ k) {T α : ℝ}
    (hT : 0 ≤ T) (hα : 0 ≤ α) (yT : X) :
    HasSum (fun k ↦ (-(α / (1 + α * modalGramianWeight (κ k) T)) * ⟪b k, yT⟫_ℝ) • b k)
      (optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T α 0 yT) :=
  (b.hasSum_repr _).congr_fun fun k ↦ by
    rw [b.repr_apply_apply,
      inner_optimalTerminalAdjoint_of_hilbertBasis_modal b κ S hS hκ hT hα yT k]

include hS in
/-- **Universal two-sided Fourier coefficient comparison**: without any spectral gap bound on `κ`,
`(α / (1 + α * T)) * |⟪b k, yT⟫| ≤ |⟪b k, p*⟫| ≤ α * |⟪b k, yT⟫|` for all `0 ≤ T`, `0 ≤ α`. -/
theorem abs_inner_optimalTerminalAdjoint_bounds (hκ : ∀ k, 0 < κ k) {T α : ℝ} (hT : 0 ≤ T)
    (hα : 0 ≤ α) (yT : X) (k : ℕ) :
    (α / (1 + α * T)) * |⟪b k, yT⟫_ℝ| ≤
        |⟪b k, optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T α 0 yT⟫_ℝ| ∧
      |⟪b k, optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T α 0 yT⟫_ℝ| ≤
        α * |⟪b k, yT⟫_ℝ| := by
  rw [inner_optimalTerminalAdjoint_of_hilbertBasis_modal b κ S hS hκ hT hα yT k]
  exact abs_modal_coeff_bounds hα (modalGramianWeight_nonneg (hκ k) hT)
    (modalGramianWeight_le_self (hκ k) T)

include hS in
/-- **Uniform-in-time two-sided Fourier coefficient comparison** under a spectral gap
`∀ k, κ₀ ≤ κ k` (`0 < κ₀`). -/
theorem abs_inner_optimalTerminalAdjoint_bounds_of_spectralGap (hκ : ∀ k, 0 < κ k) {κ₀ : ℝ}
    (hκ₀ : 0 < κ₀) (hgap : ∀ k, κ₀ ≤ κ k) {T α : ℝ} (hT : 0 ≤ T) (hα : 0 ≤ α) (yT : X)
    (k : ℕ) :
    (α / (1 + α * (2 * κ₀)⁻¹)) * |⟪b k, yT⟫_ℝ| ≤
        |⟪b k, optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T α 0 yT⟫_ℝ| ∧
      |⟪b k, optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ X) T α 0 yT⟫_ℝ| ≤
        α * |⟪b k, yT⟫_ℝ| := by
  rw [inner_optimalTerminalAdjoint_of_hilbertBasis_modal b κ S hS hκ hT hα yT k]
  exact abs_modal_coeff_bounds hα (modalGramianWeight_nonneg (hκ k) hT)
    ((modalGramianWeight_le_inv (hκ k) T).trans
      (inv_anti₀ (by linarith) (mul_le_mul_of_nonneg_left (hgap k) zero_le_two)))

end ModalSemigroup

end ModalDiagonal

/-! ### 7. Concrete Scalar and Infinite-Dimensional Modal Witnesses -/

section Witnesses

private lemma id_realOperator_real (r : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).realOperator r = ContinuousLinearMap.id ℝ ℝ := by
  rw [StronglyContinuousSemigroup.realOperator_def, StronglyContinuousSemigroup.id_apply]

private lemma id_hilbertAdjoint_realOperator_real (r : ℝ) :
    (StronglyContinuousSemigroup.id ℝ).hilbertAdjoint.realOperator r =
      ContinuousLinearMap.id ℝ ℝ := by
  rw [StronglyContinuousSemigroup.hilbertAdjoint_realOperator, id_realOperator_real,
    ContinuousLinearMap.adjoint_id]

/-- **Explicit scalar terminal-control witness on `ℝ`** with `S = id`, `B = id`, `T = 1`, `α = 1`,
`y₀ = 0`, and `yT = 1`. -/
private theorem witness_terminalControl_real :
    let S := StronglyContinuousSemigroup.id ℝ
    let B := ContinuousLinearMap.id ℝ ℝ
    let pStar := optimalTerminalAdjoint S B 1 1 0 1
    let uStar := adjointInducedControlLp S B 1 pStar
    controllabilityGramian S B 1 = ContinuousLinearMap.id ℝ ℝ ∧
      finalAdjointOperator S B 1 1 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
      pStar = -(1 / 2 : ℝ) ∧ IsOptimalTerminalControl S B 1 1 0 1 uStar ∧
      (uStar : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 1)] (fun _ ↦ (1 / 2 : ℝ)) ∧
      linearMildSolution S B 0 (adjointInducedControl S B 1 pStar) 1 = (1 / 2 : ℝ) ∧
      terminalAdjointEstimator S B 1 1 0 1 pStar = 0 ∧
      terminalAdjointEstimator S B 1 1 0 1 0 = 1 := by
  intro S B pStar uStar
  have hW : controllabilityGramian S B 1 = ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ by
      rw [controllabilityGramian_apply S B zero_le_one x]
      simp only [S, B, id_realOperator_real, id_hilbertAdjoint_realOperator_real,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hAT : finalAdjointOperator S B 1 1 = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun x ↦ by rw [finalAdjointOperator_apply, hW]; simp; ring
  have hpStar : pStar = -(1 / 2 : ℝ) := by
    symm; refine eq_optimalTerminalAdjoint_of_apply S B 1 zero_le_one ?_
    rw [hAT, smul_apply, ContinuousLinearMap.id_apply, map_zero, zero_sub, one_smul]; norm_num
  refine ⟨hW, hAT, hpStar,
    (isOptimalTerminalControl_iff_eq_adjointInducedControlLp S B 1 one_pos 0 1 uStar).mpr rfl,
    (adjointInducedControlLp_coeFn S B 1 pStar).trans (ae_of_all _ fun s ↦ by
      rw [adjointInducedControl_apply, hpStar, id_hilbertAdjoint_realOperator_real,
        ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]; norm_num),
    by rw [adjointInducedState_final S B zero_le_one, map_zero, hW, ContinuousLinearMap.id_apply,
        hpStar]; norm_num,
    terminalAdjointEstimator_optimalTerminalAdjoint S B 1 zero_le_one 0 1,
    by rw [terminalAdjointEstimator_apply, terminalAdjointResidual_apply, map_zero, zero_sub,
        norm_neg, one_smul, id_realOperator_real, map_zero, zero_sub, norm_neg, Real.norm_eq_abs,
        abs_one]⟩

/-- **Infinite-dimensional `ℓ²(ℕ, ℝ)` diagonal modal semigroup witness** for
`κ k = k + 1`, verifying `W(1) e₀ = ω₁(1) • e₀` and `p* = -(1 + ω₁(1))⁻¹ • e₀`. -/
private theorem witness_modalOptimalTerminalAdjoint_lp :
    let E := lp (fun _ : ℕ ↦ ℝ) 2
    let m : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) + 1
    let S := (ContractionSemigroup.ofLpMultiplication (p := (2 : ℝ≥0∞))
      ENNReal.ofNat_ne_top m).toStronglyContinuousSemigroup
    let e₀ : E := lp.single 2 (0 : ℕ) (1 : ℝ)
    (∀ (t : ℝ≥0) (k : ℕ), S t (lp.single 2 k (1 : ℝ)) =
        Real.exp (-((t : ℝ) * ((k : ℝ) + 1))) • lp.single 2 k (1 : ℝ)) ∧
      controllabilityGramian S (ContinuousLinearMap.id ℝ E) 1 e₀ = modalGramianWeight 1 1 • e₀ ∧
      optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ E) 1 1 0 e₀ =
        (-(1 + modalGramianWeight 1 1)⁻¹) • e₀ := by
  intro E m S e₀
  let b : HilbertBasis ℕ ℝ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
  let κ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hb_eq : ∀ k : ℕ, b k = lp.single 2 k (1 : ℝ) := fun k ↦ (b.repr_symm_single k).symm
  have hκ : ∀ k : ℕ, 0 < κ k := fun k ↦ by positivity
  have hS : ∀ (t : ℝ≥0) (k : ℕ), S t (b k) = Real.exp (-(t : ℝ) * κ k) • b k := fun t k ↦ by
    ext j
    rw [hb_eq k, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ContractionSemigroup.ofLpMultiplication_apply_apply_apply]
    simp only [lp.single_apply, m, κ]; by_cases hj : k = j <;> simp [hj]
  have hW : controllabilityGramian S (ContinuousLinearMap.id ℝ E) 1 e₀ =
      modalGramianWeight 1 1 • e₀ := by
    simpa only [hb_eq 0, κ, Nat.cast_zero, zero_add] using
      controllabilityGramian_apply_of_hilbertBasis_modal b κ S hS hκ zero_le_one 0
  have hp : optimalTerminalAdjoint S (ContinuousLinearMap.id ℝ E) 1 1 0 e₀ =
      (-(1 + modalGramianWeight 1 1)⁻¹) • e₀ := by
    symm; refine eq_optimalTerminalAdjoint_of_apply S (ContinuousLinearMap.id ℝ E) 1 zero_le_one ?_
    rw [finalAdjointOperator_apply, map_smul, hW, smul_smul, smul_smul, one_mul, ← add_smul,
      map_zero, zero_sub, one_smul]
    have hpos : 0 < 1 + modalGramianWeight 1 1 :=
      by linarith [modalGramianWeight_nonneg (show (0 : ℝ) < 1 by norm_num) zero_le_one]
    rw [show -(1 + modalGramianWeight 1 1)⁻¹ +
        (-(1 + modalGramianWeight 1 1)⁻¹ * modalGramianWeight 1 1) = -1 by
      field_simp [hpos.ne']; ring, neg_one_smul]
  exact ⟨fun t k ↦ by simpa only [hb_eq k, κ, neg_mul] using hS t k, hW, hp⟩

end Witnesses

end PaperLib.SemilinearControl

end
