/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import PaperLib.Analysis.FixedPoint.StronglyNonexpansive.Opial
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Optimization.GameTheory.InverseVariationalInequality
import PaperLib.Optimization.QuasiFejer.Averaged
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Damped Projected Gradient Relaxation and Armijo Backtracking

Coordinate-free Hilbert-space theory of damped projected gradient relaxation via averaged
operators and Krasnosel'ski\v{\i}--Mann fixed-point iteration, together with Armijo backtracking
projected gradient descent for differentiable objectives on nonempty complete convex constraint
sets:

1. **Damped projected gradient operator and iteration (`Optimization.projGradOp`,
   `Optimization.dampedProjGradStep`, `Optimization.dampedProjGradSeq`)**:
   definition and API for `P_K(x - α g x)`, affine Krasnosel'ski\v{\i} relaxation
   `x + λ (-x + P_K(x - α g x))`, fixed-point equivalence with Stampacchia variational
   inequality solutions, continuity, obtuse-angle descent bound
   `⟪g x, P_K(x - α g x) - x⟫_ℝ ≤ -(1 / α) * ‖P_K(x - α g x) - x‖ ^ 2`, and feasibility
   invariance on `K`.
2. **Baillon--Haddad averagedness and Krasnosel'ski\v{\i}--Mann convergence**:
   `(α L / 2)`-averagedness of `x ↦ x - α g x` for convex `L`-smooth objectives with
   `0 < α < 2 / L` (`Optimization.isAveraged_sub_smul_grad`), `(1 / (2 - α L / 2))`-averagedness
   of `Optimization.projGradOp` (`Optimization.isAveraged_projGradOp`), quantitative Fej\'er
   contraction (`Optimization.norm_dampedProjGradStep_sub_sq_le`), weak convergence in any real
   Hilbert space (`Optimization.existsUnique_tendsto_toWeakSpace_dampedProjGradSeq`), and strong
   convergence in finite dimensions (`Optimization.existsUnique_tendsto_dampedProjGradSeq`).
3. **Armijo backtracking projected gradient (`Optimization.ArmijoProjCond`,
   `Optimization.ArmijoProjLinearCond`, `Optimization.armijoProjSeq`)**:
   both quadratic-in-step and linear Armijo sufficient-decrease rules along the projected gradient
   direction `P_K(x - g x) - x`, finite termination of backtracking
   (`Optimization.exists_armijoProj`, `Optimization.exists_armijoProjLinear`), feasibility
   invariance, objective antitonicity, squared step-difference summability and vanishing
   (`Optimization.tendsto_sq_norm_sub_zero_of_armijoProjSeq`), and variational-inequality
   stationarity of every cluster point via the Mean Value Theorem
   (`Optimization.isVariationalInequalitySol_of_tendsto_subseq_armijoProjSeq`).
4. **Non-vacuity and sharpness witnesses**:
   a 1D quadratic convergence witness (`Optimization.dampedProjGradSeq_half_sub_one_sq_witness`), a
   2-cycle divergence witness when `α ≥ 2 / L`
   (`Optimization.not_tendsto_dampedProjGradSeq_large_L_witness`), and an unbounded-ray
   lower-bounded exponential witness without equilibrium
   (`Optimization.armijoProjSeq_exp_neg_no_equilibrium`).

## Main declarations

- **Damped projected gradient operator**: `Optimization.projGradOp`, `Optimization.projGradOp_def`,
  `Optimization.projGradOp_apply`, `Optimization.projGradOp_mem`,
  `Optimization.projGradOp_eq_self_iff_isVariationalInequalitySol`,
  `Optimization.continuous_projGradOp`, `Optimization.inner_grad_projGradOp_sub_le`,
  `Optimization.dampedProjGradStep`, `Optimization.dampedProjGradStep_def`,
  `Optimization.dampedProjGradStep_apply`, `Optimization.dampedProjGradStep_eq_krasnoselskiiAvg`,
  `Optimization.dampedProjGradStep_mem`, `Optimization.dampedProjGradSeq`,
  `Optimization.dampedProjGradSeq_def`, `Optimization.dampedProjGradSeq_zero`,
  `Optimization.dampedProjGradSeq_succ`, `Optimization.dampedProjGradSeq_mem`.
- **Baillon--Haddad averagedness and convergence**: `Optimization.isAveraged_sub_smul_grad`,
  `Optimization.isAveraged_projGradOp`, `Optimization.norm_dampedProjGradStep_sub_sq_le`,
  `Optimization.existsUnique_tendsto_toWeakSpace_dampedProjGradSeq`,
  `Optimization.existsUnique_tendsto_dampedProjGradSeq`.
- **Armijo backtracking projected gradient**: `Optimization.ArmijoProjCond`,
  `Optimization.armijoProjCond_def`, `Optimization.armijoProjCond_iff`,
  `Optimization.ArmijoProjLinearCond`, `Optimization.armijoProjLinearCond_def`,
  `Optimization.armijoProjLinearCond_iff`, `Optimization.ArmijoProjCond.of_armijoProjLinearCond`,
  `Optimization.exists_armijoProjLinear`, `Optimization.exists_armijoProj`,
  `Optimization.armijoProjExp`, `Optimization.armijoProjExp_def`,
  `Optimization.armijoProjStepSize`, `Optimization.armijoProjStepSize_def`,
  `Optimization.armijoProjStepSize_apply`, `Optimization.armijoProjStepSize_pos`,
  `Optimization.armijoProjStepSize_le`, `Optimization.armijoProjCond_armijoProjStepSize`,
  `Optimization.not_armijoProjCond_of_lt_armijoProjExp`, `Optimization.armijoProjSeq`,
  `Optimization.armijoProjSeq_def`, `Optimization.armijoProjSeq_zero`,
  `Optimization.armijoProjSeq_succ`, `Optimization.armijoProjSeq_mem`,
  `Optimization.armijoProjSeq_antitone`, `Optimization.summable_sq_norm_sub_of_armijoProjSeq`,
  `Optimization.tendsto_sq_norm_sub_zero_of_armijoProjSeq`,
  `Optimization.tendsto_norm_sub_zero_of_armijoProjSeq`,
  `Optimization.isVariationalInequalitySol_of_tendsto_subseq_armijoProjSeq`.
- **Witnesses**: `Optimization.dampedProjGradSeq_half_sub_one_sq_witness`,
  `Optimization.not_tendsto_dampedProjGradSeq_large_L_witness`,
  `Optimization.armijoProjSeq_exp_neg_no_equilibrium`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### 1. Damped Projected Gradient Operator and Iteration -/

section ProjGradOp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projected gradient operator `P_K(x - α • g x)` onto a nonempty complete convex subset `K` of
a real inner product space `E`, with step size `α` and vector field `g`. -/
noncomputable def projGradOp (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (x : E) : E :=
  GameTheory.hilbertProjection K hne hcomp hconv (x - α • g x)

/-- Unapplied definitional equality for `Optimization.projGradOp`. -/
theorem projGradOp_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) :
    projGradOp K hne hcomp hconv α g =
      fun x ↦ GameTheory.hilbertProjection K hne hcomp hconv (x - α • g x) := by
  unfold projGradOp
  rfl

/-- Applied definitional equality for `Optimization.projGradOp`. -/
@[simp, grind =]
theorem projGradOp_apply (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (x : E) :
    projGradOp K hne hcomp hconv α g x =
      GameTheory.hilbertProjection K hne hcomp hconv (x - α • g x) := by
  unfold projGradOp
  rfl

/-- Every value of `Optimization.projGradOp` lies in the constraint set `K`. -/
theorem projGradOp_mem (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (x : E) :
    projGradOp K hne hcomp hconv α g x ∈ K :=
  GameTheory.hilbertProjection_mem K hne hcomp hconv (x - α • g x)

/-- For any positive step size `0 < α`, fixed points of `Optimization.projGradOp` coincide with
solutions of the Stampacchia variational inequality `VI(K, g)`. -/
theorem projGradOp_eq_self_iff_isVariationalInequalitySol {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {α : ℝ} (hα : 0 < α) {g : E → E} {x : E} :
    projGradOp K hne hcomp hconv α g x = x ↔ GameTheory.IsVariationalInequalitySol K g x := by
  rw [projGradOp_apply]
  exact (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hne hcomp hconv hα).symm

/-- Continuity of `Optimization.projGradOp` whenever the vector field `g` is continuous. -/
theorem continuous_projGradOp {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) {g : E → E} (hg : Continuous g) :
    Continuous (projGradOp K hne hcomp hconv α g) := by
  rw [projGradOp_def]
  exact (GameTheory.continuous_hilbertProjection K hne hcomp hconv).comp
    (continuous_id.sub (continuous_const.smul hg))

/-- Variational descent inequality for the projected gradient direction: if `x ∈ K` and `0 < α`,
then `⟪g x, projGradOp K hne hcomp hconv α g x - x⟫_ℝ ≤ -(1 / α) * ‖projGradOp ... - x‖ ^ 2`. -/
theorem inner_grad_projGradOp_sub_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {α : ℝ} (hα : 0 < α) {g : E → E} {x : E} (hx : x ∈ K) :
    ⟪g x, projGradOp K hne hcomp hconv α g x - x⟫_ℝ ≤
      -(1 / α) * ‖projGradOp K hne hcomp hconv α g x - x‖ ^ 2 := by
  set p := projGradOp K hne hcomp hconv α g x
  have hproj : ⟪(x - α • g x) - p, x - p⟫_ℝ ≤ 0 := by
    simpa [p, projGradOp_apply] using
      GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - α • g x) hx
  have h1 : (x - α • g x) - p = -((p - x) + α • g x) := by abel
  have h2 : x - p = -(p - x) := by abel
  rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hproj
  have hle : α * ⟪g x, p - x⟫_ℝ ≤ -‖p - x‖ ^ 2 := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hα.le)
  rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hdiv
  simpa [one_div, neg_mul] using hdiv

/-- Single damped projected gradient step `x + lam • (-x + projGradOp K hne hcomp hconv α g x)`
with relaxation factor `lam`. -/
noncomputable def dampedProjGradStep (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℝ) (x : E) : E :=
  x + lam • (-x + projGradOp K hne hcomp hconv α g x)

/-- Unapplied definitional equality for `Optimization.dampedProjGradStep`. -/
theorem dampedProjGradStep_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℝ) :
    dampedProjGradStep K hne hcomp hconv α g lam =
      fun x ↦ x + lam • (-x + projGradOp K hne hcomp hconv α g x) := by
  unfold dampedProjGradStep
  rfl

/-- Applied definitional equality for `Optimization.dampedProjGradStep`. -/
@[simp, grind =]
theorem dampedProjGradStep_apply (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℝ) (x : E) :
    dampedProjGradStep K hne hcomp hconv α g lam x =
      x + lam • (-x + projGradOp K hne hcomp hconv α g x) := by
  unfold dampedProjGradStep
  rfl

/-- Identification of `Optimization.dampedProjGradStep` with the Krasnosel'ski\v{\i} average of
`Optimization.projGradOp`. -/
theorem dampedProjGradStep_eq_krasnoselskiiAvg (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℝ) (x : E) :
    dampedProjGradStep K hne hcomp hconv α g lam x =
      krasnoselskiiAvg lam (projGradOp K hne hcomp hconv α g) x := by
  rw [dampedProjGradStep_apply, krasnoselskiiAvg_apply]
  module

/-- Feasibility invariance of `Optimization.dampedProjGradStep`: if `x ∈ K` and `lam ∈ [0, 1]`,
then `dampedProjGradStep K hne hcomp hconv α g lam x ∈ K`. -/
theorem dampedProjGradStep_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    {x : E} (hx : x ∈ K) :
    dampedProjGradStep K hne hcomp hconv α g lam x ∈ K := by
  rw [dampedProjGradStep_eq_krasnoselskiiAvg, krasnoselskiiAvg_apply]
  exact hconv hx (projGradOp_mem K hne hcomp hconv α g x) (sub_nonneg.mpr hlam.2) hlam.1 (by ring)

/-- Damped projected gradient sequence defined as the Krasnosel'ski\v{\i}--Mann iteration of
`Optimization.projGradOp` with relaxation schedule `lam : ℕ → ℝ` and starting point `x₀`. -/
noncomputable def dampedProjGradSeq (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℕ → ℝ) (x₀ : E) : ℕ → E :=
  krasnoselskiiMann (projGradOp K hne hcomp hconv α g) lam x₀

/-- Definitional equality for `Optimization.dampedProjGradSeq`. -/
theorem dampedProjGradSeq_def (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℕ → ℝ) (x₀ : E) :
    dampedProjGradSeq K hne hcomp hconv α g lam x₀ =
      krasnoselskiiMann (projGradOp K hne hcomp hconv α g) lam x₀ := by
  unfold dampedProjGradSeq
  rfl

/-- Initial value of `Optimization.dampedProjGradSeq` at index `0`. -/
@[simp, grind =]
theorem dampedProjGradSeq_zero (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℕ → ℝ) (x₀ : E) :
    dampedProjGradSeq K hne hcomp hconv α g lam x₀ 0 = x₀ := by
  unfold dampedProjGradSeq
  rfl

/-- Recursive step of `Optimization.dampedProjGradSeq` at index `k + 1`. -/
@[simp, grind =]
theorem dampedProjGradSeq_succ (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) (lam : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    dampedProjGradSeq K hne hcomp hconv α g lam x₀ (k + 1) =
      dampedProjGradStep K hne hcomp hconv α g (lam k)
        (dampedProjGradSeq K hne hcomp hconv α g lam x₀ k) := by
  rw [dampedProjGradSeq_def, krasnoselskiiMann_succ, dampedProjGradStep_apply]
  module

/-- Feasibility invariance of `Optimization.dampedProjGradSeq`: if `x₀ ∈ K` and `lam k ∈ [0, 1]`
for all `k`, then every iterate belongs to `K`. -/
theorem dampedProjGradSeq_mem {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (α : ℝ) (g : E → E) {lam : ℕ → ℝ}
    (hlam : ∀ k : ℕ, lam k ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ K) (k : ℕ) :
    dampedProjGradSeq K hne hcomp hconv α g lam x₀ k ∈ K := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
      rw [dampedProjGradSeq_succ]
      exact dampedProjGradStep_mem hne hcomp hconv α g (hlam k) ih

end ProjGradOp

/-! ### 2. Baillon--Haddad Averagedness and Krasnosel'ski\v{\i}--Mann Convergence -/

section AveragedConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Baillon--Haddad gradient-step averagedness:** if `f : E → ℝ` is convex on `Set.univ` with
`L`-Lipschitz gradient `g` (`0 < L`) and step size `0 < α < 2 / L`, then `x ↦ x - α • g x` is
`(α * L / 2)`-averaged. -/
theorem isAveraged_sub_smul_grad {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα : α < 2 / L)
    {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsAveraged (α * L / 2) (fun x ↦ x - α • g x) := by
  have hαL : α * L < 2 := (lt_div_iff₀ hL).mp hα
  have hθ : α * L / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
  rw [PaperLib.StronglyNonexpansive.isAveraged_iff_norm_sub_sq_add_div_le hθ]
  intro x y
  have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hf
    hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq x y
  set u : E := x - y
  set v : E := g x - g y
  have hstep_sub : (x - α • g x) - (y - α • g y) = u - α • v := by
    dsimp [u, v]
    rw [smul_sub]
    abel
  have hres_sub : (x - (x - α • g x)) - (y - (y - α • g y)) = α • v := by
    dsimp [v]
    rw [smul_sub]
    abel
  have h1 : ‖u - α • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * α * ⟪u, v⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hα0.le, real_inner_smul_right, mul_pow]
    ring
  have h2 : ‖α • v‖ ^ 2 = α ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
  have hcoeff : α ^ 2 + (1 - α * L / 2) / (α * L / 2) * α ^ 2 = 2 * α / L := by
    field_simp [hα0.ne', hL.ne']
    ring
  have hbh' : (2 * α / L) * ‖v‖ ^ 2 ≤ 2 * α * ⟪u, v⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hbh (by positivity : 0 ≤ 2 * α / L)
    have hcomm : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
    have hid : 2 * α / L * (L * ⟪v, u⟫_ℝ) = 2 * α * ⟪u, v⟫_ℝ := by
      rw [hcomm]
      field_simp [hL.ne']
    linarith
  rw [hstep_sub, hres_sub, h1, h2]
  have halg : ‖u‖ ^ 2 - 2 * α * ⟪u, v⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 +
      (1 - α * L / 2) / (α * L / 2) * (α ^ 2 * ‖v‖ ^ 2) =
      ‖u‖ ^ 2 + ((2 * α / L) * ‖v‖ ^ 2 - 2 * α * ⟪u, v⟫_ℝ) := by
    calc ‖u‖ ^ 2 - 2 * α * ⟪u, v⟫_ℝ + α ^ 2 * ‖v‖ ^ 2 +
          (1 - α * L / 2) / (α * L / 2) * (α ^ 2 * ‖v‖ ^ 2)
        = ‖u‖ ^ 2 - 2 * α * ⟪u, v⟫_ℝ +
            (α ^ 2 + (1 - α * L / 2) / (α * L / 2) * α ^ 2) * ‖v‖ ^ 2 := by ring
      _ = ‖u‖ ^ 2 + ((2 * α / L) * ‖v‖ ^ 2 - 2 * α * ⟪u, v⟫_ℝ) := by rw [hcoeff]; ring
  linarith

/-- Averagedness of `Optimization.projGradOp`: under the hypotheses of
`Optimization.isAveraged_sub_smul_grad`, the projected gradient operator is
`(1 / (2 - α * L / 2))`-averaged on `E`. -/
theorem isAveraged_projGradOp {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα : α < 2 / L)
    {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) :
    IsAveraged (1 / (2 - α * L / 2)) (projGradOp K hne hcomp hconv α g) := by
  have hT₁ : IsAveraged (α * L / 2) (fun x ↦ x - α • g x) :=
    isAveraged_sub_smul_grad hL hα0 hα hf hsmooth
  have hT₂ : IsAveraged (1 / 2 : ℝ) (GameTheory.hilbertProjection K hne hcomp hconv) :=
    isFirmlyNonexpansive_iff_isAveraged_one_half.mp
      (GameTheory.isFirmlyNonexpansive_hilbertProjection K hne hcomp hconv)
  have hcomp_avg := PaperLib.StronglyNonexpansive.IsAveraged.comp hT₂ hT₁
  have hαL : α * L < 2 := (lt_div_iff₀ hL).mp hα
  have hden : 2 - α * L / 2 ≠ 0 := by linarith
  have hden' : 1 - α * L / 2 * (1 / 2 : ℝ) ≠ 0 := by linarith
  have hpar : (α * L / 2 + (1 / 2 : ℝ) - 2 * (α * L / 2) * (1 / 2 : ℝ)) /
      (1 - α * L / 2 * (1 / 2 : ℝ)) = 1 / (2 - α * L / 2) := by
    field_simp [hden, hden']
    ring
  rw [hpar] at hcomp_avg
  simpa only [projGradOp_def, Function.comp_def] using hcomp_avg

/-- One-step Fej\'er contraction for `Optimization.dampedProjGradStep` at any variational
inequality solution `z ∈ K` and any nonnegative relaxation factor `0 ≤ lam`. -/
theorem norm_dampedProjGradStep_sub_sq_le {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) {L α : ℝ} (hL : 0 < L) (hα0 : 0 < α) (hα : α < 2 / L)
    {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {lam : ℝ} (hlam : 0 ≤ lam) (x : E) {z : E}
    (hz : GameTheory.IsVariationalInequalitySol K g z) :
    ‖dampedProjGradStep K hne hcomp hconv α g lam x - z‖ ^ 2 ≤
      ‖x - z‖ ^ 2 -
        lam * (2 - α * L / 2 - lam) * ‖x - projGradOp K hne hcomp hconv α g x‖ ^ 2 := by
  have hT : IsAveragedOn (1 / (2 - α * L / 2)) Set.univ (projGradOp K hne hcomp hconv α g) :=
    isAveragedOn_univ_of_isAveraged (isAveraged_projGradOp hne hcomp hconv hL hα0 hα hf hsmooth)
  have hz_fix : z ∈ Function.fixedPoints (projGradOp K hne hcomp hconv α g) :=
    (projGradOp_eq_self_iff_isVariationalInequalitySol hne hcomp hconv hα0).mpr hz
  rw [dampedProjGradStep_eq_krasnoselskiiAvg]
  have hle := hT.norm_krasnoselskiiAvg_sub_sq_le hlam x hz_fix
  rwa [one_div_one_div] at hle

/-- Weak convergence of `Optimization.dampedProjGradSeq` in any real Hilbert space
`[CompleteSpace E]` under `0 ≤ lam k ≤ 2 - α * L / 2` and the non-summability divergence
condition on `lam k * (1 - (1 / (2 - α * L / 2)) * lam k)`. -/
theorem existsUnique_tendsto_toWeakSpace_dampedProjGradSeq [CompleteSpace E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {L α : ℝ} (hL : 0 < L)
    (hα0 : 0 < α) (hα : α < 2 / L) {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hsol : ∃ z : E, GameTheory.IsVariationalInequalitySol K g z)
    {lam : ℕ → ℝ} (hlam0 : ∀ k : ℕ, 0 ≤ lam k) (hlam1 : ∀ k : ℕ, lam k ≤ 2 - α * L / 2)
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 - (1 / (2 - α * L / 2)) * lam k))) (x₀ : E) :
    ∃! xStar : E, GameTheory.IsVariationalInequalitySol K g xStar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ E (dampedProjGradSeq K hne hcomp hconv α g lam x₀ k))
        atTop (𝓝 (toWeakSpace ℝ E xStar)) := by
  have hT : IsAveragedOn (1 / (2 - α * L / 2)) Set.univ (projGradOp K hne hcomp hconv α g) :=
    isAveragedOn_univ_of_isAveraged (isAveraged_projGradOp hne hcomp hconv hL hα0 hα hf hsmooth)
  obtain ⟨z, hz⟩ := hsol
  have hfix : (Function.fixedPoints (projGradOp K hne hcomp hconv α g)).Nonempty :=
    ⟨z, (projGradOp_eq_self_iff_isVariationalInequalitySol hne hcomp hconv hα0).mpr hz⟩
  have hlam1' : ∀ k : ℕ, lam k ≤ 1 / (1 / (2 - α * L / 2)) := fun k ↦ by
    simpa [one_div_one_div] using hlam1 k
  obtain ⟨xStar, ⟨hxStar_fix, hxStar_lim⟩, huniq⟩ :=
    hT.existsUnique_mem_and_tendsto_toWeakSpace_krasnoselskiiMann hfix hlam0 hlam1' hdiv x₀
  refine ⟨xStar, ⟨(projGradOp_eq_self_iff_isVariationalInequalitySol
    hne hcomp hconv hα0).mp hxStar_fix, ?_⟩, fun y ⟨hy_sol, hy_lim⟩ ↦ huniq y ⟨?_, hy_lim⟩⟩
  · simpa [dampedProjGradSeq_def] using hxStar_lim
  · exact (projGradOp_eq_self_iff_isVariationalInequalitySol hne hcomp hconv hα0).mpr hy_sol

/-- Strong (norm) convergence of `Optimization.dampedProjGradSeq` in any finite-dimensional real
inner product space. -/
theorem existsUnique_tendsto_dampedProjGradSeq [FiniteDimensional ℝ E] {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {L α : ℝ} (hL : 0 < L)
    (hα0 : 0 < α) (hα : α < 2 / L) {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g)
    (hsol : ∃ z : E, GameTheory.IsVariationalInequalitySol K g z)
    {lam : ℕ → ℝ} (hlam0 : ∀ k : ℕ, 0 ≤ lam k) (hlam1 : ∀ k : ℕ, lam k ≤ 2 - α * L / 2)
    (hdiv : ¬ Summable (fun k ↦ lam k * (1 - (1 / (2 - α * L / 2)) * lam k))) (x₀ : E) :
    ∃! xStar : E, GameTheory.IsVariationalInequalitySol K g xStar ∧
      Tendsto (dampedProjGradSeq K hne hcomp hconv α g lam x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hxStar_sol, hxStar_wlim⟩, huniq⟩ :=
    existsUnique_tendsto_toWeakSpace_dampedProjGradSeq hne hcomp hconv hL hα0 hα hf hsmooth hsol
      hlam0 hlam1 hdiv x₀
  refine ⟨xStar, ⟨hxStar_sol,
      PaperLib.StronglyNonexpansive.tendsto_of_tendsto_toWeakSpace_of_finiteDimensional
        hxStar_wlim⟩,
    fun y ⟨hy_sol, hy_lim⟩ ↦ huniq y ⟨hy_sol, ?_⟩⟩
  have hcont : Continuous (toWeakSpaceCLM ℝ E) := (toWeakSpaceCLM ℝ E).continuous
  simpa [toWeakSpaceCLM_eq_toWeakSpace, Function.comp_def] using (hcont.tendsto y).comp hy_lim

end AveragedConvergence

/-! ### 3. Armijo Backtracking Projected Gradient -/

section ArmijoProjectedGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relaxed (quadratic-in-step) Armijo sufficient-decrease condition at `x` with step `lam`:
`f (x + lam • d) ≤ f x + c * lam * ⟪g x, lam • d⟫_ℝ`, where
`d = projGradOp K hne hcomp hconv 1 g x - x`. -/
def ArmijoProjCond (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) (c : ℝ) (x : E) (lam : ℝ) : Prop :=
  let d := projGradOp K hne hcomp hconv 1 g x - x
  f (x + lam • d) ≤ f x + c * lam * ⟪g x, lam • d⟫_ℝ

/-- Definitional equality for `Optimization.ArmijoProjCond`. -/
theorem armijoProjCond_def (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) (x : E) (lam : ℝ) :
    ArmijoProjCond f g K hne hcomp hconv c x lam =
      (f (x + lam • (projGradOp K hne hcomp hconv 1 g x - x)) ≤
        f x + c * lam * ⟪g x, lam • (projGradOp K hne hcomp hconv 1 g x - x)⟫_ℝ) := by
  unfold ArmijoProjCond
  rfl

/-- Characterization of `Optimization.ArmijoProjCond`. -/
@[simp, grind =]
theorem armijoProjCond_iff {f : E → ℝ} {g : E → E} {K : Set E} {hne : K.Nonempty}
    {hcomp : IsComplete K} {hconv : Convex ℝ K} {c : ℝ} {x : E} {lam : ℝ} :
    ArmijoProjCond f g K hne hcomp hconv c x lam ↔
      f (x + lam • (projGradOp K hne hcomp hconv 1 g x - x)) ≤
        f x + c * lam * ⟪g x, lam • (projGradOp K hne hcomp hconv 1 g x - x)⟫_ℝ := by
  unfold ArmijoProjCond
  rfl

/-- Classical linear Armijo sufficient-decrease condition at `x` with step `lam`:
`f (x + lam • d) ≤ f x + c * lam * ⟪g x, d⟫_ℝ`, where
`d = projGradOp K hne hcomp hconv 1 g x - x`. -/
def ArmijoProjLinearCond (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) (x : E) (lam : ℝ) : Prop :=
  let d := projGradOp K hne hcomp hconv 1 g x - x
  f (x + lam • d) ≤ f x + c * lam * ⟪g x, d⟫_ℝ

/-- Definitional equality for `Optimization.ArmijoProjLinearCond`. -/
theorem armijoProjLinearCond_def (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) (x : E) (lam : ℝ) :
    ArmijoProjLinearCond f g K hne hcomp hconv c x lam =
      (f (x + lam • (projGradOp K hne hcomp hconv 1 g x - x)) ≤
        f x + c * lam * ⟪g x, projGradOp K hne hcomp hconv 1 g x - x⟫_ℝ) := by
  unfold ArmijoProjLinearCond
  rfl

/-- Characterization of `Optimization.ArmijoProjLinearCond`. -/
@[simp, grind =]
theorem armijoProjLinearCond_iff {f : E → ℝ} {g : E → E} {K : Set E} {hne : K.Nonempty}
    {hcomp : IsComplete K} {hconv : Convex ℝ K} {c : ℝ} {x : E} {lam : ℝ} :
    ArmijoProjLinearCond f g K hne hcomp hconv c x lam ↔
      f (x + lam • (projGradOp K hne hcomp hconv 1 g x - x)) ≤
        f x + c * lam * ⟪g x, projGradOp K hne hcomp hconv 1 g x - x⟫_ℝ := by
  unfold ArmijoProjLinearCond
  rfl

/-- Whenever `0 ≤ c`, `0 ≤ lam ≤ 1`, and `x ∈ K`, the linear Armijo condition implies the relaxed
(quadratic-in-step) Armijo condition. -/
theorem ArmijoProjCond.of_armijoProjLinearCond {f : E → ℝ} {g : E → E} {K : Set E}
    {hne : K.Nonempty} {hcomp : IsComplete K} {hconv : Convex ℝ K} {c : ℝ} (hc : 0 ≤ c)
    {x : E} (hx : x ∈ K) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hlin : ArmijoProjLinearCond f g K hne hcomp hconv c x lam) :
    ArmijoProjCond f g K hne hcomp hconv c x lam := by
  rw [armijoProjLinearCond_iff] at hlin
  rw [armijoProjCond_iff, real_inner_smul_right]
  have hdesc : ⟪g x, projGradOp K hne hcomp hconv 1 g x - x⟫_ℝ ≤ 0 := by
    have hle := inner_grad_projGradOp_sub_le hne hcomp hconv one_pos hx (g := g)
    have hsq : 0 ≤ ‖projGradOp K hne hcomp hconv 1 g x - x‖ ^ 2 := sq_nonneg _
    linarith
  have hnonneg : 0 ≤ (c * lam) * ((lam - 1) * ⟪g x, projGradOp K hne hcomp hconv 1 g x - x⟫_ℝ) :=
    mul_nonneg (mul_nonneg hc hlam0) (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlam1) hdesc)
  nlinarith

private lemma hasDerivAt_ray {f : E → ℝ} {g : E → E} {x d : E}
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • d)) ⟪g x, d⟫_ℝ 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • d) d (0 : ℝ) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hf0 : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • d) := by
    simpa [zero_smul, add_zero] using hf
  simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hline

/-- Finite termination of linear Armijo backtracking: if `x ∈ K`, `f` is Fr\'echet
differentiable at `x` with gradient `g x`, `0 < αInit`, `0 < β < 1`, and `c < 1`, then there
exists `m : ℕ` satisfying `Optimization.ArmijoProjLinearCond` at `αInit * β ^ m`. -/
theorem exists_armijoProjLinear {f : E → ℝ} {g : E → E} {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {c : ℝ} (hc : c < 1) {x : E} (hx : x ∈ K)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) {αInit β : ℝ} (hα : 0 < αInit)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ m : ℕ, ArmijoProjLinearCond f g K hne hcomp hconv c x (αInit * β ^ m) := by
  set d := projGradOp K hne hcomp hconv 1 g x - x
  by_cases hd : d = 0
  · refine ⟨0, ?_⟩
    rw [armijoProjLinearCond_iff]
    change f (x + (αInit * β ^ 0) • d) ≤ f x + c * (αInit * β ^ 0) * ⟪g x, d⟫_ℝ
    simp [hd]
  · have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    have hdesc : ⟪g x, d⟫_ℝ < 0 := by
      have hle := inner_grad_projGradOp_sub_le hne hcomp hconv one_pos hx (g := g)
      change ⟪g x, d⟫_ℝ ≤ -(1 / 1) * ‖d‖ ^ 2 at hle
      linarith
    have hray := (hasDerivAt_ray (d := d) hf).tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (f (x + t • d) - f x) < c * ⟪g x, d⟫_ℝ := by
      simpa [slope_def_field, zero_smul, add_zero] using
        hray.eventually (gt_mem_nhds (by nlinarith : ⟪g x, d⟫_ℝ < c * ⟪g x, d⟫_ℝ))
    have ht_tend : Tendsto (fun m : ℕ ↦ αInit * β ^ m) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ mul_pos hα (pow_pos hβ0 m)⟩
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)
    obtain ⟨m, hm⟩ := (ht_tend.eventually hev).exists
    refine ⟨m, ?_⟩
    rw [armijoProjLinearCond_iff]
    set t := αInit * β ^ m
    have ht : 0 < t := mul_pos hα (pow_pos hβ0 m)
    have hm' : (f (x + t • d) - f x) / t < c * ⟪g x, d⟫_ℝ := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hm
    have hmul := (div_lt_iff₀ ht).mp hm'
    change f (x + t • d) ≤ f x + c * t * ⟪g x, d⟫_ℝ
    linarith

/-- Finite termination of relaxed (quadratic-in-step) Armijo backtracking: if `x ∈ K`, `f` is
Fr\'echet differentiable at `x` with gradient `g x`, `0 < αInit`, and `0 < β < 1`, then there
exists `m : ℕ` satisfying `Optimization.ArmijoProjCond` at `αInit * β ^ m` (even at fixed points
where the projected gradient direction vanishes). -/
theorem exists_armijoProj {f : E → ℝ} {g : E → E} {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (c : ℝ) {x : E} (hx : x ∈ K)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) {αInit β : ℝ} (hα : 0 < αInit)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ m : ℕ, ArmijoProjCond f g K hne hcomp hconv c x (αInit * β ^ m) := by
  set d := projGradOp K hne hcomp hconv 1 g x - x
  by_cases hd : d = 0
  · refine ⟨0, ?_⟩
    rw [armijoProjCond_iff]
    change f (x + (αInit * β ^ 0) • d) ≤ f x + c * (αInit * β ^ 0) * ⟪g x, (αInit * β ^ 0) • d⟫_ℝ
    simp [hd]
  · have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
    have hdesc : ⟪g x, d⟫_ℝ < 0 := by
      have hle := inner_grad_projGradOp_sub_le hne hcomp hconv one_pos hx (g := g)
      change ⟪g x, d⟫_ℝ ≤ -(1 / 1) * ‖d‖ ^ 2 at hle
      linarith
    set mid : ℝ := ⟪g x, d⟫_ℝ / 2
    have hray := (hasDerivAt_ray (d := d) hf).tendsto_slope_zero_right
    have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (f (x + t • d) - f x) < mid := by
      simpa [slope_def_field, zero_smul, add_zero] using
        hray.eventually (gt_mem_nhds (by dsimp [mid]; linarith : ⟪g x, d⟫_ℝ < mid))
    have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, mid < c * t * ⟪g x, d⟫_ℝ := by
      have htend : Tendsto (fun t : ℝ ↦ c * t * ⟪g x, d⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
        have h0 : Tendsto (fun t : ℝ ↦ c * t * ⟪g x, d⟫_ℝ) (𝓝 0) (𝓝 (c * 0 * ⟪g x, d⟫_ℝ)) :=
          ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
        rw [mul_zero, zero_mul] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      exact htend.eventually (lt_mem_nhds (by dsimp [mid]; linarith))
    have ht_tend : Tendsto (fun m : ℕ ↦ αInit * β ^ m) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ mul_pos hα (pow_pos hβ0 m)⟩
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hβ0.le hβ1)
    obtain ⟨m, hm1, hm2⟩ := (ht_tend.eventually (hev1.and hev2)).exists
    refine ⟨m, ?_⟩
    rw [armijoProjCond_iff, real_inner_smul_right]
    set t := αInit * β ^ m
    have ht : 0 < t := mul_pos hα (pow_pos hβ0 m)
    have hm1' : (f (x + t • d) - f x) / t < mid := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hm1
    have hmul := (div_lt_iff₀ ht).mp (hm1'.trans hm2)
    change f (x + t • d) ≤ f x + c * t * (t * ⟪g x, d⟫_ℝ)
    linarith

/-- Minimal backtracking exponent `m : ℕ` satisfying `Optimization.ArmijoProjCond` at
`αInit * β ^ m` (defaulting to `0` if no exponent satisfies the condition). -/
noncomputable def armijoProjExp (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x : E) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, ArmijoProjCond f g K hne hcomp hconv c x (αInit * β ^ m) then
    Nat.find h
  else 0

/-- Definitional equality for `Optimization.armijoProjExp`. -/
theorem armijoProjExp_def (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x : E) :
    armijoProjExp f g K hne hcomp hconv αInit β c x = by
      classical
      exact if h : ∃ m : ℕ, ArmijoProjCond f g K hne hcomp hconv c x (αInit * β ^ m) then
        Nat.find h
      else 0 := by
  unfold armijoProjExp
  rfl

/-- Armijo backtracking step size `αInit * β ^ armijoProjExp ... x`. -/
noncomputable def armijoProjStepSize (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x : E) : ℝ :=
  αInit * β ^ armijoProjExp f g K hne hcomp hconv αInit β c x

/-- Unapplied definitional equality for `Optimization.armijoProjStepSize`. -/
theorem armijoProjStepSize_def (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) :
    armijoProjStepSize f g K hne hcomp hconv αInit β c =
      fun x ↦ αInit * β ^ armijoProjExp f g K hne hcomp hconv αInit β c x := by
  unfold armijoProjStepSize
  rfl

/-- Applied definitional equality for `Optimization.armijoProjStepSize`. -/
@[simp, grind =]
theorem armijoProjStepSize_apply (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x : E) :
    armijoProjStepSize f g K hne hcomp hconv αInit β c x =
      αInit * β ^ armijoProjExp f g K hne hcomp hconv αInit β c x := by
  unfold armijoProjStepSize
  rfl

/-- Positivity of `Optimization.armijoProjStepSize` whenever `0 < αInit` and `0 < β`. -/
theorem armijoProjStepSize_pos (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β : ℝ} (hα : 0 < αInit)
    (hβ : 0 < β) (c : ℝ) (x : E) :
    0 < armijoProjStepSize f g K hne hcomp hconv αInit β c x := by
  rw [armijoProjStepSize_apply]
  exact mul_pos hα (pow_pos hβ _)

/-- Upper bound `armijoProjStepSize ... x ≤ αInit` whenever `0 ≤ αInit` and `0 ≤ β ≤ 1`. -/
theorem armijoProjStepSize_le (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β : ℝ} (hα : 0 ≤ αInit)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (c : ℝ) (x : E) :
    armijoProjStepSize f g K hne hcomp hconv αInit β c x ≤ αInit := by
  rw [armijoProjStepSize_apply]
  exact mul_le_of_le_one_right hα (pow_le_one₀ hβ0 hβ1)

/-- The step size selected by `Optimization.armijoProjStepSize` satisfies
`Optimization.ArmijoProjCond` whenever `x ∈ K`, `f` is differentiable at `x` with gradient `g x`,
`0 < αInit`, and `0 < β < 1`. -/
theorem armijoProjCond_armijoProjStepSize {f : E → ℝ} {g : E → E} {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β : ℝ} (hα : 0 < αInit)
    (hβ0 : 0 < β) (hβ1 : β < 1) (c : ℝ) {x : E} (hx : x ∈ K)
    (hf : HasFDerivAt f (innerSL ℝ (g x)) x) :
    ArmijoProjCond f g K hne hcomp hconv c x
      (armijoProjStepSize f g K hne hcomp hconv αInit β c x) := by
  classical
  have hex : ∃ m : ℕ, ArmijoProjCond f g K hne hcomp hconv c x (αInit * β ^ m) :=
    exists_armijoProj hne hcomp hconv c hx hf hα hβ0 hβ1
  simp only [armijoProjStepSize_apply, armijoProjExp_def, hex, ↓reduceDIte]
  exact Nat.find_spec hex

/-- Minimality of `Optimization.armijoProjExp`: any smaller exponent fails
`Optimization.ArmijoProjCond`. -/
theorem not_armijoProjCond_of_lt_armijoProjExp {f : E → ℝ} {g : E → E} {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β c : ℝ} {x : E}
    {m : ℕ} (hm : m < armijoProjExp f g K hne hcomp hconv αInit β c x) :
    ¬ ArmijoProjCond f g K hne hcomp hconv c x (αInit * β ^ m) := by
  classical
  by_cases hex : ∃ k : ℕ, ArmijoProjCond f g K hne hcomp hconv c x (αInit * β ^ k)
  · simp only [armijoProjExp_def, hex, ↓reduceDIte] at hm
    exact Nat.find_min hex hm
  · simp only [armijoProjExp_def, hex, ↓reduceDIte] at hm
    exact absurd hm (Nat.not_lt_zero m)

/-- Armijo backtracking projected gradient sequence starting from `x₀`. -/
noncomputable def armijoProjSeq (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 =>
      let x := armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k
      let lam := armijoProjStepSize f g K hne hcomp hconv αInit β c x
      x + lam • (projGradOp K hne hcomp hconv 1 g x - x)

/-- Stepwise definitional equation for `Optimization.armijoProjSeq`. -/
theorem armijoProjSeq_def (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x₀ : E) :
    ∀ k : ℕ, armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k =
      match k with
      | 0 => x₀
      | m + 1 =>
          let x := armijoProjSeq f g K hne hcomp hconv αInit β c x₀ m
          let lam := armijoProjStepSize f g K hne hcomp hconv αInit β c x
          x + lam • (projGradOp K hne hcomp hconv 1 g x - x) := by
  intro k
  cases k with
  | zero => unfold armijoProjSeq; rfl
  | succ m => conv_lhs => unfold armijoProjSeq

/-- Initial value of `Optimization.armijoProjSeq` at index `0`. -/
@[simp, grind =]
theorem armijoProjSeq_zero (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x₀ : E) :
    armijoProjSeq f g K hne hcomp hconv αInit β c x₀ 0 = x₀ := by
  unfold armijoProjSeq
  rfl

/-- Recursive step of `Optimization.armijoProjSeq` at index `k + 1`. -/
@[simp, grind =]
theorem armijoProjSeq_succ (f : E → ℝ) (g : E → E) (K : Set E) (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) (αInit β c : ℝ) (x₀ : E) (k : ℕ) :
    armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1) =
      armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k +
        armijoProjStepSize f g K hne hcomp hconv αInit β c
            (armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k) •
          (projGradOp K hne hcomp hconv 1 g
              (armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k) -
            armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k) := by
  conv_lhs => unfold armijoProjSeq

/-- Feasibility invariance of `Optimization.armijoProjSeq`: when `0 < αInit ≤ 1`, `0 < β < 1`,
and `x₀ ∈ K`, every iterate remains in `K`. -/
theorem armijoProjSeq_mem (f : E → ℝ) (g : E → E) {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β : ℝ} (hα0 : 0 < αInit)
    (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (c : ℝ) {x₀ : E} (hx₀ : x₀ ∈ K) (k : ℕ) :
    armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k ∈ K := by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
      rw [armijoProjSeq_succ]
      set xk := armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k
      set lam := armijoProjStepSize f g K hne hcomp hconv αInit β c xk
      have hlam0 : 0 ≤ lam := (armijoProjStepSize_pos f g K hne hcomp hconv hα0 hβ0 c xk).le
      have hlam1 : lam ≤ 1 :=
        (armijoProjStepSize_le f g K hne hcomp hconv hα0.le hβ0.le hβ1.le c xk).trans hα1
      exact hconv.add_smul_sub_mem ih (projGradOp_mem K hne hcomp hconv 1 g xk) ⟨hlam0, hlam1⟩

private lemma armijoProjSeq_step_decrease {f : E → ℝ} {g : E → E} {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β c : ℝ} (hα0 : 0 < αInit)
    (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 ≤ c) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (k : ℕ) :
    c * ‖armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1) -
        armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k‖ ^ 2 ≤
      f (armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k) -
        f (armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1)) := by
  set x := armijoProjSeq f g K hne hcomp hconv αInit β c x₀
  have hxk : x k ∈ K := armijoProjSeq_mem f g hne hcomp hconv hα0 hα1 hβ0 hβ1 c hx₀ k
  set lam := armijoProjStepSize f g K hne hcomp hconv αInit β c (x k)
  set d := projGradOp K hne hcomp hconv 1 g (x k) - x k
  have harm := armijoProjCond_armijoProjStepSize hne hcomp hconv hα0 hβ0 hβ1 c hxk (hf (x k))
  rw [armijoProjCond_iff] at harm
  have hsucc : x (k + 1) = x k + lam • d := armijoProjSeq_succ f g K hne hcomp hconv αInit β c x₀ k
  have hdiff : x (k + 1) - x k = lam • d := by rw [hsucc, add_sub_cancel_left]
  have hnorm : ‖x (k + 1) - x k‖ ^ 2 = lam ^ 2 * ‖d‖ ^ 2 := by
    have hlam0 : 0 ≤ lam := (armijoProjStepSize_pos f g K hne hcomp hconv hα0 hβ0 c (x k)).le
    rw [hdiff, norm_smul, Real.norm_of_nonneg hlam0, mul_pow]
  have hdesc : ⟪g (x k), d⟫_ℝ ≤ -‖d‖ ^ 2 := by
    simpa [d] using inner_grad_projGradOp_sub_le hne hcomp hconv one_pos hxk (g := g)
  have harm' : f (x (k + 1)) ≤ f (x k) + c * lam * ⟪g (x k), lam • d⟫_ℝ := by
    rw [hsucc]
    exact harm
  have hinner : c * lam * ⟪g (x k), lam • d⟫_ℝ ≤ -c * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [real_inner_smul_right, hnorm]
    have hmul : c * lam ^ 2 * ⟪g (x k), d⟫_ℝ ≤ c * lam ^ 2 * (-‖d‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hdesc (mul_nonneg hc (sq_nonneg lam))
    linarith
  linarith

/-- Objective antitonicity along `Optimization.armijoProjSeq` whenever `0 ≤ c`. -/
theorem armijoProjSeq_antitone {f : E → ℝ} {g : E → E} {K : Set E} (hne : K.Nonempty)
    (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β c : ℝ} (hα0 : 0 < αInit)
    (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 ≤ c) {x₀ : E} (hx₀ : x₀ ∈ K)
    (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) :
    Antitone (fun k : ℕ ↦ f (armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hdec := armijoProjSeq_step_decrease hne hcomp hconv hα0 hα1 hβ0 hβ1 hc hx₀ hf k
  have hnn : 0 ≤ c * ‖armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1) -
      armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k‖ ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  linarith

/-- Summability of squared step increments `‖x (k + 1) - x k‖ ^ 2` along
`Optimization.armijoProjSeq` when `0 < c` and the objective values are bounded below. -/
theorem summable_sq_norm_sub_of_armijoProjSeq {f : E → ℝ} {g : E → E} {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β c : ℝ}
    (hα0 : 0 < αInit) (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    {x₀ : E} (hx₀ : x₀ ∈ K) (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hbdd : BddBelow (Set.range (f ∘ armijoProjSeq f g K hne hcomp hconv αInit β c x₀))) :
    Summable (fun k : ℕ ↦ ‖armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1) -
      armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k‖ ^ 2) := by
  set x := armijoProjSeq f g K hne hcomp hconv αInit β c x₀
  obtain ⟨M, hM⟩ := hbdd
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hbound : ∀ N : ℕ, ∑ k ∈ Finset.range N, c * ‖x (k + 1) - x k‖ ^ 2 ≤ f (x 0) - M := by
    intro N
    have hsum_le : ∑ k ∈ Finset.range N, c * ‖x (k + 1) - x k‖ ^ 2 ≤
        ∑ k ∈ Finset.range N, (f (x k) - f (x (k + 1))) :=
      Finset.sum_le_sum fun k _ ↦
        armijoProjSeq_step_decrease hne hcomp hconv hα0 hα1 hβ0 hβ1 hc.le hx₀ hf k
    have hMN : M ≤ f (x N) := hM ⟨N, rfl⟩
    linarith [htel N]
  have hsum_c : Summable (fun k : ℕ ↦ c * ‖x (k + 1) - x k‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg hc.le (sq_nonneg _)) hbound
  simpa [inv_mul_cancel_left₀ hc.ne'] using hsum_c.mul_left c⁻¹

/-- Vanishing of squared step increments `‖x (k + 1) - x k‖ ^ 2 → 0` along
`Optimization.armijoProjSeq` when `0 < c` and the objective values are bounded below. -/
theorem tendsto_sq_norm_sub_zero_of_armijoProjSeq {f : E → ℝ} {g : E → E} {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β c : ℝ}
    (hα0 : 0 < αInit) (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    {x₀ : E} (hx₀ : x₀ ∈ K) (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hbdd : BddBelow (Set.range (f ∘ armijoProjSeq f g K hne hcomp hconv αInit β c x₀))) :
    Tendsto (fun k : ℕ ↦ ‖armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1) -
      armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k‖ ^ 2) atTop (𝓝 0) :=
  (summable_sq_norm_sub_of_armijoProjSeq hne hcomp hconv hα0 hα1 hβ0 hβ1 hc hx₀ hf
    hbdd).tendsto_atTop_zero

/-- Vanishing of step increments `‖x (k + 1) - x k‖ → 0` along `Optimization.armijoProjSeq`. -/
theorem tendsto_norm_sub_zero_of_armijoProjSeq {f : E → ℝ} {g : E → E} {K : Set E}
    (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K) {αInit β c : ℝ}
    (hα0 : 0 < αInit) (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hc : 0 < c)
    {x₀ : E} (hx₀ : x₀ ∈ K) (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hbdd : BddBelow (Set.range (f ∘ armijoProjSeq f g K hne hcomp hconv αInit β c x₀))) :
    Tendsto (fun k : ℕ ↦ ‖armijoProjSeq f g K hne hcomp hconv αInit β c x₀ (k + 1) -
      armijoProjSeq f g K hne hcomp hconv αInit β c x₀ k‖) atTop (𝓝 0) := by
  have hsq :=
    tendsto_sq_norm_sub_zero_of_armijoProjSeq hne hcomp hconv hα0 hα1 hβ0 hβ1 hc hx₀ hf hbdd
  simpa [Real.sqrt_zero, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq

/-- **Cluster-point stationarity for Armijo backtracking projected gradient:** if `0 < αInit ≤ 1`,
`0 < β < 1`, `0 < c`, `x₀ ∈ K`, `f` has continuous gradient `g`, `f` is bounded below along
`armijoProjSeq`, and a subsequence `x ∘ φ` converges to `xStar`, then `xStar` solves `VI(K, g)`. -/
theorem isVariationalInequalitySol_of_tendsto_subseq_armijoProjSeq {f : E → ℝ} {g : E → E}
    {K : Set E} (hne : K.Nonempty) (hcomp : IsComplete K) (hconv : Convex ℝ K)
    {αInit β c : ℝ} (hα0 : 0 < αInit) (hα1 : αInit ≤ 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hc : 0 < c) {x₀ : E} (hx₀ : x₀ ∈ K) (hf : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : Continuous g)
    (hbdd : BddBelow (Set.range (f ∘ armijoProjSeq f g K hne hcomp hconv αInit β c x₀)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {xStar : E}
    (hxφ : Tendsto (armijoProjSeq f g K hne hcomp hconv αInit β c x₀ ∘ φ) atTop (𝓝 xStar)) :
    GameTheory.IsVariationalInequalitySol K g xStar := by
  set x := armijoProjSeq f g K hne hcomp hconv αInit β c x₀
  set T := projGradOp K hne hcomp hconv 1 g
  set dStar := T xStar - xStar
  have hxStar_mem : xStar ∈ K := hcomp.isClosed.mem_of_tendsto hxφ
    (Eventually.of_forall fun j ↦ armijoProjSeq_mem f g hne hcomp hconv hα0 hα1 hβ0 hβ1 c hx₀ (φ j))
  rw [← projGradOp_eq_self_iff_isVariationalInequalitySol hne hcomp hconv one_pos]
  by_contra hne_fix
  have hdStar_ne : dStar ≠ 0 := sub_ne_zero.mpr hne_fix
  have hdStar_norm_pos : 0 < ‖dStar‖ := norm_pos_iff.mpr hdStar_ne
  let d : ℕ → E := fun k ↦ T (x k) - x k
  let lam : ℕ → ℝ := fun k ↦ armijoProjStepSize f g K hne hcomp hconv αInit β c (x k)
  have hd_lim : Tendsto (fun j ↦ d (φ j)) atTop (𝓝 dStar) :=
    ((continuous_projGradOp hne hcomp hconv 1 hg).sub continuous_id).continuousAt.tendsto.comp hxφ
  have hnorm_d_lim : Tendsto (fun j ↦ ‖d (φ j)‖) atTop (𝓝 ‖dStar‖) := hd_lim.norm
  have hstep_lim : Tendsto (fun j ↦ ‖x (φ j + 1) - x (φ j)‖) atTop (𝓝 0) :=
    (tendsto_norm_sub_zero_of_armijoProjSeq hne hcomp hconv hα0 hα1 hβ0 hβ1 hc hx₀ hf hbdd).comp
      hφ.tendsto_atTop
  have hprod_lim : Tendsto (fun j ↦ lam (φ j) * ‖d (φ j)‖) atTop (𝓝 0) := by
    refine hstep_lim.congr fun j ↦ ?_
    have hlam_nn : 0 ≤ lam (φ j) :=
      (armijoProjStepSize_pos f g K hne hcomp hconv hα0 hβ0 c (x (φ j))).le
    have hdiff : x (φ j + 1) - x (φ j) = lam (φ j) • d (φ j) := by
      dsimp only [x, lam, d, T]
      rw [armijoProjSeq_succ, add_sub_cancel_left]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hlam_nn]
  have hlam_lim : Tendsto (fun j ↦ lam (φ j)) atTop (𝓝 0) := by
    have hdiv := hprod_lim.div hnorm_d_lim hdStar_norm_pos.ne'
    rw [zero_div] at hdiv
    have hpos_ev : ∀ᶠ j in atTop, ‖d (φ j)‖ ≠ 0 :=
      (hnorm_d_lim.eventually (lt_mem_nhds hdStar_norm_pos)).mono fun _ hj ↦ hj.ne'
    exact hdiv.congr' (hpos_ev.mono fun j hj ↦ mul_div_cancel_right₀ _ hj)
  have hm_pos_ev : ∀ᶠ j in atTop,
      1 ≤ armijoProjExp f g K hne hcomp hconv αInit β c (x (φ j)) := by
    refine (hlam_lim.eventually (gt_mem_nhds hα0)).mono fun j hj ↦ ?_
    by_contra hlt
    have hm0 : armijoProjExp f g K hne hcomp hconv αInit β c (x (φ j)) = 0 := by omega
    have hEq : lam (φ j) = αInit := by
      dsimp only [lam]
      rw [armijoProjStepSize_apply, hm0, pow_zero, mul_one]
    linarith
  let s : ℕ → ℝ := fun j ↦ lam (φ j) / β
  have hs_pos : ∀ j, 0 < s j := fun j ↦
    div_pos (armijoProjStepSize_pos f g K hne hcomp hconv hα0 hβ0 c (x (φ j))) hβ0
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    simpa [zero_div] using hlam_lim.div_const β
  have hfail_ev : ∀ᶠ j in atTop,
      c * s j * ⟪g (x (φ j)), d (φ j)⟫_ℝ <
        (f (x (φ j) + s j • d (φ j)) - f (x (φ j))) / s j := by
    refine hm_pos_ev.mono fun j hj ↦ ?_
    set m := armijoProjExp f g K hne hcomp hconv αInit β c (x (φ j))
    have hnot := not_armijoProjCond_of_lt_armijoProjExp hne hcomp hconv (Nat.sub_lt hj one_pos)
    rw [armijoProjCond_iff, real_inner_smul_right] at hnot
    push Not at hnot
    have hs_eq : s j = αInit * β ^ (m - 1) := by
      change lam (φ j) / β = αInit * β ^ (m - 1)
      dsimp only [lam]
      rw [armijoProjStepSize_apply]
      change αInit * β ^ m / β = αInit * β ^ (m - 1)
      have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hj).symm
      conv_lhs => rw [hm_eq, pow_succ]
      field_simp [hβ0.ne']
    rw [← hs_eq] at hnot
    have hnot' : c * s j * ⟪g (x (φ j)), d (φ j)⟫_ℝ * s j <
        f (x (φ j) + s j • d (φ j)) - f (x (φ j)) := by
      change f (x (φ j)) + c * s j * (s j * ⟪g (x (φ j)), d (φ j)⟫_ℝ) <
        f (x (φ j) + s j • d (φ j)) at hnot
      linarith
    exact (lt_div_iff₀ (hs_pos j)).mpr hnot'
  have hmvt : ∀ j, ∃ θ ∈ Set.Ioo (0 : ℝ) (s j),
      ⟪g (x (φ j) + θ • d (φ j)), d (φ j)⟫_ℝ =
        (f (x (φ j) + s j • d (φ j)) - f (x (φ j))) / s j := by
    intro j
    let ψ : ℝ → ℝ := fun t ↦ f (x (φ j) + t • d (φ j))
    let ψ' : ℝ → ℝ := fun t ↦ ⟪g (x (φ j) + t • d (φ j)), d (φ j)⟫_ℝ
    have hderiv : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦ by
      have hline : HasDerivAt (fun u : ℝ ↦ x (φ j) + u • d (φ j)) (d (φ j)) t := by
        simpa using ((hasDerivAt_id t).smul_const (d (φ j))).const_add (x (φ j))
      simpa [ψ, ψ', Function.comp_def] using (hf (x (φ j) + t • d (φ j))).comp_hasDerivAt t hline
    have hcont : ContinuousOn ψ (Set.Icc 0 (s j)) :=
      fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope ψ ψ' (hs_pos j) hcont
      (fun t _ ↦ hderiv t)
    refine ⟨θ, hθ_mem, ?_⟩
    simpa [ψ, ψ', sub_zero, zero_smul, add_zero] using hθ_eq
  choose θ hθ_mem hθ_eq using hmvt
  have hθ_lim : Tendsto θ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_lim
      (fun j ↦ (hθ_mem j).1.le) (fun j ↦ (hθ_mem j).2.le)
  have hpt_lim : Tendsto (fun j ↦ x (φ j) + θ j • d (φ j)) atTop (𝓝 xStar) := by
    simpa [zero_smul, add_zero] using hxφ.add (hθ_lim.smul hd_lim)
  have hlhs_lim : Tendsto (fun j ↦ ⟪g (x (φ j) + θ j • d (φ j)), d (φ j)⟫_ℝ) atTop
      (𝓝 ⟪g xStar, dStar⟫_ℝ) :=
    (hg.continuousAt.tendsto.comp hpt_lim).inner hd_lim
  have hrhs_lim : Tendsto (fun j ↦ c * s j * ⟪g (x (φ j)), d (φ j)⟫_ℝ) atTop (𝓝 0) := by
    have hg_lim : Tendsto (fun j ↦ g (x (φ j))) atTop (𝓝 (g xStar)) :=
      hg.continuousAt.tendsto.comp hxφ
    simpa using ((tendsto_const_nhds.mul hs_lim).mul (hg_lim.inner hd_lim))
  have hle_ev : ∀ᶠ j in atTop,
      c * s j * ⟪g (x (φ j)), d (φ j)⟫_ℝ ≤ ⟪g (x (φ j) + θ j • d (φ j)), d (φ j)⟫_ℝ :=
    hfail_ev.mono fun j hj ↦ (hθ_eq j).symm ▸ hj.le
  have hnonneg : 0 ≤ ⟪g xStar, dStar⟫_ℝ := le_of_tendsto_of_tendsto hrhs_lim hlhs_lim hle_ev
  have hnonpos : ⟪g xStar, dStar⟫_ℝ ≤ -‖dStar‖ ^ 2 := by
    simpa [dStar, T] using inner_grad_projGradOp_sub_le hne hcomp hconv one_pos hxStar_mem (g := g)
  have hsq_pos : 0 < ‖dStar‖ ^ 2 := sq_pos_of_pos hdStar_norm_pos
  linarith

end ArmijoProjectedGradient

/-! ### 4. Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma hilbertProjection_Ici_zero (hne : (Set.Ici (0 : ℝ)).Nonempty)
    (hcomp : IsComplete (Set.Ici (0 : ℝ))) (hconv : Convex ℝ (Set.Ici (0 : ℝ))) (z : ℝ) :
    GameTheory.hilbertProjection (Set.Ici (0 : ℝ)) hne hcomp hconv z = max z 0 := by
  refine ((GameTheory.eq_hilbertProjection_iff hne hcomp hconv).mpr ⟨le_max_right z 0, ?_⟩).symm
  intro y hy
  simp only [RCLike.inner_apply, conj_trivial]
  rcases le_total z 0 with hz | hz
  · rw [max_eq_right hz]
    nlinarith [show (0 : ℝ) ≤ y from hy]
  · rw [max_eq_left hz]
    simp

private lemma hasFDerivAt_real_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasFDerivAt f (innerSL ℝ f') x := by
  convert h.hasFDerivAt using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]

/-- **Positive quadratic convergence witness:** for `f x = (x - 1) ^ 2 / 2` on `K = [0, ∞)` with
`L = 1`, `α = 1 < 2 / L`, constant relaxation `lam k = 1 / 2`, and `x₀ = 0`, all iterates remain
in `[0, ∞)` with explicit formula `x_k = 1 - (1 / 2) ^ k` and converge uniquely to the
variational inequality solution `1`. -/
theorem dampedProjGradSeq_half_sub_one_sq_witness :
    let K : Set ℝ := Set.Ici 0
    let hne : K.Nonempty := ⟨0, le_rfl⟩
    let hcomp : IsComplete K := isClosed_Ici.isComplete
    let hconv : Convex ℝ K := convex_Ici 0
    let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
    let g : ℝ → ℝ := fun x ↦ x - 1
    let seq := dampedProjGradSeq K hne hcomp hconv 1 g (fun _ ↦ 1 / 2) 0
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧
      GameTheory.IsVariationalInequalitySol K g 1 ∧
      (∀ k : ℕ, seq k ∈ K) ∧
      (∀ k : ℕ, seq k = 1 - (1 / 2 : ℝ) ^ k) ∧
      (∃! xStar : ℝ, GameTheory.IsVariationalInequalitySol K g xStar ∧
        Tendsto seq atTop (𝓝 xStar)) := by
  dsimp only
  let K : Set ℝ := Set.Ici 0
  let hne : K.Nonempty := ⟨0, le_rfl⟩
  let hcomp : IsComplete K := isClosed_Ici.isComplete
  let hconv : Convex ℝ K := convex_Ici 0
  let f : ℝ → ℝ := fun x ↦ (x - 1) ^ 2 / 2
  let g : ℝ → ℝ := fun x ↦ x - 1
  let seq := dampedProjGradSeq K hne hcomp hconv 1 g (fun _ ↦ 1 / 2) 0
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have ha' : 1 - a = b := by linarith
    have hb' : 1 - b = a := by linarith
    have hab1 : a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
    have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - (a + b)) ^ 2 =
        a * b * (x - y) ^ 2 := by
      calc a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - (a + b)) ^ 2
          = a * (1 - a) * (x - 1) ^ 2 + b * (1 - b) * (y - 1) ^ 2 -
              2 * a * b * (x - 1) * (y - 1) := by ring
        _ = a * b * (x - y) ^ 2 := by rw [ha', hb']; ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    change ((a * x + b * y) - 1) ^ 2 / 2 ≤ a * ((x - 1) ^ 2 / 2) + b * ((y - 1) ^ 2 / 2)
    rw [hab1]
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨by norm_num, fun x ↦ hasFDerivAt_real_of_hasDerivAt ?_, fun x y ↦ by simp [g]⟩
    simpa [f, g] using (((hasDerivAt_id x).sub_const 1).pow 2).div_const (2 : ℝ)
  have hsol1 : GameTheory.IsVariationalInequalitySol K g 1 := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    exact ⟨by norm_num [K], fun y _ ↦ by simp [g]⟩
  have hmem : ∀ k : ℕ, seq k ∈ K :=
    dampedProjGradSeq_mem hne hcomp hconv 1 g (fun _ ↦ ⟨by norm_num, by norm_num⟩)
      (by norm_num [K])
  have hformula : ∀ k : ℕ, seq k = 1 - (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
        have hstep : seq k - (1 : ℝ) • g (seq k) = 1 := by simp [g]
        change dampedProjGradSeq K hne hcomp hconv 1 g (fun _ ↦ 1 / 2) 0 (k + 1) =
          1 - (1 / 2 : ℝ) ^ (k + 1)
        rw [dampedProjGradSeq_succ, dampedProjGradStep_apply, projGradOp_apply,
          hilbertProjection_Ici_zero hne hcomp hconv]
        change seq k + (1 / 2 : ℝ) • (-seq k + max (seq k - (1 : ℝ) • g (seq k)) 0) =
          1 - (1 / 2 : ℝ) ^ (k + 1)
        rw [hstep, max_eq_left (by norm_num), smul_eq_mul, ih]
        ring
  have hconv_seq : ∃! xStar : ℝ, GameTheory.IsVariationalInequalitySol K g xStar ∧
      Tendsto seq atTop (𝓝 xStar) :=
    existsUnique_tendsto_dampedProjGradSeq hne hcomp hconv one_pos one_pos (by norm_num) hf_conv
      hsmooth ⟨1, hsol1⟩ (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) (fun hsum ↦ by
        have hlim := hsum.tendsto_atTop_zero
        have hval := tendsto_nhds_unique hlim (tendsto_const_nhds (x :=
          (1 / 2 : ℝ) * (1 - 1 / (2 - 1 * 1 / 2) * (1 / 2))))
        norm_num at hval) 0
  exact ⟨hf_conv, hsmooth, hsol1, hmem, hformula, hconv_seq⟩

/-- **Step-size sharpness counterexample (`α > 2 / L`):** for `f x = 2 * (x - 1) ^ 2` on
`K = [0, ∞)` (`L = 4`, threshold `2 / L = 1 / 2`), step size `α = 1`, relaxation `lam k = 1`,
and `x₀ = 101 / 100`, the unique variational inequality solution is `1`, yet the iterates enter a
`0 ↔ 4` two-cycle from step `5` onward and fail to converge to any limit. -/
theorem not_tendsto_dampedProjGradSeq_large_L_witness :
    let K : Set ℝ := Set.Ici 0
    let hne : K.Nonempty := ⟨0, le_rfl⟩
    let hcomp : IsComplete K := isClosed_Ici.isComplete
    let hconv : Convex ℝ K := convex_Ici 0
    let f : ℝ → ℝ := fun x ↦ 2 * (x - 1) ^ 2
    let g : ℝ → ℝ := fun x ↦ 4 * (x - 1)
    let seq := dampedProjGradSeq K hne hcomp hconv 1 g (fun _ ↦ 1) (101 / 100)
    ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad 4 f g ∧
      GameTheory.IsVariationalInequalitySol K g 1 ∧
      (∀ m : ℕ, seq (2 * m + 5) = 0 ∧ seq (2 * m + 6) = 4) ∧
      ∀ z : ℝ, ¬ Tendsto seq atTop (𝓝 z) := by
  dsimp only
  let K : Set ℝ := Set.Ici 0
  let hne : K.Nonempty := ⟨0, le_rfl⟩
  let hcomp : IsComplete K := isClosed_Ici.isComplete
  let hconv : Convex ℝ K := convex_Ici 0
  let f : ℝ → ℝ := fun x ↦ 2 * (x - 1) ^ 2
  let g : ℝ → ℝ := fun x ↦ 4 * (x - 1)
  let seq := dampedProjGradSeq K hne hcomp hconv 1 g (fun _ ↦ 1) (101 / 100)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have ha' : 1 - a = b := by linarith
    have hb' : 1 - b = a := by linarith
    have hab1 : a * x + b * y - 1 = a * x + b * y - (a + b) := by rw [hab]
    have hid : a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - (a + b)) ^ 2 =
        a * b * (x - y) ^ 2 := by
      calc a * (x - 1) ^ 2 + b * (y - 1) ^ 2 - (a * x + b * y - (a + b)) ^ 2
          = a * (1 - a) * (x - 1) ^ 2 + b * (1 - b) * (y - 1) ^ 2 -
              2 * a * b * (x - 1) * (y - 1) := by ring
        _ = a * b * (x - y) ^ 2 := by rw [ha', hb']; ring
    have hnn : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    change 2 * ((a * x + b * y) - 1) ^ 2 ≤ a * (2 * (x - 1) ^ 2) + b * (2 * (y - 1) ^ 2)
    rw [hab1]
    linarith
  have hsmooth : TauCeti.HasLipschitzGrad 4 f g := by
    refine ⟨by norm_num, fun x ↦ hasFDerivAt_real_of_hasDerivAt ?_, fun x y ↦ ?_⟩
    · refine ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (2 : ℝ)).congr_deriv ?_
      simp [g]
      ring
    · rw [show g x - g y = 4 * (x - y) by simp [g]; ring, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), Real.norm_eq_abs]
  have hsol1 : GameTheory.IsVariationalInequalitySol K g 1 := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    exact ⟨by norm_num [K], fun y _ ↦ by simp [g]⟩
  have hstep_eq : ∀ n : ℕ, seq (n + 1) = max (4 - 3 * seq n) 0 := fun n ↦ by
    dsimp only [seq]
    rw [dampedProjGradSeq_succ, dampedProjGradStep_apply, projGradOp_apply,
      hilbertProjection_Ici_zero hne hcomp hconv]
    simp only [smul_eq_mul, one_mul, add_neg_cancel_left]
    dsimp only [g]
    ring_nf
  have h0 : seq 0 = 101 / 100 := rfl
  have h1 : seq 1 = 97 / 100 := by rw [hstep_eq 0, h0]; norm_num
  have h2 : seq 2 = 109 / 100 := by rw [hstep_eq 1, h1]; norm_num
  have h3 : seq 3 = 73 / 100 := by rw [hstep_eq 2, h2]; norm_num
  have h4 : seq 4 = 181 / 100 := by rw [hstep_eq 3, h3]; norm_num
  have h5 : seq 5 = 0 := by rw [hstep_eq 4, h4]; norm_num
  have hcycle : ∀ m : ℕ, seq (2 * m + 5) = 0 ∧ seq (2 * m + 6) = 4 := by
    intro m
    induction m with
    | zero => exact ⟨h5, by rw [show 2 * 0 + 6 = 5 + 1 by ring, hstep_eq 5, h5]; norm_num⟩
    | succ m ih =>
        have hodd : seq (2 * (m + 1) + 5) = 0 := by
          rw [show 2 * (m + 1) + 5 = (2 * m + 6) + 1 by ring, hstep_eq, ih.2]; norm_num
        exact ⟨hodd, by
          rw [show 2 * (m + 1) + 6 = (2 * (m + 1) + 5) + 1 by ring, hstep_eq, hodd]; norm_num⟩
  have hdiv : ∀ z : ℝ, ¬ Tendsto seq atTop (𝓝 z) := by
    intro z hz
    have h6 : Tendsto (fun m : ℕ ↦ 2 * m + 6) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have h5t : Tendsto (fun m : ℕ ↦ 2 * m + 5) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩
    have heven4 : Tendsto (fun m : ℕ ↦ seq (2 * m + 6)) atTop (𝓝 4) := by
      simp [fun m ↦ (hcycle m).2]
    have hodd0 : Tendsto (fun m : ℕ ↦ seq (2 * m + 5)) atTop (𝓝 0) := by
      simp [fun m ↦ (hcycle m).1]
    have hz4 : z = 4 := tendsto_nhds_unique (hz.comp h6) heven4
    have hz0 : z = 0 := tendsto_nhds_unique (hz.comp h5t) hodd0
    linarith
  exact ⟨hf_conv, hsmooth, hsol1, hcycle, hdiv⟩

/-- **Bounded-below smooth convex Armijo witness without equilibrium:** on `K = [0, ∞)`, the
objective `f x = Real.exp (-x)` is convex, everywhere differentiable with continuous gradient
`g x = -Real.exp (-x)`, and bounded below along every `Optimization.armijoProjSeq`, yet `VI(K, g)`
admits no solution and consequently `armijoProjSeq` has no convergent subsequence. -/
theorem armijoProjSeq_exp_neg_no_equilibrium :
    let K : Set ℝ := Set.Ici 0
    let hne : K.Nonempty := ⟨0, le_rfl⟩
    let hcomp : IsComplete K := isClosed_Ici.isComplete
    let hconv : Convex ℝ K := convex_Ici 0
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
    let g : ℝ → ℝ := fun x ↦ -Real.exp (-x)
    let seq := armijoProjSeq f g K hne hcomp hconv 1 (1 / 2) (1 / 2) 0
    ConvexOn ℝ Set.univ f ∧
      (∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z) ∧
      Continuous g ∧
      BddBelow (Set.range (f ∘ seq)) ∧
      (¬ ∃ xStar : ℝ, GameTheory.IsVariationalInequalitySol K g xStar) ∧
      (¬ ∃ (φ : ℕ → ℕ) (xStar : ℝ), StrictMono φ ∧ Tendsto (seq ∘ φ) atTop (𝓝 xStar)) := by
  dsimp only
  let K : Set ℝ := Set.Ici 0
  let hne : K.Nonempty := ⟨0, le_rfl⟩
  let hcomp : IsComplete K := isClosed_Ici.isComplete
  let hconv : Convex ℝ K := convex_Ici 0
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let g : ℝ → ℝ := fun x ↦ -Real.exp (-x)
  let seq := armijoProjSeq f g K hne hcomp hconv 1 (1 / 2) (1 / 2) 0
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
    simpa [f, smul_eq_mul, show -(a * x + b * y) = a * (-x) + b * (-y) by ring] using h
  have hf_deriv : ∀ z : ℝ, HasFDerivAt f (innerSL ℝ (g z)) z := fun z ↦ by
    refine hasFDerivAt_real_of_hasDerivAt ?_
    have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) z := (hasDerivAt_id z).neg
    simpa [f, g, Function.comp_def] using (Real.hasDerivAt_exp (-z)).comp z hneg
  have hg_cont : Continuous g := by fun_prop
  have hbdd : BddBelow (Set.range (f ∘ seq)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (Real.exp_pos _).le⟩
  have hno_sol : ¬ ∃ xStar : ℝ, GameTheory.IsVariationalInequalitySol K g xStar := by
    rintro ⟨xStar, hxStar⟩
    have hmem : xStar + 1 ∈ K := by
      have : 0 ≤ xStar := hxStar.mem
      change 0 ≤ xStar + 1
      linarith
    have hvi := hxStar.inner_nonneg hmem
    have hpos : 0 < Real.exp (-xStar) := Real.exp_pos (-xStar)
    simp only [g, RCLike.inner_apply, conj_trivial, add_sub_cancel_left, one_mul] at hvi
    linarith
  have hno_sub : ¬ ∃ (φ : ℕ → ℕ) (xStar : ℝ), StrictMono φ ∧ Tendsto (seq ∘ φ) atTop (𝓝 xStar) := by
    rintro ⟨φ, xStar, hφ, hxφ⟩
    exact hno_sol ⟨xStar, isVariationalInequalitySol_of_tendsto_subseq_armijoProjSeq hne hcomp hconv
      one_pos le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num [K]) hf_deriv
      hg_cont hbdd hφ hxφ⟩
  exact ⟨hf_conv, hf_deriv, hg_cont, hbdd, hno_sol, hno_sub⟩

end Witnesses

end Optimization
