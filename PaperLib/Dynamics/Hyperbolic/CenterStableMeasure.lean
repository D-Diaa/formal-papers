/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Analysis.ODE.LyapunovPerron.Basic

import PaperLib.Dynamics.Hyperbolic.FlowLinearization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Module.Complexification
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Center-Stable Measure Zero near Equilibria with an Unstable Eigenvalue

This module establishes the measure-theoretic center-stable theorem for `C¹` autonomous ODEs on
finite-dimensional real normed spaces equipped with any additive Haar measure: the set of initial
conditions whose forward trajectories converge to an equilibrium whose linearization has at least
one eigenvalue with strictly positive real part has measure zero, under standard Lean axioms.

1. **Weighted Lyapunov–Perron operator (`σ ≥ 0`)**:
   `PaperLib.Dynamics.weightedForcing σ R γ s = exp (-σ s⁺) • R (exp (σ s⁺) • γ s⁺)` cancels
   exponential weights in `‖weightedForcing σ R γ s - weightedForcing σ R η s‖ ≤ δ * dist γ η`.
   Under a continuous exponential dichotomy `(B, P)` with `2 * K * δ < α`,
   `PaperLib.Dynamics.weightedLyapunovPerronMap` contracts on `ℝ≥0 →ᵇ E`; its fixed point
   `PaperLib.Dynamics.weightedLyapunovPerronSolution` is Lipschitz in `ξ` and captures every
   forward-bounded solution (`PaperLib.Dynamics.eqOn_weightedLyapunovPerronSolution`).

2. **Local center-stable measure zero**:
   For `C¹` `v` at `p` (`v p = 0`) with an eigenvalue `z₀` of `Re z₀ > 0`, shifting by
   `σ ∈ (0, z₀.re)` outside eigenvalue real parts makes `B = A - σ • id` hyperbolic with
   `LinearMap.range P ≠ ⊤`. Rescaling locally confined trajectories by `exp (-σ t)` embeds them
   into the Lipschitz image of `LinearMap.range P`
   (`PaperLib.Dynamics.measure_eq_zero_of_unstable_eigenvalue_stays_in_ball`).

3. **Backward-flow preservation of Haar-null sets**:
   A compact exhaustion `Kₘ ⊆ Nₘ ⊆ U` and Lipschitz cutoffs `vₘ` matching `v` on `Kₘ` recover
   curve segments ending in a null set via the backward flow of `-vₘ`
   (`PaperLib.Dynamics.measure_eq_zero_preimage_backwardFlow_on_open`).

4. **Main theorem**:
   Countable Lindelöf covering and integer time shifts give
   `PaperLib.Dynamics.measure_eq_zero_convergent_to_unstable_equilibria`.

5. **Planar witnesses**:
   Planar unstable-center `(x, y) ↦ (x, 0)` (eigenvalues `1, 0`) has convergent-to-zero set of
   measure zero (`PaperLib.Dynamics.measure_eq_zero_convergent_unstable_center_planar`), while the
   pure sink `(x, y) ↦ (-x, -y)` has nonzero measure
   (`PaperLib.Dynamics.measure_ne_zero_convergent_sink_planar`), showing sharpness of `0 < z.re`.

## Main definitions

- `PaperLib.Dynamics.weightedForcing`: exponentially weighted nonlinear forcing along `s⁺`.
- `PaperLib.Dynamics.weightedLyapunovPerronIntegral`: weighted Lyapunov–Perron integral operator.
- `PaperLib.Dynamics.weightedLyapunovPerronMap`: weighted Lyapunov–Perron contraction on
  `ℝ≥0 →ᵇ E`.
- `PaperLib.Dynamics.weightedLyapunovPerronSolution`: unique fixed point of
  `weightedLyapunovPerronMap` when `2 * K * δ < α`.

## Main results

- `PaperLib.Dynamics.continuous_weightedForcing`, `PaperLib.Dynamics.norm_weightedForcing_le`,
  `PaperLib.Dynamics.norm_weightedForcing_sub_le`: regularity, uniform bound, and weight
  cancellation for `weightedForcing`.
- `PaperLib.Dynamics.contractingWith_weightedLyapunovPerronMap`,
  `PaperLib.Dynamics.lipschitzWith_weightedLyapunovPerronSolution`,
  `PaperLib.Dynamics.isIntegralCurveOn_weightedLyapunovPerronSolution`,
  `PaperLib.Dynamics.eqOn_weightedLyapunovPerronSolution`: contraction, Lipschitz dependence,
  forward ODE solution, and converse uniqueness for bounded solutions.
- `PaperLib.Dynamics.measure_eq_zero_of_unstable_eigenvalue_stays_in_ball`: local center-stable
  Haar-nullity near an equilibrium with an unstable eigenvalue.
- `PaperLib.Dynamics.measure_eq_zero_preimage_backwardFlow_on_open`: backward-flow preservation of
  Haar-null sets on open domains.
- `PaperLib.Dynamics.measure_eq_zero_convergent_to_unstable_equilibria`: global center-stable
  measure-zero theorem for trajectories converging to equilibria with an unstable eigenvalue.
- `PaperLib.Dynamics.measure_eq_zero_convergent_unstable_center_planar`,
  `PaperLib.Dynamics.measure_ne_zero_convergent_sink_planar`: non-hyperbolic unstable-center and
  pure-sink sharpness theorems on `ℝ × ℝ`.

## References

- A. Kelley, *The stable, center-stable, center, center-unstable, unstable manifolds*, J.
  Differential Equations **3** (1967), 546–570, `doi:10.1016/0022-0396(67)90016-2`.
- T. Gallay, *A center-stable manifold theorem for differential equations in Banach spaces*,
  Comm. Math. Phys. **152** (1993), 249–268, `doi:10.1007/bf02098299`.
- M. Shub, *Global Stability of Dynamical Systems*, Springer-Verlag, New York, 1987,
  `doi:10.1007/978-1-4757-1947-5`, `ISBN 978-0-387-96395-2`.
- L. Perko, *Differential Equations and Dynamical Systems*, 3rd ed., Texts in Applied Mathematics
  **7**, Springer-Verlag, New York, 2001, `doi:10.1007/978-1-4613-0003-8`,
  `ISBN 978-0-387-95116-4`.
- J. Guckenheimer and P. Holmes, *Nonlinear Oscillations, Dynamical Systems, and Bifurcations of
  Vector Fields*, Applied Mathematical Sciences **42**, Springer-Verlag, New York, 1983,
  `doi:10.1007/978-1-4612-1140-2`, `ISBN 0-387-90819-6`.

## Tags

center-stable manifold, Lyapunov-Perron, exponential dichotomy, Haar measure, unstable equilibrium
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric NormedSpace Set Topology
open scoped BoundedContinuousFunction ContDiff NNReal Polynomial TensorProduct

namespace PaperLib.Dynamics

/-! ### Section 1: Weighted Lyapunov–Perron Contraction Operator -/

section WeightedLyapunovPerron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exponentially weighted nonlinear forcing evaluated along `s.toNNReal`:
`exp (-σ s⁺) • R (exp (σ s⁺) • γ s⁺)`. -/
@[expose] def weightedForcing (σ : ℝ) (R : E →ᵇ E) (γ : ℝ≥0 →ᵇ E) (s : ℝ) : E :=
  Real.exp (-σ * (s.toNNReal : ℝ)) • R (Real.exp (σ * (s.toNNReal : ℝ)) • γ s.toNNReal)

/-- Definitional unfolding of `PaperLib.Dynamics.weightedForcing`. -/
theorem weightedForcing_def (σ : ℝ) (R : E →ᵇ E) (γ : ℝ≥0 →ᵇ E) :
    weightedForcing σ R γ = fun s : ℝ ↦
      Real.exp (-σ * (s.toNNReal : ℝ)) • R (Real.exp (σ * (s.toNNReal : ℝ)) • γ s.toNNReal) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.weightedForcing`. -/
@[grind =]
theorem weightedForcing_apply (σ : ℝ) (R : E →ᵇ E) (γ : ℝ≥0 →ᵇ E) (s : ℝ) :
    weightedForcing σ R γ s =
      Real.exp (-σ * (s.toNNReal : ℝ)) • R (Real.exp (σ * (s.toNNReal : ℝ)) • γ s.toNNReal) :=
  rfl

/-- `weightedForcing σ R γ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_weightedForcing (σ : ℝ) (R : E →ᵇ E) (γ : ℝ≥0 →ᵇ E) :
    Continuous (weightedForcing σ R γ) := by
  have hnn : Continuous fun s : ℝ ↦ (s.toNNReal : ℝ) :=
    NNReal.continuous_coe.comp continuous_real_toNNReal
  have h1 : Continuous fun s : ℝ ↦ Real.exp (-σ * (s.toNNReal : ℝ)) :=
    Real.continuous_exp.comp (continuous_const.mul hnn)
  have h2 : Continuous fun s : ℝ ↦ Real.exp (σ * (s.toNNReal : ℝ)) • γ s.toNNReal :=
    (Real.continuous_exp.comp (continuous_const.mul hnn)).smul
      (γ.continuous.comp continuous_real_toNNReal)
  exact h1.smul (R.continuous.comp h2)

/-- For `0 ≤ σ`, the weighted forcing is uniformly bounded by `‖R‖` on all of `ℝ`. -/
theorem norm_weightedForcing_le {σ : ℝ} (hσ : 0 ≤ σ) (R : E →ᵇ E) (γ : ℝ≥0 →ᵇ E) (s : ℝ) :
    ‖weightedForcing σ R γ s‖ ≤ ‖R‖ := by
  rw [weightedForcing_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-σ * (s.toNNReal : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (s.toNNReal).2)
  exact (mul_le_mul hexp (R.norm_coe_le_norm _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The exponential weights cancel in the difference of two `weightedForcing` evaluations:
if `R` is `δ`-Lipschitz, then `‖weightedForcing σ R γ s - weightedForcing σ R η s‖ ≤ δ * dist γ η`
for every `s : ℝ`. -/
theorem norm_weightedForcing_sub_le (σ : ℝ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (γ η : ℝ≥0 →ᵇ E) (s : ℝ) :
    ‖weightedForcing σ R γ s - weightedForcing σ R η s‖ ≤ (δ : ℝ) * dist γ η := by
  set t : ℝ := (s.toNNReal : ℝ)
  have hdist : dist (Real.exp (σ * t) • γ s.toNNReal) (Real.exp (σ * t) • η s.toNNReal) =
      Real.exp (σ * t) * dist (γ s.toNNReal) (η s.toNNReal) := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hRdiff :
      dist (R (Real.exp (σ * t) • γ s.toNNReal)) (R (Real.exp (σ * t) • η s.toNNReal)) ≤
        (δ : ℝ) * (Real.exp (σ * t) * dist γ η) :=
    (hR.dist_le_mul _ _).trans <| by
      rw [hdist]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist _)
          (Real.exp_pos _).le) δ.2
  rw [weightedForcing_apply, weightedForcing_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hRdiff (Real.exp_pos _).le).trans_eq ?_
  calc
    Real.exp (-σ * t) * ((δ : ℝ) * (Real.exp (σ * t) * dist γ η))
        = (Real.exp (-σ * t) * Real.exp (σ * t)) * ((δ : ℝ) * dist γ η) := by ring
    _ = (δ : ℝ) * dist γ η := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]

/-- The weighted Lyapunov–Perron integral operator associated with linear operator `B`,
projection `P`, shift `σ`, and bounded forcing `R`. -/
@[expose] def weightedLyapunovPerronIntegral (B P : E →L[ℝ] E) (σ : ℝ) (R : E →ᵇ E)
    (γ : ℝ≥0 →ᵇ E) (t : ℝ) : E :=
  B.lyapunovPerronIntegral P (weightedForcing σ R γ) t

/-- Definitional unfolding of `PaperLib.Dynamics.weightedLyapunovPerronIntegral`. -/
theorem weightedLyapunovPerronIntegral_def (B P : E →L[ℝ] E) (σ : ℝ) (R : E →ᵇ E)
    (γ : ℝ≥0 →ᵇ E) :
    weightedLyapunovPerronIntegral B P σ R γ =
      fun t : ℝ ↦ B.lyapunovPerronIntegral P (weightedForcing σ R γ) t :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.weightedLyapunovPerronIntegral`. -/
@[grind =]
theorem weightedLyapunovPerronIntegral_apply (B P : E →L[ℝ] E) (σ : ℝ) (R : E →ᵇ E)
    (γ : ℝ≥0 →ᵇ E) (t : ℝ) :
    weightedLyapunovPerronIntegral B P σ R γ t =
      B.lyapunovPerronIntegral P (weightedForcing σ R γ) t :=
  rfl

private lemma norm_exp_proj_le {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    {t : ℝ} (ht : 0 ≤ t) (v : E) :
    ‖exp (t • B) (P v)‖ ≤ (K : ℝ) * ‖v‖ := by
  have hexp : Real.exp (-α * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr α.2) ht)
  calc
    ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖ := hs t ht v
    _ ≤ K * 1 * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp K.2) (norm_nonneg v)
    _ = K * ‖v‖ := by ring

variable [CompleteSpace E]

/-- The **weighted Lyapunov–Perron operator** acting on `ℝ≥0 →ᵇ E` with parameter `ξ : E`:
`γ ↦ (t ↦ exp (t • B) (P ξ) + weightedLyapunovPerronIntegral B P σ R γ t)`. -/
@[expose] def weightedLyapunovPerronMap (B P : E →L[ℝ] E) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) (R : E →ᵇ E) (ξ : E) (γ : ℝ≥0 →ᵇ E) : ℝ≥0 →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ≥0 ↦ exp ((t : ℝ) • B) (P ξ) + weightedLyapunovPerronIntegral B P σ R γ t)
    ((((differentiable_exp_smul_const ℝ B).continuous.comp NNReal.continuous_coe).clm_apply
      continuous_const).add
      ((B.continuous_lyapunovPerronIntegral hu hα (continuous_weightedForcing σ R γ)
        (norm_weightedForcing_le hσ R γ)).comp NNReal.continuous_coe))
    (K * ‖ξ‖ + 2 * K * ‖R‖ / α) fun t ↦ (norm_add_le _ _).trans <| add_le_add
      (by
        have hexp : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr α.2) t.2)
        calc
          ‖exp ((t : ℝ) • B) (P ξ)‖ ≤ K * Real.exp (-α * t) * ‖ξ‖ := hs t t.2 ξ
          _ ≤ K * 1 * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp K.2) (norm_nonneg ξ)
          _ = K * ‖ξ‖ := by ring)
      (B.norm_lyapunovPerronIntegral_le hs hu hα (norm_weightedForcing_le hσ R γ) t.2)

/-- Definitional unfolding of `PaperLib.Dynamics.weightedLyapunovPerronMap`. -/
theorem weightedLyapunovPerronMap_def (B P : E →L[ℝ] E) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) (R : E →ᵇ E) (ξ : E) (γ : ℝ≥0 →ᵇ E) :
    (weightedLyapunovPerronMap B P hs hu hα hσ R ξ γ : ℝ≥0 → E) =
      fun t : ℝ≥0 ↦ exp ((t : ℝ) • B) (P ξ) + weightedLyapunovPerronIntegral B P σ R γ t :=
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.weightedLyapunovPerronMap`. -/
@[grind =]
theorem weightedLyapunovPerronMap_apply (B P : E →L[ℝ] E) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) (R : E →ᵇ E) (ξ : E) (γ : ℝ≥0 →ᵇ E) (t : ℝ≥0) :
    weightedLyapunovPerronMap B P hs hu hα hσ R ξ γ t =
      exp ((t : ℝ) • B) (P ξ) + weightedLyapunovPerronIntegral B P σ R γ t :=
  rfl

/-- The weighted Lyapunov–Perron operator is `(2 * K * δ / α)`-Lipschitz in `γ`. -/
theorem dist_weightedLyapunovPerronMap_le {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (ξ : E) (γ η : ℝ≥0 →ᵇ E) :
    dist (weightedLyapunovPerronMap B P hs hu hα hσ R ξ γ)
        (weightedLyapunovPerronMap B P hs hu hα hσ R ξ η) ≤
      2 * K * δ / α * dist γ η := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_
  rw [weightedLyapunovPerronMap_apply, weightedLyapunovPerronMap_apply, dist_eq_norm,
    add_sub_add_left_eq_sub, weightedLyapunovPerronIntegral_apply,
    weightedLyapunovPerronIntegral_apply,
    B.lyapunovPerronIntegral_sub hu hα (continuous_weightedForcing σ R γ)
      (norm_weightedForcing_le hσ R γ) (continuous_weightedForcing σ R η)
      (norm_weightedForcing_le hσ R η)]
  have hdiff : ∀ s : ℝ,
      ‖(weightedForcing σ R γ - weightedForcing σ R η) s‖ ≤ (δ : ℝ) * dist γ η := fun s ↦ by
    simpa only [Pi.sub_apply] using norm_weightedForcing_sub_le σ hR γ η s
  calc
    ‖B.lyapunovPerronIntegral P (weightedForcing σ R γ - weightedForcing σ R η) t‖
        ≤ 2 * K * ((δ : ℝ) * dist γ η) / α :=
        B.norm_lyapunovPerronIntegral_le hs hu hα hdiff t.2
    _ = 2 * K * δ / α * dist γ η := by ring

/-- When `2 * K * δ < α`, the weighted Lyapunov–Perron operator is a contraction. -/
theorem contractingWith_weightedLyapunovPerronMap {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (ξ : E) :
    ContractingWith (2 * K * δ / α) (weightedLyapunovPerronMap B P hs hu hα hσ R ξ) :=
  ⟨(div_lt_one hα).mpr hsmall, LipschitzWith.of_dist_le_mul fun γ η ↦ by
    simpa using dist_weightedLyapunovPerronMap_le hs hu hα hσ hR ξ γ η⟩

/-- Dependence of the weighted Lyapunov–Perron operator on the input parameter `ξ`. -/
theorem dist_weightedLyapunovPerronMap_weightedLyapunovPerronMap_le {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) (R : E →ᵇ E) (ξ ζ : E) (γ : ℝ≥0 →ᵇ E) :
    dist (weightedLyapunovPerronMap B P hs hu hα hσ R ξ γ)
        (weightedLyapunovPerronMap B P hs hu hα hσ R ζ γ) ≤
      K * dist ξ ζ := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_
  rw [weightedLyapunovPerronMap_apply, weightedLyapunovPerronMap_apply, dist_eq_norm,
    add_sub_add_right_eq_sub, ← map_sub, ← map_sub, dist_eq_norm]
  exact norm_exp_proj_le hs t.2 (ξ - ζ)

/-- The **weighted Lyapunov–Perron solution**: unique fixed point of
`weightedLyapunovPerronMap` when `2 * K * δ < α`. -/
def weightedLyapunovPerronSolution (B P : E →L[ℝ] E) {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) (R : E →ᵇ E) {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (ξ : E) : ℝ≥0 →ᵇ E :=
  ContractingWith.fixedPoint _
    (contractingWith_weightedLyapunovPerronMap hs hu hα hσ hR hsmall ξ)

/-- The weighted Lyapunov–Perron solution is a fixed point of `weightedLyapunovPerronMap`. -/
theorem isFixedPt_weightedLyapunovPerronSolution {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (ξ : E) :
    Function.IsFixedPt (weightedLyapunovPerronMap B P hs hu hα hσ R ξ)
      (weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ) :=
  ContractingWith.fixedPoint_isFixedPt _

/-- Integral-equation identity for `PaperLib.Dynamics.weightedLyapunovPerronSolution`. -/
theorem weightedLyapunovPerronSolution_apply {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (ξ : E) (t : ℝ≥0) :
    weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ t =
      exp ((t : ℝ) • B) (P ξ) +
        weightedLyapunovPerronIntegral B P σ R
          (weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ) t := by
  conv_lhs => rw [← isFixedPt_weightedLyapunovPerronSolution hs hu hα hσ hR hsmall ξ]
  exact weightedLyapunovPerronMap_apply B P hs hu hα hσ R ξ _ t

/-- Uniqueness of fixed points for the weighted Lyapunov–Perron integral equation. -/
theorem eq_weightedLyapunovPerronSolution {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) {ξ : E} {γ : ℝ≥0 →ᵇ E}
    (hγ : ∀ t : ℝ≥0, γ t =
      exp ((t : ℝ) • B) (P ξ) + weightedLyapunovPerronIntegral B P σ R γ t) :
    γ = weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ :=
  ContractingWith.fixedPoint_unique _ <| BoundedContinuousFunction.ext fun t ↦ (hγ t).symm

/-- `weightedLyapunovPerronSolution` is `(K / (1 - 2 * K * δ / α))`-Lipschitz in `ξ`. -/
theorem lipschitzWith_weightedLyapunovPerronSolution {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) :
    LipschitzWith (K / (1 - 2 * K * δ / α))
      (weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall) := by
  have hlt : 2 * K * δ / α < 1 := (div_lt_one hα).mpr hsmall
  refine LipschitzWith.of_dist_le_mul fun ξ ζ ↦ ?_
  have h := ContractingWith.dist_fixedPoint_fixedPoint_of_dist_le'
    (contractingWith_weightedLyapunovPerronMap hs hu hα hσ hR hsmall ξ) _
    (isFixedPt_weightedLyapunovPerronSolution hs hu hα hσ hR hsmall ξ)
    (isFixedPt_weightedLyapunovPerronSolution hs hu hα hσ hR hsmall ζ)
    (dist_weightedLyapunovPerronMap_weightedLyapunovPerronMap_le hs hu hα hσ R ξ ζ)
  rw [NNReal.coe_div, NNReal.coe_sub hlt.le, NNReal.coe_one]
  calc
    dist (weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ)
        (weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ζ)
        ≤ K * dist ξ ζ / (1 - ((2 * K * δ / α : ℝ≥0) : ℝ)) := h
    _ = _ := by ring

/-- When `P` is idempotent, `weightedLyapunovPerronSolution` depends only on `P ξ`. -/
@[simp]
theorem weightedLyapunovPerronSolution_map {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (hP : IsIdempotentElem P) (ξ : E) :
    weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall (P ξ) =
      weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ := by
  refine (eq_weightedLyapunovPerronSolution hs hu hα hσ hR hsmall fun t ↦ ?_).symm
  rw [← mul_apply_eq_comp P, hP.eq,
    weightedLyapunovPerronSolution_apply]

/-- The weighted Lyapunov–Perron solution solves
`y'(t) = B(y t) + exp (-σ t) • R (exp (σ t) • y t)` on `[0, ∞)`. -/
theorem isIntegralCurveOn_weightedLyapunovPerronSolution {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (ξ : E) :
    IsIntegralCurveOn
      (fun t ↦ weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ t.toNNReal)
      (fun t y ↦ B y + Real.exp (-σ * t) • R (Real.exp (σ * t) • y)) (Ici 0) := by
  set γ := weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall ξ
  intro t ht
  have hφ := ((hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t (P ξ))).add
    (B.hasDerivAt_lyapunovPerronIntegral hu hα (continuous_weightedForcing σ R γ)
      (norm_weightedForcing_le hσ R γ) t)
  have heq : ∀ u ∈ Ici (0 : ℝ), γ u.toNNReal =
      exp (u • B) (P ξ) + B.lyapunovPerronIntegral P (weightedForcing σ R γ) u := fun u hu' ↦ by
    rw [weightedLyapunovPerronSolution_apply hs hu hα hσ hR hsmall,
      weightedLyapunovPerronIntegral_apply, Real.coe_toNNReal u hu']
  refine (hφ.hasDerivWithinAt.congr heq (heq t ht)).congr_deriv ?_
  have hg_eq : weightedForcing σ R γ t =
      Real.exp (-σ * t) • R (Real.exp (σ * t) • γ t.toNNReal) := by
    simp only [weightedForcing_apply, Real.coe_toNNReal t ht]
  dsimp only
  rw [hg_eq, heq t ht, mul_apply_eq_comp, map_zero, add_zero, map_add]
  abel

/-- **Converse of the weighted Lyapunov–Perron construction**: when `P` is idempotent and commutes
with `B`, every forward-bounded solution `y` of
`y'(t) = B(y t) + exp (-σ t) • R (exp (σ t) • y t)` on `[0, ∞)` agrees on `[0, ∞)` with
`t ↦ weightedLyapunovPerronSolution ... (y 0) t.toNNReal`. -/
theorem eqOn_weightedLyapunovPerronSolution {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E, ‖exp (t • B) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    (hα : 0 < α) {σ : ℝ} (hσ : 0 ≤ σ) {R : E →ᵇ E} {δ : ℝ≥0} (hR : LipschitzWith δ R)
    (hsmall : 2 * K * δ < α) (hP : IsIdempotentElem P) (hBP : Commute B P)
    {y : ℝ → E}
    (hy : IsIntegralCurveOn y
      (fun t z ↦ B z + Real.exp (-σ * t) • R (Real.exp (σ * t) • z)) (Ici 0))
    {C : ℝ} (hC : ∀ t ∈ Ici (0 : ℝ), ‖y t‖ ≤ C) :
    EqOn y (fun t ↦ weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall (y 0) t.toNNReal)
      (Ici 0) := by
  have hy_cont : ContinuousOn y (Ici 0) := hy.continuousOn
  let γ : ℝ≥0 →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ≥0 ↦ y t)
    (hy_cont.comp_continuous NNReal.continuous_coe fun t ↦ t.2) C fun t ↦ hC t t.2
  have hγ : ∀ t : ℝ, 0 ≤ t → γ t.toNNReal = y t := fun t ht ↦ by
    simp [γ, Real.coe_toNNReal t ht]
  set g : ℝ → E := weightedForcing σ R γ
  set w : ℝ → E := fun t ↦ exp (t • B) (P (y 0)) + B.lyapunovPerronIntegral P g t
  have hw : ∀ t : ℝ, HasDerivAt w (B (w t) + g t) t := fun t ↦ by
    refine (((hasDerivAt_exp_smul_const' B t).clm_apply (hasDerivAt_const t (P (y 0)))).add
      (B.hasDerivAt_lyapunovPerronIntegral hu hα (continuous_weightedForcing σ R γ)
        (norm_weightedForcing_le hσ R γ) t)).congr_deriv ?_
    rw [mul_apply_eq_comp, map_zero, add_zero, map_add]
    abel
  set z : ℝ → E := fun t ↦ y t - w t
  have hz : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (B (z t)) (Ici t) t := fun t ht ↦ by
    refine ((hy t ht).mono (Ici_subset_Ici.mpr ht)).sub (hw t).hasDerivWithinAt |>.congr_deriv ?_
    have hg_eq : g t = Real.exp (-σ * t) • R (Real.exp (σ * t) • y t) := by
      simp only [g, weightedForcing_apply, Real.coe_toNNReal t ht, hγ t ht]
    simp only [z, hg_eq, map_sub]
    abel
  have hz_exp : ∀ t : ℝ, 0 ≤ t → z t = exp (t • B) (z 0) := fun t ht ↦
    ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
      (hy_cont.sub (continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt).continuousOn)
      hz ht
  have hz0 : z 0 = 0 := by
    refine ContinuousLinearMap.eq_zero_of_norm_exp_smul_apply_le hu hα hBP ?_
      (C := C + (K * ‖y 0‖ + 2 * K * ‖R‖ / α)) fun t ht ↦ ?_
    · have hint := B.apply_lyapunovPerronIntegral_zero (g := g) hP hBP
      simp only [z, w, zero_smul, exp_zero, one_apply_eq_self, map_sub,
        map_add, hint, add_zero]
      rw [← mul_apply_eq_comp P, hP.eq, sub_self]
    · rw [← hz_exp t ht]
      exact (norm_sub_le _ _).trans (add_le_add (hC t ht) ((norm_add_le _ _).trans
        (add_le_add (norm_exp_proj_le hs ht (y 0))
          (B.norm_lyapunovPerronIntegral_le hs hu hα (norm_weightedForcing_le hσ R γ) ht))))
  have hsol : γ = weightedLyapunovPerronSolution B P hs hu hα hσ R hR hsmall (y 0) := by
    refine eq_weightedLyapunovPerronSolution hs hu hα hσ hR hsmall fun t ↦ ?_
    have h := hz_exp t t.2
    rw [hz0, map_zero] at h
    have hγt : γ t = y t := by simpa using hγ t t.2
    exact hγt.trans (sub_eq_zero.mp h)
  intro t ht
  rw [← hsol]
  exact (hγ t ht).symm

end WeightedLyapunovPerron

/-! ### Section 2: Measure Zero near Equilibria with an Unstable Eigenvalue -/

section LocalNull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `B : E →L[ℝ] E` has a complex charpoly root `μ` with `0 < μ.re` and `P` is an idempotent
such that `exp (t • B)` contracts `range P` forward at rate `α > 0`, then `range P ≠ ⊤`. -/
private theorem range_proj_ne_top_of_unstable_eigenvalue {B P : E →L[ℝ] E} {K α : ℝ≥0}
    (hP : IsIdempotentElem P) (hK : 0 < K) (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E, ‖exp (t • B) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    {μ : ℂ} (hμ_root : Polynomial.aeval μ (B : E →ₗ[ℝ] E).charpoly = 0) (hμ_re : 0 < μ.re) :
    LinearMap.range (P : E →ₗ[ℝ] E) ≠ ⊤ := by
  intro htop
  have hP_id : ∀ v : E, P v = v := fun v ↦ by
    have hv : v ∈ LinearMap.range (P : E →ₗ[ℝ] E) := htop ▸ Submodule.mem_top
    obtain ⟨u, rfl⟩ := hv
    change P (P u) = P u
    rw [← mul_apply_eq_comp P, hP.eq]
  have hexp_le : ∀ t : ℝ, 0 ≤ t → ‖exp (t • B)‖ ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) :=
    fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa only [hP_id v] using hs t ht v
  let B_ℂ : Module.End ℂ (ℂ ⊗[ℝ] E) := (B : E →ₗ[ℝ] E).baseChange ℂ
  have hroot_C : B_ℂ.charpoly.IsRoot μ := by
    rw [Polynomial.IsRoot, LinearMap.charpoly_baseChange, Polynomial.eval_map_algebraMap]
    exact hμ_root
  have heig : B_ℂ.HasEigenvalue μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly B_ℂ μ).mpr hroot_C
  obtain ⟨u, hu_mem, hu_ne⟩ := heig.exists_hasEigenvector
  let e := TauCeti.tensorEquivComplexification E
  let w : TauCeti.Complexification E := e u
  have hw_ne : w ≠ 0 := fun hw0 ↦ hu_ne (e.injective (hw0.trans e.map_zero.symm))
  have hw_eig : B.complexify w = μ • w := by
    change B.complexify (e u) = μ • e u
    rw [← TauCeti.tensorEquivComplexification_baseChange B u, ← e.map_smul]
    exact congrArg e (Module.End.HasEigenvector.apply_eq_smul ⟨hu_mem, hu_ne⟩)
  have hw_pow : ∀ n : ℕ, (B.complexify ^ n) w = μ ^ n • w := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hw_eig, smul_smul, ← pow_succ]
  have hbound : ∀ t : ℝ, 0 ≤ t → Real.exp (t * μ.re) ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) := by
    intro t ht
    let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
    let +nondep : NormedAlgebra ℚ (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) :=
      .restrictScalars ℚ ℂ _
    have hexp_cplx : (exp (t • B)).complexify = exp ((t : ℂ) • B.complexify) := by
      rw [← ContinuousLinearMap.complexifyAlgHom_apply,
        NormedSpace.map_exp (ContinuousLinearMap.complexifyAlgHom E)
          ContinuousLinearMap.continuous_complexifyAlgHom,
        ContinuousLinearMap.complexifyAlgHom_apply]
      congr 1
      ext z <;> simp
    have hs1 := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • B.complexify)).mapL
      (ContinuousLinearMap.apply ℂ (TauCeti.Complexification E) w)
    have hs2 := (exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) * μ)).smul_const w
    have hterm : (fun n : ℕ ↦ (ContinuousLinearMap.apply ℂ _ w)
        ((n.factorial : ℂ)⁻¹ • ((t : ℂ) • B.complexify) ^ n)) =
        fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * μ) ^ n) • w := funext fun n ↦ by
      simp only [ContinuousLinearMap.apply_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_pow, hw_pow n, smul_smul, mul_pow, mul_assoc]
    rw [hterm] at hs1
    have hs2' : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ * ((t : ℂ) * μ) ^ n) • w)
        (Complex.exp ((t : ℂ) * μ) • w) := by
      simpa only [← Complex.exp_eq_exp_ℂ, smul_eq_mul, smul_smul] using hs2
    have hev : (exp (t • B)).complexify w = Complex.exp ((t : ℂ) * μ) • w := by
      rw [hexp_cplx]
      exact hs1.unique hs2'
    have hnorm_eq : ‖(exp (t • B)).complexify w‖ = Real.exp (t * μ.re) * ‖w‖ := by
      rw [hev, norm_smul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    have hnorm_le : ‖(exp (t • B)).complexify w‖ ≤
        ((K : ℝ) * Real.exp (-(α : ℝ) * t)) * ‖w‖ := by
      calc
        ‖(exp (t • B)).complexify w‖ ≤ ‖(exp (t • B)).complexify‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖exp (t • B)‖ * ‖w‖ := by rw [ContinuousLinearMap.norm_complexify]
        _ ≤ ((K : ℝ) * Real.exp (-(α : ℝ) * t)) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (hexp_le t ht) (norm_nonneg w)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    exact le_of_mul_le_mul_right (hnorm_eq ▸ hnorm_le) hw_pos
  have h1_le : ∀ t : ℝ, 0 ≤ t → (1 : ℝ) ≤ (K : ℝ) * Real.exp (-(α : ℝ) * t) := fun t ht ↦
    (Real.one_le_exp (mul_nonneg ht hμ_re.le)).trans (hbound t ht)
  have hlim : Tendsto (fun t : ℝ ↦ (K : ℝ) * Real.exp (-(α : ℝ) * t)) atTop (𝓝 0) := by
    have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
    simpa only [Function.comp_def, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hα')).const_mul (K : ℝ)
  have h1_le_0 : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ h1_le t ht)
  linarith

/-- **Local center-stable measure zero**: if `v` is `C¹` at an equilibrium `p` (`v p = 0`) whose
linearization `fderiv ℝ v p` has a complex eigenvalue with strictly positive real part, then there
exists `r > 0` such that the set of initial values whose forward `v`-trajectories stay in
`closedBall p r` has Haar measure zero. -/
theorem measure_eq_zero_of_unstable_eigenvalue_stays_in_ball
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : E → E} {p : E} (hv0 : v p = 0) (hv : ContDiffAt ℝ 1 v p)
    (hz : ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ v p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
      0 < z.re) :
    ∃ r > 0, ∀ S : Set E,
      (∀ x ∈ S, ∃ γ : ℝ → E, γ 0 = x ∧
        ∀ t ∈ Ici (0 : ℝ), γ t ∈ closedBall p r ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t) →
      μ S = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z₀, hz₀_root, hz₀_re⟩ := hz
  -- Step 1: Choose a spectral shift `σ ∈ (0, Re z₀)` avoiding all eigenvalue real parts of `A`.
  set A : E →L[ℝ] E := fderiv ℝ v p
  let q : ℂ[X] := ((A : E →ₗ[ℝ] E).charpoly).map (algebraMap ℝ ℂ)
  let S_re : Finset ℝ := q.roots.toFinset.image Complex.re
  obtain ⟨σ, hσ_mem, hσ_notMem⟩ := (Set.Ioo_infinite hz₀_re).exists_notMem_finset S_re
  have hσ_pos : 0 < σ := hσ_mem.1
  have hσ_lt : σ < z₀.re := hσ_mem.2
  -- Step 2: Obtain a continuous exponential dichotomy for `B = A - σ I` with `range P ≠ ⊤`.
  let B : E →L[ℝ] E := A - σ • ContinuousLinearMap.id ℝ E
  have hB_char : ((B : E →ₗ[ℝ] E).charpoly) =
      ((A : E →ₗ[ℝ] E).charpoly).comp (Polynomial.X + Polynomial.C σ) := by
    have hBl : (B : E →ₗ[ℝ] E) = (A : E →ₗ[ℝ] E) - σ • (1 : E →ₗ[ℝ] E) := rfl
    rw [hBl, LinearMap.charpoly_sub_smul]
  have hB_root_eq : ∀ z : ℂ,
      Polynomial.aeval z (B : E →ₗ[ℝ] E).charpoly =
        Polynomial.aeval (z + (σ : ℂ)) (A : E →ₗ[ℝ] E).charpoly := fun z ↦ by
    rw [hB_char, Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C]
    rfl
  have hB_hyp : ∀ z : ℂ, Polynomial.aeval z (B : E →ₗ[ℝ] E).charpoly = 0 → z.re ≠ 0 :=
    fun z hz hre ↦ by
      have hrootA : q.IsRoot (z + (σ : ℂ)) := by
        rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, ← hB_root_eq]
        exact hz
      have hq_ne : q ≠ 0 := ((LinearMap.charpoly_monic _).map (algebraMap ℝ ℂ)).ne_zero
      have hmem_roots : z + (σ : ℂ) ∈ q.roots := (Polynomial.mem_roots hq_ne).mpr hrootA
      have hmem_S : (z + (σ : ℂ)).re ∈ S_re :=
        Finset.mem_image_of_mem Complex.re (Multiset.mem_toFinset.mpr hmem_roots)
      rw [Complex.add_re, hre, Complex.ofReal_re, zero_add] at hmem_S
      exact hσ_notMem hmem_S
  obtain ⟨P, hP, hBP, K₀, α₀, hK₀, hα₀, hs, hu⟩ :=
    B.exists_projection_exponential_bounds_of_charpoly hB_hyp
  have hμ_root : Polynomial.aeval (z₀ - (σ : ℂ)) (B : E →ₗ[ℝ] E).charpoly = 0 := by
    rw [hB_root_eq, sub_add_cancel]
    exact hz₀_root
  have hrange_ne : LinearMap.range (P : E →ₗ[ℝ] E) ≠ ⊤ :=
    range_proj_ne_top_of_unstable_eigenvalue hP hK₀ hα₀ hs hμ_root
      (by simpa using sub_pos.mpr hσ_lt)
  -- Step 3: Build a `δ`-Lipschitz cutoff perturbation `R` around `p` with `2 * K₀ * δ < α₀`.
  let δ : ℝ := (α₀ : ℝ) / (4 * (K₀ : ℝ))
  have hα0' : (0 : ℝ) < α₀ := NNReal.coe_pos.mpr hα₀
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨r, R, hr_pos, _, hR_lip, _, hR_eq⟩ :=
    _root_.Dynamics.exists_contDiff_cutoff_perturbation hv0 hv hδ_pos
  have hsmall : 2 * K₀ * Real.toNNReal δ < α₀ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal δ hδ_pos.le]
    dsimp only [δ]; field_simp; linarith
  -- Step 4: Embed trajectories staying in `closedBall p r` into the Lipschitz image of `range P`.
  refine ⟨r, hr_pos, fun S hS ↦ ?_⟩
  let Φ : E → E := fun ξ ↦
    p + weightedLyapunovPerronSolution B P hs hu hα₀ hσ_pos.le R hR_lip hsmall ξ 0
  have hΦ_lip : LipschitzWith (K₀ / (1 - 2 * K₀ * Real.toNNReal δ / α₀)) Φ := by
    refine LipschitzWith.of_dist_le_mul fun ξ ζ ↦ ?_
    change dist (p + weightedLyapunovPerronSolution B P hs hu hα₀ hσ_pos.le R hR_lip hsmall ξ 0)
        (p + weightedLyapunovPerronSolution B P hs hu hα₀ hσ_pos.le R hR_lip hsmall ζ 0) ≤ _
    rw [dist_add_left]
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans
      ((lipschitzWith_weightedLyapunovPerronSolution
        hs hu hα₀ hσ_pos.le hR_lip hsmall).dist_le_mul ξ ζ)
  have hS_sub : S ⊆ Φ '' (LinearMap.range (P : E →ₗ[ℝ] E) : Set E) := fun x hx ↦ by
    obtain ⟨γ, hγ0, hγ⟩ := hS x hx
    let y : ℝ → E := fun t ↦ Real.exp (-σ * t) • (γ t - p)
    have hy_bd : ∀ t ∈ Ici (0 : ℝ), ‖y t‖ ≤ r := fun t ht ↦ by
      rw [mem_Ici] at ht
      have hball : ‖γ t - p‖ ≤ r := by
        simpa only [mem_closedBall, dist_eq_norm] using (hγ t ht).1
      have hexp1 : Real.exp (-σ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ_pos.le) ht)
      rw [show ‖y t‖ = Real.exp (-σ * t) * ‖γ t - p‖ by
        simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]]
      exact (mul_le_mul hexp1 hball (norm_nonneg _) zero_le_one).trans_eq (one_mul r)
    have hy_ode : IsIntegralCurveOn y
        (fun t z ↦ B z + Real.exp (-σ * t) • R (Real.exp (σ * t) • z)) (Ici 0) :=
      fun t ht ↦ by
        have hball0 : γ t - p ∈ closedBall (0 : E) r := by
          rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
          exact mem_closedBall.mp (hγ t ht).1
        have hv_eq : A (γ t - p) + R (γ t - p) = v (γ t) := by
          simpa only [add_sub_cancel] using hR_eq (γ t - p) hball0
        have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-σ * s))
            (-σ * Real.exp (-σ * t)) t := by
          simpa only [id_eq, mul_one, mul_comm] using ((hasDerivAt_id t).const_mul (-σ)).exp
        have hdiff_d : HasDerivWithinAt (fun s : ℝ ↦ γ s - p) (v (γ t)) (Ici 0) t :=
          ((hγ t ht).2).sub_const p
        refine (hexp_d.hasDerivWithinAt.smul hdiff_d).congr_deriv ?_
        have hrec : Real.exp (σ * t) • y t = γ t - p := by
          simp only [y, smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
            one_smul]
        dsimp only
        rw [hrec, ← hv_eq, smul_add, ← map_smul, show B (y t) = A (y t) - σ • y t from rfl,
          show (-σ * Real.exp (-σ * t)) • (γ t - p) = -(σ • y t) by
            simp only [y, smul_smul, neg_mul, neg_smul]]
        dsimp only [y]
        abel
    have hy_eq := eqOn_weightedLyapunovPerronSolution hs hu hα₀ hσ_pos.le hR_lip hsmall hP hBP
      hy_ode hy_bd (mem_Ici.mpr le_rfl)
    have hy0 : y 0 = x - p := by simp [y, hγ0]
    dsimp only at hy_eq
    rw [hy0, Real.toNNReal_zero, ← weightedLyapunovPerronSolution_map hs hu hα₀ hσ_pos.le hR_lip
      hsmall hP (x - p)] at hy_eq
    refine ⟨P (x - p), LinearMap.mem_range.mpr ⟨x - p, rfl⟩, ?_⟩
    change p + weightedLyapunovPerronSolution B P hs hu hα₀ hσ_pos.le R hR_lip hsmall
      (P (x - p)) 0 = x
    rw [← hy_eq, add_sub_cancel]
  have hsub_null : μ (LinearMap.range (P : E →ₗ[ℝ] E) : Set E) = 0 :=
    Measure.addHaar_submodule μ _ hrange_ne
  exact measure_mono_null hS_sub
    (hΦ_lip.lipschitzOnWith.addHaar_image_eq_zero μ μ le_rfl hsub_null)

end LocalNull

/-! ### Section 3: Backward-Flow Preimages Preserve Null Sets on Open Domains -/

section BackwardFlowNull

variable {E : Type*} [NormedAddCommGroup E]

/-- Every compact subset `C` of an open set `U ⊆ E` lies in `K m` for some `m : ℕ`, where
`K m = closedBall 0 m ∩ {x | ∀ y ∈ Uᶜ, 1 / (m + 1) ≤ dist x y}`. -/
private theorem exists_compact_exhaustion_subset {U C : Set E} (hU : IsOpen U) (hC : IsCompact C)
    (hCU : C ⊆ U) :
    ∃ m : ℕ, C ⊆ closedBall (0 : E) m ∩ {x | ∀ y ∈ Uᶜ, (1 : ℝ) / (m + 1) ≤ dist x y} := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  obtain ⟨m₁, hm₁⟩ := exists_nat_ge R
  have hball : ∀ m : ℕ, m₁ ≤ m → C ⊆ closedBall (0 : E) m := fun m hm ↦
    hR.trans (closedBall_subset_closedBall (hm₁.trans (Nat.cast_le.mpr hm)))
  have hcov_fn : ∀ x ∈ C, ∃ δ > 0, ball x (2 * δ) ⊆ U := fun x hx ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x (hCU hx)
    refine ⟨r / 2, half_pos hr, ?_⟩
    rwa [show 2 * (r / 2) = r by ring]
  choose δ hδ_pos hδ_sub using fun x : C ↦ hcov_fn x.1 x.2
  have hcov : C ⊆ ⋃ x : C, ball x.1 (δ x) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hδ_pos ⟨z, hz⟩)⟩
  obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun x : C ↦ ball x.1 (δ x))
    (fun _ ↦ isOpen_ball) hcov
  rcases t.eq_empty_or_nonempty with rfl | ht_ne
  · exact ⟨0, fun z hz ↦ False.elim (by simpa using ht_cov hz)⟩
  let ε : ℝ := t.inf' ht_ne δ
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hδ_pos x
  obtain ⟨m₂, hm₂⟩ := exists_nat_ge (1 / ε)
  refine ⟨max m₁ m₂, fun z hz ↦ ⟨hball _ (le_max_left m₁ m₂) hz, fun y hy ↦ ?_⟩⟩
  have hz' : z ∈ ⋃ x ∈ t, ball x.1 (δ x) := ht_cov hz
  simp only [Set.mem_iUnion, exists_prop] at hz'
  obtain ⟨x, hxt, hx⟩ := hz'
  have hy_not_in : 2 * δ x ≤ dist y x.1 := not_lt.mp (fun hyb ↦ hy (hδ_sub x hyb))
  have hzx : dist z x.1 < δ x := mem_ball.mp hx
  have hdist : δ x ≤ dist z y := by
    have htri : dist y x.1 ≤ dist z y + dist z x.1 := by
      rw [dist_comm z y]; exact dist_triangle _ _ _
    linarith
  have hm_ge : (1 : ℝ) / ε ≤ (max m₁ m₂ : ℕ) + 1 :=
    hm₂.trans <| (Nat.cast_le (α := ℝ).mpr (le_max_right m₁ m₂)).trans (by linarith)
  have hfrac : (1 : ℝ) / ((max m₁ m₂ : ℕ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (max m₁ m₂ : ℕ) + 1)]
    rw [div_le_iff₀ hε_pos] at hm_ge; linarith
  exact hfrac.trans ((Finset.inf'_le δ hxt).trans hdist)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `C¹` vector field on an open set `U ⊆ E` is Lipschitz on every compact subset `K ⊆ U`. -/
private theorem exists_lipschitzOnWith_of_contDiffOn_isCompact {U K : Set E} (hU : IsOpen U)
    {v : E → E} (hv : ContDiffOn ℝ 1 v U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L : ℝ≥0, LipschitzOnWith L v K := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, LipschitzOnWith.of_dist_le_mul fun _ hz ↦ False.elim hz⟩
  have hdiffU : ∀ z ∈ U, DifferentiableAt ℝ v z := fun z hz ↦
    (hv.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hcont_fd : ContinuousOn (fderiv ℝ v) U :=
    hv.continuousOn_fderiv_of_isOpen hU le_rfl
  have hloc : ∀ x ∈ K, ∃ r > 0, closedBall x r ⊆ U ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ closedBall x r, ‖fderiv ℝ v z‖ ≤ M := fun x hx ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    have hcb_sub : closedBall x (r / 2) ⊆ U :=
      (closedBall_subset_ball (by linarith)).trans hr_sub
    have hcb_comp : IsCompact (closedBall x (r / 2)) := isCompact_closedBall x (r / 2)
    have hnorm_cont : ContinuousOn (fun z ↦ ‖fderiv ℝ v z‖) (closedBall x (r / 2)) :=
      (hcont_fd.mono hcb_sub).norm
    obtain ⟨M, hM⟩ := hcb_comp.bddAbove_image hnorm_cont
    refine ⟨r / 2, half_pos hr_pos, hcb_sub, max 0 M, le_max_left 0 M, fun z hz ↦ ?_⟩
    exact (hM ⟨z, hz, rfl⟩).trans (le_max_right 0 M)
  choose r hr_pos hr_sub M hM_nn hM_le using fun x : K ↦ hloc x.1 x.2
  have hcov : K ⊆ ⋃ x : K, ball x.1 (r x / 2) := fun z hz ↦
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (hr_pos ⟨z, hz⟩))⟩
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x / 2))
    (fun _ ↦ isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    by_contra ht_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp ht_empty] at ht_cov
    obtain ⟨z₀, hz₀⟩ := hK_ne
    simpa using ht_cov hz₀
  let δ₀ : ℝ := t.inf' ht_ne (fun x ↦ r x / 2)
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hr_pos x)
  let M_max : ℝ := t.sup' ht_ne M
  have hM_max_nn : 0 ≤ M_max := by
    obtain ⟨x₀, hx₀⟩ := ht_ne
    exact (hM_nn x₀).trans (Finset.le_sup' M hx₀)
  have hv_cont : ContinuousOn (fun z ↦ ‖v z‖) K := ((hv.continuousOn.mono hKU).norm)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hv_cont
  let C₀ : ℝ := max 0 C
  let L₀ : ℝ := max M_max (2 * C₀ / δ₀)
  have hL₀_nn : 0 ≤ L₀ := le_max_of_le_left hM_max_nn
  refine ⟨Real.toNNReal L₀, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  rw [Real.coe_toNNReal L₀ hL₀_nn]
  by_cases hclose : dist z₁ z₂ < δ₀
  · have hz₁' : z₁ ∈ ⋃ x ∈ t, ball x.1 (r x / 2) := ht_cov hz₁
    simp only [Set.mem_iUnion, exists_prop] at hz₁'
    obtain ⟨x, hxt, hx1⟩ := hz₁'
    have hrx : δ₀ ≤ r x / 2 := Finset.inf'_le (fun y ↦ r y / 2) hxt
    have hz1_cb : z₁ ∈ closedBall x.1 (r x) :=
      mem_closedBall.mpr ((mem_ball.mp hx1).le.trans (by linarith [hr_pos x]))
    have hz2_cb : z₂ ∈ closedBall x.1 (r x) := mem_closedBall.mpr <| by
      have h1 : dist z₁ x.1 < r x / 2 := mem_ball.mp hx1
      have h2 : dist z₂ x.1 ≤ dist z₂ z₁ + dist z₁ x.1 := dist_triangle z₂ z₁ x.1
      rw [dist_comm z₂ z₁] at h2
      linarith
    have hmv := (convex_closedBall x.1 (r x)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz ↦ hdiffU z (hr_sub x hz)) (hM_le x) hz2_cb hz1_cb
    rw [← dist_eq_norm, ← dist_eq_norm] at hmv
    refine hmv.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact (Finset.le_sup' M hxt).trans (le_max_left _ _)
  · have hfar : δ₀ ≤ dist z₁ z₂ := not_lt.mp hclose
    have h1 : ‖v z₁‖ ≤ C₀ := (hC ⟨z₁, hz₁, rfl⟩).trans (le_max_right 0 C)
    have h2 : ‖v z₂‖ ≤ C₀ := (hC ⟨z₂, hz₂, rfl⟩).trans (le_max_right 0 C)
    calc
      dist (v z₁) (v z₂) = ‖v z₁ - v z₂‖ := dist_eq_norm _ _
      _ ≤ ‖v z₁‖ + ‖v z₂‖ := norm_sub_le _ _
      _ ≤ C₀ + C₀ := add_le_add h1 h2
      _ = (2 * C₀ / δ₀) * δ₀ := by field_simp [hδ₀_pos.ne']; ring
      _ ≤ L₀ * dist z₁ z₂ :=
          mul_le_mul (le_max_right _ _) hfar hδ₀_pos.le hL₀_nn

/-- On each stage `K m = closedBall 0 m ∩ {x | ∀ y ∈ Uᶜ, 1 / (m + 1) ≤ dist x y}` of the compact
exhaustion of an open set `U`, a `C¹` vector field `v` extends to a globally Lipschitz map
`vm : E → E` agreeing with `v` on `K m`. -/
private theorem exists_lipschitz_cutoff_on_exhaustion {U : Set E} (hU : IsOpen U) {v : E → E}
    (hv : ContDiffOn ℝ 1 v U) (m : ℕ) :
    ∃ (L : ℝ≥0) (vm : E → E),
      LipschitzWith L vm ∧
        EqOn vm v (closedBall (0 : E) m ∩ {x | ∀ y ∈ Uᶜ, (1 : ℝ) / (m + 1) ≤ dist x y}) := by
  classical
  let K : Set E := closedBall (0 : E) m ∩ {x | ∀ y ∈ Uᶜ, (1 : ℝ) / (m + 1) ≤ dist x y}
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨0, fun _ ↦ 0, LipschitzWith.const' 0, fun z hz ↦ ?_⟩
    have hz' : z ∈ K := hz
    rw [hK_empty] at hz'
    exact False.elim hz'
  let N : Set E :=
    closedBall (0 : E) (m + 1) ∩ {x | ∀ y ∈ Uᶜ, (1 : ℝ) / (2 * (m + 1)) ≤ dist x y}
  have hN_compact : IsCompact N := by
    refine (isCompact_closedBall (0 : E) (m + 1)).inter_right ?_
    have heq : {x : E | ∀ y ∈ Uᶜ, (1 : ℝ) / (2 * (m + 1)) ≤ dist x y} =
        ⋂ y ∈ Uᶜ, {x : E | (1 : ℝ) / (2 * (m + 1)) ≤ dist x y} := by
      ext x; simp
    rw [heq]
    exact isClosed_biInter fun y _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hN_sub_U : N ⊆ U := fun x hx ↦ by
    by_contra hxU
    have hle := hx.2 x hxU
    rw [dist_self] at hle
    have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
    linarith
  have hKN_dist : ∀ x ∈ K, ∀ z ∉ N, (1 : ℝ) / (2 * ((m : ℝ) + 1)) < dist z x := by
    intro x hx z hz
    by_contra hle
    rw [not_lt] at hle
    apply hz
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall]
      have hx0 : dist x 0 ≤ m := mem_closedBall.mp hx.1
      have hhalf : (1 : ℝ) / (2 * ((m : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have htri : dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
      linarith
    · intro y hy
      have hxy : (1 : ℝ) / ((m : ℝ) + 1) ≤ dist x y := hx.2 y hy
      have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
      rw [dist_comm x z] at htri
      have h2 : (1 : ℝ) / ((m : ℝ) + 1) = 2 * ((1 : ℝ) / (2 * ((m : ℝ) + 1))) := by
        field_simp
      linarith
  obtain ⟨L', hL'⟩ := exists_lipschitzOnWith_of_contDiffOn_isCompact hU hv hN_compact hN_sub_U
  obtain ⟨C, hC⟩ := hN_compact.bddAbove_image ((hv.continuousOn.mono hN_sub_U).norm)
  let M : ℝ := max 0 C
  have hM_le : ∀ z ∈ N, ‖v z‖ ≤ M := fun z hz ↦ (hC ⟨z, hz, rfl⟩).trans (le_max_right 0 C)
  let c_m : ℝ := 2 * ((m : ℝ) + 1)
  have hc_pos : 0 < c_m := by positivity
  let χ : E → ℝ := fun z ↦ max 0 (1 - c_m * Metric.infDist z K)
  have hχ_01 : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1 := fun z ↦ by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    have hid : 0 ≤ Metric.infDist z K := Metric.infDist_nonneg
    nlinarith
  have hχ_one : ∀ z ∈ K, χ z = 1 := fun z hz ↦ by
    simp only [χ, Metric.infDist_zero_of_mem hz, mul_zero, sub_zero]
    exact max_eq_right zero_le_one
  have hχ_zero : ∀ z ∉ N, χ z = 0 := fun z hz ↦ by
    have hid : (1 : ℝ) / (2 * ((m : ℝ) + 1)) ≤ Metric.infDist z K :=
      (Metric.le_infDist hK_ne).mpr fun x hx ↦ (hKN_dist x hx z hz).le
    have hmul : 1 ≤ c_m * Metric.infDist z K := by
      calc
        (1 : ℝ) = c_m * (1 / (2 * ((m : ℝ) + 1))) := by dsimp only [c_m]; field_simp
        _ ≤ c_m * Metric.infDist z K := mul_le_mul_of_nonneg_left hid hc_pos.le
    exact max_eq_left (by linarith)
  have hχ_lip : ∀ z₁ z₂ : E, |χ z₁ - χ z₂| ≤ c_m * dist z₁ z₂ := fun z₁ z₂ ↦ by
    have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
      rw [abs_le]
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
        simp only [max_eq_right, max_eq_left, ha, hb] <;>
        constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
    refine (hmax _ _).trans ?_
    have hsub : (1 - c_m * Metric.infDist z₁ K) - (1 - c_m * Metric.infDist z₂ K) =
        c_m * (Metric.infDist z₂ K - Metric.infDist z₁ K) := by ring
    rw [hsub, abs_mul, abs_of_pos hc_pos]
    refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
    have h1 : Metric.infDist z₂ K - Metric.infDist z₁ K ≤ dist z₂ z₁ :=
      sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist
    have h2 : Metric.infDist z₁ K - Metric.infDist z₂ K ≤ dist z₁ z₂ :=
      sub_le_iff_le_add'.mpr Metric.infDist_le_infDist_add_dist
    rw [dist_comm z₂ z₁] at h1
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  let vm : E → E := fun z ↦ χ z • v z
  let L_val : ℝ := c_m * M + (L' : ℝ)
  have hL_nn : 0 ≤ L_val := by positivity
  have h_cross : ∀ a ∈ N, ∀ b ∉ N, ‖vm a - vm b‖ ≤ L_val * dist a b := fun a ha b hb ↦ by
    simp only [vm, hχ_zero b hb, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
    calc
      |χ a| * ‖v a‖ = |χ a - χ b| * ‖v a‖ := by rw [hχ_zero b hb, sub_zero]
      _ ≤ (c_m * dist a b) * M :=
          mul_le_mul (hχ_lip a b) (hM_le a ha) (norm_nonneg _) (by positivity)
      _ = (c_m * M) * dist a b := by ring
      _ ≤ L_val * dist a b :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right L'.coe_nonneg) dist_nonneg
  refine ⟨Real.toNNReal L_val, vm, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Real.coe_toNNReal L_val hL_nn, dist_eq_norm]
    by_cases hz1 : z₁ ∈ N <;> by_cases hz2 : z₂ ∈ N
    · have hdecomp : vm z₁ - vm z₂ = (χ z₁ - χ z₂) • v z₁ + χ z₂ • (v z₁ - v z₂) := by
        simp only [vm, sub_smul, smul_sub]
        abel
      rw [hdecomp]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hχ_01 z₂).1]
      have h1 : |χ z₁ - χ z₂| * ‖v z₁‖ ≤ (c_m * M) * dist z₁ z₂ :=
        (mul_le_mul (hχ_lip z₁ z₂) (hM_le z₁ hz1) (norm_nonneg _) (by positivity)).trans_eq
          (by ring)
      have h2 : χ z₂ * ‖v z₁ - v z₂‖ ≤ (L' : ℝ) * dist z₁ z₂ := by
        have hvdiff : ‖v z₁ - v z₂‖ ≤ (L' : ℝ) * dist z₁ z₂ := by
          rw [← dist_eq_norm]
          exact hL'.dist_le_mul z₁ hz1 z₂ hz2
        exact (mul_le_mul (hχ_01 z₂).2 hvdiff (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      exact (add_le_add h1 h2).trans_eq (by dsimp only [L_val]; ring)
    · exact h_cross z₁ hz1 z₂ hz2
    · rw [norm_sub_rev, dist_comm]
      exact h_cross z₂ hz2 z₁ hz1
    · simp only [vm, hχ_zero z₁ hz1, hχ_zero z₂ hz2, zero_smul, sub_self, norm_zero]
      positivity
  · simp only [vm, hχ_one z hz, one_smul]

/-- **Backward-flow preservation of Haar-null sets on open domains**: if `v` is `C¹` on an open
set `U ⊆ E`, `0 ≤ T`, and `μ Z = 0`, then the set of `x₀ ∈ U` admitting a `v`-trajectory in `U` on
`[0, T]` with `γ T ∈ Z` has Haar measure zero. -/
theorem measure_eq_zero_preimage_backwardFlow_on_open
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {T : ℝ} (hT : 0 ≤ T) {Z S : Set E} (hZ : μ Z = 0)
    (hS : ∀ x₀ ∈ S, x₀ ∈ U ∧ ∃ γ : ℝ → E, γ 0 = x₀ ∧ γ T ∈ Z ∧
      ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ U ∧ HasDerivWithinAt γ (v (γ t)) (Icc 0 T) t) :
    μ S = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  -- Step 1: Extend `v` from each compact exhaustion stage `K m` to a global Lipschitz field `vm m`.
  choose L vm hvm_lip hvm_eq using fun m ↦ exists_lipschitz_cutoff_on_exhaustion hU hv m
  -- Step 2: Form the global backward time-`T` flow `g m` of `-vm m`, which is Lipschitz.
  let g : ℕ → E → E := fun m z ↦ ODE.globalSolution (fun w ↦ -vm m w) (hvm_lip m).neg z T
  have hg_lip : ∀ m : ℕ, LipschitzWith (Real.toNNReal (Real.exp ((L m : ℝ) * |T|))) (g m) :=
    fun m ↦ LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]
      exact ODE.dist_globalSolution_le (fun w ↦ -vm m w) (hvm_lip m).neg z₁ z₂ T
  -- Step 3: Cover `S` by `⋃ m, g m '' Z` via time-reversal and Grönwall uniqueness on `K m`.
  have hS_sub : S ⊆ ⋃ m : ℕ, g m '' Z := fun x₀ hx₀ ↦ by
    obtain ⟨_, γ, hγ0, hγT, hγ⟩ := hS x₀ hx₀
    have hγ_cont : ContinuousOn γ (Icc 0 T) :=
      HasDerivWithinAt.continuousOn fun t ht ↦ (hγ t ht).2
    have hC_comp : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hγ_cont
    have hC_sub : γ '' Icc 0 T ⊆ U := by
      rintro y ⟨t, ht, rfl⟩
      exact (hγ t ht).1
    obtain ⟨m, hm_sub⟩ := exists_compact_exhaustion_subset hU hC_comp hC_sub
    refine Set.mem_iUnion.mpr ⟨m, γ T, hγT, ?_⟩
    let η : ℝ → E := fun s ↦ γ (T - s)
    let ζ : ℝ → E := ODE.globalSolution (fun w ↦ -vm m w) (hvm_lip m).neg (γ T)
    have hη_cont : ContinuousOn η (Icc 0 T) :=
      hγ_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
        ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩
    have hη_deriv : ∀ s ∈ Ico (0 : ℝ) T,
        HasDerivWithinAt η (-vm m (η s)) (Ici s) s := fun s hs ↦ by
      have hs_icc : s ∈ Icc 0 T := Ico_subset_Icc_self hs
      have hTs : T - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs_icc.2, sub_le_self T hs_icc.1⟩
      have hγ_d := (hγ (T - s) hTs).2
      have hrev_d : HasDerivWithinAt (fun t : ℝ ↦ T - t) (-1) (Icc 0 T) s :=
        ((hasDerivAt_id s).const_sub T).hasDerivWithinAt
      have hmaps : MapsTo (fun t : ℝ ↦ T - t) (Icc 0 T) (Icc 0 T) := fun t ht ↦
        ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
      have hcomp := HasDerivWithinAt.scomp s hγ_d hrev_d hmaps
      have hmem_nhds : Icc (0 : ℝ) T ∈ 𝓝[Ici s] s :=
        ordConnected_Icc.mem_nhdsGE hs_icc (right_mem_Icc.mpr hT) hs.2
      have hmono := hcomp.mono_of_mem_nhdsWithin hmem_nhds
      have hvm_s : vm m (η s) = v (η s) := hvm_eq m (hm_sub ⟨T - s, hTs, rfl⟩)
      refine hmono.congr_deriv ?_
      simp only [η, neg_one_smul, hvm_s]
    have hζ_cont : ContinuousOn ζ (Icc 0 T) :=
      (ODE.continuous_globalSolution_apply (fun w ↦ -vm m w) (hvm_lip m).neg (γ T)).continuousOn
    have hζ_deriv : ∀ s ∈ Ico (0 : ℝ) T,
        HasDerivWithinAt ζ (-vm m (ζ s)) (Ici s) s := fun s _ ↦
      (ODE.hasDerivAt_globalSolution (fun w ↦ -vm m w) (hvm_lip m).neg (γ T) s).hasDerivWithinAt
    have hη0_ζ0 : dist (η 0) (ζ 0) ≤ 0 := le_of_eq (by simp [η, ζ, ODE.globalSolution_zero])
    have hgron := dist_le_of_trajectories_ODE (fun _ ↦ (hvm_lip m).neg)
      hη_cont hη_deriv hζ_cont hζ_deriv hη0_ζ0 T (right_mem_Icc.mpr hT)
    rw [zero_mul, dist_le_zero] at hgron
    calc
      g m (γ T) = ζ T := rfl
      _ = η T := hgron.symm
      _ = γ 0 := by simp [η]
      _ = x₀ := hγ0
  exact measure_mono_null hS_sub <| measure_iUnion_null fun m ↦
    (hg_lip m).lipschitzOnWith.addHaar_image_eq_zero μ μ le_rfl hZ

end BackwardFlowNull

/-! ### Section 4: Main Center-Stable Measure-Zero Theorem -/

section MainTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Center-stable measure-zero theorem**: for any `C¹` vector field `v` on an open subset
`U ⊆ E` and any family of forward `v`-trajectories `traj x` defined on `x ∈ D ⊆ U`, the set of
points `x ∈ D` whose forward trajectory converges to an equilibrium `p ∈ U` having at least one
eigenvalue with strictly positive real part has Haar measure zero. -/
theorem measure_eq_zero_convergent_to_unstable_equilibria
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {v : E → E} (hv : ContDiffOn ℝ 1 v U)
    {D : Set E} (hDU : D ⊆ U) (traj : E → ℝ → E)
    (htraj : ∀ x ∈ D, traj x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), traj x t ∈ U ∧ HasDerivWithinAt (traj x) (v (traj x t)) (Ici 0) t) :
    μ {x ∈ D | ∃ p ∈ U, v p = 0 ∧
        (∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ v p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
          0 < z.re) ∧
        Tendsto (traj x) atTop (𝓝 p)} = 0 := by
  let E_unst : Set E := {p ∈ U | v p = 0 ∧
    ∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ v p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧ 0 < z.re}
  let Z_of : E → ℝ → Set E := fun c r ↦
    {y : E | ∃ γ : ℝ → E, γ 0 = y ∧
      ∀ t ∈ Ici (0 : ℝ), γ t ∈ closedBall c r ∧ HasDerivWithinAt γ (v (γ t)) (Ici 0) t}
  have hr_of : ∀ p : E_unst, ∃ r > 0, μ (Z_of p.1 r) = 0 := fun p ↦ by
    obtain ⟨r, hr_pos, hr_null⟩ := measure_eq_zero_of_unstable_eigenvalue_stays_in_ball μ
      p.2.2.1 (hv.contDiffAt (hU.mem_nhds p.2.1)) p.2.2.2
    exact ⟨r, hr_pos, hr_null (Z_of p.1 r) fun y hy ↦ hy⟩
  choose r hr_pos hr_null using hr_of
  obtain ⟨T, hT_count, hT_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun p : E_unst ↦ ball p.1 (r p / 2))
      fun _ ↦ isOpen_ball
  let S_piece : E_unst → ℕ → Set E := fun q N ↦ {x ∈ D | traj x (N : ℝ) ∈ Z_of q.1 (r q)}
  have hS_piece_null : ∀ (q : E_unst) (N : ℕ), μ (S_piece q N) = 0 := fun q N ↦
    measure_eq_zero_preimage_backwardFlow_on_open μ hU hv (Nat.cast_nonneg N) (hr_null q)
      fun x hx ↦ ⟨hDU hx.1, traj x, (htraj x hx.1).1, hx.2, fun t ht ↦
        ⟨((htraj x hx.1).2 t (Icc_subset_Ici_self ht)).1,
          ((htraj x hx.1).2 t (Icc_subset_Ici_self ht)).2.mono Icc_subset_Ici_self⟩⟩
  have hsub : {x ∈ D | ∃ p ∈ U, v p = 0 ∧
      (∃ z : ℂ, Polynomial.aeval z ((fderiv ℝ v p : E →L[ℝ] E) : E →ₗ[ℝ] E).charpoly = 0 ∧
        0 < z.re) ∧
      Tendsto (traj x) atTop (𝓝 p)} ⊆ ⋃ q ∈ T, ⋃ N : ℕ, S_piece q N := by
    rintro x ⟨hxD, p, hpU, hp0, hp_eig, hlim⟩
    have hp_mem : p ∈ ⋃ q : E_unst, ball q.1 (r q / 2) :=
      Set.mem_iUnion.mpr ⟨⟨p, hpU, hp0, hp_eig⟩, mem_ball_self (half_pos (hr_pos _))⟩
    rw [← hT_cov] at hp_mem
    simp only [Set.mem_iUnion, exists_prop] at hp_mem
    obtain ⟨q, hqT, hp_ball⟩ := hp_mem
    have hball_nhds : ball q.1 (r q / 2) ∈ 𝓝 p := isOpen_ball.mem_nhds hp_ball
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (hlim hball_nhds)
    obtain ⟨N, hN⟩ := exists_nat_ge T₀
    refine Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hqT, Set.mem_iUnion.mpr ⟨N, hxD, ?_⟩⟩⟩
    refine ⟨fun s ↦ traj x ((N : ℝ) + s), by simp, fun s hs ↦ ⟨?_, ?_⟩⟩
    · have hmem_ball := hT₀ ((N : ℝ) + s) (by linarith [mem_Ici.mp hs])
      exact mem_closedBall.mpr ((mem_ball.mp hmem_ball).le.trans (by linarith [hr_pos q]))
    · have hmaps : MapsTo (fun u : ℝ ↦ (N : ℝ) + u) (Ici 0) (Ici 0) := fun u hu ↦ by
        simp only [mem_Ici] at hu ⊢
        linarith [Nat.cast_nonneg (α := ℝ) N]
      have hd_shift : HasDerivWithinAt (fun u : ℝ ↦ (N : ℝ) + u) 1 (Ici 0) s :=
        ((hasDerivAt_id s).const_add (N : ℝ)).hasDerivWithinAt
      have hd_traj := ((htraj x hxD).2 ((N : ℝ) + s) (hmaps hs)).2
      simpa only [Function.comp_def, one_smul] using
        HasDerivWithinAt.scomp s hd_traj hd_shift hmaps
  exact measure_mono_null hsub
    ((measure_biUnion_null_iff hT_count).mpr fun q _ ↦ measure_iUnion_null (hS_piece_null q))

end MainTheorem

/-! ### Section 5: Active Unstable-Center and Sharpness Sink Witnesses -/

section Witnesses

private lemma charpoly_planar_diag (a b : ℝ) (f : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
    (hf : ∀ p : ℝ × ℝ, f p = (a * p.1, b * p.2)) :
    ∀ z : ℂ, Polynomial.aeval z ((f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly) =
      (z - a) * (z - b) := fun z ↦ by
  let e : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toLinearEquiv
  have hmat : LinearMap.toMatrix e e (f : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (if i = 0 then a else b) else 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, LinearMap.toMatrix_apply, hf]
  rw [← LinearMap.charpoly_toMatrix _ e, hmat, Matrix.charpoly_fin_two,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
    map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Complex.coe_algebraMap, Complex.ofReal_zero]
  ring

/-- **Active non-hyperbolic witness**: on `ℝ × ℝ`, the unstable-center vector field
`v(x, y) = (x, 0)` has equilibrium `0` with eigenvalues `1` and `0` (non-hyperbolic), and its
set of initial values whose trajectories converge to `0` has planar Lebesgue measure zero. -/
theorem measure_eq_zero_convergent_unstable_center_planar :
    let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 0)
    let traj : (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun p t ↦ (Real.exp t * p.1, p.2)
    v 0 = 0 ∧
      Polynomial.aeval (0 : ℂ) ((fderiv ℝ v 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 ∧
      (∀ p : ℝ × ℝ, traj p 0 = p ∧
        ∀ t : ℝ, HasDerivAt (traj p) (v (traj p t)) t) ∧
      volume {p : ℝ × ℝ | Tendsto (traj p) atTop (𝓝 0)} = 0 := by
  intro v traj
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hv_eq : v = ⇑L := funext fun p ↦ by simp [v, L]
  have hfd0 : fderiv ℝ v 0 = L := by rw [hv_eq]; exact L.fderiv
  have hchar : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ v 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly =
      (z - 1) * (z - 0) := by
    rw [hfd0]
    simpa only [Complex.ofReal_one, Complex.ofReal_zero] using
      charpoly_planar_diag 1 0 L fun p ↦ by simp [L]
  have hcd : ContDiffOn ℝ 1 v univ := by rw [hv_eq]; exact L.contDiff.contDiffOn
  have htraj : ∀ p : ℝ × ℝ, traj p 0 = p ∧ ∀ t : ℝ, HasDerivAt (traj p) (v (traj p t)) t :=
    fun p ↦ ⟨by simp [traj], fun t ↦
      ((Real.hasDerivAt_exp t).mul_const p.1).prodMk (hasDerivAt_const t p.2)⟩
  have hnull := measure_eq_zero_convergent_to_unstable_equilibria (volume : Measure (ℝ × ℝ))
    isOpen_univ hcd (subset_univ (univ : Set (ℝ × ℝ))) traj fun p _ ↦
      ⟨(htraj p).1, fun t _ ↦ ⟨mem_univ _, ((htraj p).2 t).hasDerivWithinAt⟩⟩
  have hsub : {p : ℝ × ℝ | Tendsto (traj p) atTop (𝓝 0)} ⊆
      {p ∈ univ | ∃ q ∈ univ, v q = 0 ∧
        (∃ z : ℂ, Polynomial.aeval z
          ((fderiv ℝ v q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 ∧
          0 < z.re) ∧
        Tendsto (traj p) atTop (𝓝 q)} := fun p hp ↦
    ⟨mem_univ p, 0, mem_univ 0, by simp [v], ⟨1, by rw [hchar 1]; norm_num, by norm_num⟩, hp⟩
  refine ⟨by simp [v], ?_, htraj, measure_mono_null hsub hnull⟩
  rw [hchar 0]; norm_num

/-- **Sharpness witness**: on `ℝ × ℝ`, the pure sink `v(x, y) = (-x, -y)` has equilibrium `0`
whose linearization has no eigenvalue with positive real part (`z = -1`), and every initial point
converges to `0`, so the convergent-to-zero set is `univ` and has nonzero Lebesgue measure. -/
theorem measure_ne_zero_convergent_sink_planar :
    let v : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, -p.2)
    let traj : (ℝ × ℝ) → ℝ → (ℝ × ℝ) := fun p t ↦ (Real.exp (-t) * p.1, Real.exp (-t) * p.2)
    v 0 = 0 ∧
      (∀ z : ℂ, Polynomial.aeval z ((fderiv ℝ v 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
        (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 → ¬ (0 < z.re)) ∧
      (∀ p : ℝ × ℝ, traj p 0 = p ∧
        ∀ t : ℝ, HasDerivAt (traj p) (v (traj p t)) t) ∧
      volume {p : ℝ × ℝ | Tendsto (traj p) atTop (𝓝 0)} ≠ 0 := by
  intro v traj
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := -ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hv_eq : v = ⇑L := funext fun p ↦ by ext <;> simp [v, L]
  have hfd0 : fderiv ℝ v 0 = L := by rw [hv_eq]; exact L.fderiv
  have hchar : ∀ z : ℂ, Polynomial.aeval z
      ((fderiv ℝ v 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly =
      (z - (-1 : ℝ)) * (z - (-1 : ℝ)) := by
    rw [hfd0]
    exact charpoly_planar_diag (-1) (-1) L fun p ↦ by ext <;> simp [L]
  have hno_pos : ∀ z : ℂ, Polynomial.aeval z ((fderiv ℝ v 0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
      (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).charpoly = 0 → ¬ (0 < z.re) := fun z hz ↦ by
    rw [hchar z, mul_eq_zero, or_self] at hz
    rw [sub_eq_zero.mp hz]; norm_num
  have htraj : ∀ p : ℝ × ℝ, traj p 0 = p ∧ ∀ t : ℝ, HasDerivAt (traj p) (v (traj p t)) t := by
    refine fun p ↦ ⟨by simp [traj], fun t ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    exact ((hexp.mul_const p.1).congr_deriv (by ring)).prodMk
      ((hexp.mul_const p.2).congr_deriv (by ring))
  have hconv : {p : ℝ × ℝ | Tendsto (traj p) atTop (𝓝 0)} = univ := by
    ext p
    simp only [mem_ofPred_eq, mem_univ, iff_true]
    change Tendsto (traj p) atTop (𝓝 (0, 0))
    simpa only [zero_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const p.1).prodMk_nhds
        (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const p.2)
  refine ⟨by simp [v], hno_pos, htraj, ?_⟩
  rw [hconv]
  exact (isOpen_univ.measure_pos volume univ_nonempty).ne'

end Witnesses

end PaperLib.Dynamics

end
