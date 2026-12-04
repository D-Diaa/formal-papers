/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.ProjectedSubgradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Jensen

/-!
# Polyak's Switching Subgradient Method for Functional Constrained Optimization

Hilbert-space theory of Polyak's Switching Subgradient (SwSG) method (Polyak 1969; Lan 2020,
§3.2.4; Beck 2017; Jia & Grimmer 2025) for functional constrained convex and `μ`-strongly convex
optimization `min_{x ∈ X} { f₁(x) | f₂(x) ≤ 0 }` on a complete real inner product space `H`,
proved under standard Lean axioms.

## Main declarations

- **Trajectory, partition & ergodic output**: `PaperLib.Optimization.swsgStep`,
  `PaperLib.Optimization.swsgActiveDir`, `PaperLib.Optimization.swsgTraj`,
  `PaperLib.Optimization.swsgTraj_mem`, `PaperLib.Optimization.swsgFeasibleSteps`,
  `PaperLib.Optimization.swsgInfeasibleSteps`, `PaperLib.Optimization.swsgWeightedAvg`,
  `PaperLib.Optimization.map_swsgWeightedAvg_le`,
  `PaperLib.Optimization.map_swsgWeightedAvg_swsgFeasibleSteps_le`.
- **Centered proximal boundedness**: `PaperLib.Optimization.norm_swsgTraj_sub_center_le`,
  `PaperLib.Optimization.norm_swsgActiveDir_le_two_mul`,
  `PaperLib.Optimization.norm_swsgTraj_and_activeDir_le_of_proxReg`.
- **Strong subgradients, Lyapunov telescoping & rates**:
  `PaperLib.Optimization.IsStrongSubgradOn`,
  `PaperLib.Optimization.isStrongSubgradOn_iff_sub_mem_subdiffOn`,
  `PaperLib.Optimization.strongConvexOn_iff_convexOn_sub_norm_sub_sq`,
  `PaperLib.Optimization.swsg_one_step_lyapunov`, `PaperLib.Optimization.swsgStandardStepsize`,
  `PaperLib.Optimization.swsgJiaGrimmerStepsize`,
  `PaperLib.Optimization.mul_swsgJiaGrimmerStepsize_le`,
  `PaperLib.Optimization.swsg_telescoped_jiaGrimmer`,
  `PaperLib.Optimization.swsg_telescoped_standard`,
  `PaperLib.Optimization.swsg_feasible_ergodic_of_weighted_sum_le`,
  `PaperLib.Optimization.swsg_stronglyConvex_convergence`,
  `PaperLib.Optimization.swsg_jiaGrimmer_convergence`,
  `PaperLib.Optimization.swsg_convex_constStepsize_convergence`.
- **Witnesses & sharpness**: `PaperLib.Optimization.exists_swsgTraj_switching_fin2`,
  `PaperLib.Optimization.exists_swsgTraj_switching_real`,
  `PaperLib.Optimization.swsgFeasibleSteps_eq_empty_of_tol_lt_zero`,
  `PaperLib.Optimization.exists_empty_swsgFeasibleSteps_of_neg_tol`.

## References

- B. T. Polyak, *Minimization of unsmooth functionals*, *USSR Comput. Math. Math. Phys.* **9**
  (1969), 14–29, `doi:10.1016/0041-5553(69)90061-5`.
- G. Lan, *First-order and Stochastic Optimization Methods for Machine Learning*, Springer (2020),
  §3.2.4, `doi:10.1007/978-3-030-39568-1`.
- A. Beck, *First-Order Methods in Optimization*, SIAM (2017), `doi:10.1137/1.9781611974997`.
- Jia and Grimmer (2025), *SIAM J. Optim.* 35(2), 1300–1329.
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Switching subgradient trajectory, index partition, and weighted ergodic output -/

section StepAndTraj
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single Polyak switching subgradient step on `X`: projects `z - η • g₁` onto `X` when
`f₂ z ≤ tol` and `z - η • g₂` otherwise. -/
@[expose] noncomputable def swsgStep (X : Set H) (f₂ : H → ℝ) (tol η : ℝ) (z g₁ g₂ : H) : H :=
  if f₂ z ≤ tol then metricProj X (z - η • g₁) else metricProj X (z - η • g₂)

theorem swsgStep_def (X : Set H) (f₂ : H → ℝ) (tol η : ℝ) (z g₁ g₂ : H) :
    swsgStep X f₂ tol η z g₁ g₂ =
      if f₂ z ≤ tol then metricProj X (z - η • g₁) else metricProj X (z - η • g₂) := rfl

@[simp, grind =] theorem swsgStep_of_le (X : Set H) {f₂ : H → ℝ} {tol : ℝ} (η : ℝ) {z : H}
    (g₁ g₂ : H) (h : f₂ z ≤ tol) : swsgStep X f₂ tol η z g₁ g₂ = metricProj X (z - η • g₁) :=
  ite_eq_left h

@[simp, grind =] theorem swsgStep_of_not_le (X : Set H) {f₂ : H → ℝ} {tol : ℝ} (η : ℝ) {z : H}
    (g₁ g₂ : H) (h : ¬ f₂ z ≤ tol) : swsgStep X f₂ tol η z g₁ g₂ = metricProj X (z - η • g₂) :=
  ite_eq_right h

@[grind =] theorem swsgStep_of_gt (X : Set H) {f₂ : H → ℝ} {tol : ℝ} (η : ℝ) {z : H}
    (g₁ g₂ : H) (h : tol < f₂ z) : swsgStep X f₂ tol η z g₁ g₂ = metricProj X (z - η • g₂) :=
  ite_eq_right (not_le.mpr h)

/-- On a nonempty closed convex set `X`, every switching subgradient step belongs to `X`. -/
theorem swsgStep_mem {X : Set H} (hne : X.Nonempty) (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (f₂ : H → ℝ) (tol η : ℝ) (z g₁ g₂ : H) : swsgStep X f₂ tol η z g₁ g₂ ∈ X := by
  rw [swsgStep_def]; split_ifs <;> exact metricProj_mem hne hclosed hconv _

/-- Active search direction at step `t` along `z`: `g₁ t` if `f₂ (z t) ≤ tol`, else `g₂ t`. -/
@[expose] noncomputable def swsgActiveDir {E : Type*} (f₂ : E → ℝ) (tol : ℝ) (z g₁ g₂ : ℕ → E)
    (t : ℕ) : E :=
  if f₂ (z t) ≤ tol then g₁ t else g₂ t

theorem swsgActiveDir_def {E : Type*} (f₂ : E → ℝ) (tol : ℝ) (z g₁ g₂ : ℕ → E) (t : ℕ) :
    swsgActiveDir f₂ tol z g₁ g₂ t = if f₂ (z t) ≤ tol then g₁ t else g₂ t := rfl

@[simp, grind =] theorem swsgActiveDir_of_le {E : Type*} {f₂ : E → ℝ} {tol : ℝ} {z : ℕ → E}
    (g₁ g₂ : ℕ → E) {t : ℕ} (h : f₂ (z t) ≤ tol) : swsgActiveDir f₂ tol z g₁ g₂ t = g₁ t :=
  ite_eq_left h

@[simp, grind =] theorem swsgActiveDir_of_gt {E : Type*} {f₂ : E → ℝ} {tol : ℝ} {z : ℕ → E}
    (g₁ g₂ : ℕ → E) {t : ℕ} (h : tol < f₂ (z t)) : swsgActiveDir f₂ tol z g₁ g₂ t = g₂ t :=
  ite_eq_right (not_le.mpr h)

theorem swsgStep_eq_metricProj (X : Set H) (f₂ : H → ℝ) (tol η : ℝ) (z g₁ g₂ : H) :
    swsgStep X f₂ tol η z g₁ g₂ = metricProj X (z - η • if f₂ z ≤ tol then g₁ else g₂) := by
  rw [swsgStep_def]; split_ifs <;> rfl

/-- Non-expansiveness of `swsgStep` relative to any point `y ∈ X`. -/
theorem norm_swsgStep_sub_le {X : Set H} (f₂ : H → ℝ) (tol η : ℝ) (z g₁ g₂ : H) {y : H}
    (hy : y ∈ X) :
    ‖swsgStep X f₂ tol η z g₁ g₂ - y‖ ≤ ‖z - η • (if f₂ z ≤ tol then g₁ else g₂) - y‖ := by
  rw [swsgStep_eq_metricProj]
  simpa [metricProj_eq_self hy, dist_eq_norm] using
    (lipschitzWith_one_metricProj X).dist_le_mul (z - η • if f₂ z ≤ tol then g₁ else g₂) y

/-- 0-based Polyak switching subgradient trajectory starting at `z₀ : H`. -/
@[expose] noncomputable def swsgTraj (X : Set H) (f₂ : H → ℝ) (tol : ℝ) (η : ℕ → ℝ)
    (g₁ g₂ : ℕ → H) (z₀ : H) : ℕ → H
  | 0 => z₀
  | t + 1 => swsgStep X f₂ tol (η t) (swsgTraj X f₂ tol η g₁ g₂ z₀ t) (g₁ t) (g₂ t)

@[simp, grind =] theorem swsgTraj_zero (X : Set H) (f₂ : H → ℝ) (tol : ℝ) (η : ℕ → ℝ)
    (g₁ g₂ : ℕ → H) (z₀ : H) : swsgTraj X f₂ tol η g₁ g₂ z₀ 0 = z₀ := rfl

@[simp, grind =] theorem swsgTraj_succ (X : Set H) (f₂ : H → ℝ) (tol : ℝ) (η : ℕ → ℝ)
    (g₁ g₂ : ℕ → H) (z₀ : H) (t : ℕ) : swsgTraj X f₂ tol η g₁ g₂ z₀ (t + 1) =
      swsgStep X f₂ tol (η t) (swsgTraj X f₂ tol η g₁ g₂ z₀ t) (g₁ t) (g₂ t) := rfl

theorem swsgTraj_succ_eq_metricProj (X : Set H) (f₂ : H → ℝ) (tol : ℝ) (η : ℕ → ℝ)
    (g₁ g₂ : ℕ → H) (z₀ : H) (t : ℕ) : swsgTraj X f₂ tol η g₁ g₂ z₀ (t + 1) =
      metricProj X (swsgTraj X f₂ tol η g₁ g₂ z₀ t -
        η t • swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) g₁ g₂ t) := by
  rw [swsgTraj_succ, swsgStep_eq_metricProj, swsgActiveDir_def]

/-- Characterization of `swsgTraj` by its initial value and one-step recurrence. -/
theorem eq_swsgTraj_iff {X : Set H} {f₂ : H → ℝ} {tol : ℝ} {η : ℕ → ℝ} {g₁ g₂ : ℕ → H}
    {z₀ : H} {z : ℕ → H} : z = swsgTraj X f₂ tol η g₁ g₂ z₀ ↔
      z 0 = z₀ ∧ ∀ t, z (t + 1) = swsgStep X f₂ tol (η t) (z t) (g₁ t) (g₂ t) := by
  refine ⟨fun h ↦ ⟨h ▸ rfl, fun t ↦ h ▸ rfl⟩, fun ⟨h0, hstep⟩ ↦ funext fun t ↦ ?_⟩
  induction t with | zero => exact h0 | succ m ih => rw [hstep m, ih, swsgTraj_succ]

/-- On a closed convex set `X`, every iterate of `swsgTraj` starting at `z₀ ∈ X` belongs to `X`. -/
theorem swsgTraj_mem {X : Set H} (hclosed : IsClosed X) (hconv : Convex ℝ X) (f₂ : H → ℝ)
    (tol : ℝ) (η : ℕ → ℝ) (g₁ g₂ : ℕ → H) {z₀ : H} (hz₀ : z₀ ∈ X) (t : ℕ) :
    swsgTraj X f₂ tol η g₁ g₂ z₀ t ∈ X := by
  induction t with
  | zero => exact hz₀
  | succ m _ => exact swsgStep_mem ⟨z₀, hz₀⟩ hclosed hconv f₂ tol (η m) _ (g₁ m) (g₂ m)
end StepAndTraj

section IndexPartition
variable {E : Type*}

/-- Tolerably feasible step indices `{t < T | f₂ (z t) ≤ tol}` over horizon `T`. -/
@[expose] noncomputable def swsgFeasibleSteps (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) :
    Finset ℕ :=
  (Finset.range T).filter (fun t ↦ f₂ (z t) ≤ tol)

theorem swsgFeasibleSteps_def (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) :
    swsgFeasibleSteps f₂ tol z T = (Finset.range T).filter (fun t ↦ f₂ (z t) ≤ tol) := rfl

@[simp, grind =] theorem mem_swsgFeasibleSteps_iff {f₂ : E → ℝ} {tol : ℝ} {z : ℕ → E} {T t : ℕ} :
    t ∈ swsgFeasibleSteps f₂ tol z T ↔ t < T ∧ f₂ (z t) ≤ tol := by simp [swsgFeasibleSteps_def]

/-- Infeasible step indices `{t < T | ¬ f₂ (z t) ≤ tol}` over horizon `T`. -/
@[expose] noncomputable def swsgInfeasibleSteps (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) :
    Finset ℕ :=
  (Finset.range T).filter (fun t ↦ ¬ f₂ (z t) ≤ tol)

theorem swsgInfeasibleSteps_def (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) :
    swsgInfeasibleSteps f₂ tol z T = (Finset.range T).filter (fun t ↦ ¬ f₂ (z t) ≤ tol) := rfl

@[simp, grind =] theorem mem_swsgInfeasibleSteps_iff {f₂ : E → ℝ} {tol : ℝ} {z : ℕ → E} {T t : ℕ} :
    t ∈ swsgInfeasibleSteps f₂ tol z T ↔ t < T ∧ tol < f₂ (z t) := by simp [swsgInfeasibleSteps_def]

theorem disjoint_swsgFeasibleSteps_swsgInfeasibleSteps (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) :
    Disjoint (swsgFeasibleSteps f₂ tol z T) (swsgInfeasibleSteps f₂ tol z T) :=
  Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁

theorem swsgFeasibleSteps_union_swsgInfeasibleSteps (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) :
    swsgFeasibleSteps f₂ tol z T ∪ swsgInfeasibleSteps f₂ tol z T = Finset.range T :=
  Finset.filter_union_filter_not_eq (fun t ↦ f₂ (z t) ≤ tol) (Finset.range T)

/-- Additive partition of any sum over `Finset.range T` across feasible and infeasible steps. -/
theorem sum_swsgFeasibleSteps_add_sum_swsgInfeasibleSteps {M : Type*} [AddCommMonoid M]
    (f₂ : E → ℝ) (tol : ℝ) (z : ℕ → E) (T : ℕ) (w : ℕ → M) :
    (∑ t ∈ swsgFeasibleSteps f₂ tol z T, w t) + (∑ t ∈ swsgInfeasibleSteps f₂ tol z T, w t) =
      ∑ t ∈ Finset.range T, w t :=
  Finset.sum_filter_add_sum_filter_not (Finset.range T) (fun t ↦ f₂ (z t) ≤ tol) w
end IndexPartition

section WeightedErgodicAvg
variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Weighted ergodic average `(∑ t ∈ S, w t)⁻¹ • ∑ t ∈ S, w t • z t` over `S`, defaulting to `z 0`
when `∑ t ∈ S, w t = 0`. -/
@[expose] noncomputable def swsgWeightedAvg (w : ℕ → ℝ) (z : ℕ → H) (S : Finset ℕ) : H :=
  if ∑ t ∈ S, w t = 0 then z 0 else (∑ t ∈ S, w t)⁻¹ • ∑ t ∈ S, w t • z t

theorem swsgWeightedAvg_def (w : ℕ → ℝ) (z : ℕ → H) (S : Finset ℕ) : swsgWeightedAvg w z S =
    if ∑ t ∈ S, w t = 0 then z 0 else (∑ t ∈ S, w t)⁻¹ • ∑ t ∈ S, w t • z t := rfl

theorem swsgWeightedAvg_of_sum_eq_zero {w : ℕ → ℝ} (z : ℕ → H) {S : Finset ℕ}
    (h : ∑ t ∈ S, w t = 0) : swsgWeightedAvg w z S = z 0 := ite_eq_left h

theorem swsgWeightedAvg_of_sum_ne_zero {w : ℕ → ℝ} (z : ℕ → H) {S : Finset ℕ}
    (h : ∑ t ∈ S, w t ≠ 0) : swsgWeightedAvg w z S = (∑ t ∈ S, w t)⁻¹ • ∑ t ∈ S, w t • z t :=
  ite_eq_right h

/-- On convex `X`, `swsgWeightedAvg w z S ∈ X` when `w ≥ 0`, `0 < ∑ t ∈ S, w t`, and `z t ∈ X`. -/
theorem swsgWeightedAvg_mem_of_sum_pos {X : Set H} (hconv : Convex ℝ X) {w : ℕ → ℝ} {z : ℕ → H}
    {S : Finset ℕ} (hw : ∀ t ∈ S, 0 ≤ w t) (hsum : 0 < ∑ t ∈ S, w t) (hz : ∀ t ∈ S, z t ∈ X) :
    swsgWeightedAvg w z S ∈ X := by
  set W : ℝ := ∑ t ∈ S, w t
  rw [swsgWeightedAvg_of_sum_ne_zero z hsum.ne', Finset.smul_sum,
    Finset.sum_congr rfl fun t _ ↦ show W⁻¹ • (w t • z t) = (w t / W) • z t by
      rw [smul_smul, inv_mul_eq_div]]
  exact hconv.sum_mem (fun t ht ↦ div_nonneg (hw t ht) hsum.le)
    (by rw [← Finset.sum_div, div_self hsum.ne']) hz

/-- On convex `X`, `swsgWeightedAvg w z S ∈ X` whenever `z 0 ∈ X`, `w ≥ 0` on `S`, and `z t ∈ X`. -/
theorem swsgWeightedAvg_mem {X : Set H} (hconv : Convex ℝ X) {w : ℕ → ℝ} {z : ℕ → H}
    {S : Finset ℕ} (hz₀ : z 0 ∈ X) (hw : ∀ t ∈ S, 0 ≤ w t) (hz : ∀ t ∈ S, z t ∈ X) :
    swsgWeightedAvg w z S ∈ X := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg hw) with hzero | hpos
  · exact swsgWeightedAvg_of_sum_eq_zero z hzero.symm ▸ hz₀
  · exact swsgWeightedAvg_mem_of_sum_pos hconv hw hpos hz
end WeightedErgodicAvg

/-- **Ergodic Jensen inequality for `PaperLib.Optimization.swsgWeightedAvg`**. -/
theorem map_swsgWeightedAvg_le {H : Type*} [AddCommGroup H] [Module ℝ H] {X : Set H} {f : H → ℝ}
    (hf : ConvexOn ℝ X f) {w : ℕ → ℝ} {z : ℕ → H} {S : Finset ℕ} (hS : S.Nonempty)
    (hw : ∀ t ∈ S, 0 < w t) (hz : ∀ t ∈ S, z t ∈ X) :
    f (swsgWeightedAvg w z S) ≤ (∑ t ∈ S, w t)⁻¹ * ∑ t ∈ S, w t * f (z t) := by
  set W : ℝ := ∑ t ∈ S, w t; have hW : 0 < W := Finset.sum_pos hw hS
  rw [swsgWeightedAvg_of_sum_ne_zero z hW.ne', Finset.smul_sum,
    Finset.sum_congr rfl fun t _ ↦ show W⁻¹ • (w t • z t) = (w t / W) • z t by
      rw [smul_smul, inv_mul_eq_div]]
  refine (hf.map_sum_le (fun t ht ↦ div_nonneg (hw t ht).le hW.le)
    (by rw [← Finset.sum_div, div_self hW.ne']) hz).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [smul_eq_mul, div_eq_inv_mul, mul_assoc]

/-- **Ergodic constraint feasibility**: `f₂ (swsgWeightedAvg w z F) ≤ tol` when `F.Nonempty`. -/
theorem map_swsgWeightedAvg_swsgFeasibleSteps_le {H : Type*} [AddCommGroup H] [Module ℝ H]
    {X : Set H} {f₂ : H → ℝ} (hf₂ : ConvexOn ℝ X f₂) {tol : ℝ} {w : ℕ → ℝ} {z : ℕ → H} {T : ℕ}
    (hF : (swsgFeasibleSteps f₂ tol z T).Nonempty)
    (hw : ∀ t ∈ swsgFeasibleSteps f₂ tol z T, 0 < w t)
    (hz : ∀ t ∈ swsgFeasibleSteps f₂ tol z T, z t ∈ X) :
    f₂ (swsgWeightedAvg w z (swsgFeasibleSteps f₂ tol z T)) ≤ tol := by
  have hW : 0 < ∑ t ∈ swsgFeasibleSteps f₂ tol z T, w t := Finset.sum_pos hw hF
  have hsum : ∑ t ∈ swsgFeasibleSteps f₂ tol z T, w t * f₂ (z t) ≤
      (∑ t ∈ swsgFeasibleSteps f₂ tol z T, w t) * tol := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun t ht ↦
      mul_le_mul_of_nonneg_left (mem_swsgFeasibleSteps_iff.mp ht).2 (hw t ht).le
  exact (map_swsgWeightedAvg_le hf₂ hF hw hz).trans
    ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW.le)).trans_eq
      (inv_mul_cancel_left₀ hW.ne' tol))

/-! ### 2. Centered proximal-regularizer subgradient boundedness (diameter-free) -/

section ProximalBoundedness
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Diameter-free iterate radius bound under centered proximal regularization**. -/
theorem norm_swsgTraj_sub_center_le {X : Set H} {f₂ : H → ℝ} {tol reg G : ℝ} {η : ℕ → ℝ}
    {g₁ g₂ ξ : ℕ → H} {xRef : H} (hxRef : xRef ∈ X) (hreg : 0 < reg)
    (hη_nonneg : ∀ t, 0 ≤ reg * η t) (hη_le : ∀ t, reg * η t ≤ 1)
    (hζ : ∀ t, swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ xRef) g₁ g₂ t =
      ξ t + reg • (swsgTraj X f₂ tol η g₁ g₂ xRef t - xRef))
    (hξ : ∀ t, ‖ξ t‖ ≤ G) (t : ℕ) :
    ‖swsgTraj X f₂ tol η g₁ g₂ xRef t - xRef‖ ≤ G / reg := by
  set z := swsgTraj X f₂ tol η g₁ g₂ xRef
  induction t with
  | zero => simpa [z] using div_nonneg ((norm_nonneg (ξ 0)).trans (hξ 0)) hreg.le
  | succ m ih =>
    have hηm : 0 ≤ η m := nonneg_of_mul_nonneg_right (hη_nonneg m) hreg
    have h1m : 0 ≤ 1 - reg * η m := sub_nonneg.mpr (hη_le m)
    have hproj : ‖z (m + 1) - xRef‖ ≤ ‖z m - η m • swsgActiveDir f₂ tol z g₁ g₂ m - xRef‖ := by
      simpa [z, swsgActiveDir_def] using norm_swsgStep_sub_le f₂ tol (η m) (z m) (g₁ m) (g₂ m) hxRef
    rw [show z m - η m • swsgActiveDir f₂ tol z g₁ g₂ m - xRef =
      (1 - reg * η m) • (z m - xRef) - η m • ξ m by rw [hζ m]; module] at hproj
    calc ‖z (m + 1) - xRef‖
        ≤ (1 - reg * η m) * ‖z m - xRef‖ + η m * ‖ξ m‖ := by
          simpa [norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hηm] using
            hproj.trans (norm_sub_le _ _)
      _ ≤ (1 - reg * η m) * (G / reg) + η m * G :=
          add_le_add (mul_le_mul_of_nonneg_left ih h1m) (mul_le_mul_of_nonneg_left (hξ m) hηm)
      _ = G / reg := by field_simp [hreg.ne']; ring

/-- **Diameter-free `2 * G` active subgradient bound under centered proximal regularization**. -/
theorem norm_swsgActiveDir_le_two_mul {X : Set H} {f₂ : H → ℝ} {tol reg G : ℝ} {η : ℕ → ℝ}
    {g₁ g₂ ξ : ℕ → H} {xRef : H} (hxRef : xRef ∈ X) (hreg : 0 < reg)
    (hη_nonneg : ∀ t, 0 ≤ reg * η t) (hη_le : ∀ t, reg * η t ≤ 1)
    (hζ : ∀ t, swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ xRef) g₁ g₂ t =
      ξ t + reg • (swsgTraj X f₂ tol η g₁ g₂ xRef t - xRef))
    (hξ : ∀ t, ‖ξ t‖ ≤ G) (t : ℕ) :
    ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ xRef) g₁ g₂ t‖ ≤ 2 * G := by
  have hrad := norm_swsgTraj_sub_center_le hxRef hreg hη_nonneg hη_le hζ hξ t
  rw [hζ t]; refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_of_nonneg hreg.le]
  exact (add_le_add (hξ t) (mul_le_mul_of_nonneg_left hrad hreg.le)).trans_eq
    (by field_simp [hreg.ne']; ring)

/-- Two-branch proximal-regularization bound (`gᵢ t = ξᵢ t + reg • (z t - xRef)`, `‖ξᵢ t‖ ≤ G`). -/
theorem norm_swsgTraj_and_activeDir_le_of_proxReg {X : Set H} {f₂ : H → ℝ} {tol reg G : ℝ}
    {η : ℕ → ℝ} {g₁ g₂ ξ₁ ξ₂ : ℕ → H} {xRef : H} (hxRef : xRef ∈ X) (hreg : 0 < reg)
    (hη_nonneg : ∀ t, 0 ≤ reg * η t) (hη_le : ∀ t, reg * η t ≤ 1)
    (hg₁ : ∀ t, g₁ t = ξ₁ t + reg • (swsgTraj X f₂ tol η g₁ g₂ xRef t - xRef))
    (hg₂ : ∀ t, g₂ t = ξ₂ t + reg • (swsgTraj X f₂ tol η g₁ g₂ xRef t - xRef))
    (hξ₁ : ∀ t, ‖ξ₁ t‖ ≤ G) (hξ₂ : ∀ t, ‖ξ₂ t‖ ≤ G) (t : ℕ) :
    ‖swsgTraj X f₂ tol η g₁ g₂ xRef t - xRef‖ ≤ G / reg ∧
      ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ xRef) g₁ g₂ t‖ ≤ 2 * G := by
  set z := swsgTraj X f₂ tol η g₁ g₂ xRef
  let ξ : ℕ → H := fun s ↦ if f₂ (z s) ≤ tol then ξ₁ s else ξ₂ s
  have hζ : ∀ s, swsgActiveDir f₂ tol z g₁ g₂ s = ξ s + reg • (z s - xRef) := fun s ↦ by
    dsimp only [swsgActiveDir, ξ]; split_ifs <;> [exact hg₁ s; exact hg₂ s]
  have hξ : ∀ s, ‖ξ s‖ ≤ G := fun s ↦ by dsimp only [ξ]; split_ifs <;> [exact hξ₁ s; exact hξ₂ s]
  exact ⟨norm_swsgTraj_sub_center_le hxRef hreg hη_nonneg hη_le hζ hξ t,
    norm_swsgActiveDir_le_two_mul hxRef hreg hη_nonneg hη_le hζ hξ t⟩
end ProximalBoundedness

/-! ### 3. Strong subgradients, Lyapunov telescoping, and convergence rates -/

section StrongSubgradSeminormed
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `μ`-strong subgradient membership of `g` for `f` relative to `X` at `x`:
`∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y`. -/
@[expose] def IsStrongSubgradOn (X : Set E) (μ : ℝ) (f : E → ℝ) (x g : E) : Prop :=
  ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y

theorem isStrongSubgradOn_def (X : Set E) (μ : ℝ) (f : E → ℝ) (x g : E) :
    IsStrongSubgradOn X μ f x g = ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := rfl

@[grind =] theorem isStrongSubgradOn_iff {X : Set E} {μ : ℝ} {f : E → ℝ} {x g : E} :
    IsStrongSubgradOn X μ f x g ↔
      ∀ y ∈ X, f x + ⟪g, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := Iff.rfl

@[grind =] theorem isStrongSubgradOn_zero_iff {X : Set E} {f : E → ℝ} {x g : E}
    (hx : x ∈ X) : IsStrongSubgradOn X 0 f x g ↔ g ∈ subdiffOn X f x := by
  rw [isStrongSubgradOn_iff, mem_subdiffOn_iff hx]; simp

theorem isStrongSubgradOn_zero_of_mem_hilbertSubdiff {X : Set E} {f : E → ℝ} {x g : E}
    (hg : g ∈ hilbertSubdiff f x) : IsStrongSubgradOn X 0 f x g :=
  fun y _ ↦ by simpa using mem_hilbertSubdiff_iff.mp hg y

theorem IsStrongSubgradOn.mono_modulus {X : Set E} {μ₁ μ₂ : ℝ} {f : E → ℝ} {x g : E}
    (hμ : μ₁ ≤ μ₂) (hg : IsStrongSubgradOn X μ₂ f x g) : IsStrongSubgradOn X μ₁ f x g :=
  fun y hy ↦ by nlinarith [hg y hy, sq_nonneg ‖y - x‖]

theorem IsStrongSubgradOn.mono_set {X Y : Set E} {μ : ℝ} {f : E → ℝ} {x g : E} (hXY : X ⊆ Y)
    (hg : IsStrongSubgradOn Y μ f x g) : IsStrongSubgradOn X μ f x g := fun y hy ↦ hg y (hXY hy)

/-- Quadratic-shift subdifferential equivalence at `x ∈ X`. -/
theorem isStrongSubgradOn_iff_sub_mem_subdiffOn {X : Set E} {μ : ℝ} {f : E → ℝ} {x g : E}
    (hx : x ∈ X) (x₀ : E) : IsStrongSubgradOn X μ f x g ↔
      g - μ • (x - x₀) ∈ subdiffOn X (fun z ↦ f z - (μ / 2) * ‖z - x₀‖ ^ 2) x := by
  rw [isStrongSubgradOn_iff, mem_subdiffOn_iff hx]; refine forall₂_congr fun y _ ↦ ?_
  rw [show y - x₀ = (x - x₀) + (y - x) by abel, norm_add_sq_real, inner_sub_left,
    real_inner_smul_left]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem isStrongSubgradOn_add_smul_iff {X : Set E} {μ : ℝ} {f : E → ℝ} {x ξ : E} (hx : x ∈ X)
    (x₀ : E) : IsStrongSubgradOn X μ f x (ξ + μ • (x - x₀)) ↔
      ξ ∈ subdiffOn X (fun z ↦ f z - (μ / 2) * ‖z - x₀‖ ^ 2) x := by
  simpa [add_sub_cancel_right] using
    isStrongSubgradOn_iff_sub_mem_subdiffOn (μ := μ) (f := f) (g := ξ + μ • (x - x₀)) hx x₀

theorem isStrongSubgradOn_add_half_norm_sub_sq {X : Set E} {reg : ℝ} {f₀ : E → ℝ} {x ξ : E}
    (hx : x ∈ X) (xRef : E) (hξ : ξ ∈ subdiffOn X f₀ x) :
    IsStrongSubgradOn X reg (fun z ↦ f₀ z + (reg / 2) * ‖z - xRef‖ ^ 2) x (ξ + reg • (x - xRef)) :=
  by rw [isStrongSubgradOn_add_smul_iff hx xRef]; simpa [add_sub_cancel_right] using hξ
end StrongSubgradSeminormed

section StrongSubgradNormed
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma convexOn_add_inner_const {X : Set E} {g : E → ℝ} (hg : ConvexOn ℝ X g) (v : E)
    (c : ℝ) : ConvexOn ℝ X (fun z ↦ g z + ⟪v, z⟫_ℝ + c) := by
  refine ⟨hg.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h := hg.2 hx hy ha hb hab; simp only [smul_eq_mul] at h ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [show (a + b) * c = c by rw [hab, one_mul]]

/-- Centered characterization of `StrongConvexOn` on an inner product space. -/
theorem strongConvexOn_iff_convexOn_sub_norm_sub_sq {X : Set E} {μ : ℝ} {f : E → ℝ} (x₀ : E) :
    StrongConvexOn X μ f ↔ ConvexOn ℝ X (fun z ↦ f z - (μ / 2) * ‖z - x₀‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hshift : ∀ z : E, f z - (μ / 2) * ‖z - x₀‖ ^ 2 =
      (f z - (μ / 2) * ‖z‖ ^ 2) + ⟪μ • x₀, z⟫_ℝ + (-(μ / 2) * ‖x₀‖ ^ 2) := fun z ↦ by
    rw [norm_sub_sq_real, real_inner_smul_left, real_inner_comm x₀ z]; ring
  have hshift' : ∀ z : E, f z - (μ / 2) * ‖z‖ ^ 2 =
      (f z - (μ / 2) * ‖z - x₀‖ ^ 2) + ⟪-(μ • x₀), z⟫_ℝ + ((μ / 2) * ‖x₀‖ ^ 2) := fun z ↦ by
    rw [hshift z, inner_neg_left]; ring
  exact ⟨fun h ↦ (funext hshift) ▸ convexOn_add_inner_const h (μ • x₀) (-(μ / 2) * ‖x₀‖ ^ 2),
    fun h ↦ (funext hshift') ▸ convexOn_add_inner_const h (-(μ • x₀)) ((μ / 2) * ‖x₀‖ ^ 2)⟩

/-- Existence of a `μ`-strong subgradient at every `x ∈ X` on convex `X` implies
`StrongConvexOn X μ f`. -/
theorem strongConvexOn_of_exists_isStrongSubgradOn {X : Set E} {μ : ℝ} {f : E → ℝ}
    (hX : Convex ℝ X) (hsub : ∀ x ∈ X, ∃ g, IsStrongSubgradOn X μ f x g) :
    StrongConvexOn X μ f := by
  rw [strongConvexOn_iff_convexOn_sub_norm_sub_sq (0 : E)]
  refine ⟨hX, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set w : E := a • x + b • y; have hw : w ∈ X := hX hx hy ha hb hab
  obtain ⟨g, hg⟩ := hsub w hw
  have hmem :=
    (mem_subdiffOn_iff hw).mp ((isStrongSubgradOn_iff_sub_mem_subdiffOn hw (0 : E)).mp hg)
  have hinner : a * ⟪g - μ • (w - 0), x - w⟫_ℝ + b * ⟪g - μ • (w - 0), y - w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      show a • (x - w) + b • (y - w) = w - (a + b) • w by dsimp [w]; module, hab, one_smul,
      sub_self, inner_zero_right]
  have hw_comb : a * (f w - (μ / 2) * ‖w - 0‖ ^ 2) + b * (f w - (μ / 2) * ‖w - 0‖ ^ 2) =
      f w - (μ / 2) * ‖w - 0‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (hmem x hx) ha, mul_le_mul_of_nonneg_left (hmem y hy) hb]
end StrongSubgradNormed

section LyapunovAndRates

/-- Standard Polyak/Lan strongly convex step-size schedule `η_t = 2 / (μ * (t + 2))`. -/
@[expose] noncomputable def swsgStandardStepsize (μ : ℝ) (t : ℕ) : ℝ := 2 / (μ * ((t : ℝ) + 2))

theorem swsgStandardStepsize_def (μ : ℝ) (t : ℕ) :
    swsgStandardStepsize μ t = 2 / (μ * ((t : ℝ) + 2)) := rfl

theorem swsgStandardStepsize_pos {μ : ℝ} (hμ : 0 < μ) (t : ℕ) : 0 < swsgStandardStepsize μ t := by
  rw [swsgStandardStepsize_def]; positivity

/-- Jia–Grimmer damped strongly convex step-size schedule
`η_t = 2 / (μ * (t + 2) + c * μ / (t + 1))`. -/
@[expose] noncomputable def swsgJiaGrimmerStepsize (μ c : ℝ) (t : ℕ) : ℝ :=
  2 / (μ * ((t : ℝ) + 2) + c * μ / ((t : ℝ) + 1))

theorem swsgJiaGrimmerStepsize_def (μ c : ℝ) (t : ℕ) :
    swsgJiaGrimmerStepsize μ c t = 2 / (μ * ((t : ℝ) + 2) + c * μ / ((t : ℝ) + 1)) := rfl

@[simp, grind =] theorem swsgJiaGrimmerStepsize_zero_eq (μ : ℝ) (t : ℕ) :
    swsgJiaGrimmerStepsize μ 0 t = swsgStandardStepsize μ t := by
  simp [swsgJiaGrimmerStepsize_def, swsgStandardStepsize_def]

theorem swsgJiaGrimmerStepsize_pos {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) (t : ℕ) :
    0 < swsgJiaGrimmerStepsize μ c t := by
  rw [swsgJiaGrimmerStepsize_def]
  exact div_pos zero_lt_two (add_pos_of_pos_of_nonneg (by positivity) (by positivity))

/-- Uniform AM-GM step-size damping bound for `swsgJiaGrimmerStepsize` (`0 < μ`, `0 < c`). -/
theorem mul_swsgJiaGrimmerStepsize_le {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) (t : ℕ) :
    0 < μ * swsgJiaGrimmerStepsize μ c t ∧
      μ * swsgJiaGrimmerStepsize μ c t ≤ 2 / (2 * Real.sqrt c + 1) ∧
      μ * swsgJiaGrimmerStepsize μ c t ≤ 1 / Real.sqrt c := by
  set u : ℝ := (t : ℝ) + 1
  set s : ℝ := Real.sqrt c
  have hu : 0 < u := by dsimp [u]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hc
  have hle_amgm : μ * swsgJiaGrimmerStepsize μ c t ≤ 2 / (2 * s + 1) := by
    rw [swsgJiaGrimmerStepsize_def, show (t : ℝ) + 2 = u + 1 by dsimp [u]; ring, mul_div_assoc',
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hc_eq : c = s ^ 2 := (Real.sq_sqrt hc.le).symm
    have hdiff : 2 * (μ * (u + 1) + c * μ / u) - μ * 2 * (2 * s + 1) =
        2 * μ * ((u - s) ^ 2 / u) := by
      rw [hc_eq]; field_simp [hu.ne']; ring
    exact sub_nonneg.mp (hdiff ▸ by positivity)
  refine ⟨mul_pos hμ (swsgJiaGrimmerStepsize_pos hμ hc.le t), hle_amgm, ?_⟩
  exact hle_amgm.trans (by rw [div_le_div_iff₀ (by positivity) hs]; linarith)

/-- Exact Lyapunov telescoping identity `B_t = A_{t + 1}` for `swsgJiaGrimmerStepsize`. -/
theorem swsgJiaGrimmer_lyapunov_coeff_succ {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) (t : ℕ) :
    ((t : ℝ) + 1) * (1 / (2 * swsgJiaGrimmerStepsize μ c t) - μ / 2) =
        μ * (t : ℝ) * ((t : ℝ) + 1) / 4 + (c / 4) * μ ∧
      ((t : ℝ) + 1) / (2 * swsgJiaGrimmerStepsize μ c t) =
        (((t + 1 : ℕ) : ℝ) + 1) * (1 / (2 * swsgJiaGrimmerStepsize μ c (t + 1)) - μ / 2) := by
  have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
  have ht2 : ((t : ℝ) + 2) ≠ 0 := by positivity
  have hinv : ∀ s : ℕ, 1 / (2 * swsgJiaGrimmerStepsize μ c s) =
      (μ * ((s : ℝ) + 2) + c * μ / ((s : ℝ) + 1)) / 4 := fun s ↦ by
    have hden : μ * ((s : ℝ) + 2) + c * μ / ((s : ℝ) + 1) ≠ 0 :=
      (add_pos_of_pos_of_nonneg (by positivity) (by positivity)).ne'
    rw [swsgJiaGrimmerStepsize_def]; field_simp [hden]; ring
  refine ⟨by rw [hinv t]; field_simp [ht1]; ring, ?_⟩
  rw [div_eq_mul_one_div ((t : ℝ) + 1), hinv t, hinv (t + 1)]; push_cast; field_simp [ht1, ht2]
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **One-step projected strong-subgradient Lyapunov inequality**. -/
theorem metricProj_strongSubgrad_step_le {X : Set H} {μ η : ℝ} {f : H → ℝ} {z ζ y : H}
    (hy : y ∈ X) (hη : 0 < η) (hsub : IsStrongSubgradOn X μ f z ζ) :
    f z - f y ≤ (1 / (2 * η) - μ / 2) * ‖z - y‖ ^ 2 -
      (1 / (2 * η)) * ‖metricProj X (z - η • ζ) - y‖ ^ 2 + (η / 2) * ‖ζ‖ ^ 2 := by
  set p := metricProj X (z - η • ζ)
  have hproj : ‖p - y‖ ≤ ‖(z - y) - η • ζ‖ := by
    rw [show (z - y) - η • ζ = z - η • ζ - y by abel]
    simpa [p, metricProj_eq_self hy, dist_eq_norm] using
      (lipschitzWith_one_metricProj X).dist_le_mul (z - η • ζ) y
  have hin : ⟪z - y, ζ⟫_ℝ = -⟪ζ, y - z⟫_ℝ := by rw [real_inner_comm, ← inner_neg_right, neg_sub]
  have hsq : ‖p - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 + 2 * η * ⟪ζ, y - z⟫_ℝ + η ^ 2 * ‖ζ‖ ^ 2 := by
    refine (sq_le_sq' (by linarith [norm_nonneg (p - y)]) hproj).trans_eq ?_
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le, mul_pow, hin]
    ring
  have hdiv : (1 / (2 * η)) * ‖p - y‖ ^ 2 ≤
      (1 / (2 * η)) * ‖z - y‖ ^ 2 + ⟪ζ, y - z⟫_ℝ + (η / 2) * ‖ζ‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp [hη.ne'])
  have hsg := hsub y hy; rw [norm_sub_rev y z] at hsg; linarith

/-- **One-step switching subgradient Lyapunov inequality**. -/
theorem swsg_one_step_lyapunov {X : Set H} {f₁ f₂ : H → ℝ} {tol μ : ℝ} {η : ℕ → ℝ}
    {g₁ g₂ : ℕ → H} {z₀ y : H} {t : ℕ} (hy : y ∈ X) (hη : 0 < η t)
    (hg₁ : f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) ≤ tol →
      IsStrongSubgradOn X μ f₁ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) (g₁ t))
    (hg₂ : ¬ f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) ≤ tol →
      IsStrongSubgradOn X μ f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) (g₂ t)) :
    (if f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) ≤ tol then f₁ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) - f₁ y
      else f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) - f₂ y) ≤
      (1 / (2 * η t) - μ / 2) * ‖swsgTraj X f₂ tol η g₁ g₂ z₀ t - y‖ ^ 2 -
        (1 / (2 * η t)) * ‖swsgTraj X f₂ tol η g₁ g₂ z₀ (t + 1) - y‖ ^ 2 +
        (η t / 2) * ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) g₁ g₂ t‖ ^ 2 := by
  rw [swsgTraj_succ_eq_metricProj]; split_ifs with hfeas
  · rw [swsgActiveDir_of_le g₁ g₂ hfeas]; exact metricProj_strongSubgrad_step_le hy hη (hg₁ hfeas)
  · rw [show swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) g₁ g₂ t = g₂ t from
      ite_eq_right hfeas]
    exact metricProj_strongSubgrad_step_le hy hη (hg₂ hfeas)

private lemma sum_range_sub_le_init (u : ℕ → ℝ) (hu0 : 0 ≤ u 0) (T : ℕ) (huT : 0 ≤ u T) :
    ∑ t ∈ Finset.range T, (u t - u (t + 1)) ≤ u 0 := by
  rcases T with _ | m
  · simpa using hu0
  · have htel : ∀ k, ∑ t ∈ Finset.range (k + 1), (u t - u (t + 1)) = u 0 - u (k + 1) := fun k ↦ by
      induction k with | zero => simp | succ r ihr => rw [Finset.sum_range_succ, ihr]; ring
    linarith [htel m]

private lemma sum_range_add_one (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) = (T : ℝ) * ((T : ℝ) + 1) / 2 := by
  induction T with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_swsg_partition_eq {E : Type*} (f₁ f₂ : E → ℝ) (tol : ℝ) (w : ℕ → ℝ) (z : ℕ → E)
    (y : E) (T : ℕ) :
    (∑ t ∈ swsgFeasibleSteps f₂ tol z T, w t * (f₁ (z t) - f₁ y)) +
      (∑ t ∈ swsgInfeasibleSteps f₂ tol z T, w t * (f₂ (z t) - f₂ y)) =
      ∑ t ∈ Finset.range T,
        w t * (if f₂ (z t) ≤ tol then f₁ (z t) - f₁ y else f₂ (z t) - f₂ y) := by
  rw [← sum_swsgFeasibleSteps_add_sum_swsgInfeasibleSteps f₂ tol z T]; congr 1
  · exact Finset.sum_congr rfl fun t ht ↦ by simp [(mem_swsgFeasibleSteps_iff.mp ht).2]
  · exact Finset.sum_congr rfl fun t ht ↦ by simp [not_le.mpr (mem_swsgInfeasibleSteps_iff.mp ht).2]

/-- **Telescoped strongly convex SwSG Lyapunov inequality (`swsgJiaGrimmerStepsize`)**. -/
theorem swsg_telescoped_jiaGrimmer {X : Set H} {f₁ f₂ : H → ℝ} {tol μ c M : ℝ} {g₁ g₂ : ℕ → H}
    {z₀ y : H} {T : ℕ} (hy : y ∈ X) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀)
      T, IsStrongSubgradOn X μ f₁ (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t)
        (g₁ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) T,
      IsStrongSubgradOn X μ f₂ (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t) (g₂ t))
    (hM : ∀ t < T, ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀)
      g₁ g₂ t‖ ≤ M) :
    (∑ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) T,
        ((t : ℝ) + 1) * (f₁ (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t) - f₁ y)) +
      (∑ t ∈ swsgInfeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) T,
        ((t : ℝ) + 1) * (f₂ (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t) - f₂ y)) ≤
      (c / 4) * μ * ‖z₀ - y‖ ^ 2 + (M ^ 2 / μ) * (T : ℝ) := by
  set η := swsgJiaGrimmerStepsize μ c; set z := swsgTraj X f₂ tol η g₁ g₂ z₀
  let A : ℕ → ℝ := fun s ↦ μ * (s : ℝ) * ((s : ℝ) + 1) / 4 + (c / 4) * μ
  let u : ℕ → ℝ := fun s ↦ A s * ‖z s - y‖ ^ 2
  rw [sum_swsg_partition_eq]
  have hterm : ∀ t ∈ Finset.range T,
      ((t : ℝ) + 1) * (if f₂ (z t) ≤ tol then f₁ (z t) - f₁ y else f₂ (z t) - f₂ y) ≤
        (u t - u (t + 1)) + M ^ 2 / μ := fun t ht ↦ by
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hmul := mul_le_mul_of_nonneg_left
      (swsg_one_step_lyapunov (η := η) (z₀ := z₀) hy (swsgJiaGrimmerStepsize_pos hμ hc t)
        (fun hle ↦ hg₁ t (mem_swsgFeasibleSteps_iff.mpr ⟨ht_lt, hle⟩))
        (fun hnle ↦ hg₂ t (mem_swsgInfeasibleSteps_iff.mpr ⟨ht_lt, not_le.mp hnle⟩)))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    obtain ⟨hA_eq, hB_eq⟩ := swsgJiaGrimmer_lyapunov_coeff_succ hμ hc t
    have hη_le : η t ≤ 2 / (μ * ((t : ℝ) + 2)) := div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (le_add_of_nonneg_right (by positivity))
    have hwt_η : ((t : ℝ) + 1) * (η t / 2) ≤ 1 / μ := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hη_le zero_le_two)
        (by positivity)).trans ?_
      rw [show ((t : ℝ) + 1) * ((2 / (μ * ((t : ℝ) + 2))) / 2) =
        ((t : ℝ) + 1) / (μ * ((t : ℝ) + 2)) by ring, div_le_div_iff₀ (by positivity) hμ]
      nlinarith
    have hζ_sq : ‖swsgActiveDir f₂ tol z g₁ g₂ t‖ ^ 2 ≤ M ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (swsgActiveDir f₂ tol z g₁ g₂ t), hM t ht_lt])
        (hM t ht_lt)
    have hquad : ((t : ℝ) + 1) * (η t / 2) * ‖swsgActiveDir f₂ tol z g₁ g₂ t‖ ^ 2 ≤ M ^ 2 / μ :=
      (mul_le_mul_of_nonneg_right hwt_η (sq_nonneg _)).trans
        ((mul_le_mul_of_nonneg_left hζ_sq (by positivity)).trans_eq (one_div_mul_eq_div μ (M ^ 2)))
    have hB' : ((t : ℝ) + 1) / (2 * swsgJiaGrimmerStepsize μ c t) = A (t + 1) := by
      dsimp only [A]; linarith [hB_eq, (swsgJiaGrimmer_lyapunov_coeff_succ hμ hc (t + 1)).1]
    have hAB : ((t : ℝ) + 1) * ((1 / (2 * η t) - μ / 2) * ‖z t - y‖ ^ 2 -
        (1 / (2 * η t)) * ‖z (t + 1) - y‖ ^ 2) = u t - u (t + 1) := by
      dsimp only [u]; rw [← hB']; dsimp only [A, η]; rw [← hA_eq]; ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have htel := sum_range_sub_le_init u (by dsimp [u, A]; positivity) T (by dsimp [u, A]; positivity)
  rw [show u 0 = (c / 4) * μ * ‖z₀ - y‖ ^ 2 by dsimp [u, A, z]; simp] at htel
  linarith [show (T : ℝ) * (M ^ 2 / μ) = (M ^ 2 / μ) * (T : ℝ) by ring]

/-- **Telescoped strongly convex SwSG Lyapunov inequality (`swsgStandardStepsize`)**. -/
theorem swsg_telescoped_standard {X : Set H} {f₁ f₂ : H → ℝ} {tol μ M : ℝ} {g₁ g₂ : ℕ → H}
    {z₀ y : H} {T : ℕ} (hy : y ∈ X) (hμ : 0 < μ)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀) T,
      IsStrongSubgradOn X μ f₁ (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀ t) (g₁ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀) T,
      IsStrongSubgradOn X μ f₂ (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀ t) (g₂ t))
    (hM : ∀ t < T, ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀)
      g₁ g₂ t‖ ≤ M) :
    (∑ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀) T,
        ((t : ℝ) + 1) * (f₁ (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀ t) - f₁ y)) +
      (∑ t ∈ swsgInfeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀) T,
        ((t : ℝ) + 1) * (f₂ (swsgTraj X f₂ tol (swsgStandardStepsize μ) g₁ g₂ z₀ t) - f₂ y)) ≤
      (M ^ 2 / μ) * (T : ℝ) := by
  have heq : swsgJiaGrimmerStepsize μ 0 = swsgStandardStepsize μ :=
    funext (swsgJiaGrimmerStepsize_zero_eq μ)
  simpa only [heq, zero_div, zero_mul, zero_add] using
    swsg_telescoped_jiaGrimmer (c := 0) (z₀ := z₀) (g₁ := g₁) (g₂ := g₂) hy hμ le_rfl
      (by simpa only [heq] using hg₁) (by simpa only [heq] using hg₂) (by simpa only [heq] using hM)

/-- **General weighted SwSG ergodic extraction certificate**. -/
theorem swsg_feasible_ergodic_of_weighted_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {f₁ f₂ : E → ℝ} {tol : ℝ} {w : ℕ → ℝ} {z : ℕ → E} {y : E} {T : ℕ}
    (hf₁ : ConvexOn ℝ X f₁) (hf₂ : ConvexOn ℝ X f₂) (hz_mem : ∀ t < T, z t ∈ X)
    (hf₂y : f₂ y ≤ 0) (hT : 1 ≤ T) (htol : 0 < tol) (hw : ∀ t < T, 0 < w t)
    (hsum : (∑ t ∈ swsgFeasibleSteps f₂ tol z T, w t * (f₁ (z t) - f₁ y)) +
      (∑ t ∈ swsgInfeasibleSteps f₂ tol z T, w t * (f₂ (z t) - f₂ y)) ≤
      tol * ∑ t ∈ Finset.range T, w t) :
    let F := swsgFeasibleSteps f₂ tol z T
    let zBar := swsgWeightedAvg w z F
    F.Nonempty ∧ zBar ∈ X ∧ f₂ zBar ≤ tol ∧ f₁ zBar - f₁ y ≤ tol := by
  dsimp only; set F := swsgFeasibleSteps f₂ tol z T; set I := swsgInfeasibleSteps f₂ tol z T
  have hpart_w := sum_swsgFeasibleSteps_add_sum_swsgInfeasibleSteps f₂ tol z T w
  have hF_ne : F.Nonempty := by
    by_contra hF_empty; rw [Finset.not_nonempty_iff_eq_empty] at hF_empty
    have hI_eq : I = Finset.range T := by
      simpa [F, I, hF_empty] using swsgFeasibleSteps_union_swsgInfeasibleSteps f₂ tol z T
    have hstrict : ∑ t ∈ I, w t * tol < ∑ t ∈ I, w t * (f₂ (z t) - f₂ y) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, hI_eq ▸ Finset.mem_range.mpr (by omega)⟩ fun t ht ↦ by
        obtain ⟨ht_lt, hgt⟩ := mem_swsgInfeasibleSteps_iff.mp ht
        exact mul_lt_mul_of_pos_left (by linarith) (hw t ht_lt)
    rw [← Finset.sum_mul, hI_eq] at hstrict
    rw [hF_empty, Finset.sum_empty, zero_add, hI_eq] at hsum
    linarith [show (∑ t ∈ Finset.range T, w t) * tol = tol * ∑ t ∈ Finset.range T, w t by ring]
  have hwF : ∀ t ∈ F, 0 < w t := fun t ht ↦ hw t (mem_swsgFeasibleSteps_iff.mp ht).1
  have hzF : ∀ t ∈ F, z t ∈ X := fun t ht ↦ hz_mem t (mem_swsgFeasibleSteps_iff.mp ht).1
  have hWF : 0 < ∑ t ∈ F, w t := Finset.sum_pos hwF hF_ne
  have hI_lb : tol * ∑ t ∈ I, w t ≤ ∑ t ∈ I, w t * (f₂ (z t) - f₂ y) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t ht ↦ by
      obtain ⟨ht_lt, hgt⟩ := mem_swsgInfeasibleSteps_iff.mp ht; nlinarith [hw t ht_lt]
  have hF_ub : ∑ t ∈ F, w t * (f₁ (z t) - f₁ y) ≤ tol * ∑ t ∈ F, w t := by
    linarith [show tol * ∑ t ∈ Finset.range T, w t = tol * ∑ t ∈ F, w t + tol * ∑ t ∈ I, w t by
      rw [← hpart_w]; ring]
  refine ⟨hF_ne, swsgWeightedAvg_mem_of_sum_pos hf₁.1 (fun t ht ↦ (hwF t ht).le) hWF hzF,
    map_swsgWeightedAvg_swsgFeasibleSteps_le hf₂ hF_ne hwF hzF, ?_⟩
  refine (sub_le_sub_right (map_swsgWeightedAvg_le hf₁ hF_ne hwF hzF) _).trans ?_
  rw [show (∑ t ∈ F, w t)⁻¹ * ∑ t ∈ F, w t * f₁ (z t) - f₁ y =
    (∑ t ∈ F, w t)⁻¹ * ∑ t ∈ F, w t * (f₁ (z t) - f₁ y) by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; field_simp [hWF.ne']]
  exact (mul_le_mul_of_nonneg_left hF_ub (inv_nonneg.mpr hWF.le)).trans_eq (by field_simp [hWF.ne'])

/-- **Strongly convex SwSG feasible-output convergence theorem**. -/
theorem swsg_stronglyConvex_convergence {X : Set H} {f₁ f₂ : H → ℝ} {tol μ c M : ℝ}
    {g₁ g₂ : ℕ → H} {z₀ y : H} {T : ℕ} (hclosed : IsClosed X) (hf₁ : ConvexOn ℝ X f₁)
    (hf₂ : ConvexOn ℝ X f₂) (hz₀ : z₀ ∈ X) (hy : y ∈ X) (hf₂y : f₂ y ≤ 0) (hμ : 0 < μ)
    (hc : 0 ≤ c) (htol : 0 < tol) (hT : 1 ≤ T)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀)
      T, IsStrongSubgradOn X μ f₁ (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t)
        (g₁ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) T,
      IsStrongSubgradOn X μ f₂ (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t) (g₂ t))
    (hM : ∀ t < T, ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀)
      g₁ g₂ t‖ ≤ M)
    (hbudget : (c / 4) * μ * ‖z₀ - y‖ ^ 2 + (M ^ 2 / μ) * (T : ℝ) ≤
      (tol * (T : ℝ) * ((T : ℝ) + 1)) / 2) :
    let z := swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀
    let F := swsgFeasibleSteps f₂ tol z T
    let zBar := swsgWeightedAvg (fun t ↦ (t : ℝ) + 1) z F
    F.Nonempty ∧ zBar ∈ X ∧ f₂ zBar ≤ tol ∧ f₁ zBar - f₁ y ≤ tol := by
  dsimp only; have htel := swsg_telescoped_jiaGrimmer hy hμ hc hg₁ hg₂ hM
  refine swsg_feasible_ergodic_of_weighted_sum_le hf₁ hf₂
    (fun t _ ↦ swsgTraj_mem hclosed hf₁.1 f₂ tol _ g₁ g₂ hz₀ t) hf₂y hT htol
    (fun t _ ↦ by positivity) ?_
  rw [sum_range_add_one]; linarith

/-- **General Jia–Grimmer sample-complexity corollary** for arbitrary `c ≥ 0` and active-direction
norm bound `M`. -/
theorem swsg_jiaGrimmer_convergence {X : Set H} {f₁ f₂ : H → ℝ} {tol μ c M D : ℝ}
    {g₁ g₂ : ℕ → H} {z₀ y : H} {T : ℕ} (hclosed : IsClosed X) (hf₁ : ConvexOn ℝ X f₁)
    (hf₂ : ConvexOn ℝ X f₂) (hz₀ : z₀ ∈ X) (hy : y ∈ X) (hf₂y : f₂ y ≤ 0) (hμ : 0 < μ)
    (hc : 0 ≤ c) (htol : 0 < tol) (hT : 1 ≤ T) (hD : ‖z₀ - y‖ ≤ D)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) T,
      IsStrongSubgradOn X μ f₁
        (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t) (g₁ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) T,
      IsStrongSubgradOn X μ f₂
        (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀ t) (g₂ t))
    (hM : ∀ t < T, ‖swsgActiveDir f₂ tol
      (swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀) g₁ g₂ t‖ ≤ M)
    (hT_ge : max (4 * M ^ 2 / (μ * tol)) (Real.sqrt (c * μ * D ^ 2 / tol)) ≤ (T : ℝ)) :
    let z := swsgTraj X f₂ tol (swsgJiaGrimmerStepsize μ c) g₁ g₂ z₀
    let F := swsgFeasibleSteps f₂ tol z T
    let zBar := swsgWeightedAvg (fun t ↦ (t : ℝ) + 1) z F
    F.Nonempty ∧ zBar ∈ X ∧ f₂ zBar ≤ tol ∧ f₁ zBar - f₁ y ≤ tol := by
  obtain ⟨hT₁, hT₂⟩ := max_le_iff.mp hT_ge
  have hD_sq : ‖z₀ - y‖ ^ 2 ≤ D ^ 2 := sq_le_sq' (by linarith [norm_nonneg (z₀ - y)]) hD
  have hsq₂ : c * μ * D ^ 2 / tol ≤ (T : ℝ) ^ 2 := by
    have h := sq_le_sq' (by linarith [Real.sqrt_nonneg (c * μ * D ^ 2 / tol)]) hT₂
    rwa [Real.sq_sqrt (by positivity)] at h
  have hterm₁ : (c / 4) * μ * ‖z₀ - y‖ ^ 2 ≤ (tol / 4) * (T : ℝ) ^ 2 := by
    have hD_mul : (c / 4) * μ * ‖z₀ - y‖ ^ 2 ≤ (c / 4) * μ * D ^ 2 :=
      mul_le_mul_of_nonneg_left hD_sq (by positivity)
    linarith [(div_le_iff₀ htol).mp hsq₂]
  have hT_nn : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  have hM_le : M ^ 2 / μ ≤ (tol / 4) * (T : ℝ) := by
    rw [div_le_iff₀ hμ]
    linarith [(div_le_iff₀ (mul_pos hμ htol)).mp hT₁]
  have hterm₂ : (M ^ 2 / μ) * (T : ℝ) ≤ (tol / 4) * (T : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_right hM_le hT_nn).trans_eq (by ring)
  exact swsg_stronglyConvex_convergence hclosed hf₁ hf₂ hz₀ hy hf₂y hμ hc htol hT hg₁ hg₂ hM
    (by nlinarith [mul_nonneg htol.le hT_nn])

/-- **Convex (`μ = 0`) step-weighted SwSG telescoping inequality**. -/
theorem swsg_convex_step_weighted_le {X : Set H} {f₁ f₂ : H → ℝ} {tol : ℝ} {η : ℕ → ℝ}
    {g₁ g₂ : ℕ → H} {z₀ y : H} {T : ℕ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hz₀ : z₀ ∈ X) (hy : y ∈ X) (hη : ∀ t < T, 0 ≤ η t)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) T,
      g₁ t ∈ subdiffOn X f₁ (swsgTraj X f₂ tol η g₁ g₂ z₀ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) T,
      g₂ t ∈ subdiffOn X f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t)) :
    (∑ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) T,
        η t * (f₁ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) - f₁ y)) +
      (∑ t ∈ swsgInfeasibleSteps f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) T,
        η t * (f₂ (swsgTraj X f₂ tol η g₁ g₂ z₀ t) - f₂ y)) ≤
      (1 / 2) * ‖z₀ - y‖ ^ 2 + (1 / 2) * ∑ t ∈ Finset.range T,
        (η t) ^ 2 * ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) g₁ g₂ t‖ ^ 2 := by
  set z := swsgTraj X f₂ tol η g₁ g₂ z₀; rw [sum_swsg_partition_eq]
  have hstep : ∀ t ∈ Finset.range T,
      2 * (η t * (if f₂ (z t) ≤ tol then f₁ (z t) - f₁ y else f₂ (z t) - f₂ y)) ≤
        (‖z t - y‖ ^ 2 - ‖z (t + 1) - y‖ ^ 2) +
          (η t) ^ 2 * ‖swsgActiveDir f₂ tol z g₁ g₂ t‖ ^ 2 := fun t ht ↦ by
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hzt : z t ∈ X := swsgTraj_mem hclosed hconv f₂ tol η g₁ g₂ hz₀ t
    rcases eq_or_lt_of_le (hη t ht_lt) with h0 | hpos
    · have hz_eq : z (t + 1) = z t := by
        change swsgTraj X f₂ tol η g₁ g₂ z₀ (t + 1) = z t
        rw [swsgTraj_succ_eq_metricProj, ← h0, zero_smul, sub_zero]; exact metricProj_eq_self hzt
      rw [← h0, hz_eq]; simp
    · have hlyap := swsg_one_step_lyapunov (μ := 0) (η := η) (z₀ := z₀) hy hpos
        (fun hle ↦ (isStrongSubgradOn_zero_iff hzt).mpr
          (hg₁ t (mem_swsgFeasibleSteps_iff.mpr ⟨ht_lt, hle⟩)))
        (fun hnle ↦ (isStrongSubgradOn_zero_iff hzt).mpr
          (hg₂ t (mem_swsgInfeasibleSteps_iff.mpr ⟨ht_lt, not_le.mp hnle⟩)))
      have hmul := mul_le_mul_of_nonneg_left hlyap (by positivity : 0 ≤ 2 * η t)
      rw [show (2 * η t) * ((1 / (2 * η t) - 0 / 2) * ‖z t - y‖ ^ 2 -
          (1 / (2 * η t)) * ‖z (t + 1) - y‖ ^ 2 +
          (η t / 2) * ‖swsgActiveDir f₂ tol z g₁ g₂ t‖ ^ 2) =
        (‖z t - y‖ ^ 2 - ‖z (t + 1) - y‖ ^ 2) +
          (η t) ^ 2 * ‖swsgActiveDir f₂ tol z g₁ g₂ t‖ ^ 2 by field_simp [hpos.ne']; ring] at hmul
      linarith
  have hsum := Finset.sum_le_sum hstep; rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have htel := sum_range_sub_le_init (fun s ↦ ‖z s - y‖ ^ 2) (sq_nonneg _) T (sq_nonneg _)
  have hz0 : ‖z 0 - y‖ ^ 2 = ‖z₀ - y‖ ^ 2 := rfl; linarith

/-- **Convex (`μ = 0`) optimal constant step-size (`η = D / (M * √T)`) sum bound**. -/
theorem swsg_convex_constStepsize_sum_le {X : Set H} {f₁ f₂ : H → ℝ} {tol M D : ℝ}
    {g₁ g₂ : ℕ → H} {z₀ y : H} {T : ℕ} (hclosed : IsClosed X) (hconv : Convex ℝ X)
    (hz₀ : z₀ ∈ X) (hy : y ∈ X) (hM_pos : 0 < M) (hD_pos : 0 < D) (hT : 1 ≤ T) (hD : ‖z₀ - y‖ ≤ D)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) T,
      g₁ t ∈ subdiffOn X f₁ (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) T,
      g₂ t ∈ subdiffOn X f₂ (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀ t))
    (hM : ∀ t < T, ‖swsgActiveDir f₂ tol
      (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) g₁ g₂ t‖ ≤ M) :
    ((∑ t ∈ swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) T,
        (f₁ (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀ t) - f₁ y)) +
      (∑ t ∈ swsgInfeasibleSteps f₂ tol
        (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) T,
        (f₂ (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀ t) - f₂ y))) / (T : ℝ) ≤
      M * D / Real.sqrt T := by
  set η₀ : ℝ := D / (M * Real.sqrt T)
  have hT_pos : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hη₀_pos : 0 < η₀ := div_pos hD_pos (mul_pos hM_pos hsT_pos)
  have hstep := swsg_convex_step_weighted_le (η := fun _ ↦ η₀) hclosed hconv hz₀ hy
    (fun _ _ ↦ hη₀_pos.le) hg₁ hg₂
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add] at hstep
  have hD_sq : ‖z₀ - y‖ ^ 2 ≤ D ^ 2 := sq_le_sq' (by linarith [norm_nonneg (z₀ - y)]) hD
  have hζ_sum : ∑ t ∈ Finset.range T,
      η₀ ^ 2 * ‖swsgActiveDir f₂ tol (swsgTraj X f₂ tol (fun _ ↦ η₀) g₁ g₂ z₀) g₁ g₂ t‖ ^ 2 ≤
      (T : ℝ) * (η₀ ^ 2 * M ^ 2) :=
    (Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left
      (sq_le_sq' (by linarith [norm_nonneg (swsgActiveDir f₂ tol
        (swsgTraj X f₂ tol (fun _ ↦ η₀) g₁ g₂ z₀) g₁ g₂ t)]) (hM t (Finset.mem_range.mp ht)))
      (sq_nonneg η₀)).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hrhs_eq : (1 / 2) * D ^ 2 + (1 / 2) * ((T : ℝ) * (η₀ ^ 2 * M ^ 2)) = D ^ 2 := by
    dsimp [η₀]; field_simp [hM_pos.ne', hsT_pos.ne']; rw [Real.sq_sqrt hT_pos.le]; ring
  rw [div_le_iff₀ hT_pos, show M * D / Real.sqrt T * (T : ℝ) = D ^ 2 / η₀ by
    dsimp [η₀]; field_simp [hM_pos.ne', hD_pos.ne', hsT_pos.ne']; rw [Real.sq_sqrt hT_pos.le],
    le_div_iff₀ hη₀_pos, mul_comm]; linarith

/-- **Convex (`μ = 0`) constant step-size feasible-output convergence (`O(M^2 D^2 / tol^2)`)**. -/
theorem swsg_convex_constStepsize_convergence {X : Set H} {f₁ f₂ : H → ℝ} {tol M D : ℝ}
    {g₁ g₂ : ℕ → H} {z₀ y : H} {T : ℕ} (hclosed : IsClosed X) (hf₁ : ConvexOn ℝ X f₁)
    (hf₂ : ConvexOn ℝ X f₂) (hz₀ : z₀ ∈ X) (hy : y ∈ X) (hf₂y : f₂ y ≤ 0) (hM_pos : 0 < M)
    (hD_pos : 0 < D) (hT : 1 ≤ T) (hD : ‖z₀ - y‖ ≤ D) (htol_ge : M * D / Real.sqrt T ≤ tol)
    (hg₁ : ∀ t ∈ swsgFeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) T,
      g₁ t ∈ subdiffOn X f₁ (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀ t))
    (hg₂ : ∀ t ∈ swsgInfeasibleSteps f₂ tol
      (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) T,
      g₂ t ∈ subdiffOn X f₂ (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀ t))
    (hM : ∀ t < T, ‖swsgActiveDir f₂ tol
      (swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀) g₁ g₂ t‖ ≤ M) :
    let z := swsgTraj X f₂ tol (fun _ ↦ D / (M * Real.sqrt T)) g₁ g₂ z₀
    let F := swsgFeasibleSteps f₂ tol z T
    let zBar := swsgWeightedAvg (fun _ ↦ (1 : ℝ)) z F
    F.Nonempty ∧ zBar ∈ X ∧ f₂ zBar ≤ tol ∧ f₁ zBar - f₁ y ≤ tol := by
  dsimp only; have hT_pos : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have htol_pos : 0 < tol :=
    (div_pos (mul_pos hM_pos hD_pos) (Real.sqrt_pos.mpr hT_pos)).trans_le htol_ge
  have hsum_le := (div_le_iff₀ hT_pos).mp
    ((swsg_convex_constStepsize_sum_le hclosed hf₁.1 hz₀ hy hM_pos hD_pos hT hD hg₁ hg₂ hM).trans
      htol_ge)
  refine swsg_feasible_ergodic_of_weighted_sum_le hf₁ hf₂
    (fun t _ ↦ swsgTraj_mem hclosed hf₁.1 f₂ tol _ g₁ g₂ hz₀ t) hf₂y hT htol_pos
    (fun _ _ ↦ zero_lt_one) ?_
  simpa [Finset.sum_const, Finset.card_range] using hsum_le
end LyapunovAndRates

/-! ### 4. Non-vacuity switching trajectories and hypothesis-sharpness witnesses -/

section Witnesses

private noncomputable def fin2SwitchTraj (X : Set (EuclideanSpace ℝ (Fin 2)))
    (f₂ : EuclideanSpace ℝ (Fin 2) → ℝ) (e₀ e₁ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | t + 1 => swsgStep X f₂ (1 / 4) 1 (fin2SwitchTraj X f₂ e₀ e₁ t)
      (fin2SwitchTraj X f₂ e₀ e₁ t - (e₀ + e₁)) (fin2SwitchTraj X f₂ e₀ e₁ t + e₀)

/-- **2D (`EuclideanSpace ℝ (Fin 2)`) switching trajectory witness** on `closedBall 0 4 ≠ univ`. -/
theorem exists_swsgTraj_switching_fin2 :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g₁ g₂ : ℕ → EuclideanSpace ℝ (Fin 2)),
      let z := swsgTraj X f₂ (1 / 4) (fun _ ↦ 1) g₁ g₂ 0
      X ≠ Set.univ ∧ IsClosed X ∧ Convex ℝ X ∧ StrongConvexOn X 1 f₁ ∧ StrongConvexOn X 1 f₂ ∧
        (∀ t, IsStrongSubgradOn X 1 f₁ (z t) (g₁ t) ∧ IsStrongSubgradOn X 1 f₂ (z t) (g₂ t)) ∧
        0 ∈ swsgFeasibleSteps f₂ (1 / 4) z 2 ∧ 1 ∈ swsgInfeasibleSteps f₂ (1 / 4) z 2 ∧
        z 0 ≠ z 1 ∧ z 1 ≠ z 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 4
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -⟪e₀ + e₁, x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪e₀, x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2 - 1 / 4
  have hsg₁ : ∀ x, IsStrongSubgradOn X 1 f₁ x (x - (e₀ + e₁)) := fun x y _ ↦ by
    dsimp [f₁]; rw [norm_sub_sq_real, real_inner_comm x y, inner_sub_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have hsg₂ : ∀ x, IsStrongSubgradOn X 1 f₂ x (x + e₀) := fun x y _ ↦ by
    dsimp [f₂]; rw [norm_sub_sq_real, real_inner_comm x y, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hsum_sq : ‖e₀ + e₁‖ ^ 2 = 2 := by rw [norm_add_sq_real, he₀_norm, he₁_norm, he₀₁]; norm_num
  have hsum_mem : e₀ + e₁ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (e₀ + e₁), show ‖e₀ + e₁‖ ^ 2 ≤ (4 : ℝ) ^ 2 by rw [hsum_sq]; norm_num]
  have hneg_mem : -e₀ ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀_norm]; norm_num
  have hX_ne : X ≠ Set.univ := fun heq ↦ by
    have h5 : (5 : ℝ) • e₀ ∈ X := heq ▸ mem_univ _
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀_norm] at h5; norm_num at h5
  let zRec := fin2SwitchTraj X f₂ e₀ e₁
  have hz_eq : zRec = swsgTraj X f₂ (1 / 4) (fun _ ↦ 1)
      (fun t ↦ zRec t - (e₀ + e₁)) (fun t ↦ zRec t + e₀) 0 := eq_swsgTraj_iff.mpr ⟨rfl, fun _ ↦ rfl⟩
  have hf₂0 : f₂ 0 ≤ 1 / 4 := by dsimp [f₂]; simp
  have hz1 : zRec 1 = e₀ + e₁ := by
    change swsgStep X f₂ (1 / 4) 1 0 (0 - (e₀ + e₁)) (0 + e₀) = e₀ + e₁
    rw [swsgStep_of_le _ _ _ _ hf₂0,
      show (0 : EuclideanSpace ℝ (Fin 2)) - (1 : ℝ) • (0 - (e₀ + e₁)) = e₀ + e₁ by module,
      metricProj_eq_self hsum_mem]
  have hf₂1 : 1 / 4 < f₂ (e₀ + e₁) := by
    dsimp [f₂]; rw [inner_add_right, real_inner_self_eq_norm_sq, he₀_norm, he₀₁, hsum_sq]; norm_num
  have hz2 : zRec 2 = -e₀ := by
    change swsgStep X f₂ (1 / 4) 1 (zRec 1) (zRec 1 - (e₀ + e₁)) (zRec 1 + e₀) = -e₀
    rw [hz1, swsgStep_of_gt _ _ _ _ hf₂1, one_smul,
      show e₀ + e₁ - (e₀ + e₁ + e₀) = -e₀ by abel, metricProj_eq_self hneg_mem]
  refine ⟨X, f₁, f₂, fun t ↦ zRec t - (e₀ + e₁), fun t ↦ zRec t + e₀, ?_⟩
  dsimp only; rw [← hz_eq]
  refine ⟨hX_ne, Metric.isClosed_closedBall, convex_closedBall 0 4,
    strongConvexOn_of_exists_isStrongSubgradOn (convex_closedBall 0 4) (fun x _ ↦ ⟨_, hsg₁ x⟩),
    strongConvexOn_of_exists_isStrongSubgradOn (convex_closedBall 0 4) (fun x _ ↦ ⟨_, hsg₂ x⟩),
    fun t ↦ ⟨hsg₁ (zRec t), hsg₂ (zRec t)⟩, mem_swsgFeasibleSteps_iff.mpr ⟨by omega, hf₂0⟩,
    mem_swsgInfeasibleSteps_iff.mpr ⟨by omega, by rwa [hz1]⟩, fun h01 ↦ ?_, fun h12 ↦ ?_⟩
  · have hsq : ‖zRec 1‖ ^ 2 = 2 := by rw [hz1, hsum_sq]
    rw [← h01, show zRec 0 = 0 from rfl] at hsq; simp at hsq
  · have hdiff : ‖zRec 1 - zRec 2‖ ^ 2 = 5 := by
      rw [hz1, hz2, show e₀ + e₁ - -e₀ = (2 : ℝ) • e₀ + e₁ by module, norm_add_sq_real,
        real_inner_smul_left, he₀₁, norm_smul, he₀_norm, he₁_norm]; norm_num
    rw [h12, sub_self, norm_zero] at hdiff; norm_num at hdiff

/-- **1D (`ℝ`) switching trajectory witness** on `X = [-2, 2]`. -/
theorem exists_swsgTraj_switching_real :
    let X : Set ℝ := Set.Icc (-2) 2
    let f₂ : ℝ → ℝ := fun x ↦ x + (1 / 2) * x ^ 2 - 1 / 4
    let g₁ : ℕ → ℝ := fun t ↦ if t = 0 then -1 else 0
    let g₂ : ℕ → ℝ := fun _ ↦ 2
    let z := swsgTraj X f₂ (1 / 4) (fun _ ↦ 1) g₁ g₂ 0
    0 ∈ swsgFeasibleSteps f₂ (1 / 4) z 2 ∧ 1 ∈ swsgInfeasibleSteps f₂ (1 / 4) z 2 ∧
      z 1 = 1 ∧ z 2 = -1 ∧
      swsgWeightedAvg (fun t ↦ (t : ℝ) + 1) z (swsgFeasibleSteps f₂ (1 / 4) z 2) = 0 := by
  dsimp only
  set X : Set ℝ := Set.Icc (-2) 2; set f₂ : ℝ → ℝ := fun x ↦ x + (1 / 2) * x ^ 2 - 1 / 4
  let g₁ : ℕ → ℝ := fun t ↦ if t = 0 then -1 else 0; let g₂ : ℕ → ℝ := fun _ ↦ 2
  set z := swsgTraj X f₂ (1 / 4) (fun _ ↦ 1) g₁ g₂ 0
  have hf₂0 : f₂ 0 ≤ 1 / 4 := by dsimp [f₂]; norm_num
  have hz1 : z 1 = 1 := by
    change swsgStep X f₂ (1 / 4) 1 0 (g₁ 0) (g₂ 0) = 1
    rw [swsgStep_of_le _ _ _ _ hf₂0]; simpa [g₁] using metricProj_eq_self (by simp [X]; norm_num)
  have hf₂1 : 1 / 4 < f₂ (z 1) := by rw [hz1]; dsimp [f₂]; norm_num
  have hz2 : z 2 = -1 := by
    change swsgStep X f₂ (1 / 4) 1 (z 1) (g₁ 1) (g₂ 1) = -1
    rw [swsgStep_of_gt _ _ _ _ hf₂1, hz1,
      show (1 : ℝ) - (1 : ℝ) • g₂ 1 = -1 by dsimp [g₂]; norm_num]
    exact metricProj_eq_self (by simp [X]; norm_num)
  have hF_eq : swsgFeasibleSteps f₂ (1 / 4) z 2 = {0} := by
    ext t; rw [mem_swsgFeasibleSteps_iff, Finset.mem_singleton]
    refine ⟨fun ⟨ht, hle⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨by omega, hf₂0⟩⟩
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> [rfl; linarith]
  refine ⟨mem_swsgFeasibleSteps_iff.mpr ⟨by omega, hf₂0⟩,
    mem_swsgInfeasibleSteps_iff.mpr ⟨by omega, hf₂1⟩, hz1, hz2, ?_⟩
  rw [hF_eq, swsgWeightedAvg_def]; simp [z]

/-- **Sharpness of `0 < tol` when `min_X f₂ = 0`**: `swsgFeasibleSteps` is empty for `tol < 0`. -/
theorem swsgFeasibleSteps_eq_empty_of_tol_lt_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Set H} {f₂ : H → ℝ} {tol : ℝ}
    (hclosed : IsClosed X) (hconv : Convex ℝ X) {z₀ : H} (hz₀ : z₀ ∈ X)
    (hf₂_nonneg : ∀ x ∈ X, 0 ≤ f₂ x) (htol : tol < 0) (η : ℕ → ℝ) (g₁ g₂ : ℕ → H) (T : ℕ) :
    swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol η g₁ g₂ z₀) T = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro t ht
  linarith [(mem_swsgFeasibleSteps_iff.mp ht).2,
    hf₂_nonneg _ (swsgTraj_mem hclosed hconv f₂ tol η g₁ g₂ hz₀ t)]

/-- Concrete sharpness witness on `X = [0, ∞)` with `f₂ x = x ^ 2 / 2` (`min_X f₂ = f₂ 0 = 0`). -/
theorem exists_empty_swsgFeasibleSteps_of_neg_tol :
    let X : Set ℝ := Set.Ici 0
    let f₂ : ℝ → ℝ := fun x ↦ (1 / 2) * x ^ 2
    IsClosed X ∧ Convex ℝ X ∧ StrongConvexOn X 1 f₂ ∧ (0 : ℝ) ∈ X ∧ IsMinOn f₂ X 0 ∧ f₂ 0 = 0 ∧
      ∀ tol < 0, ∀ (η : ℕ → ℝ) (g₁ g₂ : ℕ → ℝ) (T : ℕ),
        swsgFeasibleSteps f₂ tol (swsgTraj X f₂ tol η g₁ g₂ 0) T = ∅ := by
  dsimp only
  have hsc : StrongConvexOn (Set.Ici (0 : ℝ)) 1 (fun x : ℝ ↦ (1 / 2) * x ^ 2) := by
    rw [strongConvexOn_iff_convex]
    simpa [Real.norm_eq_abs, sq_abs] using convexOn_const (0 : ℝ) (convex_Ici (0 : ℝ))
  refine ⟨isClosed_Ici, convex_Ici 0, hsc, Set.mem_Ici.mpr le_rfl,
    fun x _ ↦ by dsimp; nlinarith [sq_nonneg x], by norm_num, fun tol htol η g₁ g₂ T ↦ ?_⟩
  exact swsgFeasibleSteps_eq_empty_of_tol_lt_zero isClosed_Ici (convex_Ici 0)
    (Set.mem_Ici.mpr le_rfl) (fun x _ ↦ by positivity) htol η g₁ g₂ T
end Witnesses

end PaperLib.Optimization
