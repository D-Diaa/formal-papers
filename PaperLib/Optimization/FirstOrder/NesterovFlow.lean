/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.Convex.Strong

/-!
# Critical Nesterov Accelerated Gradient ODE: Lyapunov Decay, Energy Identity, and Global Flow

Continuous-time theory for the critical Su–Boyd–Candès Nesterov accelerated gradient ODE
$\ddot{X}(t) + \frac{3}{t}\dot{X}(t) + g(X(t)) = 0$ ($t > 0$) with $X(0) = X_0$, $\dot{X}(0) = 0$:
classical solutions (`PaperLib.Optimization.IsCriticalNesterovFlowSol`), Lyapunov decay and
$O(1/t^2)$ convergence (`PaperLib.Optimization.nesterovLyapunov`), kinetic-potential energy
identity (`PaperLib.Optimization.nesterovKineticEnergy`), and Volterra/Picard global
well-posedness (`PaperLib.Optimization.nesterovVolterraStep`).

## Main declarations

- `PaperLib.Optimization.IsCriticalNesterovFlowSol`,
  `PaperLib.Optimization.isCriticalNesterovFlowSol_def`,
  `PaperLib.Optimization.isCriticalNesterovFlowSol_iff`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.continuousOn`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.continuousOn_deriv`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.zero_eq`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.hasDerivWithinAt_zero`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.deriv_zero_eq`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.hasDerivAt`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.hasDerivWithinAt`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.hasDerivAt_deriv`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.ode_eq`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.integral_eq`.
- `PaperLib.Optimization.nesterovLyapunov`, `PaperLib.Optimization.nesterovLyapunov_def`,
  `PaperLib.Optimization.nesterovLyapunov_zero`,
  `PaperLib.Optimization.hasDerivAt_nesterovLyapunov`,
  `PaperLib.Optimization.antitoneOn_nesterovLyapunov`,
  `PaperLib.Optimization.nesterovLyapunov_le`,
  `PaperLib.Optimization.sub_le_of_isCriticalNesterovFlowSol`,
  `PaperLib.Optimization.norm_anchor_le_of_isCriticalNesterovFlowSol`,
  `PaperLib.Optimization.norm_sub_le_of_isCriticalNesterovFlowSol`,
  `PaperLib.Optimization.mul_norm_deriv_le_of_isCriticalNesterovFlowSol`.
- `PaperLib.Optimization.nesterovKineticEnergy`,
  `PaperLib.Optimization.nesterovKineticEnergy_def`,
  `PaperLib.Optimization.nesterovKineticEnergy_zero`,
  `PaperLib.Optimization.hasDerivAt_nesterovKineticEnergy`,
  `PaperLib.Optimization.integral_mul_norm_deriv_sq_eq`,
  `PaperLib.Optimization.nesterovKineticEnergy_le`.
- `PaperLib.Optimization.nesterovVolterraStep`,
  `PaperLib.Optimization.nesterovVolterraStep_def`,
  `PaperLib.Optimization.nesterovVolterraStep_zero`,
  `PaperLib.Optimization.continuousOn_nesterovVolterraStep`,
  `PaperLib.Optimization.continuousOn_nesterovVolterraStep_Ici`,
  `PaperLib.Optimization.norm_iterate_nesterovVolterraStep_sub_le`,
  `PaperLib.Optimization.IsCriticalNesterovFlowSol.eq_nesterovVolterraStep`,
  `PaperLib.Optimization.isCriticalNesterovFlowSol_of_eq_nesterovVolterraStep`,
  `PaperLib.Optimization.isCriticalNesterovFlowSol_iff_eq_nesterovVolterraStep`,
  `PaperLib.Optimization.eqOn_Ici_of_isCriticalNesterovFlowSol_of_lipschitzWith`,
  `PaperLib.Optimization.existsUnique_isCriticalNesterovFlowSol_of_lipschitzWith`.
-/

public section

open Filter intervalIntegral MeasureTheory Set
open scoped Topology InnerProductSpace NNReal

namespace PaperLib.Optimization

/-! ### 1. Global Classical Solutions of the Critical Nesterov Flow -/

section SolutionDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global $C^1([0, \infty); E) \cap C^2((0, \infty); E)$ solution predicate for the critical
Nesterov ODE $\ddot{X}(t) + \frac{3}{t}\dot{X}(t) + g(X(t)) = 0$ ($t > 0$) with `X 0 = X₀` and
`deriv X 0 = 0`. -/
def IsCriticalNesterovFlowSol (g : E → E) (X : ℝ → E) (X₀ : E) : Prop :=
  ContinuousOn X (Ici 0) ∧ ContinuousOn (deriv X) (Ici 0) ∧ X 0 = X₀ ∧
    HasDerivWithinAt X 0 (Ici 0) 0 ∧ deriv X 0 = 0 ∧
    (∀ t > 0, HasDerivAt X (deriv X t) t) ∧
    (∀ t > 0, HasDerivAt (deriv X) (-(3 / t) • deriv X t - g (X t)) t)

/-- Definitional equality for `PaperLib.Optimization.IsCriticalNesterovFlowSol`. -/
theorem isCriticalNesterovFlowSol_def (g : E → E) (X : ℝ → E) (X₀ : E) :
    IsCriticalNesterovFlowSol g X X₀ =
      (ContinuousOn X (Ici 0) ∧ ContinuousOn (deriv X) (Ici 0) ∧ X 0 = X₀ ∧
        HasDerivWithinAt X 0 (Ici 0) 0 ∧ deriv X 0 = 0 ∧
        (∀ t > 0, HasDerivAt X (deriv X t) t) ∧
        (∀ t > 0, HasDerivAt (deriv X) (-(3 / t) • deriv X t - g (X t)) t)) := by rfl

/-- Logical characterization of `PaperLib.Optimization.IsCriticalNesterovFlowSol`. -/
@[grind =]
theorem isCriticalNesterovFlowSol_iff {g : E → E} {X : ℝ → E} {X₀ : E} :
    IsCriticalNesterovFlowSol g X X₀ ↔
      ContinuousOn X (Ici 0) ∧ ContinuousOn (deriv X) (Ici 0) ∧ X 0 = X₀ ∧
        HasDerivWithinAt X 0 (Ici 0) 0 ∧ deriv X 0 = 0 ∧
        (∀ t > 0, HasDerivAt X (deriv X t) t) ∧
        (∀ t > 0, HasDerivAt (deriv X) (-(3 / t) • deriv X t - g (X t)) t) := Iff.rfl

namespace IsCriticalNesterovFlowSol

variable {g : E → E} {X : ℝ → E} {X₀ : E}

/-- Continuity of `X` on `[0, ∞)`. -/
theorem continuousOn (hX : IsCriticalNesterovFlowSol g X X₀) : ContinuousOn X (Ici 0) := hX.1

/-- Continuity of `deriv X` on `[0, ∞)`. -/
theorem continuousOn_deriv (hX : IsCriticalNesterovFlowSol g X X₀) :
    ContinuousOn (deriv X) (Ici 0) := hX.2.1

/-- Initial position `X 0 = X₀`. -/
theorem zero_eq (hX : IsCriticalNesterovFlowSol g X X₀) : X 0 = X₀ := hX.2.2.1

/-- Right-hand derivative `0` at `t = 0`. -/
theorem hasDerivWithinAt_zero (hX : IsCriticalNesterovFlowSol g X X₀) :
    HasDerivWithinAt X 0 (Ici 0) 0 := hX.2.2.2.1

/-- Vanishing initial velocity `deriv X 0 = 0`. -/
theorem deriv_zero_eq (hX : IsCriticalNesterovFlowSol g X X₀) : deriv X 0 = 0 := hX.2.2.2.2.1

/-- Differentiability of `X` at every `t > 0`. -/
theorem hasDerivAt (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt X (deriv X t) t := hX.2.2.2.2.2.1 t ht

/-- Differentiability of `X` within `[0, ∞)` at every `t ≥ 0`. -/
theorem hasDerivWithinAt (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt X (deriv X t) (Ici 0) t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [hX.deriv_zero_eq] using hX.hasDerivWithinAt_zero
  · exact (hX.hasDerivAt ht_pos).hasDerivWithinAt

/-- Second-order ODE derivative relation for `deriv X` at every `t > 0`. -/
theorem hasDerivAt_deriv (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv X) (-(3 / t) • deriv X t - g (X t)) t := hX.2.2.2.2.2.2 t ht

/-- Pointwise second-order ODE $\ddot{X}(t) + \frac{3}{t}\dot{X}(t) + g(X(t)) = 0$ for `t > 0`. -/
theorem ode_eq (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 < t) :
    deriv (deriv X) t + (3 / t) • deriv X t + g (X t) = 0 := by
  rw [(hX.hasDerivAt_deriv ht).deriv, neg_smul]; abel

/-- Integral representation `X t = X₀ + ∫ s in 0..t, deriv X s` for all `t ≥ 0`. -/
theorem integral_eq [CompleteSpace E] (hX : IsCriticalNesterovFlowSol g X X₀)
    {t : ℝ} (ht : 0 ≤ t) : X t = X₀ + ∫ s in (0 : ℝ)..t, deriv X s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hX.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hX.hasDerivAt hs.1)
    ((hX.continuousOn_deriv.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
  rw [hX.zero_eq] at hftc; exact eq_add_of_sub_eq' hftc.symm

end IsCriticalNesterovFlowSol

end SolutionDefs

/-! ### 2. Lyapunov Functional and $O(1/t^2)$ Convex Convergence -/

section LyapunovDecay

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Su–Boyd–Candès Lyapunov functional
$V(t) = t^2 (f(X(t)) - f(x^*)) + \frac{1}{2} \|2(X(t) - x^*) + t \dot{X}(t)\|^2$. -/
noncomputable def nesterovLyapunov (f : E → ℝ) (xStar : E) (X : ℝ → E) (t : ℝ) : ℝ :=
  t ^ 2 * (f (X t) - f xStar) + (1 / 2 : ℝ) * ‖(2 : ℝ) • (X t - xStar) + t • deriv X t‖ ^ 2

/-- Definitional equality for `PaperLib.Optimization.nesterovLyapunov`. -/
theorem nesterovLyapunov_def (f : E → ℝ) (xStar : E) (X : ℝ → E) (t : ℝ) :
    nesterovLyapunov f xStar X t = t ^ 2 * (f (X t) - f xStar) +
      (1 / 2 : ℝ) * ‖(2 : ℝ) • (X t - xStar) + t • deriv X t‖ ^ 2 := by rfl

/-- Evaluation of `PaperLib.Optimization.nesterovLyapunov` at `t = 0`. -/
@[simp]
theorem nesterovLyapunov_zero (f : E → ℝ) (xStar : E) (X : ℝ → E) :
    nesterovLyapunov f xStar X 0 = 2 * ‖X 0 - xStar‖ ^ 2 := by
  simp only [nesterovLyapunov, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_smul, add_zero, norm_smul, Real.norm_ofNat, mul_pow]; ring

private lemma hasDerivAt_sq_mul_pot {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E}
    {t : ℝ} (ht : 0 < t) (hf : HasFDerivAt f (innerSL ℝ (g (X t))) (X t))
    (hX : IsCriticalNesterovFlowSol g X X₀) :
    HasDerivAt (fun s ↦ s ^ 2 * (f (X s) - f xStar))
      ((2 * t) * (f (X t) - f xStar) + t ^ 2 * ⟪g (X t), deriv X t⟫_ℝ) t := by
  convert (hasDerivAt_pow 2 t).mul (by simpa [innerSL_apply_apply] using
    (hf.comp_hasDerivAt t (hX.hasDerivAt ht)).sub_const (f xStar) :
      HasDerivAt (fun s ↦ f (X s) - f xStar) ⟪g (X t), deriv X t⟫_ℝ t) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]

private lemma hasDerivAt_anchor {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E} {t : ℝ}
    (ht : 0 < t) (hX : IsCriticalNesterovFlowSol g X X₀) :
    HasDerivAt (fun s ↦ (2 : ℝ) • (X s - xStar) + s • deriv X s) (-t • g (X t)) t := by
  convert (((hX.hasDerivAt ht).sub_const xStar).const_smul (2 : ℝ)).add
    ((hasDerivAt_id' t).smul (hX.hasDerivAt_deriv ht)) using 1
  rw [one_smul, smul_sub, smul_smul, mul_neg, mul_div_cancel₀ 3 ht.ne', neg_smul]; module

/-- Exact time derivative of `PaperLib.Optimization.nesterovLyapunov` along a critical Nesterov
flow solution for `t > 0`. -/
theorem hasDerivAt_nesterovLyapunov {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E}
    {t : ℝ} (ht : 0 < t) (hf : HasFDerivAt f (innerSL ℝ (g (X t))) (X t))
    (hX : IsCriticalNesterovFlowSol g X X₀) :
    HasDerivAt (nesterovLyapunov f xStar X)
      (2 * t * (f (X t) - f xStar - ⟪g (X t), X t - xStar⟫_ℝ)) t := by
  refine ((hasDerivAt_sq_mul_pot (xStar := xStar) ht hf hX).add
    ((hasDerivAt_anchor (xStar := xStar) ht hX).norm_sq.const_mul (1 / 2 : ℝ))).congr_deriv ?_
  simp only [inner_add_left, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
    real_inner_comm (X t - xStar) (g (X t)), real_inner_comm (deriv X t) (g (X t))]; ring

/-- Monotonicity (nonincrease) of `PaperLib.Optimization.nesterovLyapunov` on `[0, ∞)` when `f`
is convex and differentiable with Fréchet derivative `innerSL ℝ (g x)`. -/
theorem antitoneOn_nesterovLyapunov {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E}
    (hf_conv : ConvexOn ℝ univ f) (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hX : IsCriticalNesterovFlowSol g X X₀) : AntitoneOn (nesterovLyapunov f xStar X) (Ici 0) := by
  have hV_cont : ContinuousOn (nesterovLyapunov f xStar X) (Ici 0) :=
    ((continuousOn_pow 2).mul (((continuous_iff_continuousAt.mpr fun x ↦
      (hg x).continuousAt).comp_continuousOn hX.continuousOn).sub continuousOn_const)).add
      (continuousOn_const.mul (ContinuousOn.pow
        (((continuousOn_const.smul (hX.continuousOn.sub continuousOn_const)).add
          (continuousOn_id.smul hX.continuousOn_deriv)).norm) 2))
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hV_cont
    (fun t ht ↦ (hasDerivAt_nesterovLyapunov (by rwa [interior_Ici] at ht)
      (hg (X t)) hX).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  rw [interior_Ici] at ht; rw [(hasDerivAt_nesterovLyapunov ht (hg (X t)) hX).deriv]
  have htan := (strongConvexOn_zero.2 hf_conv).add_add_le_of_hasFDerivWithinAt
    (mem_univ (X t)) (mem_univ xStar) (hg (X t)).hasFDerivWithinAt
  simp only [innerSL_apply_apply, zero_div, zero_mul, add_zero] at htan
  rw [← neg_sub (X t) xStar, inner_neg_right] at htan
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_two ht.le) (by linarith)

/-- Uniform upper bound `nesterovLyapunov f xStar X t ≤ 2 * ‖X₀ - xStar‖ ^ 2` for all `t ≥ 0`. -/
theorem nesterovLyapunov_le {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E}
    (hf_conv : ConvexOn ℝ univ f) (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    nesterovLyapunov f xStar X t ≤ 2 * ‖X₀ - xStar‖ ^ 2 := by
  simpa [nesterovLyapunov_zero, hX.zero_eq] using
    antitoneOn_nesterovLyapunov (xStar := xStar) hf_conv hg hX self_mem_Ici ht ht

/-- Optimal $O(1/t^2)$ objective suboptimality rate for critical Nesterov flow solutions on convex
differentiable potentials. -/
theorem sub_le_of_isCriticalNesterovFlowSol {f : E → ℝ} {g : E → E} {xStar : E}
    {X : ℝ → E} {X₀ : E} (hf_conv : ConvexOn ℝ univ f)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hX : IsCriticalNesterovFlowSol g X X₀)
    {t : ℝ} (ht : 0 < t) : f (X t) - f xStar ≤ 2 * ‖X₀ - xStar‖ ^ 2 / t ^ 2 := by
  have hle := nesterovLyapunov_le (xStar := xStar) hf_conv hg hX ht.le
  rw [nesterovLyapunov_def] at hle; rw [le_div_iff₀ (sq_pos_of_pos ht)]
  nlinarith [sq_nonneg ‖(2 : ℝ) • (X t - xStar) + t • deriv X t‖]

/-- Uniform anchor bound `‖(2 : ℝ) • (X t - xStar) + t • deriv X t‖ ≤ 2 * ‖X₀ - xStar‖` for all
`t ≥ 0` when `xStar` minimizes `f`. -/
theorem norm_anchor_le_of_isCriticalNesterovFlowSol {f : E → ℝ} {g : E → E} {xStar : E}
    {X : ℝ → E} {X₀ : E} (hf_conv : ConvexOn ℝ univ f)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hmin : ∀ x, f xStar ≤ f x)
    (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖(2 : ℝ) • (X t - xStar) + t • deriv X t‖ ≤ 2 * ‖X₀ - xStar‖ := by
  have hle := nesterovLyapunov_le (xStar := xStar) hf_conv hg hX ht
  rw [nesterovLyapunov_def] at hle
  have hpot : 0 ≤ t ^ 2 * (f (X t) - f xStar) :=
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (hmin (X t)))
  exact (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2

/-- Trajectory distance bound `‖X t - xStar‖ ≤ ‖X₀ - xStar‖` for all `t ≥ 0` when `xStar`
minimizes `f`. -/
theorem norm_sub_le_of_isCriticalNesterovFlowSol {f : E → ℝ} {g : E → E} {xStar : E}
    {X : ℝ → E} {X₀ : E} (hf_conv : ConvexOn ℝ univ f)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hmin : ∀ x, f xStar ≤ f x)
    (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    ‖X t - xStar‖ ≤ ‖X₀ - xStar‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos; · rw [hX.zero_eq]
  by_cases hzt : X t - xStar = 0; · simp [hzt]
  set u : E := (‖X t - xStar‖)⁻¹ • (X t - xStar)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzt)]
  let ψ : ℝ → ℝ := fun s ↦ ⟪u, s ^ 2 • (X s - xStar)⟫_ℝ - s ^ 2 * ‖X₀ - xStar‖
  have hψ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt ψ
      (⟪u, s • ((2 : ℝ) • (X s - xStar) + s • deriv X s)⟫_ℝ - 2 * s * ‖X₀ - xStar‖) s := by
    intro s hs
    have hsm : HasDerivAt (fun r : ℝ ↦ r ^ 2 • (X r - xStar))
        (s • ((2 : ℝ) • (X s - xStar) + s • deriv X s)) s := by
      convert (hasDerivAt_pow 2 s).smul ((hX.hasDerivAt hs.1).sub_const xStar) using 1; module
    refine (((hasDerivAt_const s u).inner ℝ hsm).sub
      ((hasDerivAt_pow 2 s).mul_const _)).congr_deriv ?_
    simp only [inner_zero_left]; ring
  have hψ_anti : AntitoneOn ψ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      ((continuousOn_const.inner ((continuousOn_pow 2).smul
        ((hX.continuousOn.mono Icc_subset_Ici_self).sub continuousOn_const))).sub
        ((continuousOn_pow 2).mul continuousOn_const))
      (fun s hs ↦
        (hψ_deriv s (by rwa [interior_Icc] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    rw [interior_Icc] at hs; rw [(hψ_deriv s hs).deriv, inner_smul_right]
    have hcs := real_inner_le_norm u ((2 : ℝ) • (X s - xStar) + s • deriv X s)
    rw [hu_norm, one_mul] at hcs
    have hanc := norm_anchor_le_of_isCriticalNesterovFlowSol hf_conv hg hmin hX hs.1.le
    nlinarith [hs.1]
  have hle := hψ_anti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hψt : ψ t = t ^ 2 * ‖X t - xStar‖ - t ^ 2 * ‖X₀ - xStar‖ := by
    simp only [ψ, u, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]
    have hn : ‖X t - xStar‖ ≠ 0 := norm_ne_zero_iff.mpr hzt; field_simp
  rw [show ψ 0 = 0 by simp [ψ], hψt, sub_nonpos] at hle
  exact le_of_mul_le_mul_left hle (sq_pos_of_pos ht_pos)

/-- Scaled velocity bound `t * ‖deriv X t‖ ≤ 4 * ‖X₀ - xStar‖` for all `t ≥ 0` when `xStar`
minimizes `f`. -/
theorem mul_norm_deriv_le_of_isCriticalNesterovFlowSol {f : E → ℝ} {g : E → E} {xStar : E}
    {X : ℝ → E} {X₀ : E} (hf_conv : ConvexOn ℝ univ f)
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hmin : ∀ x, f xStar ≤ f x)
    (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    t * ‖deriv X t‖ ≤ 4 * ‖X₀ - xStar‖ := by
  have hanc := norm_anchor_le_of_isCriticalNesterovFlowSol hf_conv hg hmin hX ht
  have hsub := norm_sub_le_of_isCriticalNesterovFlowSol hf_conv hg hmin hX ht
  calc t * ‖deriv X t‖
      = ‖t • deriv X t‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
    _ = ‖((2 : ℝ) • (X t - xStar) + t • deriv X t) - (2 : ℝ) • (X t - xStar)‖ := by
        congr 1; module
    _ ≤ ‖(2 : ℝ) • (X t - xStar) + t • deriv X t‖ + 2 * ‖X t - xStar‖ := by
        simpa [norm_smul] using norm_sub_le ((2 : ℝ) • (X t - xStar) + t • deriv X t)
          ((2 : ℝ) • (X t - xStar))
    _ ≤ 4 * ‖X₀ - xStar‖ := by linarith

end LyapunovDecay

/-! ### 3. Kinetic-Potential Energy Identity and Uniform Bound -/

section KineticEnergy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Kinetic-potential energy functional
$E_{\mathrm{kin}}(t) = t^2 (f(X(t)) - f(x^*)) + \frac{1}{2} t^2 \|\dot{X}(t)\|^2$. -/
noncomputable def nesterovKineticEnergy (f : E → ℝ) (xStar : E) (X : ℝ → E) (t : ℝ) : ℝ :=
  t ^ 2 * (f (X t) - f xStar) + (1 / 2 : ℝ) * t ^ 2 * ‖deriv X t‖ ^ 2

/-- Definitional equality for `PaperLib.Optimization.nesterovKineticEnergy`. -/
theorem nesterovKineticEnergy_def (f : E → ℝ) (xStar : E) (X : ℝ → E) (t : ℝ) :
    nesterovKineticEnergy f xStar X t =
      t ^ 2 * (f (X t) - f xStar) + (1 / 2 : ℝ) * t ^ 2 * ‖deriv X t‖ ^ 2 := by rfl

/-- Evaluation of `PaperLib.Optimization.nesterovKineticEnergy` at `t = 0`. -/
@[simp]
theorem nesterovKineticEnergy_zero (f : E → ℝ) (xStar : E) (X : ℝ → E) :
    nesterovKineticEnergy f xStar X 0 = 0 := by simp [nesterovKineticEnergy]

/-- Exact time derivative of `PaperLib.Optimization.nesterovKineticEnergy` along a critical
Nesterov flow solution for `t > 0`. -/
theorem hasDerivAt_nesterovKineticEnergy {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E}
    {X₀ : E} {t : ℝ} (ht : 0 < t) (hf : HasFDerivAt f (innerSL ℝ (g (X t))) (X t))
    (hX : IsCriticalNesterovFlowSol g X X₀) :
    HasDerivAt (nesterovKineticEnergy f xStar X)
      (2 * t * (f (X t) - f xStar - ‖deriv X t‖ ^ 2)) t := by
  have hkin : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 * ‖deriv X s‖ ^ 2)
      (((1 / 2 : ℝ) * (2 * t)) * ‖deriv X t‖ ^ 2 + ((1 / 2 : ℝ) * t ^ 2) *
        (2 * ⟪deriv X t, -((3 / t) • deriv X t) - g (X t)⟫_ℝ)) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)).mul
      (hX.hasDerivAt_deriv ht).norm_sq using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, neg_smul]
  refine ((hasDerivAt_sq_mul_pot (xStar := xStar) ht hf hX).add hkin).congr_deriv ?_
  simp only [inner_sub_right, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (deriv X t) (g (X t))]
  have ht0 : t ≠ 0 := ht.ne'; field_simp; ring

/-- Weighted velocity-squared integral identity on `[a, b]` (`0 < a ≤ b`) for critical Nesterov
flow solutions. -/
theorem integral_mul_norm_deriv_sq_eq {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E}
    (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hX : IsCriticalNesterovFlowSol g X X₀)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, t * ‖deriv X t‖ ^ 2 =
      (1 / 2 : ℝ) * (nesterovKineticEnergy f xStar X a - nesterovKineticEnergy f xStar X b) +
        ∫ t in a..b, t * (f (X t) - f xStar) := by
  have hsub_icc : Icc a b ⊆ Ici 0 := fun t ht ↦ (ha.trans_le ht.1).le
  have hint1 : IntervalIntegrable (fun t ↦ t * (f (X t) - f xStar)) volume a b :=
    (continuousOn_id.mul (((continuous_iff_continuousAt.mpr fun x ↦
      (hg x).continuousAt).comp_continuousOn (hX.continuousOn.mono hsub_icc)).sub
      continuousOn_const)).intervalIntegrable_of_Icc hab
  have hint2 : IntervalIntegrable (fun t ↦ t * ‖deriv X t‖ ^ 2) volume a b :=
    (continuousOn_id.mul
      ((hX.continuousOn_deriv.mono hsub_icc).norm.pow 2)).intervalIntegrable_of_Icc hab
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (nesterovKineticEnergy f xStar X)
      (2 * t * (f (X t) - f xStar) - 2 * t * ‖deriv X t‖ ^ 2) t := fun t ht ↦
    (hasDerivAt_nesterovKineticEnergy (ha.trans_le (uIcc_of_le hab ▸ ht).1)
      (hg (X t)) hX).congr_deriv (by ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by simpa only [mul_assoc] using (hint1.const_mul 2).sub (hint2.const_mul 2))
  simp only [intervalIntegral.integral_sub (hint1.const_mul 2) (hint2.const_mul 2),
    intervalIntegral.integral_const_mul, mul_assoc] at hftc
  linarith

/-- Uniform upper bound `nesterovKineticEnergy f xStar X t ≤ 8 * ‖X₀ - xStar‖ ^ 2` for all
`t ≥ 0` when `f` is convex and `xStar` minimizes `f`. -/
theorem nesterovKineticEnergy_le {f : E → ℝ} {g : E → E} {xStar : E} {X : ℝ → E} {X₀ : E}
    (hf_conv : ConvexOn ℝ univ f) (hg : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hmin : ∀ x, f xStar ≤ f x) (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    nesterovKineticEnergy f xStar X t ≤ 8 * ‖X₀ - xStar‖ ^ 2 := by
  have hlyap := nesterovLyapunov_le (xStar := xStar) hf_conv hg hX ht
  have hsub := norm_sub_le_of_isCriticalNesterovFlowSol hf_conv hg hmin hX ht
  have hpot : 0 ≤ t ^ 2 * (f (X t) - f xStar) :=
    mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (hmin (X t)))
  set a : E := (2 : ℝ) • (X t - xStar) + t • deriv X t
  set b : E := (2 : ℝ) • (X t - xStar)
  have h1 : t ^ 2 * ‖deriv X t‖ ^ 2 = ‖a - b‖ ^ 2 := by
    have hab_eq : a - b = t • deriv X t := by simp only [a, b]; module
    rw [hab_eq, norm_smul, Real.norm_of_nonneg ht, mul_pow]
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) (norm_sub_le a b)
  have hb_sq : ‖b‖ ^ 2 = 4 * ‖X t - xStar‖ ^ 2 := by
    rw [show ‖b‖ = 2 * ‖X t - xStar‖ by simp [b, norm_smul]]; ring
  have hsub_sq : ‖X t - xStar‖ ^ 2 ≤ ‖X₀ - xStar‖ ^ 2 := by
    simpa only [sq] using mul_self_le_mul_self (norm_nonneg _) hsub
  change t ^ 2 * (f (X t) - f xStar) + (1 / 2 : ℝ) * ‖a‖ ^ 2 ≤ 2 * ‖X₀ - xStar‖ ^ 2 at hlyap
  rw [nesterovKineticEnergy_def]; nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end KineticEnergy

/-! ### 4. Volterra Integral Formulation, Picard Contraction, and Global Well-Posedness -/

private lemma continuousOn_Ici_of_forall_Icc {E' : Type*} [TopologicalSpace E']
    {φ : ℝ → E'} (h : ∀ T ≥ 0, ContinuousOn φ (Icc 0 T)) : ContinuousOn φ (Ici 0) := fun t ht ↦
  (h (t + 1) (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t,
      fun _ ⟨hs1, hs0⟩ ↦ ⟨hs0, le_of_lt hs1⟩⟩)

section VolterraWellPosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Volterra fixed-point operator for the critical Nesterov flow:
$\mathcal{T}(X)(t) = X_0 - \int_0^t \tau \int_0^1 u^3 g(X(\tau u)) \, du \, d\tau$. -/
noncomputable def nesterovVolterraStep (g : E → E) (X₀ : E) (X : ℝ → E) (t : ℝ) : E :=
  X₀ - ∫ τ in (0 : ℝ)..t, τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))

/-- Definitional equality for `PaperLib.Optimization.nesterovVolterraStep`. -/
theorem nesterovVolterraStep_def (g : E → E) (X₀ : E) (X : ℝ → E) (t : ℝ) :
    nesterovVolterraStep g X₀ X t =
      X₀ - ∫ τ in (0 : ℝ)..t, τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u)) := by rfl

/-- Initial value `nesterovVolterraStep g X₀ X 0 = X₀`. -/
@[simp]
theorem nesterovVolterraStep_zero (g : E → E) (X₀ : E) (X : ℝ → E) :
    nesterovVolterraStep g X₀ X 0 = X₀ := by simp [nesterovVolterraStep]

private lemma prod_mem_Icc_of_mem_Icc {τ u T : ℝ} (hτ : τ ∈ Icc 0 T) (hu : u ∈ Icc 0 1) :
    τ * u ∈ Icc 0 T :=
  ⟨mul_nonneg hτ.1 hu.1, (mul_le_mul_of_nonneg_left hu.2 hτ.1).trans (by simpa using hτ.2)⟩

private lemma norm_integral_cube_smul_le {φ : ℝ → E} {M : ℝ}
    (hφ : ∀ u ∈ Icc (0 : ℝ) 1, ‖φ u‖ ≤ M) : ‖∫ u in (0 : ℝ)..1, (u ^ 3) • φ u‖ ≤ M := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun u hu ↦ ?_).trans_eq
    (by simp)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hu_icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hu)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu_icc.1 3)]
  exact (mul_le_mul (pow_le_one₀ hu_icc.1 hu_icc.2) (hφ u hu_icc) (norm_nonneg _) h01).trans_eq
    (one_mul M)

private lemma smul_innerVolterra_eq_inv_pow_integral {g : E → E} {X : ℝ → E}
    {τ : ℝ} (hτ : 0 < τ) :
    τ • (∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))) =
      (τ⁻¹ ^ 3) • ∫ s in (0 : ℝ)..τ, (s ^ 3) • g (X s) := by
  have hcongr : (fun u : ℝ ↦ (u ^ 3) • g (X (τ * u))) =
      fun u : ℝ ↦ (τ⁻¹ ^ 3) • ((τ * u) ^ 3 • g (X (τ * u))) := by
    ext u; rw [smul_smul, mul_pow, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 3 hτ.ne')]
  rw [hcongr, intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦ (s ^ 3) • g (X s)) hτ.ne',
    mul_zero, mul_one, smul_smul, smul_smul]
  congr 1; field_simp [hτ.ne']

private lemma integral_hasDerivAt_right_of_continuousOn [CompleteSpace E] {φ : ℝ → E}
    (hφ : ContinuousOn φ (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, φ τ) (φ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hφ.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.le)
    ⟨Ioo 0 (t + 1), Ioo_mem_nhds ht (lt_add_one t),
      (hφ.mono (Ioo_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
        isOpen_Ioo.measurableSet⟩
    (hφ.continuousAt (Ici_mem_nhds ht))

private lemma continuousOn_innerVolterra {g : E → E} (hg : Continuous g) {X : ℝ → E} {T : ℝ}
    (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))) (Icc 0 T) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hg.comp_continuousOn hX)).isBounded.exists_norm_le
  set M₀ : ℝ := max 0 M; have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 ^ 3) • g (X (p.1 * p.2)))
      ((Icc 0 T) ×ˢ (Icc 0 1)) :=
    (continuousOn_snd.pow 3).smul (hg.comp_continuousOn (hX.comp
      (continuousOn_fst.mul continuousOn_snd) fun _ hp ↦ prod_mem_Icc_of_mem_Icc hp.1 hp.2))
  intro τ₀ hτ₀
  refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ ↦ M₀) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (((continuousOn_pow 3).smul (hg.comp_continuousOn (hX.comp
      (continuousOn_const.mul continuousOn_id)
      fun _ hu ↦ prod_mem_Icc_of_mem_Icc hτ hu))).aestronglyMeasurable measurableSet_Icc).mono_set
      (by rw [uIoc_of_le h01]; exact Ioc_subset_Icc_self)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards with u hu
    have hu_icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hu)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hu_icc.1 3)]
    exact (mul_le_mul (pow_le_one₀ hu_icc.1 hu_icc.2)
      ((hM _ ⟨τ * u, prod_mem_Icc_of_mem_Icc hτ hu_icc, rfl⟩).trans (le_max_right 0 M))
      (norm_nonneg _) h01).trans_eq (one_mul M₀)
  · filter_upwards with u hu
    have hu_icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hu)
    exact (hjoint.continuousWithinAt ⟨hτ₀, hu_icc⟩).comp
      (continuousWithinAt_id.prodMk continuousWithinAt_const) fun _ hτ ↦ ⟨hτ, hu_icc⟩

/-- Continuity of `PaperLib.Optimization.nesterovVolterraStep g X₀ X` on `[0, T]` (`T ≥ 0`) when
`g` is continuous and `X` is continuous on `[0, T]`. -/
theorem continuousOn_nesterovVolterraStep {g : E → E} (hg : Continuous g)
    (X₀ : E) {X : ℝ → E} {T : ℝ} (hT : 0 ≤ T) (hX : ContinuousOn X (Icc 0 T)) :
    ContinuousOn (nesterovVolterraStep g X₀ X) (Icc 0 T) := by
  have hint : IntegrableOn
      (fun τ : ℝ ↦ τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))) (Icc 0 T) :=
    (continuousOn_id.smul (continuousOn_innerVolterra hg hX)).integrableOn_Icc
  have hprim := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := T)
    (uIcc_of_le hT ▸ hint)
  rw [uIcc_of_le hT] at hprim; exact continuousOn_const.sub hprim

/-- Continuity of `PaperLib.Optimization.nesterovVolterraStep g X₀ X` on `[0, ∞)` when `g` is
continuous and `X` is continuous on `[0, ∞)`. -/
theorem continuousOn_nesterovVolterraStep_Ici {g : E → E} (hg : Continuous g)
    (X₀ : E) {X : ℝ → E} (hX : ContinuousOn X (Ici 0)) :
    ContinuousOn (nesterovVolterraStep g X₀ X) (Ici 0) :=
  continuousOn_Ici_of_forall_Icc fun _ hT ↦
    continuousOn_nesterovVolterraStep hg X₀ hT (hX.mono Icc_subset_Ici_self)

private lemma continuousOn_iterate_nesterovVolterraStep {g : E → E}
    (hg : Continuous g) (X₀ : E) {X : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc 0 T)) :
    ∀ n : ℕ, ContinuousOn ((nesterovVolterraStep g X₀)^[n] X) (Icc 0 T)
  | 0 => hX
  | n + 1 => by
      rw [Function.iterate_succ_apply']
      exact continuousOn_nesterovVolterraStep hg X₀ hT
        (continuousOn_iterate_nesterovVolterraStep hg X₀ hT hX n)

private lemma volterraStep_sub_eq_integral {g : E → E} (hg : Continuous g)
    (X₀ : E) {X Y : ℝ → E} {T : ℝ} (hX : ContinuousOn X (Icc 0 T))
    (hY : ContinuousOn Y (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    nesterovVolterraStep g X₀ X t - nesterovVolterraStep g X₀ Y t =
      -∫ τ in (0 : ℝ)..t, τ • ∫ u in (0 : ℝ)..1,
        (u ^ 3) • (g (X (τ * u)) - g (Y (τ * u))) := by
  rw [nesterovVolterraStep_def, nesterovVolterraStep_def, sub_sub_sub_cancel_left, ← neg_sub]
  congr 1
  have hF_int : ∀ Z : ℝ → E, ContinuousOn Z (Icc 0 T) →
      IntervalIntegrable (fun τ : ℝ ↦ τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (Z (τ * u)))
        volume 0 t := fun Z hZ ↦ ((continuousOn_id.smul (continuousOn_innerVolterra hg hZ)).mono
    (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  rw [← intervalIntegral.integral_sub (hF_int X hX) (hF_int Y hY)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ_icc : τ ∈ Icc 0 T := ⟨(uIcc_of_le ht.1 ▸ hτ).1, (uIcc_of_le ht.1 ▸ hτ).2.trans ht.2⟩
  have hG_int : ∀ Z : ℝ → E, ContinuousOn Z (Icc 0 T) →
      IntervalIntegrable (fun u : ℝ ↦ (u ^ 3) • g (Z (τ * u))) volume 0 1 := fun Z hZ ↦
    ((continuousOn_pow 3).smul (hg.comp_continuousOn (hZ.comp (continuousOn_const.mul
      continuousOn_id) fun _ hu ↦ prod_mem_Icc_of_mem_Icc hτ_icc hu))).intervalIntegrable_of_Icc
      zero_le_one
  rw [← smul_sub, ← intervalIntegral.integral_sub (hG_int X hX) (hG_int Y hY)]
  simp_rw [← smul_sub]

/-- Factorial-rate Picard contraction estimate for iterates of
`PaperLib.Optimization.nesterovVolterraStep` on `[0, T]` when `g` is `L`-Lipschitz. -/
theorem norm_iterate_nesterovVolterraStep_sub_le [CompleteSpace E] {g : E → E} {L : ℝ≥0}
    (hg : LipschitzWith L g) (X₀ : E) {X Y : ℝ → E} {T C : ℝ} (hT : 0 ≤ T)
    (hX : ContinuousOn X (Icc 0 T)) (hY : ContinuousOn Y (Icc 0 T))
    (hC : ∀ s ∈ Icc 0 T, ‖X s - Y s‖ ≤ C) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ‖(nesterovVolterraStep g X₀)^[n] X t - (nesterovVolterraStep g X₀)^[n] Y t‖ ≤
        C * ((L : ℝ) * t ^ 2) ^ n / ((2 * n).factorial)
  | 0, t, ht => by simpa using hC t ht
  | n + 1, t, ht => by
      have hC0 : 0 ≤ C := (norm_nonneg (X 0 - Y 0)).trans (hC 0 ⟨le_rfl, hT⟩)
      set Xn : ℝ → E := (nesterovVolterraStep g X₀)^[n] X
      set Yn : ℝ → E := (nesterovVolterraStep g X₀)^[n] Y
      have ih : ∀ s ∈ Icc 0 T,
          ‖Xn s - Yn s‖ ≤ C * ((L : ℝ) * s ^ 2) ^ n / ((2 * n).factorial) :=
        fun s hs ↦ norm_iterate_nesterovVolterraStep_sub_le hg X₀ hT hX hY hC n hs
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        volterraStep_sub_eq_integral hg.continuous X₀
          (continuousOn_iterate_nesterovVolterraStep hg.continuous X₀ hT hX n)
          (continuousOn_iterate_nesterovVolterraStep hg.continuous X₀ hT hY n) ht, norm_neg]
      have h01 : (0 : ℝ) ≤ 1 := zero_le_one
      have hfac0 : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h_outer : ∀ τ ∈ Ioc 0 t,
          ‖τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • (g (Xn (τ * u)) - g (Yn (τ * u)))‖ ≤
            (C * (L : ℝ) ^ (n + 1) / ((2 * n).factorial * (2 * n + 4 : ℝ))) * τ ^ (2 * n + 1) := by
        intro τ hτ; have hτ_icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
        rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
        have h_in : ‖∫ u in (0 : ℝ)..1, (u ^ 3) • (g (Xn (τ * u)) - g (Yn (τ * u)))‖ ≤
            ∫ u in (0 : ℝ)..1,
              (C * (L : ℝ) ^ (n + 1) * τ ^ (2 * n) / ((2 * n).factorial)) * u ^ (2 * n + 3) := by
          refine intervalIntegral.norm_integral_le_of_norm_le h01 ?_
            ((continuousOn_const.mul (continuousOn_pow (2 * n + 3))).intervalIntegrable_of_Icc h01)
          filter_upwards with u hu
          have hu_icc : u ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (uIoc_of_le h01 ▸ hu)
          rw [norm_smul, Real.norm_eq_abs (u ^ 3), abs_of_nonneg (pow_nonneg hu_icc.1 3)]
          have hlip := (hg.norm_sub_le (Xn (τ * u)) (Yn (τ * u))).trans (mul_le_mul_of_nonneg_left
            (ih (τ * u) (prod_mem_Icc_of_mem_Icc hτ_icc hu_icc)) L.coe_nonneg)
          exact (mul_le_mul_of_nonneg_left hlip (pow_nonneg hu_icc.1 3)).trans_eq (by ring)
        rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (by omega),
          sub_zero] at h_in
        refine (mul_le_mul_of_nonneg_left h_in hτ.1.le).trans_eq ?_
        have h24 : (↑(2 * n + 3) + 1 : ℝ) = (2 * n + 4 : ℝ) := by push_cast; ring
        rw [h24]; field_simp; ring
      have hint_rhs : IntervalIntegrable
          (fun τ : ℝ ↦ (C * (L : ℝ) ^ (n + 1) / ((2 * n).factorial * (2 * n + 4 : ℝ))) *
            τ ^ (2 * n + 1)) volume 0 t :=
        (continuousOn_const.mul (continuousOn_pow (2 * n + 1))).intervalIntegrable_of_Icc ht.1
      have h_int_le := (intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall h_outer) hint_rhs).trans_eq (by
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero])
      have h_eq : (C * (L : ℝ) ^ (n + 1) / ((2 * n).factorial * (2 * n + 4 : ℝ))) *
          (t ^ (2 * n + 2) / (↑(2 * n + 1) + 1)) =
          C * ((L : ℝ) * t ^ 2) ^ (n + 1) /
            (((2 * n).factorial : ℝ) * (2 * n + 2 : ℝ) * (2 * n + 4 : ℝ)) := by
        have h22 : (↑(2 * n + 1) + 1 : ℝ) = (2 * n + 2 : ℝ) := by push_cast; ring
        rw [h22]; field_simp; ring
      rw [h_eq] at h_int_le
      refine h_int_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
      have hfac_eq : ((2 * (n + 1)).factorial : ℝ) =
          ((2 * n).factorial : ℝ) * (2 * n + 1 : ℝ) * (2 * n + 2 : ℝ) := by
        have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [h2n, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
      rw [hfac_eq]
      have hfac_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      nlinarith

private lemma hasDerivAt_nesterovVolterraStep [CompleteSpace E] {g : E → E} (hg : Continuous g)
    (X₀ : E) {X : ℝ → E} (hX : ContinuousOn X (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (nesterovVolterraStep g X₀ X)
      (-t • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (t * u))) t := by
  let F : ℝ → E := fun τ ↦ τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))
  have hF_cont : ContinuousOn F (Ici 0) := continuousOn_Ici_of_forall_Icc fun _ _ ↦
    continuousOn_id.smul (continuousOn_innerVolterra hg (hX.mono Icc_subset_Ici_self))
  have h := (integral_hasDerivAt_right_of_continuousOn hF_cont ht).const_sub X₀
  dsimp only [F] at h; rw [← neg_smul] at h; exact h

private lemma deriv_eq_zero_of_hasDerivWithinAt_Ici_zero {φ : ℝ → E}
    (hφ : HasDerivWithinAt φ 0 (Ici 0) 0) : deriv φ 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ φ 0
  · simpa using ContinuousLinearMap.ext_iff.mp
      ((uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd.hasDerivAt.hasDerivWithinAt hφ) 1
  · exact deriv_zero_of_not_differentiableAt hd

private lemma hasDerivWithinAt_nesterovVolterraStep_zero {g : E → E}
    (hg : Continuous g) (X₀ : E) {X : ℝ → E} (hX : ContinuousOn X (Ici 0)) :
    HasDerivWithinAt (nesterovVolterraStep g X₀ X) 0 (Ici 0) 0 := by
  have hsdiff : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hsdiff]
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
    (hg.comp_continuousOn (hX.mono Icc_subset_Ici_self))).isBounded.exists_norm_le
  set M₀ : ℝ := max 0 M; have hM₀ : 0 ≤ M₀ := le_max_left 0 M
  have hlim : Tendsto (fun t : ℝ ↦ M₀ * t) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    refine ⟨ε / (M₀ + 1), by positivity, fun t _ ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht ⊢; rw [abs_mul, abs_of_nonneg hM₀]
    have hlt : M₀ * |t| < (M₀ + 1) * (ε / (M₀ + 1)) :=
      mul_lt_mul' (by linarith) ht (abs_nonneg t) (by positivity)
    have heq : (M₀ + 1) * (ε / (M₀ + 1)) = ε := by field_simp
    linarith
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  rw [slope_def_module, sub_zero, nesterovVolterraStep_zero, nesterovVolterraStep_def,
    sub_sub_cancel_left, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
  have h_outer : ‖∫ τ in (0 : ℝ)..t, τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))‖ ≤
      (t * M₀) * t := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := t * M₀) fun τ hτ ↦ ?_).trans_eq
      (by simp [abs_of_nonneg ht0.le])
    rw [uIoc_of_le ht0.le] at hτ; rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
    exact mul_le_mul hτ.2 (norm_integral_cube_smul_le fun u hu ↦
      (hM _ ⟨τ * u, prod_mem_Icc_of_mem_Icc ⟨hτ.1.le, hτ.2.trans ht1.le⟩ hu, rfl⟩).trans
        (le_max_right 0 M)) (norm_nonneg _) ht0.le
  calc t⁻¹ * ‖∫ τ in (0 : ℝ)..t, τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u))‖
      ≤ t⁻¹ * ((t * M₀) * t) := mul_le_mul_of_nonneg_left h_outer (inv_nonneg.mpr ht0.le)
    _ = M₀ * t := by field_simp [ht0.ne']

private lemma hasDerivAt_deriv_nesterovVolterraStep [CompleteSpace E] {g : E → E}
    (hg : Continuous g) (X₀ : E) {X : ℝ → E} (hX : ContinuousOn X (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (nesterovVolterraStep g X₀ X))
      (-(3 / t) • deriv (nesterovVolterraStep g X₀ X) t - g (X t)) t := by
  let V := nesterovVolterraStep g X₀ X
  let Ψ : ℝ → E := fun τ ↦ ∫ s in (0 : ℝ)..τ, (s ^ 3) • g (X s)
  have hΨ_cont : ContinuousOn (fun s : ℝ ↦ (s ^ 3) • g (X s)) (Ici 0) :=
    (continuousOn_pow 3).smul (hg.comp_continuousOn hX)
  have h_eq : deriv V =ᶠ[𝓝 t] fun τ : ℝ ↦ -(τ⁻¹ ^ 3) • Ψ τ := by
    filter_upwards [Ioi_mem_nhds ht] with τ (hτ : 0 < τ)
    rw [(hasDerivAt_nesterovVolterraStep hg X₀ hX hτ).deriv, neg_smul,
      smul_innerVolterra_eq_inv_pow_integral hτ, neg_smul]
  have hcoeff : HasDerivAt (fun τ : ℝ ↦ -(τ⁻¹ ^ 3)) (3 * t⁻¹ ^ 4) t := by
    convert ((hasDerivAt_inv ht.ne').pow 3).neg using 1; ring
  refine ((hcoeff.smul (integral_hasDerivAt_right_of_continuousOn hΨ_cont ht)).congr_of_eventuallyEq
    h_eq).congr_deriv ?_
  have h_val : deriv V t = -(t⁻¹ ^ 3) • Ψ t := h_eq.eq_of_nhds
  change (-(t⁻¹ ^ 3)) • (t ^ 3 • g (X t)) + (3 * t⁻¹ ^ 4) • Ψ t = -(3 / t) • deriv V t - g (X t)
  simp only [h_val, neg_smul, smul_neg, neg_neg, smul_smul, neg_mul]
  have hc1 : (3 / t) * t⁻¹ ^ 3 = 3 * t⁻¹ ^ 4 := by field_simp [ht.ne']
  have hc2 : t⁻¹ ^ 3 * t ^ 3 = (1 : ℝ) := by field_simp [ht.ne']
  rw [hc1, hc2, one_smul]; abel

/-- Every critical Nesterov flow solution satisfies the Volterra integral equation
`X t = nesterovVolterraStep g X₀ X t` for all `t ≥ 0` when `g` is continuous. -/
theorem IsCriticalNesterovFlowSol.eq_nesterovVolterraStep [CompleteSpace E]
    {g : E → E} (hg : Continuous g) {X : ℝ → E} {X₀ : E}
    (hX : IsCriticalNesterovFlowSol g X X₀) {t : ℝ} (ht : 0 ≤ t) :
    X t = nesterovVolterraStep g X₀ X t := by
  have hF_cont : ContinuousOn (fun s : ℝ ↦ (s ^ 3) • deriv X s) (Ici 0) :=
    (continuousOn_pow 3).smul hX.continuousOn_deriv
  have hgX_cont : ContinuousOn (fun s : ℝ ↦ -((s ^ 3) • g (X s))) (Ici 0) :=
    ((continuousOn_pow 3).smul (hg.comp_continuousOn hX.continuousOn)).neg
  have h_vel : ∀ τ ≥ 0, deriv X τ = -τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u)) := by
    intro τ hτ; rcases eq_or_lt_of_le hτ with rfl | hτ_pos; · simp [hX.deriv_zero_eq]
    have hderiv_F : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun r : ℝ ↦ r ^ 3 • deriv X r)
        (-((s ^ 3) • g (X s))) s := by
      intro s hs; convert (hasDerivAt_pow 3 s).smul (hX.hasDerivAt_deriv hs.1) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, smul_sub, smul_smul, mul_neg]
      have h3 : s ^ 3 * (3 / s) = 3 * s ^ 2 := by field_simp [hs.1.ne']
      rw [h3, neg_smul]; abel
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ
      (hF_cont.mono Icc_subset_Ici_self) hderiv_F
      ((hgX_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hτ)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul, sub_zero,
      intervalIntegral.integral_neg] at hftc
    calc deriv X τ
        = (τ⁻¹ ^ 3) • (τ ^ 3 • deriv X τ) := by
          rw [smul_smul, inv_pow, inv_mul_cancel₀ (pow_ne_zero 3 hτ_pos.ne'), one_smul]
      _ = -(τ⁻¹ ^ 3) • ∫ s in (0 : ℝ)..τ, (s ^ 3) • g (X s) := by rw [← hftc, smul_neg, neg_smul]
      _ = -τ • ∫ u in (0 : ℝ)..1, (u ^ 3) • g (X (τ * u)) := by
          rw [neg_smul, neg_smul, smul_innerVolterra_eq_inv_pow_integral hτ_pos]
  rw [hX.integral_eq ht, nesterovVolterraStep_def, sub_eq_add_neg, ← intervalIntegral.integral_neg]
  congr 1; exact intervalIntegral.integral_congr fun τ hτ ↦ by
    rw [h_vel τ (uIcc_of_le ht ▸ hτ).1, neg_smul]

/-- Any curve `X` continuous on `[0, ∞)` that solves `X t = nesterovVolterraStep g X₀ X t` for all
`t ≥ 0` is a global classical solution `PaperLib.Optimization.IsCriticalNesterovFlowSol g X X₀`. -/
theorem isCriticalNesterovFlowSol_of_eq_nesterovVolterraStep [CompleteSpace E]
    {g : E → E} (hg : Continuous g) {X : ℝ → E} (hX_cont : ContinuousOn X (Ici 0)) (X₀ : E)
    (heq : ∀ t ≥ 0, X t = nesterovVolterraStep g X₀ X t) : IsCriticalNesterovFlowSol g X X₀ := by
  let V := nesterovVolterraStep g X₀ X
  have hEq : Set.EqOn X V (Ici 0) := fun t ht ↦ heq t ht
  have hV_deriv0 : HasDerivWithinAt V 0 (Ici 0) 0 :=
    hasDerivWithinAt_nesterovVolterraStep_zero hg X₀ hX_cont
  have hX_deriv0 : HasDerivWithinAt X 0 (Ici 0) 0 := hV_deriv0.congr hEq (hEq self_mem_Ici)
  have h_deriv_eq : ∀ t > 0, deriv X t = deriv V t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
      fun s hs ↦ hEq (le_of_lt hs))
  have h_deriv_eqOn : Set.EqOn (deriv X) (deriv V) (Ici 0) := by
    intro t ht; rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [deriv_eq_zero_of_hasDerivWithinAt_Ici_zero hX_deriv0,
        deriv_eq_zero_of_hasDerivWithinAt_Ici_zero hV_deriv0]
    · exact h_deriv_eq t ht_pos
  have hV_deriv_cont : ContinuousOn (deriv V) (Ici 0) := by
    refine ContinuousOn.congr (continuousOn_Ici_of_forall_Icc fun _ _ ↦
      continuousOn_id.neg.smul (continuousOn_innerVolterra hg
        (hX_cont.mono Icc_subset_Ici_self))) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp [deriv_eq_zero_of_hasDerivWithinAt_Ici_zero hV_deriv0]
    · exact (hasDerivAt_nesterovVolterraStep hg X₀ hX_cont ht_pos).deriv
  refine ⟨hX_cont, hV_deriv_cont.congr h_deriv_eqOn,
    (hEq self_mem_Ici).trans (nesterovVolterraStep_zero g X₀ X), hX_deriv0,
    deriv_eq_zero_of_hasDerivWithinAt_Ici_zero hX_deriv0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd := (hasDerivAt_nesterovVolterraStep hg X₀ hX_cont ht).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ hEq (le_of_lt hs))
    rwa [h_deriv_eq t ht, (hasDerivAt_nesterovVolterraStep hg X₀ hX_cont ht).deriv]
  · have hd := (hasDerivAt_deriv_nesterovVolterraStep hg X₀ hX_cont ht).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦ h_deriv_eq s hs)
    rwa [h_deriv_eq t ht]

/-- Equivalence between `PaperLib.Optimization.IsCriticalNesterovFlowSol g X X₀` and the Volterra
fixed-point equation `∀ t ≥ 0, X t = nesterovVolterraStep g X₀ X t` for `X` continuous on
`[0, ∞)`. -/
theorem isCriticalNesterovFlowSol_iff_eq_nesterovVolterraStep [CompleteSpace E]
    {g : E → E} (hg : Continuous g) {X : ℝ → E} (hX_cont : ContinuousOn X (Ici 0)) (X₀ : E) :
    IsCriticalNesterovFlowSol g X X₀ ↔ ∀ t ≥ 0, X t = nesterovVolterraStep g X₀ X t :=
  ⟨fun hX _ ht ↦ hX.eq_nesterovVolterraStep hg ht,
   fun heq ↦ isCriticalNesterovFlowSol_of_eq_nesterovVolterraStep hg hX_cont X₀ heq⟩

/-- Forward uniqueness on `[0, ∞)` for critical Nesterov flow solutions when `g` is globally
Lipschitz. -/
theorem eqOn_Ici_of_isCriticalNesterovFlowSol_of_lipschitzWith [CompleteSpace E]
    {g : E → E} {L : ℝ≥0} (hg : LipschitzWith L g) {X Y : ℝ → E} {X₀ : E}
    (hX : IsCriticalNesterovFlowSol g X X₀) (hY : IsCriticalNesterovFlowSol g Y X₀) :
    Set.EqOn X Y (Ici 0) := by
  intro t ht
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
    ((hX.continuousOn.sub hY.continuousOn).mono Icc_subset_Ici_self)).isBounded.exists_norm_le
  have h_iter : ∀ (Z : ℝ → E), IsCriticalNesterovFlowSol g Z X₀ →
      ∀ (n : ℕ) {s : ℝ}, s ∈ Icc 0 t → (nesterovVolterraStep g X₀)^[n] Z s = Z s := by
    intro Z hZ n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
        intro s hs; rw [Function.iterate_succ_apply']
        have hcongr : nesterovVolterraStep g X₀ ((nesterovVolterraStep g X₀)^[n] Z) s =
            nesterovVolterraStep g X₀ Z s := by
          rw [nesterovVolterraStep_def, nesterovVolterraStep_def]; congr 1
          refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
          have hτ_icc := uIcc_of_le hs.1 ▸ hτ; congr 1
          refine intervalIntegral.integral_congr fun u hu ↦ ?_
          have hu_icc := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu
          rw [ih (prod_mem_Icc_of_mem_Icc ⟨hτ_icc.1, hτ_icc.2.trans hs.2⟩ hu_icc)]
        exact hcongr.trans (hZ.eq_nesterovVolterraStep hg.continuous hs.1).symm
  have hbound : ∀ n : ℕ, ‖X t - Y t‖ ≤ C * ((L : ℝ) * t ^ 2) ^ n / (n.factorial : ℝ) := by
    intro n
    have hpic := norm_iterate_nesterovVolterraStep_sub_le hg X₀ ht
      (hX.continuousOn.mono Icc_subset_Ici_self) (hY.continuousOn.mono Icc_subset_Ici_self)
      (fun s hs ↦ hC _ ⟨s, hs, rfl⟩) n ⟨ht, le_rfl⟩
    rw [h_iter X hX n ⟨ht, le_rfl⟩, h_iter Y hY n ⟨ht, le_rfl⟩] at hpic
    have hC0 : 0 ≤ C := (norm_nonneg (X 0 - Y 0)).trans (hC _ ⟨0, ⟨le_rfl, ht⟩, rfl⟩)
    exact hpic.trans (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_le.mpr (Nat.factorial_le (by omega))))
  have hlim : Tendsto (fun n : ℕ ↦ C * (((L : ℝ) * t ^ 2) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 0) := by
    simpa using (Real.summable_pow_div_factorial ((L : ℝ) * t ^ 2)).tendsto_atTop_zero.const_mul C
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    fun n ↦ by simpa only [mul_div_assoc'] using hbound n))

private lemma picard_step_one_sub_zero_norm [CompleteSpace E] {g : E → E} (X₀ : E)
    {T s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖nesterovVolterraStep g X₀ (fun _ ↦ X₀) s - X₀‖ ≤ (T ^ 2 / 8) * ‖g X₀‖ := by
  have h_u : (∫ u in (0 : ℝ)..1, (u ^ 3) • g X₀) = (1 / 4 : ℝ) • g X₀ := by
    rw [intervalIntegral.integral_smul_const]; congr 1; norm_num
  have h_tau : (∫ τ in (0 : ℝ)..s, τ • ((1 / 4 : ℝ) • g X₀)) = (s ^ 2 / 8) • g X₀ := by
    simp_rw [smul_smul, intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const]
    congr 1
    have h : ∫ τ in (0 : ℝ)..s, τ ^ 1 = (s ^ (1 + 1) - 0 ^ (1 + 1)) / ((1 : ℕ) + 1) :=
      integral_pow 1
    simp only [pow_one, Nat.reduceAdd, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at h
    rw [h]; ring
  rw [nesterovVolterraStep_def, h_u, h_tau, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num)) (norm_nonneg _)

/-- Global existence and uniqueness of even classical solutions (`X (-t) = X t`) to the critical
Nesterov ODE on a real Banach space for globally Lipschitz vector fields. -/
theorem existsUnique_isCriticalNesterovFlowSol_of_lipschitzWith [CompleteSpace E]
    {g : E → E} {L : ℝ≥0} (hg : LipschitzWith L g) (X₀ : E) :
    ∃! X : ℝ → E, IsCriticalNesterovFlowSol g X X₀ ∧ ∀ t, X (-t) = X t := by
  let step : (ℝ → E) → (ℝ → E) := nesterovVolterraStep g X₀
  let Xseq : ℕ → ℝ → E := fun n ↦ step^[n] (fun _ ↦ X₀)
  have hdiff_bound : ∀ (T : ℝ) (_ : 0 ≤ T) (n : ℕ) {t : ℝ}, t ∈ Icc 0 T →
      ‖Xseq (n + 1) t - Xseq n t‖ ≤
        ((T ^ 2 / 8) * ‖g X₀‖) * ((L : ℝ) * T ^ 2) ^ n / (n.factorial : ℝ) := by
    intro T hT n t ht
    have hpic := norm_iterate_nesterovVolterraStep_sub_le hg X₀ hT
      (continuousOn_nesterovVolterraStep hg.continuous X₀ hT continuousOn_const)
      continuousOn_const (fun s hs ↦ picard_step_one_sub_zero_norm X₀ hs) n ht
    change ‖Xseq (n + 1) t - Xseq n t‖ ≤
      ((T ^ 2 / 8) * ‖g X₀‖) * ((L : ℝ) * t ^ 2) ^ n / ((2 * n).factorial) at hpic
    refine hpic.trans ?_
    have hC0 : 0 ≤ (T ^ 2 / 8) * ‖g X₀‖ := by positivity
    have hL_pow : ((L : ℝ) * t ^ 2) ^ n ≤ ((L : ℝ) * T ^ 2) ^ n :=
      pow_le_pow_left₀ (mul_nonneg L.coe_nonneg (sq_nonneg t))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) L.coe_nonneg) n
    exact div_le_div₀ (mul_nonneg hC0 (pow_nonneg (mul_nonneg L.coe_nonneg (sq_nonneg T)) n))
      (mul_le_mul_of_nonneg_left hL_pow hC0) (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  have hsum : ∀ (T : ℝ), Summable
      (fun n : ℕ ↦ ((T ^ 2 / 8) * ‖g X₀‖) * ((L : ℝ) * T ^ 2) ^ n / (n.factorial : ℝ)) :=
    fun T ↦ by simpa [mul_div_assoc'] using
      (Real.summable_pow_div_factorial ((L : ℝ) * T ^ 2)).mul_left ((T ^ 2 / 8) * ‖g X₀‖)
  have hconv_pt : ∀ t ≥ 0, ∃ x : E, Tendsto (fun n ↦ Xseq n t) atTop (𝓝 x) := fun t ht ↦
    cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (Summable.of_nonneg_of_le
      (fun _ ↦ dist_nonneg) (fun n ↦ by
        rw [dist_comm, dist_eq_norm]; exact hdiff_bound t ht n ⟨ht, le_rfl⟩) (hsum t)))
  let Xpos : ℝ → E := fun t ↦ if 0 ≤ t then limUnder atTop (fun n ↦ Xseq n t) else X₀
  have hXpos_tendsto : ∀ t ≥ 0, Tendsto (fun n ↦ Xseq n t) atTop (𝓝 (Xpos t)) := by
    intro t ht; dsimp only [Xpos]; split_ifs with h
    · exact tendsto_nhds_limUnder (hconv_pt t ht)
    · exact absurd ht h
  have hXpos_unif : ∀ T ≥ 0, TendstoUniformlyOn Xseq Xpos atTop (Icc 0 T) := by
    intro T hT
    set a : ℕ → ℝ := fun n ↦ ((T ^ 2 / 8) * ‖g X₀‖) * ((L : ℝ) * T ^ 2) ^ n / (n.factorial : ℝ)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add a) ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn t ht ↦ ?_⟩
    have h_partial : ∀ m : ℕ, dist (Xseq (m + n) t) (Xseq n t) ≤ ∑' k : ℕ, a (k + n) := by
      intro m; rw [dist_eq_norm]
      have htele : ‖Xseq (m + n) t - Xseq n t‖ ≤ ∑ k ∈ Finset.range m, a (k + n) := by
        induction m with
        | zero => simp
        | succ m ihm =>
            rw [Finset.sum_range_succ, Nat.succ_add]
            calc ‖Xseq (m + n + 1) t - Xseq n t‖
                = ‖(Xseq (m + n + 1) t - Xseq (m + n) t) + (Xseq (m + n) t - Xseq n t)‖ := by
                  congr 1; abel
              _ ≤ ‖Xseq (m + n + 1) t - Xseq (m + n) t‖ + ‖Xseq (m + n) t - Xseq n t‖ :=
                  norm_add_le _ _
              _ ≤ ∑ k ∈ Finset.range m, a (k + n) + a (m + n) := by
                  linarith [hdiff_bound T hT (m + n) ht]
      exact htele.trans (Summable.sum_le_tsum (Finset.range m)
        (fun k _ ↦ by positivity) ((summable_nat_add_iff n).mpr (hsum T)))
    have hN_lt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k ↦ by positivity)] at hN_lt
    exact (le_of_tendsto (((hXpos_tendsto t ht.1).comp
      (tendsto_add_atTop_nat n)).dist tendsto_const_nhds)
      (Eventually.of_forall h_partial)).trans_lt hN_lt
  have hXpos_cont : ContinuousOn Xpos (Ici 0) :=
    continuousOn_Ici_of_forall_Icc fun T hT ↦ (hXpos_unif T hT).continuousOn
      (Eventually.of_forall fun n ↦
        continuousOn_iterate_nesterovVolterraStep hg.continuous X₀ hT continuousOn_const
          n).frequently
  let X : ℝ → E := fun t ↦ Xpos |t|
  have hX_even : ∀ t : ℝ, X (-t) = X t := fun t ↦ by simp [X, abs_neg]
  have hX_eqOn : Set.EqOn X Xpos (Ici 0) := fun t ht ↦ by simp [X, abs_of_nonneg ht]
  have hX_fixed : ∀ t ≥ 0, X t = nesterovVolterraStep g X₀ X t := by
    intro t ht
    have h_step_lim : Tendsto (fun n ↦ step (Xseq n) t) atTop (𝓝 (step Xpos t)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      set K : ℝ := (L : ℝ) * t ^ 2 + 1; have hK : 0 < K := by positivity
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hXpos_unif t ht) (ε / K) (div_pos hε hK))
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm, volterraStep_sub_eq_integral hg.continuous X₀
        (continuousOn_iterate_nesterovVolterraStep hg.continuous X₀ ht continuousOn_const n)
        (hXpos_cont.mono Icc_subset_Ici_self) ⟨ht, le_rfl⟩, norm_neg]
      have h_le : ‖∫ τ in (0 : ℝ)..t, τ • ∫ u in (0 : ℝ)..1,
          (u ^ 3) • (g (Xseq n (τ * u)) - g (Xpos (τ * u)))‖ ≤
          ((L : ℝ) * (ε / K)) * t ^ 2 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := t * ((L : ℝ) * (ε / K))) fun τ hτ ↦ ?_).trans_eq
          (by simp [abs_of_nonneg ht]; ring)
        rw [uIoc_of_le ht] at hτ; rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
        have hin : ‖∫ u in (0 : ℝ)..1,
            (u ^ 3) • (g (Xseq n (τ * u)) - g (Xpos (τ * u)))‖ ≤ (L : ℝ) * (ε / K) := by
          refine norm_integral_cube_smul_le fun u hu ↦ ?_
          have hdist := hN n hn (τ * u) (prod_mem_Icc_of_mem_Icc (Ioc_subset_Icc_self hτ) hu)
          rw [dist_comm, dist_eq_norm] at hdist
          exact (hg.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left hdist.le L.coe_nonneg)
        exact mul_le_mul hτ.2 hin (norm_nonneg _) ht
      have h_lt1 : ((L : ℝ) * t ^ 2) / K < 1 := by
        rw [div_lt_one hK]; dsimp [K]; nlinarith [mul_nonneg L.coe_nonneg (sq_nonneg t)]
      exact (h_le.trans_eq (by ring)).trans_lt (mul_lt_of_lt_one_right hε h_lt1)
    have h1 : Tendsto (fun n ↦ step (Xseq n) t) atTop (𝓝 (Xpos t)) := by
      simpa only [Function.comp_def, Xseq, Function.iterate_succ_apply'] using
        (hXpos_tendsto t ht).comp (tendsto_add_atTop_nat 1)
    rw [hX_eqOn ht, tendsto_nhds_unique h1 h_step_lim]
    simp only [step, nesterovVolterraStep_def]; congr 1
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_; congr 1
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    rw [hX_eqOn (mul_nonneg (uIcc_of_le ht ▸ hτ).1 (uIcc_of_le h01 ▸ hu).1)]
  have hX_sol := isCriticalNesterovFlowSol_of_eq_nesterovVolterraStep hg.continuous
    (hXpos_cont.congr hX_eqOn) X₀ hX_fixed
  refine ⟨X, ⟨hX_sol, hX_even⟩, fun Y ⟨hY, hY_even⟩ ↦ ?_⟩
  have h_eqOn := eqOn_Ici_of_isCriticalNesterovFlowSol_of_lipschitzWith hg hY hX_sol
  ext t; rcases le_total 0 t with ht | ht
  · exact h_eqOn ht
  · rw [← hY_even t, ← hX_even t]; exact h_eqOn (neg_nonneg.mpr ht)

end VolterraWellPosed

/-! ### 5. Non-Vacuity and Concrete Trajectory Witnesses -/

section Witnesses

/-- Exact quadratic trajectory witness `X t = -(1 / 8) * t ^ 2` solving the critical Nesterov ODE
with constant gradient `g x = 1` and initial position `X₀ = 0` on `ℝ`. -/
private theorem isCriticalNesterovFlowSol_const_real_witness :
    IsCriticalNesterovFlowSol (fun _ : ℝ ↦ (1 : ℝ)) (fun t : ℝ ↦ -(1 / 8 : ℝ) * t ^ 2) 0 ∧
      (∀ t : ℝ, -(1 / 8 : ℝ) * (-t) ^ 2 = -(1 / 8 : ℝ) * t ^ 2) := by
  have h_deriv : deriv (fun t : ℝ ↦ -(1 / 8 : ℝ) * t ^ 2) = fun t : ℝ ↦ -(1 / 4 : ℝ) * t := by
    ext t; exact (by convert (hasDerivAt_pow 2 t).const_mul (-(1 / 8 : ℝ)) using 1; ring :
      HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * s ^ 2) (-(1 / 4 : ℝ) * t) t).deriv
  refine ⟨⟨(continuous_const.mul (continuous_pow 2)).continuousOn,
    by rw [h_deriv]; exact (continuous_const.mul continuous_id).continuousOn, by norm_num,
    (by convert (hasDerivAt_pow 2 (0 : ℝ)).const_mul (-(1 / 8 : ℝ)) using 1; ring :
      HasDerivAt (fun s : ℝ ↦ -(1 / 8 : ℝ) * s ^ 2) 0 0).hasDerivWithinAt,
    by rw [h_deriv]; norm_num, fun t _ ↦ ?_, fun t ht ↦ ?_⟩, fun t ↦ by ring⟩
  · rw [h_deriv]; convert (hasDerivAt_pow 2 t).const_mul (-(1 / 8 : ℝ)) using 1; ring
  · rw [h_deriv]; convert (hasDerivAt_id' t).const_mul (-(1 / 4 : ℝ)) using 1
    simp only [smul_eq_mul]; field_simp [ht.ne']; ring

/-- Global existence, uniqueness, and $O(1/t^2)$ convex convergence witness for the harmonic
oscillator potential `f x = (1 / 2) * x ^ 2` (`g x = x`) on `ℝ` starting at `X₀ = 1`. -/
private theorem existsUnique_isCriticalNesterovFlowSol_quadratic_witness :
    ∃! X : ℝ → ℝ, IsCriticalNesterovFlowSol id X 1 ∧ (∀ t : ℝ, X (-t) = X t) ∧
      (∀ t > 0, (1 / 2 : ℝ) * X t ^ 2 ≤ 2 / t ^ 2) := by
  obtain ⟨X, ⟨hX, hX_even⟩, hX_uniq⟩ :=
    existsUnique_isCriticalNesterovFlowSol_of_lipschitzWith (E := ℝ) LipschitzWith.id 1
  have hf_conv : ConvexOn ℝ univ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]⟩
  have hg : ∀ x : ℝ, HasFDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) (innerSL ℝ (id x)) x :=
    fun x ↦ by
      convert (by convert (hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ) using 1; ring :
        HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x).hasFDerivAt using 1
      ext; simp [mul_comm]
  refine ⟨X, ⟨hX, hX_even, fun t ht ↦ ?_⟩, fun Y ⟨hY, hY_even, _⟩ ↦ hX_uniq Y ⟨hY, hY_even⟩⟩
  simpa using sub_le_of_isCriticalNesterovFlowSol (xStar := 0) hf_conv hg hX ht

end Witnesses

end PaperLib.Optimization
