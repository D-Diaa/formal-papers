/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Variable-Step $\mathrm{BDF}2$ Lyapunov Propagation and Global ODE Convergence

Discrete Lyapunov stability, three-level implicit Lipschitz error propagation, Banach contraction
step solvability, and global $O(\Delta t_{\max}^2)$ convergence for variable-step two-step backward
differentiation formulas ($\mathrm{vBDF}2$) on non-uniform grids. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

* **Grigorieff two-step discrete Lyapunov functional**: `vBDF2Lyapunov`, coercivity bounds
  `norm_le_vBDF2Lyapunov` and `norm_prev_le_vBDF2Lyapunov`, and one-step difference telescoping
  `vBDF2Lyapunov_step_le`.
* **Master three-level implicit error propagation**: explicit step-size threshold
  `vBDF2StepThreshold`, global stability constant `vBDF2StabilityConst`, step-size-free pure
  zero-stability `norm_error_le_of_vBDF2_zero_stability`, and implicit Lipschitz integrating-factor
  propagation `norm_error_le_of_vBDF2_defect_bound` on arbitrary real seminormed spaces.
* **Implicit ODE step solvability & global $O(\Delta t_{\max}^2)$ convergence**: Banach fixed-point
  solvability `existsUnique_vBDF2Diff_eq`, global variable-step ODE error bounds
  `norm_vBDF2_ode_error_le` and `norm_vBDF2_ode_error_le_sq`, and a non-uniform geometric-grid
  realization (`ρ = 3 / 2 < 1 + √2`, `exists_nonuniform_geometric_vBDF2_convergence`).

## Main definitions

- `NumericalAnalysis.vBDF2Lyapunov`: Grigorieff's two-step discrete Lyapunov functional
  $\mathcal{V}_\vartheta(e_{\mathrm{curr}}, e_{\mathrm{prev}}) = \|e_{\mathrm{curr}}\| +
  \frac{\vartheta}{1 - \vartheta}\|e_{\mathrm{curr}} - e_{\mathrm{prev}}\|$.
- `NumericalAnalysis.vBDF2StepThreshold`: explicit positive implicit step-size threshold
  $h_{\max}(\rho_{\max}, L) = \frac{1 - \vartheta(\rho_{\max})}{2(L + 1)}$.
- `NumericalAnalysis.vBDF2StabilityConst`: explicit global stability constant
  $C_{\mathrm{stab}}(T, \rho_{\max}, L)$.

## Main results

- `NumericalAnalysis.norm_le_vBDF2Lyapunov`, `NumericalAnalysis.norm_prev_le_vBDF2Lyapunov`,
  `NumericalAnalysis.vBDF2Lyapunov_step_le`: coercivity and one-step telescoping bounds.
- `NumericalAnalysis.norm_error_le_of_vBDF2_zero_stability`,
  `NumericalAnalysis.norm_error_le_of_vBDF2_defect_bound`: step-size-free zero-stability and
  master three-level implicit Lipschitz defect propagation.
- `NumericalAnalysis.existsUnique_vBDF2Diff_eq`: Banach contraction solvability of one implicit
  $\mathrm{vBDF}2$ step.
- `NumericalAnalysis.norm_vBDF2_ode_error_le`, `NumericalAnalysis.norm_vBDF2_ode_error_le_sq`,
  `NumericalAnalysis.exists_nonuniform_geometric_vBDF2_convergence`: global
  $O(\Delta t_{\max}^2)$ ODE convergence on variable grids and geometric-mesh realization.

## References

- R. D. Grigorieff, *Stability of multistep-methods on variable grids*, Numer. Math. **42** (1983),
  359–377.
- M. Crouzeix and F. J. Lisbona, *The convergence of variable-stepsize, variable-formula,
  multistep methods*, SIAM J. Numer. Anal. **21** (1984), no. 3, 512–534.
- J. Becker, *A second order backward difference method with variable steps for a parabolic
  problem*, BIT **38** (1998), no. 4, 644–662.
- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer Series in Computational Mathematics **8**, Springer-Verlag, Berlin,
  1993, Chapter III.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, Chapters IV and VI, ISBN 978-3-540-60452-5.

## Tags

BDF2, variable step size, discrete Lyapunov functional, zero-stability, ODE convergence
-/

public section

namespace NumericalAnalysis

/-! ### Discrete Grid Helpers and Running Maximum -/

section GridHelpers

private lemma grid_le_of_le {N : ℕ} {t : ℕ → ℝ}
    (ht_pos : ∀ n < N, 0 < t (n + 1) - t n) {j k : ℕ} (hjk : j ≤ k) (hkN : k ≤ N) :
    t j ≤ t k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hlt : j + d < N := by omega
    have h1 : t j ≤ t (j + d) := ih (Nat.le_add_right j d) (by omega)
    have h2 : 0 < t (j + d + 1) - t (j + d) := ht_pos (j + d) hlt
    rw [show j + (d + 1) = j + d + 1 by omega]
    linarith

private lemma grid_nonneg_of_zero {N : ℕ} {t : ℕ → ℝ} (ht0 : t 0 = 0)
    (ht_pos : ∀ n < N, 0 < t (n + 1) - t n) {m : ℕ} (hmN : m ≤ N) : 0 ≤ t m := by
  have h0m : t 0 ≤ t m := grid_le_of_le ht_pos (Nat.zero_le m) hmN
  linarith

private lemma mul_cube_le_sq_mul {K dt dtMax : ℝ} (hK : 0 ≤ K)
    (hdt_pos : 0 < dt) (hdt_le : dt ≤ dtMax) : K * dt ^ 3 ≤ K * dtMax ^ 2 * dt := by
  calc
    K * dt ^ 3 = K * (dt ^ 2 * dt) := by ring
    _ ≤ K * (dtMax ^ 2 * dt) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hdt_pos.le hdt_le 2) hdt_pos.le) hK
    _ = K * dtMax ^ 2 * dt := by ring

private def runningMax (V : ℕ → ℝ) : ℕ → ℝ
  | 0 => V 0
  | n + 1 => max (runningMax V n) (V (n + 1))

private lemma le_runningMax (V : ℕ → ℝ) {j m : ℕ} (hjm : j ≤ m) :
    V j ≤ runningMax V m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
  induction d with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right _ _
  | succ d ih =>
    rw [show j + (d + 1) = (j + d) + 1 by omega]
    exact (ih (Nat.le_add_right j d)).trans (le_max_left _ _)

private lemma one_add_two_div_one_sub_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    (1 + 2 * x) / (1 - x) ≤ Real.exp (6 * x) := by
  have h1x : 0 < 1 - x := by linarith
  have hlin : (1 + 2 * x) / (1 - x) ≤ 1 + 6 * x := by
    rw [div_le_iff₀ h1x]
    nlinarith
  exact hlin.trans (Real.add_one_le_exp (6 * x) |>.trans_eq' (add_comm _ _))

end GridHelpers

/-! ### Grigorieff Discrete Lyapunov Functional -/

section Lyapunov

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Grigorieff's two-step discrete Lyapunov functional $\mathcal{V}_\vartheta(e_{\mathrm{curr}},
e_{\mathrm{prev}}) = \|e_{\mathrm{curr}}\| + \frac{\vartheta}{1 - \vartheta}\|e_{\mathrm{curr}} -
e_{\mathrm{prev}}\|$. -/
@[expose] noncomputable def vBDF2Lyapunov (ϑ : ℝ) (eCurr ePrev : E) : ℝ :=
  ‖eCurr‖ + (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖

lemma vBDF2Lyapunov_def (ϑ : ℝ) (eCurr ePrev : E) :
    vBDF2Lyapunov ϑ eCurr ePrev = ‖eCurr‖ + (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖ := rfl

@[simp, grind =] lemma vBDF2Lyapunov_zero_ratio (eCurr ePrev : E) :
    vBDF2Lyapunov 0 eCurr ePrev = ‖eCurr‖ := by
  simp [vBDF2Lyapunov]

@[simp, grind =] lemma vBDF2Lyapunov_self (ϑ : ℝ) (e : E) :
    vBDF2Lyapunov ϑ e e = ‖e‖ := by
  simp [vBDF2Lyapunov]

/-- Non-negativity of `vBDF2Lyapunov ϑ eCurr ePrev` when `0 ≤ ϑ < 1`. -/
theorem vBDF2Lyapunov_nonneg {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (eCurr ePrev : E) :
    0 ≤ vBDF2Lyapunov ϑ eCurr ePrev := by
  rw [vBDF2Lyapunov_def]
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  exact add_nonneg (norm_nonneg _) (mul_nonneg (div_nonneg hϑ0 hden.le) (norm_nonneg _))

/-- Current-state coercivity: `‖eCurr‖ ≤ vBDF2Lyapunov ϑ eCurr ePrev` for `0 ≤ ϑ < 1`. -/
theorem norm_le_vBDF2Lyapunov {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (eCurr ePrev : E) :
    ‖eCurr‖ ≤ vBDF2Lyapunov ϑ eCurr ePrev := by
  rw [vBDF2Lyapunov_def]
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  have hterm : 0 ≤ (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖ :=
    mul_nonneg (div_nonneg hϑ0 hden.le) (norm_nonneg _)
  linarith

/-- Previous-state coercivity: `‖ePrev‖ ≤ max 1 ((1 - ϑ) / ϑ) * vBDF2Lyapunov ϑ eCurr ePrev`
when `0 < ϑ < 1`. -/
theorem norm_prev_le_vBDF2Lyapunov {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1) (eCurr ePrev : E) :
    ‖ePrev‖ ≤ max 1 ((1 - ϑ) / ϑ) * vBDF2Lyapunov ϑ eCurr ePrev := by
  let M := max 1 ((1 - ϑ) / ϑ)
  have h1M : 1 ≤ M := le_max_left _ _
  have h2M : (1 - ϑ) / ϑ ≤ M := le_max_right _ _
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  have htri : ‖ePrev‖ ≤ ‖eCurr‖ + ‖eCurr - ePrev‖ := by
    have h := norm_sub_le eCurr (eCurr - ePrev)
    rw [sub_sub_cancel] at h
    exact h
  have hprod : ((1 - ϑ) / ϑ) * (ϑ / (1 - ϑ)) = 1 := by
    field_simp [hϑ0.ne', hden.ne']
  have hterm : 0 ≤ (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖ :=
    mul_nonneg (div_nonneg hϑ0.le hden.le) (norm_nonneg _)
  calc
    ‖ePrev‖ ≤ 1 * ‖eCurr‖ + (((1 - ϑ) / ϑ) * (ϑ / (1 - ϑ))) * ‖eCurr - ePrev‖ := by
      rw [one_mul, hprod, one_mul]
      exact htri
    _ = 1 * ‖eCurr‖ + ((1 - ϑ) / ϑ) * ((ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖) := by ring
    _ ≤ M * ‖eCurr‖ + M * ((ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖) :=
      add_le_add (mul_le_mul_of_nonneg_right h1M (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h2M hterm)
    _ = M * vBDF2Lyapunov ϑ eCurr ePrev := by rw [vBDF2Lyapunov_def, mul_add]

/-- One-step telescoping inequality for `vBDF2Lyapunov`: if `ϑ < 1` and
`‖eNext - eCurr‖ ≤ ϑ * ‖eCurr - ePrev‖ + R`, then
`vBDF2Lyapunov ϑ eNext eCurr - vBDF2Lyapunov ϑ eCurr ePrev ≤ R / (1 - ϑ)`. -/
theorem vBDF2Lyapunov_step_le {ϑ R : ℝ} (hϑ1 : ϑ < 1)
    {eNext eCurr ePrev : E}
    (hstep : ‖eNext - eCurr‖ ≤ ϑ * ‖eCurr - ePrev‖ + R) :
    vBDF2Lyapunov ϑ eNext eCurr - vBDF2Lyapunov ϑ eCurr ePrev ≤ R / (1 - ϑ) := by
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  have hnorm_diff : ‖eNext‖ - ‖eCurr‖ ≤ ‖eNext - eCurr‖ := by
    have h := norm_add_le (eNext - eCurr) eCurr
    rw [sub_add_cancel] at h
    linarith
  have hcoef : 1 + ϑ / (1 - ϑ) = 1 / (1 - ϑ) := by
    field_simp [hden.ne']
    ring
  rw [vBDF2Lyapunov_def, vBDF2Lyapunov_def]
  calc
    (‖eNext‖ + (ϑ / (1 - ϑ)) * ‖eNext - eCurr‖) -
        (‖eCurr‖ + (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖)
      = (‖eNext‖ - ‖eCurr‖) + (ϑ / (1 - ϑ)) * ‖eNext - eCurr‖ -
          (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖ := by ring
    _ ≤ ‖eNext - eCurr‖ + (ϑ / (1 - ϑ)) * ‖eNext - eCurr‖ -
          (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖ := by linarith
    _ = (1 + ϑ / (1 - ϑ)) * ‖eNext - eCurr‖ - (ϑ / (1 - ϑ)) * ‖eCurr - ePrev‖ := by ring
    _ = (‖eNext - eCurr‖ - ϑ * ‖eCurr - ePrev‖) / (1 - ϑ) := by
        rw [hcoef]
        ring
    _ ≤ R / (1 - ϑ) := div_le_div_of_nonneg_right (by linarith) hden.le

private lemma vBDF2Lyapunov_init_le {ϑ : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ1 : ϑ < 1) (e1 e0 : E) :
    vBDF2Lyapunov ϑ e1 e0 ≤ (‖e1‖ + ‖e0‖) / (1 - ϑ) := by
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  have htri : ‖e1 - e0‖ ≤ ‖e1‖ + ‖e0‖ := norm_sub_le e1 e0
  rw [vBDF2Lyapunov_def, le_div_iff₀ hden]
  have hmul : (ϑ / (1 - ϑ)) * ‖e1 - e0‖ * (1 - ϑ) = ϑ * ‖e1 - e0‖ := by
    field_simp [hden.ne']
  calc
    (‖e1‖ + (ϑ / (1 - ϑ)) * ‖e1 - e0‖) * (1 - ϑ)
      = (1 - ϑ) * ‖e1‖ + ϑ * ‖e1 - e0‖ := by rw [add_mul, hmul]; ring
    _ ≤ (1 - ϑ) * ‖e1‖ + ϑ * (‖e1‖ + ‖e0‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htri hϑ0)
    _ = ‖e1‖ + ϑ * ‖e0‖ := by ring
    _ ≤ ‖e1‖ + 1 * ‖e0‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hϑ1.le (norm_nonneg _))
    _ = ‖e1‖ + ‖e0‖ := by ring

end Lyapunov

/-! ### Step-Size Threshold, Global Stability Constant, and Defect Propagation -/

section ThresholdAndConstants

/-- Explicit positive implicit step-size threshold
$h_{\max}(\rho_{\max}, L) = \frac{1 - \vartheta(\rho_{\max})}{2(L + 1)}$ absorbing the leading-level
implicit Lipschitz term in variable-step $\mathrm{BDF}2$ error propagation. -/
@[expose] noncomputable def vBDF2StepThreshold (ρMax L : ℝ) : ℝ :=
  (1 - vBDF2RatioFactor ρMax) / (2 * (L + 1))

/-- Explicit positive global stability constant
$C_{\mathrm{stab}}(T, \rho_{\max}, L) = \frac{2}{1 - \vartheta(\rho_{\max})}
\exp\bigl(\frac{6 L T}{1 - \vartheta(\rho_{\max})}\bigr)$ for variable-step $\mathrm{BDF}2$ error
propagation on $[0, T]$. -/
@[expose] noncomputable def vBDF2StabilityConst (T ρMax L : ℝ) : ℝ :=
  (2 / (1 - vBDF2RatioFactor ρMax)) * Real.exp (6 * L * T / (1 - vBDF2RatioFactor ρMax))

lemma vBDF2StepThreshold_def (ρMax L : ℝ) :
    vBDF2StepThreshold ρMax L = (1 - vBDF2RatioFactor ρMax) / (2 * (L + 1)) := rfl

lemma vBDF2StabilityConst_def (T ρMax L : ℝ) :
    vBDF2StabilityConst T ρMax L =
      (2 / (1 - vBDF2RatioFactor ρMax)) *
        Real.exp (6 * L * T / (1 - vBDF2RatioFactor ρMax)) := rfl

@[simp, grind =] lemma vBDF2StabilityConst_zero_L (T ρMax : ℝ) :
    vBDF2StabilityConst T ρMax 0 = 2 / (1 - vBDF2RatioFactor ρMax) := by
  simp [vBDF2StabilityConst]

@[simp, grind =] lemma vBDF2StabilityConst_zero_T (ρMax L : ℝ) :
    vBDF2StabilityConst 0 ρMax L = 2 / (1 - vBDF2RatioFactor ρMax) := by
  simp [vBDF2StabilityConst]

/-- Strict positivity of `vBDF2StepThreshold ρMax L` whenever `0 ≤ ρMax < 1 + √2` and `0 ≤ L`. -/
theorem vBDF2StepThreshold_pos {ρMax L : ℝ}
    (hρ0 : 0 ≤ ρMax) (hρ : ρMax < vBDF2ZeroStabBound) (hL : 0 ≤ L) :
    0 < vBDF2StepThreshold ρMax L := by
  have hϑ1 : vBDF2RatioFactor ρMax < 1 := (vBDF2RatioFactor_lt_one_iff hρ0).mpr hρ
  rw [vBDF2StepThreshold_def]
  exact div_pos (sub_pos.mpr hϑ1) (by linarith)

/-- Strict positivity of `vBDF2StabilityConst T ρMax L` whenever `0 ≤ ρMax < 1 + √2`. -/
theorem vBDF2StabilityConst_pos (T : ℝ) {ρMax : ℝ}
    (hρ0 : 0 ≤ ρMax) (hρ : ρMax < vBDF2ZeroStabBound) (L : ℝ) :
    0 < vBDF2StabilityConst T ρMax L := by
  have hϑ1 : vBDF2RatioFactor ρMax < 1 := (vBDF2RatioFactor_lt_one_iff hρ0).mpr hρ
  rw [vBDF2StabilityConst_def]
  exact mul_pos (div_pos zero_lt_two (sub_pos.mpr hϑ1)) (Real.exp_pos _)

/-- When `0 ≤ T`, `0 ≤ ρMax < 1 + √2`, and `0 ≤ L`, `1 ≤ vBDF2StabilityConst T ρMax L`. -/
theorem one_le_vBDF2StabilityConst {T ρMax L : ℝ}
    (hT : 0 ≤ T) (hρ0 : 0 ≤ ρMax) (hρ : ρMax < vBDF2ZeroStabBound) (hL : 0 ≤ L) :
    1 ≤ vBDF2StabilityConst T ρMax L := by
  have hϑ1 : vBDF2RatioFactor ρMax < 1 := (vBDF2RatioFactor_lt_one_iff hρ0).mpr hρ
  have hden : 0 < 1 - vBDF2RatioFactor ρMax := sub_pos.mpr hϑ1
  have hpre : 1 ≤ 2 / (1 - vBDF2RatioFactor ρMax) := by
    rw [le_div_iff₀ hden]
    linarith [vBDF2RatioFactor_nonneg hρ0]
  have hexp : 1 ≤ Real.exp (6 * L * T / (1 - vBDF2RatioFactor ρMax)) :=
    Real.one_le_exp (by positivity)
  rw [vBDF2StabilityConst_def]
  calc
    (1 : ℝ) = 1 * 1 := (mul_one 1).symm
    _ ≤ (2 / (1 - vBDF2RatioFactor ρMax)) *
        Real.exp (6 * L * T / (1 - vBDF2RatioFactor ρMax)) :=
      mul_le_mul hpre hexp zero_le_one (by positivity)

end ThresholdAndConstants

section Propagation

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma vBDF2Lyapunov_step_le_of_defect
    {ρ ρMax R : ℝ} (hρ0 : 0 ≤ ρ) (hρMax : ρ ≤ ρMax) (hρStab : ρMax < vBDF2ZeroStabBound)
    {eNext eCurr ePrev : E}
    (hdef : ‖vBDF2Coeff0 ρ • eNext + vBDF2Coeff1 ρ • eCurr + vBDF2Coeff2 ρ • ePrev‖ ≤ R) :
    vBDF2Lyapunov (vBDF2RatioFactor ρMax) eNext eCurr -
      vBDF2Lyapunov (vBDF2RatioFactor ρMax) eCurr ePrev ≤
        R / (1 - vBDF2RatioFactor ρMax) := by
  have hρMax0 : 0 ≤ ρMax := hρ0.trans hρMax
  let ϑ := vBDF2RatioFactor ρMax
  have hϑ1 : ϑ < 1 := (vBDF2RatioFactor_lt_one_iff hρMax0).mpr hρStab
  have hc0 : 1 ≤ vBDF2Coeff0 ρ := one_le_vBDF2Coeff0 hρ0
  have htel := vBDF2Coeff0_smul_diff_sub_ratio_eq hρ0 eNext eCurr ePrev
  have hnorm_comb :
      ‖(eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)‖ ≤ R := by
    have hsmul :
        vBDF2Coeff0 ρ * ‖(eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)‖ ≤ R := by
      rw [← abs_of_nonneg (zero_le_one.trans hc0), ← Real.norm_eq_abs, ← norm_smul, htel]
      exact hdef
    calc
      ‖(eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)‖
        = 1 * ‖(eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)‖ := (one_mul _).symm
      _ ≤ vBDF2Coeff0 ρ * ‖(eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)‖ :=
        mul_le_mul_of_nonneg_right hc0 (norm_nonneg _)
      _ ≤ R := hsmul
  have hrf_le : vBDF2RatioFactor ρ ≤ ϑ := monotoneOn_vBDF2RatioFactor hρ0 hρMax0 hρMax
  have hrf_nn : 0 ≤ vBDF2RatioFactor ρ := vBDF2RatioFactor_nonneg hρ0
  have hdiff : ‖eNext - eCurr‖ ≤ ϑ * ‖eCurr - ePrev‖ + R := by
    have htri :
        ‖eNext - eCurr‖ ≤
          ‖(eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev)‖ +
            ‖vBDF2RatioFactor ρ • (eCurr - ePrev)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le ((eNext - eCurr) - vBDF2RatioFactor ρ • (eCurr - ePrev))
          (vBDF2RatioFactor ρ • (eCurr - ePrev))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hrf_nn] at htri
    have hmono : vBDF2RatioFactor ρ * ‖eCurr - ePrev‖ ≤ ϑ * ‖eCurr - ePrev‖ :=
      mul_le_mul_of_nonneg_right hrf_le (norm_nonneg _)
    linarith [hnorm_comb]
  exact vBDF2Lyapunov_step_le hϑ1 hdiff

/-- Step-size-free pure zero-stability (`L = 0`) for variable-step $\mathrm{BDF}2$ on arbitrary
non-uniform meshes with adjacent ratios bounded strictly below `1 + √2`: valid for all `dtMax > 0`
with sharp prefactor `(1 - vBDF2RatioFactor ρMax)⁻¹`. -/
theorem norm_error_le_of_vBDF2_zero_stability
    {T ρMin ρMax K dtMax : ℝ} {N : ℕ} {t : ℕ → ℝ} {e : ℕ → E}
    (hρMin_pos : 0 < ρMin) (hρMinMax : ρMin ≤ ρMax)
    (hρStab : ρMax < vBDF2ZeroStabBound) (hK : 0 ≤ K) (hdtMax : 0 < dtMax)
    (ht0 : t 0 = 0) (htN : t N ≤ T)
    (hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax)
    (hratio : ∀ n, 1 ≤ n → n < N → (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc ρMin ρMax)
    (hdef : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      ‖vBDF2Coeff0 ρ • e (n + 1) + vBDF2Coeff1 ρ • e n + vBDF2Coeff2 ρ • e (n - 1)‖ ≤
        K * dt ^ 3) :
    ∀ k ≤ N,
      ‖e k‖ ≤ (1 - vBDF2RatioFactor ρMax)⁻¹ * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) := by
  have hρMax0 : 0 ≤ ρMax := (hρMin_pos.trans_le hρMinMax).le
  let ϑ := vBDF2RatioFactor ρMax
  have hϑ0 : 0 ≤ ϑ := vBDF2RatioFactor_nonneg hρMax0
  have hϑ1 : ϑ < 1 := (vBDF2RatioFactor_lt_one_iff hρMax0).mpr hρStab
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  have ht_pos : ∀ n < N, 0 < t (n + 1) - t n := fun n hn ↦ (hgrid n hn).1
  have hT_nn : 0 ≤ T := (grid_nonneg_of_zero ht0 ht_pos le_rfl).trans htN
  intro k hk
  rcases k with _ | k
  · -- Step 1: base case k = 0
    have h1 : 1 ≤ (1 - ϑ)⁻¹ := (one_le_inv₀ hden).mpr (by linarith)
    have hKT : 0 ≤ K * T * dtMax ^ 2 := by positivity
    calc
      ‖e 0‖ = 1 * ‖e 0‖ := (one_mul _).symm
      _ ≤ (1 - ϑ)⁻¹ * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) :=
        mul_le_mul h1 (by linarith [norm_nonneg (e 1)]) (norm_nonneg _) (inv_nonneg.mpr hden.le)
  · -- Step 2: telescope Lyapunov functional across steps 1 ≤ m < N
    have htel : ∀ m, m + 1 ≤ N →
        vBDF2Lyapunov ϑ (e (m + 1)) (e m) ≤
          vBDF2Lyapunov ϑ (e 1) (e 0) + (K * dtMax ^ 2 / (1 - ϑ)) * (t (m + 1) - t 1) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hmN
        let dt := t (m + 2) - t (m + 1)
        have hm_lt : m + 1 < N := by omega
        have hdt_pos : 0 < dt := (hgrid (m + 1) hm_lt).1
        have hdt_le : dt ≤ dtMax := (hgrid (m + 1) hm_lt).2
        have hrat := hratio (m + 1) (by omega) hm_lt
        have hd := hdef (m + 1) (by omega) hm_lt
        have hR_le : K * dt ^ 3 ≤ K * dtMax ^ 2 * dt :=
          mul_cube_le_sq_mul hK hdt_pos hdt_le
        have hstep := vBDF2Lyapunov_step_le_of_defect (hρMin_pos.le.trans hrat.1) hrat.2 hρStab
          (hd.trans hR_le)
        have hprev := ih (by omega)
        have hsplit : t (m + 2) - t 1 = (t (m + 1) - t 1) + dt := by dsimp only [dt]; ring
        rw [hsplit, mul_add]
        have hstep' : vBDF2Lyapunov ϑ (e (m + 2)) (e (m + 1)) -
            vBDF2Lyapunov ϑ (e (m + 1)) (e m) ≤ (K * dtMax ^ 2 / (1 - ϑ)) * dt :=
          hstep.trans_eq (by ring)
        linarith
    -- Step 3: conclude nodal error bound from Lyapunov coercivity
    have hk_tel := htel k hk
    have ht_diff_le : t (k + 1) - t 1 ≤ T := by
      have ht1_nn : 0 ≤ t 1 := grid_nonneg_of_zero ht0 ht_pos (by omega)
      have htk_le : t (k + 1) ≤ T := (grid_le_of_le ht_pos hk le_rfl).trans htN
      linarith
    have hV1 := vBDF2Lyapunov_init_le hϑ0 hϑ1 (e 1) (e 0)
    have hnorm := norm_le_vBDF2Lyapunov hϑ0 hϑ1 (e (k + 1)) (e k)
    have hK_term : (K * dtMax ^ 2 / (1 - ϑ)) * (t (k + 1) - t 1) ≤
        (K * dtMax ^ 2 / (1 - ϑ)) * T :=
      mul_le_mul_of_nonneg_left ht_diff_le (by positivity)
    calc
      ‖e (k + 1)‖ ≤ vBDF2Lyapunov ϑ (e (k + 1)) (e k) := hnorm
      _ ≤ (‖e 1‖ + ‖e 0‖) / (1 - ϑ) + (K * dtMax ^ 2 / (1 - ϑ)) * T := by linarith
      _ = (1 - ϑ)⁻¹ * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) := by
          have hd_ne : 1 - ϑ ≠ 0 := hden.ne'
          field_simp [hd_ne]

private lemma integrating_factor_step_le
    {ϑ L K dtMax tCurr tNext MCurr VNext : ℝ}
    (hϑ1 : ϑ < 1) (hL : 0 ≤ L) (hK : 0 ≤ K) (hdtMax : 0 < dtMax)
    (hMCurr : 0 ≤ MCurr)
    (hdt_pos : 0 < tNext - tCurr) (hdt_le : tNext - tCurr ≤ dtMax)
    (hdtThresh : dtMax ≤ (1 - ϑ) / (2 * (L + 1)))
    (hCurr_nn : 0 ≤ tCurr)
    (hstep : VNext - MCurr ≤
      ((tNext - tCurr) * L * (VNext + 2 * MCurr) + K * (tNext - tCurr) ^ 3) / (1 - ϑ)) :
    let γ := L / (1 - ϑ)
    Real.exp (-(6 * γ * tNext)) * max MCurr VNext - Real.exp (-(6 * γ * tCurr)) * MCurr ≤
      (2 * K / (1 - ϑ)) * dtMax ^ 2 * (tNext - tCurr) := by
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  let dt := tNext - tCurr
  let γ := L / (1 - ϑ)
  have hγ_nn : 0 ≤ γ := div_nonneg hL hden.le
  -- Step 1: bound the right-hand side by (γ * dt) * VNext + 2 * (γ * dt) * MCurr + ...
  have hdt3 : K * dt ^ 3 ≤ K * dtMax ^ 2 * dt := mul_cube_le_sq_mul hK hdt_pos hdt_le
  have hR_bound : (dt * L * (VNext + 2 * MCurr) + K * dt ^ 3) / (1 - ϑ) ≤
      (γ * dt) * VNext + 2 * (γ * dt) * MCurr + (K / (1 - ϑ)) * dtMax ^ 2 * dt := by
    calc
      (dt * L * (VNext + 2 * MCurr) + K * dt ^ 3) / (1 - ϑ)
        ≤ (dt * L * (VNext + 2 * MCurr) + K * dtMax ^ 2 * dt) / (1 - ϑ) :=
          div_le_div_of_nonneg_right (by linarith) hden.le
      _ = (γ * dt) * VNext + 2 * (γ * dt) * MCurr + (K / (1 - ϑ)) * dtMax ^ 2 * dt := by
          dsimp only [γ]; ring
  -- Step 2: absorb the implicit leading term via x = γ * dt ≤ 1 / 2
  let x := γ * dt
  have hx0 : 0 ≤ x := mul_nonneg hγ_nn hdt_pos.le
  have hx_half : x ≤ 1 / 2 := by
    calc
      x ≤ (L / (1 - ϑ)) * ((1 - ϑ) / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_left (hdt_le.trans hdtThresh) hγ_nn
      _ = L / (2 * (L + 1)) := by field_simp [hden.ne', show (2 * (L + 1) : ℝ) ≠ 0 by linarith]
      _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) zero_lt_two]; linarith
  have h1x_pos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ 2 := by rw [inv_le_comm₀ h1x_pos zero_lt_two]; linarith
  have hlin : (1 - x) * VNext ≤ (1 + 2 * x) * MCurr + (K / (1 - ϑ)) * dtMax ^ 2 * dt := by
    dsimp only [x, dt] at *; linarith
  have hV_next : VNext ≤ Real.exp (6 * x) * MCurr + (2 * K / (1 - ϑ)) * dtMax ^ 2 * dt := by
    have hmul := mul_le_mul_of_nonneg_left hlin (inv_nonneg.mpr h1x_pos.le)
    rw [inv_mul_cancel_left₀ h1x_pos.ne'] at hmul
    have hdiv : VNext ≤ ((1 + 2 * x) / (1 - x)) * MCurr +
        (1 - x)⁻¹ * ((K / (1 - ϑ)) * dtMax ^ 2 * dt) := hmul.trans_eq (by ring)
    exact (hdiv.trans (add_le_add
      (mul_le_mul_of_nonneg_right (one_add_two_div_one_sub_le_exp hx0 hx_half) hMCurr)
      (mul_le_mul_of_nonneg_right hinv_le (by positivity)))).trans_eq (by ring)
  have hM_next : max MCurr VNext ≤
      Real.exp (6 * x) * MCurr + (2 * K / (1 - ϑ)) * dtMax ^ 2 * dt := by
    refine max_le ?_ hV_next
    have hexp1 : 1 ≤ Real.exp (6 * x) := Real.one_le_exp (by positivity)
    have hK_nn : 0 ≤ (2 * K / (1 - ϑ)) * dtMax ^ 2 * dt := by positivity
    linarith [mul_le_mul_of_nonneg_right hexp1 hMCurr]
  -- Step 3: multiply by the integrating factor exp(-6 * γ * tNext)
  have htNext_nn : 0 ≤ tNext := by linarith [hCurr_nn, hdt_pos.le]
  have hexp_le1 : Real.exp (-(6 * γ * tNext)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hγ_nn) htNext_nn))
  have hexp_prod : Real.exp (-(6 * γ * tNext)) * Real.exp (6 * x) =
      Real.exp (-(6 * γ * tCurr)) := by
    rw [← Real.exp_add]; congr 1; dsimp only [x, dt]; ring
  have hmul_if := mul_le_mul_of_nonneg_left hM_next (Real.exp_pos (-(6 * γ * tNext))).le
  calc
    Real.exp (-(6 * γ * tNext)) * max MCurr VNext - Real.exp (-(6 * γ * tCurr)) * MCurr
      ≤ Real.exp (-(6 * γ * tNext)) *
          (Real.exp (6 * x) * MCurr + (2 * K / (1 - ϑ)) * dtMax ^ 2 * dt) -
          Real.exp (-(6 * γ * tCurr)) * MCurr := by linarith
    _ = Real.exp (-(6 * γ * tNext)) * ((2 * K / (1 - ϑ)) * dtMax ^ 2 * dt) := by
        rw [mul_add, ← mul_assoc, hexp_prod]; ring
    _ ≤ 1 * ((2 * K / (1 - ϑ)) * dtMax ^ 2 * dt) :=
        mul_le_mul_of_nonneg_right hexp_le1 (by positivity)
    _ = (2 * K / (1 - ϑ)) * dtMax ^ 2 * (tNext - tCurr) := by dsimp only [dt]; ring

/-- **Master Implicit Variable-Step $\mathrm{BDF}2$ Error Propagation Theorem**: for any seminormed
space `E`, any `ℕ`-indexed mesh `t` on `[0, T]` with positive steps `≤ dtMax ≤
vBDF2StepThreshold ρMax L` and adjacent step ratios in `[ρMin, ρMax]` with `ρMax < 1 + √2`, and any
error sequence `e : ℕ → E` satisfying the three-level implicit Lipschitz defect bound, every nodal
error `‖e k‖` (`k ≤ N`) is bounded by
`vBDF2StabilityConst T ρMax L * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2)`. -/
theorem norm_error_le_of_vBDF2_defect_bound
    {T ρMin ρMax L K dtMax : ℝ} {N : ℕ} {t : ℕ → ℝ} {e : ℕ → E}
    (hT : 0 ≤ T) (hρMin_pos : 0 < ρMin) (hρMinMax : ρMin ≤ ρMax)
    (hρStab : ρMax < vBDF2ZeroStabBound) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hdtMax : 0 < dtMax) (hdtThresh : dtMax ≤ vBDF2StepThreshold ρMax L)
    (hN : 1 ≤ N) (ht0 : t 0 = 0) (htN : t N ≤ T)
    (hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax)
    (hratio : ∀ n, 1 ≤ n → n < N → (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc ρMin ρMax)
    (hdef : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      ‖vBDF2Coeff0 ρ • e (n + 1) + vBDF2Coeff1 ρ • e n + vBDF2Coeff2 ρ • e (n - 1)‖ ≤
        dt * L * (‖e (n + 1)‖ + ‖e n‖ + ‖e (n - 1)‖) + K * dt ^ 3) :
    ∀ k ≤ N,
      ‖e k‖ ≤ vBDF2StabilityConst T ρMax L * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) := by
  have hρMax0 : 0 ≤ ρMax := (hρMin_pos.trans_le hρMinMax).le
  let ϑ := vBDF2RatioFactor ρMax
  have hϑ0 : 0 ≤ ϑ := vBDF2RatioFactor_nonneg hρMax0
  have hϑ1 : ϑ < 1 := (vBDF2RatioFactor_lt_one_iff hρMax0).mpr hρStab
  have hden : 0 < 1 - ϑ := sub_pos.mpr hϑ1
  let γ : ℝ := L / (1 - ϑ)
  have hγ_nn : 0 ≤ γ := div_nonneg hL hden.le
  have ht_pos : ∀ n < N, 0 < t (n + 1) - t n := fun n hn ↦ (hgrid n hn).1
  -- Step 1: construct Lyapunov sequence V and running maximum Mseq
  let V : ℕ → ℝ := fun m ↦ match m with
    | 0 => ‖e 0‖
    | n + 1 => vBDF2Lyapunov ϑ (e (n + 1)) (e n)
  have hnorm_le_V : ∀ m, ‖e m‖ ≤ V m := fun m ↦ by
    cases m with
    | zero => exact le_rfl
    | succ n => exact norm_le_vBDF2Lyapunov hϑ0 hϑ1 (e (n + 1)) (e n)
  let Mseq : ℕ → ℝ := runningMax V
  have hM_nn : ∀ m, 0 ≤ Mseq m := fun m ↦
    (norm_nonneg (e 0)).trans (le_runningMax V (Nat.zero_le m))
  have hM1_le : Mseq 1 ≤ 2 * ((‖e 1‖ + ‖e 0‖) / (1 - ϑ)) := by
    change max ‖e 0‖ (vBDF2Lyapunov ϑ (e 1) (e 0)) ≤ _
    have hV1 := vBDF2Lyapunov_init_le hϑ0 hϑ1 (e 1) (e 0)
    have h0_le : ‖e 0‖ ≤ (‖e 1‖ + ‖e 0‖) / (1 - ϑ) := by
      rw [le_div_iff₀ hden]
      nlinarith [norm_nonneg (e 0), norm_nonneg (e 1), hϑ1]
    have hnonneg : 0 ≤ (‖e 1‖ + ‖e 0‖) / (1 - ϑ) := by positivity
    exact (max_le h0_le hV1).trans (by linarith)
  -- Step 2: telescope the integrating-factor running-maximum bound by induction
  have htel_if : ∀ m, m + 1 ≤ N →
      Real.exp (-(6 * γ * t (m + 1))) * Mseq (m + 1) ≤
        Real.exp (-(6 * γ * t 1)) * Mseq 1 +
          (2 * K / (1 - ϑ)) * dtMax ^ 2 * (t (m + 1) - t 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hmN
      have hm_lt : m + 1 < N := by omega
      have hdt_pos : 0 < t (m + 2) - t (m + 1) := (hgrid (m + 1) hm_lt).1
      have hdt_le : t (m + 2) - t (m + 1) ≤ dtMax := (hgrid (m + 1) hm_lt).2
      have hrat := hratio (m + 1) (by omega) hm_lt
      have hd := hdef (m + 1) (by omega) hm_lt
      have he_next : ‖e (m + 2)‖ ≤ V (m + 2) := hnorm_le_V (m + 2)
      have he_curr : ‖e (m + 1)‖ ≤ Mseq (m + 1) :=
        (hnorm_le_V (m + 1)).trans (le_runningMax V (le_rfl : m + 1 ≤ m + 1))
      have he_prev : ‖e m‖ ≤ Mseq (m + 1) :=
        (hnorm_le_V m).trans (le_runningMax V (by omega))
      have hR_le :
          (t (m + 2) - t (m + 1)) * L * (‖e (m + 2)‖ + ‖e (m + 1)‖ + ‖e m‖) +
              K * (t (m + 2) - t (m + 1)) ^ 3 ≤
            (t (m + 2) - t (m + 1)) * L * (V (m + 2) + 2 * Mseq (m + 1)) +
              K * (t (m + 2) - t (m + 1)) ^ 3 := by
        have hsum : ‖e (m + 2)‖ + ‖e (m + 1)‖ + ‖e m‖ ≤ V (m + 2) + 2 * Mseq (m + 1) := by
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) le_rfl
      have hV_step := vBDF2Lyapunov_step_le_of_defect (hρMin_pos.le.trans hrat.1) hrat.2 hρStab
        (hd.trans hR_le)
      have hV_le_M : V (m + 1) ≤ Mseq (m + 1) := le_runningMax V (le_rfl : m + 1 ≤ m + 1)
      have hVM_step : V (m + 2) - Mseq (m + 1) ≤
          ((t (m + 2) - t (m + 1)) * L * (V (m + 2) + 2 * Mseq (m + 1)) +
            K * (t (m + 2) - t (m + 1)) ^ 3) / (1 - ϑ) := by
        change vBDF2Lyapunov ϑ (e (m + 2)) (e (m + 1)) - Mseq (m + 1) ≤ _
        change vBDF2Lyapunov ϑ (e (m + 1)) (e m) ≤ Mseq (m + 1) at hV_le_M
        change vBDF2Lyapunov ϑ (e (m + 2)) (e (m + 1)) -
          vBDF2Lyapunov ϑ (e (m + 1)) (e m) ≤ _ at hV_step
        linarith
      have ht_curr_nn : 0 ≤ t (m + 1) := grid_nonneg_of_zero ht0 ht_pos (by omega)
      have hif_step := integrating_factor_step_le hϑ1 hL hK hdtMax (hM_nn (m + 1))
        hdt_pos hdt_le hdtThresh ht_curr_nn hVM_step
      have hprev := ih (by omega)
      change Real.exp (-(6 * γ * t (m + 2))) * max (Mseq (m + 1)) (V (m + 2)) ≤ _
      have hsplit : t (m + 2) - t 1 = (t (m + 1) - t 1) + (t (m + 2) - t (m + 1)) := by ring
      rw [hsplit, mul_add]
      linarith
  -- Step 3: peel off the integrating factor and bound Mseq k for all k ≤ N
  intro k hkN
  rcases k with _ | k
  · have hstab_ge1 := one_le_vBDF2StabilityConst hT hρMax0 hρStab hL
    have hKT_nn : 0 ≤ K * T * dtMax ^ 2 := by positivity
    calc
      ‖e 0‖ = 1 * ‖e 0‖ := (one_mul _).symm
      _ ≤ vBDF2StabilityConst T ρMax L * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) :=
        mul_le_mul hstab_ge1 (by linarith [norm_nonneg (e 1)]) (norm_nonneg _)
          (zero_le_one.trans hstab_ge1)
  · have htk_if := htel_if k hkN
    have ht1_nn : 0 ≤ t 1 := grid_nonneg_of_zero ht0 ht_pos hN
    have htk_le_T : t (k + 1) ≤ T := (grid_le_of_le ht_pos hkN le_rfl).trans htN
    have hexp_t1_le1 : Real.exp (-(6 * γ * t 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by norm_num) hγ_nn) ht1_nn))
    have hterm1 : Real.exp (-(6 * γ * t 1)) * Mseq 1 ≤ 2 * ((‖e 1‖ + ‖e 0‖) / (1 - ϑ)) := by
      calc
        Real.exp (-(6 * γ * t 1)) * Mseq 1 ≤ 1 * Mseq 1 :=
          mul_le_mul_of_nonneg_right hexp_t1_le1 (hM_nn 1)
        _ = Mseq 1 := one_mul _
        _ ≤ 2 * ((‖e 1‖ + ‖e 0‖) / (1 - ϑ)) := hM1_le
    have hterm2 : (2 * K / (1 - ϑ)) * dtMax ^ 2 * (t (k + 1) - t 1) ≤
        (2 * K / (1 - ϑ)) * dtMax ^ 2 * T :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hscaled : Real.exp (-(6 * γ * t (k + 1))) * Mseq (k + 1) ≤
        (2 / (1 - ϑ)) * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) := by
      have hsum : 2 * ((‖e 1‖ + ‖e 0‖) / (1 - ϑ)) + (2 * K / (1 - ϑ)) * dtMax ^ 2 * T =
          (2 / (1 - ϑ)) * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) := by ring
      linarith
    have hMk : Mseq (k + 1) ≤
        Real.exp (6 * γ * t (k + 1)) *
          ((2 / (1 - ϑ)) * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hscaled (Real.exp_pos (6 * γ * t (k + 1))).le
      have hexp_cancel : Real.exp (6 * γ * t (k + 1)) * Real.exp (-(6 * γ * t (k + 1))) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rwa [← mul_assoc, hexp_cancel, one_mul] at hmul
    have hexp_mono : Real.exp (6 * γ * t (k + 1)) ≤ Real.exp (6 * γ * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htk_le_T (mul_nonneg (by norm_num) hγ_nn))
    have hek_le_M : ‖e (k + 1)‖ ≤ Mseq (k + 1) :=
      (hnorm_le_V (k + 1)).trans (le_runningMax V (le_rfl : k + 1 ≤ k + 1))
    rw [vBDF2StabilityConst_def]
    have hγ_eq : 6 * L * T / (1 - ϑ) = 6 * γ * T := by dsimp only [γ]; ring
    rw [hγ_eq]
    calc
      ‖e (k + 1)‖ ≤ Mseq (k + 1) := hek_le_M
      _ ≤ Real.exp (6 * γ * T) * ((2 / (1 - ϑ)) * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2)) :=
        hMk.trans (mul_le_mul_of_nonneg_right hexp_mono (by positivity))
      _ = (2 / (1 - ϑ)) * Real.exp (6 * γ * T) * (‖e 1‖ + ‖e 0‖ + K * T * dtMax ^ 2) := by ring

end Propagation

/-! ### Implicit Step Solvability and Global ODE Convergence -/

section ODEConvergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Banach Contraction Solvability of One Implicit $\mathrm{vBDF}2$ Step**: on any complete
normed space `E`, if `g : E → E` is `L`-Lipschitz (`0 ≤ L`), `0 ≤ ρ`, `0 < dt`, and
`dt * L < vBDF2Coeff0 ρ`, then there exists a unique `uNext : E` solving
`vBDF2Diff dt ρ uNext uCurr uPrev = g uNext`. -/
theorem existsUnique_vBDF2Diff_eq [CompleteSpace E]
    {g : E → E} {L dt ρ : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hdt : 0 < dt)
    (hsmall : dt * L < vBDF2Coeff0 ρ)
    (hg_lip : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (uCurr uPrev : E) :
    ∃! uNext : E, vBDF2Diff dt ρ uNext uCurr uPrev = g uNext := by
  have hc0_pos : 0 < vBDF2Coeff0 ρ := vBDF2Coeff0_pos hρ
  let q : ℝ := dt * L / vBDF2Coeff0 ρ
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt1 : q < 1 := (div_lt_one hc0_pos).mpr hsmall
  let Φ : E → E := fun u ↦
    (vBDF2Coeff0 ρ)⁻¹ • (dt • g u - vBDF2Coeff1 ρ • uCurr - vBDF2Coeff2 ρ • uPrev)
  have hΦ_lip : LipschitzWith ⟨q, hq_nn⟩ Φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm]
    have hdiff : Φ x - Φ y = (dt / vBDF2Coeff0 ρ) • (g x - g y) := by
      dsimp only [Φ]
      rw [div_eq_inv_mul, mul_smul]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hdt hc0_pos)]
    calc
      (dt / vBDF2Coeff0 ρ) * ‖g x - g y‖
        ≤ (dt / vBDF2Coeff0 ρ) * (L * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hg_lip x y) (by positivity)
      _ = q * ‖x - y‖ := by dsimp only [q]; ring
  have hcon : ContractingWith ⟨q, hq_nn⟩ Φ := ⟨hq_lt1, hΦ_lip⟩
  have hequiv : ∀ u : E, vBDF2Diff dt ρ u uCurr uPrev = g u ↔ Φ u = u := fun u ↦ by
    constructor
    · intro h
      have hsmul := (smul_vBDF2Diff_of_ne_zero hdt.ne' ρ u uCurr uPrev).symm.trans
        (congrArg (dt • ·) h)
      have hiso : vBDF2Coeff0 ρ • u =
          dt • g u - vBDF2Coeff1 ρ • uCurr - vBDF2Coeff2 ρ • uPrev := by
        calc
          vBDF2Coeff0 ρ • u
            = (vBDF2Coeff0 ρ • u + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev) -
                vBDF2Coeff1 ρ • uCurr - vBDF2Coeff2 ρ • uPrev := by module
          _ = dt • g u - vBDF2Coeff1 ρ • uCurr - vBDF2Coeff2 ρ • uPrev := by rw [← hsmul]
      dsimp only [Φ]
      rw [← hiso, inv_smul_smul₀ hc0_pos.ne']
    · intro h
      have hsmul : vBDF2Coeff0 ρ • u =
          dt • g u - vBDF2Coeff1 ρ • uCurr - vBDF2Coeff2 ρ • uPrev := by
        calc
          vBDF2Coeff0 ρ • u = vBDF2Coeff0 ρ • Φ u := by rw [h]
          _ = dt • g u - vBDF2Coeff1 ρ • uCurr - vBDF2Coeff2 ρ • uPrev :=
            smul_inv_smul₀ hc0_pos.ne' _
      have hcomb : vBDF2Coeff0 ρ • u + vBDF2Coeff1 ρ • uCurr + vBDF2Coeff2 ρ • uPrev =
          dt • g u := by
        rw [hsmul]; module
      rw [vBDF2Diff_def, hcomb, inv_smul_smul₀ hdt.ne']
  let uStar := ContractingWith.fixedPoint Φ hcon
  refine ⟨uStar, (hequiv uStar).mpr hcon.fixedPoint_isFixedPt,
    fun y hy ↦ hcon.fixedPoint_unique ((hequiv y).mp hy)⟩

/-- **Global Variable-Step $\mathrm{BDF}2$ ODE Error Bound**: for any smooth solution `u` of
`u' s = f s (u s)` on `[0, T]` with `‖u''' s‖ ≤ M₃` and `f` `L`-Lipschitz in its state argument,
any discrete solution `U` satisfying `vBDF2Diff dt ρ (U (n+1)) (U n) (U (n-1)) = f (t (n+1))
(U (n+1))` on a mesh with step ratios in `[ρMin, ρMax] ⊂ (0, 1 + √2)` and `dtMax ≤
vBDF2StepThreshold ρMax L` obeys
`‖U k - u (t k)‖ ≤ vBDF2StabilityConst T ρMax L * (‖U 1 - u (t 1)‖ + ‖U 0 - u 0‖ +
((1 + ρMin⁻¹) / 6) * M₃ * T * dtMax ^ 2)` for all `k ≤ N`. -/
theorem norm_vBDF2_ode_error_le
    {f : ℝ → E → E} {u u' u'' u''' : ℝ → E}
    {T ρMin ρMax L M₃ dtMax : ℝ} {N : ℕ} {t : ℕ → ℝ} {U : ℕ → E}
    (hT : 0 ≤ T) (hρMin_pos : 0 < ρMin) (hρMinMax : ρMin ≤ ρMax)
    (hρStab : ρMax < vBDF2ZeroStabBound) (hL : 0 ≤ L)
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x y : E, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u'' (u''' s) s)
    (hode : ∀ s ∈ Set.Icc 0 T, u' s = f s (u s))
    (hM₃ : ∀ s ∈ Set.Icc 0 T, ‖u''' s‖ ≤ M₃)
    (hdtMax : 0 < dtMax) (hdtThresh : dtMax ≤ vBDF2StepThreshold ρMax L)
    (hN : 1 ≤ N) (ht0 : t 0 = 0) (htN : t N ≤ T)
    (hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax)
    (hratio : ∀ n, 1 ≤ n → n < N → (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc ρMin ρMax)
    (hsteps : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      vBDF2Diff dt ρ (U (n + 1)) (U n) (U (n - 1)) = f (t (n + 1)) (U (n + 1))) :
    let K := ((1 + ρMin⁻¹) / 6) * M₃
    ∀ k ≤ N,
      ‖U k - u (t k)‖ ≤
        vBDF2StabilityConst T ρMax L *
          (‖U 1 - u (t 1)‖ + ‖U 0 - u 0‖ + K * T * dtMax ^ 2) := by
  intro K
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, hT⟩)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have ht_pos : ∀ n < N, 0 < t (n + 1) - t n := fun n hn ↦ (hgrid n hn).1
  -- Step 1: verify three-level implicit Lipschitz defect bound for e m = U m - u (t m)
  let e : ℕ → E := fun m ↦ U m - u (t m)
  have hdef : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      ‖vBDF2Coeff0 ρ • e (n + 1) + vBDF2Coeff1 ρ • e n + vBDF2Coeff2 ρ • e (n - 1)‖ ≤
        dt * L * (‖e (n + 1)‖ + ‖e n‖ + ‖e (n - 1)‖) + K * dt ^ 3 := by
    intro n hn1 hnN
    let dt := t (n + 1) - t n
    let dtPrev := t n - t (n - 1)
    let ρ := dt / dtPrev
    have hdt : 0 < dt := (hgrid n hnN).1
    have hdtPrev : 0 < dtPrev := by
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn1
      have hp := (hgrid (n - 1) (by omega)).1
      dsimp only [dtPrev]
      rwa [hsub] at hp
    have htPrev_nn : 0 ≤ t (n - 1) := grid_nonneg_of_zero ht0 ht_pos (by omega)
    have htNext_le : t (n + 1) ≤ T := (grid_le_of_le ht_pos (by omega) le_rfl).trans htN
    have hsub_Icc : Set.Icc (t (n - 1)) (t (n + 1)) ⊆ Set.Icc 0 T := fun s hs ↦
      ⟨htPrev_nn.trans hs.1, hs.2.trans htNext_le⟩
    have htNext_mem : t (n + 1) ∈ Set.Icc 0 T := hsub_Icc ⟨by linarith, le_rfl⟩
    have htrunc := norm_vBDF2_truncation_le hdtPrev hdt
      (by dsimp only [dtPrev]; ring : t n = t (n - 1) + dtPrev)
      (by dsimp only [dt]; ring : t (n + 1) = t n + dt)
      rfl hρMin_pos (hratio n hn1 hnN).1
      (fun s hs ↦ hu s (hsub_Icc hs))
      (fun s hs ↦ hu' s (hsub_Icc hs))
      (fun s hs ↦ hu'' s (hsub_Icc hs))
      (fun s hs ↦ hM₃ s (hsub_Icc hs))
    have hstep_smul :
        vBDF2Coeff0 ρ • U (n + 1) + vBDF2Coeff1 ρ • U n + vBDF2Coeff2 ρ • U (n - 1) =
          dt • f (t (n + 1)) (U (n + 1)) :=
      (smul_vBDF2Diff_of_ne_zero hdt.ne' ρ (U (n + 1)) (U n) (U (n - 1))).symm.trans
        (congrArg (dt • ·) (hsteps n hn1 hnN))
    let τ := (vBDF2Coeff0 ρ • u (t (n + 1)) + vBDF2Coeff1 ρ • u (t n) +
      vBDF2Coeff2 ρ • u (t (n - 1))) - dt • u' (t (n + 1))
    have hid :
        vBDF2Coeff0 ρ • e (n + 1) + vBDF2Coeff1 ρ • e n + vBDF2Coeff2 ρ • e (n - 1) =
          dt • (f (t (n + 1)) (U (n + 1)) - f (t (n + 1)) (u (t (n + 1)))) - τ := by
      dsimp only [e, τ]
      rw [hode (t (n + 1)) htNext_mem]
      have hlin :
          vBDF2Coeff0 ρ • (U (n + 1) - u (t (n + 1))) + vBDF2Coeff1 ρ • (U n - u (t n)) +
            vBDF2Coeff2 ρ • (U (n - 1) - u (t (n - 1))) =
          (vBDF2Coeff0 ρ • U (n + 1) + vBDF2Coeff1 ρ • U n + vBDF2Coeff2 ρ • U (n - 1)) -
            (vBDF2Coeff0 ρ • u (t (n + 1)) + vBDF2Coeff1 ρ • u (t n) +
              vBDF2Coeff2 ρ • u (t (n - 1))) := by module
      rw [hlin, hstep_smul]
      module
    dsimp only
    change ‖vBDF2Coeff0 ρ • e (n + 1) + vBDF2Coeff1 ρ • e n + vBDF2Coeff2 ρ • e (n - 1)‖ ≤
      dt * L * (‖e (n + 1)‖ + ‖e n‖ + ‖e (n - 1)‖) + K * dt ^ 3
    rw [hid]
    have hf_bd : ‖dt • (f (t (n + 1)) (U (n + 1)) - f (t (n + 1)) (u (t (n + 1))))‖ ≤
        dt * L * (‖e (n + 1)‖ + ‖e n‖ + ‖e (n - 1)‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdt]
      calc
        dt * ‖f (t (n + 1)) (U (n + 1)) - f (t (n + 1)) (u (t (n + 1)))‖
          ≤ dt * (L * ‖e (n + 1)‖) :=
            mul_le_mul_of_nonneg_left (hf_lip (t (n + 1)) htNext_mem _ _) hdt.le
        _ = (dt * L) * ‖e (n + 1)‖ := (mul_assoc dt L _).symm
        _ ≤ (dt * L) * (‖e (n + 1)‖ + ‖e n‖ + ‖e (n - 1)‖) :=
            mul_le_mul_of_nonneg_left
              (by linarith [norm_nonneg (e n), norm_nonneg (e (n - 1))])
              (mul_nonneg hdt.le hL)
    exact (norm_sub_le _ _).trans (add_le_add hf_bd htrunc)
  -- Step 2: apply master implicit defect propagation bound
  have hprop := norm_error_le_of_vBDF2_defect_bound hT hρMin_pos hρMinMax hρStab hL hK_nn
    hdtMax hdtThresh hN ht0 htN hgrid hratio hdef
  intro k hkN
  simpa [e, ht0] using hprop k hkN

/-- Pure $O(\Delta t_{\max}^2)$ corollary of `norm_vBDF2_ode_error_le` when `U 0 = u 0` and the
starter step satisfies `‖U 1 - u (t 1)‖ ≤ C₁ * dtMax ^ 2`. -/
theorem norm_vBDF2_ode_error_le_sq
    {f : ℝ → E → E} {u u' u'' u''' : ℝ → E}
    {T ρMin ρMax L M₃ C₁ dtMax : ℝ} {N : ℕ} {t : ℕ → ℝ} {U : ℕ → E}
    (hT : 0 ≤ T) (hρMin_pos : 0 < ρMin) (hρMinMax : ρMin ≤ ρMax)
    (hρStab : ρMax < vBDF2ZeroStabBound) (hL : 0 ≤ L)
    (hf_lip : ∀ s ∈ Set.Icc 0 T, ∀ x y : E, ‖f s x - f s y‖ ≤ L * ‖x - y‖)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (u' s) s)
    (hu' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u' (u'' s) s)
    (hu'' : ∀ s ∈ Set.Icc 0 T, HasDerivAt u'' (u''' s) s)
    (hode : ∀ s ∈ Set.Icc 0 T, u' s = f s (u s))
    (hM₃ : ∀ s ∈ Set.Icc 0 T, ‖u''' s‖ ≤ M₃)
    (hdtMax : 0 < dtMax) (hdtThresh : dtMax ≤ vBDF2StepThreshold ρMax L)
    (hN : 1 ≤ N) (ht0 : t 0 = 0) (htN : t N ≤ T)
    (hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax)
    (hratio : ∀ n, 1 ≤ n → n < N → (t (n + 1) - t n) / (t n - t (n - 1)) ∈ Set.Icc ρMin ρMax)
    (hinit : U 0 = u 0)
    (hstarter : ‖U 1 - u (t 1)‖ ≤ C₁ * dtMax ^ 2)
    (hsteps : ∀ n, 1 ≤ n → n < N →
      let dt := t (n + 1) - t n
      let ρ := dt / (t n - t (n - 1))
      vBDF2Diff dt ρ (U (n + 1)) (U n) (U (n - 1)) = f (t (n + 1)) (U (n + 1))) :
    let K := ((1 + ρMin⁻¹) / 6) * M₃
    ∀ k ≤ N,
      ‖U k - u (t k)‖ ≤ (vBDF2StabilityConst T ρMax L * (C₁ + K * T)) * dtMax ^ 2 := by
  intro K k hkN
  have hbase := norm_vBDF2_ode_error_le hT hρMin_pos hρMinMax hρStab hL hf_lip hu hu' hu''
    hode hM₃ hdtMax hdtThresh hN ht0 htN hgrid hratio hsteps k hkN
  have hC_pos := vBDF2StabilityConst_pos T (hρMin_pos.trans_le hρMinMax).le hρStab L
  rw [hinit, sub_self, norm_zero, add_zero] at hbase
  calc
    ‖U k - u (t k)‖ ≤ vBDF2StabilityConst T ρMax L * (‖U 1 - u (t 1)‖ + K * T * dtMax ^ 2) :=
      hbase
    _ ≤ vBDF2StabilityConst T ρMax L * (C₁ * dtMax ^ 2 + K * T * dtMax ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hstarter le_rfl) hC_pos.le
    _ = (vBDF2StabilityConst T ρMax L * (C₁ + K * T)) * dtMax ^ 2 := by ring

/-- **Concrete Non-Uniform Geometric-Grid Realization** (`ρ = 3 / 2 < 1 + √2`): for the linear
dissipative ODE `u' = -u` (`u(t) = exp(-t)`) on `[0, T]`, on any geometric mesh
`t k = ∑ j ∈ range k, dt₀ * (3 / 2) ^ j` (`N ≥ 2`) whose maximum step `dtMax = dt₀ * (3 / 2)^(N-1)`
satisfies `t N ≤ T` and `dtMax ≤ vBDF2StepThreshold (3 / 2) 1`, there exists a discrete
$\mathrm{vBDF}2$ trajectory `U : ℕ → ℝ` (with exact starter `U 0 = 1, U 1 = exp(-t 1)`) achieving
global $O(\Delta t_{\max}^2)$ convergence! -/
theorem exists_nonuniform_geometric_vBDF2_convergence
    {N : ℕ} {dt₀ T : ℝ} (hN : 2 ≤ N) (hdt₀ : 0 < dt₀)
    (htN : (∑ j ∈ Finset.range N, dt₀ * (3 / 2 : ℝ) ^ j) ≤ T)
    (hdtThresh : dt₀ * (3 / 2 : ℝ) ^ (N - 1) ≤ vBDF2StepThreshold (3 / 2) 1) :
    let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, dt₀ * (3 / 2 : ℝ) ^ j
    let dtMax : ℝ := dt₀ * (3 / 2 : ℝ) ^ (N - 1)
    (∀ n, 1 ≤ n → (t (n + 1) - t n) / (t n - t (n - 1)) = 3 / 2) ∧
      (3 / 2 : ℝ) < vBDF2ZeroStabBound ∧
      ∃ U : ℕ → ℝ,
        U 0 = 1 ∧
        U 1 = Real.exp (-t 1) ∧
        (∀ n, 1 ≤ n → n < N →
          vBDF2Diff (t (n + 1) - t n) (3 / 2) (U (n + 1)) (U n) (U (n - 1)) = -U (n + 1)) ∧
        ∀ k ≤ N,
          |U k - Real.exp (-t k)| ≤
            (vBDF2StabilityConst T (3 / 2) 1 * ((5 / 18) * T)) * dtMax ^ 2 := by
  intro t dtMax
  -- Step 1: establish geometric step ratio 3 / 2 < 1 + √2 and mesh bounds
  have ht_diff : ∀ m : ℕ, t (m + 1) - t m = dt₀ * (3 / 2 : ℝ) ^ m := fun m ↦ by
    dsimp only [t]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have hrat_eq : ∀ n, 1 ≤ n → (t (n + 1) - t n) / (t n - t (n - 1)) = 3 / 2 := by
    intro n hn1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [show 1 + m = m + 1 by omega, Nat.add_sub_cancel, ht_diff (m + 1), ht_diff m, pow_succ]
    have hm_pos : (0 : ℝ) < dt₀ * (3 / 2 : ℝ) ^ m := by positivity
    field_simp [hm_pos.ne']
  have hstab : (3 / 2 : ℝ) < vBDF2ZeroStabBound := by
    rw [vBDF2ZeroStabBound_def]
    have h1 : (1 / 2 : ℝ) < Real.sqrt 2 := by
      calc
        (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hdtMax_pos : 0 < dtMax := by dsimp only [dtMax]; positivity
  have hgrid : ∀ n < N, 0 < t (n + 1) - t n ∧ t (n + 1) - t n ≤ dtMax := fun n hn ↦ by
    rw [ht_diff n]
    refine ⟨by positivity, ?_⟩
    dsimp only [dtMax]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by omega)) hdt₀.le
  have hT_nn : 0 ≤ T := by
    have hpos_sum : 0 ≤ ∑ j ∈ Finset.range N, dt₀ * (3 / 2 : ℝ) ^ j :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  -- Step 2: construct U explicitly via closed-form linear solve for u' = -u
  let stepScalar : ℕ → ℝ × ℝ → ℝ × ℝ := fun m state ↦
    let dt := t (m + 2) - t (m + 1)
    let uNext := -(vBDF2Coeff1 (3 / 2) * state.1 + vBDF2Coeff2 (3 / 2) * state.2) /
      (vBDF2Coeff0 (3 / 2) + dt)
    (uNext, state.1)
  let P : ℕ → ℝ × ℝ := fun m ↦ Nat.rec (Real.exp (-t 1), 1) stepScalar m
  let U : ℕ → ℝ := fun k ↦ match k with
    | 0 => 1
    | m + 1 => (P m).1
  have hP_snd : ∀ m : ℕ, (P m).2 = U m := fun m ↦ by cases m <;> rfl
  have hsteps : ∀ n, 1 ≤ n → n < N →
      vBDF2Diff (t (n + 1) - t n) (3 / 2) (U (n + 1)) (U n) (U (n - 1)) = -U (n + 1) := by
    intro n hn1 hnN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
    rw [show 1 + m = m + 1 by omega, show m + 1 + 1 = m + 2 by omega, Nat.add_sub_cancel]
    let dt := t (m + 2) - t (m + 1)
    have hdt_pos : 0 < dt := (hgrid (m + 1) (by omega)).1
    have hc0_pos : 0 < vBDF2Coeff0 (3 / 2) := vBDF2Coeff0_pos (by norm_num)
    have hden_pos : 0 < vBDF2Coeff0 (3 / 2) + dt := by positivity
    have hU_next : U (m + 2) =
        -(vBDF2Coeff1 (3 / 2) * U (m + 1) + vBDF2Coeff2 (3 / 2) * U m) /
          (vBDF2Coeff0 (3 / 2) + dt) := by
      change (P (m + 1)).1 = _
      dsimp only [P, stepScalar]
      rw [hP_snd m]
    rw [vBDF2Diff_def, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change dt⁻¹ * (vBDF2Coeff0 (3 / 2) * U (m + 2) + vBDF2Coeff1 (3 / 2) * U (m + 1) +
      vBDF2Coeff2 (3 / 2) * U m) = -U (m + 2)
    rw [hU_next]
    field_simp [hdt_pos.ne', hden_pos.ne']
    ring
  -- Step 3: apply norm_vBDF2_ode_error_le_sq to exact solution u(s) = exp(-s)
  let u : ℝ → ℝ := fun s ↦ Real.exp (-s)
  let u' : ℝ → ℝ := fun s ↦ -Real.exp (-s)
  have hu : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by simp [u'])
  have hu' : ∀ s : ℝ, HasDerivAt u' (u s) s := fun s ↦
    (hu s).neg.congr_deriv (by simp [u, u'])
  have hu'' : ∀ s : ℝ, HasDerivAt u (u' s) s := hu
  have hM₃ : ∀ s ∈ Set.Icc 0 T, ‖u' s‖ ≤ 1 := fun s hs ↦ by
    rw [Real.norm_eq_abs]
    dsimp only [u']
    rw [abs_neg, abs_of_pos (Real.exp_pos (-s))]
    exact Real.exp_le_one_iff.mpr (by linarith [hs.1])
  have herr := norm_vBDF2_ode_error_le_sq (E := ℝ) (f := fun _ x ↦ -x)
    (u := u) (u' := u') (u'' := u) (u''' := u') (U := U)
    (ρMin := 3 / 2) (ρMax := 3 / 2) (L := 1) (M₃ := 1) (C₁ := 0) (dtMax := dtMax)
    hT_nn (by norm_num) le_rfl hstab zero_le_one
    (fun _ _ x y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, show -x - -y = -(x - y) by ring, abs_neg])
    (fun s _ ↦ hu s) (fun s _ ↦ hu' s) (fun s _ ↦ hu'' s)
    (fun _ _ ↦ rfl) hM₃ hdtMax_pos hdtThresh (by omega)
    (by simp [t]) htN hgrid
    (fun n hn1 _ ↦ by rw [hrat_eq n hn1]; exact ⟨le_rfl, le_rfl⟩)
    (by change (1 : ℝ) = Real.exp (-0); simp)
    (by change ‖Real.exp (-t 1) - Real.exp (-t 1)‖ ≤ 0 * dtMax ^ 2; simp)
    (fun n hn1 hnN ↦ by
      dsimp only
      rw [hrat_eq n hn1]
      exact hsteps n hn1 hnN)
  refine ⟨hrat_eq, hstab, U, rfl, rfl, hsteps, fun k hkN ↦ ?_⟩
  have hk := herr k hkN
  rw [Real.norm_eq_abs] at hk
  have hconst :
      (vBDF2StabilityConst T (3 / 2) 1 * (0 + (1 + (3 / 2 : ℝ)⁻¹) / 6 * 1 * T)) * dtMax ^ 2 =
        (vBDF2StabilityConst T (3 / 2) 1 * ((5 / 18) * T)) * dtMax ^ 2 := by ring
  exact hk.trans_eq hconst

end ODEConvergence

end NumericalAnalysis
