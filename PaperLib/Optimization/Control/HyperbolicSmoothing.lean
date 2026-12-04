module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Gronwall

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Hyperbolic Tangent Smoothing, Composite Smooth Control, Lawden Primer-Vector Minimization,
  and Grönwall Homotopy Convergence

This module develops the domain-agnostic analytic foundations of hyperbolic tangent smoothing
(HTS), composite smooth control (CSC) multi-mode activation, Lawden primer-vector unit-sphere
minimization, and Grönwall homotopy convergence for smooth ODE approximations:

1. **Hyperbolic tangent smoothing activations**: smooth upper and lower step approximations
   `Dynamics.tanhStepPlus` and `Dynamics.tanhStepMinus` with parameter $\rho > 0$, their exact
   algebraic identities (`tanhStepPlus_add_tanhStepMinus`, `tanhStepMinus_eq_tanhStepPlus_neg`,
   `tanhStepPlus_eq_inv_one_add_exp`, `tanhStepMinus_eq_inv_one_add_exp`), range and strict
   monotonicity (`tanhStepPlus_mem_Ioo`, `strictMono_tanhStepPlus`, `strictAnti_tanhStepMinus`,
   `half_lt_tanhStepPlus_iff`), exact derivatives, $C^\infty$ regularity, and global
   $(2\rho)^{-1}$-Lipschitz bounds (`hasDerivAt_tanhStepPlus`, `contDiff_tanhStepPlus`,
   `lipschitzWith_tanhStepPlus`), together with sharp exponential tail bounds and $\rho \to 0^+$
   limits.
2. **CSC multi-mode activation weights and partition-of-unity bounds**: for a threshold table
   $P : \mathrm{Fin}\,\sigma \to \mathbb{R}$, smooth weights `Dynamics.cscModeWeight`, discrete
   piecewise indicators `Dynamics.discreteModeIndicator`, and weighted sums
   `Dynamics.cscWeightedSum` and `Dynamics.discreteWeightedSum`. We establish positivity,
   $C^\infty$ smoothness, the exact telescoping-plus-overlap identity
   `Dynamics.cscModeWeight_eq_diff_add_overlap`, the uniform-in-$x$ AM-GM overlap bound
   `Dynamics.tanhStepMinus_mul_one_sub_le_exp`, the partition-of-unity sandwich
   `Dynamics.tanhStepMinus_last_le_sum_cscModeWeight` and
   `Dynamics.sum_cscModeWeight_le_tanhStepMinus_last_add`, exact discrete mode evaluation,
   quantitative exponential convergence off thresholds, $\rho \to 0^+$ pointwise limits off
   thresholds, and exact $1/2$ boundary splits on thresholds.
3. **Lawden primer-vector unit-sphere minimization**: in any real inner product space $E$,
   the normalized antiparallel direction `Dynamics.primerUnitDir` uniquely minimizes
   $\alpha \mapsto \langle v, \alpha \rangle$ over the unit sphere
   $S_E = \{ \alpha : \|\alpha\| = 1 \}$ for $v \neq 0$, achieves value $-\|v\|$, and is $C^\infty$
   away from $0$.
4. **Grönwall homotopy convergence**: for parameterized ODE trajectories $z_s$ solving
   $z_s' = f_s(t, z_s(t))$ approaching a reference solution $z^*$ of
   $z^{*\prime} = f_{\lim}(t, z^*(t))$ inside a domain where $f_{\lim}(t, \cdot)$ is $K$-Lipschitz,
   we prove the quantitative Grönwall error bound `Dynamics.dist_le_of_smooth_homotopy_ODE` and
   uniform convergence on $[a, b]$ `Dynamics.tendsto_uniform_of_smooth_homotopy_ODE`.
5. **Nontrivial witnesses and sharpness checks**: concrete two-threshold table $P = (10, 5)$
   witnessing interior convergence, exact boundary half-split sharpness at $x = 10$, and
   3D Euclidean primer-vector uniqueness and non-minimality.

## Main declarations

- `Dynamics.tanhStepPlus`, `Dynamics.tanhStepMinus`, `Dynamics.tanhStepPlus_add_tanhStepMinus`,
  `Dynamics.tanhStepMinus_eq_tanhStepPlus_neg`, `Dynamics.tanhStepPlus_eq_inv_one_add_exp`,
  `Dynamics.tanhStepMinus_eq_inv_one_add_exp`, `Dynamics.strictMono_tanhStepPlus`,
  `Dynamics.strictAnti_tanhStepMinus`, `Dynamics.hasDerivAt_tanhStepPlus`,
  `Dynamics.hasDerivAt_tanhStepMinus`, `Dynamics.contDiff_tanhStepPlus`,
  `Dynamics.contDiff_tanhStepMinus`, `Dynamics.lipschitzWith_tanhStepPlus`,
  `Dynamics.lipschitzWith_tanhStepMinus`, `Dynamics.one_sub_tanhStepPlus_le_exp`,
  `Dynamics.tanhStepPlus_le_exp`, `Dynamics.one_sub_tanhStepMinus_le_exp`,
  `Dynamics.tanhStepMinus_le_exp`, `Dynamics.tendsto_tanhStepPlus_pos`,
  `Dynamics.tendsto_tanhStepPlus_neg`, `Dynamics.tendsto_tanhStepMinus_neg`,
  `Dynamics.tendsto_tanhStepMinus_pos`.
- `Dynamics.cscModeWeight`, `Dynamics.discreteModeIndicator`, `Dynamics.cscWeightedSum`,
  `Dynamics.discreteWeightedSum`, `Dynamics.cscModeWeight_mem_Ioo`,
  `Dynamics.contDiff_cscModeWeight`, `Dynamics.contDiff_cscWeightedSum`,
  `Dynamics.cscModeWeight_eq_diff_add_overlap`, `Dynamics.tanhStepMinus_mul_one_sub_le_exp`,
  `Dynamics.tanhStepMinus_last_le_sum_cscModeWeight`,
  `Dynamics.sum_cscModeWeight_le_tanhStepMinus_last_add`,
  `Dynamics.sum_discreteModeIndicator`, `Dynamics.discreteWeightedSum_eq_top`,
  `Dynamics.discreteWeightedSum_eq_mid`, `Dynamics.discreteWeightedSum_eq_zero_of_lt_last`,
  `Dynamics.abs_cscModeWeight_sub_discreteModeIndicator_le`,
  `Dynamics.abs_cscWeightedSum_sub_discreteWeightedSum_le`,
  `Dynamics.tendsto_cscModeWeight_of_notMem_range`,
  `Dynamics.tendsto_cscWeightedSum_of_notMem_range`,
  `Dynamics.cscModeWeight_zero_at_threshold`,
  `Dynamics.tendsto_cscModeWeight_at_threshold`.
- `Dynamics.primerUnitDir`, `Dynamics.primerUnitDir_zero`, `Dynamics.norm_primerUnitDir`,
  `Dynamics.inner_primerUnitDir`, `Dynamics.isMinOn_inner_unitSphere_primerUnitDir`,
  `Dynamics.eq_primerUnitDir_of_inner_eq_neg_norm`, `Dynamics.contDiffAt_primerUnitDir`.
- `Dynamics.dist_le_of_smooth_homotopy_ODE`, `Dynamics.tendsto_uniform_of_smooth_homotopy_ODE`.
- `Dynamics.witness_csc_two_threshold_convergence`,
  `Dynamics.witness_csc_threshold_boundary_split`,
  `Dynamics.witness_primerUnitDir_euclidean3`.
-/

@[expose] public section

namespace Dynamics

open Filter Set
open scoped Topology NNReal

/-! ### Hyperbolic tangent smoothing activations -/

section TanhStep

/-- Upper hyperbolic tangent smoothing activation $\sigma_+(\rho, s) = \frac{1 + \tanh(s/\rho)}{2}$,
approximating the step indicator $\mathbf{1}_{s > 0}$ as $\rho \to 0^+$. -/
noncomputable def tanhStepPlus (ρ s : ℝ) : ℝ :=
  (1 + Real.tanh (s / ρ)) / 2

/-- Definitional characterization of `Dynamics.tanhStepPlus`. -/
theorem tanhStepPlus_def (ρ s : ℝ) :
    tanhStepPlus ρ s = (1 + Real.tanh (s / ρ)) / 2 := rfl

/-- Evaluation formula for `Dynamics.tanhStepPlus`. -/
@[simp, grind =]
lemma tanhStepPlus_apply (ρ s : ℝ) :
    tanhStepPlus ρ s = (1 + Real.tanh (s / ρ)) / 2 := rfl

/-- Lower hyperbolic tangent smoothing activation $\sigma_-(\rho, s) = \frac{1 - \tanh(s/\rho)}{2}$,
approximating the step indicator $\mathbf{1}_{s < 0}$ as $\rho \to 0^+$. -/
noncomputable def tanhStepMinus (ρ s : ℝ) : ℝ :=
  (1 - Real.tanh (s / ρ)) / 2

/-- Definitional characterization of `Dynamics.tanhStepMinus`. -/
theorem tanhStepMinus_def (ρ s : ℝ) :
    tanhStepMinus ρ s = (1 - Real.tanh (s / ρ)) / 2 := rfl

/-- Evaluation formula for `Dynamics.tanhStepMinus`. -/
@[simp, grind =]
lemma tanhStepMinus_apply (ρ s : ℝ) :
    tanhStepMinus ρ s = (1 - Real.tanh (s / ρ)) / 2 := rfl

/-- Complementary partition identity: `tanhStepPlus ρ s + tanhStepMinus ρ s = 1`. -/
theorem tanhStepPlus_add_tanhStepMinus (ρ s : ℝ) :
    tanhStepPlus ρ s + tanhStepMinus ρ s = 1 := by
  rw [tanhStepPlus_def, tanhStepMinus_def]
  ring

/-- Sign-reflection symmetry between `tanhStepMinus` and `tanhStepPlus`. -/
theorem tanhStepMinus_eq_tanhStepPlus_neg (ρ s : ℝ) :
    tanhStepMinus ρ s = tanhStepPlus ρ (-s) := by
  rw [tanhStepMinus_def, tanhStepPlus_def, neg_div, Real.tanh_neg]
  ring

/-- Value of `Dynamics.tanhStepPlus` at $s = 0$. -/
theorem tanhStepPlus_zero (ρ : ℝ) : tanhStepPlus ρ 0 = 1 / 2 := by
  rw [tanhStepPlus_def, zero_div, Real.tanh_zero]
  ring

/-- Value of `Dynamics.tanhStepMinus` at $s = 0$. -/
theorem tanhStepMinus_zero (ρ : ℝ) : tanhStepMinus ρ 0 = 1 / 2 := by
  rw [tanhStepMinus_def, zero_div, Real.tanh_zero]
  ring

/-- Logistic exponential representation of `Dynamics.tanhStepPlus` for $\rho \neq 0$. -/
theorem tanhStepPlus_eq_inv_one_add_exp {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    tanhStepPlus ρ s = (1 + Real.exp (-2 * s / ρ))⁻¹ := by
  rw [tanhStepPlus_def, Real.tanh_eq]
  have h1 : 0 < Real.exp (s / ρ) + Real.exp (-(s / ρ)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h2 : 0 < 1 + Real.exp (-2 * s / ρ) := add_pos zero_lt_one (Real.exp_pos _)
  have hexp : Real.exp (s / ρ) * Real.exp (-2 * s / ρ) = Real.exp (-(s / ρ)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hρ]
    ring
  have hne1 : Real.exp (s / ρ) + Real.exp (-(s / ρ)) ≠ 0 := h1.ne'
  have hmul :
      (1 + (Real.exp (s / ρ) - Real.exp (-(s / ρ))) / (Real.exp (s / ρ) + Real.exp (-(s / ρ)))) /
        2 * (1 + Real.exp (-2 * s / ρ)) = 1 := by
    have hnum :
        1 + (Real.exp (s / ρ) - Real.exp (-(s / ρ))) /
          (Real.exp (s / ρ) + Real.exp (-(s / ρ))) =
        2 * Real.exp (s / ρ) / (Real.exp (s / ρ) + Real.exp (-(s / ρ))) := by
      field_simp [hne1]
      ring
    rw [hnum, div_div, mul_comm (Real.exp (s / ρ) + Real.exp (-(s / ρ))) 2,
      mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div, div_eq_one_iff_eq hne1]
    linarith [hexp]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Logistic exponential representation of `Dynamics.tanhStepMinus` for $\rho \neq 0$. -/
theorem tanhStepMinus_eq_inv_one_add_exp {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    tanhStepMinus ρ s = (1 + Real.exp (2 * s / ρ))⁻¹ := by
  rw [tanhStepMinus_eq_tanhStepPlus_neg, tanhStepPlus_eq_inv_one_add_exp hρ (-s)]
  have h : -2 * -s / ρ = 2 * s / ρ := by ring
  rw [h]

/-- Strict positivity of `Dynamics.tanhStepPlus`. -/
theorem tanhStepPlus_pos (ρ s : ℝ) : 0 < tanhStepPlus ρ s := by
  rw [tanhStepPlus_def]
  linarith [Real.neg_one_lt_tanh (s / ρ)]

/-- Strict upper bound `tanhStepPlus ρ s < 1`. -/
theorem tanhStepPlus_lt_one (ρ s : ℝ) : tanhStepPlus ρ s < 1 := by
  rw [tanhStepPlus_def]
  linarith [Real.tanh_lt_one (s / ρ)]

/-- Range inclusion `tanhStepPlus ρ s ∈ Set.Ioo 0 1`. -/
theorem tanhStepPlus_mem_Ioo (ρ s : ℝ) : tanhStepPlus ρ s ∈ Ioo (0 : ℝ) 1 :=
  ⟨tanhStepPlus_pos ρ s, tanhStepPlus_lt_one ρ s⟩

/-- Strict positivity of `Dynamics.tanhStepMinus`. -/
theorem tanhStepMinus_pos (ρ s : ℝ) : 0 < tanhStepMinus ρ s := by
  rw [tanhStepMinus_eq_tanhStepPlus_neg]
  exact tanhStepPlus_pos ρ (-s)

/-- Strict upper bound `tanhStepMinus ρ s < 1`. -/
theorem tanhStepMinus_lt_one (ρ s : ℝ) : tanhStepMinus ρ s < 1 := by
  rw [tanhStepMinus_eq_tanhStepPlus_neg]
  exact tanhStepPlus_lt_one ρ (-s)

/-- Range inclusion `tanhStepMinus ρ s ∈ Set.Ioo 0 1`. -/
theorem tanhStepMinus_mem_Ioo (ρ s : ℝ) : tanhStepMinus ρ s ∈ Ioo (0 : ℝ) 1 :=
  ⟨tanhStepMinus_pos ρ s, tanhStepMinus_lt_one ρ s⟩

/-- Strict monotonicity of `Dynamics.tanhStepPlus ρ` for $\rho > 0$. -/
theorem strictMono_tanhStepPlus {ρ : ℝ} (hρ : 0 < ρ) : StrictMono (tanhStepPlus ρ) := by
  intro a b hab
  rw [tanhStepPlus_eq_inv_one_add_exp hρ.ne' a, tanhStepPlus_eq_inv_one_add_exp hρ.ne' b]
  have hb_pos : 0 < 1 + Real.exp (-2 * b / ρ) := add_pos zero_lt_one (Real.exp_pos _)
  refine inv_strictAnti₀ hb_pos ?_
  have hlt : -2 * b / ρ < -2 * a / ρ := by
    apply div_lt_div_of_pos_right _ hρ
    linarith
  linarith [Real.exp_lt_exp.mpr hlt]

/-- Strict antitonicity of `Dynamics.tanhStepMinus ρ` for $\rho > 0$. -/
theorem strictAnti_tanhStepMinus {ρ : ℝ} (hρ : 0 < ρ) : StrictAnti (tanhStepMinus ρ) := by
  intro a b hab
  rw [tanhStepMinus_eq_tanhStepPlus_neg, tanhStepMinus_eq_tanhStepPlus_neg]
  exact strictMono_tanhStepPlus hρ (neg_lt_neg hab)

/-- Sign characterization: for $\rho > 0$, $1/2 < \sigma_+(\rho, s) \iff 0 < s$. -/
theorem half_lt_tanhStepPlus_iff {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    1 / 2 < tanhStepPlus ρ s ↔ 0 < s := by
  rw [← tanhStepPlus_zero ρ]
  exact (strictMono_tanhStepPlus hρ).lt_iff_lt

/-- Sign characterization: for $\rho > 0$, $\sigma_+(\rho, s) < 1/2 \iff s < 0$. -/
theorem tanhStepPlus_lt_half_iff {ρ : ℝ} (hρ : 0 < ρ) (s : ℝ) :
    tanhStepPlus ρ s < 1 / 2 ↔ s < 0 := by
  rw [← tanhStepPlus_zero ρ]
  exact (strictMono_tanhStepPlus hρ).lt_iff_lt

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((Real.cosh x ^ 2)⁻¹) x := by
  have hcosh_ne : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh_ne
  have hfun : (fun t ↦ Real.sinh t / Real.cosh t) = Real.tanh :=
    funext fun t ↦ (Real.tanh_eq_sinh_div_cosh t).symm
  rw [hfun] at hdiv
  refine hdiv.congr_deriv ?_
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have := Real.cosh_sq_sub_sinh_sq x
    nlinarith
  rw [hid, one_div]

/-- Exact derivative of `Dynamics.tanhStepPlus ρ` in the switching argument $s$
for $\rho \neq 0$. -/
theorem hasDerivAt_tanhStepPlus {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (tanhStepPlus ρ) ((2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹) s := by
  have hlin : HasDerivAt (fun t ↦ t / ρ) (ρ⁻¹) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const ρ⁻¹
  have htanh : HasDerivAt (fun t ↦ Real.tanh (t / ρ))
      ((Real.cosh (s / ρ) ^ 2)⁻¹ * ρ⁻¹) s := by
    have hcomp := (hasDerivAt_real_tanh (s / ρ)).comp s hlin
    simpa [Function.comp_def] using hcomp
  have hstep : HasDerivAt (fun t ↦ (1 + Real.tanh (t / ρ)) / 2)
      (((Real.cosh (s / ρ) ^ 2)⁻¹ * ρ⁻¹) / 2) s :=
    (((hasDerivAt_const s (1 : ℝ)).add htanh).div_const 2).congr_deriv (by ring)
  have hfun : (fun t ↦ (1 + Real.tanh (t / ρ)) / 2) = tanhStepPlus ρ := rfl
  rw [hfun] at hstep
  refine hstep.congr_deriv ?_
  have hc : Real.cosh (s / ρ) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp [hρ, hc]

/-- Exact derivative of `Dynamics.tanhStepMinus ρ` in the switching argument $s$
for $\rho \neq 0$. -/
theorem hasDerivAt_tanhStepMinus {ρ : ℝ} (hρ : ρ ≠ 0) (s : ℝ) :
    HasDerivAt (tanhStepMinus ρ) (-((2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹)) s := by
  have h1 : HasDerivAt (fun t ↦ 1 - tanhStepPlus ρ t)
      (0 - (2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_tanhStepPlus hρ s)
  have hfun : (fun t ↦ 1 - tanhStepPlus ρ t) = tanhStepMinus ρ := by
    funext t
    linarith [tanhStepPlus_add_tanhStepMinus ρ t]
  rw [hfun] at h1
  exact h1.congr_deriv (by ring)

private lemma contDiff_real_tanh : ContDiff ℝ ⊤ Real.tanh := by
  have hfun : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [hfun]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

/-- Infinite smoothness ($C^\infty$) of `Dynamics.tanhStepPlus ρ`. -/
theorem contDiff_tanhStepPlus (ρ : ℝ) : ContDiff ℝ ⊤ (tanhStepPlus ρ) := by
  have hfun : tanhStepPlus ρ = fun t ↦ (1 + Real.tanh (t / ρ)) / 2 := rfl
  rw [hfun]
  exact (contDiff_const.add (contDiff_real_tanh.comp (contDiff_id.div_const ρ))).div_const 2

/-- Infinite smoothness ($C^\infty$) of `Dynamics.tanhStepMinus ρ`. -/
theorem contDiff_tanhStepMinus (ρ : ℝ) : ContDiff ℝ ⊤ (tanhStepMinus ρ) := by
  have hfun : tanhStepMinus ρ = fun t ↦ (1 - Real.tanh (t / ρ)) / 2 := rfl
  rw [hfun]
  exact (contDiff_const.sub (contDiff_real_tanh.comp (contDiff_id.div_const ρ))).div_const 2

private lemma one_le_cosh_sq (x : ℝ) : 1 ≤ Real.cosh x ^ 2 := by
  rw [Real.cosh_sq']
  linarith [sq_nonneg (Real.sinh x)]

/-- Global Lipschitz bound for `Dynamics.tanhStepPlus ρ` with constant $(2\rho)^{-1}$ for
$\rho > 0$. -/
theorem lipschitzWith_tanhStepPlus {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (1 / (2 * ρ)).toNNReal (tanhStepPlus ρ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun s ↦ (hasDerivAt_tanhStepPlus hρ.ne' s).differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_tanhStepPlus hρ.ne' s).deriv]
  have h2ρ : 0 < 2 * ρ := by positivity
  have hc : 1 ≤ Real.cosh (s / ρ) ^ 2 := one_le_cosh_sq (s / ρ)
  have hden : 2 * ρ ≤ 2 * ρ * Real.cosh (s / ρ) ^ 2 := by nlinarith
  have hpos : 0 < (2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹ := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos hpos,
    Real.coe_toNNReal _ (by positivity), one_div]
  exact inv_anti₀ h2ρ hden

/-- Global Lipschitz bound for `Dynamics.tanhStepMinus ρ` with constant $(2\rho)^{-1}$ for
$\rho > 0$. -/
theorem lipschitzWith_tanhStepMinus {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (1 / (2 * ρ)).toNNReal (tanhStepMinus ρ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun s ↦ (hasDerivAt_tanhStepMinus hρ.ne' s).differentiableAt) fun s ↦ ?_
  rw [(hasDerivAt_tanhStepMinus hρ.ne' s).deriv]
  have h2ρ : 0 < 2 * ρ := by positivity
  have hc : 1 ≤ Real.cosh (s / ρ) ^ 2 := one_le_cosh_sq (s / ρ)
  have hden : 2 * ρ ≤ 2 * ρ * Real.cosh (s / ρ) ^ 2 := by nlinarith
  have hpos : 0 < (2 * ρ * Real.cosh (s / ρ) ^ 2)⁻¹ := by positivity
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_neg, Real.norm_eq_abs, abs_of_pos hpos,
    Real.coe_toNNReal _ (by positivity), one_div]
  exact inv_anti₀ h2ρ hden

/-- Sharp exponential tail bound for `1 - tanhStepPlus ρ s` when $\rho > 0$ and $s \ge 0$. -/
theorem one_sub_tanhStepPlus_le_exp {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) :
    1 - tanhStepPlus ρ s ≤ Real.exp (-2 * s / ρ) := by
  rw [tanhStepPlus_eq_inv_one_add_exp hρ.ne' s]
  have he : 0 < Real.exp (-2 * s / ρ) := Real.exp_pos _
  have he_le : Real.exp (-2 * s / ρ) ≤ 1 := Real.exp_le_one_iff.mpr (by
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le)
  have hden : 0 < 1 + Real.exp (-2 * s / ρ) := by linarith
  have h1 : 1 - (1 + Real.exp (-2 * s / ρ))⁻¹ =
      Real.exp (-2 * s / ρ) / (1 + Real.exp (-2 * s / ρ)) := by
    field_simp [hden.ne']
    ring
  rw [h1]
  have hbound : Real.exp (-2 * s / ρ) / (1 + Real.exp (-2 * s / ρ)) ≤
      Real.exp (-2 * s / ρ) / 1 := div_le_div_of_nonneg_left he.le zero_lt_one (by linarith)
  linarith [he_le]

/-- Sharp exponential tail bound for `tanhStepPlus ρ s` when $\rho > 0$ and $s \le 0$. -/
theorem tanhStepPlus_le_exp {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ≤ 0) :
    tanhStepPlus ρ s ≤ Real.exp (2 * s / ρ) := by
  rw [tanhStepPlus_eq_inv_one_add_exp hρ.ne' s]
  have he : 0 < Real.exp (-2 * s / ρ) := Real.exp_pos _
  have he_ge : 1 ≤ Real.exp (-2 * s / ρ) := Real.one_le_exp (div_nonneg (by linarith) hρ.le)
  calc (1 + Real.exp (-2 * s / ρ))⁻¹
      ≤ (Real.exp (-2 * s / ρ))⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one he_ge) (by linarith)
    _ = Real.exp (2 * s / ρ) := by
        rw [← Real.exp_neg]
        congr 1
        ring

/-- Sharp exponential tail bound for `1 - tanhStepMinus ρ s` when $\rho > 0$ and $s \le 0$. -/
theorem one_sub_tanhStepMinus_le_exp {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ≤ 0) :
    1 - tanhStepMinus ρ s ≤ Real.exp (2 * s / ρ) := by
  have h : 1 - tanhStepMinus ρ s = tanhStepPlus ρ s := by
    linarith [tanhStepPlus_add_tanhStepMinus ρ s]
  rw [h]
  exact tanhStepPlus_le_exp hρ hs

/-- Sharp exponential tail bound for `tanhStepMinus ρ s` when $\rho > 0$ and $s \ge 0$. -/
theorem tanhStepMinus_le_exp {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s) :
    tanhStepMinus ρ s ≤ Real.exp (-2 * s / ρ) := by
  have h : tanhStepMinus ρ s = 1 - tanhStepPlus ρ s := by
    linarith [tanhStepPlus_add_tanhStepMinus ρ s]
  rw [h]
  exact one_sub_tanhStepPlus_le_exp hρ hs

private lemma tendsto_exp_neg_div_nhdsGT {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ρ : ℝ ↦ Real.exp (-c / ρ)) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun ρ : ℝ ↦ ρ⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun ρ : ℝ ↦ (-c) * ρ⁻¹) (𝓝[>] 0) atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hc)).mpr hinv
  have hdiv : (fun ρ : ℝ ↦ Real.exp (-c / ρ)) = fun ρ ↦ Real.exp ((-c) * ρ⁻¹) := by
    funext ρ
    rw [div_eq_mul_inv]
  rw [hdiv]
  exact Real.tendsto_exp_atBot.comp hneg

/-- Limit as $\rho \to 0^+$: `tanhStepPlus ρ s → 1` for $s > 0$. -/
theorem tendsto_tanhStepPlus_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ tanhStepPlus ρ s) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ρ ↦ tanhStepPlus ρ s) =ᶠ[𝓝[>] 0]
      fun ρ ↦ (1 + Real.exp (-(2 * s) / ρ))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [tanhStepPlus_eq_inv_one_add_exp (ne_of_gt hρ)]
    have heq : -2 * s / ρ = -(2 * s) / ρ := by ring
    rw [heq]
  rw [tendsto_congr' hev]
  have hexp : Tendsto (fun ρ ↦ Real.exp (-(2 * s) / ρ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_exp_neg_div_nhdsGT (by linarith)
  have hadd : Tendsto (fun ρ ↦ 1 + Real.exp (-(2 * s) / ρ)) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp
  simpa using hadd.inv₀ (by norm_num)

/-- Limit as $\rho \to 0^+$: `tanhStepPlus ρ s → 0` for $s < 0$. -/
theorem tendsto_tanhStepPlus_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ tanhStepPlus ρ s) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_exp_neg_div_nhdsGT (c := -2 * s) (by linarith))
  · exact Eventually.of_forall fun ρ ↦ (tanhStepPlus_pos ρ s).le
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have h := tanhStepPlus_le_exp hρ hs.le
    simpa [neg_mul, neg_neg] using h

/-- Limit as $\rho \to 0^+$: `tanhStepMinus ρ s → 1` for $s < 0$. -/
theorem tendsto_tanhStepMinus_neg {s : ℝ} (hs : s < 0) :
    Tendsto (fun ρ ↦ tanhStepMinus ρ s) (𝓝[>] 0) (𝓝 1) := by
  have hfun : (fun ρ ↦ tanhStepMinus ρ s) = fun ρ ↦ tanhStepPlus ρ (-s) :=
    funext fun ρ ↦ tanhStepMinus_eq_tanhStepPlus_neg ρ s
  rw [hfun]
  exact tendsto_tanhStepPlus_pos (neg_pos.mpr hs)

/-- Limit as $\rho \to 0^+$: `tanhStepMinus ρ s → 0` for $s > 0$. -/
theorem tendsto_tanhStepMinus_pos {s : ℝ} (hs : 0 < s) :
    Tendsto (fun ρ ↦ tanhStepMinus ρ s) (𝓝[>] 0) (𝓝 0) := by
  have hfun : (fun ρ ↦ tanhStepMinus ρ s) = fun ρ ↦ tanhStepPlus ρ (-s) :=
    funext fun ρ ↦ tanhStepMinus_eq_tanhStepPlus_neg ρ s
  rw [hfun]
  exact tendsto_tanhStepPlus_neg (neg_lt_zero.mpr hs)

end TanhStep

/-! ### Composite smooth control (CSC) multi-mode activation weights -/

section CSCWeights

/-- Smooth CSC activation weight for mode $i \in \mathrm{Fin}\,\sigma$ with threshold table $P$
and smoothing parameter $\rho$: mode $0$ activates for $x \ge P_0$ via
$\sigma_-(\rho, P_0 - x)$, while mode $i \ge 1$ activates on the band $P_i \le x < P_{i-1}$ via
$\sigma_-(\rho, x - P_{i-1})\,\sigma_-(\rho, P_i - x)$. -/
noncomputable def cscModeWeight {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) (x : ℝ) : ℝ :=
  if i.1 = 0 then
    tanhStepMinus ρ (P i - x)
  else
    tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) *
      tanhStepMinus ρ (P i - x)

/-- Definitional characterization of `Dynamics.cscModeWeight`. -/
theorem cscModeWeight_def {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) (x : ℝ) :
    cscModeWeight P ρ i x =
      if i.1 = 0 then
        tanhStepMinus ρ (P i - x)
      else
        tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) *
          tanhStepMinus ρ (P i - x) := rfl

/-- Evaluation formula for `Dynamics.cscModeWeight`. -/
@[simp, grind =]
lemma cscModeWeight_apply {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) (x : ℝ) :
    cscModeWeight P ρ i x =
      if i.1 = 0 then
        tanhStepMinus ρ (P i - x)
      else
        tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) *
          tanhStepMinus ρ (P i - x) := rfl

/-- Sharp discrete mode indicator for mode $i \in \mathrm{Fin}\,\sigma$ associated with a
threshold table $P$: mode $0$ is active on $[P_0, \infty)$ and mode $i \ge 1$ is active on
$[P_i, P_{i-1})$. -/
noncomputable def discreteModeIndicator {σ : ℕ} (P : Fin σ → ℝ) (i : Fin σ) (x : ℝ) : ℝ :=
  if i.1 = 0 then
    if P i ≤ x then 1 else 0
  else
    if P i ≤ x ∧ x < P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ then 1 else 0

/-- Definitional characterization of `Dynamics.discreteModeIndicator`. -/
theorem discreteModeIndicator_def {σ : ℕ} (P : Fin σ → ℝ) (i : Fin σ) (x : ℝ) :
    discreteModeIndicator P i x =
      if i.1 = 0 then
        if P i ≤ x then 1 else 0
      else
        if P i ≤ x ∧ x < P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ then 1 else 0 := rfl

/-- Evaluation formula for `Dynamics.discreteModeIndicator`. -/
@[simp, grind =]
lemma discreteModeIndicator_apply {σ : ℕ} (P : Fin σ → ℝ) (i : Fin σ) (x : ℝ) :
    discreteModeIndicator P i x =
      if i.1 = 0 then
        if P i ≤ x then 1 else 0
      else
        if P i ≤ x ∧ x < P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ then 1 else 0 := rfl

/-- Smooth CSC weighted linear combination $\sum_i w_i(\rho, x)\, v_i$ of mode values $v$. -/
noncomputable def cscWeightedSum {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (v : Fin σ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, cscModeWeight P ρ i x * v i

/-- Definitional characterization of `Dynamics.cscWeightedSum`. -/
theorem cscWeightedSum_def {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (v : Fin σ → ℝ) (x : ℝ) :
    cscWeightedSum P ρ v x = ∑ i, cscModeWeight P ρ i x * v i := rfl

/-- Evaluation formula for `Dynamics.cscWeightedSum`. -/
@[simp, grind =]
lemma cscWeightedSum_apply {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (v : Fin σ → ℝ) (x : ℝ) :
    cscWeightedSum P ρ v x = ∑ i, cscModeWeight P ρ i x * v i := rfl

/-- Discrete piecewise-constant mode sum $\sum_i \chi_i(x)\, v_i$ of mode values $v$. -/
noncomputable def discreteWeightedSum {σ : ℕ} (P : Fin σ → ℝ) (v : Fin σ → ℝ) (x : ℝ) : ℝ :=
  ∑ i, discreteModeIndicator P i x * v i

/-- Definitional characterization of `Dynamics.discreteWeightedSum`. -/
theorem discreteWeightedSum_def {σ : ℕ} (P : Fin σ → ℝ) (v : Fin σ → ℝ) (x : ℝ) :
    discreteWeightedSum P v x = ∑ i, discreteModeIndicator P i x * v i := rfl

/-- Evaluation formula for `Dynamics.discreteWeightedSum`. -/
@[simp, grind =]
lemma discreteWeightedSum_apply {σ : ℕ} (P : Fin σ → ℝ) (v : Fin σ → ℝ) (x : ℝ) :
    discreteWeightedSum P v x = ∑ i, discreteModeIndicator P i x * v i := rfl

/-- Strict positivity of every CSC mode weight. -/
theorem cscModeWeight_pos {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) (x : ℝ) :
    0 < cscModeWeight P ρ i x := by
  rw [cscModeWeight_def]
  split_ifs
  · exact tanhStepMinus_pos ρ (P i - x)
  · exact mul_pos (tanhStepMinus_pos ρ _) (tanhStepMinus_pos ρ _)

/-- Strict upper bound `cscModeWeight P ρ i x < 1`. -/
theorem cscModeWeight_lt_one {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) (x : ℝ) :
    cscModeWeight P ρ i x < 1 := by
  rw [cscModeWeight_def]
  split_ifs
  · exact tanhStepMinus_lt_one ρ (P i - x)
  · calc tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) *
          tanhStepMinus ρ (P i - x)
        < 1 * 1 := mul_lt_mul'' (tanhStepMinus_lt_one ρ _) (tanhStepMinus_lt_one ρ _)
          (tanhStepMinus_pos ρ _).le (tanhStepMinus_pos ρ _).le
      _ = 1 := one_mul 1

/-- Open unit-interval membership `cscModeWeight P ρ i x ∈ Set.Ioo 0 1`. -/
theorem cscModeWeight_mem_Ioo {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) (x : ℝ) :
    cscModeWeight P ρ i x ∈ Ioo (0 : ℝ) 1 :=
  ⟨cscModeWeight_pos P ρ i x, cscModeWeight_lt_one P ρ i x⟩

/-- Infinite smoothness ($C^\infty$) of each CSC mode weight in $x$. -/
theorem contDiff_cscModeWeight {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (i : Fin σ) :
    ContDiff ℝ ⊤ (cscModeWeight P ρ i) := by
  have hfun : cscModeWeight P ρ i = fun x ↦
      if i.1 = 0 then
        tanhStepMinus ρ (P i - x)
      else
        tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) *
          tanhStepMinus ρ (P i - x) := rfl
  rw [hfun]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]
    exact (contDiff_tanhStepMinus ρ).comp (contDiff_const.sub contDiff_id)
  · simp only [hi, ↓reduceIte]
    exact ((contDiff_tanhStepMinus ρ).comp (contDiff_id.sub contDiff_const)).mul
      ((contDiff_tanhStepMinus ρ).comp (contDiff_const.sub contDiff_id))

/-- Infinite smoothness ($C^\infty$) of the CSC weighted sum in $x$. -/
theorem contDiff_cscWeightedSum {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) (v : Fin σ → ℝ) :
    ContDiff ℝ ⊤ (cscWeightedSum P ρ v) := by
  have hfun : cscWeightedSum P ρ v = fun x ↦ ∑ i, cscModeWeight P ρ i x * v i := rfl
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ (contDiff_cscModeWeight P ρ i).mul contDiff_const

/-- Exact telescoping-plus-overlap decomposition for CSC mode $i$ with $i > 0$:
setting $\varphi_j = \sigma_-(\rho, P_j - x)$, we have
$w_i(\rho, x) = (\varphi_i - \varphi_{i-1}) + \varphi_{i-1} (1 - \varphi_i)$. -/
theorem cscModeWeight_eq_diff_add_overlap {σ : ℕ} (P : Fin σ → ℝ) (ρ : ℝ) {i : Fin σ}
    (hi : i.1 ≠ 0) (x : ℝ) :
    cscModeWeight P ρ i x =
      (tanhStepMinus ρ (P i - x) -
        tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x)) +
      tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x) *
        (1 - tanhStepMinus ρ (P i - x)) := by
  rw [cscModeWeight_def, ite_eq_right hi]
  have hflip :
      tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) =
        1 - tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x) := by
    have h1 := tanhStepPlus_add_tanhStepMinus ρ
      (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x)
    have h2 : tanhStepMinus ρ (x - P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) =
        tanhStepPlus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x) := by
      rw [tanhStepMinus_eq_tanhStepPlus_neg]
      congr 1
      ring
    linarith
  rw [hflip]
  ring

/-- Uniform-in-$x$ AM-GM overlap bound: whenever $\rho > 0$ and $b < a$, for every
$x \in \mathbb{R}$, $\sigma_-(\rho, a - x)(1 - \sigma_-(\rho, b - x)) \le
\exp(-2(a - b)/\rho)$. -/
theorem tanhStepMinus_mul_one_sub_le_exp {ρ a b : ℝ} (hρ : 0 < ρ) (hab : b < a) (x : ℝ) :
    tanhStepMinus ρ (a - x) * (1 - tanhStepMinus ρ (b - x)) ≤
      Real.exp (-2 * (a - b) / ρ) := by
  have h1 : tanhStepMinus ρ (a - x) = (1 + Real.exp (2 * (a - x) / ρ))⁻¹ :=
    tanhStepMinus_eq_inv_one_add_exp hρ.ne' (a - x)
  have h2 : 1 - tanhStepMinus ρ (b - x) = (1 + Real.exp (-2 * (b - x) / ρ))⁻¹ := by
    have hsum := tanhStepPlus_add_tanhStepMinus ρ (b - x)
    have hplus := tanhStepPlus_eq_inv_one_add_exp hρ.ne' (b - x)
    linarith
  rw [h1, h2]
  have hE1 : 0 < Real.exp (2 * (a - x) / ρ) := Real.exp_pos _
  have hE2 : 0 < Real.exp (-2 * (b - x) / ρ) := Real.exp_pos _
  have hprod : Real.exp (2 * (a - x) / ρ) * Real.exp (-2 * (b - x) / ρ) =
      Real.exp (2 * (a - b) / ρ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgap : 1 < Real.exp (2 * (a - b) / ρ) :=
    Real.one_lt_exp_iff.mpr (div_pos (by linarith) hρ)
  have hden : Real.exp (2 * (a - b) / ρ) ≤
      (1 + Real.exp (2 * (a - x) / ρ)) * (1 + Real.exp (-2 * (b - x) / ρ)) := by
    nlinarith [hprod]
  calc (1 + Real.exp (2 * (a - x) / ρ))⁻¹ * (1 + Real.exp (-2 * (b - x) / ρ))⁻¹
      = ((1 + Real.exp (2 * (a - x) / ρ)) * (1 + Real.exp (-2 * (b - x) / ρ)))⁻¹ :=
        (mul_inv _ _).symm
    _ ≤ (Real.exp (2 * (a - b) / ρ))⁻¹ := inv_anti₀ (lt_trans zero_lt_one hgap) hden
    _ = Real.exp (-2 * (a - b) / ρ) := by
        rw [← Real.exp_neg]
        congr 1
        ring

private lemma fin_sum_telescope {σ : ℕ} (hσ : 0 < σ) (f : Fin σ → ℝ) :
    f ⟨0, hσ⟩ + ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1),
      (f i - f ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) =
      f ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ := by
  have haux : ∀ k (hk : k < σ),
      f ⟨0, hσ⟩ + ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1 ∧ j.1 ≤ k),
        (f i - f ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) = f ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hemp : Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1 ∧ j.1 ≤ 0) = ∅ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        omega
      rw [hemp, Finset.sum_empty, add_zero]
    | succ m ih =>
      intro hk
      have hm : m < σ := Nat.lt_of_succ_lt hk
      let jm : Fin σ := ⟨m + 1, hk⟩
      have hsplit : Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1 ∧ j.1 ≤ m + 1) =
          insert jm (Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1 ∧ j.1 ≤ m)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, jm,
          Fin.ext_iff]
        omega
      have hnotmem : jm ∉ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1 ∧ j.1 ≤ m) := by
        simp [jm]
      rw [hsplit, Finset.sum_insert hnotmem]
      have hprev : (⟨jm.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) jm.2⟩ : Fin σ) = ⟨m, hm⟩ := by
        ext
        simp [jm]
      rw [hprev]
      linarith [ih hm]
  have heq_set : Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1) =
      Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1 ∧ j.1 ≤ σ - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq_set]
  exact haux (σ - 1) (Nat.sub_lt hσ Nat.one_pos)

private lemma sum_cscModeWeight_eq_last_add_overlap {σ : ℕ} (hσ : 0 < σ)
    (P : Fin σ → ℝ) (ρ x : ℝ) :
    ∑ i, cscModeWeight P ρ i x =
      tanhStepMinus ρ (P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ - x) +
        ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1),
          tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x) *
            (1 - tanhStepMinus ρ (P i - x)) := by
  let j0 : Fin σ := ⟨0, hσ⟩
  have huniv : (Finset.univ : Finset (Fin σ)) =
      insert j0 (Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1)) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      j0, Fin.ext_iff]
    omega
  have hnotmem : j0 ∉ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1) := by
    simp [j0]
  have hsplit : ∑ i : Fin σ, cscModeWeight P ρ i x =
      cscModeWeight P ρ j0 x +
        ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1), cscModeWeight P ρ i x := by
    conv_lhs => rw [huniv]
    exact Finset.sum_insert hnotmem
  have h0 : cscModeWeight P ρ j0 x = tanhStepMinus ρ (P j0 - x) := by
    rw [cscModeWeight_def]
    simp [j0]
  have hsum_pos :
      ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1), cscModeWeight P ρ i x =
        (∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1),
          (tanhStepMinus ρ (P i - x) -
            tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x))) +
        ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1),
          tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x) *
            (1 - tanhStepMinus ρ (P i - x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi0 : i.1 ≠ 0 := Nat.ne_of_gt (Finset.mem_filter.mp hi).2
    exact cscModeWeight_eq_diff_add_overlap P ρ hi0 x
  rw [hsplit, h0, hsum_pos, ← add_assoc, fin_sum_telescope hσ (fun j ↦ tanhStepMinus ρ (P j - x))]

/-- Partition-of-unity lower sandwich: for $\sigma > 0$, the sum of CSC mode weights is always
at least the lowest-threshold activation $\sigma_-(\rho, P_{\sigma - 1} - x)$. -/
theorem tanhStepMinus_last_le_sum_cscModeWeight {σ : ℕ} (hσ : 0 < σ)
    (P : Fin σ → ℝ) (ρ x : ℝ) :
    tanhStepMinus ρ (P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ - x) ≤
      ∑ i, cscModeWeight P ρ i x := by
  rw [sum_cscModeWeight_eq_last_add_overlap hσ P ρ x]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1),
      tanhStepMinus ρ (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - x) *
        (1 - tanhStepMinus ρ (P i - x)) := by
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (tanhStepMinus_pos ρ _).le ?_
    linarith [tanhStepMinus_lt_one ρ (P i - x)]
  linarith

/-- Partition-of-unity upper sandwich: for strictly decreasing thresholds $P$, $\sigma > 0$,
and $\rho > 0$, the sum of CSC mode weights exceeds $\sigma_-(\rho, P_{\sigma-1} - x)$ by at
most the uniform-in-$x$ exponential overlap sum
$\sum_{i > 0} \exp(-2 (P_{i-1} - P_i) / \rho)$. -/
theorem sum_cscModeWeight_le_tanhStepMinus_last_add {σ : ℕ} (hσ : 0 < σ)
    {P : Fin σ → ℝ} (hP : StrictAnti P) {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ∑ i, cscModeWeight P ρ i x ≤
      tanhStepMinus ρ (P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ - x) +
        ∑ i ∈ Finset.univ.filter (fun j : Fin σ ↦ 0 < j.1),
          Real.exp (-2 * (P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ - P i) / ρ) := by
  rw [sum_cscModeWeight_eq_last_add_overlap hσ P ρ x]
  gcongr with i hi
  have hi_pos : 0 < i.1 := (Finset.mem_filter.mp hi).2
  have hlt : (⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin σ) < i := by
    change i.1 - 1 < i.1
    omega
  exact tanhStepMinus_mul_one_sub_le_exp hρ (hP hlt) x

/-- Mutual exclusivity of discrete modes under strictly decreasing thresholds $P$. -/
theorem discreteModeIndicator_eq_zero_of_ne {σ : ℕ} {P : Fin σ → ℝ} (hP : StrictAnti P)
    {i j : Fin σ} (hij : i ≠ j) {x : ℝ} (hi : discreteModeIndicator P i x = 1) :
    discreteModeIndicator P j x = 0 := by
  have hi_act : P i ≤ x ∧ (∀ h : i.1 ≠ 0,
      x < P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) := by
    rw [discreteModeIndicator_def] at hi
    by_cases h0 : i.1 = 0
    · simp only [h0, ↓reduceIte] at hi
      refine ⟨by by_contra hle; simp [hle] at hi, fun hne ↦ False.elim (hne h0)⟩
    · simp only [h0, ↓reduceIte] at hi
      have hand : P i ≤ x ∧ x < P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
        by_contra h
        simp [h] at hi
      exact ⟨hand.1, fun _ ↦ hand.2⟩
  rw [discreteModeIndicator_def]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hj0 : j.1 ≠ 0 := by
      have : i.1 < j.1 := hlt
      omega
    simp only [hj0, ↓reduceIte]
    have hle_prev : i ≤ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ := by
      change i.1 ≤ j.1 - 1
      have : i.1 < j.1 := hlt
      omega
    have hP_le : P ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ ≤ P i :=
      hP.antitone hle_prev
    have hnot : ¬ (P j ≤ x ∧ x < P ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) := by
      intro h
      linarith [hi_act.1, h.2, hP_le]
    simp [hnot]
  · have hi0 : i.1 ≠ 0 := by
      have : j.1 < i.1 := hgt
      omega
    have hle_prev : j ≤ ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ := by
      change j.1 ≤ i.1 - 1
      have : j.1 < i.1 := hgt
      omega
    have hP_le : P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ ≤ P j :=
      hP.antitone hle_prev
    have hx_lt : x < P j := lt_of_lt_of_le (hi_act.2 hi0) hP_le
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte]
      exact ite_eq_right (not_le_of_gt hx_lt)
    · simp only [hj0, ↓reduceIte]
      exact ite_eq_right fun h ↦ not_le_of_gt hx_lt h.1

/-- Exact sum of discrete mode indicators under strictly decreasing thresholds $P$:
$\sum_i \chi_i(x) = \mathbf{1}_{P_{\sigma - 1} \le x}$. -/
theorem sum_discreteModeIndicator {σ : ℕ} (hσ : 0 < σ) {P : Fin σ → ℝ} (hP : StrictAnti P)
    (x : ℝ) :
    ∑ i, discreteModeIndicator P i x =
      if P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ ≤ x then 1 else 0 := by
  by_cases hlast : P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ ≤ x
  · simp only [hlast, ↓reduceIte]
    have hex : ∃ i : Fin σ, discreteModeIndicator P i x = 1 := by
      classical
      let S : Finset (Fin σ) := Finset.univ.filter (fun j : Fin σ ↦ P j ≤ x)
      have hSne : S.Nonempty := ⟨⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩, by simp [S, hlast]⟩
      let i0 : Fin σ := S.min' hSne
      have hi0_mem : i0 ∈ S := Finset.min'_mem S hSne
      have hi0_le : P i0 ≤ x := (Finset.mem_filter.mp hi0_mem).2
      refine ⟨i0, ?_⟩
      rw [discreteModeIndicator_def]
      by_cases h0 : i0.1 = 0
      · simp [h0, hi0_le]
      · simp only [h0, ↓reduceIte]
        have hprev_lt : (⟨i0.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i0.2⟩ : Fin σ) < i0 := by
          change i0.1 - 1 < i0.1
          omega
        have hprev_not : (⟨i0.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i0.2⟩ : Fin σ) ∉ S := by
          intro hmem
          exact not_le_of_gt hprev_lt (Finset.min'_le S _ hmem)
        have hx_lt : x < P ⟨i0.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i0.2⟩ := by
          simpa [S] using hprev_not
        simp [hi0_le, hx_lt]
    rcases hex with ⟨i, hi⟩
    rw [Finset.sum_eq_single i]
    · exact hi
    · intro j _ hji
      exact discreteModeIndicator_eq_zero_of_ne hP hji.symm hi
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  · simp only [hlast, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_le : i ≤ ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ := by
      change i.1 ≤ σ - 1
      omega
    have hP_le : P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ ≤ P i := hP.antitone hi_le
    have hnot : ¬ (P i ≤ x) := fun h ↦ hlast (le_trans hP_le h)
    rw [discreteModeIndicator_def]
    by_cases h0 : i.1 = 0
    · simp [h0, hnot]
    · simp only [h0, ↓reduceIte]
      exact ite_eq_right fun h ↦ hnot h.1

/-- Exact evaluation of `Dynamics.discreteWeightedSum` in the top mode $x \ge P_0$. -/
theorem discreteWeightedSum_eq_top {σ : ℕ} (hσ : 0 < σ) {P : Fin σ → ℝ} (hP : StrictAnti P)
    (v : Fin σ → ℝ) {x : ℝ} (hx : P ⟨0, hσ⟩ ≤ x) :
    discreteWeightedSum P v x = v ⟨0, hσ⟩ := by
  rw [discreteWeightedSum_def]
  have h0 : discreteModeIndicator P ⟨0, hσ⟩ x = 1 := by
    rw [discreteModeIndicator_def]
    simp [hx]
  rw [Finset.sum_eq_single ⟨0, hσ⟩]
  · rw [h0, one_mul]
  · intro j _ hj0
    rw [discreteModeIndicator_eq_zero_of_ne hP hj0.symm h0, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Exact evaluation of `Dynamics.discreteWeightedSum` in an interior mode $i > 0$ with
$P_i \le x < P_{i-1}$. -/
theorem discreteWeightedSum_eq_mid {σ : ℕ} {P : Fin σ → ℝ} (hP : StrictAnti P)
    (v : Fin σ → ℝ) {i : Fin σ} (hi : i.1 ≠ 0) {x : ℝ} (hlow : P i ≤ x)
    (hhigh : x < P ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩) :
    discreteWeightedSum P v x = v i := by
  rw [discreteWeightedSum_def]
  have h1 : discreteModeIndicator P i x = 1 := by
    rw [discreteModeIndicator_def, ite_eq_right hi]
    simp [hlow, hhigh]
  rw [Finset.sum_eq_single i]
  · rw [h1, one_mul]
  · intro j _ hji
    rw [discreteModeIndicator_eq_zero_of_ne hP hji.symm h1, zero_mul]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Below the lowest threshold ($x < P_{\sigma - 1}$), `Dynamics.discreteWeightedSum` vanishes. -/
theorem discreteWeightedSum_eq_zero_of_lt_last {σ : ℕ} (hσ : 0 < σ) {P : Fin σ → ℝ}
    (hP : StrictAnti P) (v : Fin σ → ℝ) {x : ℝ}
    (hx : x < P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩) :
    discreteWeightedSum P v x = 0 := by
  rw [discreteWeightedSum_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi_le : i ≤ ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ := by
    change i.1 ≤ σ - 1
    omega
  have hP_le : P ⟨σ - 1, Nat.sub_lt hσ Nat.one_pos⟩ ≤ P i := hP.antitone hi_le
  have hnot : ¬ (P i ≤ x) := not_le_of_gt (lt_of_lt_of_le hx hP_le)
  have h0 : discreteModeIndicator P i x = 0 := by
    rw [discreteModeIndicator_def]
    by_cases h0 : i.1 = 0
    · simp [h0, hnot]
    · simp only [h0, ↓reduceIte]
      exact ite_eq_right fun h ↦ hnot h.1
  rw [h0, zero_mul]

private lemma abs_tanhStepMinus_sub_ind_le {ρ δ s : ℝ} (hρ : 0 < ρ) (hδ : δ ≤ |s|) :
    |tanhStepMinus ρ s - (if s ≤ 0 then 1 else 0)| ≤ Real.exp (-2 * δ / ρ) := by
  by_cases hs : s ≤ 0
  · simp only [hs, ↓reduceIte]
    have hlt : tanhStepMinus ρ s < 1 := tanhStepMinus_lt_one ρ s
    rw [abs_of_neg (by linarith), neg_sub]
    have h1 := one_sub_tanhStepMinus_le_exp hρ hs
    have habs : |s| = -s := abs_of_nonpos hs
    have hexp : 2 * s / ρ ≤ -2 * δ / ρ := by
      apply div_le_div_of_nonneg_right _ hρ.le
      linarith
    exact le_trans h1 (Real.exp_le_exp.mpr hexp)
  · simp only [hs, ↓reduceIte, sub_zero]
    have hpos : 0 < s := lt_of_not_ge hs
    rw [abs_of_pos (tanhStepMinus_pos ρ s)]
    have h1 := tanhStepMinus_le_exp hρ hpos.le
    have habs : |s| = s := abs_of_pos hpos
    have hexp : -2 * s / ρ ≤ -2 * δ / ρ := by
      apply div_le_div_of_nonneg_right _ hρ.le
      linarith
    exact le_trans h1 (Real.exp_le_exp.mpr hexp)

/-- Quantitative exponential convergence of each CSC mode weight to its discrete mode indicator
at any point separated by at least $\delta > 0$ from all thresholds $P_j$. -/
theorem abs_cscModeWeight_sub_discreteModeIndicator_le {σ : ℕ} {P : Fin σ → ℝ}
    {ρ δ x : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hsep : ∀ j : Fin σ, δ ≤ |x - P j|) (i : Fin σ) :
    |cscModeWeight P ρ i x - discreteModeIndicator P i x| ≤ 2 * Real.exp (-2 * δ / ρ) := by
  rw [cscModeWeight_def, discreteModeIndicator_def]
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]
    have hsep_i : δ ≤ |P i - x| := by
      rw [abs_sub_comm]
      exact hsep i
    have hiff : (P i - x ≤ 0) ↔ (P i ≤ x) := sub_nonpos
    have h1 := abs_tanhStepMinus_sub_ind_le hρ hsep_i
    simp only [hiff] at h1
    linarith [Real.exp_pos (-2 * δ / ρ)]
  · simp only [hi, ↓reduceIte]
    let j : Fin σ := ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
    let a : ℝ := tanhStepMinus ρ (x - P j)
    let b : ℝ := tanhStepMinus ρ (P i - x)
    let a₀ : ℝ := if x < P j then 1 else 0
    let b₀ : ℝ := if P i ≤ x then 1 else 0
    have ha_ind : (if x - P j ≤ 0 then (1 : ℝ) else 0) = a₀ := by
      have hne : x ≠ P j := by
        intro heq
        have := hsep j
        rw [heq, sub_self, abs_zero] at this
        linarith
      have hiff : (x - P j ≤ 0) ↔ (x < P j) := by
        constructor
        · intro h
          exact lt_of_le_of_ne (sub_nonpos.mp h) hne
        · intro h
          exact sub_nonpos.mpr h.le
      simp only [a₀, hiff]
    have hb_ind : (if P i - x ≤ 0 then (1 : ℝ) else 0) = b₀ := by
      simp only [b₀, sub_nonpos]
    have ha_err : |a - a₀| ≤ Real.exp (-2 * δ / ρ) := by
      rw [← ha_ind]
      exact abs_tanhStepMinus_sub_ind_le hρ (hsep j)
    have hb_err : |b - b₀| ≤ Real.exp (-2 * δ / ρ) := by
      rw [← hb_ind]
      have hsep_i : δ ≤ |P i - x| := by
        rw [abs_sub_comm]
        exact hsep i
      exact abs_tanhStepMinus_sub_ind_le hρ hsep_i
    have hprod_ind : (if P i ≤ x ∧ x < P j then (1 : ℝ) else 0) = a₀ * b₀ := by
      simp only [a₀, b₀]
      by_cases h1 : P i ≤ x <;> by_cases h2 : x < P j <;> simp [h1, h2]
    rw [hprod_ind]
    have hdecomp : a * b - a₀ * b₀ = (a - a₀) * b + a₀ * (b - b₀) := by ring
    have hb_le : |b| ≤ 1 := by
      rw [abs_of_pos (tanhStepMinus_pos ρ (P i - x))]
      exact (tanhStepMinus_lt_one ρ (P i - x)).le
    have ha0_le : |a₀| ≤ 1 := by
      simp only [a₀]
      split_ifs <;> norm_num
    calc |a * b - a₀ * b₀|
        = |(a - a₀) * b + a₀ * (b - b₀)| := by rw [hdecomp]
      _ ≤ |(a - a₀) * b| + |a₀ * (b - b₀)| := abs_add_le _ _
      _ = |a - a₀| * |b| + |a₀| * |b - b₀| := by rw [abs_mul, abs_mul]
      _ ≤ Real.exp (-2 * δ / ρ) * 1 + 1 * Real.exp (-2 * δ / ρ) := by
          gcongr
      _ = 2 * Real.exp (-2 * δ / ρ) := by ring

/-- Quantitative exponential convergence of `Dynamics.cscWeightedSum` to
`Dynamics.discreteWeightedSum` at any point separated by at least $\delta > 0$ from all
thresholds $P_j$. -/
theorem abs_cscWeightedSum_sub_discreteWeightedSum_le {σ : ℕ} {P : Fin σ → ℝ}
    (v : Fin σ → ℝ) {ρ δ x : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hsep : ∀ j : Fin σ, δ ≤ |x - P j|) :
    |cscWeightedSum P ρ v x - discreteWeightedSum P v x| ≤
      (2 * ∑ i, |v i|) * Real.exp (-2 * δ / ρ) := by
  rw [cscWeightedSum_def, discreteWeightedSum_def, ← Finset.sum_sub_distrib]
  calc |∑ i, (cscModeWeight P ρ i x * v i - discreteModeIndicator P i x * v i)|
      ≤ ∑ i, |cscModeWeight P ρ i x * v i - discreteModeIndicator P i x * v i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |cscModeWeight P ρ i x - discreteModeIndicator P i x| * |v i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← sub_mul, abs_mul]
    _ ≤ ∑ i, (2 * Real.exp (-2 * δ / ρ)) * |v i| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        gcongr
        exact abs_cscModeWeight_sub_discreteModeIndicator_le hρ hδ hsep i
    _ = (2 * ∑ i, |v i|) * Real.exp (-2 * δ / ρ) := by
        rw [← Finset.mul_sum]
        ring

private lemma exists_pos_sep_of_notMem_range {σ : ℕ} {P : Fin σ → ℝ} {x : ℝ}
    (hx : x ∉ Set.range P) : ∃ δ > 0, ∀ j : Fin σ, δ ≤ |x - P j| := by
  by_cases hσ : σ = 0
  · refine ⟨1, zero_lt_one, fun j ↦ ?_⟩
    exact False.elim (Nat.not_lt_zero j.1 (hσ ▸ j.2))
  · have hne : (Finset.univ : Finset (Fin σ)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hσ⟩, Finset.mem_univ _⟩
    let δ : ℝ := (Finset.univ.image (fun j : Fin σ ↦ |x - P j|)).min' (hne.image _)
    have hδ_mem : δ ∈ Finset.univ.image (fun j : Fin σ ↦ |x - P j|) :=
      Finset.min'_mem _ _
    rcases Finset.mem_image.mp hδ_mem with ⟨j0, _, hj0⟩
    have hδ_pos : 0 < δ := by
      rw [← hj0]
      refine abs_pos.mpr (sub_ne_zero.mpr ?_)
      intro heq
      exact hx ⟨j0, heq.symm⟩
    refine ⟨δ, hδ_pos, fun j ↦ ?_⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Pointwise asymptotic convergence as $\rho \to 0^+$: off the threshold set $\mathrm{range}(P)$,
each smooth weight `Dynamics.cscModeWeight` converges to `Dynamics.discreteModeIndicator`. -/
theorem tendsto_cscModeWeight_of_notMem_range {σ : ℕ} {P : Fin σ → ℝ}
    (i : Fin σ) {x : ℝ} (hx : x ∉ Set.range P) :
    Tendsto (fun ρ ↦ cscModeWeight P ρ i x) (𝓝[>] 0) (𝓝 (discreteModeIndicator P i x)) := by
  rcases exists_pos_sep_of_notMem_range hx with ⟨δ, hδ, hsep⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun ρ : ℝ ↦ 2 * Real.exp (-2 * δ / ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_exp_neg_div_nhdsGT (c := 2 * δ) (by linarith)).const_mul 2
    simpa [neg_mul] using h1
  have hlt := hlim.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hlt] with ρ hρ hρ_lt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_cscModeWeight_sub_discreteModeIndicator_le hρ hδ hsep i) hρ_lt

/-- Pointwise asymptotic convergence as $\rho \to 0^+$: off the threshold set $\mathrm{range}(P)$,
`Dynamics.cscWeightedSum` converges to `Dynamics.discreteWeightedSum`. -/
theorem tendsto_cscWeightedSum_of_notMem_range {σ : ℕ} {P : Fin σ → ℝ}
    (v : Fin σ → ℝ) {x : ℝ} (hx : x ∉ Set.range P) :
    Tendsto (fun ρ ↦ cscWeightedSum P ρ v x) (𝓝[>] 0) (𝓝 (discreteWeightedSum P v x)) := by
  rcases exists_pos_sep_of_notMem_range hx with ⟨δ, hδ, hsep⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun ρ : ℝ ↦ (2 * ∑ i, |v i|) * Real.exp (-2 * δ / ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 := (tendsto_exp_neg_div_nhdsGT (c := 2 * δ) (by linarith)).const_mul (2 * ∑ i, |v i|)
    simpa [neg_mul] using h1
  have hlt := hlim.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hlt] with ρ hρ hρ_lt
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_cscWeightedSum_sub_discreteWeightedSum_le v hρ hδ hsep) hρ_lt

/-- Exact threshold-boundary half-split for mode $0$: at $x = P_0$,
`cscModeWeight P ρ 0 (P 0) = 1 / 2` identically for every $\rho \in \mathbb{R}$. -/
theorem cscModeWeight_zero_at_threshold {σ : ℕ} (hσ : 0 < σ) (P : Fin σ → ℝ) (ρ : ℝ) :
    cscModeWeight P ρ ⟨0, hσ⟩ (P ⟨0, hσ⟩) = 1 / 2 := by
  rw [cscModeWeight_def]
  simp

/-- Asymptotic threshold-boundary half-split for any lower mode $j$ ($0 < j$) under strictly
decreasing thresholds $P$: as $\rho \to 0^+$, `cscModeWeight P ρ j (P j) → 1 / 2`. -/
theorem tendsto_cscModeWeight_at_threshold {σ : ℕ} {P : Fin σ → ℝ} (hP : StrictAnti P)
    {j : Fin σ} (hj : 0 < j.1) :
    Tendsto (fun ρ ↦ cscModeWeight P ρ j (P j)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hj0 : j.1 ≠ 0 := Nat.ne_of_gt hj
  have hfun : (fun ρ ↦ cscModeWeight P ρ j (P j)) =
      fun ρ ↦ tanhStepMinus ρ (P j - P ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) *
        (1 / 2) := by
    funext ρ
    rw [cscModeWeight_def, ite_eq_right hj0, sub_self, tanhStepMinus_zero]
  rw [hfun]
  have hlt : (⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ : Fin σ) < j := by
    change j.1 - 1 < j.1
    omega
  have hdiff : P j - P ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩ < 0 :=
    sub_neg.mpr (hP hlt)
  simpa using (tendsto_tanhStepMinus_neg hdiff).mul_const (1 / 2 : ℝ)

end CSCWeights

/-! ### Lawden primer-vector unit-sphere minimization -/

section PrimerVector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lawden primer-vector unit direction $\alpha^*(v) = -v / \|v\|$ minimizing
$\alpha \mapsto \langle v, \alpha \rangle$ over the unit sphere of a real inner product space. -/
noncomputable def primerUnitDir (v : E) : E :=
  -(‖v‖⁻¹ • v)

/-- Definitional characterization of `Dynamics.primerUnitDir`. -/
theorem primerUnitDir_def (v : E) : primerUnitDir v = -(‖v‖⁻¹ • v) := rfl

/-- Evaluation formula for `Dynamics.primerUnitDir`. -/
@[simp, grind =]
lemma primerUnitDir_apply (v : E) : primerUnitDir v = -(‖v‖⁻¹ • v) := rfl

/-- At the zero vector, `Dynamics.primerUnitDir` evaluates to $0$. -/
theorem primerUnitDir_zero : primerUnitDir (0 : E) = 0 := by
  rw [primerUnitDir_def, smul_zero, neg_zero]

/-- For every nonzero vector $v$, `Dynamics.primerUnitDir v` has unit norm. -/
theorem norm_primerUnitDir {v : E} (hv : v ≠ 0) : ‖primerUnitDir v‖ = 1 := by
  rw [primerUnitDir_def, norm_neg, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Inner product identity $\langle v, \alpha^*(v) \rangle = -\|v\|$, valid for all $v \in E$
(including $v = 0$). -/
theorem inner_primerUnitDir (v : E) : inner ℝ v (primerUnitDir v) = -‖v‖ := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [primerUnitDir_def, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

/-- Global optimality on the unit sphere: for $v \neq 0$, `Dynamics.primerUnitDir v` lies on
`Metric.sphere 0 1` and minimizes $\alpha \mapsto \langle v, \alpha \rangle$ over
`Metric.sphere 0 1`. -/
theorem isMinOn_inner_unitSphere_primerUnitDir {v : E} (hv : v ≠ 0) :
    IsMinOn (fun α : E ↦ inner ℝ v α) (Metric.sphere (0 : E) 1) (primerUnitDir v) := by
  intro α hα
  change inner ℝ v (primerUnitDir v) ≤ inner ℝ v α
  have hα_norm : ‖α‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hα
  have hopt_norm : ‖primerUnitDir v‖ = 1 := norm_primerUnitDir hv
  rw [inner_primerUnitDir]
  have hcs : |inner ℝ v α| ≤ ‖v‖ * ‖α‖ := abs_real_inner_le_norm v α
  rw [hα_norm, ← hopt_norm, hopt_norm, mul_one] at hcs
  linarith [(abs_le.mp hcs).1]

/-- Uniqueness of the Lawden primer-vector minimizer on the unit sphere: if $v \neq 0$,
$\|\alpha\| = 1$, and $\langle v, \alpha \rangle = -\|v\|$, then $\alpha = \alpha^*(v)$. -/
theorem eq_primerUnitDir_of_inner_eq_neg_norm {v α : E} (hv : v ≠ 0) (hα : ‖α‖ = 1)
    (hmin : inner ℝ v α = -‖v‖) : α = primerUnitDir v := by
  have h1 : inner ℝ v (-α) = ‖v‖ * ‖-α‖ := by
    rw [inner_neg_right, hmin, neg_neg, norm_neg, hα, mul_one]
  have hcol : ‖-α‖ • v = ‖v‖ • (-α) := inner_eq_norm_mul_iff_real.mp h1
  rw [norm_neg, hα, one_smul] at hcol
  have hneg : -α = ‖v‖⁻¹ • v := by
    calc -α = ‖v‖⁻¹ • (‖v‖ • (-α)) := (inv_smul_smul₀ (norm_ne_zero_iff.mpr hv) (-α)).symm
      _ = ‖v‖⁻¹ • v := by rw [← hcol]
  rw [primerUnitDir_def, ← hneg, neg_neg]

/-- Infinite smoothness ($C^\infty$) of `Dynamics.primerUnitDir` away from the origin. -/
theorem contDiffAt_primerUnitDir {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ ⊤ (primerUnitDir (E := E)) v := by
  have hfun : (primerUnitDir (E := E)) = fun w : E ↦ -(‖w‖⁻¹ • w) := rfl
  rw [hfun]
  have hnorm : ContDiffAt ℝ ⊤ (fun w : E ↦ ‖w‖) v := contDiffAt_id.norm ℝ hv
  have hinv : ContDiffAt ℝ ⊤ (fun w : E ↦ ‖w‖⁻¹) v := hnorm.inv (norm_ne_zero_iff.mpr hv)
  exact (hinv.smul contDiffAt_id).neg

end PrimerVector

/-! ### Grönwall asymptotic trajectory convergence for smooth homotopy ODEs -/

section GronwallHomotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative Grönwall error estimate for a smooth-homotopy ODE trajectory $z_s$ against a
reference solution $z^*$ of $z^{*\prime} = f_{\lim}(t, z^*(t))$ on $[a, b]$ inside a
time-dependent domain $s(t)$ on which $f_{\lim}(t, \cdot)$ is $K$-Lipschitz. -/
theorem dist_le_of_smooth_homotopy_ODE {f_s f_lim : ℝ → E → E} {s : ℝ → Set E} {K : ℝ≥0}
    {z_s z_star : ℝ → E} {a b ε : ℝ}
    (hLip : ∀ t ∈ Ico a b, LipschitzOnWith K (f_lim t) (s t))
    (hzs_cont : ContinuousOn z_s (Icc a b))
    (hzs_ode : ∀ t ∈ Ico a b, HasDerivWithinAt z_s (f_s t (z_s t)) (Ici t) t)
    (hzs_mem : ∀ t ∈ Ico a b, z_s t ∈ s t)
    (hzstar_cont : ContinuousOn z_star (Icc a b))
    (hzstar_ode : ∀ t ∈ Ico a b, HasDerivWithinAt z_star (f_lim t (z_star t)) (Ici t) t)
    (hzstar_mem : ∀ t ∈ Ico a b, z_star t ∈ s t)
    (hdefect : ∀ t ∈ Ico a b, dist (f_s t (z_s t)) (f_lim t (z_s t)) ≤ ε) :
    ∀ t ∈ Icc a b,
      dist (z_s t) (z_star t) ≤ gronwallBound (dist (z_s a) (z_star a)) K ε (t - a) := by
  intro t ht
  have hzero : ∀ u ∈ Ico a b, dist (f_lim u (z_star u)) (f_lim u (z_star u)) ≤ (0 : ℝ) := by
    intro u _
    rw [dist_self]
  have h := dist_le_of_approx_trajectories_ODE_of_mem hLip hzs_cont hzs_ode hdefect hzs_mem
    hzstar_cont hzstar_ode hzero hzstar_mem le_rfl t ht
  rwa [add_zero] at h

/-- Uniform convergence on $[a, b]$ of parameterized ODE solutions $z_\alpha$ to a reference
solution $z^*$ as the initial error $\delta_\alpha \to 0$ and vector-field defect
$\varepsilon_\alpha \to 0$ along any filter $l$. -/
theorem tendsto_uniform_of_smooth_homotopy_ODE {ι : Type*} {l : Filter ι}
    {f : ι → ℝ → E → E} {f_lim : ℝ → E → E} {s : ℝ → Set E} {K : ℝ≥0}
    {z : ι → ℝ → E} {z_star : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    {δ ε : ι → ℝ}
    (hLip : ∀ t ∈ Ico a b, LipschitzOnWith K (f_lim t) (s t))
    (hz_cont : ∀ᶠ α in l, ContinuousOn (z α) (Icc a b))
    (hz_ode : ∀ᶠ α in l, ∀ t ∈ Ico a b, HasDerivWithinAt (z α) (f α t (z α t)) (Ici t) t)
    (hz_mem : ∀ᶠ α in l, ∀ t ∈ Ico a b, z α t ∈ s t)
    (hzstar_cont : ContinuousOn z_star (Icc a b))
    (hzstar_ode : ∀ t ∈ Ico a b, HasDerivWithinAt z_star (f_lim t (z_star t)) (Ici t) t)
    (hzstar_mem : ∀ t ∈ Ico a b, z_star t ∈ s t)
    (hinit : ∀ᶠ α in l, dist (z α a) (z_star a) ≤ δ α)
    (hdefect : ∀ᶠ α in l, ∀ t ∈ Ico a b, dist (f α t (z α t)) (f_lim t (z α t)) ≤ ε α)
    (hδ_lim : Tendsto δ l (𝓝 0))
    (hε_lim : Tendsto ε l (𝓝 0)) :
    TendstoUniformlyOn z z_star l (Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have hbound_lim : Tendsto (fun α ↦ gronwallBound (δ α) K (ε α) (b - a)) l (𝓝 0) := by
    by_cases hK : (K : ℝ) = 0
    · have hfun : (fun α ↦ gronwallBound (δ α) K (ε α) (b - a)) =
          fun α ↦ δ α + ε α * (b - a) := by
        funext α
        rw [hK, gronwallBound_K0]
      rw [hfun]
      simpa using hδ_lim.add (hε_lim.mul_const (b - a))
    · have hfun : (fun α ↦ gronwallBound (δ α) K (ε α) (b - a)) =
          fun α ↦ δ α * Real.exp ((K : ℝ) * (b - a)) +
            ε α / (K : ℝ) * (Real.exp ((K : ℝ) * (b - a)) - 1) := by
        funext α
        rw [gronwallBound_of_K_ne_0 hK]
      rw [hfun]
      simpa using (hδ_lim.mul_const _).add ((hε_lim.div_const (K : ℝ)).mul_const _)
  have hbound_lt := hbound_lim.eventually (gt_mem_nhds hη)
  filter_upwards [hz_cont, hz_ode, hz_mem, hinit, hdefect, hbound_lt] with
    α hα_cont hα_ode hα_mem hα_init hα_def hα_lt t ht
  have hdist_le : dist (z α t) (z_star t) ≤ gronwallBound (δ α) K (ε α) (t - a) := by
    have hzero : ∀ u ∈ Ico a b, dist (f_lim u (z_star u)) (f_lim u (z_star u)) ≤ (0 : ℝ) := by
      intro u _
      rw [dist_self]
    have h := dist_le_of_approx_trajectories_ODE_of_mem hLip hα_cont hα_ode hα_def hα_mem
      hzstar_cont hzstar_ode hzero hzstar_mem hα_init t ht
    rwa [add_zero] at h
  have hδ_nonneg : 0 ≤ δ α := le_trans dist_nonneg hα_init
  have hmono_le : gronwallBound (δ α) K (ε α) (t - a) ≤ gronwallBound (δ α) K (ε α) (b - a) := by
    by_cases hε_nonneg : 0 ≤ ε α
    · exact gronwallBound_mono hδ_nonneg hε_nonneg K.coe_nonneg (sub_le_sub_right ht.2 a)
    · have ha_eq_b : a = b := by
        by_contra hne
        have ha_lt_b : a < b := lt_of_le_of_ne hab hne
        have h0 : 0 ≤ ε α := le_trans dist_nonneg (hα_def a ⟨le_rfl, ha_lt_b⟩)
        exact hε_nonneg h0
      have ht_eq_b : t = b := le_antisymm ht.2 (ha_eq_b ▸ ht.1)
      rw [ht_eq_b]
  rw [dist_comm]
  exact lt_of_le_of_lt (le_trans hdist_le hmono_le) hα_lt

end GronwallHomotopy

/-! ### Nontrivial witnesses and sharpness checks -/

section Witnesses

private lemma strictAnti_two_threshold : StrictAnti (![10, 5] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  norm_num

/-- Positive non-vacuity witness on the two-threshold table $P = (10, 5)$:
at the interior point $x = 7$ (mode $1$), the smooth weights converge to $0$ (mode $0$) and $1$
(mode $1$) as $\rho \to 0^+$, while the weighted sum with values $(100, 200)$ converges to $200$. -/
theorem witness_csc_two_threshold_convergence :
    let P : Fin 2 → ℝ := ![10, 5]
    let v : Fin 2 → ℝ := ![100, 200]
    StrictAnti P ∧
      Tendsto (fun ρ ↦ cscModeWeight P ρ 0 7) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ρ ↦ cscModeWeight P ρ 1 7) (𝓝[>] 0) (𝓝 1) ∧
      Tendsto (fun ρ ↦ cscWeightedSum P ρ v 7) (𝓝[>] 0) (𝓝 200) := by
  let P : Fin 2 → ℝ := ![10, 5]
  let v : Fin 2 → ℝ := ![100, 200]
  have hP : StrictAnti P := strictAnti_two_threshold
  have hx : (7 : ℝ) ∉ Set.range P := by
    rintro ⟨j, hj⟩
    fin_cases j <;> simp [P] at hj
  have h0 : discreteModeIndicator P 0 7 = 0 := by
    rw [discreteModeIndicator_def]
    simp [P]
    norm_num
  have h1 : discreteModeIndicator P 1 7 = 1 := by
    rw [discreteModeIndicator_def]
    simp [P]
    norm_num
  have hsum : discreteWeightedSum P v 7 = 200 := by
    have hmid := discreteWeightedSum_eq_mid hP v (i := (1 : Fin 2)) (x := 7) (by decide)
      (by simp [P]; norm_num) (by simp [P]; norm_num)
    simpa [v] using hmid
  refine ⟨hP, ?_, ?_, ?_⟩
  · have ht := tendsto_cscModeWeight_of_notMem_range (P := P) 0 hx
    rwa [h0] at ht
  · have ht := tendsto_cscModeWeight_of_notMem_range (P := P) 1 hx
    rwa [h1] at ht
  · have ht := tendsto_cscWeightedSum_of_notMem_range (P := P) v hx
    rwa [hsum] at ht

/-- Sharpness witness for the off-threshold hypothesis $x \notin \mathrm{range}(P)$:
on $P = (10, 5)$, at the threshold point $x = P_0 = 10$ the discrete indicator equals $1$,
whereas the smooth weight `cscModeWeight P ρ 0 10` equals $1/2$ for every $\rho$, so
it does not converge to `discreteModeIndicator P 0 10` as $\rho \to 0^+$. -/
theorem witness_csc_threshold_boundary_split :
    let P : Fin 2 → ℝ := ![10, 5]
    (∀ ρ : ℝ, cscModeWeight P ρ 0 10 = 1 / 2) ∧
      discreteModeIndicator P 0 10 = 1 ∧
      ¬ Tendsto (fun ρ ↦ cscModeWeight P ρ 0 10) (𝓝[>] 0) (𝓝 (discreteModeIndicator P 0 10)) := by
  let P : Fin 2 → ℝ := ![10, 5]
  have hhalf : ∀ ρ : ℝ, cscModeWeight P ρ 0 10 = 1 / 2 := fun ρ ↦ by
    have h := cscModeWeight_zero_at_threshold Nat.zero_lt_two P ρ
    simp only [P, Fin.mk_zero, Matrix.cons_val_zero] at h
    exact h
  have hind : discreteModeIndicator P 0 10 = 1 := by
    rw [discreteModeIndicator_def]
    simp [P]
  refine ⟨hhalf, hind, fun htend ↦ ?_⟩
  have hconst : Tendsto (fun ρ : ℝ ↦ cscModeWeight P ρ 0 10) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hfun : (fun ρ : ℝ ↦ cscModeWeight P ρ 0 10) = fun _ ↦ (1 / 2 : ℝ) := funext hhalf
    rw [hfun]
    exact tendsto_const_nhds
  rw [hind] at htend
  have heq : (1 / 2 : ℝ) = 1 := tendsto_nhds_unique hconst htend
  norm_num at heq

/-- Concrete 3D Euclidean witness for Lawden primer-vector minimization: for $v = (3, 4, 0) \in
\mathbb{R}^3$ (with $\|v\| = 5$), the optimal unit direction achieves $\langle v, \alpha^*(v)\rangle
= -5$, is uniquely determined on the unit sphere, and strictly outperforms the antipodal unit
vector $e_0 = (1, 0, 0)$ which yields inner product $3 > -5$. -/
theorem witness_primerUnitDir_euclidean3 :
    let v : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 4, 0]
    let e0 : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]
    ‖v‖ = 5 ∧
      ‖primerUnitDir v‖ = 1 ∧
      inner ℝ v (primerUnitDir v) = -5 ∧
      ‖e0‖ = 1 ∧
      inner ℝ v (primerUnitDir v) < inner ℝ v e0 ∧
      e0 ≠ primerUnitDir v := by
  let v : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3, 4, 0]
  let e0 : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]
  have hv_norm : ‖v‖ = 5 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖v i‖ ^ 2 = (5 : ℝ) ^ 2 := by
      simp [v, Fin.sum_univ_three]
      norm_num
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hv_ne : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv_norm
    norm_num at hv_norm
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖e0 i‖ ^ 2 = (1 : ℝ) ^ 2 := by
      simp [e0, Fin.sum_univ_three]
    rw [hsum, Real.sqrt_sq (by norm_num)]
  have hinner_e0 : inner ℝ v e0 = 3 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [v, e0, dotProduct, Fin.sum_univ_three]
  have hinner_opt : inner ℝ v (primerUnitDir v) = -5 := by
    rw [inner_primerUnitDir, hv_norm]
  refine ⟨hv_norm, norm_primerUnitDir hv_ne, hinner_opt, he0_norm, by linarith, fun heq ↦ ?_⟩
  have h3 : inner ℝ v e0 = inner ℝ v (primerUnitDir v) := congrArg (inner ℝ v) heq
  linarith

end Witnesses

end Dynamics
