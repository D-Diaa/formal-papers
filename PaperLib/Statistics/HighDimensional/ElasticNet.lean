module

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elastic-Net Proximal Shrinkage, Differentiability, and Minimum-Norm Interpolation

This module develops the scalar and coordinatewise Euclidean elastic-net penalty
$P_\gamma(w) = \gamma |w| + \frac{1 - \gamma}{2} w^2$ and its quadratic proximal operator
$\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)
= S_{\gamma\lambda}(h) / (\hat{q} + \lambda(1 - \gamma))$
of Zou and Hastie. We establish piecewise closed forms, odd symmetry, monotonicity, Lipschitz
continuity, exact differentiability away from the kinks $|h| = \gamma\lambda$, the exact quadratic
strong-convexity gap and unique global optimality for the elastic-net proximal objective on
$\mathbb{R}$ and `EuclideanSpace ℝ J`, and the small-regularization limits $\lambda \to 0$ and
$\lambda \to 0^+$ toward minimum elastic-net penalty interpolation.

## Main declarations

- `Real.elasticNetPenalty`, `Real.elasticNetProx`, `Real.elasticNetProxDeriv`,
  `Real.elasticNetProxObj`, `EuclideanSpace.elasticNetProx`: elastic-net penalty, scalar and
  coordinatewise Euclidean proximal operators, off-kink derivative, and proximal objective.
- `Real.elasticNetProx_of_abs_le`, `Real.elasticNetProx_of_ge`, `Real.elasticNetProx_of_le_neg`,
  `Real.elasticNetProx_neg`, `Real.elasticNetProxDeriv_of_abs_le`,
  `Real.elasticNetProxDeriv_of_gt_abs`, `Real.elasticNetProxDeriv_neg`: piecewise branches and
  symmetry.
- `Real.elasticNetProxDeriv_nonneg`, `Real.elasticNetProxDeriv_le`,
  `Real.monotone_elasticNetProx`, `Real.lipschitzWith_elasticNetProx`,
  `Real.hasDerivAt_elasticNetProx`: derivative bounds, monotonicity, Lipschitz continuity, and
  off-kink differentiability.
- `Real.proximal_gap_elasticNetProx`, `Real.proximal_le_forall_iff_eq_elasticNetProx`,
  `Real.isMinOn_proximal_elasticNetProx`, `EuclideanSpace.proximal_gap_elasticNetProx`,
  `EuclideanSpace.isMinOn_proximal_elasticNetProx`: quadratic strong-convexity gap and unique
  global optimality on $\mathbb{R}$ and `EuclideanSpace ℝ J`.
- `Real.tendsto_elasticNetProx_zero_right`, `EuclideanSpace.elasticNetPenalized_penalty_le`,
  `EuclideanSpace.elasticNetPenalized_residual_le`,
  `EuclideanSpace.tendsto_elasticNetPenalized_residual_zero_right`: small-regularization limits
  as $\lambda \to 0$ and $\lambda \to 0^+$ for interpolating estimators.
-/

public section

open scoped NNReal

/-! ### 1. Scalar elastic-net penalty, proximal operator, and piecewise symmetry -/

namespace Real

/-- Scalar elastic-net penalty $P_\gamma(w) = \gamma |w| + \frac{1 - \gamma}{2} w^2$ interpolating
between $\ell_1$ ($\gamma = 1$) and squared $\ell_2$ ($\gamma = 0$) regularization. -/
@[expose] noncomputable def elasticNetPenalty (gamma w : ℝ) : ℝ :=
  gamma * |w| + ((1 - gamma) / 2) * w ^ 2

/-- Definitional equality for `Real.elasticNetPenalty`. -/
lemma elasticNetPenalty_def (gamma w : ℝ) :
    elasticNetPenalty gamma w = gamma * |w| + ((1 - gamma) / 2) * w ^ 2 := rfl

/-- The elastic-net penalty vanishes at $w = 0$ for every $\gamma \in \mathbb{R}$. -/
@[simp]
lemma elasticNetPenalty_zero (gamma : ℝ) : elasticNetPenalty gamma 0 = 0 := by
  rw [elasticNetPenalty_def, abs_zero, mul_zero, sq, mul_zero, mul_zero, add_zero]

/-- The elastic-net penalty is even in $w$ for every $\gamma \in \mathbb{R}$. -/
@[simp]
lemma elasticNetPenalty_neg (gamma w : ℝ) :
    elasticNetPenalty gamma (-w) = elasticNetPenalty gamma w := by
  rw [elasticNetPenalty_def, elasticNetPenalty_def, abs_neg, neg_sq]

/-- For $\gamma \in [0, 1]$, the scalar elastic-net penalty is nonnegative on $\mathbb{R}$. -/
theorem elasticNetPenalty_nonneg {gamma : ℝ} (h0 : 0 ≤ gamma) (h1 : gamma ≤ 1) (w : ℝ) :
    0 ≤ elasticNetPenalty gamma w := by
  rw [elasticNetPenalty_def]
  have h1g : 0 ≤ 1 - gamma := sub_nonneg.mpr h1
  positivity

/-- At $\gamma = 1$, the elastic-net penalty reduces to the $\ell_1$ norm $|w|$. -/
lemma elasticNetPenalty_one (w : ℝ) : elasticNetPenalty 1 w = |w| := by
  rw [elasticNetPenalty_def]
  ring

/-- At $\gamma = 0$, the elastic-net penalty reduces to the quadratic penalty $\frac{1}{2} w^2$. -/
lemma elasticNetPenalty_zero_left (w : ℝ) : elasticNetPenalty 0 w = (1 / 2) * w ^ 2 := by
  rw [elasticNetPenalty_def]
  ring

/-- Scalar elastic-net proximal shrinkage operator
$\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)
= S_{\gamma\lambda}(h) / (\hat{q} + \lambda(1 - \gamma))$
minimizing $w \mapsto \frac{\hat{q}}{2} w^2 - h w + \lambda P_\gamma(w)$. -/
@[expose] noncomputable def elasticNetProx (lam gamma qHat h : ℝ) : ℝ :=
  Real.softThreshold (gamma * lam) h / (qHat + lam * (1 - gamma))

/-- Definitional equality for `Real.elasticNetProx`. -/
lemma elasticNetProx_def (lam gamma qHat h : ℝ) :
    elasticNetProx lam gamma qHat h =
      Real.softThreshold (gamma * lam) h / (qHat + lam * (1 - gamma)) := rfl

/-- At regularization level $\lambda = 0$, `Real.elasticNetProx` reduces to $h / \hat{q}$. -/
lemma elasticNetProx_zero_lam (gamma qHat h : ℝ) :
    elasticNetProx 0 gamma qHat h = h / qHat := by
  rw [elasticNetProx_def, mul_zero, softThreshold_zero_left, zero_mul, add_zero]

/-- Deadzone branch of elastic-net proximal shrinkage: whenever $|h| \le \gamma\lambda$,
$\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h) = 0$. -/
theorem elasticNetProx_of_abs_le {lam gamma qHat h : ℝ} (hh : |h| ≤ gamma * lam) :
    elasticNetProx lam gamma qHat h = 0 := by
  rw [elasticNetProx_def, softThreshold_of_abs_le hh, zero_div]

/-- Upper active branch of elastic-net proximal shrinkage: for $0 \le \gamma\lambda \le h$,
$\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)
= (h - \gamma\lambda) / (\hat{q} + \lambda(1 - \gamma))$. -/
theorem elasticNetProx_of_ge {lam gamma qHat h : ℝ}
    (hgl : 0 ≤ gamma * lam) (hh : gamma * lam ≤ h) :
    elasticNetProx lam gamma qHat h = (h - gamma * lam) / (qHat + lam * (1 - gamma)) := by
  rw [elasticNetProx_def, softThreshold_of_ge hgl hh]

/-- Lower active branch of elastic-net proximal shrinkage: for $0 \le \gamma\lambda$ and
$h \le -\gamma\lambda$,
$\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)
= (h + \gamma\lambda) / (\hat{q} + \lambda(1 - \gamma))$. -/
theorem elasticNetProx_of_le_neg {lam gamma qHat h : ℝ}
    (hgl : 0 ≤ gamma * lam) (hh : h ≤ -(gamma * lam)) :
    elasticNetProx lam gamma qHat h = (h + gamma * lam) / (qHat + lam * (1 - gamma)) := by
  rw [elasticNetProx_def, softThreshold_of_le_neg hgl hh]

/-- Scalar elastic-net proximal shrinkage is odd in $h$ for all $\lambda, \gamma, \hat{q}$. -/
@[simp]
theorem elasticNetProx_neg (lam gamma qHat h : ℝ) :
    elasticNetProx lam gamma qHat (-h) = -elasticNetProx lam gamma qHat h := by
  rw [elasticNetProx_def, elasticNetProx_def, softThreshold_neg, neg_div]

/-- Derivative of scalar elastic-net proximal shrinkage with respect to $h$, equal to $0$ on the
deadzone $|h| \le \gamma\lambda$ and $(\hat{q} + \lambda(1 - \gamma))^{-1}$ on the active region
$|h| > \gamma\lambda$. -/
@[expose] noncomputable def elasticNetProxDeriv (lam gamma qHat h : ℝ) : ℝ :=
  if |h| ≤ gamma * lam then 0 else (qHat + lam * (1 - gamma))⁻¹

/-- Definitional equality for `Real.elasticNetProxDeriv`. -/
lemma elasticNetProxDeriv_def (lam gamma qHat h : ℝ) :
    elasticNetProxDeriv lam gamma qHat h =
      if |h| ≤ gamma * lam then 0 else (qHat + lam * (1 - gamma))⁻¹ := rfl

/-- Deadzone value of `Real.elasticNetProxDeriv` when $|h| \le \gamma\lambda$. -/
theorem elasticNetProxDeriv_of_abs_le {lam gamma qHat h : ℝ} (hh : |h| ≤ gamma * lam) :
    elasticNetProxDeriv lam gamma qHat h = 0 := by
  rw [elasticNetProxDeriv_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd hh hnot

/-- Active-region value of `Real.elasticNetProxDeriv` when $\gamma\lambda < |h|$. -/
theorem elasticNetProxDeriv_of_gt_abs {lam gamma qHat h : ℝ} (hh : gamma * lam < |h|) :
    elasticNetProxDeriv lam gamma qHat h = (qHat + lam * (1 - gamma))⁻¹ := by
  rw [elasticNetProxDeriv_def]
  exact ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr hh hle).elim

/-- `Real.elasticNetProxDeriv` is even in $h$. -/
@[simp]
theorem elasticNetProxDeriv_neg (lam gamma qHat h : ℝ) :
    elasticNetProxDeriv lam gamma qHat (-h) = elasticNetProxDeriv lam gamma qHat h := by
  rw [elasticNetProxDeriv_def, elasticNetProxDeriv_def, abs_neg]

/-! ### 2. Derivative bounds, monotonicity, Lipschitz regularity, and differentiability -/

/-- Nonnegativity of `Real.elasticNetProxDeriv` when $0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem elasticNetProxDeriv_nonneg {lam gamma qHat : ℝ}
    (hdenom : 0 < qHat + lam * (1 - gamma)) (h : ℝ) :
    0 ≤ elasticNetProxDeriv lam gamma qHat h := by
  rw [elasticNetProxDeriv_def]
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr hdenom.le

/-- Upper bound `Real.elasticNetProxDeriv lam gamma qHat h ≤ (qHat + lam * (1 - gamma))⁻¹` when
$0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem elasticNetProxDeriv_le {lam gamma qHat : ℝ}
    (hdenom : 0 < qHat + lam * (1 - gamma)) (h : ℝ) :
    elasticNetProxDeriv lam gamma qHat h ≤ (qHat + lam * (1 - gamma))⁻¹ := by
  rw [elasticNetProxDeriv_def]
  split_ifs
  · exact inv_nonneg.mpr hdenom.le
  · exact le_rfl

/-- Monotonicity of scalar elastic-net proximal shrinkage in $h$ whenever
$0 \le \hat{q} + \lambda(1 - \gamma)$. -/
theorem monotone_elasticNetProx {lam gamma qHat : ℝ}
    (hdenom : 0 ≤ qHat + lam * (1 - gamma)) :
    Monotone (elasticNetProx lam gamma qHat) := by
  intro x y hxy
  rw [elasticNetProx_def, elasticNetProx_def]
  exact div_le_div_of_nonneg_right (monotone_softThreshold (gamma * lam) hxy) hdenom

/-- Pointwise Lipschitz bound for `Real.elasticNetProx` when $0 \le \gamma\lambda$ and
$0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem abs_elasticNetProx_sub_elasticNetProx_le {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) (x y : ℝ) :
    |elasticNetProx lam gamma qHat x - elasticNetProx lam gamma qHat y| ≤
      |x - y| / (qHat + lam * (1 - gamma)) := by
  rw [elasticNetProx_def, elasticNetProx_def, ← sub_div, abs_div, abs_of_pos hdenom]
  exact div_le_div_of_nonneg_right
    (abs_softThreshold_sub_softThreshold_le hgl x y) hdenom.le

/-- `Real.elasticNetProx lam gamma qHat` is Lipschitz with constant
$(\hat{q} + \lambda(1 - \gamma))^{-1}$ when $0 \le \gamma\lambda$ and
$0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem lipschitzWith_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) :
    LipschitzWith (NNReal.mk (qHat + lam * (1 - gamma))⁻¹ (inv_nonneg.mpr hdenom.le))
      (elasticNetProx lam gamma qHat) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk, inv_mul_eq_div]
  exact abs_elasticNetProx_sub_elasticNetProx_le hgl hdenom x y

/-- Scalar elastic-net proximal shrinkage is continuous in $h$ for all
$\lambda, \gamma, \hat{q}$. -/
@[continuity, fun_prop]
theorem continuous_elasticNetProx (lam gamma qHat : ℝ) :
    Continuous (elasticNetProx lam gamma qHat) := by
  rw [show elasticNetProx lam gamma qHat = _ from funext (elasticNetProx_def lam gamma qHat)]
  exact (continuous_softThreshold (gamma * lam)).div_const _

/-- Exact differentiability of scalar elastic-net proximal shrinkage away from the kinks
$|h| = \gamma\lambda$ when $0 \le \gamma\lambda$. -/
theorem hasDerivAt_elasticNetProx {lam gamma qHat h : ℝ}
    (hgl : 0 ≤ gamma * lam) (hh : |h| ≠ gamma * lam) :
    HasDerivAt (elasticNetProx lam gamma qHat) (elasticNetProxDeriv lam gamma qHat h) h := by
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · rw [elasticNetProxDeriv_of_abs_le hlt.le]
    have hnhds : {x : ℝ | |x| < gamma * lam} ∈ nhds h :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds hlt
    refine (hasDerivAt_const h (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with x hx
    exact elasticNetProx_of_abs_le hx.le
  · rw [elasticNetProxDeriv_of_gt_abs hgt]
    rcases lt_abs.mp hgt with hpos | hneg
    · have hnhds : {x : ℝ | gamma * lam < x} ∈ nhds h :=
        (isOpen_lt continuous_const continuous_id').mem_nhds hpos
      have hderiv :
          HasDerivAt (fun x : ℝ ↦ (x - gamma * lam) / (qHat + lam * (1 - gamma)))
            (qHat + lam * (1 - gamma))⁻¹ h := by
        simpa only [id_eq, one_div] using
          ((hasDerivAt_id h).sub_const (gamma * lam)).div_const (qHat + lam * (1 - gamma))
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with x hx
      exact elasticNetProx_of_ge hgl hx.le
    · have hlt_neg : h < -(gamma * lam) := by linarith
      have hnhds : {x : ℝ | x < -(gamma * lam)} ∈ nhds h :=
        (isOpen_lt continuous_id' continuous_const).mem_nhds hlt_neg
      have hderiv :
          HasDerivAt (fun x : ℝ ↦ (x + gamma * lam) / (qHat + lam * (1 - gamma)))
            (qHat + lam * (1 - gamma))⁻¹ h := by
        simpa only [id_eq, one_div] using
          ((hasDerivAt_id h).add_const (gamma * lam)).div_const (qHat + lam * (1 - gamma))
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with x hx
      exact elasticNetProx_of_le_neg hgl hx.le

/-! ### 3. Scalar proximal variational optimality -/

/-- Scalar elastic-net proximal objective
$w \mapsto \frac{\hat{q}}{2} w^2 - h w + \lambda P_\gamma(w)$. -/
@[expose] noncomputable def elasticNetProxObj (lam gamma qHat h w : ℝ) : ℝ :=
  (qHat / 2) * w ^ 2 - h * w + lam * elasticNetPenalty gamma w

/-- Definitional equality for `Real.elasticNetProxObj`. -/
lemma elasticNetProxObj_def (lam gamma qHat h w : ℝ) :
    elasticNetProxObj lam gamma qHat h w =
      (qHat / 2) * w ^ 2 - h * w + lam * elasticNetPenalty gamma w := rfl

private lemma max_div_zero_of_pos {u a : ℝ} (ha : 0 < a) :
    max (u / a) 0 = max u 0 / a := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left (div_nonneg hu ha.le), max_eq_left hu]
  · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hu ha.le), max_eq_right hu, zero_div]

private lemma softThreshold_div_of_pos {tau a h : ℝ} (ha : 0 < a) :
    softThreshold (tau / a) (h / a) = softThreshold tau h / a := by
  rw [softThreshold_def, softThreshold_def, ← neg_div, ← sub_div, ← sub_div,
    max_div_zero_of_pos ha, max_div_zero_of_pos ha, sub_div]

private lemma elasticNetProxObj_eq_scaled_softThreshold_obj
    {lam gamma qHat : ℝ} (hdenom : 0 < qHat + lam * (1 - gamma)) (h w : ℝ) :
    elasticNetProxObj lam gamma qHat h w =
      (qHat + lam * (1 - gamma)) *
          ((1 / 2) * (h / (qHat + lam * (1 - gamma)) - w) ^ 2 +
            (gamma * lam / (qHat + lam * (1 - gamma))) * |w|) -
        h ^ 2 / (2 * (qHat + lam * (1 - gamma))) := by
  have hd : qHat + lam * (1 - gamma) ≠ 0 := hdenom.ne'
  rw [elasticNetProxObj_def, elasticNetPenalty_def]
  field_simp [hd]
  ring

/-- Scalar elastic-net proximal strong-convexity gap: for $0 \le \gamma\lambda$,
$0 < \hat{q} + \lambda(1 - \gamma)$, and all $h, w \in \mathbb{R}$,
$\mathrm{Obj}(w^*) + \frac{\hat{q} + \lambda(1 - \gamma)}{2} (w - w^*)^2 \le \mathrm{Obj}(w)$ where
$w^* = \mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)$. -/
theorem proximal_gap_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) (h w : ℝ) :
    elasticNetProxObj lam gamma qHat h (elasticNetProx lam gamma qHat h) +
        ((qHat + lam * (1 - gamma)) / 2) * (w - elasticNetProx lam gamma qHat h) ^ 2 ≤
      elasticNetProxObj lam gamma qHat h w := by
  set a := qHat + lam * (1 - gamma)
  set tau := gamma * lam
  have htau : 0 ≤ tau / a := div_nonneg hgl hdenom.le
  have hwstar :
      elasticNetProx lam gamma qHat h = softThreshold (tau / a) (h / a) := by
    rw [elasticNetProx_def, softThreshold_div_of_pos hdenom]
  have hgap := proximal_gap_softThreshold htau (h / a) w
  rw [← hwstar] at hgap
  have hmul := mul_le_mul_of_nonneg_left hgap hdenom.le
  rw [elasticNetProxObj_eq_scaled_softThreshold_obj hdenom h (elasticNetProx lam gamma qHat h),
    elasticNetProxObj_eq_scaled_softThreshold_obj hdenom h w]
  linarith

/-- Comparison at the scalar elastic-net proximal minimum: for $0 \le \gamma\lambda$ and
$0 < \hat{q} + \lambda(1 - \gamma)$, the objective at $w$ is at most its value at
$\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)$ iff
$w = \mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)$. -/
theorem proximal_le_iff_eq_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) (h w : ℝ) :
    elasticNetProxObj lam gamma qHat h w ≤
        elasticNetProxObj lam gamma qHat h (elasticNetProx lam gamma qHat h) ↔
      w = elasticNetProx lam gamma qHat h := by
  constructor
  · intro hle
    have hgap := proximal_gap_elasticNetProx hgl hdenom h w
    have hquad :
        ((qHat + lam * (1 - gamma)) / 2) * (w - elasticNetProx lam gamma qHat h) ^ 2 ≤ 0 := by
      linarith
    have hsq : (w - elasticNetProx lam gamma qHat h) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hquad (half_pos hdenom)
    have hzero : (w - elasticNetProx lam gamma qHat h) ^ 2 = 0 :=
      le_antisymm hsq (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  · rintro rfl
    exact le_rfl

/-- Unique global optimality of scalar elastic-net proximal shrinkage: for $0 \le \gamma\lambda$
and $0 < \hat{q} + \lambda(1 - \gamma)$, $w$ minimizes `elasticNetProxObj lam gamma qHat h` over
$\mathbb{R}$ iff $w = \mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)$. -/
theorem proximal_le_forall_iff_eq_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) (h w : ℝ) :
    (∀ w' : ℝ,
        elasticNetProxObj lam gamma qHat h w ≤ elasticNetProxObj lam gamma qHat h w') ↔
      w = elasticNetProx lam gamma qHat h := by
  constructor
  · intro hmin
    exact (proximal_le_iff_eq_elasticNetProx hgl hdenom h w).mp
      (hmin (elasticNetProx lam gamma qHat h))
  · rintro rfl w'
    have hgap := proximal_gap_elasticNetProx hgl hdenom h w'
    have hquad :
        0 ≤ ((qHat + lam * (1 - gamma)) / 2) * (w' - elasticNetProx lam gamma qHat h) ^ 2 := by
      positivity
    linarith

/-- `Real.elasticNetProx lam gamma qHat h` is a global minimizer on `Set.univ` of the scalar
elastic-net proximal objective for $0 \le \gamma\lambda$ and
$0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem isMinOn_proximal_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) (h : ℝ) :
    IsMinOn (elasticNetProxObj lam gamma qHat h) Set.univ (elasticNetProx lam gamma qHat h) :=
  isMinOn_univ_iff.mpr
    ((proximal_le_forall_iff_eq_elasticNetProx hgl hdenom h
      (elasticNetProx lam gamma qHat h)).mpr rfl)

/-- Small-regularization limit of scalar elastic-net proximal shrinkage: for $0 < \hat{q}$ and any
$\gamma, h \in \mathbb{R}$, $\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h) \to h / \hat{q}$ as
$\lambda \to 0$. -/
theorem tendsto_elasticNetProx_zero_right {qHat : ℝ} (hq : 0 < qHat) (gamma h : ℝ) :
    Filter.Tendsto (fun lam ↦ elasticNetProx lam gamma qHat h) (nhds 0) (nhds (h / qHat)) := by
  have hnum :
      Filter.Tendsto (fun lam : ℝ ↦ Real.softThreshold (gamma * lam) h) (nhds 0) (nhds h) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.softThreshold t h) := by
      rw [show (fun t : ℝ ↦ Real.softThreshold t h) =
        fun t : ℝ ↦ max (h - t) 0 - max (-h - t) 0 from funext fun t ↦ softThreshold_def t h]
      fun_prop
    have hmul : Filter.Tendsto (fun lam : ℝ ↦ gamma * lam) (nhds 0) (nhds (gamma * 0)) :=
      (continuous_const.mul continuous_id').tendsto 0
    have hlim := (hcont.tendsto 0).comp (by simpa only [mul_zero] using hmul)
    simpa only [Function.comp_def, softThreshold_zero_left] using hlim
  have hden :
      Filter.Tendsto (fun lam : ℝ ↦ qHat + lam * (1 - gamma)) (nhds 0) (nhds qHat) := by
    have hlim :
        Filter.Tendsto (fun lam : ℝ ↦ qHat + lam * (1 - gamma))
          (nhds 0) (nhds (qHat + 0 * (1 - gamma))) :=
      (continuous_const.add (continuous_id'.mul continuous_const)).tendsto 0
    simpa only [zero_mul, add_zero] using hlim
  exact hnum.div hden hq.ne'

end Real

/-! ### 4. Coordinatewise Euclidean elastic-net proximal operator and interpolation limit -/

namespace EuclideanSpace

section Pointwise

variable {J : Type*}

/-- Coordinatewise elastic-net proximal shrinkage operator on `EuclideanSpace ℝ J`, defined by
$(\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h))_j =
\mathrm{prox}_{\lambda, \gamma, \hat{q}}(h_j)$. -/
@[expose] noncomputable def elasticNetProx (lam gamma qHat : ℝ)
    (h : EuclideanSpace ℝ J) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 (fun j ↦ Real.elasticNetProx lam gamma qHat (h j))

/-- Definitional equality for `EuclideanSpace.elasticNetProx`. -/
lemma elasticNetProx_def (lam gamma qHat : ℝ) (h : EuclideanSpace ℝ J) :
    elasticNetProx lam gamma qHat h =
      WithLp.toLp 2 (fun j ↦ Real.elasticNetProx lam gamma qHat (h j)) := rfl

/-- Coordinate evaluation of `EuclideanSpace.elasticNetProx`. -/
@[simp]
lemma elasticNetProx_apply (lam gamma qHat : ℝ) (h : EuclideanSpace ℝ J) (j : J) :
    (elasticNetProx lam gamma qHat h) j = Real.elasticNetProx lam gamma qHat (h j) := rfl

/-- Coordinatewise elastic-net proximal shrinkage is odd in $h$. -/
@[simp]
lemma elasticNetProx_neg (lam gamma qHat : ℝ) (h : EuclideanSpace ℝ J) :
    elasticNetProx lam gamma qHat (-h) = -elasticNetProx lam gamma qHat h := by
  ext j
  exact Real.elasticNetProx_neg lam gamma qHat (h j)

/-- Coordinatewise elastic-net proximal shrinkage is continuous for all
$\lambda, \gamma, \hat{q}$. -/
@[continuity, fun_prop]
theorem continuous_elasticNetProx (lam gamma qHat : ℝ) :
    Continuous (elasticNetProx lam gamma qHat : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
  refine (PiLp.continuous_toLp 2 (fun _ : J ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  exact (Real.continuous_elasticNetProx lam gamma qHat).comp
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ)))

end Pointwise

section FiniteDimensional

variable {J : Type*} [Fintype J]

/-- Euclidean $\ell_2$ Lipschitz bound for coordinatewise elastic-net proximal shrinkage when
$0 \le \gamma\lambda$ and $0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem norm_elasticNetProx_sub_le {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma))
    (u v : EuclideanSpace ℝ J) :
    ‖elasticNetProx lam gamma qHat u - elasticNetProx lam gamma qHat v‖ ≤
      ‖u - v‖ / (qHat + lam * (1 - gamma)) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (div_nonneg (norm_nonneg _) hdenom.le),
    EuclideanSpace.real_norm_sq_eq, div_pow, EuclideanSpace.real_norm_sq_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcoord :
      |elasticNetProx lam gamma qHat u j - elasticNetProx lam gamma qHat v j| ≤
        |u j - v j| / (qHat + lam * (1 - gamma)) := by
    simpa only [elasticNetProx_apply] using
      Real.abs_elasticNetProx_sub_elasticNetProx_le hgl hdenom (u j) (v j)
  have hsq :
      (elasticNetProx lam gamma qHat u j - elasticNetProx lam gamma qHat v j) ^ 2 ≤
        (|u j - v j| / (qHat + lam * (1 - gamma))) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hdenom.le)]
    exact hcoord
  rw [div_pow, sq_abs] at hsq
  simpa only [WithLp.ofLp_sub, Pi.sub_apply] using hsq

/-- Coordinatewise elastic-net proximal shrinkage is Lipschitz on `EuclideanSpace ℝ J` with
constant $(\hat{q} + \lambda(1 - \gamma))^{-1}$ when $0 \le \gamma\lambda$ and
$0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem lipschitzWith_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma)) :
    LipschitzWith (NNReal.mk (qHat + lam * (1 - gamma))⁻¹ (inv_nonneg.mpr hdenom.le))
      (elasticNetProx lam gamma qHat : EuclideanSpace ℝ J → EuclideanSpace ℝ J) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_mk, inv_mul_eq_div]
  exact norm_elasticNetProx_sub_le hgl hdenom u v

private lemma sum_elasticNetProxObj_eq (lam gamma qHat : ℝ) (h w : EuclideanSpace ℝ J) :
    (∑ j : J, Real.elasticNetProxObj lam gamma qHat (h j) (w j)) =
      (qHat / 2) * ‖w‖ ^ 2 - inner ℝ h w +
        lam * ∑ j : J, Real.elasticNetPenalty gamma (w j) := by
  rw [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.elasticNetProxObj_def, RCLike.inner_apply, conj_trivial]
  ring

/-- Multivariate elastic-net proximal strong-convexity gap on `EuclideanSpace ℝ J`: for
$0 \le \gamma\lambda$, $0 < \hat{q} + \lambda(1 - \gamma)$, and all $h, w \in \mathbb{R}^J$,
$F(w^*) + \frac{\hat{q} + \lambda(1 - \gamma)}{2} \|w - w^*\|_2^2 \le F(w)$ where
$w^* = \mathrm{prox}_{\lambda, \gamma, \hat{q}}(h)$ and
$F(u) = \frac{\hat{q}}{2}\|u\|_2^2 - \langle h, u \rangle + \lambda \sum_j P_\gamma(u_j)$. -/
theorem proximal_gap_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma))
    (h w : EuclideanSpace ℝ J) :
    ((qHat / 2) * ‖elasticNetProx lam gamma qHat h‖ ^ 2 -
        inner ℝ h (elasticNetProx lam gamma qHat h) +
        lam * ∑ j : J, Real.elasticNetPenalty gamma ((elasticNetProx lam gamma qHat h) j)) +
      ((qHat + lam * (1 - gamma)) / 2) * ‖w - elasticNetProx lam gamma qHat h‖ ^ 2 ≤
    (qHat / 2) * ‖w‖ ^ 2 - inner ℝ h w + lam * ∑ j : J, Real.elasticNetPenalty gamma (w j) := by
  rw [← sum_elasticNetProxObj_eq, ← sum_elasticNetProxObj_eq, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [WithLp.ofLp_sub, Pi.sub_apply, elasticNetProx_apply] using
    Real.proximal_gap_elasticNetProx hgl hdenom (h j) (w j)

/-- `EuclideanSpace.elasticNetProx lam gamma qHat h` is a global minimizer on `Set.univ` of the
multivariate elastic-net proximal objective for $0 \le \gamma\lambda$ and
$0 < \hat{q} + \lambda(1 - \gamma)$. -/
theorem isMinOn_proximal_elasticNetProx {lam gamma qHat : ℝ}
    (hgl : 0 ≤ gamma * lam) (hdenom : 0 < qHat + lam * (1 - gamma))
    (h : EuclideanSpace ℝ J) :
    IsMinOn
      (fun w : EuclideanSpace ℝ J ↦
        (qHat / 2) * ‖w‖ ^ 2 - inner ℝ h w + lam * ∑ j : J, Real.elasticNetPenalty gamma (w j))
      Set.univ (elasticNetProx lam gamma qHat h) := by
  rw [isMinOn_univ_iff]
  intro w
  have hgap := proximal_gap_elasticNetProx hgl hdenom h w
  have hquad :
      0 ≤ ((qHat + lam * (1 - gamma)) / 2) * ‖w - elasticNetProx lam gamma qHat h‖ ^ 2 := by
    positivity
  linarith

end FiniteDimensional

section InterpolationLimit

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma weighted_residual_eq_zero_of_interpolates
    {c : ι → ℝ} {y : ι → ℝ} {x : ι → EuclideanSpace ℝ κ} {wInt : EuclideanSpace ℝ κ}
    (hc : ∀ μ : ι, 0 ≤ c μ) (hint : ∀ μ : ι, 0 < c μ → y μ = inner ℝ (x μ) wInt) :
    (∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) wInt) ^ 2) = 0 := by
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rcases eq_or_lt_of_le (hc μ) with hc0 | hcpos
  · rw [← hc0, zero_div, zero_mul]
  · rw [hint μ hcpos, sub_self, sq, mul_zero, mul_zero]

private lemma weighted_residual_nonneg
    {c : ι → ℝ} (hc : ∀ μ : ι, 0 ≤ c μ) (y : ι → ℝ)
    (x : ι → EuclideanSpace ℝ κ) (w : EuclideanSpace ℝ κ) :
    0 ≤ ∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) w) ^ 2 := by
  refine Finset.sum_nonneg fun μ _ ↦ ?_
  have hcμ := hc μ
  positivity

/-- Constrained minimum elastic-net penalty bound for penalized empirical risk minimizers: if
$w_{\mathrm{int}}$ interpolates every positively weighted observation ($c_\mu > 0 \implies y_\mu =
\langle x_\mu, w_{\mathrm{int}} \rangle$) and $w_\lambda$ globally minimizes the
$\lambda$-regularized objective ($\lambda > 0$), then
$\sum_j P_\gamma(w_{\lambda, j}) \le \sum_j P_\gamma(w_{\mathrm{int}, j})$. -/
theorem elasticNetPenalized_penalty_le
    {c : ι → ℝ} (hc : ∀ μ : ι, 0 ≤ c μ) (y : ι → ℝ) (x : ι → EuclideanSpace ℝ κ)
    (gamma : ℝ) {lam : ℝ} (hlam : 0 < lam) {wInt wLam : EuclideanSpace ℝ κ}
    (hint : ∀ μ : ι, 0 < c μ → y μ = inner ℝ (x μ) wInt)
    (hmin : IsMinOn
      (fun w : EuclideanSpace ℝ κ ↦
        (∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) w) ^ 2) +
          lam * ∑ j : κ, Real.elasticNetPenalty gamma (w j))
      Set.univ wLam) :
    (∑ j : κ, Real.elasticNetPenalty gamma (wLam j)) ≤
      ∑ j : κ, Real.elasticNetPenalty gamma (wInt j) := by
  have hle := isMinOn_univ_iff.mp hmin wInt
  rw [weighted_residual_eq_zero_of_interpolates hc hint, zero_add] at hle
  have hres : 0 ≤ ∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) wLam) ^ 2 :=
    weighted_residual_nonneg hc y x wLam
  have hmul :
      lam * (∑ j : κ, Real.elasticNetPenalty gamma (wLam j)) ≤
        lam * ∑ j : κ, Real.elasticNetPenalty gamma (wInt j) := by
    linarith
  exact le_of_mul_le_mul_left hmul hlam

/-- Residual decay bound for elastic-net penalized empirical risk minimizers in the presence of an
interpolating parameter: for $\gamma \in [0, 1]$ and $\lambda > 0$, the weighted training residual
satisfies
$\sum_\mu \frac{c_\mu}{2}(y_\mu - \langle x_\mu, w_\lambda \rangle)^2 \le \lambda \sum_j
P_\gamma(w_{\mathrm{int}, j})$. -/
theorem elasticNetPenalized_residual_le
    {c : ι → ℝ} (hc : ∀ μ : ι, 0 ≤ c μ) (y : ι → ℝ) (x : ι → EuclideanSpace ℝ κ)
    {gamma : ℝ} (hgamma0 : 0 ≤ gamma) (hgamma1 : gamma ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) {wInt wLam : EuclideanSpace ℝ κ}
    (hint : ∀ μ : ι, 0 < c μ → y μ = inner ℝ (x μ) wInt)
    (hmin : IsMinOn
      (fun w : EuclideanSpace ℝ κ ↦
        (∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) w) ^ 2) +
          lam * ∑ j : κ, Real.elasticNetPenalty gamma (w j))
      Set.univ wLam) :
    (∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) wLam) ^ 2) ≤
      lam * ∑ j : κ, Real.elasticNetPenalty gamma (wInt j) := by
  have hle := isMinOn_univ_iff.mp hmin wInt
  rw [weighted_residual_eq_zero_of_interpolates hc hint, zero_add] at hle
  have hpen : 0 ≤ ∑ j : κ, Real.elasticNetPenalty gamma (wLam j) :=
    Finset.sum_nonneg fun j _ ↦ Real.elasticNetPenalty_nonneg hgamma0 hgamma1 (wLam j)
  have hlam_pen : 0 ≤ lam * ∑ j : κ, Real.elasticNetPenalty gamma (wLam j) :=
    mul_nonneg hlam.le hpen
  linarith

/-- Vanishing-regularization residual convergence ($\lambda \to 0^+$): along any family
$\lambda \mapsto w_\lambda$ of global minimizers for $\lambda > 0$, the weighted training residual
converges to $0$ as $\lambda \to 0^+$. -/
theorem tendsto_elasticNetPenalized_residual_zero_right
    {c : ι → ℝ} (hc : ∀ μ : ι, 0 ≤ c μ) (y : ι → ℝ) (x : ι → EuclideanSpace ℝ κ)
    {gamma : ℝ} (hgamma0 : 0 ≤ gamma) (hgamma1 : gamma ≤ 1)
    {wInt : EuclideanSpace ℝ κ} (wLam : ℝ → EuclideanSpace ℝ κ)
    (hint : ∀ μ : ι, 0 < c μ → y μ = inner ℝ (x μ) wInt)
    (hmin : ∀ lam : ℝ, 0 < lam → IsMinOn
      (fun w : EuclideanSpace ℝ κ ↦
        (∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) w) ^ 2) +
          lam * ∑ j : κ, Real.elasticNetPenalty gamma (w j))
      Set.univ (wLam lam)) :
    Filter.Tendsto
      (fun lam : ℝ ↦ ∑ μ : ι, (c μ / 2) * (y μ - inner ℝ (x μ) (wLam lam)) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont_upper :
      Filter.Tendsto (fun lam : ℝ ↦ lam * ∑ j : κ, Real.elasticNetPenalty gamma (wInt j))
        (nhds 0) (nhds (0 * ∑ j : κ, Real.elasticNetPenalty gamma (wInt j))) :=
    (continuous_id'.mul continuous_const).tendsto 0
  have hupper :
      Filter.Tendsto (fun lam : ℝ ↦ lam * ∑ j : κ, Real.elasticNetPenalty gamma (wInt j))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [zero_mul] using hcont_upper.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact Filter.Eventually.of_forall fun lam ↦ weighted_residual_nonneg hc y x (wLam lam)
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact elasticNetPenalized_residual_le hc y x hgamma0 hgamma1 hlam hint (hmin lam hlam)

end InterpolationLimit

end EuclideanSpace
