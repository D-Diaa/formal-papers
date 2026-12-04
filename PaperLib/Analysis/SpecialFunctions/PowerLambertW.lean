module

public import PaperLib.Analysis.SpecialFunctions.LambertLower

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generalized Power-Lambert $W_\alpha$ Functions

This module develops the real-analytic theory of the generalized power-Lambert functions for
exponent $\alpha > 0$, inverting the decaying profile $w \mapsto w e^{-w^\alpha}$ and the rising
profile $w \mapsto w e^{w^\alpha}$ on $[0, \infty)$ by exact algebraic reduction to `Real.lambertW`
($W_0$) and `Real.lambertWLower` ($W_{-1}$) via
$$(-\alpha)(w e^{-w^\alpha})^\alpha = (-\alpha w^\alpha) e^{-\alpha w^\alpha}, \qquad
  \alpha (w e^{w^\alpha})^\alpha = (\alpha w^\alpha) e^{\alpha w^\alpha}.$$

## Main declarations

* `Real.powerLambertWMax`, `Real.exp_neg_one_le_powerLambertWMax`,
  `Real.exp_neg_one_lt_powerLambertWMax`, `Real.mul_exp_neg_rpow_le_powerLambertWMax`,
  `Real.strictMonoOn_mul_exp_neg_rpow`, `Real.strictAntiOn_mul_exp_neg_rpow`: envelope maximum
  $M_\alpha = (\alpha e)^{-1/\alpha}$, sharp lower bound $e^{-1} \le M_\alpha$, global maximization
  at $\alpha^{-1/\alpha}$, and monotonicity/antitonicity regimes.
* `Real.powerLambertW`, `Real.powerLambertW_mul_exp_neg_rpow`,
  `Real.powerLambertW_mul_exp_neg_rpow_self`, `Real.powerLambertW_eq_iff`,
  `Real.powerLambertW_strictMonoOn`, `Real.continuousOn_powerLambertW`,
  `Real.hasStrictDerivAt_powerLambertW`, `Real.deriv_powerLambertW`: principal decaying branch
  $W_\alpha : [0, M_\alpha] \to [0, \alpha^{-1/\alpha}]$.
* `Real.powerLambertWUpper`, `Real.powerLambertWUpper_mul_exp_neg_rpow`,
  `Real.powerLambertWUpper_mul_exp_neg_rpow_self`, `Real.powerLambertWUpper_eq_iff`,
  `Real.powerLambertWUpper_strictAntiOn`, `Real.continuousOn_powerLambertWUpper`,
  `Real.tendsto_powerLambertWUpper_nhdsGT_zero`, `Real.hasStrictDerivAt_powerLambertWUpper`: upper
  decaying branch $W_{\alpha,-1} : (0, M_\alpha] \to [\alpha^{-1/\alpha}, \infty)$.
* `Real.mul_exp_neg_rpow_eq_iff`, `Real.not_exists_nonneg_mul_exp_neg_rpow_eq_of_gt`,
  `Real.exists_nonneg_mul_exp_neg_rpow_eq_iff`, `Real.exists_pos_mul_exp_neg_rpow_eq_iff`,
  `Real.powerLambertW_exp_neg_one`, `Real.powerLambertWUpper_exp_neg_one`,
  `Real.powerLambertW_exp_neg_one_lt_upper`, `Real.mul_exp_neg_rpow_eq_exp_neg_one_iff`,
  `Real.powerLambertWUpper_two_exp_neg_one`, `Real.powerLambertW_two_exp_neg_one_lt_upper`,
  `Real.mul_exp_neg_rpow_two_eq_exp_neg_one_iff`: complete nonnegative root classification and
  two-root separation at $z = e^{-1}$ for $\alpha > 1$ (with the $\alpha = 2$ corollaries).
* `Real.powerLambertWRising`, `Real.powerLambertWRising_mul_exp_rpow`,
  `Real.powerLambertWRising_mul_exp_rpow_self`, `Real.powerLambertWRising_eq_iff`,
  `Real.powerLambertWRising_strictMonoOn`, `Real.continuousOn_powerLambertWRising`,
  `Real.tendsto_powerLambertWRising_atTop`, `Real.hasStrictDerivAt_powerLambertWRising`: rising
  branch $W_{\alpha,+} : [0, \infty) \to [0, \infty)$ solving $w e^{w^\alpha} = z$.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Real

/-! ### Private algebraic and analytic helpers -/

private lemma exp_rpow_eq (x α : ℝ) : (exp x) ^ α = exp (x * α) := by
  rw [rpow_def_of_pos (exp_pos x), log_exp]

private lemma rpow_one_div_cancel {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : (x ^ α) ^ (1 / α) = x := by
  rw [← rpow_mul hx, mul_one_div_cancel hα.ne', rpow_one]

private lemma one_div_rpow_cancel {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : (x ^ (1 / α)) ^ α = x := by
  rw [← rpow_mul hx, one_div_mul_cancel hα.ne', rpow_one]

private lemma crit_rpow {α : ℝ} (hα : 0 < α) : (α ^ (-(1 / α))) ^ α = α⁻¹ := by
  rw [← rpow_mul hα.le, neg_mul, one_div_mul_cancel hα.ne', rpow_neg_one]

private lemma inv_rpow_one_div {α : ℝ} (hα : 0 < α) : (1 / α) ^ (1 / α) = α ^ (-(1 / α)) := by
  rw [one_div α, ← rpow_neg_one, ← rpow_mul hα.le, neg_one_mul]

private lemma mul_exp_neg_rpow_pow {α w : ℝ} (hw : 0 ≤ w) :
    (w * exp (-(w ^ α))) ^ α = w ^ α * exp (-α * w ^ α) := by
  rw [mul_rpow hw (exp_nonneg _), exp_rpow_eq]; congr 2; ring

private lemma mul_exp_rpow_pow {α w : ℝ} (hw : 0 ≤ w) :
    (w * exp (w ^ α)) ^ α = w ^ α * exp (α * w ^ α) := by
  rw [mul_rpow hw (exp_nonneg _), exp_rpow_eq]; congr 2; ring

private lemma eq_of_rpow_eq {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ α = y ^ α) : x = y := by
  rw [← rpow_one_div_cancel hα hx, h, rpow_one_div_cancel hα hy]

private lemma le_of_rpow_le {α x y : ℝ} (hα : 0 < α) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ^ α ≤ y ^ α) : x ≤ y := by
  rw [← rpow_one_div_cancel hα hx, ← rpow_one_div_cancel hα hy]
  exact rpow_le_rpow (rpow_nonneg hx α) h (one_div_nonneg.mpr hα.le)

private lemma lt_of_rpow_lt {α x y : ℝ} (hα : 0 < α) (hy : 0 ≤ y) (h : x ^ α < y ^ α) : x < y := by
  by_contra hge; push Not at hge; linarith [rpow_le_rpow hy hge hα.le]

private lemma strictMonoOn_mul_exp_Ici :
    StrictMonoOn (fun u : ℝ ↦ u * exp u) (Ici (-1)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (-1))
    (continuous_id.mul continuous_exp).continuousOn fun u hu ↦ ?_
  rw [interior_Ici] at hu
  have hd : HasDerivAt (fun t : ℝ ↦ t * exp t) ((u + 1) * exp u) u :=
    ((hasDerivAt_id u).mul (hasDerivAt_exp u)).congr_deriv (by dsimp; ring)
  rw [hd.deriv]
  exact mul_pos (by linarith [mem_Ioi.mp hu]) (exp_pos u)

private lemma strictAntiOn_mul_exp_Iic :
    StrictAntiOn (fun u : ℝ ↦ u * exp u) (Iic (-1)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic (-1))
    (continuous_id.mul continuous_exp).continuousOn fun u hu ↦ ?_
  rw [interior_Iic] at hu
  have hd : HasDerivAt (fun t : ℝ ↦ t * exp t) ((u + 1) * exp u) u :=
    ((hasDerivAt_id u).mul (hasDerivAt_exp u)).congr_deriv (by dsimp; ring)
  rw [hd.deriv]
  exact mul_neg_of_neg_of_pos (by linarith [mem_Iio.mp hu]) (exp_pos u)

private lemma mul_rpow_sub_one {w : ℝ} (hw : 0 < w) (α : ℝ) : w * w ^ (α - 1) = w ^ α := by
  calc w * w ^ (α - 1) = w ^ (1 : ℝ) * w ^ (α - 1) := by rw [rpow_one]
    _ = w ^ (1 + (α - 1)) := (rpow_add hw 1 (α - 1)).symm
    _ = w ^ α := by ring_nf

private lemma hasStrictDerivAt_mul_exp_neg_rpow {w : ℝ} (hw : 0 < w) (α : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp (-(t ^ α)))
      ((1 - α * w ^ α) * exp (-(w ^ α))) w := by
  have hexp : HasStrictDerivAt (fun t : ℝ ↦ exp (-(t ^ α)))
      (exp (-(w ^ α)) * -(α * w ^ (α - 1))) w :=
    (hasStrictDerivAt_rpow_const_of_ne hw.ne' α).neg.exp
  have hprod : HasStrictDerivAt (fun t : ℝ ↦ t * exp (-(t ^ α)))
      (1 * exp (-(w ^ α)) + w * (exp (-(w ^ α)) * -(α * w ^ (α - 1)))) w :=
    (hasStrictDerivAt_id w).mul hexp
  refine hprod.congr_deriv ?_
  calc 1 * exp (-(w ^ α)) + w * (exp (-(w ^ α)) * -(α * w ^ (α - 1)))
      = exp (-(w ^ α)) - α * (w * w ^ (α - 1)) * exp (-(w ^ α)) := by ring
    _ = (1 - α * w ^ α) * exp (-(w ^ α)) := by rw [mul_rpow_sub_one hw]; ring

private lemma hasStrictDerivAt_mul_exp_rpow {w : ℝ} (hw : 0 < w) (α : ℝ) :
    HasStrictDerivAt (fun t : ℝ ↦ t * exp (t ^ α))
      ((1 + α * w ^ α) * exp (w ^ α)) w := by
  have hexp : HasStrictDerivAt (fun t : ℝ ↦ exp (t ^ α))
      (exp (w ^ α) * (α * w ^ (α - 1))) w :=
    (hasStrictDerivAt_rpow_const_of_ne hw.ne' α).exp
  have hprod : HasStrictDerivAt (fun t : ℝ ↦ t * exp (t ^ α))
      (1 * exp (w ^ α) + w * (exp (w ^ α) * (α * w ^ (α - 1)))) w :=
    (hasStrictDerivAt_id w).mul hexp
  refine hprod.congr_deriv ?_
  calc 1 * exp (w ^ α) + w * (exp (w ^ α) * (α * w ^ (α - 1)))
      = exp (w ^ α) + α * (w * w ^ (α - 1)) * exp (w ^ α) := by ring
    _ = (1 + α * w ^ α) * exp (w ^ α) := by rw [mul_rpow_sub_one hw]; ring

/-! ### Section 1: Envelope maximum and critical point of `w ↦ w * exp (-(w ^ α))` -/

/-- The envelope maximum $M_\alpha = (\alpha e)^{-1/\alpha}$ of $w \mapsto w e^{-w^\alpha}$ on
$[0, \infty)$ for $\alpha > 0$. -/
def powerLambertWMax (α : ℝ) : ℝ := (α * exp 1) ^ (-(1 / α))

/-- Definitional unfolding of `Real.powerLambertWMax`. -/
theorem powerLambertWMax_def (α : ℝ) : powerLambertWMax α = (α * exp 1) ^ (-(1 / α)) := by rfl

/-- For every $\alpha > 0$, the envelope maximum $(\alpha e)^{-1/\alpha}$ is strictly positive. -/
theorem powerLambertWMax_pos {α : ℝ} (hα : 0 < α) : 0 < powerLambertWMax α :=
  rpow_pos_of_pos (mul_pos hα (exp_pos 1)) _

/-- At $\alpha = 1$, the envelope maximum reduces to $e^{-1}$. -/
@[simp, grind =]
theorem powerLambertWMax_one : powerLambertWMax 1 = exp (-1) := by
  rw [powerLambertWMax_def, one_mul, div_one, rpow_neg_one, exp_neg]

/-- Raising `powerLambertWMax α` to the power $\alpha > 0$ yields $(\alpha e)^{-1}$. -/
theorem powerLambertWMax_rpow {α : ℝ} (hα : 0 < α) :
    (powerLambertWMax α) ^ α = (α * exp 1)⁻¹ := by
  rw [powerLambertWMax_def, ← rpow_mul (mul_pos hα (exp_pos 1)).le, neg_mul,
    one_div_mul_cancel hα.ne', rpow_neg_one]

/-- Scaling identity at the envelope maximum: $-\alpha M_\alpha^\alpha = -e^{-1}$ for
$\alpha > 0$. -/
theorem neg_mul_powerLambertWMax_rpow {α : ℝ} (hα : 0 < α) :
    -α * (powerLambertWMax α) ^ α = -exp (-1) := by
  rw [powerLambertWMax_rpow hα, mul_inv, exp_neg]; field_simp [hα.ne']

/-- Universal sharp lower bound: $e^{-1} \le (\alpha e)^{-1/\alpha}$ for every $\alpha > 0$. -/
theorem exp_neg_one_le_powerLambertWMax {α : ℝ} (hα : 0 < α) :
    exp (-1) ≤ powerLambertWMax α := by
  rw [powerLambertWMax_def, rpow_def_of_pos (mul_pos hα (exp_pos 1)),
    log_mul hα.ne' (exp_pos 1).ne', log_exp, exp_le_exp]
  have hdiv : (log α + 1) / α ≤ 1 := (div_le_one hα).mpr (by linarith [log_le_sub_one_of_pos hα])
  have hrew : (log α + 1) * -(1 / α) = -((log α + 1) / α) := by ring
  linarith

/-- Strict universal lower bound: $e^{-1} < (\alpha e)^{-1/\alpha}$ for every $\alpha > 0$ with
$\alpha \ne 1$. -/
theorem exp_neg_one_lt_powerLambertWMax {α : ℝ} (hα : 0 < α) (hne : α ≠ 1) :
    exp (-1) < powerLambertWMax α := by
  rw [powerLambertWMax_def, rpow_def_of_pos (mul_pos hα (exp_pos 1)),
    log_mul hα.ne' (exp_pos 1).ne', log_exp, exp_lt_exp]
  have hdiv : (log α + 1) / α < 1 :=
    (div_lt_one hα).mpr (by linarith [log_lt_sub_one_of_pos hα hne])
  have hrew : (log α + 1) * -(1 / α) = -((log α + 1) / α) := by ring
  linarith

/-- For $\alpha > 0$, $(\alpha e)^{-1/\alpha} = e^{-1}$ if and only if $\alpha = 1$. -/
theorem powerLambertWMax_eq_exp_neg_one_iff {α : ℝ} (hα : 0 < α) :
    powerLambertWMax α = exp (-1) ↔ α = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (exp_neg_one_lt_powerLambertWMax hα hne).ne' h,
    fun h ↦ h ▸ powerLambertWMax_one⟩

/-- Attainment of the envelope maximum at the critical point $w = \alpha^{-1/\alpha}$: for every
$\alpha > 0$, $\alpha^{-1/\alpha} e^{-(\alpha^{-1/\alpha})^\alpha} = (\alpha e)^{-1/\alpha}$. -/
theorem rpow_neg_one_div_mul_exp_neg_rpow {α : ℝ} (hα : 0 < α) :
    α ^ (-(1 / α)) * exp (-((α ^ (-(1 / α))) ^ α)) = powerLambertWMax α := by
  have heq : exp (-α⁻¹) = (exp 1) ^ (-(1 / α)) := by rw [exp_rpow_eq, one_mul, one_div]
  rw [crit_rpow hα, heq, powerLambertWMax_def, mul_rpow hα.le (exp_pos 1).le]

/-- Global envelope bound on $[0, \infty)$: for every $\alpha > 0$ and $w \ge 0$,
$w e^{-w^\alpha} \le (\alpha e)^{-1/\alpha}$. -/
theorem mul_exp_neg_rpow_le_powerLambertWMax {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    w * exp (-(w ^ α)) ≤ powerLambertWMax α := by
  set t : ℝ := α * w ^ α
  have ht_le : t * exp (-t) ≤ exp (-1) := by
    have h1 : t ≤ exp (t - 1) := by linarith [add_one_le_exp (t - 1)]
    refine (mul_le_mul_of_nonneg_right h1 (exp_nonneg _)).trans_eq ?_
    rw [← exp_add]; ring_nf
  refine le_of_rpow_le hα (mul_nonneg hw (exp_nonneg _)) (powerLambertWMax_pos hα).le ?_
  rw [mul_exp_neg_rpow_pow hw, powerLambertWMax_rpow hα]
  have hrew : w ^ α * exp (-α * w ^ α) = (t * exp (-t)) / α := by simp only [t]; field_simp [hα.ne']
  have hrhs : (α * exp 1)⁻¹ = exp (-1) / α := by rw [mul_inv, exp_neg]; ring
  rw [hrew, hrhs]
  exact div_le_div_of_nonneg_right ht_le hα.le

/-- The profile $w \mapsto w e^{-w^\alpha}$ is strictly increasing on $[0, \alpha^{-1/\alpha}]$
for every $\alpha > 0$. -/
theorem strictMonoOn_mul_exp_neg_rpow {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun w : ℝ ↦ w * exp (-(w ^ α))) (Icc 0 (α ^ (-(1 / α)))) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hw₁_pow_lt : w₁ ^ α < w₂ ^ α := strictMonoOn_rpow_Ici_of_exponent_pos hα hw₁.1 hw₂.1 hlt
  have hw₂_pow_le : w₂ ^ α ≤ α⁻¹ := (rpow_le_rpow hw₂.1 hw₂.2 hα.le).trans_eq (crit_rpow hα)
  have hu₂ : -1 ≤ -α * w₂ ^ α := by
    linarith [(mul_le_mul_of_nonneg_left hw₂_pow_le hα.le).trans_eq (mul_inv_cancel₀ hα.ne')]
  have hu_lt : -α * w₂ ^ α < -α * w₁ ^ α := by nlinarith
  have hf_lt := strictMonoOn_mul_exp_Ici hu₂ (hu₂.trans hu_lt.le) hu_lt
  refine lt_of_rpow_lt hα (mul_nonneg hw₂.1 (exp_nonneg _)) ?_
  rw [mul_exp_neg_rpow_pow hw₁.1, mul_exp_neg_rpow_pow hw₂.1]
  have hmul : -α * (w₂ ^ α * exp (-α * w₂ ^ α)) < -α * (w₁ ^ α * exp (-α * w₁ ^ α)) := by
    simpa [mul_assoc] using hf_lt
  nlinarith

/-- The profile $w \mapsto w e^{-w^\alpha}$ is strictly decreasing on $[\alpha^{-1/\alpha}, \infty)$
for every $\alpha > 0$. -/
theorem strictAntiOn_mul_exp_neg_rpow {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun w : ℝ ↦ w * exp (-(w ^ α))) (Ici (α ^ (-(1 / α)))) := by
  intro w₁ hw₁ w₂ hw₂ hlt
  have hc_pos : 0 < α ^ (-(1 / α)) := rpow_pos_of_pos hα _
  have hw₁0 : 0 ≤ w₁ := hc_pos.le.trans hw₁
  have hw₂0 : 0 ≤ w₂ := hw₁0.trans hlt.le
  have hw₁_pow_lt : w₁ ^ α < w₂ ^ α := strictMonoOn_rpow_Ici_of_exponent_pos hα hw₁0 hw₂0 hlt
  have hw₁_pow_ge : α⁻¹ ≤ w₁ ^ α :=
    (crit_rpow hα).symm.trans_le (rpow_le_rpow hc_pos.le hw₁ hα.le)
  have hu₁ : -α * w₁ ^ α ≤ -1 := by
    linarith [(mul_inv_cancel₀ hα.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hw₁_pow_ge hα.le)]
  have hu_lt : -α * w₂ ^ α < -α * w₁ ^ α := by nlinarith
  have hf_lt := strictAntiOn_mul_exp_Iic (hu_lt.le.trans hu₁) hu₁ hu_lt
  refine lt_of_rpow_lt hα (mul_nonneg hw₁0 (exp_nonneg _)) ?_
  rw [mul_exp_neg_rpow_pow hw₁0, mul_exp_neg_rpow_pow hw₂0]
  have hmul : -α * (w₁ ^ α * exp (-α * w₁ ^ α)) < -α * (w₂ ^ α * exp (-α * w₂ ^ α)) := by
    simpa [mul_assoc] using hf_lt
  nlinarith

/-- Strict global envelope bound away from the critical point: for $\alpha > 0$, $w \ge 0$, and
$w \ne \alpha^{-1/\alpha}$, $w e^{-w^\alpha} < (\alpha e)^{-1/\alpha}$. -/
theorem mul_exp_neg_rpow_lt_powerLambertWMax {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hne : w ≠ α ^ (-(1 / α))) : w * exp (-(w ^ α)) < powerLambertWMax α := by
  rw [← rpow_neg_one_div_mul_exp_neg_rpow hα]
  rcases hne.lt_or_gt with hlt | hgt
  · exact strictMonoOn_mul_exp_neg_rpow hα ⟨hw, hlt.le⟩ ⟨(rpow_pos_of_pos hα _).le, le_rfl⟩ hlt
  · exact strictAntiOn_mul_exp_neg_rpow hα le_rfl hgt.le hgt

/-- Equality characterization for the envelope maximum on $[0, \infty)$: for $\alpha > 0$ and
$w \ge 0$, $w e^{-w^\alpha} = (\alpha e)^{-1/\alpha}$ if and only if $w = \alpha^{-1/\alpha}$. -/
theorem mul_exp_neg_rpow_eq_powerLambertWMax_iff {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    w * exp (-(w ^ α)) = powerLambertWMax α ↔ w = α ^ (-(1 / α)) :=
  ⟨fun h ↦ by_contra fun hne ↦ (mul_exp_neg_rpow_lt_powerLambertWMax hα hw hne).ne h,
    fun h ↦ h ▸ rpow_neg_one_div_mul_exp_neg_rpow hα⟩

/-! ### Section 2: Principal decaying branch `powerLambertW` (`W_α`) -/

/-- The principal decaying branch $W_\alpha : [0, (\alpha e)^{-1/\alpha}] \to
[0, \alpha^{-1/\alpha}]$ inverting $w \mapsto w e^{-w^\alpha}$ on $[0, \alpha^{-1/\alpha}]$,
defined for $z > 0$ by $W_\alpha(z) = (-W_0(-\alpha z^\alpha) / \alpha)^{1/\alpha}$ and extended
by $0$ on $(-\infty, 0]$. -/
def powerLambertW (α z : ℝ) : ℝ :=
  if 0 < z then (-lambertW (-α * z ^ α) / α) ^ (1 / α) else 0

/-- Definitional unfolding of `Real.powerLambertW`. -/
theorem powerLambertW_def (α z : ℝ) :
    powerLambertW α z = if 0 < z then (-lambertW (-α * z ^ α) / α) ^ (1 / α) else 0 := by
  rfl

/-- At $z = 0$, the principal decaying branch vanishes: $W_\alpha(0) = 0$. -/
@[simp, grind =]
theorem powerLambertW_zero (α : ℝ) : powerLambertW α 0 = 0 := by simp [powerLambertW]

/-- On $(-\infty, 0]$, `powerLambertW α z = 0`. -/
theorem powerLambertW_of_nonpos {α z : ℝ} (hz : z ≤ 0) : powerLambertW α z = 0 := by
  simp [powerLambertW, not_lt.mpr hz]

/-- Uniform representation of `powerLambertW` on $[0, \infty)$ for $\alpha > 0$:
$W_\alpha(z) = (-W_0(-\alpha z^\alpha) / \alpha)^{1/\alpha}$. -/
theorem powerLambertW_eq_rpow_lambertW {α z : ℝ} (hα : 0 < α) (hz : 0 ≤ z) :
    powerLambertW α z = (-lambertW (-α * z ^ α) / α) ^ (1 / α) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [powerLambertW_zero, zero_rpow hα.ne', mul_zero, lambertW_zero, neg_zero, zero_div,
      zero_rpow (one_div_ne_zero hα.ne')]
  · simp [powerLambertW, hz_pos]

private lemma neg_mul_rpow_mem_Icc {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Icc 0 (powerLambertWMax α)) : -α * z ^ α ∈ Icc (-exp (-1)) 0 := by
  refine ⟨?_, by have := rpow_nonneg hz.1 α; nlinarith⟩
  rw [← neg_mul_powerLambertWMax_rpow hα]
  have hle : z ^ α ≤ (powerLambertWMax α) ^ α := rpow_le_rpow hz.1 hz.2 hα.le; nlinarith

private lemma neg_lambertW_div_nonneg {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Icc 0 (powerLambertWMax α)) : 0 ≤ -lambertW (-α * z ^ α) / α := by
  have hx := neg_mul_rpow_mem_Icc hα hz
  have hW_le : lambertW (-α * z ^ α) ≤ 0 := by
    rw [← lambertW_zero]; exact lambertW_monoOn hx.1 (neg_lt_zero.mpr (exp_pos (-1))).le hx.2
  exact div_nonneg (neg_nonneg.mpr hW_le) hα.le

/-- Power identity $W_\alpha(z)^\alpha = -W_0(-\alpha z^\alpha) / \alpha$ on
$[0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertW_rpow {α z : ℝ} (hα : 0 < α) (hz : z ∈ Icc 0 (powerLambertWMax α)) :
    (powerLambertW α z) ^ α = -lambertW (-α * z ^ α) / α := by
  rw [powerLambertW_eq_rpow_lambertW hα hz.1]
  exact one_div_rpow_cancel hα (neg_lambertW_div_nonneg hα hz)

/-- Nonnegativity of `powerLambertW α z` for $\alpha > 0$ and $z \le (\alpha e)^{-1/\alpha}$. -/
theorem powerLambertW_nonneg {α z : ℝ} (hα : 0 < α) (hz : z ≤ powerLambertWMax α) :
    0 ≤ powerLambertW α z := by
  rcases le_or_gt z 0 with hz0 | hz0
  · rw [powerLambertW_of_nonpos hz0]
  · rw [powerLambertW_eq_rpow_lambertW hα hz0.le]
    exact rpow_nonneg (neg_lambertW_div_nonneg hα ⟨hz0.le, hz⟩) _

/-- Strict positivity of `powerLambertW α z` on $(0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertW_pos {α z : ℝ} (hα : 0 < α) (hz : z ∈ Ioc 0 (powerLambertWMax α)) :
    0 < powerLambertW α z := by
  have hx := neg_mul_rpow_mem_Icc hα ⟨hz.1.le, hz.2⟩
  have hx_neg : -α * z ^ α < 0 := by have := rpow_pos_of_pos hz.1 α; nlinarith
  have hW_neg : lambertW (-α * z ^ α) < 0 := by
    by_contra hge; push Not at hge; exact hx_neg.not_ge ((lambertW_nonneg_iff hx.1).mp hge)
  rw [powerLambertW_eq_rpow_lambertW hα hz.1.le]
  exact rpow_pos_of_pos (div_pos (neg_pos.mpr hW_neg) hα) _

/-- Upper bound $W_\alpha(z) \le \alpha^{-1/\alpha}$ on $[0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertW_le_crit {α z : ℝ} (hα : 0 < α) (hz : z ∈ Icc 0 (powerLambertWMax α)) :
    powerLambertW α z ≤ α ^ (-(1 / α)) := by
  have hW_ge : -1 ≤ lambertW (-α * z ^ α) := lambertW_ge_neg_one (neg_mul_rpow_mem_Icc hα hz).1
  rw [powerLambertW_eq_rpow_lambertW hα hz.1, ← inv_rpow_one_div hα]
  exact rpow_le_rpow (neg_lambertW_div_nonneg hα hz)
    (div_le_div_of_nonneg_right (by linarith) hα.le) (one_div_nonneg.mpr hα.le)

/-- Strict upper bound $W_\alpha(z) < \alpha^{-1/\alpha}$ on $[0, (\alpha e)^{-1/\alpha})$. -/
theorem powerLambertW_lt_crit {α z : ℝ} (hα : 0 < α) (hz : z ∈ Ico 0 (powerLambertWMax α)) :
    powerLambertW α z < α ^ (-(1 / α)) := by
  have hz_pow_lt : z ^ α < (powerLambertWMax α) ^ α :=
    strictMonoOn_rpow_Ici_of_exponent_pos hα hz.1 (powerLambertWMax_pos hα).le hz.2
  have hx_gt : -exp (-1) < -α * z ^ α := by rw [← neg_mul_powerLambertWMax_rpow hα]; nlinarith
  have hW_gt : -1 < lambertW (-α * z ^ α) := lambertW_neg_one_lt hx_gt
  rw [powerLambertW_eq_rpow_lambertW hα hz.1, ← inv_rpow_one_div hα]
  exact rpow_lt_rpow (neg_lambertW_div_nonneg hα ⟨hz.1, hz.2.le⟩)
    (div_lt_div_of_pos_right (by linarith) hα) (one_div_pos.mpr hα)

/-- At the envelope maximum, $W_\alpha((\alpha e)^{-1/\alpha}) = \alpha^{-1/\alpha}$. -/
@[simp, grind =]
theorem powerLambertW_max {α : ℝ} (hα : 0 < α) :
    powerLambertW α (powerLambertWMax α) = α ^ (-(1 / α)) := by
  rw [powerLambertW_eq_rpow_lambertW hα (powerLambertWMax_pos hα).le,
    neg_mul_powerLambertWMax_rpow hα, lambertW_neg_exp_neg_one, neg_neg, inv_rpow_one_div hα]

/-- Right-inverse identity $W_\alpha(z) e^{-W_\alpha(z)^\alpha} = z$ on
$[0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertW_mul_exp_neg_rpow {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Icc 0 (powerLambertWMax α)) :
    powerLambertW α z * exp (-(powerLambertW α z) ^ α) = z := by
  have hw_nn : 0 ≤ powerLambertW α z := powerLambertW_nonneg hα hz.2
  refine eq_of_rpow_eq hα (mul_nonneg hw_nn (exp_nonneg _)) hz.1 ?_
  rw [mul_exp_neg_rpow_pow hw_nn, powerLambertW_rpow hα hz]
  have hmul : -α * (-lambertW (-α * z ^ α) / α) = lambertW (-α * z ^ α) := by field_simp [hα.ne']
  rw [hmul]
  have hW := lambertW_mul_exp (neg_mul_rpow_mem_Icc hα hz).1
  calc (-lambertW (-α * z ^ α) / α) * exp (lambertW (-α * z ^ α))
      = -(lambertW (-α * z ^ α) * exp (lambertW (-α * z ^ α))) / α := by ring
    _ = -(-α * z ^ α) / α := by rw [hW]
    _ = z ^ α := by field_simp [hα.ne']

/-- Left-inverse identity $W_\alpha(w e^{-w^\alpha}) = w$ on $[0, \alpha^{-1/\alpha}]$. -/
theorem powerLambertW_mul_exp_neg_rpow_self {α w : ℝ} (hα : 0 < α)
    (hw : w ∈ Icc 0 (α ^ (-(1 / α)))) : powerLambertW α (w * exp (-(w ^ α))) = w := by
  have hz : w * exp (-(w ^ α)) ∈ Icc 0 (powerLambertWMax α) :=
    ⟨mul_nonneg hw.1 (exp_nonneg _), mul_exp_neg_rpow_le_powerLambertWMax hα hw.1⟩
  exact (strictMonoOn_mul_exp_neg_rpow hα).injOn
    ⟨powerLambertW_nonneg hα hz.2, powerLambertW_le_crit hα hz⟩ hw
    (powerLambertW_mul_exp_neg_rpow hα hz)

/-- Characterization $W_\alpha(z) = w \iff w e^{-w^\alpha} = z$ on
$[0, (\alpha e)^{-1/\alpha}] \times [0, \alpha^{-1/\alpha}]$. -/
theorem powerLambertW_eq_iff {α z w : ℝ} (hα : 0 < α) (hz : z ∈ Icc 0 (powerLambertWMax α))
    (hw : w ∈ Icc 0 (α ^ (-(1 / α)))) :
    powerLambertW α z = w ↔ w * exp (-(w ^ α)) = z :=
  ⟨fun h ↦ h ▸ powerLambertW_mul_exp_neg_rpow hα hz,
    fun h ↦ h ▸ powerLambertW_mul_exp_neg_rpow_self hα hw⟩

/-- The principal decaying branch $W_\alpha$ is strictly increasing on
$[0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertW_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (powerLambertW α) (Icc 0 (powerLambertWMax α)) := by
  intro z₁ hz₁ z₂ hz₂ hlt; by_contra hge; push Not at hge
  have hmono := (strictMonoOn_mul_exp_neg_rpow hα).monotoneOn
    ⟨powerLambertW_nonneg hα hz₂.2, powerLambertW_le_crit hα hz₂⟩
    ⟨powerLambertW_nonneg hα hz₁.2, powerLambertW_le_crit hα hz₁⟩ hge
  rw [powerLambertW_mul_exp_neg_rpow hα hz₂, powerLambertW_mul_exp_neg_rpow hα hz₁] at hmono
  linarith

/-- The principal decaying branch $W_\alpha$ is monotone on $[0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertW_monoOn {α : ℝ} (hα : 0 < α) :
    MonotoneOn (powerLambertW α) (Icc 0 (powerLambertWMax α)) :=
  (powerLambertW_strictMonoOn hα).monotoneOn

/-- Order characterization for `powerLambertW`: for $\alpha > 0$,
$z \in [0, (\alpha e)^{-1/\alpha}]$, and $w \in [0, \alpha^{-1/\alpha}]$,
$W_\alpha(z) \le w \iff z \le w e^{-w^\alpha}$. -/
theorem powerLambertW_le_iff {α z w : ℝ} (hα : 0 < α) (hz : z ∈ Icc 0 (powerLambertWMax α))
    (hw : w ∈ Icc 0 (α ^ (-(1 / α)))) :
    powerLambertW α z ≤ w ↔ z ≤ w * exp (-(w ^ α)) := by
  have hzw : w * exp (-(w ^ α)) ∈ Icc 0 (powerLambertWMax α) :=
    ⟨mul_nonneg hw.1 (exp_nonneg _), mul_exp_neg_rpow_le_powerLambertWMax hα hw.1⟩
  exact ⟨fun h ↦ (powerLambertW_mul_exp_neg_rpow hα hz).symm.trans_le
      ((strictMonoOn_mul_exp_neg_rpow hα).monotoneOn
        ⟨powerLambertW_nonneg hα hz.2, powerLambertW_le_crit hα hz⟩ hw h),
    fun h ↦ (powerLambertW_monoOn hα hz hzw h).trans_eq
      (powerLambertW_mul_exp_neg_rpow_self hα hw)⟩

/-- Order characterization for `powerLambertW`: for $\alpha > 0$,
$z \in [0, (\alpha e)^{-1/\alpha}]$, and $w \in [0, \alpha^{-1/\alpha}]$,
$w \le W_\alpha(z) \iff w e^{-w^\alpha} \le z$. -/
theorem le_powerLambertW_iff {α z w : ℝ} (hα : 0 < α) (hz : z ∈ Icc 0 (powerLambertWMax α))
    (hw : w ∈ Icc 0 (α ^ (-(1 / α)))) :
    w ≤ powerLambertW α z ↔ w * exp (-(w ^ α)) ≤ z := by
  have hzw : w * exp (-(w ^ α)) ∈ Icc 0 (powerLambertWMax α) :=
    ⟨mul_nonneg hw.1 (exp_nonneg _), mul_exp_neg_rpow_le_powerLambertWMax hα hw.1⟩
  exact ⟨fun h ↦ ((strictMonoOn_mul_exp_neg_rpow hα).monotoneOn hw
      ⟨powerLambertW_nonneg hα hz.2, powerLambertW_le_crit hα hz⟩ h).trans_eq
      (powerLambertW_mul_exp_neg_rpow hα hz),
    fun h ↦ (powerLambertW_mul_exp_neg_rpow_self hα hw).symm.trans_le
      (powerLambertW_monoOn hα hzw hz h)⟩

/-- The principal decaying branch $W_\alpha$ is continuous on $[0, (\alpha e)^{-1/\alpha}]$. -/
theorem continuousOn_powerLambertW {α : ℝ} (hα : 0 < α) :
    ContinuousOn (powerLambertW α) (Icc 0 (powerLambertWMax α)) := by
  have harg : Continuous (fun z : ℝ ↦ -α * z ^ α) :=
    continuous_const.mul (continuous_rpow_const hα.le)
  have hmaps : MapsTo (fun z : ℝ ↦ -α * z ^ α)
      (Icc 0 (powerLambertWMax α)) (Ici (-exp (-1))) :=
    fun z hz ↦ (neg_mul_rpow_mem_Icc hα hz).1
  have hcomp : ContinuousOn (fun z : ℝ ↦ (-lambertW (-α * z ^ α) / α) ^ (1 / α))
      (Icc 0 (powerLambertWMax α)) :=
    (continuous_rpow_const (one_div_nonneg.mpr hα.le)).comp_continuousOn
      (((continuousOn_lambertW.comp harg.continuousOn hmaps).neg).div_const α)
  exact hcomp.congr fun z hz ↦ powerLambertW_eq_rpow_lambertW hα hz.1

/-- Strict differentiability of `powerLambertW α` on $(0, (\alpha e)^{-1/\alpha})$:
$W_\alpha'(z) = \frac{W_\alpha(z)}{z (1 - \alpha W_\alpha(z)^\alpha)}$. -/
theorem hasStrictDerivAt_powerLambertW {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) :
    HasStrictDerivAt (powerLambertW α)
      (powerLambertW α z / (z * (1 - α * (powerLambertW α z) ^ α))) z := by
  set w : ℝ := powerLambertW α z
  have hw_pos : 0 < w := powerLambertW_pos hα ⟨hz.1, hz.2.le⟩
  have hw_lt : w < α ^ (-(1 / α)) := powerLambertW_lt_crit hα ⟨hz.1.le, hz.2⟩
  have hw_pow_lt : w ^ α < α⁻¹ :=
    (strictMonoOn_rpow_Ici_of_exponent_pos hα hw_pos.le (rpow_pos_of_pos hα _).le hw_lt).trans_eq
      (crit_rpow hα)
  have h1_pos : 0 < 1 - α * w ^ α := by
    have : α * w ^ α < 1 :=
      (mul_lt_mul_of_pos_left hw_pow_lt hα).trans_eq (mul_inv_cancel₀ hα.ne')
    linarith
  have hf' : (1 - α * w ^ α) * exp (-(w ^ α)) ≠ 0 := mul_ne_zero h1_pos.ne' (exp_ne_zero _)
  have hcont : ContinuousAt (powerLambertW α) z :=
    (continuousOn_powerLambertW hα).continuousAt (Icc_mem_nhds hz.1 hz.2)
  have hfg : ∀ᶠ y in 𝓝 z, powerLambertW α y * exp (-(powerLambertW α y) ^ α) = y :=
    eventually_of_mem (Icc_mem_nhds hz.1 hz.2) fun y hy ↦ powerLambertW_mul_exp_neg_rpow hα hy
  refine ((hasStrictDerivAt_mul_exp_neg_rpow hw_pos α).of_local_left_inverse hcont hf'
    hfg).congr_deriv ?_
  have hmul : w * exp (-(w ^ α)) = z := powerLambertW_mul_exp_neg_rpow hα ⟨hz.1.le, hz.2.le⟩
  field_simp [hz.1.ne', hw_pos.ne', h1_pos.ne', exp_ne_zero]
  linarith

/-- Differentiability of `powerLambertW α` at every $z \in (0, (\alpha e)^{-1/\alpha})$. -/
theorem hasDerivAt_powerLambertW {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) :
    HasDerivAt (powerLambertW α)
      (powerLambertW α z / (z * (1 - α * (powerLambertW α z) ^ α))) z :=
  (hasStrictDerivAt_powerLambertW hα hz).hasDerivAt

/-- Derivative formula for `powerLambertW α` on $(0, (\alpha e)^{-1/\alpha})$:
$W_\alpha'(z) = \frac{W_\alpha(z)}{z (1 - \alpha W_\alpha(z)^\alpha)}$. -/
theorem deriv_powerLambertW {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) :
    deriv (powerLambertW α) z =
      powerLambertW α z / (z * (1 - α * (powerLambertW α z) ^ α)) :=
  (hasDerivAt_powerLambertW hα hz).deriv

/-- Bridge at $\alpha = 1$: for $z \in [0, e^{-1}]$, $W_1(z) = -W_0(-z)$. -/
theorem powerLambertW_one_eq {z : ℝ} (hz : z ∈ Icc 0 (exp (-1))) :
    powerLambertW 1 z = -lambertW (-z) := by
  rw [powerLambertW_eq_rpow_lambertW zero_lt_one hz.1, rpow_one, neg_one_mul, div_one, div_one,
    rpow_one]

/-! ### Section 3: Upper decaying branch `powerLambertWUpper` (`W_{α,-1}`) -/

/-- The upper decaying branch $W_{\alpha,-1} : (0, (\alpha e)^{-1/\alpha}] \to
[\alpha^{-1/\alpha}, \infty)$ inverting $w \mapsto w e^{-w^\alpha}$ on
$[\alpha^{-1/\alpha}, \infty)$. -/
def powerLambertWUpper (α z : ℝ) : ℝ := (-lambertWLower (-α * z ^ α) / α) ^ (1 / α)

/-- Definitional unfolding of `Real.powerLambertWUpper`. -/
theorem powerLambertWUpper_def (α z : ℝ) :
    powerLambertWUpper α z = (-lambertWLower (-α * z ^ α) / α) ^ (1 / α) := by rfl

private lemma neg_mul_rpow_mem_Ico {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) : -α * z ^ α ∈ Ico (-exp (-1)) 0 := by
  refine ⟨(neg_mul_rpow_mem_Icc hα ⟨hz.1.le, hz.2⟩).1, ?_⟩
  have hpos : 0 < z ^ α := rpow_pos_of_pos hz.1 α; nlinarith

private lemma neg_lambertWLower_div_pos {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) : 0 < -lambertWLower (-α * z ^ α) / α :=
  div_pos (neg_pos.mpr (lambertWLower_neg (neg_mul_rpow_mem_Ico hα hz))) hα

/-- Power identity $W_{\alpha,-1}(z)^\alpha = -W_{-1}(-\alpha z^\alpha) / \alpha$ on
$(0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertWUpper_rpow {α z : ℝ} (hα : 0 < α) (hz : z ∈ Ioc 0 (powerLambertWMax α)) :
    (powerLambertWUpper α z) ^ α = -lambertWLower (-α * z ^ α) / α := by
  rw [powerLambertWUpper_def]; exact one_div_rpow_cancel hα (neg_lambertWLower_div_pos hα hz).le

/-- Lower bound $\alpha^{-1/\alpha} \le W_{\alpha,-1}(z)$ on $(0, (\alpha e)^{-1/\alpha}]$. -/
theorem crit_le_powerLambertWUpper {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) : α ^ (-(1 / α)) ≤ powerLambertWUpper α z := by
  have hW_le := lambertWLower_le_neg_one (neg_mul_rpow_mem_Ico hα hz)
  rw [powerLambertWUpper_def, ← inv_rpow_one_div hα]
  exact rpow_le_rpow (one_div_nonneg.mpr hα.le)
    (div_le_div_of_nonneg_right (by linarith) hα.le) (one_div_nonneg.mpr hα.le)

/-- Strict lower bound $\alpha^{-1/\alpha} < W_{\alpha,-1}(z)$ on $(0, (\alpha e)^{-1/\alpha})$. -/
theorem crit_lt_powerLambertWUpper {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) : α ^ (-(1 / α)) < powerLambertWUpper α z := by
  have hz_pow_lt : z ^ α < (powerLambertWMax α) ^ α :=
    strictMonoOn_rpow_Ici_of_exponent_pos hα hz.1.le (powerLambertWMax_pos hα).le hz.2
  have hx_mem : -α * z ^ α ∈ Ioo (-exp (-1)) 0 :=
    ⟨by rw [← neg_mul_powerLambertWMax_rpow hα]; nlinarith,
      (neg_mul_rpow_mem_Ico hα ⟨hz.1, hz.2.le⟩).2⟩
  have hW_lt := lambertWLower_lt_neg_one hx_mem
  rw [powerLambertWUpper_def, ← inv_rpow_one_div hα]
  exact rpow_lt_rpow (one_div_nonneg.mpr hα.le)
    (div_lt_div_of_pos_right (by linarith) hα) (one_div_pos.mpr hα)

/-- Strict positivity of `powerLambertWUpper α z` on $(0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertWUpper_pos {α z : ℝ} (hα : 0 < α) (hz : z ∈ Ioc 0 (powerLambertWMax α)) :
    0 < powerLambertWUpper α z :=
  (rpow_pos_of_pos hα _).trans_le (crit_le_powerLambertWUpper hα hz)

/-- At the envelope maximum, $W_{\alpha,-1}((\alpha e)^{-1/\alpha}) = \alpha^{-1/\alpha}$. -/
@[simp, grind =]
theorem powerLambertWUpper_max {α : ℝ} (hα : 0 < α) :
    powerLambertWUpper α (powerLambertWMax α) = α ^ (-(1 / α)) := by
  rw [powerLambertWUpper_def, neg_mul_powerLambertWMax_rpow hα, lambertWLower_neg_exp_neg_one,
    neg_neg, inv_rpow_one_div hα]

/-- Right-inverse identity $W_{\alpha,-1}(z) e^{-W_{\alpha,-1}(z)^\alpha} = z$ on
$(0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertWUpper_mul_exp_neg_rpow {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) :
    powerLambertWUpper α z * exp (-(powerLambertWUpper α z) ^ α) = z := by
  have hw_nn : 0 ≤ powerLambertWUpper α z := (powerLambertWUpper_pos hα hz).le
  refine eq_of_rpow_eq hα (mul_nonneg hw_nn (exp_nonneg _)) hz.1.le ?_
  rw [mul_exp_neg_rpow_pow hw_nn, powerLambertWUpper_rpow hα hz]
  have hmul : -α * (-lambertWLower (-α * z ^ α) / α) = lambertWLower (-α * z ^ α) := by
    field_simp [hα.ne']
  rw [hmul]
  have hW := lambertWLower_mul_exp (neg_mul_rpow_mem_Ico hα hz)
  calc (-lambertWLower (-α * z ^ α) / α) * exp (lambertWLower (-α * z ^ α))
      = -(lambertWLower (-α * z ^ α) * exp (lambertWLower (-α * z ^ α))) / α := by ring
    _ = -(-α * z ^ α) / α := by rw [hW]
    _ = z ^ α := by field_simp [hα.ne']

/-- Left-inverse identity $W_{\alpha,-1}(w e^{-w^\alpha}) = w$ for $w \ge \alpha^{-1/\alpha}$. -/
theorem powerLambertWUpper_mul_exp_neg_rpow_self {α w : ℝ} (hα : 0 < α)
    (hw : α ^ (-(1 / α)) ≤ w) : powerLambertWUpper α (w * exp (-(w ^ α))) = w := by
  have hw_pos : 0 < w := (rpow_pos_of_pos hα _).trans_le hw
  have hz : w * exp (-(w ^ α)) ∈ Ioc 0 (powerLambertWMax α) :=
    ⟨mul_pos hw_pos (exp_pos _), mul_exp_neg_rpow_le_powerLambertWMax hα hw_pos.le⟩
  exact (strictAntiOn_mul_exp_neg_rpow hα).injOn (crit_le_powerLambertWUpper hα hz) hw
    (powerLambertWUpper_mul_exp_neg_rpow hα hz)

/-- Characterization $W_{\alpha,-1}(z) = w \iff w e^{-w^\alpha} = z$ on
$(0, (\alpha e)^{-1/\alpha}] \times [\alpha^{-1/\alpha}, \infty)$. -/
theorem powerLambertWUpper_eq_iff {α z w : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) (hw : α ^ (-(1 / α)) ≤ w) :
    powerLambertWUpper α z = w ↔ w * exp (-(w ^ α)) = z :=
  ⟨fun h ↦ h ▸ powerLambertWUpper_mul_exp_neg_rpow hα hz,
    fun h ↦ h ▸ powerLambertWUpper_mul_exp_neg_rpow_self hα hw⟩

/-- The upper decaying branch $W_{\alpha,-1}$ is strictly decreasing on
$(0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertWUpper_strictAntiOn {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (powerLambertWUpper α) (Ioc 0 (powerLambertWMax α)) := by
  intro z₁ hz₁ z₂ hz₂ hlt; by_contra hge; push Not at hge
  have hanti := (strictAntiOn_mul_exp_neg_rpow hα).antitoneOn
    (crit_le_powerLambertWUpper hα hz₁) (crit_le_powerLambertWUpper hα hz₂) hge
  rw [powerLambertWUpper_mul_exp_neg_rpow hα hz₂,
    powerLambertWUpper_mul_exp_neg_rpow hα hz₁] at hanti
  linarith

/-- The upper decaying branch $W_{\alpha,-1}$ is antitone on $(0, (\alpha e)^{-1/\alpha}]$. -/
theorem powerLambertWUpper_antiOn {α : ℝ} (hα : 0 < α) :
    AntitoneOn (powerLambertWUpper α) (Ioc 0 (powerLambertWMax α)) :=
  (powerLambertWUpper_strictAntiOn hα).antitoneOn

/-- Order equivalence $W_{\alpha,-1}(z) \le w \iff w e^{-w^\alpha} \le z$ on
$(0, (\alpha e)^{-1/\alpha}] \times [\alpha^{-1/\alpha}, \infty)$. -/
theorem powerLambertWUpper_le_iff {α z w : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) (hw : α ^ (-(1 / α)) ≤ w) :
    powerLambertWUpper α z ≤ w ↔ w * exp (-(w ^ α)) ≤ z := by
  have hw_pos : 0 < w := (rpow_pos_of_pos hα _).trans_le hw
  have hzw : w * exp (-(w ^ α)) ∈ Ioc 0 (powerLambertWMax α) :=
    ⟨mul_pos hw_pos (exp_pos _), mul_exp_neg_rpow_le_powerLambertWMax hα hw_pos.le⟩
  exact ⟨fun h ↦ ((strictAntiOn_mul_exp_neg_rpow hα).antitoneOn
      (crit_le_powerLambertWUpper hα hz) hw h).trans_eq
      (powerLambertWUpper_mul_exp_neg_rpow hα hz),
    fun h ↦ (powerLambertWUpper_antiOn hα hzw hz h).trans_eq
      (powerLambertWUpper_mul_exp_neg_rpow_self hα hw)⟩

/-- Order equivalence $w \le W_{\alpha,-1}(z) \iff z \le w e^{-w^\alpha}$ on
$(0, (\alpha e)^{-1/\alpha}] \times [\alpha^{-1/\alpha}, \infty)$. -/
theorem le_powerLambertWUpper_iff {α z w : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) (hw : α ^ (-(1 / α)) ≤ w) :
    w ≤ powerLambertWUpper α z ↔ z ≤ w * exp (-(w ^ α)) := by
  have hw_pos : 0 < w := (rpow_pos_of_pos hα _).trans_le hw
  have hzw : w * exp (-(w ^ α)) ∈ Ioc 0 (powerLambertWMax α) :=
    ⟨mul_pos hw_pos (exp_pos _), mul_exp_neg_rpow_le_powerLambertWMax hα hw_pos.le⟩
  exact ⟨fun h ↦ (powerLambertWUpper_mul_exp_neg_rpow hα hz).symm.trans_le
      ((strictAntiOn_mul_exp_neg_rpow hα).antitoneOn hw (crit_le_powerLambertWUpper hα hz) h),
    fun h ↦ (powerLambertWUpper_mul_exp_neg_rpow_self hα hw).symm.trans_le
      (powerLambertWUpper_antiOn hα hz hzw h)⟩

/-- The upper decaying branch $W_{\alpha,-1}$ is continuous on $(0, (\alpha e)^{-1/\alpha}]$. -/
theorem continuousOn_powerLambertWUpper {α : ℝ} (hα : 0 < α) :
    ContinuousOn (powerLambertWUpper α) (Ioc 0 (powerLambertWMax α)) := by
  have harg : Continuous (fun z : ℝ ↦ -α * z ^ α) :=
    continuous_const.mul (continuous_rpow_const hα.le)
  exact (continuous_rpow_const (one_div_nonneg.mpr hα.le)).comp_continuousOn
    (((continuousOn_lambertWLower.comp harg.continuousOn
      fun _ hz ↦ neg_mul_rpow_mem_Ico hα hz).neg).div_const α)

/-- As $z \to 0^+$, the upper decaying branch $W_{\alpha,-1}(z)$ diverges to $+\infty$. -/
theorem tendsto_powerLambertWUpper_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (powerLambertWUpper α) (𝓝[>] 0) atTop := by
  have harg0 : Tendsto (fun z : ℝ ↦ -α * z ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℝ ↦ -α * z ^ α) 0 :=
      (continuous_const.mul (continuous_rpow_const hα.le)).continuousAt
    simpa [zero_rpow hα.ne'] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have harg_lt : Tendsto (fun z : ℝ ↦ -α * z ^ α) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg0 ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hpos : 0 < z ^ α := rpow_pos_of_pos hz α; exact mem_Iio.mpr (by nlinarith)
  exact (tendsto_rpow_atTop (one_div_pos.mpr hα)).comp
    (((tendsto_neg_atBot_atTop.comp tendsto_lambertWLower_nhdsLT_zero).comp harg_lt).atTop_div_const
      hα)

/-- Strict differentiability of `powerLambertWUpper α` on $(0, (\alpha e)^{-1/\alpha})$. -/
theorem hasStrictDerivAt_powerLambertWUpper {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) :
    HasStrictDerivAt (powerLambertWUpper α)
      (powerLambertWUpper α z / (z * (1 - α * (powerLambertWUpper α z) ^ α))) z := by
  set w : ℝ := powerLambertWUpper α z
  have hw_pos : 0 < w := powerLambertWUpper_pos hα ⟨hz.1, hz.2.le⟩
  have hw_pow_gt : α⁻¹ < w ^ α :=
    (crit_rpow hα).symm.trans_lt (strictMonoOn_rpow_Ici_of_exponent_pos hα
      (rpow_pos_of_pos hα _).le hw_pos.le (crit_lt_powerLambertWUpper hα hz))
  have h1_neg : 1 - α * w ^ α < 0 := by
    linarith [(mul_inv_cancel₀ hα.ne').symm.trans_lt (mul_lt_mul_of_pos_left hw_pow_gt hα)]
  have hf' : (1 - α * w ^ α) * exp (-(w ^ α)) ≠ 0 := mul_ne_zero h1_neg.ne (exp_ne_zero _)
  have hcont : ContinuousAt (powerLambertWUpper α) z :=
    (continuousOn_powerLambertWUpper hα).continuousAt (Ioc_mem_nhds hz.1 hz.2)
  have hfg : ∀ᶠ y in 𝓝 z, powerLambertWUpper α y * exp (-(powerLambertWUpper α y) ^ α) = y :=
    eventually_of_mem (Ioc_mem_nhds hz.1 hz.2) fun y hy ↦
      powerLambertWUpper_mul_exp_neg_rpow hα hy
  refine ((hasStrictDerivAt_mul_exp_neg_rpow hw_pos α).of_local_left_inverse hcont hf'
    hfg).congr_deriv ?_
  have hmul : w * exp (-(w ^ α)) = z := powerLambertWUpper_mul_exp_neg_rpow hα ⟨hz.1, hz.2.le⟩
  field_simp [hz.1.ne', hw_pos.ne', h1_neg.ne, exp_ne_zero]; linarith

/-- Differentiability of `powerLambertWUpper α` at every $z \in (0, (\alpha e)^{-1/\alpha})$. -/
theorem hasDerivAt_powerLambertWUpper {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) :
    HasDerivAt (powerLambertWUpper α)
      (powerLambertWUpper α z / (z * (1 - α * (powerLambertWUpper α z) ^ α))) z :=
  (hasStrictDerivAt_powerLambertWUpper hα hz).hasDerivAt

/-- Derivative formula for `powerLambertWUpper α` on $(0, (\alpha e)^{-1/\alpha})$. -/
theorem deriv_powerLambertWUpper {α z : ℝ} (hα : 0 < α) (hz : z ∈ Ioo 0 (powerLambertWMax α)) :
    deriv (powerLambertWUpper α) z =
      powerLambertWUpper α z / (z * (1 - α * (powerLambertWUpper α z) ^ α)) :=
  (hasDerivAt_powerLambertWUpper hα hz).deriv

/-- Bridge at $\alpha = 1$: for every $z \in \mathbb{R}$, $W_{1,-1}(z) = -W_{-1}(-z)$. -/
theorem powerLambertWUpper_one_eq (z : ℝ) : powerLambertWUpper 1 z = -lambertWLower (-z) := by
  rw [powerLambertWUpper_def, rpow_one, neg_one_mul, div_one, div_one, rpow_one]

/-! ### Section 4: Complete root and solvability classification on `[0, ∞)` -/

/-- Branch ordering on $(0, (\alpha e)^{-1/\alpha}]$: $W_\alpha(z) \le W_{\alpha,-1}(z)$. -/
theorem powerLambertW_le_powerLambertWUpper {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) : powerLambertW α z ≤ powerLambertWUpper α z :=
  (powerLambertW_le_crit hα ⟨hz.1.le, hz.2⟩).trans (crit_le_powerLambertWUpper hα hz)

/-- Strict branch separation on $(0, (\alpha e)^{-1/\alpha})$: $W_\alpha(z) < W_{\alpha,-1}(z)$. -/
theorem powerLambertW_lt_powerLambertWUpper {α z : ℝ} (hα : 0 < α)
    (hz : z ∈ Ioo 0 (powerLambertWMax α)) : powerLambertW α z < powerLambertWUpper α z :=
  (powerLambertW_lt_crit hα ⟨hz.1.le, hz.2⟩).trans (crit_lt_powerLambertWUpper hα hz)

/-- Complete nonnegative root classification on $(0, (\alpha e)^{-1/\alpha}]$: for $\alpha > 0$,
$w \ge 0$, and $z \in (0, (\alpha e)^{-1/\alpha}]$,
$w e^{-w^\alpha} = z \iff w = W_\alpha(z) \lor w = W_{\alpha,-1}(z)$. -/
theorem mul_exp_neg_rpow_eq_iff {α w z : ℝ} (hα : 0 < α) (hw : 0 ≤ w)
    (hz : z ∈ Ioc 0 (powerLambertWMax α)) :
    w * exp (-(w ^ α)) = z ↔ w = powerLambertW α z ∨ w = powerLambertWUpper α z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases le_total w (α ^ (-(1 / α))) with hle | hge
    · exact Or.inl ((powerLambertW_eq_iff hα ⟨hz.1.le, hz.2⟩ ⟨hw, hle⟩).mpr h).symm
    · exact Or.inr ((powerLambertWUpper_eq_iff hα hz hge).mpr h).symm
  · rintro (rfl | rfl)
    · exact powerLambertW_mul_exp_neg_rpow hα ⟨hz.1.le, hz.2⟩
    · exact powerLambertWUpper_mul_exp_neg_rpow hα hz

/-- Nonexistence of nonnegative roots for $z > (\alpha e)^{-1/\alpha}$. -/
theorem not_exists_nonneg_mul_exp_neg_rpow_eq_of_gt {α z : ℝ} (hα : 0 < α)
    (hz : powerLambertWMax α < z) : ¬ ∃ w ≥ 0, w * exp (-(w ^ α)) = z := fun ⟨_, hw, h⟩ ↦
  hz.not_ge (h ▸ mul_exp_neg_rpow_le_powerLambertWMax hα hw)

/-- Solvability of $w e^{-w^\alpha} = z$ for $w \ge 0$ ($\alpha > 0$). -/
theorem exists_nonneg_mul_exp_neg_rpow_eq_iff {α z : ℝ} (hα : 0 < α) :
    (∃ w ≥ 0, w * exp (-(w ^ α)) = z) ↔ z ∈ Icc 0 (powerLambertWMax α) := by
  refine ⟨?_, fun hz ↦ ⟨powerLambertW α z, powerLambertW_nonneg hα hz.2,
    powerLambertW_mul_exp_neg_rpow hα hz⟩⟩
  rintro ⟨_, hw, rfl⟩
  exact ⟨mul_nonneg hw (exp_nonneg _), mul_exp_neg_rpow_le_powerLambertWMax hα hw⟩

/-- Solvability of $w e^{-w^\alpha} = z$ for $w > 0$ ($\alpha > 0$). -/
theorem exists_pos_mul_exp_neg_rpow_eq_iff {α z : ℝ} (hα : 0 < α) :
    (∃ w > 0, w * exp (-(w ^ α)) = z) ↔ z ∈ Ioc 0 (powerLambertWMax α) := by
  refine ⟨?_, fun hz ↦ ⟨powerLambertW α z, powerLambertW_pos hα hz,
    powerLambertW_mul_exp_neg_rpow hα ⟨hz.1.le, hz.2⟩⟩⟩
  rintro ⟨_, hw, rfl⟩
  exact ⟨mul_pos hw (exp_pos _), mul_exp_neg_rpow_le_powerLambertWMax hα hw.le⟩

/-- Evaluation $W_\alpha(e^{-1}) = 1$ on the principal decaying branch for $0 < \alpha \le 1$. -/
theorem powerLambertW_exp_neg_one {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    powerLambertW α (exp (-1)) = 1 := by
  have hc : 1 ≤ α ^ (-(1 / α)) := by
    refine le_of_rpow_le hα zero_le_one (rpow_pos_of_pos hα _).le ?_
    rw [one_rpow, crit_rpow hα]
    by_contra hlt; push Not at hlt
    have := mul_lt_mul_of_pos_left hlt hα
    rw [mul_inv_cancel₀ hα.ne', mul_one] at this
    linarith
  have key := powerLambertW_mul_exp_neg_rpow_self (w := 1) hα ⟨zero_le_one, hc⟩
  rwa [one_rpow, one_mul] at key

/-- Evaluation $W_{\alpha,-1}(e^{-1}) = 1$ on the upper decaying branch for every $\alpha > 1$. -/
theorem powerLambertWUpper_exp_neg_one {α : ℝ} (hα : 1 < α) :
    powerLambertWUpper α (exp (-1)) = 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hc : α ^ (-(1 / α)) < 1 :=
    rpow_lt_one_of_one_lt_of_neg hα (neg_lt_zero.mpr (one_div_pos.mpr hα0))
  have key := powerLambertWUpper_mul_exp_neg_rpow_self (w := 1) hα0 hc.le
  rwa [one_rpow, one_mul] at key

/-- Two-root separation at $z = e^{-1}$ for every $\alpha > 1$:
$0 < W_\alpha(e^{-1}) < \alpha^{-1/\alpha} < W_{\alpha,-1}(e^{-1}) = 1$. -/
theorem powerLambertW_exp_neg_one_lt_upper {α : ℝ} (hα : 1 < α) :
    0 < powerLambertW α (exp (-1)) ∧ powerLambertW α (exp (-1)) < α ^ (-(1 / α)) ∧
      α ^ (-(1 / α)) < powerLambertWUpper α (exp (-1)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hlt : exp (-1) < powerLambertWMax α := exp_neg_one_lt_powerLambertWMax hα0 hα.ne'
  have hpos : 0 < exp (-1) := exp_pos (-1)
  exact ⟨powerLambertW_pos hα0 ⟨hpos, hlt.le⟩, powerLambertW_lt_crit hα0 ⟨hpos.le, hlt⟩,
    crit_lt_powerLambertWUpper hα0 ⟨hpos, hlt⟩⟩

/-- Nonnegative root classification for $w e^{-w^\alpha} = e^{-1}$ when $\alpha > 1$:
$w = W_\alpha(e^{-1})$ or $w = 1$. -/
theorem mul_exp_neg_rpow_eq_exp_neg_one_iff {α w : ℝ} (hα : 1 < α) (hw : 0 ≤ w) :
    w * exp (-(w ^ α)) = exp (-1) ↔ w = powerLambertW α (exp (-1)) ∨ w = 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hz : exp (-1) ∈ Ioc 0 (powerLambertWMax α) :=
    ⟨exp_pos (-1), (exp_neg_one_lt_powerLambertWMax hα0 hα.ne').le⟩
  rw [mul_exp_neg_rpow_eq_iff hα0 hw hz, powerLambertWUpper_exp_neg_one hα]

/-- Concrete evaluation $W_{2,-1}(e^{-1}) = 1$ on the Gaussian ($\alpha = 2$) upper branch. -/
theorem powerLambertWUpper_two_exp_neg_one : powerLambertWUpper 2 (exp (-1)) = 1 :=
  powerLambertWUpper_exp_neg_one (by norm_num)

/-- Concrete two-root separation at $\alpha = 2$ and $z = e^{-1}$:
$0 < W_2(e^{-1}) < 2^{-1/2} < W_{2,-1}(e^{-1}) = 1$. -/
theorem powerLambertW_two_exp_neg_one_lt_upper :
    0 < powerLambertW 2 (exp (-1)) ∧ powerLambertW 2 (exp (-1)) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) < powerLambertWUpper 2 (exp (-1)) :=
  powerLambertW_exp_neg_one_lt_upper (by norm_num)

/-- Nonnegative root classification for $w e^{-w^2} = e^{-1}$: $w = W_2(e^{-1})$ or $w = 1$. -/
theorem mul_exp_neg_rpow_two_eq_exp_neg_one_iff {w : ℝ} (hw : 0 ≤ w) :
    w * exp (-(w ^ (2 : ℝ))) = exp (-1) ↔ w = powerLambertW 2 (exp (-1)) ∨ w = 1 :=
  mul_exp_neg_rpow_eq_exp_neg_one_iff (by norm_num) hw

/-! ### Section 5: Rising branch `powerLambertWRising` (`W_{α,+}`) solving `w * exp (w ^ α) = z` -/

/-- The rising branch $W_{\alpha,+} : [0, \infty) \to [0, \infty)$ solving $w e^{w^\alpha} = z$ on
$[0, \infty)$, defined for $z > 0$ by $W_{\alpha,+}(z) = (W_0(\alpha z^\alpha) / \alpha)^{1/\alpha}$
and extended by $0$ on $(-\infty, 0]$. -/
def powerLambertWRising (α z : ℝ) : ℝ := if 0 < z then (lambertW (α * z ^ α) / α) ^ (1 / α) else 0

/-- Definitional unfolding of `Real.powerLambertWRising`. -/
theorem powerLambertWRising_def (α z : ℝ) :
    powerLambertWRising α z = if 0 < z then (lambertW (α * z ^ α) / α) ^ (1 / α) else 0 := by rfl

/-- At $z = 0$, the rising branch vanishes: $W_{\alpha,+}(0) = 0$. -/
@[simp, grind =]
theorem powerLambertWRising_zero (α : ℝ) : powerLambertWRising α 0 = 0 := by
  simp [powerLambertWRising]

/-- On $(-\infty, 0]$, `powerLambertWRising α z = 0`. -/
theorem powerLambertWRising_of_nonpos {α z : ℝ} (hz : z ≤ 0) : powerLambertWRising α z = 0 := by
  simp [powerLambertWRising, not_lt.mpr hz]

/-- Uniform representation $W_{\alpha,+}(z) = (W_0(\alpha z^\alpha) / \alpha)^{1/\alpha}$ on
$[0, \infty)$ for $\alpha > 0$. -/
theorem powerLambertWRising_eq_rpow_lambertW {α z : ℝ} (hα : 0 < α) (hz : 0 ≤ z) :
    powerLambertWRising α z = (lambertW (α * z ^ α) / α) ^ (1 / α) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · rw [powerLambertWRising_zero, zero_rpow hα.ne', mul_zero, lambertW_zero, zero_div,
      zero_rpow (one_div_ne_zero hα.ne')]
  · simp [powerLambertWRising, hz_pos]

/-- Power identity $W_{\alpha,+}(z)^\alpha = W_0(\alpha z^\alpha) / \alpha$ for $z \ge 0$. -/
theorem powerLambertWRising_rpow {α z : ℝ} (hα : 0 < α) (hz : 0 ≤ z) :
    (powerLambertWRising α z) ^ α = lambertW (α * z ^ α) / α := by
  rw [powerLambertWRising_eq_rpow_lambertW hα hz]
  exact one_div_rpow_cancel hα (div_nonneg (lambertW_nonneg (mul_nonneg hα.le (rpow_nonneg hz α)))
    hα.le)

/-- Nonnegativity of `powerLambertWRising α z` for $\alpha > 0$ and all $z \in \mathbb{R}$. -/
theorem powerLambertWRising_nonneg {α z : ℝ} (hα : 0 < α) : 0 ≤ powerLambertWRising α z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [powerLambertWRising_of_nonpos hz]
  · rw [powerLambertWRising_eq_rpow_lambertW hα hz.le]
    exact rpow_nonneg (div_nonneg (lambertW_nonneg (mul_nonneg hα.le (rpow_nonneg hz.le α))) hα.le)
      _

/-- Strict positivity of `powerLambertWRising α z` for $\alpha > 0$ and $z > 0$. -/
theorem powerLambertWRising_pos {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    0 < powerLambertWRising α z := by
  rw [powerLambertWRising_eq_rpow_lambertW hα hz.le]
  exact rpow_pos_of_pos (div_pos (lambertW_pos (mul_pos hα (rpow_pos_of_pos hz α))) hα) _

/-- Right-inverse identity $W_{\alpha,+}(z) e^{W_{\alpha,+}(z)^\alpha} = z$ for $z \ge 0$. -/
theorem powerLambertWRising_mul_exp_rpow {α z : ℝ} (hα : 0 < α) (hz : 0 ≤ z) :
    powerLambertWRising α z * exp ((powerLambertWRising α z) ^ α) = z := by
  have hw_nn : 0 ≤ powerLambertWRising α z := powerLambertWRising_nonneg hα
  have harg_ge : -exp (-1) ≤ α * z ^ α :=
    (neg_lt_zero.mpr (exp_pos (-1))).le.trans (mul_nonneg hα.le (rpow_nonneg hz α))
  refine eq_of_rpow_eq hα (mul_nonneg hw_nn (exp_nonneg _)) hz ?_
  rw [mul_exp_rpow_pow hw_nn, powerLambertWRising_rpow hα hz, mul_div_cancel₀ _ hα.ne']
  have hW := lambertW_mul_exp harg_ge
  calc (lambertW (α * z ^ α) / α) * exp (lambertW (α * z ^ α))
      = (lambertW (α * z ^ α) * exp (lambertW (α * z ^ α))) / α := by ring
    _ = (α * z ^ α) / α := by rw [hW]
    _ = z ^ α := mul_div_cancel_left₀ _ hα.ne'

/-- Strict monotonicity of $w \mapsto w e^{w^\alpha}$ on $[0, \infty)$ for $\alpha > 0$. -/
theorem strictMonoOn_mul_exp_rpow {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (fun w : ℝ ↦ w * exp (w ^ α)) (Ici 0) := fun _ hw₁ _ hw₂ hlt ↦
  (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (strictMonoOn_rpow_Ici_of_exponent_pos hα hw₁ hw₂ hlt).le) hw₁).trans_lt
    (mul_lt_mul_of_pos_right hlt (exp_pos _))

/-- Left-inverse identity $W_{\alpha,+}(w e^{w^\alpha}) = w$ for $w \ge 0$. -/
theorem powerLambertWRising_mul_exp_rpow_self {α w : ℝ} (hα : 0 < α) (hw : 0 ≤ w) :
    powerLambertWRising α (w * exp (w ^ α)) = w :=
  (strictMonoOn_mul_exp_rpow hα).injOn (powerLambertWRising_nonneg hα) hw
    (powerLambertWRising_mul_exp_rpow hα (mul_nonneg hw (exp_nonneg _)))

/-- Characterization $W_{\alpha,+}(z) = w \iff w e^{w^\alpha} = z$ for $z, w \ge 0$. -/
theorem powerLambertWRising_eq_iff {α z w : ℝ} (hα : 0 < α) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    powerLambertWRising α z = w ↔ w * exp (w ^ α) = z :=
  ⟨fun h ↦ h ▸ powerLambertWRising_mul_exp_rpow hα hz,
    fun h ↦ h ▸ powerLambertWRising_mul_exp_rpow_self hα hw⟩

/-- The rising branch $W_{\alpha,+}$ is strictly increasing on $[0, \infty)$. -/
theorem powerLambertWRising_strictMonoOn {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (powerLambertWRising α) (Ici 0) := by
  intro z₁ hz₁ z₂ hz₂ hlt; by_contra hge; push Not at hge
  have hmono := (strictMonoOn_mul_exp_rpow hα).monotoneOn
    (powerLambertWRising_nonneg hα) (powerLambertWRising_nonneg hα) hge
  rw [powerLambertWRising_mul_exp_rpow hα hz₂, powerLambertWRising_mul_exp_rpow hα hz₁] at hmono
  linarith

/-- The rising branch $W_{\alpha,+}$ is monotone on $[0, \infty)$. -/
theorem powerLambertWRising_monoOn {α : ℝ} (hα : 0 < α) :
    MonotoneOn (powerLambertWRising α) (Ici 0) := (powerLambertWRising_strictMonoOn hα).monotoneOn

/-- The rising branch $W_{\alpha,+}$ is continuous on $[0, \infty)$. -/
theorem continuousOn_powerLambertWRising {α : ℝ} (hα : 0 < α) :
    ContinuousOn (powerLambertWRising α) (Ici 0) := by
  have harg : Continuous (fun z : ℝ ↦ α * z ^ α) :=
    continuous_const.mul (continuous_rpow_const hα.le)
  have hmaps : MapsTo (fun z : ℝ ↦ α * z ^ α) (Ici 0) (Ici (-exp (-1))) := fun z hz ↦
    (neg_lt_zero.mpr (exp_pos (-1))).le.trans (mul_nonneg hα.le (rpow_nonneg hz α))
  exact ((continuous_rpow_const (one_div_nonneg.mpr hα.le)).comp_continuousOn
    ((continuousOn_lambertW.comp harg.continuousOn hmaps).div_const α)).congr fun z hz ↦
      powerLambertWRising_eq_rpow_lambertW hα hz

/-- The rising branch $W_{\alpha,+}(z)$ tends to $+\infty$ as $z \to +\infty$. -/
theorem tendsto_powerLambertWRising_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (powerLambertWRising α) atTop atTop := by
  refine ((tendsto_rpow_atTop (one_div_pos.mpr hα)).comp ((tendsto_lambertW_atTop.comp
    (Tendsto.const_mul_atTop hα (tendsto_rpow_atTop hα))).atTop_div_const hα)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
  exact (powerLambertWRising_eq_rpow_lambertW hα hz).symm

/-- Strict differentiability of `powerLambertWRising α` on $(0, \infty)$:
$W_{\alpha,+}'(z) = \frac{W_{\alpha,+}(z)}{z (1 + \alpha W_{\alpha,+}(z)^\alpha)}$. -/
theorem hasStrictDerivAt_powerLambertWRising {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    HasStrictDerivAt (powerLambertWRising α)
      (powerLambertWRising α z / (z * (1 + α * (powerLambertWRising α z) ^ α))) z := by
  set w : ℝ := powerLambertWRising α z
  have hw_pos : 0 < w := powerLambertWRising_pos hα hz
  have h1_pos : 0 < 1 + α * w ^ α := by linarith [mul_pos hα (rpow_pos_of_pos hw_pos α)]
  have hf' : (1 + α * w ^ α) * exp (w ^ α) ≠ 0 := mul_ne_zero h1_pos.ne' (exp_ne_zero _)
  have hcont : ContinuousAt (powerLambertWRising α) z :=
    (continuousOn_powerLambertWRising hα).continuousAt (Ici_mem_nhds hz)
  have hfg : ∀ᶠ y in 𝓝 z, powerLambertWRising α y * exp ((powerLambertWRising α y) ^ α) = y :=
    eventually_of_mem (Ici_mem_nhds hz) fun y hy ↦ powerLambertWRising_mul_exp_rpow hα hy
  refine ((hasStrictDerivAt_mul_exp_rpow hw_pos α).of_local_left_inverse hcont hf'
    hfg).congr_deriv ?_
  have hmul : w * exp (w ^ α) = z := powerLambertWRising_mul_exp_rpow hα hz.le
  field_simp [hz.ne', hw_pos.ne', h1_pos.ne', exp_ne_zero]; linarith

/-- Differentiability of `powerLambertWRising α` at every $z > 0$. -/
theorem hasDerivAt_powerLambertWRising {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    HasDerivAt (powerLambertWRising α)
      (powerLambertWRising α z / (z * (1 + α * (powerLambertWRising α z) ^ α))) z :=
  (hasStrictDerivAt_powerLambertWRising hα hz).hasDerivAt

/-- Derivative formula for `powerLambertWRising α` on $(0, \infty)$. -/
theorem deriv_powerLambertWRising {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    deriv (powerLambertWRising α) z =
      powerLambertWRising α z / (z * (1 + α * (powerLambertWRising α z) ^ α)) :=
  (hasDerivAt_powerLambertWRising hα hz).deriv

/-- Bridge at $\alpha = 1$: for $z \ge 0$, $W_{1,+}(z) = W_0(z)$. -/
theorem powerLambertWRising_one_eq {z : ℝ} (hz : 0 ≤ z) :
    powerLambertWRising 1 z = lambertW z := by
  rw [powerLambertWRising_eq_rpow_lambertW zero_lt_one hz, rpow_one, one_mul, div_one, div_one,
    rpow_one]

end Real
