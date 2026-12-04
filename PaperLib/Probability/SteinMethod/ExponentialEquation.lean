module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Stein Equation, Magic-Factor Regularity, and Reflected Wasserstein Bounds

Univariate Stein's method for exponential approximation on `[0, ∞)` associated with the
drift-diffusion generator `(1 / 2) * σ² * f''(x) - θ * f'(x)` (`σ², θ > 0`, rate
`λ = 2 * θ / σ² > 0`), canonical globally `C²(ℝ)` Stein solutions via clamped difference-quotient
integrals, global magic-factor derivative and growth bounds, integral Taylor remainder estimates,
Neumann boundary characterization of `ProbabilityTheory.expMeasure`, and quantitative
`1`-Wasserstein (`TauCeti.wassersteinEDist 1`) exponential approximation bounds for stationary
reflected increments `Q⁺ = Q + D + U`.

## Main declarations

* `ProbabilityTheory.expSteinOp`, `ProbabilityTheory.expSteinTailDeriv`,
  `ProbabilityTheory.expSteinSecondDeriv`, `ProbabilityTheory.expSteinFirstDeriv`,
  `ProbabilityTheory.expSteinSol`: exponential Stein differential operator, tail first-derivative
  kernel, clamped second-derivative kernel, and canonical globally `C²` Stein solution.
* `ProbabilityTheory.contDiff_two_expSteinSol`,
  `ProbabilityTheory.expSteinFirstDeriv_eq_expSteinTailDeriv`,
  `ProbabilityTheory.expSteinOp_expSteinSol_of_lipschitzWith`,
  `ProbabilityTheory.expSteinOp_expSteinSol`: global `C²(ℝ)` smoothness, tail-kernel agreement on
  `[0, ∞)`, and exact Stein ODE on `[0, ∞)`.
* `ProbabilityTheory.abs_deriv_deriv_expSteinSol_le`,
  `ProbabilityTheory.abs_deriv_deriv_expSteinSol_sub_le`,
  `ProbabilityTheory.abs_deriv_expSteinSol_le`,
  `ProbabilityTheory.abs_expSteinSol_le`,
  `ProbabilityTheory.abs_sub_taylor_two_le`,
  `ProbabilityTheory.abs_sub_sub_deriv_add_mul_le`: global magic-factor bounds and integral Taylor
  remainder inequalities.
* `ProbabilityTheory.integral_expSteinOp_expMeasure_eq_neg_mul_deriv_zero`,
  `ProbabilityTheory.integral_expSteinOp_expMeasure_of_deriv_zero`,
  `ProbabilityTheory.integral_expSteinOp_id_expMeasure`,
  `ProbabilityTheory.SatisfiesExpStein`,
  `ProbabilityTheory.eq_expMeasure_iff_satisfiesExpStein`: Neumann boundary expectation formula,
  boundary-condition sharpness, and Stein characterization of `expMeasure`.
* `ProbabilityTheory.abs_integral_sub_expMeasure_le_of_reflected`,
  `ProbabilityTheory.wassersteinEDist_one_map_expMeasure_le_of_reflected`,
  `ProbabilityTheory.wassersteinEDist_one_map_const_mul_expMeasure_le_of_reflected`,
  `ProbabilityTheory.wassersteinEDist_one_map_const_mul_expMeasure_le_of_reflected_variance`:
  quantitative `1`-Lipschitz and `1`-Wasserstein exponential approximation bounds for stationary
  reflected steps.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Exponential Stein Operator and Canonical Globally `C²` Solution -/

section Definitions

/-- The exponential Stein differential operator
`(𝒜_{σ², θ}^{\mathrm{exp}} f)(x) = (1 / 2) * σ² * f''(x) - θ * f'(x)` associated with the
exponential law `expMeasure (2 * θ / σ²)`. -/
def expSteinOp (σ_sq θ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / 2) * σ_sq * deriv (deriv f) x - θ * deriv f x

/-- Definitional equation for `expSteinOp`. -/
lemma expSteinOp_def (σ_sq θ : ℝ) (f : ℝ → ℝ) :
    expSteinOp σ_sq θ f = fun x ↦ (1 / 2) * σ_sq * deriv (deriv f) x - θ * deriv f x := rfl

/-- Pointwise evaluation of `expSteinOp σ_sq θ f` at `x : ℝ`. -/
@[simp, grind =] theorem expSteinOp_apply (σ_sq θ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    expSteinOp σ_sq θ f x = (1 / 2) * σ_sq * deriv (deriv f) x - θ * deriv f x := rfl

/-- The exponential Stein operator annihilates constant functions. -/
@[simp] theorem expSteinOp_const (σ_sq θ c : ℝ) :
    expSteinOp σ_sq θ (fun _ ↦ c) = 0 := by
  ext x; simp [expSteinOp_apply]

/-- The exponential Stein operator annihilates the zero function. -/
@[simp] theorem expSteinOp_zero (σ_sq θ : ℝ) :
    expSteinOp σ_sq θ 0 = 0 := by
  ext x; simp [expSteinOp_apply]

/-- Action of `expSteinOp σ_sq θ` on `id`: `(𝒜_{σ², θ}^{\mathrm{exp}} id)(x) = -θ`. -/
@[simp] theorem expSteinOp_id (σ_sq θ : ℝ) :
    expSteinOp σ_sq θ id = fun _ ↦ -θ := by
  ext x; simp [expSteinOp_apply]

/-- Scalar-multiplication linearity of `expSteinOp`. -/
theorem expSteinOp_const_mul (σ_sq θ c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    expSteinOp σ_sq θ (fun y ↦ c * f y) x = c * expSteinOp σ_sq θ f x := by
  have hd : deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y := by
    ext y; exact deriv_const_mul_field c
  simp only [expSteinOp_apply, hd, deriv_const_mul_field]; ring

/-- Negation linearity of `expSteinOp`. -/
theorem expSteinOp_neg (σ_sq θ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    expSteinOp σ_sq θ (-f) x = -expSteinOp σ_sq θ f x := by
  simpa using expSteinOp_const_mul σ_sq θ (-1) f x

/-- Additivity of `expSteinOp` on `C²` functions. -/
theorem expSteinOp_add (σ_sq θ : ℝ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    expSteinOp σ_sq θ (f + g) x = expSteinOp σ_sq θ f x + expSteinOp σ_sq θ g x := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdg : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hddf : Differentiable ℝ (deriv f) :=
    (contDiff_succ_iff_deriv.mp hf).2.2.differentiable one_ne_zero
  have hddg : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.mp hg).2.2.differentiable one_ne_zero
  have hd1 : deriv (f + g) = deriv f + deriv g := by
    ext y; exact deriv_add (hdf y) (hdg y)
  simp only [expSteinOp_apply, hd1, Pi.add_apply, deriv_add (hddf x) (hddg x)]; ring

/-- Tail first-derivative kernel
`g_h(x) = -(2 / σ²) * exp (λ x) * ∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure λ) * exp (-λ u)`
with rate `λ = 2 * θ / σ²`. -/
def expSteinTailDeriv (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(2 / σ_sq) * exp ((2 * θ / σ_sq) * x) *
    ∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure (2 * θ / σ_sq)) * exp (-(2 * θ / σ_sq) * u)

/-- Definitional equation for `expSteinTailDeriv`. -/
lemma expSteinTailDeriv_def (σ_sq θ : ℝ) (h : ℝ → ℝ) :
    expSteinTailDeriv σ_sq θ h = fun x ↦
      -(2 / σ_sq) * exp ((2 * θ / σ_sq) * x) *
        ∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure (2 * θ / σ_sq)) *
          exp (-(2 * θ / σ_sq) * u) := rfl

/-- Pointwise evaluation of `expSteinTailDeriv σ_sq θ h` at `x : ℝ`. -/
@[simp, grind =] theorem expSteinTailDeriv_apply (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    expSteinTailDeriv σ_sq θ h x =
      -(2 / σ_sq) * exp ((2 * θ / σ_sq) * x) *
        ∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure (2 * θ / σ_sq)) *
          exp (-(2 * θ / σ_sq) * u) := rfl

/-- Clamped difference-quotient second-derivative kernel
`w_h(x) = -(2 * λ / σ²) * ∫ s in Ioi 0, (h (max x 0 + s) - h (max x 0)) * exp (-λ s)`
with rate `λ = 2 * θ / σ²`. -/
def expSteinSecondDeriv (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(2 * (2 * θ / σ_sq) / σ_sq) *
    ∫ s in Ioi (0 : ℝ), (h (max x 0 + s) - h (max x 0)) * exp (-(2 * θ / σ_sq) * s)

/-- Definitional equation for `expSteinSecondDeriv`. -/
lemma expSteinSecondDeriv_def (σ_sq θ : ℝ) (h : ℝ → ℝ) :
    expSteinSecondDeriv σ_sq θ h = fun x ↦
      -(2 * (2 * θ / σ_sq) / σ_sq) *
        ∫ s in Ioi (0 : ℝ), (h (max x 0 + s) - h (max x 0)) * exp (-(2 * θ / σ_sq) * s) := rfl

/-- Pointwise evaluation of `expSteinSecondDeriv σ_sq θ h` at `x : ℝ`. -/
@[simp, grind =] theorem expSteinSecondDeriv_apply (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    expSteinSecondDeriv σ_sq θ h x =
      -(2 * (2 * θ / σ_sq) / σ_sq) *
        ∫ s in Ioi (0 : ℝ), (h (max x 0 + s) - h (max x 0)) * exp (-(2 * θ / σ_sq) * s) := rfl

/-- On `(-∞, 0]`, `expSteinSecondDeriv` is constant and equal to its value at `0`. -/
theorem expSteinSecondDeriv_of_nonpos (σ_sq θ : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    expSteinSecondDeriv σ_sq θ h x = expSteinSecondDeriv σ_sq θ h 0 := by
  simp [expSteinSecondDeriv_apply, max_eq_right hx]

/-- On `[0, ∞)`, `expSteinSecondDeriv` drops the `max · 0` clamp. -/
theorem expSteinSecondDeriv_of_nonneg (σ_sq θ : ℝ) (h : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    expSteinSecondDeriv σ_sq θ h x =
      -(2 * (2 * θ / σ_sq) / σ_sq) *
        ∫ s in Ioi (0 : ℝ), (h (x + s) - h x) * exp (-(2 * θ / σ_sq) * s) := by
  simp [expSteinSecondDeriv_apply, max_eq_left hx]

/-- Constant test functions have identically vanishing `expSteinSecondDeriv`. -/
@[simp] theorem expSteinSecondDeriv_const (σ_sq θ c : ℝ) :
    expSteinSecondDeriv σ_sq θ (fun _ ↦ c) = 0 := by
  ext x; simp [expSteinSecondDeriv_apply]

/-- Canonical first-derivative profile `v_h(x) = ∫ t in 0..x, w_h(t)` of the exponential Stein
solution. -/
def expSteinFirstDeriv (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, expSteinSecondDeriv σ_sq θ h t

/-- Definitional equation for `expSteinFirstDeriv`. -/
lemma expSteinFirstDeriv_def (σ_sq θ : ℝ) (h : ℝ → ℝ) :
    expSteinFirstDeriv σ_sq θ h = fun x ↦ ∫ t in (0 : ℝ)..x, expSteinSecondDeriv σ_sq θ h t := rfl

/-- Pointwise evaluation of `expSteinFirstDeriv σ_sq θ h` at `x : ℝ`. -/
@[simp, grind =] theorem expSteinFirstDeriv_apply (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    expSteinFirstDeriv σ_sq θ h x = ∫ t in (0 : ℝ)..x, expSteinSecondDeriv σ_sq θ h t := rfl

/-- Neumann boundary condition `v_h(0) = 0` at the origin. -/
theorem expSteinFirstDeriv_zero_right (σ_sq θ : ℝ) (h : ℝ → ℝ) :
    expSteinFirstDeriv σ_sq θ h 0 = 0 := by
  simp [expSteinFirstDeriv_apply]

/-- Constant test functions have identically vanishing `expSteinFirstDeriv`. -/
@[simp] theorem expSteinFirstDeriv_const (σ_sq θ c : ℝ) :
    expSteinFirstDeriv σ_sq θ (fun _ ↦ c) = 0 := by
  ext x; simp [expSteinFirstDeriv_apply]

/-- Canonical globally `C²` exponential Stein solution `f_h(x) = ∫ t in 0..x, v_h(t)` normalized by
`f_h(0) = f_h'(0) = 0`. -/
def expSteinSol (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, expSteinFirstDeriv σ_sq θ h t

/-- Definitional equation for `expSteinSol`. -/
lemma expSteinSol_def (σ_sq θ : ℝ) (h : ℝ → ℝ) :
    expSteinSol σ_sq θ h = fun x ↦ ∫ t in (0 : ℝ)..x, expSteinFirstDeriv σ_sq θ h t := rfl

/-- Pointwise evaluation of `expSteinSol σ_sq θ h` at `x : ℝ`. -/
@[simp, grind =] theorem expSteinSol_apply (σ_sq θ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    expSteinSol σ_sq θ h x = ∫ t in (0 : ℝ)..x, expSteinFirstDeriv σ_sq θ h t := rfl

/-- Basepoint normalization `f_h(0) = 0`. -/
theorem expSteinSol_zero_right (σ_sq θ : ℝ) (h : ℝ → ℝ) :
    expSteinSol σ_sq θ h 0 = 0 := by
  simp [expSteinSol_apply]

/-- Constant test functions have identically vanishing `expSteinSol`. -/
@[simp] theorem expSteinSol_const (σ_sq θ c : ℝ) :
    expSteinSol σ_sq θ (fun _ ↦ c) = 0 := by
  ext x; simp [expSteinSol_apply]

end Definitions

/-! ### 2. Exponential Tail Integrals, Magic-Factor Regularity, and Exact ODE -/

section ODERegularity

private lemma integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ exp (-r * u)) (Ioi 0) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const 1)
  refine (h1.const_mul r⁻¹).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
  simp only [smul_eq_mul, neg_mul]; field_simp [hr.ne']

private lemma setIntegral_exp_neg_mul_Ioi_zero {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), exp (-r * u) = r⁻¹ := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have h1 : ∫ u : ℝ, (1 : ℝ) ∂expMeasure r = 1 := by simp [probReal_univ]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at h1
  have hpull : (∫ u in Ioi (0 : ℝ), (r * exp (-(r * u))) • (1 : ℝ)) =
      r * ∫ u in Ioi (0 : ℝ), exp (-r * u) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [smul_eq_mul]
  rw [hpull] at h1; exact eq_inv_of_mul_eq_one_right h1

private lemma integrableOn_mul_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ u * exp (-r * u)) (Ioi 0) := by
  have hid : Integrable (fun u : ℝ ↦ u) (expMeasure r) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr 1
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
    (fun u : ℝ ↦ u)).mp hid
  refine (h1.const_mul r⁻¹).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
  simp only [smul_eq_mul, neg_mul]; field_simp [hr.ne']

private lemma setIntegral_mul_exp_neg_mul_Ioi_zero {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (0 : ℝ), u * exp (-r * u) = 1 / r ^ 2 := by
  have h1 := TauCeti.Probability.integral_id_expMeasure hr
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at h1
  have hpull : (∫ u in Ioi (0 : ℝ), (r * exp (-(r * u))) • u) =
      r * ∫ u in Ioi (0 : ℝ), u * exp (-r * u) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [smul_eq_mul]; ring
  rw [hpull] at h1
  have h2 : ∫ u in Ioi (0 : ℝ), u * exp (-r * u) = r⁻¹ * r⁻¹ := by
    calc ∫ u in Ioi (0 : ℝ), u * exp (-r * u)
        = r⁻¹ * (r * ∫ u in Ioi (0 : ℝ), u * exp (-r * u)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      _ = r⁻¹ * r⁻¹ := by rw [h1]
  rw [h2]; field_simp [hr.ne']

private lemma setIntegral_Ioi_add_right (φ : ℝ → ℝ) (z : ℝ) :
    ∫ s in Ioi (0 : ℝ), φ (z + s) = ∫ u in Ioi z, φ u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_left_eq_self (fun u ↦ (Ioi z).indicator φ u) z]
  congr 1; ext s
  by_cases hs : 0 < s
  · have hzs : z < z + s := lt_add_of_pos_right z hs
    simp [indicator_of_mem (mem_Ioi.mpr hs), indicator_of_mem (mem_Ioi.mpr hzs)]
  · have hzs : ¬ z < z + s := by linarith
    simp [indicator_of_notMem (show s ∉ Ioi (0 : ℝ) from hs),
      indicator_of_notMem (show z + s ∉ Ioi z from hzs)]

/-- Every `L`-Lipschitz function on `ℝ` is integrable under `expMeasure r` for `0 < r`. -/
theorem integrable_expMeasure_of_lipschitzWith {r : ℝ} (hr : 0 < r) {L : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith L h) : Integrable h (expMeasure r) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hid : Integrable (fun u : ℝ ↦ |u|) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).norm.congr (ae_of_all _ fun u ↦ by simp)
  refine ((integrable_const |h 0|).add (hid.const_mul (L : ℝ))).mono'
    hh.continuous.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  have hlip := hh.dist_le_mul u 0
  simp only [Real.dist_eq, sub_zero, Pi.add_apply, Real.norm_eq_abs] at hlip ⊢
  linarith [abs_sub_abs_le_abs_sub (h u) (h 0)]

private lemma integrableOn_centered_exp_Ioi {r : ℝ} (hr : 0 < r) {h : ℝ → ℝ}
    (hh : Integrable h (expMeasure r)) :
    IntegrableOn (fun u ↦ (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) (Ioi 0) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hsub : Integrable (fun u ↦ h u - ∫ v, h v ∂expMeasure r) (expMeasure r) :=
    hh.sub (integrable_const _)
  have h1 := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr _).mp hsub
  refine (h1.const_mul r⁻¹).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
  simp only [smul_eq_mul, neg_mul]; field_simp [hr.ne']

/-- Lower-interval `(0, x]` representation of `expSteinTailDeriv` for `x ≥ 0` and
`expMeasure`-integrable `h`. -/
theorem expSteinTailDeriv_eq_setIntegral_Ioc {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : Integrable h (expMeasure (2 * θ / σ_sq))) {x : ℝ} (hx : 0 ≤ x) :
    expSteinTailDeriv σ_sq θ h x =
      (2 / σ_sq) * exp ((2 * θ / σ_sq) * x) *
        ∫ u in Ioc 0 x, (h u - ∫ v, h v ∂expMeasure (2 * θ / σ_sq)) *
          exp (-(2 * θ / σ_sq) * u) := by
  set r := 2 * θ / σ_sq
  have hr : 0 < r := div_pos (mul_pos two_pos hθ) hσ
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hint : IntegrableOn (fun u ↦ (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) (Ioi 0) :=
    integrableOn_centered_exp_Ioi hr hh
  have hzero_exp : ∫ u, (h u - ∫ v, h v ∂expMeasure r) ∂expMeasure r = 0 := by
    rw [integral_sub hh (integrable_const _), integral_const]; simp [probReal_univ]
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr] at hzero_exp
  have hpull : (∫ u in Ioi (0 : ℝ),
      (r * exp (-(r * u))) • (h u - ∫ v, h v ∂expMeasure r)) =
      r * ∫ u in Ioi (0 : ℝ), (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp [smul_eq_mul]; ring
  rw [hpull, mul_eq_zero, or_iff_right hr.ne'] at hzero_exp
  have hsplit : (∫ u in Ioc 0 x, (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) +
      (∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) = 0 := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hx)),
      Ioc_union_Ioi_eq_Ioi hx, hzero_exp]
  have hneg : (∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) =
      -(∫ u in Ioc 0 x, (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) := by linarith
  simp only [expSteinTailDeriv_apply]
  change -(2 / σ_sq) * exp (r * x) *
      (∫ u in Ioi x, (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)) =
    2 / σ_sq * exp (r * x) *
      ∫ u in Ioc 0 x, (h u - ∫ v, h v ∂expMeasure r) * exp (-r * u)
  rw [hneg]; ring

/-- At `x = 0`, `expSteinTailDeriv σ_sq θ h 0 = 0` for `expMeasure`-integrable `h`. -/
theorem expSteinTailDeriv_zero_right {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : Integrable h (expMeasure (2 * θ / σ_sq))) :
    expSteinTailDeriv σ_sq θ h 0 = 0 := by
  rw [expSteinTailDeriv_eq_setIntegral_Ioc hσ hθ hh le_rfl]; simp

private lemma integrableOn_diff_exp_Ioi {r : ℝ} (hr : 0 < r) {L : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith L h) (z : ℝ) :
    IntegrableOn (fun s : ℝ ↦ (h (z + s) - h z) * exp (-r * s)) (Ioi 0) := by
  refine ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul (L : ℝ)).mono'
    (((hh.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦ ?_)
  have hs_pos : 0 < s := mem_Ioi.mp hs
  have hlip := hh.dist_le_mul (z + s) z
  simp only [Real.dist_eq, add_sub_cancel_left] at hlip
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hs_pos] at *
  calc |h (z + s) - h z| * exp (-r * s)
      ≤ ((L : ℝ) * s) * exp (-r * s) := mul_le_mul_of_nonneg_right hlip (Real.exp_pos _).le
    _ = (L : ℝ) * (s * exp (-r * s)) := by ring

/-- Global magic-factor bound `|w_h(x)| ≤ L / θ` on `expSteinSecondDeriv` for `L`-Lipschitz `h`. -/
theorem abs_expSteinSecondDeriv_le_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x : ℝ) :
    |expSteinSecondDeriv σ_sq θ h x| ≤ (L : ℝ) / θ := by
  set r := 2 * θ / σ_sq
  have hr : 0 < r := div_pos (mul_pos two_pos hθ) hσ
  have hc_pos : 0 ≤ 2 * r / σ_sq := by positivity
  simp only [expSteinSecondDeriv_apply]
  change |-(2 * r / σ_sq) * ∫ s in Ioi (0 : ℝ),
      (h (max x 0 + s) - h (max x 0)) * exp (-r * s)| ≤ (L : ℝ) / θ
  rw [abs_mul, abs_neg, abs_of_nonneg hc_pos]
  have hint_bound : |∫ s in Ioi (0 : ℝ), (h (max x 0 + s) - h (max x 0)) * exp (-r * s)| ≤
      (L : ℝ) * (1 / r ^ 2) := by
    calc |∫ s in Ioi (0 : ℝ), (h (max x 0 + s) - h (max x 0)) * exp (-r * s)|
        ≤ ∫ s in Ioi (0 : ℝ), |(h (max x 0 + s) - h (max x 0)) * exp (-r * s)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi (0 : ℝ), (L : ℝ) * (s * exp (-r * s)) := by
          refine setIntegral_mono_on (integrableOn_diff_exp_Ioi hr hh (max x 0)).norm
            ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul (L : ℝ)) measurableSet_Ioi
            fun s hs ↦ ?_
          have hlip := hh.dist_le_mul (max x 0 + s) (max x 0)
          simp only [Real.dist_eq, add_sub_cancel_left, abs_of_pos (mem_Ioi.mp hs)] at hlip
          rw [abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hlip (Real.exp_pos _).le
      _ = (L : ℝ) * (1 / r ^ 2) := by
          rw [integral_const_mul, setIntegral_mul_exp_neg_mul_Ioi_zero hr]
  calc (2 * r / σ_sq) * |∫ s in Ioi (0 : ℝ), (h (max x 0 + s) - h (max x 0)) * exp (-r * s)|
      ≤ (2 * r / σ_sq) * ((L : ℝ) * (1 / r ^ 2)) := mul_le_mul_of_nonneg_left hint_bound hc_pos
    _ = (L : ℝ) / θ := by dsimp only [r]; field_simp [hσ.ne', hθ.ne']

/-- Global Lipschitz bound `|w_h(x) - w_h(y)| ≤ (4 * L / σ²) * |x - y|` on `expSteinSecondDeriv`
for `L`-Lipschitz `h`. -/
theorem abs_expSteinSecondDeriv_sub_le_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x y : ℝ) :
    |expSteinSecondDeriv σ_sq θ h x - expSteinSecondDeriv σ_sq θ h y| ≤
      (4 * (L : ℝ) / σ_sq) * |x - y| := by
  set r := 2 * θ / σ_sq
  have hr : 0 < r := div_pos (mul_pos two_pos hθ) hσ
  have hc_pos : 0 ≤ 2 * r / σ_sq := by positivity
  have hsub : expSteinSecondDeriv σ_sq θ h x - expSteinSecondDeriv σ_sq θ h y =
      -(2 * r / σ_sq) * ∫ s in Ioi (0 : ℝ),
        ((h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))) * exp (-r * s) := by
    simp only [expSteinSecondDeriv_apply]
    change -(2 * r / σ_sq) * (∫ s in Ioi (0 : ℝ),
          (h (max x 0 + s) - h (max x 0)) * exp (-r * s)) -
        -(2 * r / σ_sq) * (∫ s in Ioi (0 : ℝ),
          (h (max y 0 + s) - h (max y 0)) * exp (-r * s)) = _
    rw [← mul_sub, ← integral_sub (integrableOn_diff_exp_Ioi hr hh (max x 0))
      (integrableOn_diff_exp_Ioi hr hh (max y 0))]
    congr 1; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
  rw [hsub, abs_mul, abs_neg, abs_of_nonneg hc_pos]
  have hmax_le : |max x 0 - max y 0| ≤ |x - y| := by
    simpa [Real.dist_eq] using (LipschitzWith.id.max_const 0).dist_le_mul x y
  have hint_diff : IntegrableOn (fun s : ℝ ↦
      ((h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))) * exp (-r * s))
      (Ioi 0) :=
    ((integrableOn_diff_exp_Ioi hr hh (max x 0)).sub
      (integrableOn_diff_exp_Ioi hr hh (max y 0))).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by simp only [Pi.sub_apply]; ring)
  have hint_bound : |∫ s in Ioi (0 : ℝ),
      ((h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))) * exp (-r * s)| ≤
      (2 * (L : ℝ) * |x - y|) * r⁻¹ := by
    calc |∫ s in Ioi (0 : ℝ),
          ((h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))) * exp (-r * s)|
        ≤ ∫ s in Ioi (0 : ℝ),
            |((h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))) * exp (-r * s)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioi (0 : ℝ), (2 * (L : ℝ) * |x - y|) * exp (-r * s) := by
          refine setIntegral_mono_on hint_diff.norm
            ((integrableOn_exp_neg_mul_Ioi hr).const_mul _) measurableSet_Ioi fun s _ ↦ ?_
          have h1 := hh.dist_le_mul (max x 0 + s) (max y 0 + s)
          have h2 := hh.dist_le_mul (max x 0) (max y 0)
          simp only [Real.dist_eq, add_sub_add_right_eq_sub] at h1 h2
          have htri : |(h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))| ≤
              2 * (L : ℝ) * |x - y| := by
            have hsplit : (h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0)) =
                (h (max x 0 + s) - h (max y 0 + s)) - (h (max x 0) - h (max y 0)) := by ring
            rw [hsplit]
            calc |(h (max x 0 + s) - h (max y 0 + s)) - (h (max x 0) - h (max y 0))|
                ≤ |h (max x 0 + s) - h (max y 0 + s)| + |h (max x 0) - h (max y 0)| := abs_sub _ _
              _ ≤ (L : ℝ) * |max x 0 - max y 0| + (L : ℝ) * |max x 0 - max y 0| := add_le_add h1 h2
              _ = 2 * (L : ℝ) * |max x 0 - max y 0| := by ring
              _ ≤ 2 * (L : ℝ) * |x - y| := mul_le_mul_of_nonneg_left hmax_le (by positivity)
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
      _ = (2 * (L : ℝ) * |x - y|) * r⁻¹ := by
          rw [integral_const_mul, setIntegral_exp_neg_mul_Ioi_zero hr]
  calc (2 * r / σ_sq) * |∫ s in Ioi (0 : ℝ),
        ((h (max x 0 + s) - h (max x 0)) - (h (max y 0 + s) - h (max y 0))) * exp (-r * s)|
      ≤ (2 * r / σ_sq) * ((2 * (L : ℝ) * |x - y|) * r⁻¹) :=
        mul_le_mul_of_nonneg_left hint_bound hc_pos
    _ = (4 * (L : ℝ) / σ_sq) * |x - y| := by field_simp [hr.ne', hσ.ne']; ring

/-- Continuity of `expSteinSecondDeriv σ_sq θ h` on `ℝ` for `L`-Lipschitz `h`. -/
theorem continuous_expSteinSecondDeriv {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    Continuous (expSteinSecondDeriv σ_sq θ h) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  let K : ℝ := 4 * (L : ℝ) / σ_sq + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |expSteinSecondDeriv σ_sq θ h y - expSteinSecondDeriv σ_sq θ h x|
      ≤ (4 * (L : ℝ) / σ_sq) * |y - x| :=
        abs_expSteinSecondDeriv_sub_le_of_lipschitzWith hσ hθ hh y x
    _ ≤ K * |y - x| := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (abs_nonneg _)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hy hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Strict derivative of `expSteinFirstDeriv` on `ℝ` for `L`-Lipschitz `h`. -/
theorem hasStrictDerivAt_expSteinFirstDeriv {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x : ℝ) :
    HasStrictDerivAt (expSteinFirstDeriv σ_sq θ h) (expSteinSecondDeriv σ_sq θ h x) x := by
  have hcont := continuous_expSteinSecondDeriv hσ hθ hh
  exact intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- Pointwise derivative `deriv (expSteinFirstDeriv σ_sq θ h) = expSteinSecondDeriv σ_sq θ h`. -/
theorem deriv_expSteinFirstDeriv {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    deriv (expSteinFirstDeriv σ_sq θ h) = expSteinSecondDeriv σ_sq θ h := by
  ext x; exact (hasStrictDerivAt_expSteinFirstDeriv hσ hθ hh x).hasDerivAt.deriv

/-- `C¹` smoothness of `expSteinFirstDeriv` on `ℝ` for `L`-Lipschitz `h`. -/
theorem contDiff_one_expSteinFirstDeriv {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    ContDiff ℝ 1 (expSteinFirstDeriv σ_sq θ h) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasStrictDerivAt_expSteinFirstDeriv hσ hθ hh x).hasDerivAt.differentiableAt, ?_⟩
  rw [deriv_expSteinFirstDeriv hσ hθ hh]; exact continuous_expSteinSecondDeriv hσ hθ hh

/-- Strict derivative of `expSteinSol` on `ℝ` for `L`-Lipschitz `h`. -/
theorem hasStrictDerivAt_expSteinSol {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x : ℝ) :
    HasStrictDerivAt (expSteinSol σ_sq θ h) (expSteinFirstDeriv σ_sq θ h x) x := by
  have hcont := (contDiff_one_expSteinFirstDeriv hσ hθ hh).continuous
  exact intervalIntegral.integral_hasStrictDerivAt_right (hcont.intervalIntegrable 0 x)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt

/-- First derivative `deriv (expSteinSol σ_sq θ h) = expSteinFirstDeriv σ_sq θ h` on `ℝ`. -/
theorem deriv_expSteinSol {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    deriv (expSteinSol σ_sq θ h) = expSteinFirstDeriv σ_sq θ h := by
  ext x; exact (hasStrictDerivAt_expSteinSol hσ hθ hh x).hasDerivAt.deriv

/-- Neumann boundary condition `deriv (expSteinSol σ_sq θ h) 0 = 0` for `L`-Lipschitz `h`. -/
theorem deriv_expSteinSol_zero {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    deriv (expSteinSol σ_sq θ h) 0 = 0 := by
  rw [deriv_expSteinSol hσ hθ hh, expSteinFirstDeriv_zero_right]

/-- Second derivative `deriv (deriv (expSteinSol σ_sq θ h)) = expSteinSecondDeriv σ_sq θ h` on
`ℝ`. -/
theorem deriv_deriv_expSteinSol {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    deriv (deriv (expSteinSol σ_sq θ h)) = expSteinSecondDeriv σ_sq θ h := by
  rw [deriv_expSteinSol hσ hθ hh, deriv_expSteinFirstDeriv hσ hθ hh]

/-- Global `C²(ℝ)` smoothness of the canonical exponential Stein solution `expSteinSol`. -/
theorem contDiff_two_expSteinSol {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) :
    ContDiff ℝ 2 (expSteinSol σ_sq θ h) := by
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x ↦ (hasStrictDerivAt_expSteinSol hσ hθ hh x).hasDerivAt.differentiableAt, by simp, ?_⟩
  rw [deriv_expSteinSol hσ hθ hh]; exact contDiff_one_expSteinFirstDeriv hσ hθ hh

/-- Global second-derivative bound `|f_h''(x)| ≤ L / θ` for `L`-Lipschitz `h`. -/
theorem abs_deriv_deriv_expSteinSol_le_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x : ℝ) :
    |deriv (deriv (expSteinSol σ_sq θ h)) x| ≤ (L : ℝ) / θ := by
  rw [deriv_deriv_expSteinSol hσ hθ hh]
  exact abs_expSteinSecondDeriv_le_of_lipschitzWith hσ hθ hh x

/-- Global second-derivative bound `|f_h''(x)| ≤ 1 / θ` for `1`-Lipschitz `h`. -/
theorem abs_deriv_deriv_expSteinSol_le {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) (x : ℝ) :
    |deriv (deriv (expSteinSol σ_sq θ h)) x| ≤ 1 / θ := by
  simpa using abs_deriv_deriv_expSteinSol_le_of_lipschitzWith hσ hθ hh x

/-- Global second-derivative Lipschitz bound `|f_h''(x) - f_h''(y)| ≤ (4 * L / σ²) * |x - y|` for
`L`-Lipschitz `h`. -/
theorem abs_deriv_deriv_expSteinSol_sub_le_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq)
    (hθ : 0 < θ) {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x y : ℝ) :
    |deriv (deriv (expSteinSol σ_sq θ h)) x - deriv (deriv (expSteinSol σ_sq θ h)) y| ≤
      (4 * (L : ℝ) / σ_sq) * |x - y| := by
  rw [deriv_deriv_expSteinSol hσ hθ hh]
  exact abs_expSteinSecondDeriv_sub_le_of_lipschitzWith hσ hθ hh x y

/-- Global second-derivative Lipschitz bound `|f_h''(x) - f_h''(y)| ≤ (4 / σ²) * |x - y|` for
`1`-Lipschitz `h`. -/
theorem abs_deriv_deriv_expSteinSol_sub_le {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) (x y : ℝ) :
    |deriv (deriv (expSteinSol σ_sq θ h)) x - deriv (deriv (expSteinSol σ_sq θ h)) y| ≤
      (4 / σ_sq) * |x - y| := by
  simpa using abs_deriv_deriv_expSteinSol_sub_le_of_lipschitzWith hσ hθ hh x y

/-- Global linear growth bound `|f_h'(x)| ≤ L * |x| / θ` on the first derivative of `expSteinSol`
for `L`-Lipschitz `h`. -/
theorem abs_deriv_expSteinSol_le_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x : ℝ) :
    |deriv (expSteinSol σ_sq θ h) x| ≤ (L : ℝ) * |x| / θ := by
  rw [deriv_expSteinSol hσ hθ hh, expSteinFirstDeriv_apply]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (C := (L : ℝ) / θ) (f := expSteinSecondDeriv σ_sq θ h) fun t _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_expSteinSecondDeriv_le_of_lipschitzWith hσ hθ hh t
  rw [Real.norm_eq_abs, sub_zero] at hbound
  exact hbound.trans_eq (by ring)

/-- Global linear growth bound `|f_h'(x)| ≤ |x| / θ` on the first derivative of `expSteinSol` for
`1`-Lipschitz `h`. -/
theorem abs_deriv_expSteinSol_le {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) (x : ℝ) :
    |deriv (expSteinSol σ_sq θ h) x| ≤ |x| / θ := by
  simpa using abs_deriv_expSteinSol_le_of_lipschitzWith hσ hθ hh x

private lemma setIntegral_diff_exp_eq {r : ℝ} (hr : 0 < r) {L : ℝ≥0} {h : ℝ → ℝ}
    (hh : LipschitzWith L h) (z h_bar : ℝ) :
    ∫ s in Ioi (0 : ℝ), (h (z + s) - h z) * exp (-r * s) =
      exp (r * z) * (∫ u in Ioi z, (h u - h_bar) * exp (-r * u)) - (h z - h_bar) * r⁻¹ := by
  have hshift : exp (r * z) * (∫ u in Ioi z, (h u - h_bar) * exp (-r * u)) =
      ∫ s in Ioi (0 : ℝ), (h (z + s) - h_bar) * exp (-r * s) := by
    rw [← setIntegral_Ioi_add_right (fun u ↦ (h u - h_bar) * exp (-r * u)) z, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hexp_s : exp (r * z) * exp (-r * (z + s)) = exp (-r * s) := by
      rw [← Real.exp_add]; congr 1; ring
    calc exp (r * z) * ((h (z + s) - h_bar) * exp (-r * (z + s)))
        = (h (z + s) - h_bar) * (exp (r * z) * exp (-r * (z + s))) := by ring
      _ = (h (z + s) - h_bar) * exp (-r * s) := by rw [hexp_s]
  have hint2 : IntegrableOn (fun s ↦ (h z - h_bar) * exp (-r * s)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hr).const_mul (h z - h_bar)
  have hint1 : IntegrableOn (fun s ↦ (h (z + s) - h_bar) * exp (-r * s)) (Ioi 0) :=
    ((integrableOn_diff_exp_Ioi hr hh z).add hint2).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun s _ ↦ by simp only [Pi.add_apply]; ring)
  calc ∫ s in Ioi (0 : ℝ), (h (z + s) - h z) * exp (-r * s)
      = ∫ s in Ioi (0 : ℝ), ((h (z + s) - h_bar) * exp (-r * s) - (h z - h_bar) * exp (-r * s)) :=
        setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by ring
    _ = (∫ s in Ioi (0 : ℝ), (h (z + s) - h_bar) * exp (-r * s)) -
          ∫ s in Ioi (0 : ℝ), (h z - h_bar) * exp (-r * s) := integral_sub hint1 hint2
    _ = exp (r * z) * (∫ u in Ioi z, (h u - h_bar) * exp (-r * u)) - (h z - h_bar) * r⁻¹ := by
        rw [← hshift, integral_const_mul, setIntegral_exp_neg_mul_Ioi_zero hr]

/-- Agreement of `expSteinFirstDeriv` with the tail integrating-factor representation
`expSteinTailDeriv` on `[0, ∞)` for `L`-Lipschitz `h`. -/
theorem expSteinFirstDeriv_eq_expSteinTailDeriv {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) {x : ℝ} (hx : 0 ≤ x) :
    expSteinFirstDeriv σ_sq θ h x = expSteinTailDeriv σ_sq θ h x := by
  set r := 2 * θ / σ_sq
  have hr : 0 < r := div_pos (mul_pos two_pos hθ) hσ
  have hh_int : Integrable h (expMeasure r) := integrable_expMeasure_of_lipschitzWith hr hh
  set h_bar := ∫ v, h v ∂expMeasure r
  let g : ℝ → ℝ := fun u ↦ (h u - h_bar) * exp (-r * u)
  have hg_cont : Continuous g :=
    (hh.continuous.sub continuous_const).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  let G : ℝ → ℝ := fun z ↦ (2 / σ_sq) * exp (r * z) * ∫ u in (0 : ℝ)..z, g u
  have hG_zero : G 0 = 0 := by simp [G]
  have hG_eq_tail : ∀ z, 0 ≤ z → G z = expSteinTailDeriv σ_sq θ h z := fun z hz ↦ by
    rw [expSteinTailDeriv_eq_setIntegral_Ioc hσ hθ hh_int hz]
    simp only [G, g, h_bar, r, intervalIntegral.integral_of_le hz]
  have hG_deriv : ∀ z, HasDerivAt G (r * G z + (2 / σ_sq) * (h z - h_bar)) z := fun z ↦ by
    have hd_exp : HasDerivAt (fun y ↦ (2 / σ_sq) * exp (r * y))
        ((2 / σ_sq) * (r * exp (r * z))) z :=
      ((((hasDerivAt_id' z).const_mul r).congr_deriv (mul_one r)).exp.const_mul
        (2 / σ_sq)).congr_deriv (by ring)
    have hd_int : HasDerivAt (fun y ↦ ∫ u in (0 : ℝ)..y, g u) (g z) z :=
      (intervalIntegral.integral_hasStrictDerivAt_right (hg_cont.intervalIntegrable 0 z)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 z)) hg_cont.continuousAt).hasDerivAt
    refine (hd_exp.mul hd_int).congr_deriv ?_
    simp only [G, g]
    have hexp_cancel : exp (r * z) * exp (-r * z) = 1 := by rw [← Real.exp_add]; simp
    calc (2 / σ_sq) * (r * exp (r * z)) * (∫ u in (0 : ℝ)..z, (h u - h_bar) * exp (-r * u)) +
          (2 / σ_sq) * exp (r * z) * ((h z - h_bar) * exp (-r * z))
        = r * ((2 / σ_sq) * exp (r * z) * ∫ u in (0 : ℝ)..z, (h u - h_bar) * exp (-r * u)) +
            (2 / σ_sq) * (h z - h_bar) * (exp (r * z) * exp (-r * z)) := by ring
      _ = r * ((2 / σ_sq) * exp (r * z) * ∫ u in (0 : ℝ)..z, (h u - h_bar) * exp (-r * u)) +
            (2 / σ_sq) * (h z - h_bar) := by rw [hexp_cancel, mul_one]
  have hG_deriv_nonneg : ∀ z, 0 ≤ z →
      r * G z + (2 / σ_sq) * (h z - h_bar) = expSteinSecondDeriv σ_sq θ h z := fun z hz ↦ by
    rw [hG_eq_tail z hz, expSteinSecondDeriv_of_nonneg σ_sq θ h hz, expSteinTailDeriv_apply]
    change r * (-(2 / σ_sq) * exp (r * z) * ∫ u in Ioi z, (h u - h_bar) * exp (-r * u)) +
        2 / σ_sq * (h z - h_bar) =
      -(2 * r / σ_sq) * ∫ s in Ioi (0 : ℝ), (h (z + s) - h z) * exp (-r * s)
    rw [setIntegral_diff_exp_eq hr hh z h_bar]
    field_simp [hr.ne', hσ.ne']; ring
  rw [expSteinFirstDeriv_apply, ← hG_eq_tail x hx]
  have hcongr : ∫ t in (0 : ℝ)..x, expSteinSecondDeriv σ_sq θ h t =
      ∫ t in (0 : ℝ)..x, (r * G t + (2 / σ_sq) * (h t - h_bar)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hx] at ht
    exact (hG_deriv_nonneg t ht.1).symm
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hG_deriv t)
    ((continuous_expSteinSecondDeriv hσ hθ hh).intervalIntegrable 0 x |>.congr
      fun t ht ↦ by rw [uIoc_of_le hx] at ht; exact (hG_deriv_nonneg t ht.1.le).symm),
    hG_zero, sub_zero]

/-- **Exact Exponential Stein ODE on `[0, ∞)`** (`L`-Lipschitz form): for `σ² > 0`, `θ > 0`,
`L`-Lipschitz `h`, and `x ≥ 0`, `(1 / 2) * σ² * f_h''(x) - θ * f_h'(x) = h(x) - 𝔼[h(Z)]` where
`Z ~ Exp(2 * θ / σ²)`. -/
theorem expSteinOp_expSteinSol_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) {x : ℝ} (hx : 0 ≤ x) :
    expSteinOp σ_sq θ (expSteinSol σ_sq θ h) x =
      h x - ∫ y, h y ∂expMeasure (2 * θ / σ_sq) := by
  set r := 2 * θ / σ_sq
  have hr : 0 < r := div_pos (mul_pos two_pos hθ) hσ
  set h_bar := ∫ y, h y ∂expMeasure r
  rw [expSteinOp_apply, deriv_deriv_expSteinSol hσ hθ hh, deriv_expSteinSol hσ hθ hh,
    expSteinFirstDeriv_eq_expSteinTailDeriv hσ hθ hh hx,
    expSteinSecondDeriv_of_nonneg σ_sq θ h hx, expSteinTailDeriv_apply]
  change 1 / 2 * σ_sq *
        (-(2 * r / σ_sq) * ∫ s in Ioi (0 : ℝ), (h (x + s) - h x) * exp (-r * s)) -
      θ * (-(2 / σ_sq) * exp (r * x) * ∫ u in Ioi x, (h u - h_bar) * exp (-r * u)) =
    h x - h_bar
  rw [setIntegral_diff_exp_eq hr hh x h_bar]
  dsimp only [r]
  field_simp [hσ.ne', hθ.ne']; ring

/-- **Exact Exponential Stein ODE on `[0, ∞)`** (`1`-Lipschitz specialization). -/
theorem expSteinOp_expSteinSol {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) {x : ℝ} (hx : 0 ≤ x) :
    expSteinOp σ_sq θ (expSteinSol σ_sq θ h) x =
      h x - ∫ y, h y ∂expMeasure (2 * θ / σ_sq) :=
  expSteinOp_expSteinSol_of_lipschitzWith hσ hθ hh hx

end ODERegularity

/-! ### 3. Integral Taylor Remainder Bounds and Quadratic Solution Growth -/

section TaylorRemainders

/-- Cubic integral Taylor remainder bound: if `f ∈ C²(ℝ)` has `M₃`-Lipschitz second derivative on
`ℝ`, then `|f(a + d) - f(a) - f'(a) * d - (1 / 2) * f''(a) * d²| ≤ (M₃ / 6) * |d| ^ 3` for all
`a, d ∈ ℝ`. -/
theorem abs_sub_taylor_two_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M₃ : ℝ}
    (hM₃ : ∀ x y, |deriv (deriv f) x - deriv (deriv f) y| ≤ M₃ * |x - y|) (a d : ℝ) :
    |f (a + d) - f a - deriv f a * d - (1 / 2) * deriv (deriv f) a * d ^ 2| ≤
      (M₃ / 6) * |d| ^ 3 := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hM₃_nonneg : 0 ≤ M₃ := by
    have h1 := hM₃ 1 0
    have h0 : 0 ≤ |deriv (deriv f) 1 - deriv (deriv f) 0| := abs_nonneg _
    simpa using h0.trans h1
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc1_df : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1) |>.mp hf).2.2
  have hddf : Differentiable ℝ (deriv f) := hc1_df.differentiable one_ne_zero
  have hcont_ddf : Continuous (deriv (deriv f)) := hc1_df.continuous_deriv le_rfl
  let H : ℝ → ℝ := fun t ↦
    f (a + t * d) + (1 - t) * d * deriv f (a + t * d) +
      (1 / 2) * (1 - t) ^ 2 * d ^ 2 * deriv (deriv f) a
  let H' : ℝ → ℝ := fun t ↦ (1 - t) * d ^ 2 * (deriv (deriv f) (a + t * d) - deriv (deriv f) a)
  have hH_deriv : ∀ t, HasDerivAt H (H' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + s * d) d t :=
      (((hasDerivAt_id' t).mul_const d).congr_deriv (one_mul d)).const_add a
    have hd1 : HasDerivAt (fun s ↦ f (a + s * d)) (deriv f (a + t * d) * d) t := by
      simpa [Function.comp_def] using (hdf (a + t * d)).hasDerivAt.comp t hlin
    have hd_one_sub : HasDerivAt (fun s : ℝ ↦ (1 - s) * d) (-d) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const d).congr_deriv (by ring)
    have hd_df : HasDerivAt (fun s ↦ deriv f (a + s * d)) (deriv (deriv f) (a + t * d) * d) t := by
      simpa [Function.comp_def] using (hddf (a + t * d)).hasDerivAt.comp t hlin
    have hd2 : HasDerivAt (fun s ↦ (1 - s) * d * deriv f (a + s * d))
        ((-d) * deriv f (a + t * d) + (1 - t) * d * (deriv (deriv f) (a + t * d) * d)) t :=
      hd_one_sub.mul hd_df
    have hd3 : HasDerivAt (fun s : ℝ ↦ (1 / 2) * (1 - s) ^ 2 * d ^ 2 * deriv (deriv f) a)
        ((1 / 2) * (2 * (1 - t) * (-1)) * d ^ 2 * deriv (deriv f) a) t := by
      have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) * (-1)) t :=
        (h1s.pow 2).congr_deriv (by norm_num)
      exact ((hsq.const_mul (1 / 2)).mul_const (d ^ 2)).mul_const (deriv (deriv f) a)
    exact ((hd1.add hd2).add hd3).congr_deriv (by dsimp only [H']; ring)
  have hH'_cont : Continuous H' := by dsimp only [H']; fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, H' t = H 1 - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hH_deriv t)
      (hH'_cont.intervalIntegrable 0 1)
  have hH_diff : H 1 - H 0 =
      f (a + d) - f a - deriv f a * d - (1 / 2) * deriv (deriv f) a * d ^ 2 := by
    simp only [H, one_mul, zero_mul, add_zero, sub_self, sub_zero]; ring
  rw [← hH_diff, ← hftc]
  have hpoly_int : ∫ t in (0 : ℝ)..1, M₃ * |d| ^ 3 * (t * (1 - t)) = (M₃ / 6) * |d| ^ 3 := by
    let P : ℝ → ℝ := fun t ↦ M₃ * |d| ^ 3 * (t ^ 2 / 2 - t ^ 3 / 3)
    have hP_deriv : ∀ t, HasDerivAt P (M₃ * |d| ^ 3 * (t * (1 - t))) t := fun t ↦ by
      have ht2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
      have ht3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t :=
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by norm_num)
      exact ((ht2.sub ht3).const_mul (M₃ * |d| ^ 3)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hP_deriv t)
      ((by fun_prop : Continuous fun t : ℝ ↦ M₃ * |d| ^ 3 * (t * (1 - t))).intervalIntegrable 0 1)]
    dsimp only [P]; ring
  calc |∫ t in (0 : ℝ)..1, H' t|
      ≤ ∫ t in (0 : ℝ)..1, |H' t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, M₃ * |d| ^ 3 * (t * (1 - t)) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hH'_cont.abs.intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ ↦
            M₃ * |d| ^ 3 * (t * (1 - t))).intervalIntegrable 0 1) fun t ht ↦ ?_
        dsimp only [H']
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_pow d 2]
        have hstep := hM₃ (a + t * d) a
        rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1] at hstep
        calc (1 - t) * |d| ^ 2 * |deriv (deriv f) (a + t * d) - deriv (deriv f) a|
            ≤ (1 - t) * |d| ^ 2 * (M₃ * (t * |d|)) :=
              mul_le_mul_of_nonneg_left hstep (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))
          _ = M₃ * |d| ^ 3 * (t * (1 - t)) := by ring
    _ = (M₃ / 6) * |d| ^ 3 := hpoly_int

/-- Endpoint-derivative quadratic Taylor remainder bound: if `f ∈ C²(ℝ)` satisfies
`|f''(x)| ≤ M₂` for all `x ∈ ℝ`, then `|f(a + u) - f(a) - f'(a + u) * u| ≤ (M₂ / 2) * u ^ 2` for
all `a, u ∈ ℝ`. -/
theorem abs_sub_sub_deriv_add_mul_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {M₂ : ℝ}
    (hM₂ : ∀ x, |deriv (deriv f) x| ≤ M₂) (a u : ℝ) :
    |f (a + u) - f a - deriv f (a + u) * u| ≤ (M₂ / 2) * u ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc1_df : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1) |>.mp hf).2.2
  have hddf : Differentiable ℝ (deriv f) := hc1_df.differentiable one_ne_zero
  have hcont_ddf : Continuous (deriv (deriv f)) := hc1_df.continuous_deriv le_rfl
  let K : ℝ → ℝ := fun t ↦ f (a + t * u) - t * u * deriv f (a + t * u)
  let K' : ℝ → ℝ := fun t ↦ -(t * u ^ 2 * deriv (deriv f) (a + t * u))
  have hK_deriv : ∀ t, HasDerivAt K (K' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ a + s * u) u t :=
      (((hasDerivAt_id' t).mul_const u).congr_deriv (one_mul u)).const_add a
    have hd1 : HasDerivAt (fun s ↦ f (a + s * u)) (deriv f (a + t * u) * u) t := by
      simpa [Function.comp_def] using (hdf (a + t * u)).hasDerivAt.comp t hlin
    have htu : HasDerivAt (fun s : ℝ ↦ s * u) u t :=
      ((hasDerivAt_id' t).mul_const u).congr_deriv (one_mul u)
    have hd_df : HasDerivAt (fun s ↦ deriv f (a + s * u)) (deriv (deriv f) (a + t * u) * u) t := by
      simpa [Function.comp_def] using (hddf (a + t * u)).hasDerivAt.comp t hlin
    have hd2 : HasDerivAt (fun s ↦ s * u * deriv f (a + s * u))
        (u * deriv f (a + t * u) + t * u * (deriv (deriv f) (a + t * u) * u)) t := htu.mul hd_df
    exact (hd1.sub hd2).congr_deriv (by dsimp only [K']; ring)
  have hK'_cont : Continuous K' := by dsimp only [K']; fun_prop
  have hftc : ∫ t in (0 : ℝ)..1, K' t = K 1 - K 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hK_deriv t)
      (hK'_cont.intervalIntegrable 0 1)
  have hK_diff : K 1 - K 0 = f (a + u) - f a - deriv f (a + u) * u := by
    simp only [K, one_mul, zero_mul, add_zero]; ring
  rw [← hK_diff, ← hftc]
  have hlin_int : ∫ t in (0 : ℝ)..1, M₂ * u ^ 2 * t = (M₂ / 2) * u ^ 2 := by
    let Qp : ℝ → ℝ := fun t ↦ M₂ * u ^ 2 * (t ^ 2 / 2)
    have hQp : ∀ t, HasDerivAt Qp (M₂ * u ^ 2 * t) t := fun t ↦
      (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)).const_mul (M₂ * u ^ 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hQp t)
      ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * u ^ 2 * t).intervalIntegrable 0 1)]
    dsimp only [Qp]; ring
  calc |∫ t in (0 : ℝ)..1, K' t|
      ≤ ∫ t in (0 : ℝ)..1, |K' t| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, M₂ * u ^ 2 * t := by
        refine intervalIntegral.integral_mono_on zero_le_one (hK'_cont.abs.intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun t : ℝ ↦ M₂ * u ^ 2 * t).intervalIntegrable 0 1)
          fun t ht ↦ ?_
        dsimp only [K']
        rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (sq_nonneg u)]
        calc t * u ^ 2 * |deriv (deriv f) (a + t * u)|
            ≤ t * u ^ 2 * M₂ :=
              mul_le_mul_of_nonneg_left (hM₂ _) (mul_nonneg ht.1 (sq_nonneg u))
          _ = M₂ * u ^ 2 * t := by ring
    _ = (M₂ / 2) * u ^ 2 := hlin_int

/-- Global quadratic growth bound `|f_h(x)| ≤ L * x ^ 2 / (2 * θ)` on `expSteinSol` for
`L`-Lipschitz `h`. -/
theorem abs_expSteinSol_le_of_lipschitzWith {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {L : ℝ≥0} {h : ℝ → ℝ} (hh : LipschitzWith L h) (x : ℝ) :
    |expSteinSol σ_sq θ h x| ≤ (L : ℝ) * x ^ 2 / (2 * θ) := by
  have hquad := abs_sub_sub_deriv_add_mul_le (contDiff_two_expSteinSol hσ hθ hh)
    (abs_deriv_deriv_expSteinSol_le_of_lipschitzWith hσ hθ hh) x (-x)
  rw [add_neg_cancel, expSteinSol_zero_right, deriv_expSteinSol_zero hσ hθ hh, zero_mul,
    sub_zero, zero_sub, abs_neg, neg_sq] at hquad
  exact hquad.trans_eq (by ring)

/-- Global quadratic growth bound `|f_h(x)| ≤ x ^ 2 / (2 * θ)` on `expSteinSol` for `1`-Lipschitz
`h`. -/
theorem abs_expSteinSol_le {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) (x : ℝ) :
    |expSteinSol σ_sq θ h x| ≤ x ^ 2 / (2 * θ) := by
  simpa using abs_expSteinSol_le_of_lipschitzWith hσ hθ hh x

end TaylorRemainders

/-! ### 4. Neumann Boundary Identity, Sharpness, and Stein Characterization -/

section BoundaryCharacterization

private lemma abs_deriv_le_add_mul_abs_of_abs_deriv_deriv_le {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {B : ℝ} (hB : ∀ x, |deriv (deriv f) x| ≤ B) (x : ℝ) :
    |deriv f x| ≤ |deriv f 0| + B * |x| := by
  have hc1_df : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1) |>.mp hf).2.2
  have hddf_cont : Continuous (deriv (deriv f)) := hc1_df.continuous_deriv le_rfl
  have hftc : deriv f x - deriv f 0 = ∫ t in (0 : ℝ)..x, deriv (deriv f) t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hc1_df.differentiable one_ne_zero t).hasDerivAt)
      (hddf_cont.intervalIntegrable 0 x)).symm
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x)
    (C := B) (f := deriv (deriv f)) fun t _ ↦ by rw [Real.norm_eq_abs]; exact hB t
  rw [Real.norm_eq_abs, sub_zero, ← hftc] at hbound
  linarith [abs_sub_abs_le_abs_sub (deriv f x) (deriv f 0)]

/-- **Exponential Stein Neumann Boundary Identity**: for `σ² > 0`, `θ > 0`, and any `f ∈ C²(ℝ)`
with bounded second derivative, `∫ x, expSteinOp σ_sq θ f x ∂expMeasure (2 * θ / σ_sq) =
-θ * deriv f 0`. -/
theorem integral_expSteinOp_expMeasure_eq_neg_mul_deriv_zero {σ_sq θ : ℝ} (hσ : 0 < σ_sq)
    (hθ : 0 < θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hB_ex : ∃ B, ∀ x, |deriv (deriv f) x| ≤ B) :
    ∫ x, expSteinOp σ_sq θ f x ∂expMeasure (2 * θ / σ_sq) = -θ * deriv f 0 := by
  obtain ⟨B, hB⟩ := hB_ex
  have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set r := 2 * θ / σ_sq
  have hr : 0 < r := div_pos (mul_pos two_pos hθ) hσ
  have hc1_df : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1) |>.mp hf).2.2
  have hddf : Differentiable ℝ (deriv f) := hc1_df.differentiable one_ne_zero
  have hcont_ddf : Continuous (deriv (deriv f)) := hc1_df.continuous_deriv le_rfl
  let u : ℝ → ℝ := fun x ↦ θ * exp (-r * x) * deriv f x
  let u' : ℝ → ℝ := fun x ↦ (r * exp (-(r * x))) • expSteinOp σ_sq θ f x
  have hu_deriv : ∀ x, HasDerivAt u (u' x) x := fun x ↦ by
    have hd_exp : HasDerivAt (fun y ↦ θ * exp (-r * y)) (θ * (-r * exp (-r * x))) x :=
      ((((hasDerivAt_id' x).const_mul (-r)).congr_deriv (mul_one (-r))).exp.const_mul
        θ).congr_deriv (by ring)
    refine (hd_exp.mul (hddf x).hasDerivAt).congr_deriv ?_
    simp only [u', expSteinOp_apply, smul_eq_mul, neg_mul]
    dsimp only [r]; field_simp [hσ.ne']; ring
  have hu_int : IntegrableOn u (Ioi 0) := by
    refine (((integrableOn_exp_neg_mul_Ioi hr).const_mul (θ * |deriv f 0|)).add
      ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul (θ * B))).mono'
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).mul hc1_df.continuous).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hdf_bound := abs_deriv_le_add_mul_abs_of_abs_deriv_deriv_le hf hB x
    rw [abs_of_pos hx_pos] at hdf_bound
    simp only [u, Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos hθ,
      abs_of_pos (Real.exp_pos _)]
    calc θ * exp (-r * x) * |deriv f x|
        ≤ θ * exp (-r * x) * (|deriv f 0| + B * x) :=
          mul_le_mul_of_nonneg_left hdf_bound (by positivity)
      _ = θ * |deriv f 0| * exp (-r * x) + θ * B * (x * exp (-r * x)) := by ring
  have hu'_int : IntegrableOn u' (Ioi 0) := by
    have hdom : IntegrableOn (fun x : ℝ ↦
        r * ((1 / 2) * σ_sq * B + θ * |deriv f 0|) * exp (-r * x) +
          r * θ * B * (x * exp (-r * x))) (Ioi 0) :=
      ((integrableOn_exp_neg_mul_Ioi hr).const_mul _).add
        ((integrableOn_mul_exp_neg_mul_Ioi hr).const_mul _)
    refine hdom.mono' (by dsimp only [u', expSteinOp_apply]; fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have hx_pos : 0 < x := mem_Ioi.mp hx
    have hdf_bound := abs_deriv_le_add_mul_abs_of_abs_deriv_deriv_le hf hB x
    rw [abs_of_pos hx_pos] at hdf_bound
    have htri : |(1 / 2) * σ_sq * deriv (deriv f) x - θ * deriv f x| ≤
        (1 / 2) * σ_sq * B + θ * (|deriv f 0| + B * x) := by
      have hpos : 0 ≤ (1 / 2) * σ_sq := by positivity
      calc |(1 / 2) * σ_sq * deriv (deriv f) x - θ * deriv f x|
          ≤ |(1 / 2) * σ_sq * deriv (deriv f) x| + |θ * deriv f x| := abs_sub _ _
        _ = (1 / 2) * σ_sq * |deriv (deriv f) x| + θ * |deriv f x| := by
            rw [abs_mul ((1 / 2) * σ_sq), abs_of_nonneg hpos, abs_mul θ, abs_of_pos hθ]
        _ ≤ (1 / 2) * σ_sq * B + θ * (|deriv f 0| + B * x) :=
            add_le_add (mul_le_mul_of_nonneg_left (hB x) hpos)
              (mul_le_mul_of_nonneg_left hdf_bound hθ.le)
    simp only [u', expSteinOp_apply, smul_eq_mul, neg_mul, Real.norm_eq_abs]
    rw [abs_mul (r * exp (-(r * x))), abs_of_pos (mul_pos hr (Real.exp_pos _))]
    calc r * exp (-(r * x)) * |1 / 2 * σ_sq * deriv (deriv f) x - θ * deriv f x|
        ≤ r * exp (-(r * x)) * ((1 / 2) * σ_sq * B + θ * (|deriv f 0| + B * x)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = r * ((1 / 2) * σ_sq * B + θ * |deriv f 0|) * exp (-(r * x)) +
            r * θ * B * (x * exp (-(r * x))) := by ring
  have hlim : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ ↦ hu_deriv x) hu'_int hu_int
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  change ∫ x in Ioi (0 : ℝ), u' x = -θ * deriv f 0
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hu_deriv x) hu'_int hlim]
  simp [u]

/-- **Forward Exponential Stein Identity**: for `σ² > 0`, `θ > 0`, and any `f ∈ C²(ℝ)` satisfying
the Neumann boundary condition `deriv f 0 = 0` and bounded `f''`,
`∫ x, expSteinOp σ_sq θ f x ∂expMeasure (2 * θ / σ_sq) = 0`. -/
theorem integral_expSteinOp_expMeasure_of_deriv_zero {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 = 0)
    (hB : ∃ B, ∀ x, |deriv (deriv f) x| ≤ B) :
    ∫ x, expSteinOp σ_sq θ f x ∂expMeasure (2 * θ / σ_sq) = 0 := by
  rw [integral_expSteinOp_expMeasure_eq_neg_mul_deriv_zero hσ hθ hf hB, hf0, mul_zero]

/-- **Sharpness of the Neumann Boundary Condition `f'(0) = 0`**: if `f ∈ C²(ℝ)` has bounded second
derivative and `deriv f 0 ≠ 0`, then `∫ x, expSteinOp σ_sq θ f x ∂expMeasure (2 * θ / σ_sq) ≠ 0`. -/
theorem integral_expSteinOp_expMeasure_ne_zero_of_deriv_zero_ne_zero {σ_sq θ : ℝ} (hσ : 0 < σ_sq)
    (hθ : 0 < θ) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : deriv f 0 ≠ 0)
    (hB : ∃ B, ∀ x, |deriv (deriv f) x| ≤ B) :
    ∫ x, expSteinOp σ_sq θ f x ∂expMeasure (2 * θ / σ_sq) ≠ 0 := by
  rw [integral_expSteinOp_expMeasure_eq_neg_mul_deriv_zero hσ hθ hf hB]
  exact mul_ne_zero (neg_ne_zero.mpr hθ.ne') hf0

/-- Concrete benchmark for `f = id`: `∫ x, expSteinOp σ_sq θ id x ∂expMeasure (2 * θ / σ_sq) = -θ`,
which is strictly negative (`≠ 0`) because `deriv id 0 = 1 ≠ 0`. -/
theorem integral_expSteinOp_id_expMeasure {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ) :
    ∫ x, expSteinOp σ_sq θ id x ∂expMeasure (2 * θ / σ_sq) = -θ := by
  simpa using integral_expSteinOp_expMeasure_eq_neg_mul_deriv_zero hσ hθ contDiff_id ⟨0, by simp⟩

/-- A Borel measure `μ` on `ℝ` satisfies the `(σ², θ)`-exponential Stein identity if `μ` is
concentrated on `[0, ∞)`, integrates `id`, and annihilates `expSteinOp σ_sq θ f` for every
`f ∈ C²(ℝ)` with `f(0) = f'(0) = 0` and bounded second derivative. -/
def SatisfiesExpStein (σ_sq θ : ℝ) (μ : Measure ℝ) : Prop :=
  (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → deriv f 0 = 0 →
      (∃ B, ∀ x, |deriv (deriv f) x| ≤ B) → ∫ x, expSteinOp σ_sq θ f x ∂μ = 0

/-- Definitional equation for `SatisfiesExpStein`. -/
lemma satisfiesExpStein_def (σ_sq θ : ℝ) (μ : Measure ℝ) :
    SatisfiesExpStein σ_sq θ μ = ((∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → deriv f 0 = 0 →
        (∃ B, ∀ x, |deriv (deriv f) x| ≤ B) → ∫ x, expSteinOp σ_sq θ f x ∂μ = 0) := rfl

/-- Unfolding characterization of `SatisfiesExpStein`. -/
@[simp, grind =] theorem satisfiesExpStein_iff {σ_sq θ : ℝ} {μ : Measure ℝ} :
    SatisfiesExpStein σ_sq θ μ ↔ (∀ᵐ x ∂μ, 0 ≤ x) ∧ Integrable id μ ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → deriv f 0 = 0 →
        (∃ B, ∀ x, |deriv (deriv f) x| ≤ B) → ∫ x, expSteinOp σ_sq θ f x ∂μ = 0 := Iff.rfl

/-- For `σ² > 0` and `θ > 0`, `expMeasure (2 * θ / σ²)` satisfies `SatisfiesExpStein σ_sq θ`. -/
theorem satisfiesExpStein_expMeasure {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ) :
    SatisfiesExpStein σ_sq θ (expMeasure (2 * θ / σ_sq)) := by
  have hr : 0 < 2 * θ / σ_sq := div_pos (mul_pos two_pos hθ) hσ
  refine ⟨(TauCeti.Probability.ae_pos_expMeasure _).mono fun x hx ↦ hx.le,
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x), ?_⟩
  intro f hf _ hf'0 hB
  exact integral_expSteinOp_expMeasure_of_deriv_zero hσ hθ hf hf'0 hB

/-- **Stein Characterization of the Exponential Distribution**: for `σ² > 0` and `θ > 0`, a Borel
probability measure `μ` on `ℝ` equals `expMeasure (2 * θ / σ²)` if and only if it satisfies
`SatisfiesExpStein σ_sq θ μ`. -/
theorem eq_expMeasure_iff_satisfiesExpStein {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {σ_sq θ : ℝ} (hσ : 0 < σ_sq) (hθ : 0 < θ) :
    μ = expMeasure (2 * θ / σ_sq) ↔ SatisfiesExpStein σ_sq θ μ := by
  have hr : 0 < 2 * θ / σ_sq := div_pos (mul_pos two_pos hθ) hσ
  have : IsProbabilityMeasure (expMeasure (2 * θ / σ_sq)) := isProbabilityMeasure_expMeasure hr
  refine ⟨fun h ↦ h ▸ satisfiesExpStein_expMeasure hσ hθ, fun ⟨hsupp, _, hstein⟩ ↦ ?_⟩
  have hexpect_eq : ∀ {L : ℝ≥0} {h : ℝ → ℝ}, LipschitzWith L h → (∃ B, ∀ y, |h y| ≤ B) →
      ∫ y, h y ∂μ = ∫ z, h z ∂expMeasure (2 * θ / σ_sq) := by
    intro L h hh ⟨B, hB⟩
    have hh_μ : Integrable h μ := Integrable.of_bound hh.continuous.aestronglyMeasurable B
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hB y)
    have hzero := hstein (expSteinSol σ_sq θ h) (contDiff_two_expSteinSol hσ hθ hh)
      (expSteinSol_zero_right σ_sq θ h) (deriv_expSteinSol_zero hσ hθ hh)
      ⟨(L : ℝ) / θ, abs_deriv_deriv_expSteinSol_le_of_lipschitzWith hσ hθ hh⟩
    have hae : (fun x ↦ expSteinOp σ_sq θ (expSteinSol σ_sq θ h) x) =ᵐ[μ]
        fun x ↦ h x - ∫ z, h z ∂expMeasure (2 * θ / σ_sq) :=
      hsupp.mono fun x hx ↦ expSteinOp_expSteinSol_of_lipschitzWith hσ hθ hh hx
    rw [integral_congr_ae hae, integral_sub hh_μ (integrable_const _), integral_const] at hzero
    simp only [probReal_univ, one_smul] at hzero; linarith
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply_real, charFun_apply_real]
  have hexp_eq : ∀ ν : Measure ℝ, [IsProbabilityMeasure ν] →
      (∫ y, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂ν) =
        ((∫ y, cos (t * y) ∂ν : ℝ) : ℂ) + ((∫ y, sin (t * y) ∂ν : ℝ) : ℂ) * Complex.I := by
    intro ν _
    have hc_int : Integrable (fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ)) ν :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ cos (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_cos_le_one (t * y))).ofReal
    have hs_int : Integrable (fun y : ℝ ↦ ((sin (t * y) : ℝ) : ℂ)) ν :=
      (Integrable.of_bound (by fun_prop : Continuous fun y ↦ sin (t * y)).aestronglyMeasurable 1
        (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using abs_sin_le_one (t * y))).ofReal
    rw [show (fun y : ℝ ↦ Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) =
        fun y : ℝ ↦ ((cos (t * y) : ℝ) : ℂ) + ((sin (t * y) : ℝ) : ℂ) * Complex.I
        from funext fun y ↦ by
      rw [show (t : ℂ) * (y : ℂ) * Complex.I = (((t * y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin],
      integral_add hc_int (hs_int.mul_const Complex.I), integral_mul_const,
      integral_complex_ofReal, integral_complex_ofReal]
  have hlip_mul : LipschitzWith (Real.toNNReal |t|) (fun y : ℝ ↦ t * y) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp [Real.dist_eq, ← mul_sub, abs_mul]
  have hlip_cos : LipschitzWith (1 * Real.toNNReal |t|) (fun y : ℝ ↦ cos (t * y)) :=
    Real.lipschitzWith_cos.comp hlip_mul
  have hlip_sin : LipschitzWith (1 * Real.toNNReal |t|) (fun y : ℝ ↦ sin (t * y)) :=
    Real.lipschitzWith_sin.comp hlip_mul
  rw [hexp_eq μ, hexp_eq (expMeasure (2 * θ / σ_sq)),
    hexpect_eq hlip_cos ⟨1, fun y ↦ abs_cos_le_one (t * y)⟩,
    hexpect_eq hlip_sin ⟨1, fun y ↦ abs_sin_le_one (t * y)⟩]

end BoundaryCharacterization

/-! ### 5. Quantitative `1`-Wasserstein Bounds for Stationary Reflected Steps -/

section ReflectedWasserstein

private lemma wassersteinEDist_one_map_expMeasure_le_of_forall_lipschitzWith {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}
    (hW : Measurable W) (hW_int : Integrable W P) {r C : ℝ} (hr : 0 < r)
    (hC : ∀ h : ℝ → ℝ, LipschitzWith 1 h →
      |∫ ω, h (W ω) ∂P - ∫ z, h z ∂expMeasure r| ≤ C) :
    TauCeti.wassersteinEDist 1 (P.map W) (expMeasure r) ≤ ENNReal.ofReal C := by
  have : IsProbabilityMeasure (P.map W) :=
    ⟨by rw [Measure.map_apply hW MeasurableSet.univ]; simp⟩
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hmom_W : TauCeti.HasFiniteMoment 1 (P.map W) := by
    rw [TauCeti.hasFiniteMoment_map_iff_memLp_edist hW.aemeasurable 0]
    exact (memLp_congr_eNorm (measurable_edist_left.comp hW).aestronglyMeasurable
      hW_int.aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).2 (memLp_one_iff_integrable.mpr hW_int)
  have hexp_int : Integrable (id : ℝ → ℝ) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ fun x ↦ pow_one x)
  have hmom_exp : TauCeti.HasFiniteMoment 1 (expMeasure r) := by
    rw [TauCeti.hasFiniteMoment_iff_memLp_edist (x := (0 : ℝ))
      measurable_edist_right.aestronglyMeasurable]
    exact (memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable
      hexp_int.aestronglyMeasurable
      (.of_forall fun x ↦ by simp [edist_comm, eDist_eq_eNorm_sub])).2
      (memLp_one_iff_integrable.mpr hexp_int)
  rw [TauCeti.wassersteinEDist_one_eq_iSup hmom_W hmom_exp]
  refine iSup₂_le fun h hh ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_map hW.aemeasurable hh.continuous.aestronglyMeasurable]
  exact (le_abs_self _).trans (hC h hh)

private lemma integrable_abs_cube_of_memLp_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D : Ω → ℝ} (hD : MemLp D 3 P) : Integrable (fun ω ↦ |D ω| ^ 3) P := by
  have h1 := hD.integrable_norm_rpow (by norm_num) (by norm_num)
  refine h1.congr (ae_of_all _ fun ω ↦ ?_)
  have h3 : (3 : ℝ≥0∞).toReal = (3 : ℕ) := by norm_num
  dsimp only; rw [h3, Real.rpow_natCast, Real.norm_eq_abs]

/-- Unscaled (`ε̂ = 1`) `1`-Lipschitz expectation bound for a stationary reflected increment
`Q⁺ = Q + D + U` with `Q, U ≥ 0` a.s., `P ∘ (Q⁺)⁻¹ = P ∘ Q⁻¹`, `Q` independent of `D`, and
`𝔼[D] = -ε < 0`. -/
theorem abs_integral_sub_expMeasure_le_of_reflected_unscaled {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q Q_plus D U : Ω → ℝ}
    (hQ_meas : Measurable Q) (hQplus_meas : Measurable Q_plus)
    (hD_meas : Measurable D) (hU_meas : Measurable U)
    (hQ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q ω) (hU_nonneg : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hstep : ∀ᵐ ω ∂P, Q_plus ω = Q ω + D ω + U ω)
    (hlaw : P.map Q_plus = P.map Q) (hindep : IndepFun Q D P)
    (hQ_L2 : MemLp Q 2 P) (hD_L3 : MemLp D 3 P) (hU_L2 : MemLp U 2 P)
    (hQplusU_int : Integrable (fun ω ↦ Q_plus ω * U ω) P)
    {ε V : ℝ} (hε : 0 < ε) (hV : 0 < V) (hED : ∫ ω, D ω ∂P = -ε)
    {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |∫ ω, h (Q ω) ∂P - ∫ y, h y ∂expMeasure (2 * ε / V)| ≤
      |∫ ω, (D ω) ^ 2 ∂P - V| / (2 * ε) + (2 / (3 * V)) * (∫ ω, |D ω| ^ 3 ∂P) +
        (1 / (2 * ε)) * (∫ ω, (U ω) ^ 2 ∂P) + (1 / ε) * (∫ ω, Q_plus ω * U ω ∂P) := by
  have hQplus_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q_plus ω := by
    rw [ae_iff] at hQ_nonneg ⊢
    have hmap_Q : (P.map Q) (Iio 0) = P {ω | ¬ 0 ≤ Q ω} := by
      rw [Measure.map_apply hQ_meas measurableSet_Iio]; congr 1; ext ω; simp
    have hmap_Qp : (P.map Q_plus) (Iio 0) = P {ω | ¬ 0 ≤ Q_plus ω} := by
      rw [Measure.map_apply hQplus_meas measurableSet_Iio]; congr 1; ext ω; simp
    rw [← hmap_Qp, hlaw, hmap_Q, hQ_nonneg]
  have hQplus_L2 : MemLp Q_plus 2 P := by
    have hm1 : MemLp (id : ℝ → ℝ) 2 (P.map Q) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hQ_meas.aemeasurable).mpr hQ_L2
    rw [← hlaw] at hm1
    exact (memLp_map_measure_iff aestronglyMeasurable_id hQplus_meas.aemeasurable).mp hm1
  have hQ_int : Integrable Q P := hQ_L2.integrable one_le_two
  have hQ_sq_int : Integrable (fun ω ↦ (Q ω) ^ 2) P := hQ_L2.integrable_sq
  have hQplus_sq_int : Integrable (fun ω ↦ (Q_plus ω) ^ 2) P := hQplus_L2.integrable_sq
  have hD_L2 : MemLp D 2 P := hD_L3.mono_exponent (by norm_num)
  have hD_int : Integrable D P := hD_L2.integrable one_le_two
  have hD_sq_int : Integrable (fun ω ↦ (D ω) ^ 2) P := hD_L2.integrable_sq
  have hD_cube_int : Integrable (fun ω ↦ |D ω| ^ 3) P := integrable_abs_cube_of_memLp_three hD_L3
  have hU_sq_int : Integrable (fun ω ↦ (U ω) ^ 2) P := hU_L2.integrable_sq
  let f : ℝ → ℝ := expSteinSol V ε h
  have hf_c2 : ContDiff ℝ 2 f := contDiff_two_expSteinSol hV hε hh
  have hdf_cont : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf_c2).2.2.continuous
  have hddf_cont : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf_c2).2.2.continuous_deriv le_rfl
  have hfQ_int : Integrable (fun ω ↦ f (Q ω)) P :=
    (hQ_sq_int.const_mul (1 / (2 * ε))).mono'
      (hf_c2.continuous.measurable.comp hQ_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_expSteinSol_le hV hε hh (Q ω)).trans_eq (by ring))
  have hfQplus_int : Integrable (fun ω ↦ f (Q_plus ω)) P :=
    (hQplus_sq_int.const_mul (1 / (2 * ε))).mono'
      (hf_c2.continuous.measurable.comp hQplus_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (abs_expSteinSol_le hV hε hh (Q_plus ω)).trans_eq (by ring))
  have hf_eq : ∫ ω, (f (Q_plus ω) - f (Q ω)) ∂P = 0 := by
    rw [integral_sub hfQplus_int hfQ_int,
      ← integral_map hQplus_meas.aemeasurable hf_c2.continuous.aestronglyMeasurable,
      hlaw, integral_map hQ_meas.aemeasurable hf_c2.continuous.aestronglyMeasurable, sub_self]
  have hdfQ_int : Integrable (fun ω ↦ deriv f (Q ω)) P :=
    (hQ_int.norm.const_mul (1 / ε)).mono'
      (hdf_cont.measurable.comp hQ_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs]
        exact (abs_deriv_expSteinSol_le hV hε hh (Q ω)).trans_eq (by ring))
  have hddfQ_int : Integrable (fun ω ↦ deriv (deriv f) (Q ω)) P :=
    Integrable.of_bound (hddf_cont.measurable.comp hQ_meas).aestronglyMeasurable (1 / ε)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_deriv_deriv_expSteinSol_le hV hε hh (Q ω))
  have hindep_dfD : Integrable (fun ω ↦ deriv f (Q ω) * D ω) P :=
    (hindep.comp hdf_cont.measurable measurable_id).integrable_mul hdfQ_int hD_int
  have hindep_ddfD2 : Integrable (fun ω ↦ (1 / 2) * deriv (deriv f) (Q ω) * (D ω) ^ 2) P := by
    have hp := (hindep.comp hddf_cont.measurable (measurable_id.pow_const 2)).integrable_mul
      hddfQ_int hD_sq_int
    exact (hp.const_mul (1 / 2)).congr (ae_of_all _ fun ω ↦ by simp [Pi.mul_apply]; ring)
  have hexp_dfD : ∫ ω, deriv f (Q ω) * D ω ∂P = -ε * ∫ ω, deriv f (Q ω) ∂P := by
    change ∫ ω, deriv f (Q ω) * id (D ω) ∂P = -ε * ∫ ω, deriv f (Q ω) ∂P
    rw [hindep.integral_fun_comp_mul_comp hQ_meas.aemeasurable hD_meas.aemeasurable
      hdf_cont.aestronglyMeasurable aestronglyMeasurable_id]
    simp only [id_eq, hED]; ring
  have hexp_ddfD2 : ∫ ω, (1 / 2) * deriv (deriv f) (Q ω) * (D ω) ^ 2 ∂P =
      (1 / 2) * (∫ ω, (D ω) ^ 2 ∂P) * ∫ ω, deriv (deriv f) (Q ω) ∂P := by
    have hmul : (fun ω ↦ (1 / 2) * deriv (deriv f) (Q ω) * (D ω) ^ 2) =
        fun ω ↦ (1 / 2) * (deriv (deriv f) (Q ω) * (D ω) ^ 2) := by ext ω; ring
    rw [hmul, integral_const_mul,
      hindep.integral_fun_comp_mul_comp hQ_meas.aemeasurable hD_meas.aemeasurable
        hddf_cont.aestronglyMeasurable (continuous_pow 2).aestronglyMeasurable]; ring
  let R₁ : Ω → ℝ := fun ω ↦
    f (Q ω + D ω) - f (Q ω) - deriv f (Q ω) * D ω - (1 / 2) * deriv (deriv f) (Q ω) * (D ω) ^ 2
  let R₂ : Ω → ℝ := fun ω ↦
    f (Q ω + D ω + U ω) - f (Q ω + D ω) - deriv f (Q ω + D ω + U ω) * U ω
  have hR₁_bound : ∀ ω, |R₁ ω| ≤ (2 / (3 * V)) * |D ω| ^ 3 := fun ω ↦
    (abs_sub_taylor_two_le hf_c2
      (abs_deriv_deriv_expSteinSol_sub_le hV hε hh) (Q ω) (D ω)).trans_eq (by ring)
  have hR₂_bound : ∀ ω, |R₂ ω| ≤ (1 / (2 * ε)) * (U ω) ^ 2 := fun ω ↦
    (abs_sub_sub_deriv_add_mul_le hf_c2
      (abs_deriv_deriv_expSteinSol_le hV hε hh) (Q ω + D ω) (U ω)).trans_eq (by ring)
  have hR₁_int : Integrable R₁ P :=
    (hD_cube_int.const_mul (2 / (3 * V))).mono' (by dsimp only [R₁]; fun_prop)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hR₁_bound ω)
  have hR₂_int : Integrable R₂ P :=
    (hU_sq_int.const_mul (1 / (2 * ε))).mono' (by dsimp only [R₂]; fun_prop)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hR₂_bound ω)
  have hdfQplusU_int : Integrable (fun ω ↦ deriv f (Q_plus ω) * U ω) P := by
    refine (hQplusU_int.const_mul (1 / ε)).mono'
      ((hdf_cont.measurable.comp hQplus_meas).mul hU_meas).aestronglyMeasurable ?_
    filter_upwards [hQplus_nonneg, hU_nonneg] with ω hQp hU
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hU]
    calc |deriv f (Q_plus ω)| * U ω
        ≤ (|Q_plus ω| / ε) * U ω :=
          mul_le_mul_of_nonneg_right (abs_deriv_expSteinSol_le hV hε hh (Q_plus ω)) hU
      _ = (1 / ε) * (Q_plus ω * U ω) := by rw [abs_of_nonneg hQp]; ring
  have hdecomp_ae : (fun ω ↦ f (Q_plus ω) - f (Q ω)) =ᵐ[P]
      fun ω ↦ deriv f (Q ω) * D ω + (1 / 2) * deriv (deriv f) (Q ω) * (D ω) ^ 2 +
        deriv f (Q_plus ω) * U ω + R₁ ω + R₂ ω := by
    filter_upwards [hstep] with ω hω; dsimp only [R₁, R₂]; rw [hω]; ring
  have hzero_sum : (∫ ω, deriv f (Q ω) * D ω ∂P) +
      (∫ ω, (1 / 2) * deriv (deriv f) (Q ω) * (D ω) ^ 2 ∂P) +
      (∫ ω, deriv f (Q_plus ω) * U ω ∂P) + (∫ ω, R₁ ω ∂P) + (∫ ω, R₂ ω ∂P) = 0 := by
    have hsum1 := integral_add hindep_dfD hindep_ddfD2
    have hsum2 := integral_add (hindep_dfD.add hindep_ddfD2) hdfQplusU_int
    have hsum3 := integral_add ((hindep_dfD.add hindep_ddfD2).add hdfQplusU_int) hR₁_int
    have hsum4 := integral_add (((hindep_dfD.add hindep_ddfD2).add hdfQplusU_int).add hR₁_int)
      hR₂_int
    have hcongr := integral_congr_ae hdecomp_ae
    dsimp only [Pi.add_apply] at hsum2 hsum3 hsum4
    rw [hf_eq] at hcongr; linarith
  have hhQ_int : Integrable (fun ω ↦ h (Q ω)) P := by
    refine ((integrable_const |h 0|).add (hQ_int.norm.const_mul 1)).mono'
      (hh.continuous.measurable.comp hQ_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hlip := hh.dist_le_mul (Q ω) 0
    simp only [Real.dist_eq, sub_zero, NNReal.coe_one, one_mul, Pi.add_apply,
      Real.norm_eq_abs] at hlip ⊢
    linarith [abs_sub_abs_le_abs_sub (h (Q ω)) (h 0)]
  have hstein_Q : ∫ ω, h (Q ω) ∂P - ∫ y, h y ∂expMeasure (2 * ε / V) =
      (1 / 2) * V * (∫ ω, deriv (deriv f) (Q ω) ∂P) - ε * (∫ ω, deriv f (Q ω) ∂P) := by
    have hae : (fun ω ↦ h (Q ω) - ∫ y, h y ∂expMeasure (2 * ε / V)) =ᵐ[P]
        fun ω ↦ (1 / 2) * V * deriv (deriv f) (Q ω) - ε * deriv f (Q ω) :=
      hQ_nonneg.mono fun ω hω ↦ (expSteinOp_expSteinSol hV hε hh hω).symm
    calc ∫ ω, h (Q ω) ∂P - ∫ y, h y ∂expMeasure (2 * ε / V)
        = ∫ ω, (h (Q ω) - ∫ y, h y ∂expMeasure (2 * ε / V)) ∂P := by
          rw [integral_sub hhQ_int (integrable_const _), integral_const]; simp [probReal_univ]
      _ = ∫ ω, ((1 / 2) * V * deriv (deriv f) (Q ω) - ε * deriv f (Q ω)) ∂P :=
          integral_congr_ae hae
      _ = (1 / 2) * V * (∫ ω, deriv (deriv f) (Q ω) ∂P) - ε * (∫ ω, deriv f (Q ω) ∂P) := by
          rw [integral_sub (hddfQ_int.const_mul ((1 / 2) * V)) (hdfQ_int.const_mul ε),
            integral_const_mul, integral_const_mul]
  have herr_id : ∫ ω, h (Q ω) ∂P - ∫ y, h y ∂expMeasure (2 * ε / V) =
      -(1 / 2) * ((∫ ω, (D ω) ^ 2 ∂P) - V) * (∫ ω, deriv (deriv f) (Q ω) ∂P) -
        (∫ ω, R₁ ω ∂P) - (∫ ω, R₂ ω ∂P) - (∫ ω, deriv f (Q_plus ω) * U ω ∂P) := by
    rw [hstein_Q]; rw [hexp_dfD, hexp_ddfD2] at hzero_sum; linarith
  have hb1 : |-(1 / 2) * ((∫ ω, (D ω) ^ 2 ∂P) - V) * (∫ ω, deriv (deriv f) (Q ω) ∂P)| ≤
      |∫ ω, (D ω) ^ 2 ∂P - V| / (2 * ε) := by
    have hddf_int_le : |∫ ω, deriv (deriv f) (Q ω) ∂P| ≤ 1 / ε := by
      calc |∫ ω, deriv (deriv f) (Q ω) ∂P|
          ≤ ∫ ω, |deriv (deriv f) (Q ω)| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, (1 / ε : ℝ) ∂P :=
            integral_mono hddfQ_int.norm (integrable_const _)
              fun ω ↦ abs_deriv_deriv_expSteinSol_le hV hε hh (Q ω)
        _ = 1 / ε := by simp [probReal_univ]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2) * |∫ ω, (D ω) ^ 2 ∂P - V| * |∫ ω, deriv (deriv f) (Q ω) ∂P|
        ≤ (1 / 2) * |∫ ω, (D ω) ^ 2 ∂P - V| * (1 / ε) :=
          mul_le_mul_of_nonneg_left hddf_int_le (by positivity)
      _ = |∫ ω, (D ω) ^ 2 ∂P - V| / (2 * ε) := by ring
  have hb2 : |∫ ω, R₁ ω ∂P| ≤ (2 / (3 * V)) * ∫ ω, |D ω| ^ 3 ∂P :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hR₁_int.norm (hD_cube_int.const_mul _) hR₁_bound).trans_eq
        (integral_const_mul _ _))
  have hb3 : |∫ ω, R₂ ω ∂P| ≤ (1 / (2 * ε)) * ∫ ω, (U ω) ^ 2 ∂P :=
    abs_integral_le_integral_abs.trans
      ((integral_mono hR₂_int.norm (hU_sq_int.const_mul _) hR₂_bound).trans_eq
        (integral_const_mul _ _))
  have hb4 : |∫ ω, deriv f (Q_plus ω) * U ω ∂P| ≤ (1 / ε) * ∫ ω, Q_plus ω * U ω ∂P := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hdfQplusU_int.norm
      (hQplusU_int.const_mul _) ?_).trans_eq (integral_const_mul _ _))
    filter_upwards [hQplus_nonneg, hU_nonneg] with ω hQp hU
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hU]
    calc |deriv f (Q_plus ω)| * U ω
        ≤ (|Q_plus ω| / ε) * U ω :=
          mul_le_mul_of_nonneg_right (abs_deriv_expSteinSol_le hV hε hh (Q_plus ω)) hU
      _ = (1 / ε) * (Q_plus ω * U ω) := by rw [abs_of_nonneg hQp]; ring
  rw [herr_id]
  have htri1 := abs_sub
    (-(1 / 2) * ((∫ ω, (D ω) ^ 2 ∂P) - V) * (∫ ω, deriv (deriv f) (Q ω) ∂P) -
      (∫ ω, R₁ ω ∂P) - (∫ ω, R₂ ω ∂P))
    (∫ ω, deriv f (Q_plus ω) * U ω ∂P)
  have htri2 := abs_sub
    (-(1 / 2) * ((∫ ω, (D ω) ^ 2 ∂P) - V) * (∫ ω, deriv (deriv f) (Q ω) ∂P) - (∫ ω, R₁ ω ∂P))
    (∫ ω, R₂ ω ∂P)
  have htri3 := abs_sub
    (-(1 / 2) * ((∫ ω, (D ω) ^ 2 ∂P) - V) * (∫ ω, deriv (deriv f) (Q ω) ∂P)) (∫ ω, R₁ ω ∂P)
  linarith

/-- Unscaled (`ε̂ = 1`) `1`-Wasserstein exponential approximation bound for a stationary reflected
step `Q⁺ = Q + D + U`. -/
theorem wassersteinEDist_one_map_expMeasure_le_of_reflected {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q Q_plus D U : Ω → ℝ}
    (hQ_meas : Measurable Q) (hQplus_meas : Measurable Q_plus)
    (hD_meas : Measurable D) (hU_meas : Measurable U)
    (hQ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q ω) (hU_nonneg : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hstep : ∀ᵐ ω ∂P, Q_plus ω = Q ω + D ω + U ω)
    (hlaw : P.map Q_plus = P.map Q) (hindep : IndepFun Q D P)
    (hQ_L2 : MemLp Q 2 P) (hD_L3 : MemLp D 3 P) (hU_L2 : MemLp U 2 P)
    (hQplusU_int : Integrable (fun ω ↦ Q_plus ω * U ω) P)
    {ε V : ℝ} (hε : 0 < ε) (hV : 0 < V) (hED : ∫ ω, D ω ∂P = -ε) :
    TauCeti.wassersteinEDist 1 (P.map Q) (expMeasure (2 * ε / V)) ≤
      ENNReal.ofReal (|∫ ω, (D ω) ^ 2 ∂P - V| / (2 * ε) +
        (2 / (3 * V)) * (∫ ω, |D ω| ^ 3 ∂P) +
        (1 / (2 * ε)) * (∫ ω, (U ω) ^ 2 ∂P) +
        (1 / ε) * (∫ ω, Q_plus ω * U ω ∂P)) :=
  wassersteinEDist_one_map_expMeasure_le_of_forall_lipschitzWith hQ_meas
    (hQ_L2.integrable one_le_two) (div_pos (mul_pos two_pos hε) hV) fun _ hh ↦
      abs_integral_sub_expMeasure_le_of_reflected_unscaled hQ_meas hQplus_meas hD_meas hU_meas
        hQ_nonneg hU_nonneg hstep hlaw hindep hQ_L2 hD_L3 hU_L2 hQplusU_int hε hV hED hh

/-- Scaled (`ε̂ > 0`) `1`-Lipschitz expectation bound for `ε̂ * Q` against
`expMeasure (2 * ε / (ε̂ * V))` under a stationary reflected step `Q⁺ = Q + D + U`
(`σ² = ε̂² * V`, `θ = ε̂ * ε`, `λ = 2 * θ / σ² = 2 * ε / (ε̂ * V)`). -/
theorem abs_integral_sub_expMeasure_le_of_reflected {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q Q_plus D U : Ω → ℝ}
    (hQ_meas : Measurable Q) (hQplus_meas : Measurable Q_plus)
    (hD_meas : Measurable D) (hU_meas : Measurable U)
    (hQ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q ω) (hU_nonneg : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hstep : ∀ᵐ ω ∂P, Q_plus ω = Q ω + D ω + U ω)
    (hlaw : P.map Q_plus = P.map Q) (hindep : IndepFun Q D P)
    (hQ_L2 : MemLp Q 2 P) (hD_L3 : MemLp D 3 P) (hU_L2 : MemLp U 2 P)
    (hQplusU_int : Integrable (fun ω ↦ Q_plus ω * U ω) P)
    {ε_hat ε V : ℝ} (hε_hat : 0 < ε_hat) (hε : 0 < ε) (hV : 0 < V)
    (hED : ∫ ω, D ω ∂P = -ε) {h : ℝ → ℝ} (hh : LipschitzWith 1 h) :
    |∫ ω, h (ε_hat * Q ω) ∂P - ∫ y, h y ∂expMeasure (2 * ε / (ε_hat * V))| ≤
      (|∫ ω, (D ω) ^ 2 ∂P - V| / (2 * ε)) * ε_hat +
        (2 * ε_hat / (3 * V)) * (∫ ω, |D ω| ^ 3 ∂P) +
        (ε_hat / (2 * ε)) * (∫ ω, (U ω) ^ 2 ∂P) +
        (ε_hat / ε) * (∫ ω, Q_plus ω * U ω ∂P) := by
  have hlaw_s : P.map (fun ω ↦ ε_hat * Q_plus ω) = P.map (fun ω ↦ ε_hat * Q ω) := by
    have hm1 : P.map (fun ω ↦ ε_hat * Q_plus ω) = (P.map Q_plus).map (ε_hat * ·) :=
      (Measure.map_map (measurable_const_mul ε_hat) hQplus_meas).symm
    have hm2 : P.map (fun ω ↦ ε_hat * Q ω) = (P.map Q).map (ε_hat * ·) :=
      (Measure.map_map (measurable_const_mul ε_hat) hQ_meas).symm
    rw [hm1, hlaw, hm2]
  have hindep_s : IndepFun (fun ω ↦ ε_hat * Q ω) (fun ω ↦ ε_hat * D ω) P :=
    hindep.comp (measurable_const_mul ε_hat) (measurable_const_mul ε_hat)
  have hQpU_s : Integrable (fun ω ↦ (ε_hat * Q_plus ω) * (ε_hat * U ω)) P :=
    (hQplusU_int.const_mul (ε_hat ^ 2)).congr (ae_of_all _ fun ω ↦ by simp; ring)
  have hED_s : ∫ ω, ε_hat * D ω ∂P = -(ε_hat * ε) := by rw [integral_const_mul, hED]; ring
  have hraw := abs_integral_sub_expMeasure_le_of_reflected_unscaled
    (hQ_meas.const_mul ε_hat) (hQplus_meas.const_mul ε_hat)
    (hD_meas.const_mul ε_hat) (hU_meas.const_mul ε_hat)
    (hQ_nonneg.mono fun ω hω ↦ mul_nonneg hε_hat.le hω)
    (hU_nonneg.mono fun ω hω ↦ mul_nonneg hε_hat.le hω)
    (hstep.mono fun ω hω ↦ by rw [hω]; ring)
    hlaw_s hindep_s (hQ_L2.const_mul ε_hat) (hD_L3.const_mul ε_hat) (hU_L2.const_mul ε_hat)
    hQpU_s (mul_pos hε_hat hε) (mul_pos (sq_pos_of_pos hε_hat) hV) hED_s hh
  have hrate : 2 * (ε_hat * ε) / (ε_hat ^ 2 * V) = 2 * ε / (ε_hat * V) := by
    field_simp [hε_hat.ne', hV.ne']
  have hD2_s : (∫ ω, (ε_hat * D ω) ^ 2 ∂P) - ε_hat ^ 2 * V =
      ε_hat ^ 2 * ((∫ ω, (D ω) ^ 2 ∂P) - V) := by
    rw [show (fun ω ↦ (ε_hat * D ω) ^ 2) = fun ω ↦ ε_hat ^ 2 * (D ω) ^ 2 by ext ω; ring,
      integral_const_mul]; ring
  have hD3_s : (∫ ω, |ε_hat * D ω| ^ 3 ∂P) = ε_hat ^ 3 * ∫ ω, |D ω| ^ 3 ∂P := by
    rw [show (fun ω ↦ |ε_hat * D ω| ^ 3) = fun ω ↦ ε_hat ^ 3 * |D ω| ^ 3 by
      ext ω; rw [abs_mul, abs_of_pos hε_hat]; ring, integral_const_mul]
  have hU2_s : (∫ ω, (ε_hat * U ω) ^ 2 ∂P) = ε_hat ^ 2 * ∫ ω, (U ω) ^ 2 ∂P := by
    rw [show (fun ω ↦ (ε_hat * U ω) ^ 2) = fun ω ↦ ε_hat ^ 2 * (U ω) ^ 2 by ext ω; ring,
      integral_const_mul]
  have hQU_s : (∫ ω, (ε_hat * Q_plus ω) * (ε_hat * U ω) ∂P) =
      ε_hat ^ 2 * ∫ ω, Q_plus ω * U ω ∂P := by
    rw [show (fun ω ↦ (ε_hat * Q_plus ω) * (ε_hat * U ω)) =
      fun ω ↦ ε_hat ^ 2 * (Q_plus ω * U ω) by ext ω; ring, integral_const_mul]
  rw [hrate, hD2_s, abs_mul, abs_of_pos (sq_pos_of_pos hε_hat), hD3_s, hU2_s, hQU_s] at hraw
  exact hraw.trans_eq (by field_simp [hε_hat.ne', hε.ne', hV.ne'])

/-- **Quantitative `1`-Wasserstein Exponential Approximation Bound for Stationary Reflected
Steps**: for `ε̂ > 0`, `ε = -𝔼[D] > 0`, and `V > 0`, the scaled stationary queue/reflected state
`ε̂ * Q` satisfies
`W₁(P.map (ε̂ * Q ·), expMeasure (2 * ε / (ε̂ * V))) ≤ (|𝔼[D²] - V| / (2 * ε)) * ε̂ +
(2 * ε̂ / (3 * V)) * 𝔼[|D|³] + (ε̂ / (2 * ε)) * 𝔼[U²] + (ε̂ / ε) * 𝔼[Q⁺ * U]`. -/
theorem wassersteinEDist_one_map_const_mul_expMeasure_le_of_reflected {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Q Q_plus D U : Ω → ℝ}
    (hQ_meas : Measurable Q) (hQplus_meas : Measurable Q_plus)
    (hD_meas : Measurable D) (hU_meas : Measurable U)
    (hQ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q ω) (hU_nonneg : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hstep : ∀ᵐ ω ∂P, Q_plus ω = Q ω + D ω + U ω)
    (hlaw : P.map Q_plus = P.map Q) (hindep : IndepFun Q D P)
    (hQ_L2 : MemLp Q 2 P) (hD_L3 : MemLp D 3 P) (hU_L2 : MemLp U 2 P)
    (hQplusU_int : Integrable (fun ω ↦ Q_plus ω * U ω) P)
    {ε_hat ε V : ℝ} (hε_hat : 0 < ε_hat) (hε : 0 < ε) (hV : 0 < V)
    (hED : ∫ ω, D ω ∂P = -ε) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ε_hat * Q ω))
        (expMeasure (2 * ε / (ε_hat * V))) ≤
      ENNReal.ofReal ((|∫ ω, (D ω) ^ 2 ∂P - V| / (2 * ε)) * ε_hat +
        (2 * ε_hat / (3 * V)) * (∫ ω, |D ω| ^ 3 ∂P) +
        (ε_hat / (2 * ε)) * (∫ ω, (U ω) ^ 2 ∂P) +
        (ε_hat / ε) * (∫ ω, Q_plus ω * U ω ∂P)) :=
  wassersteinEDist_one_map_expMeasure_le_of_forall_lipschitzWith (hQ_meas.const_mul ε_hat)
    ((hQ_L2.integrable one_le_two).const_mul ε_hat)
    (div_pos (mul_pos two_pos hε) (mul_pos hε_hat hV))
    fun _ hh ↦ abs_integral_sub_expMeasure_le_of_reflected hQ_meas hQplus_meas hD_meas hU_meas
      hQ_nonneg hU_nonneg hstep hlaw hindep hQ_L2 hD_L3 hU_L2 hQplusU_int hε_hat hε hV hED hh

/-- Variance specialization (`V = Var[D; P] > 0`) of
`wassersteinEDist_one_map_const_mul_expMeasure_le_of_reflected`: since
`𝔼[D²] - Var[D; P] = (𝔼[D])² = ε²`, the leading drift-variance mismatch term simplifies directly
to `(1 / 2) * ε * ε̂`. -/
theorem wassersteinEDist_one_map_const_mul_expMeasure_le_of_reflected_variance {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Q Q_plus D U : Ω → ℝ}
    (hQ_meas : Measurable Q) (hQplus_meas : Measurable Q_plus)
    (hD_meas : Measurable D) (hU_meas : Measurable U)
    (hQ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Q ω) (hU_nonneg : ∀ᵐ ω ∂P, 0 ≤ U ω)
    (hstep : ∀ᵐ ω ∂P, Q_plus ω = Q ω + D ω + U ω)
    (hlaw : P.map Q_plus = P.map Q) (hindep : IndepFun Q D P)
    (hQ_L2 : MemLp Q 2 P) (hD_L3 : MemLp D 3 P) (hU_L2 : MemLp U 2 P)
    (hQplusU_int : Integrable (fun ω ↦ Q_plus ω * U ω) P)
    {ε_hat ε : ℝ} (hε_hat : 0 < ε_hat) (hε : 0 < ε) (hVar : 0 < Var[D; P])
    (hED : ∫ ω, D ω ∂P = -ε) :
    TauCeti.wassersteinEDist 1 (P.map (fun ω ↦ ε_hat * Q ω))
        (expMeasure (2 * ε / (ε_hat * Var[D; P]))) ≤
      ENNReal.ofReal ((1 / 2) * ε * ε_hat +
        (2 * ε_hat / (3 * Var[D; P])) * (∫ ω, |D ω| ^ 3 ∂P) +
        (ε_hat / (2 * ε)) * (∫ ω, (U ω) ^ 2 ∂P) +
        (ε_hat / ε) * (∫ ω, Q_plus ω * U ω ∂P)) := by
  have hD_L2 : MemLp D 2 P := hD_L3.mono_exponent (by norm_num)
  have hvar_eq : (∫ ω, (D ω) ^ 2 ∂P) - Var[D; P] = ε ^ 2 := by
    rw [variance_eq_sub hD_L2]; simp only [Pi.pow_apply, hED]; ring
  have h1 := wassersteinEDist_one_map_const_mul_expMeasure_le_of_reflected
    hQ_meas hQplus_meas hD_meas hU_meas hQ_nonneg hU_nonneg hstep hlaw hindep
    hQ_L2 hD_L3 hU_L2 hQplusU_int hε_hat hε hVar hED
  refine h1.trans_eq ?_
  congr 1
  rw [hvar_eq, abs_of_pos (sq_pos_of_pos hε)]
  field_simp [hε.ne', hVar.ne']

end ReflectedWasserstein

end ProbabilityTheory
