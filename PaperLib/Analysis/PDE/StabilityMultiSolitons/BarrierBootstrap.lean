module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.StabilityMultiSolitons.OrbitalStability
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exponential Separation Integrals and Quadratic–Cubic Barrier Bootstrap

In multi-soliton orbital stability arguments (such as the Martel–Merle–Tsai localized Weinstein
functional method), solitary waves separating at minimum relative speed `σ > 0` from initial
separation `L₀` generate exponentially decaying interaction errors `Real.exp (-γ * (L₀ + σ * t))`
whose time integral over `[0, T]` remains uniformly bounded as `T → ∞`, while the modulated
residual norm `r(t) = ‖ε(t)‖` satisfies a local-in-tube quadratic–cubic inequality
`(c / 2) * r(t) ^ 2 - C_nl * r(t) ^ 3 ≤ A + δ_lin * r(t)`. This module establishes, under
standard Lean axioms:

- Exact evaluation, nonnegativity, and uniform-in-time upper bounds for the exponential separation
  integral `∫ t in 0..T, Real.exp (-γ * (L₀ + σ * t))`
  (`PaperLib.Real.intervalIntegrable_exp_neg_separation`,
  `PaperLib.Real.integral_exp_neg_separation_eq`,
  `PaperLib.Real.integral_exp_neg_separation_nonneg`,
  `PaperLib.Real.integral_exp_neg_separation_le`,
  `PaperLib.Real.integral_exp_neg_separation_bounds`).
- The quadratic–cubic barrier threshold
  `PaperLib.Metric.barrierRadius r₀ c C_nl = min r₀ (c / (4 * C_nl))` and the pointwise
  Cauchy–Young cubic-absorption estimate `PaperLib.Metric.sq_le_of_quadratic_cubic_le`.
- Continuous-time quadratic–cubic barrier bootstrap theorems on compact intervals `[t₀, T]`
  (`PaperLib.Metric.le_and_sq_le_of_quadratic_cubic_Icc`) and half-lines `[t₀, ∞)`
  (`PaperLib.Metric.le_and_sq_le_of_quadratic_cubic_Ici`), derived from the connected-interval
  bootstrap principles in `PaperLib.Analysis.PDE.StabilityMultiSolitons.OrbitalStability` without
  requiring nonnegativity assumptions on `r`, `A`, or `δ_lin`.
- A supercritical initial-state sharpness counterwitness on `ℝ`
  (`PaperLib.Metric.barrier_bootstrap_supercritical_counterwitness`).

## Main definitions

- `PaperLib.Metric.barrierRadius`: quadratic–cubic barrier scale `min r₀ (c / (4 * C_nl))` below
  which a cubic remainder `C_nl * r ^ 3` is absorbed into `(c / 4) * r ^ 2`.

## Main results

- `PaperLib.Real.intervalIntegrable_exp_neg_separation`: interval integrability of
  `t ↦ Real.exp (-γ * (L₀ + σ * t))` on `[0, T]` for all `γ, σ, L₀, T : ℝ`.
- `PaperLib.Real.integral_exp_neg_separation_eq`: closed-form formula
  `∫ t in 0..T, Real.exp (-γ * (L₀ + σ * t))` as
  `(1 - Real.exp (-γ * σ * T)) / (γ * σ) * Real.exp (-γ * L₀)` for `γ ≠ 0` and `σ ≠ 0`.
- `PaperLib.Real.integral_exp_neg_separation_nonneg`,
  `PaperLib.Real.integral_exp_neg_separation_le`,
  `PaperLib.Real.integral_exp_neg_separation_bounds`: nonnegativity for `0 ≤ T` and uniform upper
  bound `1 / (γ * σ) * Real.exp (-γ * L₀)` for `0 < γ` and `0 < σ`.
- `PaperLib.Metric.barrierRadius_pos`, `PaperLib.Metric.barrierRadius_nonneg`,
  `PaperLib.Metric.sq_le_of_quadratic_cubic_le`: positivity, nonnegativity, and pointwise quadratic
  absorption bound under `C_nl * x ≤ c / 4`.
- `PaperLib.Metric.le_and_sq_le_of_quadratic_cubic_Icc`,
  `PaperLib.Metric.le_and_sq_le_of_quadratic_cubic_Ici`: continuous-time quadratic–cubic barrier
  bootstrap estimates on `Set.Icc t₀ T` and `Set.Ici t₀`.
- `PaperLib.Metric.barrier_bootstrap_supercritical_counterwitness`: supercritical initial-state
  counterwitness on `Set.Ici 0` showing sharpness of the initial barrier condition.

## References

- T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lect. Notes Math. 10, Amer. Math. Soc.,
  2003, DOI:10.1090/cln/010, ISBN 9780821833995.
- R. Côte, Y. Martel, and F. Merle, *Construction of multi-soliton solutions for the
  $L^2$-supercritical gKdV and NLS equations*, Rev. Mat. Iberoam. **27** (2011), 273–302,
  DOI:10.4171/rmi/636.
- F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations*, Springer, New York,
  2014, DOI:10.1007/978-1-4939-2181-2, ISBN 9781493921805.
- G. Perelman, *Asymptotic stability of multi-soliton solutions for nonlinear Schrödinger
  equations*, Comm. Partial Differential Equations **29** (2004), 1051–1095,
  DOI:10.1081/pde-200033754.
- M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*,
  SIAM J. Math. Anal. **16** (1985), 472–491, DOI:10.1137/0516034.

## Tags

multi-soliton, barrier bootstrap, exponential separation integral, quadratic-cubic inequality,
orbital stability
-/

public section

open Set intervalIntegral

namespace PaperLib.Real

section ExponentialSeparationIntegral

/-- For any parameters `γ, σ, L₀, T : ℝ`, the exponential separation interaction weight
`t ↦ Real.exp (-γ * (L₀ + σ * t))` is interval-integrable on `[0, T]` with respect to Lebesgue
measure. -/
theorem intervalIntegrable_exp_neg_separation (γ σ L₀ T : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ _root_.Real.exp (-γ * (L₀ + σ * t)))
      MeasureTheory.volume 0 T :=
  (_root_.Real.continuous_exp.comp
    (continuous_const.mul
      (continuous_const.add (continuous_const.mul continuous_id)))).intervalIntegrable 0 T

/-- Closed-form evaluation of the exponential separation integral over `[0, T]` for any nonzero
`γ ≠ 0`, `σ ≠ 0`, and arbitrary `L₀, T : ℝ`. -/
theorem integral_exp_neg_separation_eq {γ σ : ℝ} (hγ : γ ≠ 0) (hσ : σ ≠ 0) (L₀ T : ℝ) :
    (∫ t in (0 : ℝ)..T, _root_.Real.exp (-γ * (L₀ + σ * t))) =
      (1 - _root_.Real.exp (-γ * σ * T)) / (γ * σ) * _root_.Real.exp (-γ * L₀) := by
  have hγσ : -γ * σ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hγ) hσ
  have heq : (fun t : ℝ ↦ _root_.Real.exp (-γ * (L₀ + σ * t))) =
      fun t : ℝ ↦ _root_.Real.exp (-γ * L₀ + (-γ * σ) * t) := by
    ext t
    ring_nf
  rw [heq]
  have hmul :=
    mul_integral_comp_add_mul (f := _root_.Real.exp) (a := (0 : ℝ)) (b := T) (-γ * σ) (-γ * L₀)
  rw [integral_exp, mul_zero, add_zero, _root_.Real.exp_add] at hmul
  have hdiv : (∫ x in (0 : ℝ)..T, _root_.Real.exp (-γ * L₀ + -γ * σ * x)) =
      (_root_.Real.exp (-γ * L₀) * _root_.Real.exp (-γ * σ * T) -
        _root_.Real.exp (-γ * L₀)) / (-γ * σ) :=
    eq_div_of_mul_eq hγσ (by linarith)
  rw [hdiv]
  have hγσ' : γ * σ ≠ 0 := mul_ne_zero hγ hσ
  field_simp [hγσ, hγσ']
  ring

/-- Nonnegativity of the exponential separation integral over `[0, T]` whenever `0 ≤ T`. -/
theorem integral_exp_neg_separation_nonneg {T : ℝ} (hT : 0 ≤ T) (γ σ L₀ : ℝ) :
    0 ≤ ∫ t in (0 : ℝ)..T, _root_.Real.exp (-γ * (L₀ + σ * t)) :=
  integral_nonneg hT fun _ _ ↦ (_root_.Real.exp_pos _).le

/-- Uniform-in-time upper bound `1 / (γ * σ) * Real.exp (-γ * L₀)` for the exponential separation
integral whenever `0 < γ` and `0 < σ`, valid for every `L₀, T : ℝ`. -/
theorem integral_exp_neg_separation_le {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (L₀ T : ℝ) :
    (∫ t in (0 : ℝ)..T, _root_.Real.exp (-γ * (L₀ + σ * t))) ≤
      1 / (γ * σ) * _root_.Real.exp (-γ * L₀) := by
  rw [integral_exp_neg_separation_eq hγ.ne' hσ.ne' L₀ T]
  have hpos : 0 < γ * σ := mul_pos hγ hσ
  have hexpL : 0 ≤ _root_.Real.exp (-γ * L₀) := (_root_.Real.exp_pos _).le
  have hsub : 1 - _root_.Real.exp (-γ * σ * T) ≤ 1 := sub_le_self 1 (_root_.Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsub hpos.le) hexpL

/-- Combined nonnegativity and uniform-in-time upper bound for the exponential separation integral
on `[0, T]` when `0 < γ`, `0 < σ`, and `0 ≤ T`. -/
theorem integral_exp_neg_separation_bounds {γ σ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (L₀ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    0 ≤ (∫ t in (0 : ℝ)..T, _root_.Real.exp (-γ * (L₀ + σ * t))) ∧
      (∫ t in (0 : ℝ)..T, _root_.Real.exp (-γ * (L₀ + σ * t))) ≤
        1 / (γ * σ) * _root_.Real.exp (-γ * L₀) :=
  ⟨integral_exp_neg_separation_nonneg hT γ σ L₀, integral_exp_neg_separation_le hγ hσ L₀ T⟩

end ExponentialSeparationIntegral

end PaperLib.Real

namespace PaperLib.Metric

section BarrierBootstrap

/-- The quadratic–cubic barrier radius `min r₀ (c / (4 * C_nl))` below which a cubic remainder
`C_nl * r ^ 3` is absorbed into `(c / 4) * r ^ 2`. -/
noncomputable def barrierRadius (r₀ c C_nl : ℝ) : ℝ :=
  min r₀ (c / (4 * C_nl))

/-- Definitional expansion of `PaperLib.Metric.barrierRadius`. -/
theorem barrierRadius_def (r₀ c C_nl : ℝ) :
    barrierRadius r₀ c C_nl = min r₀ (c / (4 * C_nl)) := by
  rfl

/-- `PaperLib.Metric.barrierRadius r₀ c C_nl` never exceeds the tubular radius `r₀`. -/
@[simp, grind ←]
theorem barrierRadius_le_left (r₀ c C_nl : ℝ) :
    barrierRadius r₀ c C_nl ≤ r₀ :=
  min_le_left _ _

/-- `PaperLib.Metric.barrierRadius r₀ c C_nl` never exceeds the cubic turnover scale
`c / (4 * C_nl)`. -/
theorem barrierRadius_le_div (r₀ c C_nl : ℝ) :
    barrierRadius r₀ c C_nl ≤ c / (4 * C_nl) :=
  min_le_right _ _

/-- Positivity of `PaperLib.Metric.barrierRadius r₀ c C_nl` when `0 < r₀`, `0 < c`, and
`0 < C_nl`. -/
theorem barrierRadius_pos {r₀ c C_nl : ℝ} (hr₀ : 0 < r₀) (hc : 0 < c) (hCnl : 0 < C_nl) :
    0 < barrierRadius r₀ c C_nl :=
  lt_min hr₀ (div_pos hc (by positivity))

/-- Nonnegativity of `PaperLib.Metric.barrierRadius r₀ c C_nl` when `0 ≤ r₀`, `0 ≤ c`, and
`0 ≤ C_nl`. -/
theorem barrierRadius_nonneg {r₀ c C_nl : ℝ} (hr₀ : 0 ≤ r₀) (hc : 0 ≤ c) (hCnl : 0 ≤ C_nl) :
    0 ≤ barrierRadius r₀ c C_nl :=
  le_min hr₀ (div_nonneg hc (by positivity))

/-- When `r₀ = 0` and `0 ≤ c`, `0 ≤ C_nl`, the barrier radius vanishes. -/
@[simp, grind =]
theorem barrierRadius_zero_left {c C_nl : ℝ} (hc : 0 ≤ c) (hCnl : 0 ≤ C_nl) :
    barrierRadius 0 c C_nl = 0 :=
  min_eq_left (div_nonneg hc (by positivity))

/-- When `0 ≤ r₀` and `c = 0`, the barrier radius vanishes. -/
@[simp, grind =]
theorem barrierRadius_zero_mid {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (C_nl : ℝ) :
    barrierRadius r₀ 0 C_nl = 0 := by
  simp [barrierRadius_def, min_eq_right hr₀]

/-- When `0 ≤ r₀` and `C_nl = 0`, the barrier radius vanishes. -/
@[simp, grind =]
theorem barrierRadius_zero_right {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (c : ℝ) :
    barrierRadius r₀ c 0 = 0 := by
  simp [barrierRadius_def, min_eq_right hr₀]

/-- Pointwise quadratic–cubic absorption estimate: if `0 < c`, `C_nl * x ≤ c / 4`, and
`(c / 2) * x ^ 2 - C_nl * x ^ 3 ≤ A + δ_lin * x`, absorbing `C_nl * x ^ 3 ≤ (c / 4) * x ^ 2` and
applying Cauchy–Young to `δ_lin * x` yields `x ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2`
for arbitrary `x, A, δ_lin : ℝ`. -/
theorem sq_le_of_quadratic_cubic_le {c C_nl A δ_lin x : ℝ} (hc : 0 < c)
    (hcub : C_nl * x ≤ c / 4) (hineq : (c / 2) * x ^ 2 - C_nl * x ^ 3 ≤ A + δ_lin * x) :
    x ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 := by
  have hcub_absorb : C_nl * x ^ 3 ≤ (c / 4) * x ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hcub (sq_nonneg x)
    linarith [show C_nl * x * x ^ 2 = C_nl * x ^ 3 by ring]
  have hquad : (c / 4) * x ^ 2 ≤ A + δ_lin * x := by linarith
  have hyoung : δ_lin * x ≤ (c / 8) * x ^ 2 + (2 / c) * δ_lin ^ 2 := by
    have hsq : 0 ≤ ((c / 4) * x - δ_lin) ^ 2 := sq_nonneg _
    have hexp : ((c / 4) * x - δ_lin) ^ 2 =
        (c / 2) * ((c / 8) * x ^ 2 + (2 / c) * δ_lin ^ 2 - δ_lin * x) := by
      field_simp [hc.ne']
      ring
    rw [hexp] at hsq
    have hnonneg : 0 ≤ (c / 8) * x ^ 2 + (2 / c) * δ_lin ^ 2 - δ_lin * x :=
      nonneg_of_mul_nonneg_right hsq (half_pos hc)
    linarith
  have hc8 : (c / 8) * x ^ 2 ≤ A + (2 / c) * δ_lin ^ 2 := by linarith [hquad, hyoung]
  have hmul8 := mul_le_mul_of_nonneg_left hc8 (div_nonneg (by norm_num : (0 : ℝ) ≤ 8) hc.le)
  have lhs_eq : (8 / c) * ((c / 8) * x ^ 2) = x ^ 2 := by
    field_simp [hc.ne']
  have rhs_eq : (8 / c) * (A + (2 / c) * δ_lin ^ 2) = (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 := by
    field_simp [hc.ne']
    ring
  linarith

private lemma sq_le_and_le_half_barrierRadius {x r₀ c C_nl A δ_lin : ℝ}
    (hc : 0 < c) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hx_bar : x ≤ barrierRadius r₀ c C_nl)
    (hineq : x ≤ r₀ → (c / 2) * x ^ 2 - C_nl * x ^ 3 ≤ A + δ_lin * x)
    (hbudget : (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 ≤ (barrierRadius r₀ c C_nl / 2) ^ 2) :
    x ≤ barrierRadius r₀ c C_nl / 2 ∧ x ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 := by
  have hx_r₀ : x ≤ r₀ := hx_bar.trans (barrierRadius_le_left r₀ c C_nl)
  have hcub : C_nl * x ≤ c / 4 := by
    have hx_div : x ≤ c / (4 * C_nl) := hx_bar.trans (barrierRadius_le_div r₀ c C_nl)
    have hmul := mul_le_mul_of_nonneg_left hx_div hCnl.le
    have hrhs : C_nl * (c / (4 * C_nl)) = c / 4 := by
      field_simp [hCnl.ne']
    linarith
  have hsq : x ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 :=
    sq_le_of_quadratic_cubic_le hc hcub (hineq hx_r₀)
  have hr_pos : 0 < barrierRadius r₀ c C_nl / 2 := half_pos (barrierRadius_pos hr₀ hc hCnl)
  have hx_le : x ≤ barrierRadius r₀ c C_nl / 2 :=
    (abs_le_of_sq_le_sq' (hsq.trans hbudget) hr_pos.le).2
  exact ⟨hx_le, hsq⟩

/-- Continuous-time quadratic–cubic barrier bootstrap on a compact interval `[t₀, T]` (`t₀ ≤ T`):
if `r : ℝ → ℝ` is continuous on `Set.Icc t₀ T`, satisfies the local quadratic–cubic inequality
`(c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ A + δ_lin * r t` whenever `r t ≤ r₀` (`0 < c`, `0 < C_nl`,
`0 < r₀`), starts below `PaperLib.Metric.barrierRadius r₀ c C_nl / 2`, and has source/defect budget
`(8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 ≤ (PaperLib.Metric.barrierRadius r₀ c C_nl / 2) ^ 2`, then
for all `t ∈ Set.Icc t₀ T` both `r t ≤ PaperLib.Metric.barrierRadius r₀ c C_nl / 2` and
`r t ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2` hold. -/
theorem le_and_sq_le_of_quadratic_cubic_Icc {r : ℝ → ℝ} {t₀ T r₀ c C_nl A δ_lin : ℝ}
    (ht : t₀ ≤ T) (hcont : ContinuousOn r (Icc t₀ T))
    (hc : 0 < c) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hineq : ∀ t ∈ Icc t₀ T, r t ≤ r₀ → (c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ A + δ_lin * r t)
    (hinit : r t₀ ≤ barrierRadius r₀ c C_nl / 2)
    (hbudget : (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 ≤ (barrierRadius r₀ c C_nl / 2) ^ 2) :
    ∀ t ∈ Icc t₀ T,
      r t ≤ barrierRadius r₀ c C_nl / 2 ∧
        r t ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 := by
  have hr_pos : 0 < barrierRadius r₀ c C_nl := barrierRadius_pos hr₀ hc hCnl
  have htrap : ∀ t ∈ Icc t₀ T, r t ≤ barrierRadius r₀ c C_nl / 2 :=
    le_of_continuousOn_Icc_of_bootstrap ht (half_lt_self hr_pos) hcont hinit fun t htI hle ↦
      (sq_le_and_le_half_barrierRadius hc hCnl hr₀ hle (hineq t htI) hbudget).1
  intro t htI
  have hle_half : r t ≤ barrierRadius r₀ c C_nl / 2 := htrap t htI
  exact sq_le_and_le_half_barrierRadius hc hCnl hr₀
    (hle_half.trans (half_lt_self hr_pos).le) (hineq t htI) hbudget

/-- Continuous-time quadratic–cubic barrier bootstrap on the half-line `[t₀, ∞)`: if `r : ℝ → ℝ`
is continuous on `Set.Ici t₀`, satisfies `(c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ A + δ_lin * r t`
whenever `r t ≤ r₀` (`0 < c`, `0 < C_nl`, `0 < r₀`), starts at
`r t₀ ≤ PaperLib.Metric.barrierRadius r₀ c C_nl / 2`, and satisfies
`(8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 ≤ (PaperLib.Metric.barrierRadius r₀ c C_nl / 2) ^ 2`, then
`r t ≤ PaperLib.Metric.barrierRadius r₀ c C_nl / 2` and
`r t ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2` for every `t ≥ t₀`. -/
theorem le_and_sq_le_of_quadratic_cubic_Ici {r : ℝ → ℝ} {t₀ r₀ c C_nl A δ_lin : ℝ}
    (hcont : ContinuousOn r (Ici t₀))
    (hc : 0 < c) (hCnl : 0 < C_nl) (hr₀ : 0 < r₀)
    (hineq : ∀ t ≥ t₀, r t ≤ r₀ → (c / 2) * r t ^ 2 - C_nl * r t ^ 3 ≤ A + δ_lin * r t)
    (hinit : r t₀ ≤ barrierRadius r₀ c C_nl / 2)
    (hbudget : (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 ≤ (barrierRadius r₀ c C_nl / 2) ^ 2) :
    ∀ t ≥ t₀,
      r t ≤ barrierRadius r₀ c C_nl / 2 ∧
        r t ^ 2 ≤ (8 / c) * A + (16 / c ^ 2) * δ_lin ^ 2 := by
  intro t ht
  exact le_and_sq_le_of_quadratic_cubic_Icc ht (hcont.mono Icc_subset_Ici_self) hc hCnl hr₀
    (fun s hs ↦ hineq s hs.1) hinit hbudget t ⟨ht, le_rfl⟩

end BarrierBootstrap

section Witnesses

/-- Domain-authentic positive witness on `ℝ`: the strictly positive damped trajectory
`t ↦ (1 / 16) * Real.exp (-t)` on `Set.Ici 0` satisfies all hypotheses of
`PaperLib.Metric.le_and_sq_le_of_quadratic_cubic_Ici` with parameters `r₀ = 1`, `c = 2`,
`C_nl = 1`, `A = 1 / 256`, and `δ_lin = 0` (`PaperLib.Metric.barrierRadius 1 2 1 / 2 = 1 / 4`),
together with the resulting global sub-barrier and quadratic bounds on `[0, ∞)`. -/
private theorem barrier_bootstrap_damped_exp_witness :
    let r : ℝ → ℝ := fun t ↦ (1 / 16) * _root_.Real.exp (-t)
    ContinuousOn r (Ici 0) ∧
      (∀ t ≥ 0, 0 < r t) ∧
      (∀ t ≥ 0, r t ≤ 1 → (2 / 2) * r t ^ 2 - 1 * r t ^ 3 ≤ (1 / 256) + 0 * r t) ∧
      r 0 ≤ barrierRadius 1 2 1 / 2 ∧
      (8 / 2) * (1 / 256 : ℝ) + (16 / 2 ^ 2) * (0 : ℝ) ^ 2 ≤ (barrierRadius 1 2 1 / 2) ^ 2 ∧
      ∀ t ≥ 0, r t ≤ barrierRadius 1 2 1 / 2 ∧
        r t ^ 2 ≤ (8 / 2) * (1 / 256 : ℝ) + (16 / 2 ^ 2) * (0 : ℝ) ^ 2 := by
  dsimp only
  have hbar : barrierRadius 1 2 1 = 1 / 2 := by
    rw [barrierRadius_def]
    norm_num
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 / 16) * _root_.Real.exp (-t)) (Ici 0) :=
    (continuous_const.mul (_root_.Real.continuous_exp.comp continuous_neg)).continuousOn
  have hpos : ∀ t ≥ (0 : ℝ), 0 < (1 / 16) * _root_.Real.exp (-t) := fun t _ ↦
    mul_pos (by norm_num) (_root_.Real.exp_pos _)
  have hineq : ∀ t ≥ (0 : ℝ), (1 / 16) * _root_.Real.exp (-t) ≤ 1 →
      (2 / 2) * ((1 / 16) * _root_.Real.exp (-t)) ^ 2 -
          1 * ((1 / 16) * _root_.Real.exp (-t)) ^ 3 ≤
        (1 / 256) + 0 * ((1 / 16) * _root_.Real.exp (-t)) := by
    intro t ht _
    have hexp_le : _root_.Real.exp (-t) ≤ 1 := _root_.Real.exp_le_one_iff.mpr (by linarith)
    have hr_nonneg : 0 ≤ (1 / 16) * _root_.Real.exp (-t) := (hpos t ht).le
    have hr_le : (1 / 16) * _root_.Real.exp (-t) ≤ 1 / 16 := by linarith
    have hsq_le : ((1 / 16) * _root_.Real.exp (-t)) ^ 2 ≤ (1 / 16 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hr_nonneg hr_le 2
    have hcub_nonneg : 0 ≤ ((1 / 16) * _root_.Real.exp (-t)) ^ 3 := pow_nonneg hr_nonneg 3
    linarith
  have hinit : (1 / 16) * _root_.Real.exp (-(0 : ℝ)) ≤ barrierRadius 1 2 1 / 2 := by
    rw [hbar, neg_zero, _root_.Real.exp_zero]
    norm_num
  have hbudget :
      (8 / 2) * (1 / 256 : ℝ) + (16 / 2 ^ 2) * (0 : ℝ) ^ 2 ≤ (barrierRadius 1 2 1 / 2) ^ 2 := by
    rw [hbar]
    norm_num
  refine ⟨hcont, hpos, hineq, hinit, hbudget, ?_⟩
  exact le_and_sq_le_of_quadratic_cubic_Ici hcont (by norm_num) (by norm_num) (by norm_num)
    hineq hinit hbudget

/-- Domain-authentic negative witness on `ℝ`: the constant supercritical trajectory `r(t) = 1` on
`Set.Ici 0` satisfies continuity, the local quadratic–cubic energy inequality `(c / 2) * r ^ 2 -
C_nl * r ^ 3 = 0 ≤ 1 / 256`, and the source budget bound for `r₀ = 1`, `c = 2`, `C_nl = 1`,
`A = 1 / 256`, `δ_lin = 0`, yet starts above the barrier threshold
`r(0) = 1 > PaperLib.Metric.barrierRadius 1 2 1 / 2 = 1 / 4` and violates the sub-barrier
conclusion on `[0, ∞)`. -/
theorem barrier_bootstrap_supercritical_counterwitness :
    let r : ℝ → ℝ := fun _ ↦ 1
    ContinuousOn r (Ici 0) ∧
      (∀ t ≥ 0, r t ≤ 1 → (2 / 2) * r t ^ 2 - 1 * r t ^ 3 ≤ (1 / 256) + 0 * r t) ∧
      (8 / 2) * (1 / 256 : ℝ) + (16 / 2 ^ 2) * (0 : ℝ) ^ 2 ≤ (barrierRadius 1 2 1 / 2) ^ 2 ∧
      ¬ ∀ t ≥ (0 : ℝ), r t ≤ barrierRadius 1 2 1 / 2 := by
  dsimp only
  have hbar : barrierRadius 1 2 1 = 1 / 2 := by
    rw [barrierRadius_def]
    norm_num
  refine ⟨continuousOn_const, ?_, ?_, ?_⟩
  · intro _ _ _
    norm_num
  · rw [hbar]
    norm_num
  · intro h
    have h0 := h 0 le_rfl
    rw [hbar] at h0
    linarith

end Witnesses

end PaperLib.Metric
