module

public import Mathlib.Analysis.SpecialFunctions.Log.InvLog
public import Mathlib.NumberTheory.AbelSummation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.MeanValue

/-!
# Offset Logarithmic Integrals and Abel Summation by Parts for Prime Counting

This module establishes the offset Eulerian logarithmic integral `loMellinLi`, its Stark
exceptional-zero power variant `loMellinLiPow`, exact Abel partial summation between weighted
Chebyshev sums `loMellinTheta` and prime-counting sums `loMellinPi`, and quantitative error
propagation (both uniform $E / \log 2$ and $\sqrt{x}$-split $2 E / \log x + O(B \sqrt{x} / \log x)$
forms, with and without an exceptional real zero $\beta_0 \in (0, 1)$), proved unconditionally
under standard Lean axioms:

1. **Offset logarithmic integral `loMellinLi` and power integral `loMellinLiPow`**:
   interval integrability, monotonicity, strict positivity, fundamental-theorem derivatives on
   $(2, \infty)$, integration by parts
   $\mathrm{li}(x) = x / \log x - 2 / \log 2 + \int_2^x dt / (\log t)^2$, and explicit bounds
   $(x - 2) / \log x \le \mathrm{li}(x) \le x / \log x + 2 x / (\log x)^2$ ($x \ge e^2$).
2. **Weighted counting sums `loMellinPi`, `loMellinTheta`, and exact Abel bridge**:
   shell decomposition $\theta_c(X_2) - \theta_c(X_1)$, exact partial summation
   $\pi_c(x) = \theta_c(x) / \log x + \int_2^x \theta_c(t) / (t (\log t)^2)\,dt$, telescoping
   identity $1 / \log x + \int_2^x dt / (t (\log t)^2) = 1 / \log 2$, and main-term Abel
   representations for $t - 2$ and $(t^{\beta_0} - 2^{\beta_0}) / \beta_0$.
3. **Quantitative $\theta_c \to \pi_c$ error propagation (without and with Stark zero)**:
   monotone-error propagation, exact $E / \log 2$ uniform bounds, and $\sqrt{x}$-split
   $2 E / \log x + B (\sqrt{x} - 2) / (\log 2)^2$ ($x \ge 4$) and
   $2 E / \log x + 4 B \sqrt{x} / \log x$ ($x \ge e^4$) bounds.
4. **Concrete witnesses and second-order asymptotic sharpness**:
   explicit evaluations on $\mathrm{li}(e^2)$, $\mathrm{li}_{1/2}(e^2)$, constant weight, and
   even-parity weight, plus the sharpness bound
   $\mathrm{li}(x) - x / \log x \ge (x - 2 e^2) / (\log x)^2 > 0$ for all $x \ge e^3$.

## Main declarations

- `NumberField.StarkLagarias.loMellinLi`, `NumberField.StarkLagarias.loMellinLiPow`:
  offset logarithmic integral $\int_2^x (\log t)^{-1}\,dt$ and exceptional-power integral
  $\int_2^x t^{\beta - 1} (\log t)^{-1}\,dt$.
- `NumberField.StarkLagarias.loMellin_li_eq_div_log_sub_add_integral`,
  `NumberField.StarkLagarias.loMellin_li_ge_sub_div_log`,
  `NumberField.StarkLagarias.loMellin_li_le_div_log_add_two_div_sq`:
  integration by parts and explicit elementary bounds on `loMellinLi`.
- `NumberField.StarkLagarias.loMellinPi`, `NumberField.StarkLagarias.loMellinTheta`,
  `NumberField.StarkLagarias.loMellin_pi_eq_theta_div_log_add_integral`:
  weighted prime-counting and Chebyshev sums on $[2, \lfloor x \rfloor]$ and exact Abel summation.
- `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_le_div_log_two`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_le_sqrt_split`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_le_sqrt_div_log`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_exc_le_div_log_two`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_exc_le_sqrt_split`,
  `NumberField.StarkLagarias.loMellin_abs_pi_sub_li_exc_le_sqrt_div_log`:
  quantitative $\theta_c \to \pi_c$ error propagation without and with a Stark exceptional zero.
- `NumberField.StarkLagarias.loMellin_li_sub_div_log_ge`:
  $\Theta(x / (\log x)^2)$ sharpness obstruction against naive $x / \log x$ main-term replacement.

## References

- J. C. Lagarias and A. M. Odlyzko, *Effective versions of the Chebotarev density theorem*, in
  *Algebraic Number Fields* (Durham Symposium, 1975), Academic Press, London, 1977, pp. 409–464.
- H. Davenport, *Multiplicative Number Theory*, 3rd ed., Graduate Texts in Mathematics 74,
  Springer, New York, 2000, Chapters 17–20.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators Interval Topology

namespace NumberField.StarkLagarias

/-! ### Part 1: Offset Logarithmic Integral `loMellinLi` and Power Variant `loMellinLiPow` -/

/-- Offset Eulerian logarithmic integral $\mathrm{li}(x) = \int_2^x (\log t)^{-1}\,dt$. -/
def loMellinLi (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

/-- Exceptional-power logarithmic integral $\int_2^x t^{\beta - 1} (\log t)^{-1}\,dt$. -/
def loMellinLiPow (β x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t

/-- Definitional expansion of `loMellinLi`. -/
theorem loMellin_li_def (x : ℝ) :
    loMellinLi x = ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ :=
  rfl

/-- Definitional expansion of `loMellinLiPow`. -/
theorem loMellin_liPow_def (β x : ℝ) :
    loMellinLiPow β x = ∫ t in (2 : ℝ)..x, t ^ (β - 1) / Real.log t :=
  rfl

/-- At the lower endpoint $x = 2$, `loMellinLi 2 = 0`. -/
@[simp]
theorem loMellin_li_two : loMellinLi 2 = 0 := by
  simp [loMellinLi]

/-- At the lower endpoint $x = 2$, `loMellinLiPow β 2 = 0`. -/
@[simp]
theorem loMellin_liPow_two (β : ℝ) : loMellinLiPow β 2 = 0 := by
  simp [loMellinLiPow]

/-- At $\beta = 1$, `loMellinLiPow 1 x` reduces identically to `loMellinLi x`. -/
@[simp]
theorem loMellin_liPow_one (x : ℝ) : loMellinLiPow 1 x = loMellinLi x := by
  simp [loMellinLiPow, loMellinLi, div_eq_mul_inv]

/-- Interval integrability of $(\log t)^{-1}$ on any interval inside $(1, \infty)$. -/
theorem loMellin_intervalIntegrable_inv_log {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
  exact ((Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos ht1).ne').continuousWithinAt

/-- Interval integrability of $(\log t)^{-1}$ on $[2, x]$ for $2 \le x$. -/
theorem loMellin_intervalIntegrable_inv_log_two {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 x :=
  loMellin_intervalIntegrable_inv_log (by norm_num) (by linarith)

/-- Interval integrability of $1 / (\log t)^2$ on any interval inside $(1, \infty)$. -/
theorem loMellin_intervalIntegrable_inv_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ 1 / (Real.log t) ^ 2) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
  have hlog : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos ht1).ne'
  exact (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
    hlog).continuousWithinAt

/-- Interval integrability of $t^{\beta - 1} / \log t$ on any interval inside $(1, \infty)$. -/
theorem loMellin_intervalIntegrable_rpow_div_log (β : ℝ) {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1) / Real.log t) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
  have ht0 : t ≠ 0 := by linarith
  have hid0 : id t ≠ 0 := ht0
  have hrpow : ContinuousAt (fun y : ℝ ↦ y ^ (β - 1)) t :=
    ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hid0)
  exact (hrpow.div (Real.continuousAt_log ht0) (Real.log_pos ht1).ne').continuousWithinAt

/-- Nonnegativity of `loMellinLi x` for $2 \le x$. -/
theorem loMellin_li_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ loMellinLi x :=
  intervalIntegral.integral_nonneg hx fun _ ht ↦
    inv_nonneg.mpr (Real.log_pos (by linarith [ht.1])).le

/-- Elementary lower bound $(x - 2) / \log x \le \mathrm{li}(x)$ for $2 \le x$. -/
theorem loMellin_li_ge_sub_div_log {x : ℝ} (hx : 2 ≤ x) :
    (x - 2) / Real.log x ≤ loMellinLi x := by
  rw [loMellin_li_def]
  have hconst : ∫ _t in (2 : ℝ)..x, (Real.log x)⁻¹ = (x - 2) / Real.log x := by
    rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hx intervalIntegrable_const
    (loMellin_intervalIntegrable_inv_log_two hx) fun t ht ↦ ?_
  exact inv_anti₀ (Real.log_pos (by linarith [ht.1]))
    (Real.log_le_log (by linarith [ht.1]) ht.2)

/-- Strict positivity of `loMellinLi x` for $2 < x$. -/
theorem loMellin_li_pos {x : ℝ} (hx : 2 < x) : 0 < loMellinLi x :=
  (div_pos (by linarith) (Real.log_pos (by linarith))).trans_le (loMellin_li_ge_sub_div_log hx.le)

/-- Monotonicity of `loMellinLi` on $[2, \infty)$. -/
theorem loMellin_li_mono : MonotoneOn loMellinLi (Set.Ici 2) := by
  intro x hx y _ hxy
  rw [Set.mem_Ici] at hx
  rw [loMellin_li_def, loMellin_li_def]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (loMellin_intervalIntegrable_inv_log_two hx)
    (loMellin_intervalIntegrable_inv_log (by linarith) (by linarith))
  have hnn : 0 ≤ ∫ t in x..y, (Real.log t)⁻¹ :=
    intervalIntegral.integral_nonneg hxy fun _ ht ↦
      inv_nonneg.mpr (Real.log_pos (by linarith [ht.1, hx])).le
  linarith

/-- Fundamental-theorem derivative $\mathrm{li}'(x) = (\log x)^{-1}$ for $2 < x$. -/
theorem loMellin_hasDerivAt_li {x : ℝ} (hx : 2 < x) :
    HasDerivAt loMellinLi (Real.log x)⁻¹ x := by
  have hint := loMellin_intervalIntegrable_inv_log_two hx.le
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ ↦ (Real.log t)⁻¹) (𝓝 x) :=
    Real.measurable_log.inv.stronglyMeasurable.stronglyMeasurableAtFilter
  have hcont : ContinuousAt (fun t : ℝ ↦ (Real.log t)⁻¹) x :=
    (Real.continuousAt_log (by linarith)).inv₀ (Real.log_pos (by linarith)).ne'
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hcont).hasDerivAt

/-- For $0 < \beta < 1$ and $2 \le x$, $0 \le \mathrm{liPow}(\beta, x) \le \mathrm{li}(x)$. -/
theorem loMellin_liPow_nonneg_and_le_li {β x : ℝ} (_hβ0 : 0 < β) (hβ1 : β < 1) (hx : 2 ≤ x) :
    0 ≤ loMellinLiPow β x ∧ loMellinLiPow β x ≤ loMellinLi x := by
  refine ⟨?_, ?_⟩
  · refine intervalIntegral.integral_nonneg hx fun t ht ↦ ?_
    exact div_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
      (Real.log_pos (by linarith [ht.1])).le
  · refine intervalIntegral.integral_mono_on hx
      (loMellin_intervalIntegrable_rpow_div_log β (by norm_num) (by linarith))
      (loMellin_intervalIntegrable_inv_log_two hx) fun t ht ↦ ?_
    have hpow_le : t ^ (β - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (div_le_div_of_nonneg_right hpow_le hlog_pos.le).trans_eq (one_div _)

/-- Fundamental-theorem derivative of `loMellinLiPow β` for $2 < x$. -/
theorem loMellin_hasDerivAt_liPow (β : ℝ) {x : ℝ} (hx : 2 < x) :
    HasDerivAt (loMellinLiPow β) (x ^ (β - 1) / Real.log x) x := by
  have hint := loMellin_intervalIntegrable_rpow_div_log β (a := 2) (b := x)
    (by norm_num) (by linarith)
  have hmeas : StronglyMeasurableAtFilter (fun t : ℝ ↦ t ^ (β - 1) / Real.log t) (𝓝 x) :=
    ((measurable_id.pow_const (β - 1)).div
      Real.measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter
  have hid0 : id x ≠ 0 := by
    change x ≠ 0
    linarith
  have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (β - 1) / Real.log t) x :=
    (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hid0)).div
      (Real.continuousAt_log (by linarith)) (Real.log_pos (by linarith)).ne'
  exact (intervalIntegral.integral_hasStrictDerivAt_right hint hmeas hcont).hasDerivAt

/-- Exact integral $\int_2^x t^{\beta - 1}\,dt = (x^\beta - 2^\beta) / \beta$ for $\beta > 0$
and $2 \le x$. -/
theorem loMellin_integral_rpow_sub_one {β x : ℝ} (hβ : 0 < β) (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, t ^ (β - 1) = (x ^ β - (2 : ℝ) ^ β) / β := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ y ^ β / β) (t ^ (β - 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have hd := (Real.hasDerivAt_rpow_const (x := t) (p := β)
      (Or.inl (by linarith [ht.1]))).div_const β
    exact hd.congr_deriv (mul_div_cancel_left₀ _ hβ.ne')
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ (β - 1)) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have hid0 : id t ≠ 0 := by
      change t ≠ 0
      linarith [ht.1]
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hid0)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

/-- Integration-by-parts identity on $[2, x]$ ($2 \le x$):
$\mathrm{li}(x) = x / \log x - 2 / \log 2 + \int_2^x 1 / (\log t)^2\,dt$. -/
theorem loMellin_li_eq_div_log_sub_add_integral {x : ℝ} (hx : 2 ≤ x) :
    loMellinLi x =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ y * (Real.log y)⁻¹)
        ((Real.log t)⁻¹ - 1 / (Real.log t) ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd := (hasDerivAt_id' t).mul
      (Real.hasDerivAt_inv_log ht0 (by linarith [ht.1]) (by linarith [ht.1]))
    refine hd.congr_deriv ?_
    field_simp [ht0]
    ring
  have hint1 := loMellin_intervalIntegrable_inv_log_two hx
  have hint2 := loMellin_intervalIntegrable_inv_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  rw [loMellin_li_def]
  simp only [div_eq_mul_inv] at hftc ⊢
  linarith

/-! #### Convexity Trapezoidal Lemma and Elementary Upper Bound on `loMellinLi` -/

/-- Secant upper bound on $(\log t)^{-1}$ for $1 < a \le t \le b$ via the mean value theorem. -/
private lemma inv_log_le_secant {a b t : ℝ} (ha : 1 < a) (hat : a ≤ t) (htb : t ≤ b) :
    (Real.log t)⁻¹ ≤
      (Real.log a)⁻¹ + ((Real.log b)⁻¹ - (Real.log a)⁻¹) / (b - a) * (t - a) := by
  rcases eq_or_lt_of_le hat with rfl | hat_lt
  · simp
  rcases eq_or_lt_of_le htb with h_eq | htb_lt
  · subst h_eq
    have hne : t - a ≠ 0 := by linarith
    rw [div_mul_cancel₀ _ hne]
    linarith
  let f : ℝ → ℝ := fun y ↦ (Real.log y)⁻¹
  let f' : ℝ → ℝ := fun y ↦ -y⁻¹ / (Real.log y) ^ 2
  have hcont1 : ContinuousOn f (Set.Icc a t) := fun y hy ↦
    ((Real.continuousAt_log (by linarith [hy.1])).inv₀
      (Real.log_pos (lt_of_lt_of_le ha hy.1)).ne').continuousWithinAt
  have hder1 : ∀ y ∈ Set.Ioo a t, HasDerivAt f (f' y) y := fun y hy ↦
    Real.hasDerivAt_inv_log (by linarith [hy.1]) (by linarith [hy.1]) (by linarith [hy.1])
  obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope f f' hat_lt hcont1 hder1
  have hcont2 : ContinuousOn f (Set.Icc t b) := fun y hy ↦
    ((Real.continuousAt_log (by linarith [hy.1])).inv₀
      (Real.log_pos (lt_of_lt_of_le (lt_trans ha hat_lt) hy.1)).ne').continuousWithinAt
  have hder2 : ∀ y ∈ Set.Ioo t b, HasDerivAt f (f' y) y := fun y hy ↦
    Real.hasDerivAt_inv_log (by linarith [hy.1]) (by linarith [hy.1]) (by linarith [hy.1])
  obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope f f' htb_lt hcont2 hder2
  have hξ₁_gt1 : 1 < ξ₁ := lt_trans ha hξ₁_mem.1
  have hξ₁_le_ξ₂ : ξ₁ ≤ ξ₂ := (hξ₁_mem.2.trans hξ₂_mem.1).le
  have hlog₁_pos : 0 < Real.log ξ₁ := Real.log_pos hξ₁_gt1
  have hlog_le : Real.log ξ₁ ≤ Real.log ξ₂ := Real.log_le_log (by linarith) hξ₁_le_ξ₂
  have hden_le : ξ₁ * (Real.log ξ₁) ^ 2 ≤ ξ₂ * (Real.log ξ₂) ^ 2 :=
    mul_le_mul hξ₁_le_ξ₂ (pow_le_pow_left₀ hlog₁_pos.le hlog_le 2) (by positivity) (by linarith)
  have hder_mono : f' ξ₁ ≤ f' ξ₂ := by
    dsimp only [f']
    have hrw1 : -ξ₁⁻¹ / (Real.log ξ₁) ^ 2 = -(1 / (ξ₁ * (Real.log ξ₁) ^ 2)) := by ring
    have hrw2 : -ξ₂⁻¹ / (Real.log ξ₂) ^ 2 = -(1 / (ξ₂ * (Real.log ξ₂) ^ 2)) := by ring
    rw [hrw1, hrw2]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) hden_le)
  have hslope_le : (f t - f a) / (t - a) ≤ (f b - f t) / (b - t) := by
    linarith [hξ₁_eq, hξ₂_eq, hder_mono]
  rw [div_le_div_iff₀ (by linarith : 0 < t - a) (by linarith : 0 < b - t)] at hslope_le
  have hdiv : f t - f a ≤ (f b - f a) / (b - a) * (t - a) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < b - a)]
    nlinarith
  dsimp only [f] at hdiv
  linarith

/-- Hermite–Hadamard trapezoidal upper bound on $\int_a^b (\log t)^{-1}\,dt$ for $1 < a \le b$. -/
private lemma integral_inv_log_le_trapezoid {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ t in a..b, (Real.log t)⁻¹ ≤ ((Real.log a)⁻¹ + (Real.log b)⁻¹) / 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  set m : ℝ := ((Real.log b)⁻¹ - (Real.log a)⁻¹) / (b - a)
  have hsec_cont : Continuous (fun t : ℝ ↦ (Real.log a)⁻¹ + m * (t - a)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hsec_int : IntervalIntegrable (fun t : ℝ ↦ (Real.log a)⁻¹ + m * (t - a)) volume a b :=
    hsec_cont.intervalIntegrable a b
  have hmono : ∫ t in a..b, (Real.log t)⁻¹ ≤
      ∫ t in a..b, ((Real.log a)⁻¹ + m * (t - a)) :=
    intervalIntegral.integral_mono_on hab
      (loMellin_intervalIntegrable_inv_log ha (lt_trans ha hab_lt)) hsec_int
      fun _ ht ↦ inv_log_le_secant ha ht.1 ht.2
  have hval : ∫ t in a..b, ((Real.log a)⁻¹ + m * (t - a)) =
      ((Real.log a)⁻¹ + (Real.log b)⁻¹) / 2 * (b - a) := by
    have hderiv : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun y : ℝ ↦ (Real.log a)⁻¹ * (y - a) + m / 2 * (y - a) ^ 2)
          ((Real.log a)⁻¹ + m * (t - a)) t := by
      intro t _
      have hd1 := ((hasDerivAt_id' t).sub_const a).const_mul (Real.log a)⁻¹
      have hd2 := (((hasDerivAt_id' t).sub_const a).pow 2).const_mul (m / 2)
      refine (hd1.add hd2).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hsec_int]
    have hne : b - a ≠ 0 := by linarith
    dsimp only [m]
    field_simp [hne]
    ring
  linarith

/-- Numerical check $\mathrm{li}(e^4) \le \frac{3}{8} e^4$ via trapezoidal quadrature on
$[2, e, e^2, e^3, e^4]$. -/
private lemma loMellin_li_exp_four_le :
    loMellinLi (Real.exp 4) ≤ (3 / 8 : ℝ) * Real.exp 4 := by
  have he_gt : (27182818 / 10000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_lt : Real.exp 1 < (27182819 / 10000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog2_gt : (6931471 / 10000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have hi1 := loMellin_intervalIntegrable_inv_log (a := 2) (b := Real.exp 1)
    (by norm_num) (by linarith)
  have hi2 := loMellin_intervalIntegrable_inv_log (a := Real.exp 1) (b := Real.exp 2)
    (by linarith) (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)])
  have hi3 := loMellin_intervalIntegrable_inv_log (a := Real.exp 2) (b := Real.exp 3)
    (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)])
    (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 3 by norm_num)])
  have hi4 := loMellin_intervalIntegrable_inv_log (a := Real.exp 3) (b := Real.exp 4)
    (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 3 by norm_num)])
    (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 4 by norm_num)])
  have hsplit : loMellinLi (Real.exp 4) =
      (∫ t in (2 : ℝ)..Real.exp 1, (Real.log t)⁻¹) +
      (∫ t in Real.exp 1..Real.exp 2, (Real.log t)⁻¹) +
      (∫ t in Real.exp 2..Real.exp 3, (Real.log t)⁻¹) +
      (∫ t in Real.exp 3..Real.exp 4, (Real.log t)⁻¹) := by
    rw [loMellin_li_def]
    have hs1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3
    have hs3 := intervalIntegral.integral_add_adjacent_intervals ((hi1.trans hi2).trans hi3) hi4
    linarith
  have ht1 := integral_inv_log_le_trapezoid (by norm_num : (1 : ℝ) < 2) (by linarith)
    (b := Real.exp 1)
  have ht2 := integral_inv_log_le_trapezoid (by linarith : (1 : ℝ) < Real.exp 1)
    (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2))
  have ht3 := integral_inv_log_le_trapezoid
    (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 2 by norm_num)] : (1 : ℝ) < Real.exp 2)
    (Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 3))
  have ht4 := integral_inv_log_le_trapezoid
    (by linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 3 by norm_num)] : (1 : ℝ) < Real.exp 3)
    (Real.exp_le_exp.mpr (by norm_num : (3 : ℝ) ≤ 4))
  simp only [Real.log_exp] at ht1 ht2 ht3 ht4
  have hinv_log2 : (Real.log 2)⁻¹ ≤ 10000000 / 6931471 :=
    (inv_le_iff_one_le_mul₀ (by linarith : 0 < Real.log 2)).mpr (by linarith)
  have ht1' : ((Real.log 2)⁻¹ + 1⁻¹) / 2 * (Real.exp 1 - 2) ≤
      (10000000 / 6931471 + 1) / 2 * (Real.exp 1 - 2) := by
    have hnn : 0 ≤ Real.exp 1 - 2 := by linarith
    nlinarith
  have hsum_le : loMellinLi (Real.exp 4) ≤
      (10000000 / 6931471 + 1) / 2 * (Real.exp 1 - 2) +
      (1⁻¹ + (2 : ℝ)⁻¹) / 2 * (Real.exp 2 - Real.exp 1) +
      ((2 : ℝ)⁻¹ + (3 : ℝ)⁻¹) / 2 * (Real.exp 3 - Real.exp 2) +
      ((3 : ℝ)⁻¹ + (4 : ℝ)⁻¹) / 2 * (Real.exp 4 - Real.exp 3) := by
    linarith [hsplit, ht1, ht1', ht2, ht3, ht4]
  rw [he2, he3, he4] at hsum_le
  rw [he4]
  have he2_gt : (27182818 / 10000000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have he2_lt : (Real.exp 1) ^ 2 < (27182819 / 10000000 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ he_lt (by positivity) (by norm_num)
  have he3_gt : (27182818 / 10000000 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  have he3_lt : (Real.exp 1) ^ 3 < (27182819 / 10000000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he_lt (by positivity) (by norm_num)
  have he4_gt : (27182818 / 10000000 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
    pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
  norm_num at he2_gt he2_lt he3_gt he3_lt he4_gt hsum_le ⊢
  linarith

/-- Explicit elementary upper bound $\mathrm{li}(x) \le x / \log x + 2 x / (\log x)^2$ for all
$x \ge e^2$. -/
theorem loMellin_li_le_div_log_add_two_div_sq {x : ℝ} (hx : Real.exp 2 ≤ x) :
    loMellinLi x ≤ x / Real.log x + 2 * x / (Real.log x) ^ 2 := by
  let G : ℝ → ℝ := fun y ↦ y * (Real.log y)⁻¹ + 2 * y * ((Real.log y)⁻¹) ^ 2 - loMellinLi y
  let G' : ℝ → ℝ := fun y ↦ (Real.log y - 4) / (Real.log y) ^ 3
  have hG_deriv : ∀ y : ℝ, 2 < y → HasDerivAt G (G' y) y := by
    intro y hy
    have hy0 : y ≠ 0 := by linarith
    have hlog_ne : Real.log y ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hd_inv := Real.hasDerivAt_inv_log hy0 (by linarith) (by linarith)
    have hd1 := (hasDerivAt_id' y).mul hd_inv
    have hd2 := ((hasDerivAt_id' y).const_mul 2).mul (hd_inv.pow 2)
    have hd3 := loMellin_hasDerivAt_li hy
    refine ((hd1.add hd2).sub hd3).congr_deriv ?_
    dsimp only [G']
    change (1 : ℝ) * (Real.log y)⁻¹ + y * (-y⁻¹ / (Real.log y) ^ 2) +
        (2 * 1 * (Real.log y)⁻¹ ^ 2 +
          2 * y * ((2 : ℕ) * (Real.log y)⁻¹ ^ (2 - 1) * (-y⁻¹ / (Real.log y) ^ 2))) -
        (Real.log y)⁻¹ = (Real.log y - 4) / (Real.log y) ^ 3
    simp only [inv_eq_one_div, Nat.reduceSub, pow_one]
    field_simp [hy0, hlog_ne]
    ring
  have he2_gt2 : (2 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact lt_trans h1 (Real.exp_lt_exp.mpr (by norm_num))
  have hG_e4 : 0 ≤ G (Real.exp 4) := by
    dsimp only [G]
    rw [Real.log_exp]
    linarith [loMellin_li_exp_four_le]
  have hG_nn : 0 ≤ G x := by
    rcases le_or_gt x (Real.exp 4) with hle4 | hgt4
    · rcases eq_or_lt_of_le hle4 with rfl | hlt4
      · exact hG_e4
      · have hcont : ContinuousOn G (Set.Icc x (Real.exp 4)) := fun y hy ↦
          (hG_deriv y (lt_of_lt_of_le he2_gt2 (hx.trans hy.1))).continuousAt.continuousWithinAt
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope G G' hlt4 hcont
          fun y hy ↦ hG_deriv y (lt_of_lt_of_le he2_gt2 (hx.trans hy.1.le))
        have hξ_gt2 : 2 < ξ := lt_of_lt_of_le he2_gt2 (hx.trans hξ_mem.1.le)
        have hlog_le4 : Real.log ξ ≤ 4 := by
          rw [← Real.log_exp 4]
          exact Real.log_le_log (by linarith) hξ_mem.2.le
        have hlog_pos : 0 < Real.log ξ := Real.log_pos (by linarith)
        have hG'_np : G' ξ ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hlog_pos.le 3)
        have hpos : 0 < Real.exp 4 - x := by linarith
        have hmul : G (Real.exp 4) - G x ≤ 0 := by
          have h1 := mul_nonpos_of_nonpos_of_nonneg (hξ_eq ▸ hG'_np) hpos.le
          rwa [div_mul_cancel₀ _ hpos.ne'] at h1
        linarith
    · have hcont : ContinuousOn G (Set.Icc (Real.exp 4) x) := fun y hy ↦ by
        have hy2 : 2 < y := lt_of_lt_of_le
          (lt_trans he2_gt2 (Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 4))) hy.1
        exact (hG_deriv y hy2).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope G G' hgt4 hcont fun y hy ↦
        hG_deriv y (lt_trans he2_gt2
          ((Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 4)).trans hy.1))
      have hlog_ge4 : 4 ≤ Real.log ξ := by
        rw [← Real.log_exp 4]
        exact Real.log_le_log (Real.exp_pos 4) hξ_mem.1.le
      have hG'_nn : 0 ≤ G' ξ := div_nonneg (by linarith) (by positivity)
      have hpos : 0 < x - Real.exp 4 := by linarith
      have hmul : 0 ≤ G x - G (Real.exp 4) := by
        have h1 := mul_nonneg (hξ_eq ▸ hG'_nn) hpos.le
        rwa [div_mul_cancel₀ _ hpos.ne'] at h1
      linarith
  dsimp only [G] at hG_nn
  have hrw : x * (Real.log x)⁻¹ + 2 * x * ((Real.log x)⁻¹) ^ 2 =
      x / Real.log x + 2 * x / (Real.log x) ^ 2 := by
    rw [inv_pow]
    ring
  linarith

/-- Corollary of `loMellin_li_le_div_log_add_two_div_sq`: for $y \ge e^2$,
$\int_2^y 1 / (\log t)^2\,dt \le 2 y / (\log y)^2 + 2 / \log 2$. -/
theorem loMellin_integral_inv_log_sq_le {y : ℝ} (hy : Real.exp 2 ≤ y) :
    ∫ t in (2 : ℝ)..y, 1 / (Real.log t) ^ 2 ≤ 2 * y / (Real.log y) ^ 2 + 2 / Real.log 2 := by
  have hy2 : 2 ≤ y := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  linarith [loMellin_li_eq_div_log_sub_add_integral hy2, loMellin_li_le_div_log_add_two_div_sq hy]

/-! ### Part 2: Weighted Counting Functions `loMellinPi`, `loMellinTheta`, and Abel Bridge -/

/-- Weighted prime-norm counting sum $\pi_c(x) = \sum_{2 \le n \le \lfloor x \rfloor} c(n)$. -/
def loMellinPi (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor x), c n

/-- Weighted Chebyshev sum $\theta_c(x) = \sum_{2 \le n \le \lfloor x \rfloor} c(n) \log n$. -/
def loMellinTheta (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor x), c n * Real.log (n : ℝ)

/-- Definitional expansion of `loMellinPi`. -/
theorem loMellin_pi_def (c : ℕ → ℝ) (x : ℝ) :
    loMellinPi c x = ∑ n ∈ Finset.Icc 2 (Nat.floor x), c n :=
  rfl

/-- Definitional expansion of `loMellinTheta`. -/
theorem loMellin_theta_def (c : ℕ → ℝ) (x : ℝ) :
    loMellinTheta c x = ∑ n ∈ Finset.Icc 2 (Nat.floor x), c n * Real.log (n : ℝ) :=
  rfl

/-- For the identically zero weight, `loMellinPi (fun _ ↦ 0) x = 0`. -/
@[simp]
theorem loMellin_pi_zero_weight (x : ℝ) : loMellinPi (fun _ ↦ 0) x = 0 := by
  simp [loMellinPi]

/-- For the identically zero weight, `loMellinTheta (fun _ ↦ 0) x = 0`. -/
@[simp]
theorem loMellin_theta_zero_weight (x : ℝ) : loMellinTheta (fun _ ↦ 0) x = 0 := by
  simp [loMellinTheta]

/-- Vanishing of `loMellinPi c x` for $x < 2$. -/
theorem loMellin_pi_of_lt_two (c : ℕ → ℝ) {x : ℝ} (hx : x < 2) : loMellinPi c x = 0 := by
  rw [loMellin_pi_def]
  have hlt : Nat.floor x < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

/-- Vanishing of `loMellinTheta c x` for $x < 2$. -/
theorem loMellin_theta_of_lt_two (c : ℕ → ℝ) {x : ℝ} (hx : x < 2) : loMellinTheta c x = 0 := by
  rw [loMellin_theta_def]
  have hlt : Nat.floor x < 2 := (Nat.floor_lt' (by norm_num)).mpr hx
  rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]

/-- Nonnegativity of `loMellinPi c x` when $c \ge 0$ on $n \ge 2$. -/
theorem loMellin_pi_nonneg {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n) (x : ℝ) :
    0 ≤ loMellinPi c x :=
  Finset.sum_nonneg fun n hn ↦ hc n (Finset.mem_Icc.mp hn).1

/-- Nonnegativity of `loMellinTheta c x` when $c \ge 0$ on $n \ge 2$. -/
theorem loMellin_theta_nonneg {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n) (x : ℝ) :
    0 ≤ loMellinTheta c x := by
  refine Finset.sum_nonneg fun n hn ↦ ?_
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
  exact mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))

/-- Monotonicity of `loMellinPi c` when $c \ge 0$ on $n \ge 2$. -/
theorem loMellin_pi_mono {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n) :
    Monotone (loMellinPi c) := by
  intro x y hxy
  by_cases hy : y < 2
  · rw [loMellin_pi_of_lt_two c (lt_of_le_of_lt hxy hy), loMellin_pi_of_lt_two c hy]
  · push Not at hy
    by_cases hx : x < 2
    · rw [loMellin_pi_of_lt_two c hx]
      exact loMellin_pi_nonneg hc y
    · push Not at hx
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy))
        fun n hn _ ↦ hc n (Finset.mem_Icc.mp hn).1

/-- Monotonicity of `loMellinTheta c` when $c \ge 0$ on $n \ge 2$. -/
theorem loMellin_theta_mono {c : ℕ → ℝ} (hc : ∀ n, 2 ≤ n → 0 ≤ c n) :
    Monotone (loMellinTheta c) := by
  intro x y hxy
  by_cases hy : y < 2
  · rw [loMellin_theta_of_lt_two c (lt_of_le_of_lt hxy hy), loMellin_theta_of_lt_two c hy]
  · push Not at hy
    by_cases hx : x < 2
    · rw [loMellin_theta_of_lt_two c hx]
      exact loMellin_theta_nonneg hc y
    · push Not at hx
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy)) fun n hn _ ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      exact mul_nonneg (hc n hn2) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))

/-- Shell difference identity for $2 \le X_1 \le X_2$. -/
theorem loMellin_theta_shell_eq_sum_Ioc (c : ℕ → ℝ) {X₁ X₂ : ℝ}
    (hX₁ : 2 ≤ X₁) (hX : X₁ ≤ X₂) :
    loMellinTheta c X₂ - loMellinTheta c X₁ =
      ∑ n ∈ Finset.Ioc (Nat.floor X₁) (Nat.floor X₂), c n * Real.log (n : ℝ) := by
  rw [loMellin_theta_def, loMellin_theta_def]
  have hf1 : 2 ≤ Nat.floor X₁ := (Nat.le_floor_iff (by linarith)).mpr hX₁
  have hf2 : Nat.floor X₁ ≤ Nat.floor X₂ := Nat.floor_le_floor hX
  have hunion : Finset.Icc 2 (Nat.floor X₂) =
      Finset.Icc 2 (Nat.floor X₁) ∪ Finset.Ioc (Nat.floor X₁) (Nat.floor X₂) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (Nat.floor X₁))
      (Finset.Ioc (Nat.floor X₁) (Nat.floor X₂)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := (Finset.mem_Icc.mp hk1).2
    have h2 := (Finset.mem_Ioc.mp hk2).1
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring

/-- Interval integrability of $\theta_c(t) / (t (\log t)^2)$ on $a..b$ for $2 \le a \le b$. -/
theorem loMellin_intervalIntegrable_theta_div (c : ℕ → ℝ) {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ loMellinTheta c t / (t * (Real.log t) ^ 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  have hg_int : IntegrableOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Set.Icc a b) := by
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hden : t * (Real.log t) ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
    exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden).continuousWithinAt
  have hprod := integrableOn_mul_sum_Icc (fun n : ℕ ↦ c n * Real.log (n : ℝ)) (m := 2)
    (by linarith : (0 : ℝ) ≤ a) hg_int
  refine hprod.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  dsimp only [loMellinTheta]
  ring

/-- **Exact Abel partial-summation identity** for $2 \le x$:
$\pi_c(x) = \theta_c(x) / \log x + \int_2^x \theta_c(t) / (t (\log t)^2)\,dt$. -/
theorem loMellin_pi_eq_theta_div_log_add_integral (c : ℕ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    loMellinPi c x =
      loMellinTheta c x / Real.log x +
        ∫ t in (2 : ℝ)..x, loMellinTheta c t / (t * (Real.log t) ^ 2) := by
  let a : ℕ → ℝ := fun n ↦ if 2 ≤ n then c n * Real.log (n : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a]
  have ha1 : a 1 = 0 := by simp [a]
  have hsum_eq : ∀ m : ℕ, ∑ k ∈ Finset.Icc 0 m, a k =
      ∑ k ∈ Finset.Icc 2 m, c k * Real.log (k : ℝ) := by
    intro m
    rcases lt_or_ge m 2 with hm | hm
    · rw [Finset.Icc_eq_empty_of_lt hm, Finset.sum_empty]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hnot : ¬ 2 ≤ k := by omega
      simp [a, hnot]
    · have hsplit : Finset.Icc 0 m = {0, 1} ∪ Finset.Icc 2 m := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 m) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
        have h2 := (Finset.mem_Icc.mp hk2).1
        omega
      rw [hsplit, Finset.sum_union hdisj]
      have h01 : ∑ k ∈ ({0, 1} : Finset ℕ), a k = 0 := by simp [ha0, ha1]
      rw [h01, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      simp [a, hk2]
  have hpi_eq : loMellinPi c x = ∑ k ∈ Finset.Icc 0 (Nat.floor x), (Real.log (k : ℝ))⁻¹ * a k := by
    rw [loMellin_pi_def]
    have hf2 : 2 ≤ Nat.floor x := (Nat.le_floor_iff (by linarith)).mpr hx
    have hsplit : Finset.Icc 0 (Nat.floor x) = {0, 1} ∪ Finset.Icc 2 (Nat.floor x) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (Nat.floor x)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
      have h2 := (Finset.mem_Icc.mp hk2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h01 : ∑ k ∈ ({0, 1} : Finset ℕ), (Real.log (k : ℝ))⁻¹ * a k = 0 := by simp [ha0, ha1]
    rw [h01, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    simp only [a, hk2, ↓reduceIte]
    field_simp [hlog_ne]
  have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ (fun y : ℝ ↦ (Real.log y)⁻¹) t :=
    fun t ht ↦ Real.differentiableAt_inv_log (by linarith [ht.1]) (by linarith [ht.1])
      (by linarith [ht.1])
  have hf_int : IntegrableOn (deriv (fun y : ℝ ↦ (Real.log y)⁻¹)) (Set.Icc 2 x) := by
    rw [Real.deriv_inv_log]
    refine ContinuousOn.integrableOn_Icc fun t ht ↦ ?_
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog2 : (Real.log t) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'
    exact (((continuousAt_id.inv₀ ht0).neg).div
      ((Real.continuousAt_log ht0).pow 2) hlog2).continuousWithinAt
  rw [hpi_eq, sum_mul_eq_sub_integral_mul₁ a ha0 ha1 x hf_diff hf_int,
    ← intervalIntegral.integral_of_le hx]
  simp_rw [hsum_eq]
  have hint_eq : ∫ t in (2 : ℝ)..x,
      deriv (fun y : ℝ ↦ (Real.log y)⁻¹) t *
        ∑ k ∈ Finset.Icc 2 (Nat.floor t), c k * Real.log (k : ℝ) =
      -(∫ t in (2 : ℝ)..x, loMellinTheta c t / (t * (Real.log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.deriv_inv_log_apply]
    dsimp only [loMellinTheta]
    ring
  rw [hint_eq, sub_neg_eq_add]
  dsimp only [loMellinTheta]
  ring

/-! ### Part 3: Telescoping Antiderivative and Quantitative Error Propagation -/

/-- Exact telescoping antiderivative on any subinterval $[a, b] \subset (1, \infty)$:
$\int_a^b 1 / (t (\log t)^2)\,dt = 1 / \log a - 1 / \log b$. -/
theorem loMellin_integral_inv_mul_log_sq {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    ∫ t in a..b, 1 / (t * (Real.log t) ^ 2) = 1 / Real.log a - 1 / Real.log b := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ ↦ -(1 / Real.log y)) (1 / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
    have ht0 : t ≠ 0 := by linarith
    have hd := (Real.hasDerivAt_inv_log ht0 (by linarith) (by linarith)).neg
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with y
      simp [one_div]
    · field_simp [ht0]
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 / (t * (Real.log t) ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have ht1 : 1 < t := lt_of_lt_of_le (lt_min ha hb) ht.1
    have ht0 : t ≠ 0 := by linarith
    have hden : t * (Real.log t) ^ 2 ≠ 0 :=
      mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
    exact (continuousAt_const.div
      (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)) hden).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact telescoping identity $1 / \log x + \int_2^x 1 / (t (\log t)^2)\,dt = 1 / \log 2$ for
all $x > 1$. -/
theorem loMellin_inv_log_add_integral_eq {x : ℝ} (hx : 1 < x) :
    1 / Real.log x + ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2) = 1 / Real.log 2 := by
  rw [loMellin_integral_inv_mul_log_sq (by norm_num) hx]
  ring

private lemma intervalIntegrable_cont_div_mul_log_sq {M : ℝ → ℝ} {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) (hM : ContinuousOn M (Set.Icc a b)) :
    IntervalIntegrable (fun t : ℝ ↦ M t / (t * (Real.log t) ^ 2)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  refine ContinuousOn.integrableOn_Icc ?_
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
  have ht0 : t ≠ 0 := by linarith
  have hden : t * (Real.log t) ^ 2 ≠ 0 :=
    mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos ht1).ne')
  have hden_c : ContinuousWithinAt (fun y : ℝ ↦ y * (Real.log y) ^ 2) (Set.Icc a b) t :=
    (continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).continuousWithinAt
  exact (hM t ht).div hden_c hden

private lemma continuousOn_exc_main_term (δ η β₀ : ℝ) {x : ℝ} :
    ContinuousOn (fun t : ℝ ↦ δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀) (Set.Icc 2 x) := by
  intro t ht
  have hid0 : id t ≠ 0 := by
    change t ≠ 0
    linarith [ht.1]
  have hc1 : ContinuousAt (fun y : ℝ ↦ δ * (y - 2)) t :=
    continuousAt_const.mul (continuousAt_id.sub continuousAt_const)
  have hc2 : ContinuousAt (fun y : ℝ ↦ η * (y ^ β₀ - (2 : ℝ) ^ β₀) / β₀) t :=
    (continuousAt_const.mul ((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hid0)).sub continuousAt_const)).div_const β₀
  exact (hc1.sub hc2).continuousWithinAt

/-- Abel partial-summation representation of `loMellinLiPow β x` ($\beta > 0$, $2 \le x$). -/
theorem loMellin_liPow_eq_rpow_div_log_add_integral {β x : ℝ} (hβ : 0 < β) (hx : 2 ≤ x) :
    loMellinLiPow β x =
      ((x ^ β - (2 : ℝ) ^ β) / β) / Real.log x +
        ∫ t in (2 : ℝ)..x, ((t ^ β - (2 : ℝ) ^ β) / β) / (t * (Real.log t) ^ 2) := by
  let M : ℝ → ℝ := fun y ↦ (y ^ β - (2 : ℝ) ^ β) / β
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ M y * (Real.log y)⁻¹)
        (t ^ (β - 1) / Real.log t - M t / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hdM : HasDerivAt M (t ^ (β - 1)) t :=
      (((Real.hasDerivAt_rpow_const (x := t) (p := β)
        (Or.inl ht0)).sub_const ((2 : ℝ) ^ β)).div_const β).congr_deriv
        (mul_div_cancel_left₀ _ hβ.ne')
    have hdL := Real.hasDerivAt_inv_log ht0 (by linarith [ht.1]) (by linarith [ht.1])
    refine (hdM.mul hdL).congr_deriv ?_
    field_simp [ht0]
    ring
  have hint1 := loMellin_intervalIntegrable_rpow_div_log β (a := 2) (b := x)
    (by norm_num) (by linarith)
  have hint2 := intervalIntegrable_cont_div_mul_log_sq (M := M) (by norm_num) hx fun t ht ↦ by
    have hid0 : id t ≠ 0 := by
      change t ≠ 0
      linarith [ht.1]
    exact (((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hid0)).sub continuousAt_const).div_const β).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  have hM2 : M 2 = 0 := by simp [M]
  rw [hM2, zero_mul, sub_zero] at hftc
  rw [loMellin_liPow_def]
  dsimp only [M] at hftc ⊢
  rw [div_eq_mul_inv ((x ^ β - (2 : ℝ) ^ β) / β) (Real.log x)]
  linarith

/-- Special case $\beta = 1$: Abel representation of `loMellinLi x` matching the main term
$t - 2$ in $\theta_c(t)$ for $2 \le x$. -/
theorem loMellin_li_eq_sub_div_log_add_integral {x : ℝ} (hx : 2 ≤ x) :
    loMellinLi x =
      (x - 2) / Real.log x + ∫ t in (2 : ℝ)..x, (t - 2) / (t * (Real.log t) ^ 2) := by
  simpa using loMellin_liPow_eq_rpow_div_log_add_integral (β := 1) zero_lt_one hx

/-- Exact remainder identity without exceptional zero ($2 \le x$). -/
theorem loMellin_pi_sub_li_eq (c : ℕ → ℝ) (δ : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    loMellinPi c x - δ * loMellinLi x =
      (loMellinTheta c x - δ * (x - 2)) / Real.log x +
        ∫ t in (2 : ℝ)..x,
          (loMellinTheta c t - δ * (t - 2)) / (t * (Real.log t) ^ 2) := by
  have hpi := loMellin_pi_eq_theta_div_log_add_integral c hx
  have hli := loMellin_li_eq_sub_div_log_add_integral hx
  have hint_th := loMellin_intervalIntegrable_theta_div c (le_refl 2) hx
  have hint_lin := intervalIntegrable_cont_div_mul_log_sq (M := fun t ↦ t - 2) (by norm_num) hx
    (continuousOn_id.sub continuousOn_const)
  have hint_comb : ∫ t in (2 : ℝ)..x,
        (loMellinTheta c t - δ * (t - 2)) / (t * (Real.log t) ^ 2) =
      (∫ t in (2 : ℝ)..x, loMellinTheta c t / (t * (Real.log t) ^ 2)) -
        δ * ∫ t in (2 : ℝ)..x, (t - 2) / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hint_th (hint_lin.const_mul δ)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hint_comb, hpi, hli]
  ring

/-- Exact remainder identity with a Stark exceptional real zero $\beta_0 > 0$ ($2 \le x$). -/
theorem loMellin_pi_sub_li_add_liPow_eq (c : ℕ → ℝ) (δ η β₀ : ℝ) (hβ₀ : 0 < β₀)
    {x : ℝ} (hx : 2 ≤ x) :
    loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x) =
      (loMellinTheta c x - (δ * (x - 2) - η * (x ^ β₀ - (2 : ℝ) ^ β₀) / β₀)) / Real.log x +
        ∫ t in (2 : ℝ)..x,
          (loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)) /
            (t * (Real.log t) ^ 2) := by
  have hstd := loMellin_pi_sub_li_eq c δ hx
  have hpow := loMellin_liPow_eq_rpow_div_log_add_integral hβ₀ hx
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (loMellinTheta c t - δ * (t - 2)) / (t * (Real.log t) ^ 2)) volume 2 x := by
    have ha := loMellin_intervalIntegrable_theta_div c (le_refl 2) hx
    have hb := intervalIntegrable_cont_div_mul_log_sq (M := fun t ↦ δ * (t - 2)) (by norm_num) hx
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    exact (ha.sub hb).congr fun _ _ ↦ by ring
  have hint2 := intervalIntegrable_cont_div_mul_log_sq
    (M := fun t ↦ (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀) (by norm_num) hx fun t ht ↦ by
    have hid0 : id t ≠ 0 := by
      change t ≠ 0
      linarith [ht.1]
    exact (((ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl hid0)).sub continuousAt_const).div_const β₀).continuousWithinAt
  have hint_comb : ∫ t in (2 : ℝ)..x,
        (loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)) /
          (t * (Real.log t) ^ 2) =
      (∫ t in (2 : ℝ)..x, (loMellinTheta c t - δ * (t - 2)) / (t * (Real.log t) ^ 2)) +
        η * ∫ t in (2 : ℝ)..x, ((t ^ β₀ - (2 : ℝ) ^ β₀) / β₀) / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint1 (hint2.const_mul η)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hint_comb]
  have lhs_eq : loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x) =
      (loMellinPi c x - δ * loMellinLi x) + η * loMellinLiPow β₀ x := by ring
  rw [lhs_eq, hstd, hpow]
  ring

/-- **Theorem A1 (General Error Propagation)**: if $|\theta_c(t) - \delta(t - 2)| \le E(t)$ on
$[2, x]$ for a monotone error function $E$, then
$|\pi_c(x) - \delta\,\mathrm{li}(x)| \le E(x)/\log x + \int_2^x E(t)/(t (\log t)^2)\,dt$. -/
theorem loMellin_abs_pi_sub_li_le_of_error_fn (c : ℕ → ℝ) (δ : ℝ) (E : ℝ → ℝ) {x : ℝ}
    (hx : 2 ≤ x) (hE_mono : MonotoneOn E (Set.Icc 2 x))
    (hbound : ∀ t ∈ Set.Icc 2 x, |loMellinTheta c t - δ * (t - 2)| ≤ E t) :
    |loMellinPi c x - δ * loMellinLi x| ≤
      E x / Real.log x + ∫ t in (2 : ℝ)..x, E t / (t * (Real.log t) ^ 2) := by
  rw [loMellin_pi_sub_li_eq c δ hx]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hterm1 : |(loMellinTheta c x - δ * (x - 2)) / Real.log x| ≤ E x / Real.log x := by
    rw [abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (hbound x ⟨hx, le_rfl⟩) hlog_pos.le
  have hint_R : IntervalIntegrable
      (fun t : ℝ ↦ (loMellinTheta c t - δ * (t - 2)) / (t * (Real.log t) ^ 2)) volume 2 x := by
    have h1 := loMellin_intervalIntegrable_theta_div c (le_refl 2) hx
    have h2 := intervalIntegrable_cont_div_mul_log_sq (M := fun t ↦ δ * (t - 2)) (by norm_num) hx
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    exact (h1.sub h2).congr fun _ _ ↦ by ring
  have hint_E : IntervalIntegrable (fun t : ℝ ↦ E t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have hE_int : IntegrableOn E (Set.Icc 2 x) := hE_mono.integrableOn_isCompact isCompact_Icc
    have hw_cont : ContinuousOn (fun t : ℝ ↦ (t * (Real.log t) ^ 2)⁻¹) (Set.Icc 2 x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hden : t * (Real.log t) ^ 2 ≠ 0 :=
        mul_ne_zero ht0 (pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
      exact ((continuousAt_id.mul ((Real.continuousAt_log ht0).pow 2)).inv₀ hden).continuousWithinAt
    exact (hE_int.mul_continuousOn hw_cont isCompact_Icc).congr_fun
      (fun _ _ ↦ by ring) measurableSet_Icc
  have hterm2 : |∫ t in (2 : ℝ)..x,
        (loMellinTheta c t - δ * (t - 2)) / (t * (Real.log t) ^ 2)| ≤
      ∫ t in (2 : ℝ)..x, E t / (t * (Real.log t) ^ 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    refine intervalIntegral.integral_mono_on hx hint_R.abs hint_E fun t ht ↦ ?_
    have hden_pos : 0 < t * (Real.log t) ^ 2 :=
      mul_pos (by linarith [ht.1]) (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (hbound t ht) hden_pos.le
  exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- **Theorem B1 (Exact $E / \log 2$ Bound with Stark Exceptional Zero)**: if
$|\theta_c(t) - (\delta(t - 2) - \eta (t^{\beta_0} - 2^{\beta_0}) / \beta_0)| \le E$ on $[2, x]$
for $\beta_0 \in (0, 1)$, then
$|\pi_c(x) - (\delta\,\mathrm{li}(x) - \eta\,\mathrm{liPow}(\beta_0, x))| \le E / \log 2$. -/
theorem loMellin_abs_pi_sub_li_exc_le_div_log_two (c : ℕ → ℝ) (δ η β₀ E : ℝ)
    (hβ₀ : 0 < β₀) (_hβ₁ : β₀ < 1) {x : ℝ} (hx : 2 ≤ x)
    (hbound : ∀ t ∈ Set.Icc 2 x,
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E) :
    |loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x)| ≤ E / Real.log 2 := by
  rw [loMellin_pi_sub_li_add_liPow_eq c δ η β₀ hβ₀ hx]
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let M : ℝ → ℝ := fun t ↦ δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀
  have hM_cont : ContinuousOn M (Set.Icc 2 x) := continuousOn_exc_main_term δ η β₀
  let R : ℝ → ℝ := fun t ↦ (loMellinTheta c t - M t) / (t * (Real.log t) ^ 2)
  have hint_R : IntervalIntegrable R volume 2 x :=
    ((loMellin_intervalIntegrable_theta_div c (le_refl 2) hx).sub
      (intervalIntegrable_cont_div_mul_log_sq (by norm_num) hx hM_cont)).congr
      fun _ _ ↦ by
        dsimp only [R]
        ring
  have hint_E := intervalIntegrable_cont_div_mul_log_sq (M := fun _ ↦ E) (by norm_num) hx
    continuousOn_const
  have hterm1 : |(loMellinTheta c x - M x) / Real.log x| ≤ E / Real.log x := by
    rw [abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (hbound x ⟨hx, le_rfl⟩) hlog_pos.le
  have hterm2 : |∫ t in (2 : ℝ)..x, R t| ≤
      E * ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hx).trans ?_
    have hconst_eq : E * ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2) =
        ∫ t in (2 : ℝ)..x, E / (t * (Real.log t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hconst_eq]
    refine intervalIntegral.integral_mono_on hx hint_R.abs hint_E fun t ht ↦ ?_
    have hden_pos : 0 < t * (Real.log t) ^ 2 :=
      mul_pos (by linarith [ht.1]) (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
    rw [abs_div, abs_of_pos hden_pos]
    exact div_le_div_of_nonneg_right (hbound t ht) hden_pos.le
  have htel := loMellin_inv_log_add_integral_eq (x := x) (by linarith)
  calc |(loMellinTheta c x - M x) / Real.log x + ∫ t in (2 : ℝ)..x, R t|
      ≤ |(loMellinTheta c x - M x) / Real.log x| + |∫ t in (2 : ℝ)..x, R t| := abs_add_le _ _
    _ ≤ E / Real.log x + E * ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2) :=
        add_le_add hterm1 hterm2
    _ = E * (1 / Real.log x + ∫ t in (2 : ℝ)..x, 1 / (t * (Real.log t) ^ 2)) := by ring
    _ = E * (1 / Real.log 2) := by rw [htel]
    _ = E / Real.log 2 := by ring

/-- **Theorem A2 (Exact $E / \log 2$ Uniform Bound)**: if $|\theta_c(t) - \delta(t - 2)| \le E$
for all $t \in [2, x]$, then $|\pi_c(x) - \delta\,\mathrm{li}(x)| \le E / \log 2$. -/
theorem loMellin_abs_pi_sub_li_le_div_log_two (c : ℕ → ℝ) (δ E : ℝ) {x : ℝ} (hx : 2 ≤ x)
    (hbound : ∀ t ∈ Set.Icc 2 x, |loMellinTheta c t - δ * (t - 2)| ≤ E) :
    |loMellinPi c x - δ * loMellinLi x| ≤ E / Real.log 2 := by
  have h := loMellin_abs_pi_sub_li_exc_le_div_log_two c δ 0 (1 / 2) E
    (by norm_num) (by norm_num) hx (by simpa using hbound)
  simpa using h

private lemma abs_pi_sub_exc_le_add_mul_int_inv_log_sq (c : ℕ → ℝ) (δ η β₀ B E : ℝ)
    (hβ₀ : 0 < β₀) {x : ℝ} (hx : 4 ≤ x)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x),
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E) :
    |loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x)| ≤
      2 * E / Real.log x + B * ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 := by
  have hx2 : 2 ≤ x := by linarith
  have h2_le_sq : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_le_x : Real.sqrt x ≤ x := by
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rw [loMellin_pi_sub_li_add_liPow_eq c δ η β₀ hβ₀ hx2]
  let M : ℝ → ℝ := fun t ↦ δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀
  have hM_cont : ContinuousOn M (Set.Icc 2 x) := continuousOn_exc_main_term δ η β₀
  let R : ℝ → ℝ := fun t ↦ (loMellinTheta c t - M t) / (t * (Real.log t) ^ 2)
  have hint_R_full : IntegrableOn R (Set.Icc 2 x) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hx2]
    exact ((loMellin_intervalIntegrable_theta_div c (le_refl 2) hx2).sub
      (intervalIntegrable_cont_div_mul_log_sq (by norm_num) hx2 hM_cont)).congr
      fun _ _ ↦ by
        dsimp only [R]
        ring
  have hint_R1 : IntervalIntegrable R volume 2 (Real.sqrt x) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h2_le_sq).mpr
      (hint_R_full.mono_set (Set.Icc_subset_Icc_right hsq_le_x))
  have hint_R2 : IntervalIntegrable R volume (Real.sqrt x) x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsq_le_x).mpr
      (hint_R_full.mono_set (Set.Icc_subset_Icc_left h2_le_sq))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_R1 hint_R2]
  have hterm_end : |(loMellinTheta c x - M x) / Real.log x| ≤ E / Real.log x := by
    rw [abs_div, abs_of_pos hlog_pos]
    exact div_le_div_of_nonneg_right (hhigh x ⟨hsq_le_x, le_rfl⟩) hlog_pos.le
  have hterm_low : |∫ t in (2 : ℝ)..Real.sqrt x, R t| ≤
      B * ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs h2_le_sq).trans ?_
    have hint_sq := (loMellin_intervalIntegrable_inv_log_sq (a := 2) (b := Real.sqrt x)
      (by norm_num) (by linarith)).const_mul B
    have hmono : ∫ t in (2 : ℝ)..Real.sqrt x, |R t| ≤
        ∫ t in (2 : ℝ)..Real.sqrt x, B * (1 / (Real.log t) ^ 2) := by
      refine intervalIntegral.integral_mono_on h2_le_sq hint_R1.abs hint_sq fun t ht ↦ ?_
      have ht_pos : 0 < t := by linarith [ht.1]
      have hden_pos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos ht_pos (pow_pos (Real.log_pos (by linarith [ht.1])) 2)
      rw [abs_div, abs_of_pos hden_pos]
      calc |loMellinTheta c t - M t| / (t * (Real.log t) ^ 2)
          ≤ (B * t) / (t * (Real.log t) ^ 2) :=
            div_le_div_of_nonneg_right (hlow t ht) hden_pos.le
        _ = B * (1 / (Real.log t) ^ 2) := by field_simp [ht_pos.ne']
    rwa [intervalIntegral.integral_const_mul] at hmono
  have hterm_high : |∫ t in Real.sqrt x..x, R t| ≤ E / Real.log x := by
    refine (intervalIntegral.abs_integral_le_integral_abs hsq_le_x).trans ?_
    have hint_inv := intervalIntegrable_cont_div_mul_log_sq (M := fun _ ↦ E)
      (by linarith : 1 < Real.sqrt x) hsq_le_x continuousOn_const
    have hmono : ∫ t in Real.sqrt x..x, |R t| ≤
        ∫ t in Real.sqrt x..x, E / (t * (Real.log t) ^ 2) := by
      refine intervalIntegral.integral_mono_on hsq_le_x hint_R2.abs hint_inv fun t ht ↦ ?_
      have hden_pos : 0 < t * (Real.log t) ^ 2 :=
        mul_pos (by linarith [ht.1, h2_le_sq])
          (pow_pos (Real.log_pos (by linarith [ht.1, h2_le_sq])) 2)
      rw [abs_div, abs_of_pos hden_pos]
      exact div_le_div_of_nonneg_right (hhigh t ht) hden_pos.le
    have hconst_eq : ∫ t in Real.sqrt x..x, E / (t * (Real.log t) ^ 2) =
        E * ∫ t in Real.sqrt x..x, 1 / (t * (Real.log t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hconst_eq, loMellin_integral_inv_mul_log_sq (by linarith) (by linarith),
      Real.log_sqrt (by linarith)] at hmono
    have hsimp : E * (1 / (Real.log x / 2) - 1 / Real.log x) = E / Real.log x := by
      field_simp [hlog_pos.ne']
      ring
    rwa [hsimp] at hmono
  calc |(loMellinTheta c x - M x) / Real.log x +
        ((∫ t in (2 : ℝ)..Real.sqrt x, R t) + ∫ t in Real.sqrt x..x, R t)|
      ≤ |(loMellinTheta c x - M x) / Real.log x| +
          |(∫ t in (2 : ℝ)..Real.sqrt x, R t) + ∫ t in Real.sqrt x..x, R t| := abs_add_le _ _
    _ ≤ |(loMellinTheta c x - M x) / Real.log x| +
          (|∫ t in (2 : ℝ)..Real.sqrt x, R t| + |∫ t in Real.sqrt x..x, R t|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ ≤ E / Real.log x + (B * (∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2) +
          E / Real.log x) := add_le_add hterm_end (add_le_add hterm_low hterm_high)
    _ = 2 * E / Real.log x + B * ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 := by ring

/-- **Theorem B2 ($\sqrt{x}$-Split Bound with Stark Exceptional Zero for $x \ge 4$)**. -/
theorem loMellin_abs_pi_sub_li_exc_le_sqrt_split (c : ℕ → ℝ) (δ η β₀ B E : ℝ)
    (hβ₀ : 0 < β₀) (_hβ₁ : β₀ < 1) {x : ℝ} (hx : 4 ≤ x) (hB : 0 ≤ B)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x),
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E) :
    |loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x)| ≤
      2 * E / Real.log x + B * (Real.sqrt x - 2) / (Real.log 2) ^ 2 := by
  have h2_le_sq : 2 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hint_le : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 ≤
      (Real.sqrt x - 2) / (Real.log 2) ^ 2 := by
    have hc : ∫ _t in (2 : ℝ)..Real.sqrt x, (1 / (Real.log 2) ^ 2) =
        (Real.sqrt x - 2) / (Real.log 2) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on h2_le_sq
      (loMellin_intervalIntegrable_inv_log_sq (by norm_num) (by linarith))
      intervalIntegrable_const fun t ht ↦ ?_
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact one_div_le_one_div_of_le (pow_pos hlog2_pos 2)
      (pow_le_pow_left₀ hlog2_pos.le (Real.log_le_log (by norm_num) ht.1) 2)
  refine (abs_pi_sub_exc_le_add_mul_int_inv_log_sq c δ η β₀ B E hβ₀ hx hlow hhigh).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hint_le hB
  have hrw : B * ((Real.sqrt x - 2) / (Real.log 2) ^ 2) =
      B * (Real.sqrt x - 2) / (Real.log 2) ^ 2 := by ring
  linarith

/-- **Theorem A3 ($\sqrt{x}$-Split Error Refinement for $x \ge 4$)**. -/
theorem loMellin_abs_pi_sub_li_le_sqrt_split (c : ℕ → ℝ) (δ B E : ℝ) {x : ℝ} (hx : 4 ≤ x)
    (hB : 0 ≤ B) (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x), |loMellinTheta c t - δ * (t - 2)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x, |loMellinTheta c t - δ * (t - 2)| ≤ E) :
    |loMellinPi c x - δ * loMellinLi x| ≤
      2 * E / Real.log x + B * (Real.sqrt x - 2) / (Real.log 2) ^ 2 := by
  have h := loMellin_abs_pi_sub_li_exc_le_sqrt_split c δ 0 (1 / 2) B E
    (by norm_num) (by norm_num) hx hB (by simpa using hlow) (by simpa using hhigh)
  simpa using h

/-- **Theorem B3 ($O(E / \log x + B \sqrt{x} / \log x)$ Form with Stark Exceptional Zero for
$x \ge e^4$)**. -/
theorem loMellin_abs_pi_sub_li_exc_le_sqrt_div_log (c : ℕ → ℝ) (δ η β₀ B E : ℝ)
    (hβ₀ : 0 < β₀) (_hβ₁ : β₀ < 1) {x : ℝ} (hx : Real.exp 4 ≤ x) (hB : 0 ≤ B)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x),
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x,
      |loMellinTheta c t - (δ * (t - 2) - η * (t ^ β₀ - (2 : ℝ) ^ β₀) / β₀)| ≤ E) :
    |loMellinPi c x - (δ * loMellinLi x - η * loMellinLiPow β₀ x)| ≤
      2 * E / Real.log x + 4 * B * Real.sqrt x / Real.log x := by
  have he4_gt4 : (4 : ℝ) < Real.exp 4 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have he4_pow : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4_pow] at h4
    linarith
  have hsq_ge_e2 : Real.exp 2 ≤ Real.sqrt x := by
    have hsq_e2 : (Real.exp 2) ^ 2 = Real.exp 4 := by
      rw [sq, ← Real.exp_add]
      norm_num
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hlog_ge4 : 4 ≤ Real.log x := by
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) hx
  have hlog_pos : 0 < Real.log x := by linarith
  have hsq_bd := loMellin_integral_inv_log_sq_le hsq_ge_e2
  rw [Real.log_sqrt (by linarith)] at hsq_bd
  have h1 : 2 * Real.sqrt x / (Real.log x / 2) ^ 2 = 8 * Real.sqrt x / (Real.log x) ^ 2 := by
    field_simp [hlog_pos.ne']
    ring
  rw [h1] at hsq_bd
  have h2 : 8 * Real.sqrt x / (Real.log x) ^ 2 ≤ 2 * Real.sqrt x / Real.log x := by
    rw [div_le_div_iff₀ (pow_pos hlog_pos 2) hlog_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog_ge4
      (mul_nonneg (Real.sqrt_nonneg x) hlog_pos.le)
    linarith
  have h3 : 2 / Real.log 2 ≤ 2 * Real.sqrt x / Real.log x := by
    have hlog2_gt : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2_div_le : 2 / Real.log 2 ≤ 3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hratio_ge : (3 / 2 : ℝ) ≤ Real.sqrt x / Real.log x := by
      rw [le_div_iff₀ hlog_pos]
      let u : ℝ := Real.log x / 2
      have hu_ge2 : 2 ≤ u := by
        dsimp only [u]
        linarith
      have hsqrt_eq : Real.sqrt x = Real.exp u := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]
        congr 1
        dsimp only [u]
        ring
      have hcub : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
        have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ u by linarith) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        linarith
      have hlog_eq : Real.log x = 2 * u := by
        dsimp only [u]
        ring
      rw [hsqrt_eq, hlog_eq]
      nlinarith [sq_nonneg (u - 2)]
    calc 2 / Real.log 2 ≤ 3 := h2_div_le
      _ = 2 * (3 / 2 : ℝ) := by norm_num
      _ ≤ 2 * (Real.sqrt x / Real.log x) := mul_le_mul_of_nonneg_left hratio_ge (by norm_num)
      _ = 2 * Real.sqrt x / Real.log x := by ring
  have hsum_le : ∫ t in (2 : ℝ)..Real.sqrt x, 1 / (Real.log t) ^ 2 ≤
      4 * Real.sqrt x / Real.log x :=
    hsq_bd.trans ((add_le_add h2 h3).trans_eq (by ring))
  refine (abs_pi_sub_exc_le_add_mul_int_inv_log_sq c δ η β₀ B E hβ₀
    (by linarith) hlow hhigh).trans ?_
  have hmul := mul_le_mul_of_nonneg_left hsum_le hB
  have hrw : B * (4 * Real.sqrt x / Real.log x) = 4 * B * Real.sqrt x / Real.log x := by ring
  linarith

/-- **Theorem A4 ($O(E / \log x + B \sqrt{x} / \log x)$ Form for $x \ge e^4$)**. -/
theorem loMellin_abs_pi_sub_li_le_sqrt_div_log (c : ℕ → ℝ) (δ B E : ℝ) {x : ℝ}
    (hx : Real.exp 4 ≤ x) (hB : 0 ≤ B)
    (hlow : ∀ t ∈ Set.Icc 2 (Real.sqrt x), |loMellinTheta c t - δ * (t - 2)| ≤ B * t)
    (hhigh : ∀ t ∈ Set.Icc (Real.sqrt x) x, |loMellinTheta c t - δ * (t - 2)| ≤ E) :
    |loMellinPi c x - δ * loMellinLi x| ≤
      2 * E / Real.log x + 4 * B * Real.sqrt x / Real.log x := by
  have h := loMellin_abs_pi_sub_li_exc_le_sqrt_div_log c δ 0 (1 / 2) B E
    (by norm_num) (by norm_num) hx hB (by simpa using hlow) (by simpa using hhigh)
  simpa using h

/-! ### Part 4: Concrete Witnesses and $\Theta(x / (\log x)^2)$ Sharpness Theorem -/

/-- Concrete witness 1: $\mathrm{li}(e^2) > 2 > 0$. -/
theorem loMellin_li_exp_two_pos : 0 < loMellinLi (Real.exp 2) ∧ 2 < loMellinLi (Real.exp 2) := by
  have he1_gt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2_gt6 : (6 : ℝ) < Real.exp 2 := by
    have hsq : (5 / 2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
      pow_lt_pow_left₀ he1_gt (by norm_num) (by norm_num)
    have he2 : (Real.exp 1) ^ 2 = Real.exp 2 := by
      rw [sq, ← Real.exp_add]
      norm_num
    linarith
  have hlb := loMellin_li_ge_sub_div_log (x := Real.exp 2) (by linarith)
  rw [Real.log_exp] at hlb
  exact ⟨by linarith, by linarith⟩

/-- Concrete witness 2: $\mathrm{liPow}(1/2, e^2) > 0$. -/
theorem loMellin_liPow_half_exp_two_pos : 0 < loMellinLiPow (1 / 2) (Real.exp 2) := by
  rw [loMellin_liPow_def]
  have he2_gt2 : (2 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact lt_trans h1 (Real.exp_lt_exp.mpr (by norm_num))
  let c_min : ℝ := (Real.exp 2) ^ (-(1 / 2 : ℝ)) / 2
  have hc_pos : 0 < c_min := by
    dsimp only [c_min]
    positivity
  have hmono : ∫ _t in (2 : ℝ)..Real.exp 2, c_min ≤
      ∫ t in (2 : ℝ)..Real.exp 2, t ^ ((1 / 2 : ℝ) - 1) / Real.log t := by
    refine intervalIntegral.integral_mono_on he2_gt2.le intervalIntegrable_const
      (loMellin_intervalIntegrable_rpow_div_log (1 / 2) (by norm_num) (by linarith)) fun t ht ↦ ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hrpow_ge : (Real.exp 2) ^ (-(1 / 2 : ℝ)) ≤ t ^ ((1 / 2 : ℝ) - 1) := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_nonpos ht_pos ht.2 (by norm_num)
    have hlog_le2 : Real.log t ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log ht_pos ht.2
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    calc c_min ≤ (Real.exp 2) ^ (-(1 / 2 : ℝ)) / Real.log t :=
          div_le_div_of_nonneg_left (by positivity) hlog_pos hlog_le2
      _ ≤ t ^ ((1 / 2 : ℝ) - 1) / Real.log t :=
          div_le_div_of_nonneg_right hrpow_ge hlog_pos.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith [mul_pos (by linarith : 0 < Real.exp 2 - 2) hc_pos]

/-- Concrete witness 3: constant unit weight $c \equiv 1$ on $[2, 10]$ evaluates to
`loMellinPi (fun _ ↦ 1) 10 = 9`. -/
@[simp]
theorem loMellin_pi_const_one_ten : loMellinPi (fun _ ↦ 1) 10 = 9 := by
  rw [loMellin_pi_def, show Nat.floor (10 : ℝ) = 10 by norm_num]
  norm_num

/-- Concrete witness 4: even-parity weight $c(n) = \mathbf{1}_{2 \mid n}$ on $[2, 10]$ evaluates to
`loMellinPi (fun n ↦ if Even n then 1 else 0) 10 = 5`. -/
theorem loMellin_pi_even_ten :
    loMellinPi (fun n ↦ if Even n then (1 : ℝ) else 0) 10 = 5 := by
  rw [loMellin_pi_def, show Nat.floor (10 : ℝ) = 10 by norm_num]
  have hset : Finset.Icc (2 : ℕ) 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hset]
  simp only [Nat.even_iff]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  norm_num

/-- Concrete witness 5: even-parity Chebyshev sum at $x = 4$ equals $\log 2 + \log 4$. -/
theorem loMellin_theta_even_four :
    loMellinTheta (fun n ↦ if Even n then (1 : ℝ) else 0) 4 =
      Real.log 2 + Real.log 4 := by
  rw [loMellin_theta_def, show Nat.floor (4 : ℝ) = 4 by norm_num]
  have hset : Finset.Icc (2 : ℕ) 4 = {2, 3, 4} := by decide
  rw [hset]
  simp only [Nat.even_iff, Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)), Finset.sum_singleton]
  norm_num

/-- **Sharpness of `loMellinLi` vs. naive $x / \log x$**: for all $x \ge e^3$,
$\mathrm{li}(x) - x / \log x \ge (x - 2 e^2) / (\log x)^2 > 0$. -/
theorem loMellin_li_sub_div_log_ge {x : ℝ} (hx : Real.exp 3 ≤ x) :
    0 < (x - 2 * Real.exp 2) / (Real.log x) ^ 2 ∧
      (x - 2 * Real.exp 2) / (Real.log x) ^ 2 ≤ |loMellinLi x - x / Real.log x| := by
  have he_gt : (27182818 / 10000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog2_gt : (6931471 / 10000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (6931472 / 10000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have he2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  have h2e2_lt_e3 : 2 * Real.exp 2 < Real.exp 3 := by
    rw [he2, he3]
    have he2_pos : 0 < (Real.exp 1) ^ 2 := by positivity
    nlinarith
  have hx_gt_2e2 : 2 * Real.exp 2 < x := lt_of_lt_of_le h2e2_lt_e3 hx
  have he2_gt4 : (4 : ℝ) < Real.exp 2 := by
    rw [he2]
    nlinarith
  have hx2 : 2 ≤ x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  refine ⟨div_pos (by linarith) (pow_pos hlogx_pos 2), ?_⟩
  have hi_pre := loMellin_intervalIntegrable_inv_log_sq (a := 2) (b := 2 * Real.exp 2)
    (by norm_num) (by linarith)
  have hi_tail := loMellin_intervalIntegrable_inv_log_sq (a := 2 * Real.exp 2) (b := x)
    (by linarith) (by linarith)
  have hsplit_main := intervalIntegral.integral_add_adjacent_intervals hi_pre hi_tail
  have h2_le_e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith
  have he1_le_e2 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have he2_le_2e2 : Real.exp 2 ≤ 2 * Real.exp 2 := by linarith
  have hj1 := loMellin_intervalIntegrable_inv_log_sq (a := 2) (b := Real.exp 1)
    (by norm_num) (by linarith)
  have hj2 := loMellin_intervalIntegrable_inv_log_sq (a := Real.exp 1) (b := Real.exp 2)
    (by linarith) (by linarith)
  have hj3 := loMellin_intervalIntegrable_inv_log_sq (a := Real.exp 2) (b := 2 * Real.exp 2)
    (by linarith) (by linarith)
  have hsplit3 : ∫ t in (2 : ℝ)..(2 * Real.exp 2), 1 / (Real.log t) ^ 2 =
      (∫ t in (2 : ℝ)..Real.exp 1, 1 / (Real.log t) ^ 2) +
      (∫ t in Real.exp 1..Real.exp 2, 1 / (Real.log t) ^ 2) +
      (∫ t in Real.exp 2..(2 * Real.exp 2), 1 / (Real.log t) ^ 2) := by
    have hs1 := intervalIntegral.integral_add_adjacent_intervals hj1 hj2
    have hs2 := intervalIntegral.integral_add_adjacent_intervals (hj1.trans hj2) hj3
    linarith
  have hlb1 : Real.exp 1 - 2 ≤ ∫ t in (2 : ℝ)..Real.exp 1, 1 / (Real.log t) ^ 2 := by
    have hc : ∫ _t in (2 : ℝ)..Real.exp 1, (1 : ℝ) = Real.exp 1 - 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
    rw [← hc]
    refine intervalIntegral.integral_mono_on h2_le_e1 intervalIntegrable_const hj1 fun t ht ↦ ?_
    have hlog_le1 : Real.log t ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by linarith [ht.1]) ht.2
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    exact (one_le_div (pow_pos hlog_pos 2)).mpr (by nlinarith)
  have hlb2 : (Real.exp 2 - Real.exp 1) / 4 ≤
      ∫ t in Real.exp 1..Real.exp 2, 1 / (Real.log t) ^ 2 := by
    have hc : ∫ _t in Real.exp 1..Real.exp 2, (1 / 4 : ℝ) =
        (Real.exp 2 - Real.exp 1) / 4 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on he1_le_e2 intervalIntegrable_const hj2 fun t ht ↦ ?_
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlog_le2 : Real.log t ≤ 2 := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (by linarith [ht.1]) ht.2
    exact one_div_le_one_div_of_le (pow_pos hlog_pos 2) (by nlinarith)
  have hlb3 : Real.exp 2 * (100 / 729 : ℝ) ≤
      ∫ t in Real.exp 2..(2 * Real.exp 2), 1 / (Real.log t) ^ 2 := by
    have hc : ∫ _t in Real.exp 2..(2 * Real.exp 2), (100 / 729 : ℝ) =
        Real.exp 2 * (100 / 729 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on he2_le_2e2 intervalIntegrable_const hj3 fun t ht ↦ ?_
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlog_le : Real.log t ≤ 27 / 10 := by
      have hl := Real.log_le_log (by linarith [ht.1]) ht.2
      rw [Real.log_mul (by norm_num) (Real.exp_pos 2).ne', Real.log_exp] at hl
      linarith
    have hsq_le : (Real.log t) ^ 2 ≤ 729 / 100 := by
      have hp := pow_le_pow_left₀ hlog_pos.le hlog_le 2
      norm_num at hp
      exact hp
    have hinv := one_div_le_one_div_of_le (pow_pos hlog_pos 2) hsq_le
    norm_num at hinv
    simpa only [one_div] using hinv
  have hpre_ge : 2 / Real.log 2 ≤ ∫ t in (2 : ℝ)..(2 * Real.exp 2), 1 / (Real.log t) ^ 2 := by
    have h2_div : 2 / Real.log 2 ≤ 20000000 / 6931471 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have he2_num : (27182818 / 10000000 : ℝ) ^ 2 < Real.exp 2 := by
      rw [he2]
      exact pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
    norm_num at he2_num
    linarith [hsplit3, hlb1, hlb2, hlb3]
  have htail_ge : (x - 2 * Real.exp 2) / (Real.log x) ^ 2 ≤
      ∫ t in (2 * Real.exp 2)..x, 1 / (Real.log t) ^ 2 := by
    have hc : ∫ _t in (2 * Real.exp 2)..x, (1 / (Real.log x) ^ 2) =
        (x - 2 * Real.exp 2) / (Real.log x) ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← hc]
    refine intervalIntegral.integral_mono_on hx_gt_2e2.le intervalIntegrable_const hi_tail
      fun t ht ↦ ?_
    have hlog_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
    have hlog_le : Real.log t ≤ Real.log x := Real.log_le_log (by linarith [ht.1]) ht.2
    exact one_div_le_one_div_of_le (pow_pos hlog_pos 2)
      (pow_le_pow_left₀ hlog_pos.le hlog_le 2)
  have hibp := loMellin_li_eq_div_log_sub_add_integral hx2
  have hdiff_ge : (x - 2 * Real.exp 2) / (Real.log x) ^ 2 ≤ loMellinLi x - x / Real.log x := by
    linarith [hibp, hsplit_main, hpre_ge, htail_ge]
  exact hdiff_ge.trans (le_abs_self _)

end NumberField.StarkLagarias

end
