module

public import PaperLib.Analysis.SpecialFunctions.RieszMellin

import PaperLib.Analysis.SpecialFunctions.SineIntegral
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Improper Trigonometric Mellin Integrals

This module develops finite-cutoff and improper trigonometric Mellin integrals of the form
$\int_0^R \tau^{-s}(1 - \cos \tau)\,d\tau$, $\int_0^R \tau^{-q}\sin \tau\,d\tau$, and
$\int_0^R \tau^{-p}\cos \tau\,d\tau$, bridging the $L^1$ Riesz--Mellin theory on $(0, \infty)$
with conditionally convergent improper integrals and critical oscillatory asymptotics:

1. **Cosine-difference Mellin positivity, Gamma formula, quadratic evaluation, and $q = 0$
   divergence**: strict positivity of $\int_0^\infty s^{-(1 + q)}(1 - \cos s)\,ds$ for
   $0 < q < 2$, the reflection identity $-\cos(\pi q / 2)\Gamma(-q)$ away from $q = 1$, the
   exact quadratic evaluation $\int_0^\infty s^{-2}(1 - \cos s)\,ds = \pi / 2$, and logarithmic
   divergence at $q = 0$ via `Real.modifiedCosineIntegral`.
2. **Interval integrability on $[a, b] \subset [0, \infty)$**: domination near $0$ yields
   interval integrability of $(1 - \cos \tau)/\tau^s$ for $s < 3$, $(\sin \tau)/\tau^q$ for
   $q < 2$, and $(\cos \tau)/\tau^p$ for $p < 1$.
3. **Sine-power Mellin integrals**: integration by parts on $(0, R]$ for all $q < 2$ and $R > 0$,
   strict positivity $\int_0^R \tau^{-q}\sin \tau\,d\tau > 0$ for all $0 < q < 2$ and $R > 0$,
   improper convergence on $[0, \infty)$ as $R \to \infty$, and compatibility with the Lebesgue
   integral for $1 < q < 2$.
4. **Cosine-power Mellin integrals and oscillatory boundary asymptotics**: integration by parts on
   $(0, R]$ for $p < 1$, improper convergence for $0 < p < 1$, oscillatory unit-amplitude
   limits $\liminf = -1$ and $\limsup = 1$ at $p = 0$ and after scaling by $R^p$ for
   $-1 \le p < 0$, and the critical $q = 0$ vanishing witness $\int_0^{2\pi} \sin \tau\,d\tau = 0$.

## Main declarations

* `Real.integral_one_sub_cos_div_rpow_Ioi_pos`,
  `Real.integral_one_sub_cos_div_rpow_Ioi_eq_Gamma`,
  `Real.integrableOn_one_sub_cos_div_sq_Ioi`,
  `Real.integral_one_sub_cos_div_rpow_two`,
  `Real.integral_one_sub_cos_div_sq_Ioi`,
  `Real.tendsto_integral_one_sub_cos_div_atTop`,
  `Real.not_integrableOn_one_sub_cos_div_Ioi`,
  `Real.not_integrableOn_one_sub_cos_div_rpow_one_Ioi`:
  positivity, Gamma form, quadratic value $\pi / 2$, and $q = 0$ divergence of the half-line
  cosine-difference Mellin integral.
* `Real.intervalIntegrable_one_sub_cos_div_rpow`,
  `Real.intervalIntegrable_sin_div_rpow`,
  `Real.intervalIntegrable_cos_div_rpow`:
  interval integrability on $[a, b]$ with $0 \le a, b$.
* `Real.integral_sin_div_rpow_eq_add_integral`,
  `Real.integral_sin_div_rpow_pos`,
  `Real.tendsto_integral_sin_div_rpow_atTop`,
  `Real.integral_sin_div_rpow_Ioi_eq`:
  sine-power integration by parts, uniform positivity on $(0, R]$, improper convergence for
  $0 < q < 2$, and Lebesgue compatibility for $1 < q < 2$.
* `Real.integral_cos_div_rpow_eq_add_integral`,
  `Real.tendsto_integral_cos_div_rpow_atTop`,
  `Real.isBoundedUnder_le_sin_atTop`,
  `Real.isBoundedUnder_ge_sin_atTop`,
  `Real.liminf_sin_atTop`,
  `Real.limsup_sin_atTop`,
  `Real.integral_cos_div_rpow_zero`,
  `Real.liminf_integral_cos_div_rpow_zero_atTop`,
  `Real.limsup_integral_cos_div_rpow_zero_atTop`,
  `Real.tendsto_rpow_mul_integral_sin_div_rpow_add_one_atTop`,
  `Real.tendsto_rpow_mul_integral_cos_div_rpow_sub_sin_atTop`,
  `Real.isBoundedUnder_le_rpow_mul_integral_cos_atTop`,
  `Real.isBoundedUnder_ge_rpow_mul_integral_cos_atTop`,
  `Real.liminf_rpow_mul_integral_cos_div_rpow_atTop`,
  `Real.limsup_rpow_mul_integral_cos_div_rpow_atTop`,
  `Real.integral_sin_div_rpow_zero_two_pi`:
  cosine-power integration by parts, improper convergence for $0 < p < 1$, oscillatory
  `liminf`/`limsup` asymptotics for $-1 \le p \le 0$, and the $q = 0$ sharpness witness.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Real

/-! ### Private analytic helpers -/

private lemma tendsto_rpow_nhdsGT_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun τ : ℝ ↦ τ ^ r) (𝓝[>] 0) (𝓝 0) := by
  simpa [zero_rpow hr.ne'] using
    (continuousAt_rpow_const 0 r (.inr hr.le)).tendsto.mono_left nhdsWithin_le_nhds

private lemma intervalIntegrable_div_rpow_of_abs_le {f : ℝ → ℝ} (hf : Measurable f)
    {C r s : ℝ} (hs : -1 < r - s) (hbound : ∀ τ : ℝ, 0 < τ → |f τ| ≤ C * τ ^ r)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ f τ / τ ^ s) volume a b := by
  have hzero : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun τ : ℝ ↦ f τ / τ ^ s) volume 0 c := by
    intro c hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc]
    have hdom : IntegrableOn (fun τ : ℝ ↦ C * τ ^ (r - s)) (Ioc 0 c) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp
        ((intervalIntegral.intervalIntegrable_rpow' hs).const_mul C)
    refine hdom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    have hτpos : 0 < τ := hτ.1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos hτpos s)]
    calc |f τ| / τ ^ s
        ≤ (C * τ ^ r) / τ ^ s :=
          div_le_div_of_nonneg_right (hbound τ hτpos) (rpow_nonneg hτpos.le s)
      _ = C * τ ^ (r - s) := by rw [mul_div_assoc, rpow_sub hτpos]
  exact (hzero a ha).symm.trans (hzero b hb)

/-! ### Cosine-Difference Mellin Positivity, Gamma Form, Quadratic Value, and $q = 0$ Divergence -/

/-- Strict positivity of the half-line cosine-difference Mellin integral: for every $0 < q < 2$,
$0 < \int_0^\infty (1 - \cos s) / s^{1 + q}\,ds$. -/
theorem integral_one_sub_cos_div_rpow_Ioi_pos {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    0 < ∫ s in Ioi (0 : ℝ), (1 - cos s) / s ^ (1 + q) := by
  rw [integral_one_sub_cos_div_rpow_Ioi hq0 hq2]
  exact inv_pos.mpr (mul_pos two_pos (fracLaplacianConst_pos hq0 hq2))

/-- Gamma-reflection representation of the half-line cosine-difference Mellin integral: for every
$0 < q < 2$ with $q \neq 1$,
$\int_0^\infty (1 - \cos s) / s^{1 + q}\,ds = -\cos(\pi q / 2)\,\Gamma(-q)$. -/
theorem integral_one_sub_cos_div_rpow_Ioi_eq_Gamma {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1)
    (hq2 : q < 2) :
    ∫ s in Ioi (0 : ℝ), (1 - cos s) / s ^ (1 + q) = -cos (π * q / 2) * Gamma (-q) := by
  rw [integral_one_sub_cos_div_rpow_Ioi hq0 hq2]
  have hfrac : fracLaplacianConst q = q * rieszFluxConst q := by
    rw [rieszFluxConst_def]
    field_simp [hq0.ne']
  rw [hfrac, rieszFluxConst_eq_inv_two_Gamma_cos hq0 hq1 hq2]
  have hG : Gamma (1 - q) = -q * Gamma (-q) := by
    rw [show (1 - q : ℝ) = -q + 1 by ring, Gamma_add_one (neg_ne_zero.mpr hq0.ne')]
  rw [hG, mul_inv, mul_inv, inv_inv]
  field_simp [hq0.ne']

/-- Integrability of $(1 - \cos s) / s^2$ on $(0, \infty)$. -/
theorem integrableOn_one_sub_cos_div_sq_Ioi :
    IntegrableOn (fun s : ℝ ↦ (1 - cos s) / s ^ (2 : ℕ)) (Ioi 0) := by
  refine (integrableOn_one_sub_cos_div_rpow_Ioi zero_lt_one one_lt_two).congr_fun
    (fun s _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [one_add_one_eq_two, rpow_two]

/-- Quadratic cosine-difference Mellin integral in `rpow` form:
$\int_0^\infty (1 - \cos s) / s^{1 + 1}\,ds = \pi / 2$. -/
theorem integral_one_sub_cos_div_rpow_two :
    ∫ s in Ioi (0 : ℝ), (1 - cos s) / s ^ (1 + (1 : ℝ)) = π / 2 := by
  rw [integral_one_sub_cos_div_rpow_Ioi zero_lt_one one_lt_two, fracLaplacianConst_one]
  field_simp [pi_ne_zero]

/-- Quadratic cosine-difference Mellin integral in `Nat` square form:
$\int_0^\infty (1 - \cos s) / s^2\,ds = \pi / 2$. -/
theorem integral_one_sub_cos_div_sq_Ioi :
    ∫ s in Ioi (0 : ℝ), (1 - cos s) / s ^ (2 : ℕ) = π / 2 := by
  rw [← integral_one_sub_cos_div_rpow_two]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [one_add_one_eq_two, rpow_two]

/-- Divergence at the $q = 0$ endpoint: $\int_0^R (1 - \cos t) / t\,dt \to +\infty$ as
$R \to +\infty$. -/
theorem tendsto_integral_one_sub_cos_div_atTop :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R, (1 - cos t) / t) atTop atTop :=
  tendsto_modifiedCosineIntegral_atTop.congr modifiedCosineIntegral_eq_integral

/-- Non-integrability of $(1 - \cos t) / t$ on $(0, \infty)$. -/
theorem not_integrableOn_one_sub_cos_div_Ioi :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 - cos t) / t) (Ioi 0) := by
  intro hint
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  exact not_tendsto_atTop_of_tendsto_nhds hlim tendsto_integral_one_sub_cos_div_atTop

/-- Non-integrability of $(1 - \cos t) / t^{1 + 0}$ on $(0, \infty)$. -/
theorem not_integrableOn_one_sub_cos_div_rpow_one_Ioi :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 - cos t) / t ^ (1 + (0 : ℝ))) (Ioi 0) := by
  intro hint
  apply not_integrableOn_one_sub_cos_div_Ioi
  refine hint.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_zero, rpow_one]

/-! ### Interval Integrability on Nonnegative Endpoints -/

/-- For $s < 3$ and $0 \le a, b$, $(1 - \cos \tau) / \tau^s$ is interval integrable on
$a..b$. -/
theorem intervalIntegrable_one_sub_cos_div_rpow {s : ℝ} (hs : s < 3) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ (1 - cos τ) / τ ^ s) volume a b := by
  refine intervalIntegrable_div_rpow_of_abs_le (by fun_prop) (C := 1 / 2) (r := 2)
    (by linarith) (fun τ _ ↦ ?_) ha hb
  rw [abs_of_nonneg (sub_nonneg.mpr (cos_le_one τ)), rpow_two]
  linarith [one_sub_sq_div_two_le_cos (x := τ)]

/-- For $q < 2$ and $0 \le a, b$, $\sin \tau / \tau^q$ is interval integrable on $a..b$. -/
theorem intervalIntegrable_sin_div_rpow {q : ℝ} (hq : q < 2) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ sin τ / τ ^ q) volume a b := by
  refine intervalIntegrable_div_rpow_of_abs_le (by fun_prop) (C := 1) (r := 1)
    (by linarith) (fun τ hτ ↦ ?_) ha hb
  rw [one_mul, rpow_one]
  simpa [abs_of_pos hτ] using abs_sin_le_abs (x := τ)

/-- For $p < 1$ and $0 \le a, b$, $\cos \tau / \tau^p$ is interval integrable on $a..b$. -/
theorem intervalIntegrable_cos_div_rpow {p : ℝ} (hp : p < 1) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntervalIntegrable (fun τ : ℝ ↦ cos τ / τ ^ p) volume a b := by
  refine intervalIntegrable_div_rpow_of_abs_le (by fun_prop) (C := 1) (r := 0)
    (by linarith) (fun τ _ ↦ ?_) ha hb
  rw [rpow_zero, mul_one]
  exact abs_cos_le_one τ

/-! ### Sine-Power Mellin Integration by Parts, Positivity, and Improper Convergence -/

/-- Integration-by-parts identity for the finite-cutoff sine-power Mellin integral: for every
$q < 2$ and $R > 0$,
$\int_0^R \sin \tau / \tau^q\,d\tau =
(1 - \cos R) / R^q + q \int_0^R (1 - \cos \tau) / \tau^{1 + q}\,d\tau$. -/
theorem integral_sin_div_rpow_eq_add_integral {q : ℝ} (hq : q < 2) {R : ℝ} (hR : 0 < R) :
    ∫ τ in (0 : ℝ)..R, sin τ / τ ^ q =
      (1 - cos R) / R ^ q + q * ∫ τ in (0 : ℝ)..R, (1 - cos τ) / τ ^ (1 + q) := by
  have hderiv : ∀ τ ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ (1 - cos t) / t ^ q)
        (sin τ / τ ^ q - q * ((1 - cos τ) / τ ^ (1 + q))) τ := by
    intro τ hτ
    have hτpos : 0 < τ := hτ.1
    have hpow : τ ^ q ≠ 0 := (rpow_pos_of_pos hτpos q).ne'
    have hpow1 : τ ^ (1 + q) ≠ 0 := (rpow_pos_of_pos hτpos (1 + q)).ne'
    have hd_num : HasDerivAt (fun t : ℝ ↦ 1 - cos t) (sin τ) τ := by
      simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub (hasDerivAt_cos τ)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ q) (q * τ ^ (q - 1)) τ :=
      hasDerivAt_rpow_const (Or.inl hτpos.ne')
    refine (hd_num.div hd_den hpow).congr_deriv ?_
    have hinv : τ ^ (q - 1) / (τ ^ q) ^ 2 = (τ ^ (1 + q))⁻¹ := by
      rw [div_eq_iff (pow_ne_zero 2 hpow), inv_mul_eq_div, eq_div_iff hpow1,
        ← rpow_add hτpos, sq, ← rpow_add hτpos]
      congr 1
      ring
    calc (sin τ * τ ^ q - (1 - cos τ) * (q * τ ^ (q - 1))) / (τ ^ q) ^ 2
        = sin τ * (τ ^ q / (τ ^ q) ^ 2) - q * (1 - cos τ) * (τ ^ (q - 1) / (τ ^ q) ^ 2) := by
          ring
      _ = sin τ / τ ^ q - q * ((1 - cos τ) / τ ^ (1 + q)) := by
          rw [hinv, sq, div_mul_eq_div_div, div_self hpow]; ring
  have hint_sin := intervalIntegrable_sin_div_rpow hq le_rfl hR.le
  have hint_cos := intervalIntegrable_one_sub_cos_div_rpow (by linarith : 1 + q < 3) le_rfl hR.le
  have h0 : Tendsto (fun τ : ℝ ↦ (1 - cos τ) / τ ^ q) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun τ : ℝ ↦ (1 / 2 : ℝ) * τ ^ (2 - q)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 2 - q)).const_mul
        (1 / 2 : ℝ)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hnn : 0 ≤ (1 - cos τ) / τ ^ q :=
      div_nonneg (sub_nonneg.mpr (cos_le_one τ)) (rpow_nonneg hτ.le q)
    rw [Real.norm_of_nonneg hnn]
    calc (1 - cos τ) / τ ^ q
        ≤ (τ ^ 2 / 2) / τ ^ q :=
          div_le_div_of_nonneg_right (by linarith [one_sub_sq_div_two_le_cos (x := τ)])
            (rpow_nonneg hτ.le q)
      _ = (1 / 2 : ℝ) * τ ^ (2 - q) := by
          rw [← rpow_two τ, div_div, mul_comm 2, ← div_div, rpow_sub hτ]
          ring
  have hR_lim : Tendsto (fun τ : ℝ ↦ (1 - cos τ) / τ ^ q) (𝓝[<] R) (𝓝 ((1 - cos R) / R ^ q)) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 - cos τ) / τ ^ q) R :=
      (continuousAt_const.sub continuous_cos.continuousAt).div
        (continuousAt_rpow_const R q (.inl hR.ne')) (rpow_pos_of_pos hR q).ne'
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hderiv
    (hint_sin.sub (hint_cos.const_mul q)) h0 hR_lim
  rw [intervalIntegral.integral_sub hint_sin (hint_cos.const_mul q),
    intervalIntegral.integral_const_mul, sub_zero] at hftc
  linarith

/-- Uniform strict positivity of the finite-cutoff sine-power Mellin integral: for every
$0 < q < 2$ and every $R > 0$, $0 < \int_0^R (\sin \tau) / \tau^q\,d\tau$. -/
theorem integral_sin_div_rpow_pos {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) {R : ℝ} (hR : 0 < R) :
    0 < ∫ τ in (0 : ℝ)..R, sin τ / τ ^ q := by
  rw [integral_sin_div_rpow_eq_add_integral hq2 hR]
  have hbdry : 0 ≤ (1 - cos R) / R ^ q :=
    div_nonneg (sub_nonneg.mpr (cos_le_one R)) (rpow_nonneg hR.le q)
  set a₀ : ℝ := min (R / 2) 1
  have ha₀_pos : 0 < a₀ := lt_min (half_pos hR) zero_lt_one
  have ha₀_lt : a₀ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
  have hint0 : IntervalIntegrable (fun τ : ℝ ↦ (1 - cos τ) / τ ^ (1 + q)) volume 0 a₀ :=
    intervalIntegrable_one_sub_cos_div_rpow (by linarith) le_rfl ha₀_pos.le
  have hint1 : IntervalIntegrable (fun τ : ℝ ↦ (1 - cos τ) / τ ^ (1 + q)) volume a₀ R :=
    intervalIntegrable_one_sub_cos_div_rpow (by linarith) ha₀_pos.le hR.le
  have hnonneg : 0 ≤ ∫ τ in (0 : ℝ)..a₀, (1 - cos τ) / τ ^ (1 + q) :=
    intervalIntegral.integral_nonneg ha₀_pos.le fun τ hτ ↦
      div_nonneg (sub_nonneg.mpr (cos_le_one τ)) (rpow_nonneg hτ.1 (1 + q))
  have hcont : ContinuousOn (fun τ : ℝ ↦ (1 - cos τ) / τ ^ (1 + q)) (Icc a₀ R) := by
    intro τ hτ
    have hτpos : 0 < τ := ha₀_pos.trans_le hτ.1
    exact ((continuousAt_const.sub continuous_cos.continuousAt).div
      (continuousAt_rpow_const τ (1 + q) (.inl hτpos.ne'))
      (rpow_pos_of_pos hτpos (1 + q)).ne').continuousWithinAt
  set x₀ : ℝ := min ((a₀ + R) / 2) 1
  have hx₀_mem : x₀ ∈ Icc a₀ R := by
    refine ⟨le_min (by linarith) (min_le_right _ _),
      (min_le_left _ _).trans (by linarith)⟩
  have hx₀_pos : 0 < x₀ := ha₀_pos.trans_le hx₀_mem.1
  have hx₀_lt_pi : x₀ < π := (min_le_right _ _).trans_lt (by linarith [two_le_pi])
  have hcos_lt : cos x₀ < 1 := by
    rw [← cos_zero]
    exact strictAntiOn_cos (left_mem_Icc.mpr pi_pos.le) ⟨hx₀_pos.le, hx₀_lt_pi.le⟩ hx₀_pos
  have hpos_mid : 0 < ∫ τ in a₀..R, (1 - cos τ) / τ ^ (1 + q) :=
    intervalIntegral.integral_pos ha₀_lt hcont
      (fun τ hτ ↦ div_nonneg (sub_nonneg.mpr (cos_le_one τ))
        (rpow_nonneg (ha₀_pos.trans hτ.1).le (1 + q)))
      ⟨x₀, hx₀_mem, div_pos (sub_pos.mpr hcos_lt) (rpow_pos_of_pos hx₀_pos (1 + q))⟩
  have hpos_int : 0 < ∫ τ in (0 : ℝ)..R, (1 - cos τ) / τ ^ (1 + q) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint0 hint1]
    linarith
  linarith [mul_pos hq0 hpos_int]

/-- Improper convergence of the sine-power Mellin integral for $0 < q < 2$:
$\int_0^R (\sin \tau) / \tau^q\,d\tau \to q \int_0^\infty (1 - \cos \tau) / \tau^{1 + q}\,d\tau$
as $R \to +\infty$. -/
theorem tendsto_integral_sin_div_rpow_atTop {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    Tendsto (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, sin τ / τ ^ q) atTop
      (𝓝 (q * ∫ τ in Ioi (0 : ℝ), (1 - cos τ) / τ ^ (1 + q))) := by
  have hbdry : Tendsto (fun R : ℝ ↦ (1 - cos R) / R ^ q) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ ↦ 2 * R ^ (-q)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hq0).const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
    have hnn : 0 ≤ (1 - cos R) / R ^ q :=
      div_nonneg (sub_nonneg.mpr (cos_le_one R)) (rpow_nonneg hR.le q)
    rw [Real.norm_of_nonneg hnn, rpow_neg hR.le, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos R]) (rpow_nonneg hR.le q)
  have hint := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_one_sub_cos_div_rpow_Ioi hq0 hq2) tendsto_id
  have hcomb := hbdry.add (hint.const_mul q)
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (integral_sin_div_rpow_eq_add_integral hq2 hR).symm

/-- Compatibility of the Lebesgue integral $\int_0^\infty (\sin \tau) / \tau^q\,d\tau$ with its
integration-by-parts representation for $1 < q < 2$. -/
theorem integral_sin_div_rpow_Ioi_eq {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    ∫ τ in Ioi (0 : ℝ), sin τ / τ ^ q =
      q * ∫ τ in Ioi (0 : ℝ), (1 - cos τ) / τ ^ (1 + q) := by
  have h1 := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_sin_div_rpow_Ioi hq1 hq2) tendsto_id
  have h2 := tendsto_integral_sin_div_rpow_atTop (by linarith) hq2
  exact tendsto_nhds_unique h1 h2

/-! ### Cosine-Power Mellin Integrals and Oscillatory Boundary Asymptotics -/

/-- Integration-by-parts identity for the finite-cutoff cosine-power Mellin integral: for every
$p < 1$ and $R > 0$,
$\int_0^R \cos \tau / \tau^p\,d\tau = \sin R / R^p + p \int_0^R \sin \tau / \tau^{1 + p}\,d\tau$. -/
theorem integral_cos_div_rpow_eq_add_integral {p : ℝ} (hp : p < 1) {R : ℝ} (hR : 0 < R) :
    ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p =
      sin R / R ^ p + p * ∫ τ in (0 : ℝ)..R, sin τ / τ ^ (1 + p) := by
  have hderiv : ∀ τ ∈ Ioo (0 : ℝ) R,
      HasDerivAt (fun t : ℝ ↦ sin t / t ^ p)
        (cos τ / τ ^ p - p * (sin τ / τ ^ (1 + p))) τ := by
    intro τ hτ
    have hτpos : 0 < τ := hτ.1
    have hpow : τ ^ p ≠ 0 := (rpow_pos_of_pos hτpos p).ne'
    have hpow1 : τ ^ (1 + p) ≠ 0 := (rpow_pos_of_pos hτpos (1 + p)).ne'
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * τ ^ (p - 1)) τ :=
      hasDerivAt_rpow_const (Or.inl hτpos.ne')
    refine ((hasDerivAt_sin τ).div hd_den hpow).congr_deriv ?_
    have hinv : τ ^ (p - 1) / (τ ^ p) ^ 2 = (τ ^ (1 + p))⁻¹ := by
      rw [div_eq_iff (pow_ne_zero 2 hpow), inv_mul_eq_div, eq_div_iff hpow1,
        ← rpow_add hτpos, sq, ← rpow_add hτpos]
      congr 1
      ring
    calc (cos τ * τ ^ p - sin τ * (p * τ ^ (p - 1))) / (τ ^ p) ^ 2
        = cos τ * (τ ^ p / (τ ^ p) ^ 2) - p * sin τ * (τ ^ (p - 1) / (τ ^ p) ^ 2) := by ring
      _ = cos τ / τ ^ p - p * (sin τ / τ ^ (1 + p)) := by
          rw [hinv, sq, div_mul_eq_div_div, div_self hpow]; ring
  have hint_cos := intervalIntegrable_cos_div_rpow hp le_rfl hR.le
  have hint_sin := intervalIntegrable_sin_div_rpow (by linarith : 1 + p < 2) le_rfl hR.le
  have h0 : Tendsto (fun τ : ℝ ↦ sin τ / τ ^ p) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 1 - p))
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos hτ p)]
    calc |sin τ| / τ ^ p
        ≤ τ / τ ^ p := by
          gcongr
          simpa [abs_of_pos hτ] using abs_sin_le_abs (x := τ)
      _ = τ ^ (1 : ℝ) / τ ^ p := by rw [rpow_one]
      _ = τ ^ (1 - p) := by rw [rpow_sub hτ]
  have hR_lim : Tendsto (fun τ : ℝ ↦ sin τ / τ ^ p) (𝓝[<] R) (𝓝 (sin R / R ^ p)) := by
    have hc : ContinuousAt (fun τ : ℝ ↦ sin τ / τ ^ p) R :=
      continuous_sin.continuousAt.div (continuousAt_rpow_const R p (.inl hR.ne'))
        (rpow_pos_of_pos hR p).ne'
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hderiv
    (hint_cos.sub (hint_sin.const_mul p)) h0 hR_lim
  rw [intervalIntegral.integral_sub hint_cos (hint_sin.const_mul p),
    intervalIntegral.integral_const_mul, sub_zero] at hftc
  linarith

/-- Improper convergence of the cosine-power Mellin integral for $0 < p < 1$:
$\int_0^R \cos \tau / \tau^p\,d\tau \to
p (p + 1) \int_0^\infty (1 - \cos \tau) / \tau^{p + 2}\,d\tau$ as $R \to +\infty$. -/
theorem tendsto_integral_cos_div_rpow_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) atTop
      (𝓝 (p * (p + 1) * ∫ τ in Ioi (0 : ℝ), (1 - cos τ) / τ ^ (p + 2))) := by
  have hbdry : Tendsto (fun R : ℝ ↦ sin R / R ^ p) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop hp0)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (rpow_pos_of_pos hR p), rpow_neg hR.le,
      ← one_div]
    exact div_le_div_of_nonneg_right (abs_sin_le_one R) (rpow_nonneg hR.le p)
  have hsin := tendsto_integral_sin_div_rpow_atTop (q := 1 + p) (by linarith) (by linarith)
  have hcomb := hbdry.add (hsin.const_mul p)
  have heq_lim : 0 + p * ((1 + p) * ∫ τ in Ioi (0 : ℝ), (1 - cos τ) / τ ^ (1 + (1 + p))) =
      p * (p + 1) * ∫ τ in Ioi (0 : ℝ), (1 - cos τ) / τ ^ (p + 2) := by
    rw [show 1 + (1 + p) = p + 2 by ring]
    ring
  rw [heq_lim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (integral_cos_div_rpow_eq_add_integral hp1 hR).symm

/-- Upper boundedness of `Real.sin` under `atTop`. -/
theorem isBoundedUnder_le_sin_atTop : IsBoundedUnder (· ≤ ·) atTop sin :=
  ⟨1, eventually_map.mpr (Eventually.of_forall sin_le_one)⟩

/-- Lower boundedness of `Real.sin` under `atTop`. -/
theorem isBoundedUnder_ge_sin_atTop : IsBoundedUnder (· ≥ ·) atTop sin :=
  ⟨-1, eventually_map.mpr (Eventually.of_forall neg_one_le_sin)⟩

/-- Lower limit of `Real.sin` at $+\infty$: $\liminf_{R \to +\infty} \sin R = -1$. -/
theorem liminf_sin_atTop : Filter.liminf sin atTop = -1 := by
  refine le_antisymm ?_ (le_liminf_of_le
    isBoundedUnder_le_sin_atTop.isCobounded_flip (Eventually.of_forall neg_one_le_sin))
  refine liminf_le_of_frequently_le ?_ isBoundedUnder_ge_sin_atTop
  rw [frequently_atTop]
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + π / 2) / (2 * π))
  refine ⟨-(π / 2) + (n : ℝ) * (2 * π), ?_, ?_⟩
  · have hmul : M + π / 2 < (n : ℝ) * (2 * π) := (div_lt_iff₀ two_pi_pos).mp hn
    linarith
  · rw [sin_add_nat_mul_two_pi, sin_neg, sin_pi_div_two]

/-- Upper limit of `Real.sin` at $+\infty$: $\limsup_{R \to +\infty} \sin R = 1$. -/
theorem limsup_sin_atTop : Filter.limsup sin atTop = 1 := by
  refine le_antisymm (limsup_le_of_le
    isBoundedUnder_ge_sin_atTop.isCobounded_flip (Eventually.of_forall sin_le_one)) ?_
  refine le_limsup_of_frequently_le ?_ isBoundedUnder_le_sin_atTop
  rw [frequently_atTop]
  intro M
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (2 * π))
  refine ⟨π / 2 + (n : ℝ) * (2 * π), ?_, ?_⟩
  · have hmul : M < (n : ℝ) * (2 * π) := (div_lt_iff₀ two_pi_pos).mp hn
    linarith [pi_div_two_pos]
  · rw [sin_add_nat_mul_two_pi, sin_pi_div_two]

/-- Exact evaluation of the $p = 0$ cosine integral:
$\int_0^R (\cos \tau) / \tau^0\,d\tau = \sin R$ for all $R \in \mathbb{R}$. -/
theorem integral_cos_div_rpow_zero (R : ℝ) :
    ∫ τ in (0 : ℝ)..R, cos τ / τ ^ (0 : ℝ) = sin R := by
  simp only [rpow_zero, div_one, integral_cos, sin_zero, sub_zero]

/-- Lower limit of the $p = 0$ cosine integral at $+\infty$:
$\liminf_{R \to +\infty} \int_0^R (\cos \tau) / \tau^0\,d\tau = -1$. -/
theorem liminf_integral_cos_div_rpow_zero_atTop :
    Filter.liminf (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, cos τ / τ ^ (0 : ℝ)) atTop = -1 := by
  simp only [integral_cos_div_rpow_zero]
  exact liminf_sin_atTop

/-- Upper limit of the $p = 0$ cosine integral at $+\infty$:
$\limsup_{R \to +\infty} \int_0^R (\cos \tau) / \tau^0\,d\tau = 1$. -/
theorem limsup_integral_cos_div_rpow_zero_atTop :
    Filter.limsup (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, cos τ / τ ^ (0 : ℝ)) atTop = 1 := by
  simp only [integral_cos_div_rpow_zero]
  exact limsup_sin_atTop

/-- Asymptotic vanishing of the scaled sine remainder
$R^p \int_0^R (\sin \tau) / \tau^{1 + p}\,d\tau$ for $-1 \le p < 0$. -/
theorem tendsto_rpow_mul_integral_sin_div_rpow_add_one_atTop {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    Tendsto (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, sin τ / τ ^ (1 + p)) atTop (𝓝 0) := by
  have hp_neg : Tendsto (fun R : ℝ ↦ R ^ p) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp0)
  rcases hp1.eq_or_lt with rfl | hp_gt
  · have h2 : Tendsto (fun R : ℝ ↦ 2 * R ^ (-1 : ℝ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hp_neg.const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
    have hint : ∫ τ in (0 : ℝ)..R, sin τ / τ ^ (1 + (-1 : ℝ)) = 1 - cos R := by
      simp only [add_neg_cancel, rpow_zero, div_one, integral_sin, cos_zero]
    rw [hint, norm_mul, Real.norm_of_nonneg (rpow_nonneg hR.le (-1 : ℝ)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hR.le (-1 : ℝ))
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one R))]
    linarith [neg_one_le_cos R]
  · have hsin := tendsto_integral_sin_div_rpow_atTop (q := 1 + p) (by linarith) (by linarith)
    simpa only [zero_mul] using hp_neg.mul hsin

/-- Convergence of the scaled cosine-integral oscillation defect
$R^p \int_0^R (\cos \tau) / \tau^p\,d\tau - \sin R \to 0$ as $R \to +\infty$ for $-1 \le p < 0$. -/
theorem tendsto_rpow_mul_integral_cos_div_rpow_sub_sin_atTop {p : ℝ} (hp1 : -1 ≤ p)
    (hp0 : p < 0) :
    Tendsto (fun R : ℝ ↦ R ^ p * (∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) - sin R) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ p * (R ^ p * ∫ τ in (0 : ℝ)..R, sin τ / τ ^ (1 + p)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_integral_sin_div_rpow_add_one_atTop hp1 hp0).const_mul p
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R (hR : 0 < R)
  rw [integral_cos_div_rpow_eq_add_integral (by linarith : p < 1) hR, mul_add]
  have hpow : R ^ p ≠ 0 := (rpow_pos_of_pos hR p).ne'
  rw [mul_div_cancel₀ _ hpow]
  ring

/-- Upper boundedness of $R^p \int_0^R (\cos \tau) / \tau^p\,d\tau$ under `atTop` for
$-1 \le p < 0$. -/
theorem isBoundedUnder_le_rpow_mul_integral_cos_atTop {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    IsBoundedUnder (· ≤ ·) atTop (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) := by
  obtain ⟨b, hb⟩ := (tendsto_rpow_mul_integral_cos_div_rpow_sub_sin_atTop hp1 hp0).isBoundedUnder_le
  rw [eventually_map] at hb
  exact ⟨b + 1, eventually_map.mpr (hb.mono fun R hR ↦ by linarith [sin_le_one R])⟩

/-- Lower boundedness of $R^p \int_0^R (\cos \tau) / \tau^p\,d\tau$ under `atTop` for
$-1 \le p < 0$. -/
theorem isBoundedUnder_ge_rpow_mul_integral_cos_atTop {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    IsBoundedUnder (· ≥ ·) atTop (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) := by
  obtain ⟨b, hb⟩ := (tendsto_rpow_mul_integral_cos_div_rpow_sub_sin_atTop hp1 hp0).isBoundedUnder_ge
  rw [eventually_map] at hb
  exact ⟨b - 1, eventually_map.mpr (hb.mono fun R hR ↦ by linarith [neg_one_le_sin R])⟩

/-- Lower limit of the scaled cosine-power Mellin integral for $-1 \le p < 0$:
$\liminf_{R \to +\infty} R^p \int_0^R (\cos \tau) / \tau^p\,d\tau = -1$. -/
theorem liminf_rpow_mul_integral_cos_div_rpow_atTop {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    Filter.liminf (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) atTop = -1 := by
  let d : ℝ → ℝ := fun R ↦ R ^ p * (∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) - sin R
  have hd := tendsto_rpow_mul_integral_cos_div_rpow_sub_sin_atTop hp1 hp0
  have hsplit : (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) = d + sin := by
    ext R; dsimp [d]; ring
  rw [hsplit]
  refine le_antisymm ?_ ?_
  · have hle := liminf_add_le hd.isBoundedUnder_ge hd.isBoundedUnder_le
      isBoundedUnder_ge_sin_atTop isBoundedUnder_le_sin_atTop.isCobounded_flip
    simpa only [hd.limsup_eq, liminf_sin_atTop, zero_add] using hle
  · have hge := le_liminf_add hd.isBoundedUnder_ge hd.isBoundedUnder_le
      isBoundedUnder_ge_sin_atTop isBoundedUnder_le_sin_atTop.isCobounded_flip
    simpa only [hd.liminf_eq, liminf_sin_atTop, zero_add] using hge

/-- Upper limit of the scaled cosine-power Mellin integral for $-1 \le p < 0$:
$\limsup_{R \to +\infty} R^p \int_0^R (\cos \tau) / \tau^p\,d\tau = 1$. -/
theorem limsup_rpow_mul_integral_cos_div_rpow_atTop {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    Filter.limsup (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) atTop = 1 := by
  let d : ℝ → ℝ := fun R ↦ R ^ p * (∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) - sin R
  have hd := tendsto_rpow_mul_integral_cos_div_rpow_sub_sin_atTop hp1 hp0
  have hsplit : (fun R : ℝ ↦ R ^ p * ∫ τ in (0 : ℝ)..R, cos τ / τ ^ p) = sin + d := by
    ext R; dsimp [d]; ring
  rw [hsplit]
  refine le_antisymm ?_ ?_
  · have hle := limsup_add_le isBoundedUnder_ge_sin_atTop isBoundedUnder_le_sin_atTop
      hd.isCoboundedUnder_le hd.isBoundedUnder_le
    simpa only [limsup_sin_atTop, hd.limsup_eq, add_zero] using hle
  · have hge := le_limsup_add isBoundedUnder_le_sin_atTop
      isBoundedUnder_ge_sin_atTop.isCobounded_flip hd.isBoundedUnder_le hd.isBoundedUnder_ge
    simpa only [limsup_sin_atTop, hd.liminf_eq, add_zero] using hge

/-! ### Critical Endpoint Sharpness Witness -/

/-- Sharpness witness at $q = 0$: positivity of `Real.integral_sin_div_rpow_pos` fails at
$q = 0$ since $\int_0^{2\pi} (\sin \tau) / \tau^0\,d\tau = 0$. -/
theorem integral_sin_div_rpow_zero_two_pi :
    ∫ τ in (0 : ℝ)..(2 * π), sin τ / τ ^ (0 : ℝ) = 0 := by
  simp only [rpow_zero, div_one, integral_sin, cos_two_pi, cos_zero, sub_self]

end Real
