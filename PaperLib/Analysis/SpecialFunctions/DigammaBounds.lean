module

public import PaperLib.Analysis.SpecialFunctions.Polygamma

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Logarithmic Bounds and Asymptotic Ratios for the Real Digamma Function

This module establishes sharp two-sided logarithmic inequalities for the real digamma function
$\psi(x) = \Gamma'(x)/\Gamma(x)$ on $(0, \infty)$ together with asymptotic ratio limits along
arithmetic progressions:

1. **Frullani exponential integral and Gauss–Frullani remainder**: evaluation of
   $\int_0^\infty (e^{-t} - e^{-x t}) / t\,\mathrm{d}t = \log x$ for all $x > 0$ via Tonelli's
   theorem, yielding the exact Laplace-type remainder identity
   $$\log x - \psi(x)
     = \int_0^\infty \left(\frac{1}{1 - e^{-t}} - \frac{1}{t}\right) e^{-x t}\,\mathrm{d}t.$$
2. **Two-sided logarithmic bounds for $\psi(x)$**: from the uniform kernel enclosure
   $\frac{1}{2} \le \frac{1}{1 - e^{-t}} - \frac{1}{t} \le 1$ on $(0, \infty)$, integration against
   $e^{-x t}$ gives
   $$\log x - \frac{1}{x} \le \psi(x) \le \log x - \frac{1}{2x} \qquad (x > 0),$$
   along with concrete numerical specializations at $x = 2$ and uniform lower bounds
   $-(\rho + 1)^{-1} < \psi(\rho(n + 1) + 1)$ for $\rho > 0$ and $n \in \mathbb{N}$.
3. **Asymptotic ratio along arithmetic progressions**: for every $\rho > 0$,
   $$\lim_{n \to \infty} \frac{\psi(\rho n + \rho + 1)}{\psi(\rho n + 1)} = 1.$$

## Main declarations

- `Real.integrableOn_exp_sub_exp_div_Ioi`, `Real.integral_exp_sub_exp_div_Ioi`: integrability
  and Frullani's exponential integral formula
  $\int_0^\infty (e^{-t} - e^{-x t}) / t\,\mathrm{d}t = \log x$ for $x > 0$.
- `Real.integrableOn_euler_kernel_mul_exp_Ioi`, `Real.log_sub_digamma_eq_integral`: integrability
  and exact integral representation of $\log x - \psi(x)$ for $x > 0$.
- `Real.log_sub_inv_le_digamma`, `Real.digamma_le_log_sub_inv_two_mul`: sharp two-sided bounds
  $\log x - x^{-1} \le \psi(x) \le \log x - (2x)^{-1}$ for $x > 0$.
- `Real.tendsto_digamma_add_div_digamma`: convergence
  $\psi(\rho n + \rho + 1) / \psi(\rho n + 1) \to 1$ as $n \to \infty$ for $\rho > 0$.
- `Real.neg_inv_add_one_lt_digamma`: strict lower bound $-(\rho + 1)^{-1} < \psi(\rho(n + 1) + 1)$
  for $\rho > 0$ and $n \in \mathbb{N}$.
- `Real.log_two_sub_half_le_digamma_two`, `Real.digamma_two_le_log_two_sub_quarter`: concrete
  specializations $\log 2 - 2^{-1} \le \psi(2) \le \log 2 - 4^{-1}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Real

private theorem integrableOn_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ exp (-(r * t))) (Ioi 0) :=
  (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

private theorem integral_exp_neg_mul_Ioi {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi (0 : ℝ), exp (-(r * t)) = 1 / r := by
  simpa [Gamma_one] using integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr

private theorem frullani_exp_of_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun t : ℝ ↦ (exp (-a * t) - exp (-b * t)) / t) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (exp (-a * t) - exp (-b * t)) / t = log (b / a) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let ν := volume.restrict (Ioc a b)
  have hinner_s (t : ℝ) (ht : 0 < t) :
      ∫ s in Ioc a b, exp (-(s * t)) = (exp (-a * t) - exp (-b * t)) / t := by
    have hd : ∀ s ∈ uIcc a b,
        HasDerivAt (fun s : ℝ ↦ -exp (-(s * t)) / t) (exp (-(s * t))) s := fun s _ ↦
      ((((hasDerivAt_mul_const t (x := s)).neg.exp.neg).div_const t).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp; field_simp [ht.ne'])
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).intervalIntegrable _ _)]
    simp only [neg_div, sub_neg_eq_add]; ring_nf
  have htonelli := lintegral_lintegral_swap (μ := μ) (ν := ν)
    (f := fun t s ↦ ENNReal.ofReal (exp (-(s * t)))) (by fun_prop)
  have hlhs : ∫⁻ t, (∫⁻ s, ENNReal.ofReal (exp (-(s * t))) ∂ν) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-a * t) - exp (-b * t)) / t) :=
    setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((by fun_prop : Continuous fun s : ℝ ↦ exp (-(s * t))).integrableOn_Ioc)
        (ae_of_all _ fun _ ↦ exp_nonneg _), hinner_s t ht]
  have hrhs : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν =
      ENNReal.ofReal (log (b / a)) := by
    have h1 : ∫⁻ s, (∫⁻ t, ENNReal.ofReal (exp (-(s * t))) ∂μ) ∂ν =
        ∫⁻ s in Ioc a b, ENNReal.ofReal (s⁻¹) :=
      setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hs0 : 0 < s := ha.trans hs.1
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_mul_Ioi hs0)
          (ae_of_all _ fun _ ↦ exp_nonneg _), integral_exp_neg_mul_Ioi hs0, one_div]
    have hint_inv : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioc a b) :=
      (ContinuousOn.integrableOn_Icc fun s hs ↦
        (continuousAt_inv₀ (by linarith [hs.1])).continuousWithinAt).mono_set Ioc_subset_Icc_self
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_inv
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
        inv_nonneg.mpr (ha.trans hs.1).le),
      ← intervalIntegral.integral_of_le hab.le,
      integral_inv_of_pos ha (ha.trans hab)]
  have hnn : 0 ≤ᵐ[μ] fun t : ℝ ↦ (exp (-a * t) - exp (-b * t)) / t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦
      div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))) ht.le
  have hlint : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((exp (-a * t) - exp (-b * t)) / t) =
      ENNReal.ofReal (log (b / a)) := by
    rw [← hlhs, htonelli, hrhs]
  have h1le : 1 ≤ b / a := (one_le_div ha).mpr hab.le
  refine ⟨⟨Measurable.aestronglyMeasurable (by fun_prop), ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hlint]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn (Measurable.aestronglyMeasurable (by fun_prop)),
      hlint, ENNReal.toReal_ofReal (log_nonneg h1le)]

/-- Integrability of `(e^{-t} - e^{-x t}) / t` on `(0, ∞)` for `x > 0`. -/
theorem integrableOn_exp_sub_exp_div_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (exp (-t) - exp (-x * t)) / t) (Set.Ioi 0) := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · exact (frullani_exp_of_lt hx hx1).1.neg.congr_fun
      (fun t _ ↦ by dsimp; ring_nf) measurableSet_Ioi
  · exact integrableOn_zero.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  · exact (frullani_exp_of_lt zero_lt_one hx1).1.congr_fun
      (fun t _ ↦ by dsimp; ring_nf) measurableSet_Ioi

/-- **Frullani's exponential integral on `(0, ∞)`**: for every `x > 0`,
`∫_{t > 0} (e^{-t} - e^{-x t}) / t dt = log x`. -/
theorem integral_exp_sub_exp_div_Ioi {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi 0, (exp (-t) - exp (-x * t)) / t = log x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have h := (frullani_exp_of_lt hx hx1).2
    have heq : ∫ t in Set.Ioi 0, (exp (-t) - exp (-x * t)) / t =
        -∫ t in Ioi (0 : ℝ), (exp (-x * t) - exp (-1 * t)) / t := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [heq, h, one_div, log_inv, neg_neg]
  · simp
  · have h := (frullani_exp_of_lt zero_lt_one hx1).2
    have heq : ∫ t in Set.Ioi 0, (exp (-t) - exp (-x * t)) / t =
        ∫ t in Ioi (0 : ℝ), (exp (-1 * t) - exp (-x * t)) / t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [heq, h, div_one]

private theorem inv_one_sub_exp_sub_inv_le_one {t : ℝ} (ht : 0 < t) :
    1 / (1 - exp (-t)) - 1 / t ≤ 1 := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hle : t * exp (-t) ≤ 1 - exp (-t) := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_nonneg (-t))
    rw [← exp_add, add_neg_cancel, exp_zero, add_mul, one_mul] at h; linarith
  rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one, div_le_one (mul_pos hden ht)]
  nlinarith

private theorem two_sub_mul_exp_le_two_add {u : ℝ} (hu : 0 ≤ u) :
    (2 - u) * exp u ≤ 2 + u := by
  let f : ℝ → ℝ := fun s ↦ 2 + s - (2 - s) * exp s
  have hf : ∀ s : ℝ, HasDerivAt f (1 - (1 - s) * exp s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 s := (hasDerivAt_id s).const_add 2
    have hd2 : HasDerivAt (fun s : ℝ ↦ (2 - s) * exp s) ((-1) * exp s + (2 - s) * exp s) s :=
      ((hasDerivAt_id s).const_sub 2).mul (Real.hasDerivAt_exp s)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun s ↦ (hf s).differentiableAt) fun s ↦ ?_
    rw [(hf s).deriv]
    have h1 : (1 - s) * exp s ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (exp_nonneg s)
      rw [← exp_add, neg_add_cancel, exp_zero] at h; linarith
    linarith
  have h0 : f 0 ≤ f u := hmono hu
  dsimp [f] at h0
  simp only [add_zero, sub_zero, exp_zero, mul_one, sub_self] at h0
  linarith

private theorem one_half_le_inv_one_sub_exp_sub_inv {t : ℝ} (ht : 0 < t) :
    (1 / 2 : ℝ) ≤ 1 / (1 - exp (-t)) - 1 / t := by
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h1 := mul_le_mul_of_nonneg_right (two_sub_mul_exp_le_two_add ht.le) (exp_nonneg (-t))
  rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h1
  have h2 : t * (1 - exp (-t)) ≤ 2 * (t - 1 + exp (-t)) := by linarith
  rw [div_sub_div _ _ hden.ne' ht.ne', one_mul, mul_one,
    div_le_div_iff₀ zero_lt_two (mul_pos hden ht)]
  linarith

/-- Integrability of `(1 / (1 - e^{-t}) - 1 / t) e^{-x t}` on `(0, ∞)` for `x > 0`. -/
theorem integrableOn_euler_kernel_mul_exp_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t)) (Set.Ioi 0) := by
  have hexp : IntegrableOn (fun t : ℝ ↦ exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hx).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  refine hexp.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hden : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have h0 : 0 ≤ 1 / (1 - exp (-t)) - 1 / t :=
    (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (one_half_le_inv_one_sub_exp_sub_inv ht)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (exp_nonneg _))]
  exact mul_le_of_le_one_left (exp_nonneg _) (inv_one_sub_exp_sub_inv_le_one ht)

/-- **Gauss–Frullani remainder integral for `Real.digamma`**: for every `x > 0`,
`log x - ψ(x) = ∫_{t > 0} (1 / (1 - e^{-t}) - 1 / t) e^{-x t} dt`. -/
theorem log_sub_digamma_eq_integral {x : ℝ} (hx : 0 < x) :
    log x - digamma x =
      ∫ t in Set.Ioi 0, (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) := by
  rw [← integral_exp_sub_exp_div_Ioi hx, digamma_eq_integral_Ioi hx,
    ← integral_sub (integrableOn_exp_sub_exp_div_Ioi hx) (integrableOn_gauss_digamma_Ioi hx)]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

/-- **Lower logarithmic bound for `Real.digamma`**: for every `x > 0`,
`log x - x⁻¹ ≤ ψ(x)`. -/
theorem log_sub_inv_le_digamma {x : ℝ} (hx : 0 < x) :
    log x - x⁻¹ ≤ digamma x := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ exp (-x * t)) (Ioi 0) :=
    (integrableOn_exp_neg_mul_Ioi hx).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi
  have hexp_val : ∫ t in Ioi (0 : ℝ), exp (-x * t) = x⁻¹ := by
    have heq : ∫ t in Ioi (0 : ℝ), exp (-x * t) = ∫ t in Ioi (0 : ℝ), exp (-(x * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [heq, integral_exp_neg_mul_Ioi hx, one_div]
  have hmono : ∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), exp (-x * t) :=
    setIntegral_mono_on (integrableOn_euler_kernel_mul_exp_Ioi hx) hexp_int measurableSet_Ioi
      fun t ht ↦ mul_le_of_le_one_left (exp_nonneg _) (inv_one_sub_exp_sub_inv_le_one ht)
  rw [← log_sub_digamma_eq_integral hx, hexp_val] at hmono
  linarith

/-- **Upper logarithmic bound for `Real.digamma`**: for every `x > 0`,
`ψ(x) ≤ log x - (2 * x)⁻¹`. -/
theorem digamma_le_log_sub_inv_two_mul {x : ℝ} (hx : 0 < x) :
    digamma x ≤ log x - (2 * x)⁻¹ := by
  have hexp_int : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * exp (-x * t)) (Ioi 0) :=
    ((integrableOn_exp_neg_mul_Ioi hx).congr_fun
      (fun t _ ↦ by ring_nf) measurableSet_Ioi).const_mul (1 / 2 : ℝ)
  have hexp_val : ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-x * t) = (2 * x)⁻¹ := by
    have heq : ∫ t in Ioi (0 : ℝ), exp (-x * t) = ∫ t in Ioi (0 : ℝ), exp (-(x * t)) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring_nf
    rw [integral_const_mul, heq, integral_exp_neg_mul_Ioi hx]
    ring
  have hmono : ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * exp (-x * t) ≤
      ∫ t in Ioi (0 : ℝ), (1 / (1 - exp (-t)) - 1 / t) * exp (-x * t) :=
    setIntegral_mono_on hexp_int (integrableOn_euler_kernel_mul_exp_Ioi hx) measurableSet_Ioi
      fun t ht ↦ mul_le_mul_of_nonneg_right (one_half_le_inv_one_sub_exp_sub_inv ht) (exp_nonneg _)
  rw [← log_sub_digamma_eq_integral hx, hexp_val] at hmono
  linarith

/-- **Asymptotic ratio of shifted digamma values**: for every `ρ > 0`,
`ψ(ρ * n + ρ + 1) / ψ(ρ * n + 1) → 1` as `n → ∞`. -/
theorem tendsto_digamma_add_div_digamma {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n : ℕ ↦ digamma (ρ * n + ρ + 1) / digamma (ρ * n + 1)) atTop (𝓝 1) := by
  let a : ℕ → ℝ := fun n ↦ ρ * n + 1
  let b : ℕ → ℝ := fun n ↦ ρ * n + ρ + 1
  have ha_pos (n : ℕ) : 0 < a n := by
    have : 0 ≤ ρ * (n : ℝ) := by positivity
    dsimp [a]; linarith
  have ha_ge_one (n : ℕ) : 1 ≤ a n := by
    have : 0 ≤ ρ * (n : ℝ) := by positivity
    dsimp [a]; linarith
  have hb_ge_one (n : ℕ) : 1 ≤ b n := by
    have : 0 ≤ ρ * (n : ℝ) := by positivity
    dsimp [b]; linarith
  have ha_tendsto : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  have hb_tendsto : Tendsto b atTop atTop :=
    (tendsto_atTop_add_const_right atTop (ρ + 1)
      (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)).congr fun n ↦ by dsimp [b]; ring
  have hlog_a : Tendsto (fun n ↦ log (a n)) atTop atTop := tendsto_log_atTop.comp ha_tendsto
  have hlog_inv : Tendsto (fun n ↦ (log (a n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog_a
  have hlog_ratio : Tendsto (fun n ↦ log (b n) / log (a n)) atTop (𝓝 1) := by
    have hq : Tendsto (fun n ↦ 1 + ρ / a n) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ha_tendsto)
    rw [add_zero] at hq
    have hlog_q : Tendsto (fun n ↦ log (1 + ρ / a n)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ log (1 + ρ / a n)) atTop (𝓝 (log 1)) :=
        (continuousAt_log one_ne_zero).tendsto.comp hq
      rwa [log_one] at h0
    have hprod : Tendsto (fun n ↦ log (1 + ρ / a n) * (log (a n))⁻¹) atTop (𝓝 0) := by
      simpa using hlog_q.mul hlog_inv
    have h1 : Tendsto (fun n ↦ 1 + log (1 + ρ / a n) * (log (a n))⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hprod
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hlog_a.eventually_gt_atTop 0] with n hln
    have hbn : b n = a n * (1 + ρ / a n) := by
      dsimp [a, b]; field_simp [(ha_pos n).ne']; ring
    have hq_pos : 0 < 1 + ρ / a n := by
      have : 0 < ρ / a n := div_pos hρ (ha_pos n)
      linarith
    rw [hbn, log_mul (ha_pos n).ne' hq_pos.ne', add_div, div_self hln.ne']
    congr 1
  have ha_inv_log : Tendsto (fun n ↦ (a n)⁻¹ / log (a n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp ha_tendsto).mul hlog_inv
  have ha_two_inv_log : Tendsto (fun n ↦ (2 * a n)⁻¹ / log (a n)) atTop (𝓝 0) := by
    have h2a : Tendsto (fun n ↦ 2 * a n) atTop atTop :=
      ha_tendsto.const_mul_atTop zero_lt_two
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2a).mul hlog_inv
  have hb_inv_log : Tendsto (fun n ↦ (b n)⁻¹ / log (a n)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hb_tendsto).mul hlog_inv
  have hb_two_inv_log : Tendsto (fun n ↦ (2 * b n)⁻¹ / log (a n)) atTop (𝓝 0) := by
    have h2b : Tendsto (fun n ↦ 2 * b n) atTop atTop :=
      hb_tendsto.const_mul_atTop zero_lt_two
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h2b).mul hlog_inv
  have hlower : Tendsto (fun n ↦ (log (b n) - (b n)⁻¹) / (log (a n) - (2 * a n)⁻¹))
      atTop (𝓝 1) := by
    have hlim : Tendsto
        (fun n ↦ (log (b n) / log (a n) - (b n)⁻¹ / log (a n)) /
          (1 - (2 * a n)⁻¹ / log (a n))) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
      (hlog_ratio.sub hb_inv_log).div (tendsto_const_nhds.sub ha_two_inv_log) (by norm_num)
    simp only [sub_zero, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlog_a.eventually_gt_atTop 0] with n hln
    have hsub1 : log (b n) / log (a n) - (b n)⁻¹ / log (a n) =
        (log (b n) - (b n)⁻¹) / log (a n) := by rw [sub_div]
    have hsub2 : 1 - (2 * a n)⁻¹ / log (a n) =
        (log (a n) - (2 * a n)⁻¹) / log (a n) := by
      rw [sub_div, div_self hln.ne']
    rw [hsub1, hsub2, div_div_div_cancel_right₀ hln.ne']
  have hupper : Tendsto (fun n ↦ (log (b n) - (2 * b n)⁻¹) / (log (a n) - (a n)⁻¹))
      atTop (𝓝 1) := by
    have hlim : Tendsto
        (fun n ↦ (log (b n) / log (a n) - (2 * b n)⁻¹ / log (a n)) /
          (1 - (a n)⁻¹ / log (a n))) atTop (𝓝 ((1 - 0) / (1 - 0))) :=
      (hlog_ratio.sub hb_two_inv_log).div (tendsto_const_nhds.sub ha_inv_log) (by norm_num)
    simp only [sub_zero, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [hlog_a.eventually_gt_atTop 0] with n hln
    have hsub1 : log (b n) / log (a n) - (2 * b n)⁻¹ / log (a n) =
        (log (b n) - (2 * b n)⁻¹) / log (a n) := by rw [sub_div]
    have hsub2 : 1 - (a n)⁻¹ / log (a n) =
        (log (a n) - (a n)⁻¹) / log (a n) := by
      rw [sub_div, div_self hln.ne']
    rw [hsub1, hsub2, div_div_div_cancel_right₀ hln.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [hlog_a.eventually_ge_atTop 2] with n hln
    have hb_pos : 0 < b n := zero_lt_one.trans_le (hb_ge_one n)
    have ha_inv_le : (a n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ha_ge_one n)
    have ha_two_inv_le : (2 * a n)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [ha_ge_one n])
    have hden1 : 0 < log (a n) - (a n)⁻¹ := by linarith
    have hden2 : 0 < log (a n) - (2 * a n)⁻¹ := by linarith
    have hden3 : 0 < digamma (a n) := hden1.trans_le (log_sub_inv_le_digamma (ha_pos n))
    have hnum1 : log (b n) - (b n)⁻¹ ≤ digamma (b n) := log_sub_inv_le_digamma hb_pos
    have hnum0 : 0 ≤ log (b n) - (b n)⁻¹ := by
      have : 0 ≤ log (b n) := log_nonneg (hb_ge_one n)
      have : (b n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hb_ge_one n)
      have hlog_ba : log (a n) ≤ log (b n) := log_le_log (ha_pos n) (by dsimp [a, b]; linarith)
      linarith
    exact div_le_div₀ (hnum0.trans hnum1) hnum1 hden3
      ((digamma_le_log_sub_inv_two_mul (ha_pos n)))
  · filter_upwards [hlog_a.eventually_ge_atTop 2] with n hln
    have hb_pos : 0 < b n := zero_lt_one.trans_le (hb_ge_one n)
    have ha_inv_le : (a n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (ha_ge_one n)
    have hden1 : 0 < log (a n) - (a n)⁻¹ := by linarith
    have hnum2 : digamma (b n) ≤ log (b n) - (2 * b n)⁻¹ := digamma_le_log_sub_inv_two_mul hb_pos
    have hnum0 : 0 ≤ log (b n) - (2 * b n)⁻¹ := by
      have h1 : log (b n) - (b n)⁻¹ ≤ digamma (b n) := log_sub_inv_le_digamma hb_pos
      have : (b n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hb_ge_one n)
      have hlog_ba : log (a n) ≤ log (b n) := log_le_log (ha_pos n) (by dsimp [a, b]; linarith)
      linarith
    exact div_le_div₀ hnum0 hnum2 hden1 (log_sub_inv_le_digamma (ha_pos n))

/-- **Uniform lower bound along arithmetic progressions**: for every `ρ > 0` and `n : ℕ`,
`-(ρ + 1)⁻¹ < ψ(ρ * (n + 1) + 1)`. -/
theorem neg_inv_add_one_lt_digamma {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    -((ρ + 1)⁻¹) < digamma (ρ * (n + 1) + 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : ρ + 1 ≤ ρ * ((n : ℝ) + 1) + 1 := by nlinarith
  have hx1 : 1 < ρ * ((n : ℝ) + 1) + 1 := by linarith
  have hx0 : 0 < ρ * ((n : ℝ) + 1) + 1 := zero_lt_one.trans hx1
  have hlog : 0 < log (ρ * ((n : ℝ) + 1) + 1) := log_pos hx1
  have hinv : (ρ * ((n : ℝ) + 1) + 1)⁻¹ ≤ (ρ + 1)⁻¹ := inv_anti₀ (by linarith) hle
  have hdig := log_sub_inv_le_digamma hx0
  linarith

/-- Concrete lower logarithmic bound at `x = 2`: `log 2 - 2⁻¹ ≤ ψ(2)`. -/
theorem log_two_sub_half_le_digamma_two : log 2 - 2⁻¹ ≤ digamma 2 :=
  log_sub_inv_le_digamma two_pos

/-- Concrete upper logarithmic bound at `x = 2`: `ψ(2) ≤ log 2 - 4⁻¹`. -/
theorem digamma_two_le_log_two_sub_quarter : digamma 2 ≤ log 2 - 4⁻¹ := by
  have h := digamma_le_log_sub_inv_two_mul two_pos
  norm_num at h
  rwa [one_div] at h

end Real
