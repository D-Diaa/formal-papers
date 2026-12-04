module

public import PaperLib.Probability.GaussianTail.SzarekWerner

import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RandomShift
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Gaussian Quantile Tail Bounds, Asymptotics, and Rational Approximations

This module develops explicit nonasymptotic bounds, endpoint asymptotics, and rational-approximation
envelopes for the standard Gaussian quantile function `(gaussianReal 0 1).quantile` on $(0, 1)$.

1. **Calculus, Chernoff quantile bounds, and derivative envelopes**: explicit derivative
   `(gaussianReal 0 1).quantile' u = √(2π) exp(z(u)^2 / 2) = (φ(z(u)))⁻¹` on $(0, 1)$ (derived
   from `QMC.hasDerivAt_quantile_gaussianReal_zero_one`), nonnegativity on $[1 / 2, 1)$, subgaussian
   upper bounds $z(u) \le \sqrt{-2 \log(1 - u)}$ on $[1 / 2, 1)$ and
   $|z(u)| \le \sqrt{-2 \log(\min(u, 1 - u))}$ on $(0, 1)$, and sharp derivative bounds
   $\sqrt{2\pi} \exp(z(u)^2 / 2) \le \sqrt{\pi / 2}\,(1 - u)^{-1}$ on $[1 / 2, 1)$ and
   $\le \sqrt{\pi / 2}\,(\min(u, 1 - u))^{-1}$ on $(0, 1)$.
2. **Endpoint asymptotic expansions**: $\sqrt{-2 \log Q(x)} - x \to 0$ as $x \to +\infty$, whence
   $z(u) + \sqrt{-2 \log u} \to 0$ as $u \to 0^+$ and
   $z(u) - \sqrt{-2 \log(1 - u)} \to 0$ as $u \to 1^-$.
3. **Abramowitz–Stegun rational quantile polynomial bounds**: for the degree-$(2, 3)$ rational
   modifier $r(\tau)$ in Abramowitz–Stegun, upper bound $\tau - r(\tau) \le \tau$ on
   $(\sqrt{\log 4}, \infty)$, modulus bound $|\tau - r(\tau)| \le \tau$ for $\tau > \sqrt{\log 4}$
   (indeed $\tau \ge 1$), nonnegativity $0 \le \tau - r(\tau)$ for $\tau \ge 1.1774101$, lower
   bound $-10^{-6} \le \tau - r(\tau)$ for $\tau > \sqrt{\log 4}$, and a rational witness
   $\tau > \sqrt{\log 4}$ where the minimax approximation satisfies $\tau - r(\tau) < 0$.

## Main declarations

- `ProbabilityTheory.hasDerivAt_quantile_gaussianReal_zero_one_exp`,
  `ProbabilityTheory.deriv_quantile_gaussianReal_zero_one`,
  `ProbabilityTheory.deriv_quantile_gaussianReal_zero_one_eq_inv_gaussianPDFReal`:
  pointwise derivative of `(gaussianReal 0 1).quantile` on $(0, 1)$.
- `ProbabilityTheory.quantile_gaussianReal_zero_one_nonneg`,
  `ProbabilityTheory.quantile_gaussianReal_zero_one_le_sqrt_neg_two_log`,
  `ProbabilityTheory.abs_quantile_gaussianReal_zero_one_le_sqrt_neg_two_log`,
  `ProbabilityTheory.deriv_quantile_gaussianReal_zero_one_le`,
  `ProbabilityTheory.deriv_quantile_gaussianReal_zero_one_le_inv_min`:
  nonnegativity, logarithmic quantile bounds, and inverse-tail derivative bounds.
- `ProbabilityTheory.tendsto_sqrt_neg_two_log_gaussianQ_sub_atTop`,
  `ProbabilityTheory.tendsto_quantile_gaussianReal_zero_one_add_sqrt_neg_two_log`,
  `ProbabilityTheory.tendsto_quantile_gaussianReal_zero_one_sub_sqrt_neg_two_log_one_sub`:
  asymptotic quantile expansions at $0^+$ and $1^-$.
- `ProbabilityTheory.abramowitzRational`, `ProbabilityTheory.abramowitz_tau_pol_nonneg`,
  `ProbabilityTheory.abramowitz_tau_pol_le`, `ProbabilityTheory.abs_abramowitz_tau_pol_le`,
  `ProbabilityTheory.neg_inv_million_le_abramowitz_tau_pol`,
  `ProbabilityTheory.exists_sqrt_log_four_lt_abramowitz_tau_pol_neg`:
  Abramowitz–Stegun rational approximation inequalities and minimax overshoot witness.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Standard Gaussian Quantile Derivative and Nonasymptotic Tail Bounds -/

/-- At every interior probability level $u \in (0, 1)$, the standard Gaussian quantile function
`t ↦ (gaussianReal 0 1).quantile t` has derivative $\sqrt{2\pi}\,\exp(z(u)^2 / 2)$, where
$z(u) = (\mathcal{N}(0, 1)).\mathrm{quantile}(u)$. -/
theorem hasDerivAt_quantile_gaussianReal_zero_one_exp {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (fun t ↦ (gaussianReal 0 1).quantile t)
      (Real.sqrt (2 * Real.pi) * Real.exp (((gaussianReal 0 1).quantile u) ^ 2 / 2)) u := by
  refine (QMC.hasDerivAt_quantile_gaussianReal_zero_one hu).congr_deriv ?_
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_inv, inv_inv, ← Real.exp_neg, neg_neg]

/-- Pointwise `deriv` formula for `(gaussianReal 0 1).quantile` on $(0, 1)$. -/
theorem deriv_quantile_gaussianReal_zero_one {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ (gaussianReal 0 1).quantile t) u =
      Real.sqrt (2 * Real.pi) * Real.exp (((gaussianReal 0 1).quantile u) ^ 2 / 2) :=
  (hasDerivAt_quantile_gaussianReal_zero_one_exp hu).deriv

/-- Inverse-density representation of the derivative of `(gaussianReal 0 1).quantile` on $(0, 1)$:
$(z'(u)) = (\phi(z(u)))^{-1}$. -/
theorem deriv_quantile_gaussianReal_zero_one_eq_inv_gaussianPDFReal {u : ℝ}
    (hu : u ∈ Set.Ioo 0 1) :
    deriv (fun t ↦ (gaussianReal 0 1).quantile t) u =
      (gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile u))⁻¹ :=
  (QMC.hasDerivAt_quantile_gaussianReal_zero_one hu).deriv

/-- Strict positivity of the standard Gaussian quantile on $(1 / 2, 1)$. -/
theorem quantile_gaussianReal_zero_one_pos {u : ℝ} (hu : u ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    0 < (gaussianReal 0 1).quantile u := by
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hu01]
  refine mul_pos (Real.sqrt_pos.mpr two_pos) ?_
  exact Real.erfInv_pos_iff.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Nonnegativity of the standard Gaussian quantile on $[1 / 2, 1)$. -/
theorem quantile_gaussianReal_zero_one_nonneg {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    0 ≤ (gaussianReal 0 1).quantile u := by
  rcases eq_or_lt_of_le hu.1 with hhalf | hgt
  · rw [← hhalf, quantile_gaussianReal_zero_one_half]
  · exact (quantile_gaussianReal_zero_one_pos ⟨hgt, hu.2⟩).le

private lemma two_mul_one_sub_le_exp_neg_quantile_sq_div_two {u : ℝ}
    (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    2 * (1 - u) ≤ Real.exp (-((gaussianReal 0 1).quantile u) ^ 2 / 2) := by
  have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have hcher := gaussianQ_le_half_mul_exp_neg_sq_div_two (quantile_gaussianReal_zero_one_nonneg hu)
  rw [gaussianQ_quantile_gaussianReal hu01] at hcher
  linarith

private lemma exp_quantile_sq_div_two_le_inv_two_mul_one_sub {u : ℝ}
    (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Real.exp (((gaussianReal 0 1).quantile u) ^ 2 / 2) ≤ (2 * (1 - u))⁻¹ := by
  set z : ℝ := (gaussianReal 0 1).quantile u
  have h1u : 0 < 2 * (1 - u) := by linarith [hu.2]
  have hle := two_mul_one_sub_le_exp_neg_quantile_sq_div_two hu
  have hexp_mul : Real.exp (-z ^ 2 / 2) * Real.exp (z ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -z ^ 2 / 2 + z ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [← one_div, le_div_iff₀ h1u]
  calc
    Real.exp (z ^ 2 / 2) * (2 * (1 - u))
      ≤ Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = 1 := by rw [mul_comm, hexp_mul]

/-- Subgaussian upper bound for the standard Gaussian quantile on $[1 / 2, 1)$:
$z(u) \le \sqrt{-2 \log(1 - u)}$. -/
theorem quantile_gaussianReal_zero_one_le_sqrt_neg_two_log {u : ℝ}
    (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (gaussianReal 0 1).quantile u ≤ Real.sqrt (-2 * Real.log (1 - u)) := by
  set z : ℝ := (gaussianReal 0 1).quantile u
  have hz : 0 ≤ z := quantile_gaussianReal_zero_one_nonneg hu
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hle_exp : 1 - u ≤ Real.exp (-z ^ 2 / 2) :=
    (by linarith : 1 - u ≤ 2 * (1 - u)).trans (two_mul_one_sub_le_exp_neg_quantile_sq_div_two hu)
  have hlog : Real.log (1 - u) ≤ -z ^ 2 / 2 := by
    simpa [Real.log_exp] using Real.log_le_log h1u hle_exp
  have hsq : z ^ 2 ≤ -2 * Real.log (1 - u) := by linarith
  rw [← Real.sqrt_sq hz]
  exact Real.sqrt_le_sqrt hsq

/-- Two-sided subgaussian modulus bound for the standard Gaussian quantile on $(0, 1)$:
$|z(u)| \le \sqrt{-2 \log(\min(u, 1 - u))}$. -/
theorem abs_quantile_gaussianReal_zero_one_le_sqrt_neg_two_log {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    |(gaussianReal 0 1).quantile u| ≤ Real.sqrt (-2 * Real.log (min u (1 - u))) := by
  rcases le_or_gt (1 / 2 : ℝ) u with hge | hlt
  · have hmin : min u (1 - u) = 1 - u := min_eq_right (by linarith)
    rw [hmin, abs_of_nonneg (quantile_gaussianReal_zero_one_nonneg ⟨hge, hu.2⟩)]
    exact quantile_gaussianReal_zero_one_le_sqrt_neg_two_log ⟨hge, hu.2⟩
  · have hmin : min u (1 - u) = u := min_eq_left (by linarith)
    have hu' : 1 - u ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith [hu.1]⟩
    have hsym := quantile_gaussianReal_zero_one_one_sub hu
    have hnn := quantile_gaussianReal_zero_one_nonneg hu'
    have hub := quantile_gaussianReal_zero_one_le_sqrt_neg_two_log hu'
    rw [sub_sub_cancel] at hub
    rw [hmin, ← abs_neg, ← hsym, abs_of_nonneg hnn]
    exact hub

private lemma sqrt_two_pi_div_two_eq_sqrt_pi_div_two :
    Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul zero_le_two, div_eq_div_iff two_ne_zero hs2]
  linear_combination Real.sqrt Real.pi * Real.sq_sqrt zero_le_two

/-- Sharp upper bound on the derivative expression $\sqrt{2\pi}\,\exp(z(u)^2 / 2)$ for
$u \in [1 / 2, 1)$, attaining equality at $u = 1 / 2$. -/
theorem deriv_quantile_gaussianReal_zero_one_le {u : ℝ} (hu : u ∈ Set.Ico (1 / 2 : ℝ) 1) :
    Real.sqrt (2 * Real.pi) * Real.exp (((gaussianReal 0 1).quantile u) ^ 2 / 2) ≤
      Real.sqrt (Real.pi / 2) * (1 - u)⁻¹ := by
  have hexp := exp_quantile_sq_div_two_le_inv_two_mul_one_sub hu
  calc
    Real.sqrt (2 * Real.pi) * Real.exp (((gaussianReal 0 1).quantile u) ^ 2 / 2)
      ≤ Real.sqrt (2 * Real.pi) * (2 * (1 - u))⁻¹ :=
        mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 * Real.pi) / 2) * (1 - u)⁻¹ := by
        rw [mul_inv, div_eq_mul_inv, mul_assoc]
    _ = Real.sqrt (Real.pi / 2) * (1 - u)⁻¹ := by
        rw [sqrt_two_pi_div_two_eq_sqrt_pi_div_two]

/-- Global symmetric upper bound on the derivative expression $\sqrt{2\pi}\,\exp(z(u)^2 / 2)$ across
all $u \in (0, 1)$. -/
theorem deriv_quantile_gaussianReal_zero_one_le_inv_min {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Real.sqrt (2 * Real.pi) * Real.exp (((gaussianReal 0 1).quantile u) ^ 2 / 2) ≤
      Real.sqrt (Real.pi / 2) * (min u (1 - u))⁻¹ := by
  rcases le_or_gt (1 / 2 : ℝ) u with hge | hlt
  · rw [min_eq_right (by linarith)]
    exact deriv_quantile_gaussianReal_zero_one_le ⟨hge, hu.2⟩
  · rw [min_eq_left (by linarith)]
    have hu' : 1 - u ∈ Set.Ico (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith [hu.1]⟩
    have h := deriv_quantile_gaussianReal_zero_one_le hu'
    rwa [quantile_gaussianReal_zero_one_one_sub hu, neg_sq, sub_sub_cancel] at h

/-! ### 2. Asymptotic Quantile Expansions at $0^+$ and $1^-$ -/

private lemma tendsto_sqrt_atTop_local : Tendsto Real.sqrt atTop atTop :=
  tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨max b 0 ^ 2, fun x hx ↦ by
    have hle : max b 0 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (le_max_right b 0)]
      exact Real.sqrt_le_sqrt hx
    exact (le_max_left b 0).trans hle⟩

/-- Asymptotic inversion of the Gaussian upper tail:
$\sqrt{-2 \log Q(x)} - x \to 0$ as $x \to +\infty$. -/
theorem tendsto_sqrt_neg_two_log_gaussianQ_sub_atTop :
    Tendsto (fun x ↦ Real.sqrt (-2 * Real.log (gaussianQ x)) - x) atTop (𝓝 0) := by
  set C : ℝ := 2 * Real.sqrt (2 * Real.pi)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hmaj : Tendsto (fun x : ℝ ↦ 4 / Real.sqrt x + (2 * Real.log C) / x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ 4 / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_sqrt_atTop_local
    have h2 : Tendsto (fun x : ℝ ↦ (2 * Real.log C) / x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add h2
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    have hle_exp : gaussianQ x ≤ Real.exp (-x ^ 2 / 2) :=
      (gaussianQ_le_half_mul_exp_neg_sq_div_two hx0).trans
        (by linarith [Real.exp_pos (-x ^ 2 / 2)])
    have hlog : Real.log (gaussianQ x) ≤ -x ^ 2 / 2 := by
      simpa [Real.log_exp] using Real.log_le_log (gaussianQ_pos x) hle_exp
    have hsq_le : x ^ 2 ≤ -2 * Real.log (gaussianQ x) := by linarith
    have hsq : x ≤ Real.sqrt (-2 * Real.log (gaussianQ x)) := by
      conv_lhs => rw [← Real.sqrt_sq hx0]
      exact Real.sqrt_le_sqrt hsq_le
    linarith
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hsx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
    have hR_lb : (2 * x)⁻¹ ≤ millsRatio x := by
      have h1 : (2 * x)⁻¹ ≤ x / (x ^ 2 + 1) := by
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact h1.trans (div_add_one_lt_millsRatio x).le
    have hQ_lb : (C * x)⁻¹ * Real.exp (-x ^ 2 / 2) ≤ gaussianQ x := by
      rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
        TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]
      have hinv_eq : (C * x)⁻¹ = (2 * x)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
        dsimp [C]; rw [mul_inv, mul_inv]; ring
      rw [hinv_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_right hR_lb (by positivity)
    have hlog_lb : -Real.log C - Real.log x - x ^ 2 / 2 ≤ Real.log (gaussianQ x) := by
      have hpos : 0 < (C * x)⁻¹ * Real.exp (-x ^ 2 / 2) := by positivity
      have hle := Real.log_le_log hpos hQ_lb
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
        Real.log_mul hC_pos.ne' hx_pos.ne', Real.log_exp] at hle
      linarith
    have hlog_x_le : Real.log x ≤ 2 * Real.sqrt x := by
      have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_pos.le
      have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; ring
      linarith [Real.log_le_sub_one_of_pos hsx_pos]
    set sQ : ℝ := Real.sqrt (-2 * Real.log (gaussianQ x))
    have hle_exp : gaussianQ x ≤ Real.exp (-x ^ 2 / 2) :=
      (gaussianQ_le_half_mul_exp_neg_sq_div_two hx_pos.le).trans
        (by linarith [Real.exp_pos (-x ^ 2 / 2)])
    have hA_ge : x ^ 2 ≤ -2 * Real.log (gaussianQ x) := by
      have h := Real.log_le_log (gaussianQ_pos x) hle_exp
      rw [Real.log_exp] at h; linarith
    have hsQ_nn : 0 ≤ sQ := Real.sqrt_nonneg _
    have hsQ_sq : sQ ^ 2 = -2 * Real.log (gaussianQ x) :=
      Real.sq_sqrt ((sq_nonneg x).trans hA_ge)
    have hdiff_sq : (sQ - x) * (sQ + x) ≤ 4 * Real.sqrt x + 2 * Real.log C := by
      have hid : (sQ - x) * (sQ + x) = sQ ^ 2 - x ^ 2 := by ring
      rw [hid, hsQ_sq]; linarith
    have hge_x : x ≤ sQ + x := le_add_of_nonneg_left hsQ_nn
    have hsQ_ge_x : x ≤ sQ := by
      rw [← Real.sqrt_sq hx_pos.le]; exact Real.sqrt_le_sqrt hA_ge
    have hdiv_le : sQ - x ≤ (4 * Real.sqrt x + 2 * Real.log C) / x := by
      rw [le_div_iff₀ hx_pos]
      calc
        (sQ - x) * x ≤ (sQ - x) * (sQ + x) :=
          mul_le_mul_of_nonneg_left hge_x (sub_nonneg.mpr hsQ_ge_x)
        _ ≤ 4 * Real.sqrt x + 2 * Real.log C := hdiff_sq
    refine hdiv_le.trans_eq ?_
    rw [add_div]
    congr 1
    rw [div_eq_div_iff hx_pos.ne' hsx_pos.ne']
    linear_combination 4 * Real.sq_sqrt hx_pos.le

/-- Lower-tail asymptotic expansion of the standard Gaussian quantile:
$z(u) + \sqrt{-2 \log u} \to 0$ as $u \to 0^+$. -/
theorem tendsto_quantile_gaussianReal_zero_one_add_sqrt_neg_two_log :
    Filter.Tendsto (fun u ↦ (gaussianReal 0 1).quantile u + Real.sqrt (-2 * Real.log u))
      (𝓝[>] 0) (𝓝 0) := by
  have hbot : Tendsto (fun u ↦ (gaussianReal 0 1).quantile u) (𝓝[>] 0) atBot := by
    have h := TauCeti.Probability.tendsto_quantile_gaussianReal_nhdsGT_zero 0 1
    simp only [one_ne_zero, ↓reduceIte] at h
    exact EReal.tendsto_coe_nhds_bot_iff.mp h
  have hatTop : Tendsto (fun u ↦ -(gaussianReal 0 1).quantile u) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp hbot
  refine (tendsto_sqrt_neg_two_log_gaussianQ_sub_atTop.comp hatTop).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  dsimp only [Function.comp_apply]
  rw [gaussianQ_neg_quantile_gaussianReal hu]
  ring

/-- Upper-tail asymptotic expansion of the standard Gaussian quantile:
$z(u) - \sqrt{-2 \log(1 - u)} \to 0$ as $u \to 1^-$. -/
theorem tendsto_quantile_gaussianReal_zero_one_sub_sqrt_neg_two_log_one_sub :
    Filter.Tendsto (fun u ↦ (gaussianReal 0 1).quantile u - Real.sqrt (-2 * Real.log (1 - u)))
      (𝓝[<] 1) (𝓝 0) := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      eventually_nhdsWithin_of_forall fun u (hu : u < 1) ↦ sub_pos.mpr hu⟩
    have h : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 1) (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hneg := (tendsto_quantile_gaussianReal_zero_one_add_sqrt_neg_two_log.comp hsub).neg
  rw [neg_zero] at hneg
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  dsimp only [Function.comp_apply]
  rw [quantile_gaussianReal_zero_one_one_sub hu]
  ring

/-! ### 3. Abramowitz–Stegun Rational Quantile Polynomial Bounds -/

/-- The degree-$(2, 3)$ rational modifier $r(\tau)$ in Abramowitz and Stegun's rational
approximation to the standard Gaussian quantile:
$r(\tau) = (2.515517 + 0.802853\tau + 0.010328\tau^2) /
  (1 + 1.432788\tau + 0.189269\tau^2 + 0.001308\tau^3)$. -/
def abramowitzRational (τ : ℝ) : ℝ :=
  (2.515517 + 0.802853 * τ + 0.010328 * τ ^ 2) /
    (1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3)

/-- Defining rational formula for `ProbabilityTheory.abramowitzRational`. -/
theorem abramowitzRational_def (τ : ℝ) :
    abramowitzRational τ =
      (2.515517 + 0.802853 * τ + 0.010328 * τ ^ 2) /
        (1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3) := by
  rfl

private lemma one_lt_sqrt_log_four : 1 < Real.sqrt (Real.log 4) := by
  have hlog : 1 < Real.log 4 := by
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one hlog

private lemma abramowitzRational_pos_of_nonneg {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < abramowitzRational τ := by
  rw [abramowitzRational_def]
  exact div_pos (by positivity) (by positivity)

/-- For every $\tau > \sqrt{\log 4}$, the Abramowitz–Stegun rational approximation $\tau - r(\tau)$
is bounded above by $\tau$. -/
theorem abramowitz_tau_pol_le {τ : ℝ} (hτ : Real.sqrt (Real.log 4) < τ) :
    τ - abramowitzRational τ ≤ τ := by
  have h0 : 0 ≤ τ := (zero_le_one.trans one_lt_sqrt_log_four.le).trans hτ.le
  linarith [abramowitzRational_pos_of_nonneg h0]

/-- Modulus bound $|\tau - r(\tau)| \le \tau$ for the Abramowitz–Stegun rational quantile
approximation across all $\tau > \sqrt{\log 4}$. -/
theorem abs_abramowitz_tau_pol_le {τ : ℝ} (hτ : Real.sqrt (Real.log 4) < τ) :
    |τ - abramowitzRational τ| ≤ τ := by
  have h1 : 1 ≤ τ := (one_lt_sqrt_log_four.trans hτ).le
  set u : ℝ := τ - 1
  have hu : 0 ≤ u := sub_nonneg.mpr h1
  have hτ_eq : τ = 1 + u := by dsimp [u]; ring
  have hr_pos : 0 < abramowitzRational τ := abramowitzRational_pos_of_nonneg (zero_le_one.trans h1)
  have hr_le : abramowitzRational τ ≤ 2 * τ := by
    rw [abramowitzRational_def]
    have hden : 0 < 1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3 := by positivity
    rw [div_le_iff₀ hden]
    suffices hdiff : 0 ≤ 2 * τ * (1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3) -
        (2.515517 + 0.802853 * τ + 0.010328 * τ ^ 2) by linarith
    rw [hτ_eq]
    have hexp :
        2 * (1 + u) * (1 + 1.432788 * (1 + u) + 0.189269 * (1 + u) ^ 2 +
          0.001308 * (1 + u) ^ 3) -
          (2.515517 + 0.802853 * (1 + u) + 0.010328 * (1 + u) ^ 2) =
        (119877 / 62500) + (8053721 / 1000000) * u + (2003279 / 500000) * u ^ 2 +
          (194501 / 500000) * u ^ 3 + (327 / 125000) * u ^ 4 := by ring
    rw [hexp]
    positivity
  rw [abs_le]
  constructor <;> linarith

/-- Nonnegativity $0 \le \tau - r(\tau)$ of the Abramowitz–Stegun rational quantile expression for
all $\tau \ge 1.1774101$ (above the unique positive zero $\tau_* \approx 1.1774100912$ of
$\tau - r(\tau)$). -/
theorem abramowitz_tau_pol_nonneg {τ : ℝ} (hτ : (11774101 : ℝ) / 10000000 ≤ τ) :
    0 ≤ τ - abramowitzRational τ := by
  set τ₀ : ℝ := (11774101 : ℝ) / 10000000
  set u : ℝ := τ - τ₀
  have hu : 0 ≤ u := sub_nonneg.mpr hτ
  have hτ_eq : τ = τ₀ + u := by dsimp [u]; ring
  have hτ_nn : 0 ≤ τ := by linarith [show (0 : ℝ) < τ₀ by dsimp [τ₀]; norm_num]
  rw [abramowitzRational_def]
  have hden : 0 < 1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3 := by positivity
  rw [sub_nonneg, div_le_iff₀ hden]
  suffices hdiff : 0 ≤ τ * (1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3) -
      (2.515517 + 0.802853 * τ + 0.010328 * τ ^ 2) by linarith
  rw [hτ_eq]
  set P : ℝ := τ₀ * (1 + 1.432788 * τ₀ + 0.189269 * τ₀ ^ 2 + 0.001308 * τ₀ ^ 3) -
      (2.515517 + 0.802853 * τ₀ + 0.010328 * τ₀ ^ 2)
  set c₁ : ℝ := (1 - 0.802853) + 2 * (1.432788 - 0.010328) * τ₀ +
      3 * 0.189269 * τ₀ ^ 2 + 4 * 0.001308 * τ₀ ^ 3
  set c₂ : ℝ := (1.432788 - 0.010328) + 3 * 0.189269 * τ₀ + 6 * 0.001308 * τ₀ ^ 2
  set c₃ : ℝ := 0.189269 + 4 * 0.001308 * τ₀
  have hexp :
      (τ₀ + u) * (1 + 1.432788 * (τ₀ + u) + 0.189269 * (τ₀ + u) ^ 2 +
        0.001308 * (τ₀ + u) ^ 3) -
        (2.515517 + 0.802853 * (τ₀ + u) + 0.010328 * (τ₀ + u) ^ 2) =
      P + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 + 0.001308 * u ^ 4 := by
    dsimp [P, c₁, c₂, c₃]; ring
  have hP : 0 < P := by dsimp [P, τ₀]; norm_num
  have hc₁ : 0 < c₁ := by dsimp [c₁, τ₀]; norm_num
  have hc₂ : 0 < c₂ := by dsimp [c₂, τ₀]; norm_num
  have hc₃ : 0 < c₃ := by dsimp [c₃, τ₀]; norm_num
  rw [hexp]
  positivity

/-- Uniform near-nonnegativity $-(10^{-6}) \le \tau - r(\tau)$ across the entire half-line
$\tau > \sqrt{\log 4}$ corresponding to $u \in (0, 1 / 2)$. -/
theorem neg_inv_million_le_abramowitz_tau_pol {τ : ℝ} (hτ : Real.sqrt (Real.log 4) < τ) :
    -(1 / 1000000 : ℝ) ≤ τ - abramowitzRational τ := by
  have hlog4_gt : (117741 / 100000 : ℝ) ^ 2 < Real.log 4 := by
    have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
    rw [hl4]; linarith [show (117741 / 100000 : ℝ) ^ 2 < 2 * 0.6931471803 by norm_num]
  set τ₁ : ℝ := 117741 / 100000
  have hτ₁_lt : τ₁ < τ := by
    have hs : τ₁ < Real.sqrt (Real.log 4) := by
      dsimp [τ₁]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 117741 / 100000)]
      exact Real.sqrt_lt_sqrt (by norm_num) hlog4_gt
    exact hs.trans hτ
  set u : ℝ := τ - τ₁
  have hu : 0 ≤ u := sub_nonneg.mpr hτ₁_lt.le
  have hτ_eq : τ = τ₁ + u := by dsimp [u]; ring
  have hτ_nn : 0 ≤ τ := (by dsimp [τ₁]; norm_num : (0 : ℝ) ≤ τ₁).trans hτ₁_lt.le
  rw [abramowitzRational_def]
  have hden : 0 < 1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3 := by positivity
  suffices hdiff : 0 ≤ (τ + 1 / 1000000) *
      (1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3) -
      (2.515517 + 0.802853 * τ + 0.010328 * τ ^ 2) by
    have hle : (2.515517 + 0.802853 * τ + 0.010328 * τ ^ 2) /
        (1 + 1.432788 * τ + 0.189269 * τ ^ 2 + 0.001308 * τ ^ 3) ≤ τ + 1 / 1000000 :=
      (div_le_iff₀ hden).mpr (by linarith)
    linarith
  rw [hτ_eq]
  set Q₀ : ℝ := (τ₁ + 1 / 1000000) *
      (1 + 1.432788 * τ₁ + 0.189269 * τ₁ ^ 2 + 0.001308 * τ₁ ^ 3) -
      (2.515517 + 0.802853 * τ₁ + 0.010328 * τ₁ ^ 2)
  set d₁ : ℝ := (1 - 0.802853) + 1.432788 * (1 / 1000000) +
      (2 * (1.432788 - 0.010328) + 2 * 0.189269 * (1 / 1000000)) * τ₁ +
      (3 * 0.189269 + 3 * 0.001308 * (1 / 1000000)) * τ₁ ^ 2 + 4 * 0.001308 * τ₁ ^ 3
  set d₂ : ℝ := (1.432788 - 0.010328) + 0.189269 * (1 / 1000000) +
      (3 * 0.189269 + 3 * 0.001308 * (1 / 1000000)) * τ₁ + 6 * 0.001308 * τ₁ ^ 2
  set d₃ : ℝ := 0.189269 + 0.001308 * (1 / 1000000) + 4 * 0.001308 * τ₁
  have hexp :
      (τ₁ + u + 1 / 1000000) * (1 + 1.432788 * (τ₁ + u) + 0.189269 * (τ₁ + u) ^ 2 +
        0.001308 * (τ₁ + u) ^ 3) -
        (2.515517 + 0.802853 * (τ₁ + u) + 0.010328 * (τ₁ + u) ^ 2) =
      Q₀ + d₁ * u + d₂ * u ^ 2 + d₃ * u ^ 3 + 0.001308 * u ^ 4 := by
    dsimp [Q₀, d₁, d₂, d₃]; ring
  have hQ₀ : 0 < Q₀ := by dsimp [Q₀, τ₁]; norm_num
  have hd₁ : 0 < d₁ := by dsimp [d₁, τ₁]; norm_num
  have hd₂ : 0 < d₂ := by dsimp [d₂, τ₁]; norm_num
  have hd₃ : 0 < d₃ := by dsimp [d₃, τ₁]; norm_num
  rw [hexp]
  positivity

/-- Threshold sharpness for `ProbabilityTheory.abramowitz_tau_pol_nonneg`: because Abramowitz and
Stegun's minimax rational approximation overshoots $0$ at $p = 1 / 2$ ($\tau = \sqrt{\log 4}$) by
approximately $1.01 \times 10^{-7}$, there exists $\tau > \sqrt{\log 4}$ with
$\tau - r(\tau) < 0$. -/
theorem exists_sqrt_log_four_lt_abramowitz_tau_pol_neg :
    ∃ τ : ℝ, Real.sqrt (Real.log 4) < τ ∧ τ - abramowitzRational τ < 0 := by
  refine ⟨(117741005 : ℝ) / 100000000, ?_, ?_⟩
  · have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; ring
    have hlt_sq : Real.log 4 < ((117741005 : ℝ) / 100000000) ^ 2 := by
      rw [hl4]; linarith [show (2 : ℝ) * 0.6931471808 < (117741005 / 100000000) ^ 2 by norm_num]
    have hnn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 117741005 / 100000000)]
    exact Real.sqrt_lt_sqrt hnn hlt_sq
  · rw [abramowitzRational_def]
    norm_num
end ProbabilityTheory

end
