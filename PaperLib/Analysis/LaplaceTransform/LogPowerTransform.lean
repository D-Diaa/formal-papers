/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LaplaceTransform.VolterraConvolution
public import PaperLib.Analysis.SpecialFunctions.GammaLogMoments

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Real Digamma Reflection, Logarithmic-Power Laplace Transforms, and Half-Gaussian Log Moments

This module establishes textbook identities for the real digamma function, unilateral real and
complex Laplace transforms of power-logarithm kernels, and half-Gaussian power and power-logarithm
integrals on `(0, ∞)`. All results are proved unconditionally under standard Lean axioms.

## Main results

- `Real.digamma_one_sub_sub_digamma_of_ne_int`, `Real.digamma_one_sub_sub_digamma`: Euler's
  reflection formula $\psi(1 - \sigma) - \psi(\sigma) = \pi \cos(\pi \sigma) / \sin(\pi \sigma)$
  for non-integer $\sigma$ and in particular for $0 < \sigma < 1$.
- `LaplaceTransform.realLaplaceTransform_rpow_div_gamma`:
  $\mathcal{L}_{\mathbb{R}}\{t \mapsto t^{k - 1} / \Gamma(k)\}(s) = s^{-k}$ for $k, s > 0$.
- `LaplaceTransform.integrableOn_exp_neg_mul_rpow_mul_log`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_log`,
  `LaplaceTransform.realLaplaceTransform_rpow_mul_digamma_sub_log_div_gamma`: exponential
  integrability and evaluations
  $\mathcal{L}_{\mathbb{R}}\{t \mapsto t^{k - 1} \log t\}(s) =
  \Gamma(k) s^{-k} (\psi(k) - \log s)$ and
  $\mathcal{L}_{\mathbb{R}}\{t \mapsto (t^{k - 1} / \Gamma(k)) (\psi(k) - \log t)\}(s) =
  \log s / s^k$ for $k, s > 0$.
- `LaplaceTransform.integrableOn_cexp_neg_mul_rpow_mul_digamma_sub_log_div_gamma`,
  `LaplaceTransform.integral_cexp_neg_mul_rpow_mul_digamma_sub_log_div_gamma`: holomorphic
  extension of $\int_{(0, \infty)} e^{-s t} \frac{t^{k - 1}}{\Gamma(k)} (\psi(k) - \log t)\,dt =
  \frac{\log s}{s^k}$ to the open right half-plane $\mathrm{Re}(s) > 0$.
- `LaplaceTransform.integrableOn_exp_neg_mul_sq_mul_rpow`,
  `LaplaceTransform.integral_Ioi_exp_neg_mul_sq_mul_rpow`,
  `LaplaceTransform.integrableOn_exp_neg_mul_sq_mul_rpow_mul_log`,
  `LaplaceTransform.integral_Ioi_exp_neg_mul_sq_mul_rpow_mul_log`: integrability and closed-form
  evaluations of the half-Gaussian power and power-logarithm integrals on $(0, \infty)$ for
  $a, \sigma > 0$.

## References

- M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions with Formulas, Graphs, and
  Mathematical Tables*, National Bureau of Standards, Applied Mathematics Series 55, 1964,
  §§6.3.7, 29.3.7, 29.3.99 (ISBN 978-0-486-61272-0).
-/

public section

namespace Real

/-- Euler's reflection formula for the real digamma function at non-integer reals:
$\psi(1 - \sigma) - \psi(\sigma) = \pi \cos(\pi \sigma) / \sin(\pi \sigma)$ (Abramowitz & Stegun
§6.3.7). -/
theorem digamma_one_sub_sub_digamma_of_ne_int {σ : ℝ} (hσ : ∀ n : ℤ, σ ≠ n) :
    Real.digamma (1 - σ) - Real.digamma σ =
      Real.pi * Real.cos (Real.pi * σ) / Real.sin (Real.pi * σ) := by
  have hne : ∀ n : ℤ, (σ : ℂ) ≠ n := fun n hn ↦
    hσ n (Complex.ofReal_injective (by simpa using hn))
  apply Complex.ofReal_injective
  have href := Complex.digamma_one_sub hne
  rw [Complex.cot_eq_cos_div_sin] at href
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.digamma_ofReal]
  linear_combination href

/-- Euler's reflection formula for the real digamma function on $(0, 1)$:
$\psi(1 - \sigma) - \psi(\sigma) = \pi \cos(\pi \sigma) / \sin(\pi \sigma)$ (Abramowitz & Stegun
§6.3.7). -/
theorem digamma_one_sub_sub_digamma {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Real.digamma (1 - σ) - Real.digamma σ =
      Real.pi * Real.cos (Real.pi * σ) / Real.sin (Real.pi * σ) :=
  digamma_one_sub_sub_digamma_of_ne_int fun n hn ↦ by
    have hlt0 : (0 : ℤ) < n := by exact_mod_cast hn ▸ hσ0
    have hlt1 : n < (1 : ℤ) := by exact_mod_cast hn ▸ hσ1
    omega

end Real

namespace LaplaceTransform

open MeasureTheory Set Filter
open scoped Topology

section RealLogPowerTransform

private lemma integrableOn_exp_neg_mul_rpow {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * t ^ (k - 1)) (Ioi 0) := by
  have hu : IntegrableOn (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-u)) (Ioi 0) := by
    simpa only [pow_zero, mul_one] using Real.integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi 0 hk
  have hu_scaled :
      IntegrableOn (fun t : ℝ ↦ (r * t) ^ (k - 1) * Real.exp (-(r * t))) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-u)) 0 hr,
      mul_zero]
    exact hu
  have hu_eq : EqOn (fun t : ℝ ↦ (r * t) ^ (k - 1) * Real.exp (-(r * t)))
      (fun t : ℝ ↦ r ^ (k - 1) * (Real.exp (-r * t) * t ^ (k - 1))) (Ioi 0) := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    dsimp only
    rw [Real.mul_rpow hr.le ht0.le, neg_mul]
    ring
  have hpow :
      IntegrableOn (fun t : ℝ ↦ r ^ (-(k - 1)) *
        (r ^ (k - 1) * (Real.exp (-r * t) * t ^ (k - 1)))) (Ioi 0) :=
    (hu_scaled.congr_fun hu_eq measurableSet_Ioi).const_mul (r ^ (-(k - 1)))
  refine hpow.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]

private lemma rpow_mul_log_exp_neg_scaling {k s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    s ^ (1 - k) * ((s * t) ^ (k - 1) * Real.log (s * t) * Real.exp (-(s * t)) -
      Real.log s * ((s * t) ^ (k - 1) * Real.exp (-(s * t)))) =
      Real.exp (-s * t) * (t ^ (k - 1) * Real.log t) := by
  have hmul_pow : (s * t) ^ (k - 1) = s ^ (k - 1) * t ^ (k - 1) := Real.mul_rpow hs.le ht.le
  have hs_cancel : s ^ (1 - k) * s ^ (k - 1) = 1 := by
    rw [← Real.rpow_add hs, show (1 - k) + (k - 1) = 0 by ring, Real.rpow_zero]
  have hlog : Real.log (s * t) = Real.log s + Real.log t := Real.log_mul hs.ne' ht.ne'
  have hneg : -(s * t) = -s * t := by ring
  rw [hmul_pow, hlog, hneg]
  linear_combination (Real.exp (-s * t) * t ^ (k - 1) * Real.log t) * hs_cancel

/-- Unilateral real Laplace transform of the normalized power kernel $t \mapsto t^{k - 1} /
\Gamma(k)$ on $(0, \infty)$ for $k > 0$ and $s > 0$, evaluated to $s^{-k}$. -/
theorem realLaplaceTransform_rpow_div_gamma {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    realLaplaceTransform (fun t : ℝ ↦ t ^ (k - 1) / Real.Gamma k) s = s ^ (-k) := by
  have hcongr : EqOn (fun t : ℝ ↦ t ^ (k - 1) / Real.Gamma k)
      (fun t : ℝ ↦ (Real.Gamma k)⁻¹ * t ^ (k - 1)) (Ioi 0) := fun t _ ↦ by
    dsimp only; ring
  rw [realLaplaceTransform_congr hcongr s, realLaplaceTransform_const_mul,
    realLaplaceTransform_rpow (by linarith : (-1 : ℝ) < k - 1) hs]
  have hΓ : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  rw [show k - 1 + 1 = k by ring, Real.rpow_neg hs.le]
  field_simp [hΓ]

/-- Exponential integrability on $(0, \infty)$ of the power-logarithm kernel
$t \mapsto e^{-s t} (t^{k - 1} \log t)$ for $k > 0$ and $s > 0$. -/
theorem integrableOn_exp_neg_mul_rpow_mul_log {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * (t ^ (k - 1) * Real.log t)) (Ioi 0) := by
  have h0 : IntegrableOn (fun u : ℝ ↦ u ^ (k - 1) * Real.log u * Real.exp (-u)) (Ioi 0) := by
    simpa only [pow_one] using Real.integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi 1 hk
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-u)) (Ioi 0) := by
    simpa only [pow_zero, mul_one] using Real.integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi 0 hk
  have h0_scaled :
      IntegrableOn (fun t : ℝ ↦ (s * t) ^ (k - 1) * Real.log (s * t) * Real.exp (-(s * t)))
        (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ u ^ (k - 1) * Real.log u * Real.exp (-u)) 0 hs, mul_zero]
    exact h0
  have h1_scaled :
      IntegrableOn (fun t : ℝ ↦ (s * t) ^ (k - 1) * Real.exp (-(s * t))) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-u)) 0 hs,
      mul_zero]
    exact h1
  have hcomb : IntegrableOn (fun t : ℝ ↦
      s ^ (1 - k) * ((s * t) ^ (k - 1) * Real.log (s * t) * Real.exp (-(s * t)) -
        Real.log s * ((s * t) ^ (k - 1) * Real.exp (-(s * t))))) (Ioi 0) :=
    (h0_scaled.sub (h1_scaled.const_mul (Real.log s))).const_mul (s ^ (1 - k))
  exact hcomb.congr_fun (fun t ht ↦ rpow_mul_log_exp_neg_scaling hs (mem_Ioi.mp ht))
    measurableSet_Ioi

/-- Unilateral real Laplace transform of $t \mapsto t^{k - 1} \log t$ on $(0, \infty)$ for
$k > 0$ and $s > 0$ (Abramowitz & Stegun §29.3.99):
$\mathcal{L}_{\mathbb{R}}\{t \mapsto t^{k - 1} \log t\}(s) = \Gamma(k)\,s^{-k}(\psi(k) - \log s)$.
-/
theorem realLaplaceTransform_rpow_mul_log {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    realLaplaceTransform (fun t : ℝ ↦ t ^ (k - 1) * Real.log t) s =
      Real.Gamma k * s ^ (-k) * (Real.digamma k - Real.log s) := by
  have hΓ_pos : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hΓ_ne : Real.Gamma k ≠ 0 := hΓ_pos.ne'
  have hΓ_deriv :
      ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * Real.log u * Real.exp (-u) =
        Real.Gamma k * Real.digamma k := by
    have hd : iteratedDeriv 1 Real.Gamma k = Real.Gamma k * Real.digamma k := by
      rw [iteratedDeriv_one, ← mul_div_cancel₀ (deriv Real.Gamma k) hΓ_ne,
        ← logDeriv_apply, ← Real.digamma_def, mul_comm]
    rw [← hd, Real.iteratedDeriv_Gamma_eq_integral 1 hk]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp only [pow_one]
  have hΓ_eq : ∫ u in Ioi (0 : ℝ), u ^ (k - 1) * Real.exp (-u) = Real.Gamma k := by
    rw [Real.Gamma_eq_integral hk]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
  have hint_u1 : IntegrableOn (fun u : ℝ ↦ u ^ (k - 1) * Real.log u * Real.exp (-u)) (Ioi 0) := by
    simpa only [pow_one] using Real.integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi 1 hk
  have hint_u0 : IntegrableOn (fun u : ℝ ↦ u ^ (k - 1) * Real.exp (-u)) (Ioi 0) := by
    simpa only [pow_zero, mul_one] using Real.integrableOn_rpow_mul_log_pow_mul_exp_neg_Ioi 0 hk
  have h_scaled :
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (k - 1) * Real.log t)) =
        s ^ (-k) * ∫ u in Ioi (0 : ℝ),
          (u ^ (k - 1) * Real.log u * Real.exp (-u) -
            Real.log s * (u ^ (k - 1) * Real.exp (-u))) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ (k - 1) * Real.log u * Real.exp (-u) -
        Real.log s * (u ^ (k - 1) * Real.exp (-u))) 0 hs
    rw [mul_zero, smul_eq_mul] at hcomp
    have h_eq :
        ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * (t ^ (k - 1) * Real.log t) =
          s ^ (1 - k) * ∫ t in Ioi (0 : ℝ),
            ((s * t) ^ (k - 1) * Real.log (s * t) * Real.exp (-(s * t)) -
              Real.log s * ((s * t) ^ (k - 1) * Real.exp (-(s * t)))) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi
        fun t ht ↦ (rpow_mul_log_exp_neg_scaling hs (mem_Ioi.mp ht)).symm
    rw [h_eq, hcomp, ← mul_assoc, ← Real.rpow_neg_one s, ← Real.rpow_add hs]
    congr 2
    ring
  rw [realLaplaceTransform_def, h_scaled, integral_sub hint_u1 (hint_u0.const_mul (Real.log s)),
    integral_const_mul, hΓ_deriv, hΓ_eq]
  ring

/-- Unilateral real Laplace transform of the normalized digamma-logarithm kernel
$t \mapsto (t^{k - 1} / \Gamma(k)) (\psi(k) - \log t)$ on $(0, \infty)$ for $k > 0$ and $s > 0$,
evaluated to $\log s / s^k$. -/
theorem realLaplaceTransform_rpow_mul_digamma_sub_log_div_gamma {k s : ℝ}
    (hk : 0 < k) (hs : 0 < s) :
    realLaplaceTransform
        (fun t : ℝ ↦ t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t)) s =
      Real.log s / s ^ k := by
  have hΓ_ne : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk).ne'
  have hf1_aux :
      IntegrableOn
        (fun t : ℝ ↦ (Real.digamma k / Real.Gamma k) * (Real.exp (-s * t) * t ^ (k - 1)))
        (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow hk hs).const_mul (Real.digamma k / Real.Gamma k)
  have hf1 :
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-s * t) * (Real.digamma k * (t ^ (k - 1) / Real.Gamma k)))
        (Ioi 0) :=
    hf1_aux.congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hf2_aux :
      IntegrableOn
        (fun t : ℝ ↦ (Real.Gamma k)⁻¹ * (Real.exp (-s * t) * (t ^ (k - 1) * Real.log t)))
        (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_mul_log hk hs).const_mul (Real.Gamma k)⁻¹
  have hf2 :
      IntegrableOn
        (fun t : ℝ ↦ Real.exp (-s * t) * ((Real.Gamma k)⁻¹ * (t ^ (k - 1) * Real.log t)))
        (Ioi 0) :=
    hf2_aux.congr_fun (fun t _ ↦ by dsimp only; ring) measurableSet_Ioi
  have hcongr : EqOn (fun t : ℝ ↦ t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t))
      ((fun t : ℝ ↦ Real.digamma k * (t ^ (k - 1) / Real.Gamma k)) -
        fun t : ℝ ↦ (Real.Gamma k)⁻¹ * (t ^ (k - 1) * Real.log t)) (Ioi 0) := fun t _ ↦ by
    dsimp only [Pi.sub_apply]
    ring
  rw [realLaplaceTransform_congr hcongr s, realLaplaceTransform_sub hf1 hf2,
    realLaplaceTransform_const_mul, realLaplaceTransform_const_mul,
    realLaplaceTransform_rpow_div_gamma hk hs, realLaplaceTransform_rpow_mul_log hk hs,
    Real.rpow_neg hs.le]
  field_simp [hΓ_ne]
  ring

end RealLogPowerTransform

section ComplexLogPowerTransform

private lemma aestronglyMeasurable_rpow_digamma_sub_log (k : ℝ) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t))
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  refine ((continuousOn_id.rpow_const fun _ ht ↦ Or.inl (mem_Ioi.mp ht).ne').div_const _).mul
    (continuousOn_const.sub ?_)
  exact Real.continuousOn_log.mono fun _ ht ↦ (mem_Ioi.mp ht).ne'

private lemma integrableOn_rpow_mul_exp_neg_mul {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * |t ^ (k - 1) / Real.Gamma k *
      (Real.digamma k - Real.log t)|) (Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * (t ^ (k - 1) * Real.log t)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow_mul_log hk hr
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * t ^ (k - 1)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rpow hk hr
  have hsum :
      IntegrableOn (fun t : ℝ ↦
        (|Real.digamma k| / Real.Gamma k) * (Real.exp (-r * t) * t ^ (k - 1)) +
          (Real.Gamma k)⁻¹ * ‖Real.exp (-r * t) * (t ^ (k - 1) * Real.log t)‖) (Ioi 0) :=
    (h0.const_mul (|Real.digamma k| / Real.Gamma k)).add (h1.norm.const_mul (Real.Gamma k)⁻¹)
  refine hsum.mono' ?_ ?_
  · exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_rpow_digamma_sub_log k))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hΓ_pos : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
    have hpow_pos : 0 < t ^ (k - 1) := Real.rpow_pos_of_pos ht0 _
    have hexp_pos : 0 < Real.exp (-r * t) := Real.exp_pos _
    simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_abs, abs_of_pos hexp_pos,
      abs_of_pos hpow_pos, abs_of_pos hΓ_pos]
    calc Real.exp (-r * t) * (t ^ (k - 1) / Real.Gamma k * |Real.digamma k - Real.log t|)
        = (Real.Gamma k)⁻¹ * (Real.exp (-r * t) * t ^ (k - 1)) *
            |Real.digamma k - Real.log t| := by ring
      _ ≤ (Real.Gamma k)⁻¹ * (Real.exp (-r * t) * t ^ (k - 1)) *
            (|Real.digamma k| + |Real.log t|) := by
          gcongr
          exact abs_sub _ _
      _ = (|Real.digamma k| / Real.Gamma k) * (Real.exp (-r * t) * t ^ (k - 1)) +
            (Real.Gamma k)⁻¹ * (Real.exp (-r * t) * (t ^ (k - 1) * |Real.log t|)) := by ring

private lemma integrableOn_mul_rpow_mul_exp_neg_mul {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t * (Real.exp (-r * t) * |t ^ (k - 1) / Real.Gamma k *
      (Real.digamma k - Real.log t)|)) (Ioi 0) := by
  have hk1 : 0 < k + 1 := by linarith
  have h1 := integrableOn_rpow_mul_exp_neg_mul hk1 hr
  have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-r * t) * t ^ k) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using integrableOn_exp_neg_mul_rpow hk1 hr
  have hΓk : 0 < Real.Gamma k := Real.Gamma_pos_of_pos hk
  have hΓk1 : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos hk1
  have hcomb :
      IntegrableOn (fun t : ℝ ↦
        k * (Real.exp (-r * t) * |t ^ (k + 1 - 1) / Real.Gamma (k + 1) *
          (Real.digamma (k + 1) - Real.log t)|) +
          (Real.Gamma (k + 1))⁻¹ * (Real.exp (-r * t) * t ^ k)) (Ioi 0) :=
    (h1.const_mul k).add (h0.const_mul (Real.Gamma (k + 1))⁻¹)
  refine hcomb.mono' ?_ ?_
  · refine (continuous_id.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul ?_
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable (aestronglyMeasurable_rpow_digamma_sub_log k))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hpow_pos : 0 < t ^ (k - 1) := Real.rpow_pos_of_pos ht0 _
    have hpowk_pos : 0 < t ^ k := Real.rpow_pos_of_pos ht0 _
    have hexp_pos : 0 < Real.exp (-r * t) := Real.exp_pos _
    have ht_pow : t * t ^ (k - 1) = t ^ k := by
      conv_lhs => enter [1]; rw [← Real.rpow_one t]
      rw [← Real.rpow_add ht0, add_sub_cancel]
    have hrec_Γ : Real.Gamma (k + 1) = k * Real.Gamma k := Real.Gamma_add_one hk.ne'
    have hrec_ψ : Real.digamma (k + 1) = Real.digamma k + 1 / k :=
      Real.digamma_apply_add_one fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiff :
        |Real.digamma k - Real.log t| ≤ |Real.digamma (k + 1) - Real.log t| + k⁻¹ := by
      have h1' : Real.digamma k - Real.log t = (Real.digamma (k + 1) - Real.log t) - k⁻¹ := by
        rw [hrec_ψ, one_div]; ring
      rw [h1']
      exact (abs_sub (Real.digamma (k + 1) - Real.log t) k⁻¹).trans_eq
        (by rw [abs_of_pos (inv_pos.mpr hk)])
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le
      (mul_nonneg hexp_pos.le (abs_nonneg _)))]
    calc t * (Real.exp (-r * t) * |t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t)|)
        = (Real.exp (-r * t) * (t ^ k / Real.Gamma k)) * |Real.digamma k - Real.log t| := by
          rw [abs_mul, abs_div, abs_of_pos hpow_pos, abs_of_pos hΓk]
          calc t * (Real.exp (-r * t) * (t ^ (k - 1) / Real.Gamma k *
                |Real.digamma k - Real.log t|))
              = Real.exp (-r * t) * ((t * t ^ (k - 1)) / Real.Gamma k) *
                  |Real.digamma k - Real.log t| := by ring
            _ = (Real.exp (-r * t) * (t ^ k / Real.Gamma k)) * |Real.digamma k - Real.log t| := by
                rw [ht_pow]
      _ ≤ (Real.exp (-r * t) * (t ^ k / Real.Gamma k)) *
            (|Real.digamma (k + 1) - Real.log t| + k⁻¹) := by
          gcongr
      _ = k * (Real.exp (-r * t) * |t ^ (k + 1 - 1) / Real.Gamma (k + 1) *
            (Real.digamma (k + 1) - Real.log t)|) +
            (Real.Gamma (k + 1))⁻¹ * (Real.exp (-r * t) * t ^ k) := by
          have hpow1 : t ^ (k + 1 - 1) = t ^ k := by rw [add_sub_cancel_right]
          rw [hpow1, abs_mul, abs_div, abs_of_pos hpowk_pos, abs_of_pos hΓk1, hrec_Γ]
          field_simp [hk.ne', hΓk.ne']

private lemma aestronglyMeasurable_cexp_kernel (k : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) :=
  (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_rpow_digamma_sub_log k))

private lemma aestronglyMeasurable_cexp_deriv_kernel (k : ℝ) (z : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦
      -(t : ℂ) * Complex.exp (-z * (t : ℂ)) *
        (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) :=
  ((Complex.continuous_ofReal.neg).mul (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_rpow_digamma_sub_log k))

/-- Complex half-plane integrability on $(0, \infty)$ of the normalized digamma-logarithm kernel
$t \mapsto e^{-s t} \frac{t^{k - 1}}{\Gamma(k)} (\psi(k) - \log t)$ for $k > 0$ and
$\mathrm{Re}(s) > 0$. -/
theorem integrableOn_cexp_neg_mul_rpow_mul_digamma_sub_log_div_gamma {k : ℝ} (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) *
      (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ))) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-s.re * t) *
      |t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t)|) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul hk hs
  refine hdom.mono' (aestronglyMeasurable_cexp_kernel k s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, le_rfl]

private lemma differentiableOn_cexp_digamma_sub_log {k : ℝ} (hk : 0 < k) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
        (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ)))
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  let r : ℝ := z₀.re / 2
  have hr_pos : 0 < r := half_pos hz₀_re
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f : ℂ → ℝ → ℂ := fun z t ↦ Complex.exp (-z * (t : ℂ)) *
    (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ))
  let f' : ℂ → ℝ → ℂ := fun z t ↦ -(t : ℂ) * Complex.exp (-z * (t : ℂ)) *
    (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ))
  let bound : ℝ → ℝ := fun t ↦ t * (Real.exp (-r * t) *
    |t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t)|)
  have hf_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (f z) μ :=
    Eventually.of_forall fun z ↦ aestronglyMeasurable_cexp_kernel k z
  have hf_int : Integrable (f z₀) μ :=
    integrableOn_cexp_neg_mul_rpow_mul_digamma_sub_log_div_gamma hk hz₀_re
  have hf'_meas : AEStronglyMeasurable (f' z₀) μ := aestronglyMeasurable_cexp_deriv_kernel k z₀
  have h_bound : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r, ‖f' z t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hre_dist : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
    have hz_dist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hsub : z₀.re - z.re ≤ r := (abs_sub_le_iff.mp (hre_dist.trans hz_dist.le)).2
    have hz_re : r ≤ z.re := by dsimp only [r] at hsub ⊢; linarith
    have hexp_le : Real.exp (-z.re * t) ≤ Real.exp (-r * t) :=
      Real.exp_le_exp.mpr (by nlinarith)
    dsimp only [f', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
      Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)) ht0.le
  have h_bound_int : Integrable bound μ := integrableOn_mul_rpow_mul_exp_neg_mul hk hr_pos
  have h_diff : ∀ᵐ t ∂μ, ∀ z ∈ Metric.ball z₀ r, HasDerivAt (f · t) (f' z t) z := by
    filter_upwards with t z _
    have hd1 : HasDerivAt (fun w : ℂ ↦ -w * (t : ℂ)) (-(t : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (t : ℂ))
    have hd2 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (t : ℂ)))
        (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ))) z := hd1.cexp
    simpa [f, f', mul_comm, mul_assoc, mul_left_comm] using
      hd2.mul_const (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr_pos)
    hf_meas hf_int hf'_meas h_bound h_bound_int h_diff).2.differentiableAt.differentiableWithinAt

/-- Complex half-plane evaluation of the normalized digamma-logarithm Laplace integral on
$\mathrm{Re}(s) > 0$ for $k > 0$ (Abramowitz & Stegun §29.3.99):
$\int_{(0, \infty)} e^{-s t} \frac{t^{k - 1}}{\Gamma(k)} (\psi(k) - \log t)\,dt =
\frac{\log s}{s^k}$. -/
theorem integral_cexp_neg_mul_rpow_mul_digamma_sub_log_div_gamma {k : ℝ} (hk : 0 < k)
    {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) *
      (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ)) =
      Complex.log s / s ^ (k : ℂ) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  let F : ℂ → ℂ := fun z ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) *
    (((t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t) : ℝ) : ℂ))
  let G : ℂ → ℂ := fun z ↦ Complex.log z / z ^ (k : ℂ)
  have hU_open : IsOpen U := Complex.isOpen_re_gt 0
  have hU_pre : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  -- Step 1: Analyticity of both sides on the right half-plane `U = {z | 0 < z.re}`.
  have hF_an : AnalyticOnNhd ℂ F U :=
    (differentiableOn_cexp_digamma_sub_log hk).analyticOnNhd hU_open
  have hG_an : AnalyticOnNhd ℂ G U := by
    have hid : AnalyticOnNhd ℂ id U := analyticOnNhd_id
    have hslit : ∀ z ∈ U, z ∈ Complex.slitPlane := fun z hz ↦
      Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have hnum : AnalyticOnNhd ℂ Complex.log U := hid.clog hslit
    have hden : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ (k : ℂ)) U :=
      hid.cpow analyticOnNhd_const hslit
    refine hnum.div hden fun z hz ↦ ?_
    refine Complex.cpow_ne_zero_iff.mpr (Or.inl fun h0 ↦ ?_)
    have hz_re : 0 < z.re := hz
    rw [h0, Complex.zero_re] at hz_re
    exact lt_irrefl 0 hz_re
  -- Step 2: Agreement on a sequence `1 + (n + 1)⁻¹ → 1` along `(1, ∞)`.
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), F z = G z := by
    rw [Filter.frequently_iff]
    intro S hS
    rcases Metric.mem_nhdsWithin_iff.mp hS with ⟨ε, hε, hball⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    let x : ℝ := 1 + ((n : ℝ) + 1)⁻¹
    have hx_pos : 0 < x := by positivity
    have hx_mem : (x : ℂ) ∈ Metric.ball (1 : ℂ) ε ∩ ({(1 : ℂ)})ᶜ := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        simpa [x, one_div, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))] using
          hn
      · intro h1
        have hx1 : x = 1 := Complex.ofReal_injective (by simpa using h1)
        have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        linarith
    refine ⟨(x : ℂ), hball hx_mem, ?_⟩
    have hreal := realLaplaceTransform_rpow_mul_digamma_sub_log_div_gamma hk hx_pos
    have hF_real : F (x : ℂ) = ((realLaplaceTransform
        (fun t : ℝ ↦ t ^ (k - 1) / Real.Gamma k * (Real.digamma k - Real.log t)) x : ℝ) : ℂ) := by
      dsimp only [F]
      rw [realLaplaceTransform_def, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [show Complex.exp (-(x : ℂ) * (t : ℂ)) = ((Real.exp (-x * t) : ℝ) : ℂ) by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_exp], ← Complex.ofReal_mul]
    have hG_real : G (x : ℂ) = ((Real.log x / x ^ k : ℝ) : ℂ) := by
      dsimp only [G]
      rw [← Complex.ofReal_log hx_pos.le, ← Complex.ofReal_cpow hx_pos.le, ← Complex.ofReal_div]
    rw [hF_real, hG_real, hreal]
  -- Step 3: Analytic continuation across the preconnected domain `U`.
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an hU_pre (by simp [U]) hfreq hs

end ComplexLogPowerTransform

section HalfGaussianMoments

private lemma rpow_sq_mul_self {x σ : ℝ} (hx : 0 < x) :
    x * (x ^ 2) ^ (σ - 1) = x ^ (2 * σ - 1) := by
  have hsq : (x ^ 2) ^ (σ - 1) = x ^ (2 * (σ - 1)) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]
    simp
  rw [hsq]
  conv_lhs => enter [1]; rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  congr 1
  ring

private lemma integrableOn_Ioi_sq_comp_iff (g : ℝ → ℝ) :
    IntegrableOn (fun x : ℝ ↦ (2 * x) * g (x ^ 2)) (Ioi 0) ↔ IntegrableOn g (Ioi 0) := by
  have h := integrableOn_Ioi_comp_rpow_iff g (p := (2 : ℝ)) two_ne_zero
  refine Iff.trans (integrableOn_congr_fun (fun x _ ↦ ?_) measurableSet_Ioi) h
  rw [smul_eq_mul, abs_of_pos two_pos, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two]

private lemma integral_Ioi_sq_comp (g : ℝ → ℝ) :
    ∫ x in Ioi (0 : ℝ), (2 * x) * g (x ^ 2) = ∫ t in Ioi (0 : ℝ), g t := by
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) two_pos
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]

private lemma halfGaussian_log_sq_eq {a σ x : ℝ} (hx : 0 < x) :
    (2 * x) * ((1 / 4) * (Real.exp (-a * x ^ 2) * ((x ^ 2) ^ (σ - 1) * Real.log (x ^ 2)))) =
      Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) * Real.log x := by
  have hlog : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow, Nat.cast_two]
  rw [hlog]
  calc (2 * x) * ((1 / 4) * (Real.exp (-a * x ^ 2) * ((x ^ 2) ^ (σ - 1) * (2 * Real.log x))))
      = Real.exp (-a * x ^ 2) * (x * (x ^ 2) ^ (σ - 1)) * Real.log x := by ring
    _ = Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) * Real.log x := by rw [rpow_sq_mul_self hx]

/-- Integrability of the half-Gaussian power kernel $x \mapsto e^{-a x^2} x^{2\sigma - 1}$ on
$(0, \infty)$ for $a > 0$ and $\sigma > 0$. -/
theorem integrableOn_exp_neg_mul_sq_mul_rpow {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1)) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * (Real.exp (-a * t) * t ^ (σ - 1))
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow hσ ha).const_mul (1 / 2)
  have hpull : IntegrableOn (fun x : ℝ ↦ (2 * x) * g (x ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_sq_comp_iff g).mpr hg_int
  refine hpull.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx0 : 0 < x := mem_Ioi.mp hx
  dsimp only [g]
  calc (2 * x) * ((1 / 2) * (Real.exp (-a * x ^ 2) * (x ^ 2) ^ (σ - 1)))
      = Real.exp (-a * x ^ 2) * (x * (x ^ 2) ^ (σ - 1)) := by ring
    _ = Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) := by rw [rpow_sq_mul_self hx0]

/-- Closed-form evaluation of the half-Gaussian power integral on $(0, \infty)$ for $a > 0$ and
$\sigma > 0$:
$\int_{(0, \infty)} e^{-a x^2} x^{2\sigma - 1}\,dx = \frac{1}{2} a^{-\sigma} \Gamma(\sigma)$. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_rpow {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) =
      (1 / 2) * a ^ (-σ) * Real.Gamma σ := by
  let g : ℝ → ℝ := fun t ↦ (1 / 2) * (Real.exp (-a * t) * (t ^ (σ - 1) / Real.Gamma σ))
  have h_ch := integral_Ioi_sq_comp g
  have h_lhs :
      (∫ x in Ioi (0 : ℝ), (2 * x) * g (x ^ 2)) =
        (Real.Gamma σ)⁻¹ * ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := mem_Ioi.mp hx
    dsimp only [g]
    calc (2 * x) * ((1 / 2) * (Real.exp (-a * x ^ 2) * ((x ^ 2) ^ (σ - 1) / Real.Gamma σ)))
        = (Real.Gamma σ)⁻¹ * (Real.exp (-a * x ^ 2) * (x * (x ^ 2) ^ (σ - 1))) := by ring
      _ = (Real.Gamma σ)⁻¹ * (Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1)) := by
          rw [rpow_sq_mul_self hx0]
  have h_rhs : (∫ t in Ioi (0 : ℝ), g t) = (1 / 2) * a ^ (-σ) := by
    have hlap := realLaplaceTransform_rpow_div_gamma hσ ha
    rw [realLaplaceTransform_def] at hlap
    have hpull : (∫ t in Ioi (0 : ℝ), g t) =
        (1 / 2) * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * (t ^ (σ - 1) / Real.Gamma σ) := by
      rw [← integral_const_mul]
    rw [hpull, hlap]
  have hΓ_ne : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ).ne'
  have h_comb :
      (Real.Gamma σ)⁻¹ * ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) =
        (1 / 2) * a ^ (-σ) := by
    rw [← h_lhs, h_ch, h_rhs]
  calc ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1)
      = Real.Gamma σ * ((Real.Gamma σ)⁻¹ *
          ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hΓ_ne, one_mul]
    _ = Real.Gamma σ * ((1 / 2) * a ^ (-σ)) := by rw [h_comb]
    _ = (1 / 2) * a ^ (-σ) * Real.Gamma σ := by ring

/-- Integrability of the half-Gaussian power-logarithm kernel
$x \mapsto e^{-a x^2} x^{2\sigma - 1} \log x$ on $(0, \infty)$ for $a > 0$ and $\sigma > 0$. -/
theorem integrableOn_exp_neg_mul_sq_mul_rpow_mul_log {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) * Real.log x) (Ioi 0) := by
  let g : ℝ → ℝ := fun t ↦ (1 / 4) * (Real.exp (-a * t) * (t ^ (σ - 1) * Real.log t))
  have hg_int : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_neg_mul_rpow_mul_log hσ ha).const_mul (1 / 4)
  have hpull : IntegrableOn (fun x : ℝ ↦ (2 * x) * g (x ^ 2)) (Ioi 0) :=
    (integrableOn_Ioi_sq_comp_iff g).mpr hg_int
  exact hpull.congr_fun (fun x hx ↦ halfGaussian_log_sq_eq (mem_Ioi.mp hx)) measurableSet_Ioi

/-- Closed-form evaluation of the half-Gaussian power-logarithm integral on $(0, \infty)$ for
$a > 0$ and $\sigma > 0$:
$\int_{(0, \infty)} e^{-a x^2} x^{2\sigma - 1} \log x\,dx =
\frac{1}{4} a^{-\sigma} \Gamma(\sigma) (\psi(\sigma) - \log a)$. -/
theorem integral_Ioi_exp_neg_mul_sq_mul_rpow_mul_log {a σ : ℝ} (ha : 0 < a) (hσ : 0 < σ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) * Real.log x =
      (1 / 4) * a ^ (-σ) * Real.Gamma σ * (Real.digamma σ - Real.log a) := by
  let g : ℝ → ℝ := fun t ↦ (1 / 4) * (Real.exp (-a * t) * (t ^ (σ - 1) * Real.log t))
  have h_ch := integral_Ioi_sq_comp g
  have h_lhs :
      (∫ x in Ioi (0 : ℝ), (2 * x) * g (x ^ 2)) =
        ∫ x in Ioi (0 : ℝ), Real.exp (-a * x ^ 2) * x ^ (2 * σ - 1) * Real.log x :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ halfGaussian_log_sq_eq (mem_Ioi.mp hx)
  have h_rhs :
      (∫ t in Ioi (0 : ℝ), g t) =
        (1 / 4) * a ^ (-σ) * Real.Gamma σ * (Real.digamma σ - Real.log a) := by
    have hlap := realLaplaceTransform_rpow_mul_log hσ ha
    rw [realLaplaceTransform_def] at hlap
    have hpull : (∫ t in Ioi (0 : ℝ), g t) =
        (1 / 4) * ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) * (t ^ (σ - 1) * Real.log t) := by
      rw [← integral_const_mul]
    rw [hpull, hlap]
    ring
  rw [← h_lhs, h_ch, h_rhs]

end HalfGaussianMoments

end LaplaceTransform
