module

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Probability.BrownianMotion.ExponentialFunctional.DufresneMoments
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Closed-Form Negative Moments, `coth` Integral Duality, and Three-Term Asymptotics

This module derives Bougerol's closed-form inverse square-root moment, the Donati-Martin–Matsumoto–
Yor spectral `coth` integral representation of `E[(A_t^(0))⁻¹]`, and its uniform three-term
large-time asymptotic expansion up to `O(t^(-7/2))` for Yor's exponential functional of driftless
standard Brownian motion (Bougerol 1983; Yor 1992, 2001; Donati-Martin, Matsumoto, and Yor 2000),
all proved under standard Lean axioms.

## Main declarations

* Pure-analytic results:
  * `ProbabilityTheory.hasSum_coth_sub_inv`: Mittag-Leffler partial-fraction series
    `∑' n : ℕ, 2 * u / ((n + 1)² + u²) = π * coth(π u) - 1 / u` for `0 < u`.
  * `ProbabilityTheory.integrableOn_mul_exp_mul_coth_Ioi`,
    `ProbabilityTheory.coth_gaussian_integral_duality`: spectral `coth` Gaussian integral duality
    on `(0, ∞)`.
  * `ProbabilityTheory.abs_mulCoth_sub_three_term_le`,
    `ProbabilityTheory.coth_integral_three_term_asymptotic`: global `O(u⁶)` bound on
    `u coth u - (1 + u² / 3 - u⁴ / 45)` and uniform `O(t^(-7/2))` three-term expansion of the
    spectral `coth` integral.
* Probabilistic corollaries:
  * `ProbabilityTheory.IsBrownianReal.integral_inv_sqrt_expBrownianFunctional`,
    `ProbabilityTheory.IsBrownianReal.integral_inv_sqrt_expBrownianFunctional'`: Bougerol's
    identity `E[(A_t^(0))^(-1/2)] = 1 / √t`.
  * `ProbabilityTheory.IsBrownianReal.integral_inv_expBrownianFunctional_eq_coth_integral`:
    Donati-Martin–Matsumoto–Yor `coth` integral representation of `E[(A_t^(0))⁻¹]`.
  * `ProbabilityTheory.exists_inv_expBrownianFunctional_three_term_bound`,
    `ProbabilityTheory.IsBrownianReal.inv_expBrownianFunctional_three_term_asymptotic`,
    `ProbabilityTheory.IsBrownianReal.inv_expBrownianFunctional_three_term_isBigO`: three-term
    large-time asymptotic expansion of `E[(A_t^(0))⁻¹]` with uniform `O(t^(-7/2))` remainder.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Gaussian Half-Line Moments, Fourier-Sine Transform, and `coth` Integral Duality -/

section AnalyticDuality

private lemma integrableOn_and_integral_mul_exp_neg_sq_div_two_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * t))) (Ioi 0) volume ∧
      ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) = t := by
  have hb : 0 < 1 / (2 * t) := by positivity
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ ((1 : ℝ) - 1) * Real.exp (-(1 / (2 * t) * u))) zero_lt_two
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hb
  rw [Real.Gamma_one, mul_one, Real.rpow_one, one_div, one_div, inv_inv] at hgamma
  simp only [one_div] at hsub
  rw [hgamma] at hsub
  have hcongr : ∫ x in Ioi (0 : ℝ),
      ((2 : ℝ) * x ^ ((2 : ℝ) - 1)) • ((x ^ (2 : ℝ)) ^ ((1 : ℝ) - 1) *
        Real.exp (-((2 * t)⁻¹ * x ^ (2 : ℝ)))) =
      (2 : ℝ) * ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    simp only [smul_eq_mul]
    rw [sub_self, Real.rpow_zero, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      Real.rpow_two]
    ring_nf
  have hval : ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) = t := by linarith
  refine ⟨?_, hval⟩
  by_contra hni
  rw [integral_undef hni] at hval
  linarith

private lemma integrableOn_and_integral_even_pow_mul_exp_Ioi (m : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun k : ℝ ↦ k ^ (2 * m) * Real.exp (-b * k ^ 2)) (Ioi 0) volume ∧
      ∫ k in Ioi (0 : ℝ), k ^ (2 * m) * Real.exp (-b * k ^ 2) =
        (1 / 2 : ℝ) * Real.Gamma ((m : ℝ) + 1 / 2) * b ^ (-((m : ℝ) + 1 / 2)) := by
  let a : ℝ := (m : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ (a - 1) * Real.exp (-(b * u))) zero_lt_two
  have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hb
  rw [hgamma] at hsub
  have hrew : ∀ k ∈ Ioi (0 : ℝ),
      ((2 : ℝ) * k ^ ((2 : ℝ) - 1)) •
        ((k ^ (2 : ℝ)) ^ (a - 1) * Real.exp (-(b * k ^ (2 : ℝ)))) =
        2 * (k ^ (2 * m) * Real.exp (-b * k ^ 2)) := by
    intro k hk
    have hk0 : 0 < k := hk
    simp only [smul_eq_mul]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, ← Real.rpow_mul hk0.le, Real.rpow_two,
      ← neg_mul]
    have hexp : (2 : ℝ) * (a - 1) = (2 * m : ℕ) - 1 := by dsimp [a]; push_cast; ring
    have hpow : k * k ^ ((2 : ℝ) * (a - 1)) = k ^ (2 * m) := by
      nth_rw 1 [← Real.rpow_one k]
      rw [← Real.rpow_add hk0, hexp, add_sub_cancel, Real.rpow_natCast]
    calc
      2 * k * (k ^ (2 * (a - 1)) * Real.exp (-b * k ^ 2))
          = 2 * ((k * k ^ (2 * (a - 1))) * Real.exp (-b * k ^ 2)) := by ring
      _ = 2 * (k ^ (2 * m) * Real.exp (-b * k ^ 2)) := by rw [hpow]
  have heq := (setIntegral_congr_fun measurableSet_Ioi hrew).symm.trans hsub
  rw [integral_const_mul, one_div, Real.inv_rpow hb.le] at heq
  have hval : ∫ k in Ioi (0 : ℝ), k ^ (2 * m) * Real.exp (-b * k ^ 2) =
      (1 / 2 : ℝ) * Real.Gamma a * b ^ (-a) := by
    rw [Real.rpow_neg hb.le]; linarith
  refine ⟨?_, hval⟩
  by_contra hni
  rw [integral_undef hni] at hval
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (Real.Gamma_pos_of_pos ha))
    (Real.rpow_pos_of_pos hb (-a))]

private lemma integral_exp_neg_mul_sin_Ioi {a : ℝ} (ha : 0 < a) (k : ℝ) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-a * y) * Real.sin (k * y) = k / (a ^ 2 + k ^ 2) := by
  have hden : 0 < a ^ 2 + k ^ 2 := by positivity
  let F : ℝ → ℝ := fun y ↦
    Real.exp (-a * y) * (-a * Real.sin (k * y) - k * Real.cos (k * y)) / (a ^ 2 + k ^ 2)
  have hderiv : ∀ y : ℝ, HasDerivAt F (Real.exp (-a * y) * Real.sin (k * y)) y := by
    intro y
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x)) (-a * Real.exp (-a * y)) y := by
      refine (((hasDerivAt_id y).const_mul (-a)).exp).congr_deriv ?_; simp [id]; ring
    have hd_sin : HasDerivAt (fun x : ℝ ↦ Real.sin (k * x)) (k * Real.cos (k * y)) y := by
      refine (((hasDerivAt_id y).const_mul k).sin).congr_deriv ?_; simp [id]; ring
    have hd_cos : HasDerivAt (fun x : ℝ ↦ Real.cos (k * x)) (-k * Real.sin (k * y)) y := by
      refine (((hasDerivAt_id y).const_mul k).cos).congr_deriv ?_; simp [id]; ring
    refine ((hd_exp.mul ((hd_sin.const_mul (-a)).sub (hd_cos.const_mul k))).div_const
      (a ^ 2 + k ^ 2)).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp [hden.ne']; ring
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-a * y) * Real.sin (k * y))
      (Ioi 0) volume := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hF0 : F 0 = -k / (a ^ 2 + k ^ 2) := by simp [F]
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun y ↦ ?_)
      (show Tendsto (fun y : ℝ ↦ ((|a| + |k|) / (a ^ 2 + k ^ 2)) * Real.exp (-a * y))
          atTop (𝓝 0) by
        simpa using ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul
          ((|a| + |k|) / (a ^ 2 + k ^ 2))))
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden]
    have htrig : |-a * Real.sin (k * y) - k * Real.cos (k * y)| ≤ |a| + |k| := by
      calc
        |-a * Real.sin (k * y) - k * Real.cos (k * y)|
            ≤ |-a * Real.sin (k * y)| + |k * Real.cos (k * y)| := abs_sub _ _
        _ = |a| * |Real.sin (k * y)| + |k| * |Real.cos (k * y)| := by
            rw [abs_mul, abs_mul, abs_neg]
        _ ≤ |a| * 1 + |k| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
        _ = |a| + |k| := by ring
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htrig (Real.exp_pos _).le)
      hden.le).trans_eq (by ring)
  exact tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
    (by
      have heq : ∀ R : ℝ,
          ∫ y in (0 : ℝ)..R, Real.exp (-a * y) * Real.sin (k * y) = F R - F 0 := fun R ↦
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      simp_rw [id, heq, hF0]
      have hlim := hF_top.sub_const (-k / (a ^ 2 + k ^ 2))
      rwa [zero_sub, neg_div, neg_neg, ← neg_div] at hlim)

private lemma integral_cos_mul_exp_neg_mul_sq_Ioi {b : ℝ} (hb : 0 < b) (y : ℝ) :
    ∫ k in Ioi (0 : ℝ), Real.cos (y * k) * Real.exp (-b * k ^ 2) =
      (Real.sqrt (Real.pi / b) / 2) * Real.exp (-y ^ 2 / (4 * b)) := by
  have hbC : 0 < (b : ℂ).re := by simpa using hb
  have hfour := fourierIntegral_gaussian hbC (y : ℂ)
  have hint_c : Integrable (fun k : ℝ ↦
      Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) *
        Complex.exp (-(b : ℂ) * (k : ℂ) ^ 2)) := by
    refine (integrable_cexp_quadratic hbC (Complex.I * (y : ℂ)) 0).congr ?_
    exact Filter.Eventually.of_forall fun k ↦ by
      dsimp only
      rw [add_zero, ← Complex.exp_add]; congr 1; ring
  have hre_eq : (∫ k : ℝ, Complex.reCLM
      (Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) *
        Complex.exp (-(b : ℂ) * (k : ℂ) ^ 2))) =
      Complex.re (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(y : ℂ) ^ 2 / (4 * (b : ℂ)))) := by
    rw [Complex.reCLM.integral_comp_comm hint_c, Complex.reCLM_apply, hfour]
  have hlhs_re : ∀ k : ℝ,
      Complex.reCLM (Complex.exp (Complex.I * (y : ℂ) * (k : ℂ)) *
        Complex.exp (-(b : ℂ) * (k : ℂ) ^ 2)) =
        Real.cos (y * k) * Real.exp (-b * k ^ 2) := by
    intro k
    have h1 : Complex.I * (y : ℂ) * (k : ℂ) = ((y * k : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : -(b : ℂ) * (k : ℂ) ^ 2 = ((-b * k ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [Complex.reCLM_apply, h1, h2, Complex.exp_mul_I, ← Complex.ofReal_exp,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero, Complex.ofReal_im, mul_zero, sub_zero]
  have hrhs_re : Complex.re (((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(y : ℂ) ^ 2 / (4 * (b : ℂ)))) =
      Real.sqrt (Real.pi / b) * Real.exp (-y ^ 2 / (4 * b)) := by
    have hdiv_nn : 0 ≤ Real.pi / b := div_nonneg Real.pi_pos.le hb.le
    have hp : ((Real.pi : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / b) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, ← Complex.ofReal_div, Complex.ofReal_cpow hdiv_nn]; push_cast; rfl
    have he : Complex.exp (-(y : ℂ) ^ 2 / (4 * (b : ℂ))) =
        ((Real.exp (-y ^ 2 / (4 * b)) : ℝ) : ℂ) := by
      rw [show -(y : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-y ^ 2 / (4 * b) : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_exp]
    rw [hp, he, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hlhs_re] at hre_eq
  rw [hrhs_re] at hre_eq
  have hint_r : Integrable (fun k : ℝ ↦ Real.cos (y * k) * Real.exp (-b * k ^ 2)) := by
    simpa only [Function.comp_def, hlhs_re] using Complex.reCLM.integrable_comp hint_c
  have heven : ∫ k in Iic (0 : ℝ), Real.cos (y * k) * Real.exp (-b * k ^ 2) =
      ∫ k in Ioi (0 : ℝ), Real.cos (y * k) * Real.exp (-b * k ^ 2) := by
    have hcomp := integral_comp_neg_Ioi (0 : ℝ)
      (fun k : ℝ ↦ Real.cos (y * k) * Real.exp (-b * k ^ 2))
    rw [neg_zero] at hcomp
    rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by
      rw [mul_neg, Real.cos_neg, neg_sq]
  rw [← integral_add_compl measurableSet_Ioi hint_r, compl_Ioi, heven, ← two_mul] at hre_eq
  linarith

private lemma gaussian_sine_integral_identity {t : ℝ} (ht : 0 < t) (y : ℝ) :
    (1 / Real.pi) * ∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * t / 2) * Real.sin (k * y) =
      (y / Real.sqrt (2 * Real.pi * t ^ 3)) * Real.exp (-y ^ 2 / (2 * t)) := by
  let F : ℝ → ℝ := fun k ↦ -(1 / t) * Real.exp (-k ^ 2 * t / 2) * Real.sin (k * y) +
    (y / t) * ∫ x in (0 : ℝ)..k, Real.cos (y * x) * Real.exp (-(t / 2) * x ^ 2)
  have hcos_cont : Continuous
      (fun x : ℝ ↦ Real.cos (y * x) * Real.exp (-(t / 2) * x ^ 2)) := by
    fun_prop
  have hderiv : ∀ k : ℝ, HasDerivAt F (k * Real.exp (-k ^ 2 * t / 2) * Real.sin (k * y)) k := by
    intro k
    have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 * t / 2))
        (-k * t * Real.exp (-k ^ 2 * t / 2)) k := by
      have hq : HasDerivAt (fun x : ℝ ↦ -x ^ 2 * t / 2) (-k * t) k := by
        refine (((hasDerivAt_pow 2 k).neg.mul_const t).div_const 2).congr_deriv ?_
        push_cast; ring
      exact hq.exp.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.sin (x * y)) (y * Real.cos (k * y)) k := by
      refine (((hasDerivAt_id k).mul_const y).sin).congr_deriv ?_; simp [id]; ring
    have hd_prod := (hd1.const_mul (-(1 / t))).mul hd2
    have hd_int := (intervalIntegral.integral_hasDerivAt_right (hcos_cont.intervalIntegrable 0 k)
      (hcos_cont.stronglyMeasurableAtFilter _ _) hcos_cont.continuousAt).const_mul (y / t)
    refine (hd_prod.add hd_int).congr_deriv ?_
    rw [show -(t / 2) * k ^ 2 = -k ^ 2 * t / 2 by ring, mul_comm y k]
    field_simp [ht.ne']; ring
  have hint_sin : IntegrableOn (fun k : ℝ ↦ k * Real.exp (-k ^ 2 * t / 2) * Real.sin (k * y))
      (Ioi 0) volume := by
    have hmaj : IntegrableOn (fun k : ℝ ↦ (1 + k ^ 2) * Real.exp (-(t / 2) * k ^ 2))
        (Ioi 0) volume := by
      have h0 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 (half_pos ht)).1
      have h1 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 1 (half_pos ht)).1
      exact (h0.add h1).congr_fun (fun k _ ↦ by simp [add_mul]) measurableSet_Ioi
    refine hmaj.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 ≤ k := (show 0 < k from hk).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_pos (Real.exp_pos _),
      show -k ^ 2 * t / 2 = -(t / 2) * k ^ 2 by ring]
    have hk_le : k ≤ 1 + k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
    calc
      k * Real.exp (-(t / 2) * k ^ 2) * |Real.sin (k * y)|
          ≤ k * Real.exp (-(t / 2) * k ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
      _ ≤ (1 + k ^ 2) * Real.exp (-(t / 2) * k ^ 2) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right hk_le (Real.exp_pos _).le
  have hcos_int : IntegrableOn (fun x : ℝ ↦ Real.cos (y * x) * Real.exp (-(t / 2) * x ^ 2))
      (Ioi 0) volume := by
    refine (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 (half_pos ht)).1.mono'
      hcos_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    simpa using mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (Real.exp_pos _).le
  have hF0 : F 0 = 0 := by simp [F]
  have hbd_top : Tendsto (fun R : ℝ ↦ -(1 / t) * Real.exp (-R ^ 2 * t / 2) * Real.sin (R * y))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun R ↦ ?_)
      (show Tendsto (fun R : ℝ ↦ (1 / t) * Real.exp (-(t / 2) * R ^ 2)) atTop (𝓝 0) by
        have hsq_top : Tendsto (fun R : ℝ ↦ R ^ 2) atTop atTop := by
          simpa [sq] using tendsto_id.atTop_mul_atTop₀ tendsto_id
        simpa using ((Real.tendsto_exp_atBot.comp
          (hsq_top.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos ht)))).const_mul (1 / t)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr ht),
      abs_of_pos (Real.exp_pos _), show -R ^ 2 * t / 2 = -(t / 2) * R ^ 2 by ring]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hint_top := (intervalIntegral_tendsto_integral_Ioi 0 hcos_int tendsto_id).const_mul (y / t)
  rw [integral_cos_mul_exp_neg_mul_sq_Ioi (half_pos ht) y] at hint_top
  have hF_lim : Tendsto (fun R : ℝ ↦ F R - F 0) atTop
      (𝓝 (0 + (y / t) * ((Real.sqrt (Real.pi / (t / 2)) / 2) *
        Real.exp (-y ^ 2 / (4 * (t / 2)))))) := by
    simpa [F, hF0] using hbd_top.add hint_top
  have hval := tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 hint_sin tendsto_id)
    (hF_lim.congr fun R ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun k _ ↦ hderiv k)
      (Continuous.intervalIntegrable (by fun_prop) _ _)).symm)
  rw [hval, zero_add]
  have h4 : 4 * (t / 2) = 2 * t := by ring
  have hpi_div : Real.pi / (t / 2) = 2 * Real.pi / t := by field_simp [ht.ne']
  have hsqrt_t3 : Real.sqrt (2 * Real.pi * t ^ 3) =
      Real.sqrt (2 * Real.pi) * t * Real.sqrt t := by
    rw [show 2 * Real.pi * t ^ 3 = (2 * Real.pi) * (t ^ 2 * t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    ring
  rw [h4, hpi_div, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi) t, hsqrt_t3]
  have hrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hr2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hr2pi_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  field_simp [ht.ne', hrt_ne, hr2pi_ne, Real.pi_pos.ne']
  rw [mul_comm Real.pi 2, hr2pi_sq]; ring

/-- **Mittag-Leffler partial-fraction series for `Real.coth`**: for every `u > 0`,
`∑' n : ℕ, 2 * u / ((n + 1)² + u²) = π * coth(π u) - 1 / u`. -/
theorem hasSum_coth_sub_inv {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ ↦ 2 * u / (((n : ℝ) + 1) ^ 2 + u ^ 2))
      (Real.pi * Real.coth (Real.pi * u) - 1 / u) := by
  let z : ℂ := (u : ℂ) * Complex.I
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have him := congrArg Complex.im hn
    simp [z] at him; linarith
  have hsum_c := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at hsum_c
  have him_sum := Complex.imCLM.hasSum hsum_c
  have hterm (n : ℕ) :
      Complex.imCLM (cotTerm z n) = -(2 * u / (((n : ℝ) + 1) ^ 2 + u ^ 2)) := by
    let m : ℝ := (n : ℝ) + 1
    have hm_pos : 0 < m ^ 2 + u ^ 2 := by positivity
    have h1 : (u : ℂ) * Complex.I - ((n : ℂ) + 1) ≠ 0 := by
      intro h; have hi := congrArg Complex.im (sub_eq_zero.mp h); simp at hi; linarith
    have h2 : (u : ℂ) * Complex.I + ((n : ℂ) + 1) ≠ 0 := by
      intro h
      have hi := congrArg Complex.im (add_eq_zero_iff_eq_neg.mp h); simp at hi; linarith
    have hval : cotTerm z n = (-((2 * u / (m ^ 2 + u ^ 2) : ℝ) : ℂ)) * Complex.I := by
      dsimp only [cotTerm, z, m]
      have hdenC : (((((n : ℝ) + 1) ^ 2 + u ^ 2 : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hm_pos.ne'
      push_cast at hdenC ⊢
      field_simp [h1, h2, hdenC]
      ring_nf
      rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    rw [Complex.imCLM_apply, hval, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero,
      add_zero]
  have hrhs_im :
      Complex.imCLM ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z) =
        -(Real.pi * Real.coth (Real.pi * u) - 1 / u) := by
    have hpiu : 0 < Real.pi * u := mul_pos Real.pi_pos hu
    have hsinhC_ne : (Real.sinh (Real.pi * u) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hpiu).ne'
    have huC_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hcot : Complex.cot ((Real.pi : ℂ) * z) =
        -((Real.coth (Real.pi * u) : ℂ) * Complex.I) := by
      have harg : (Real.pi : ℂ) * z = ((Real.pi * u : ℝ) : ℂ) * Complex.I := by
        dsimp [z]; push_cast; ring
      rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
        ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.coth_def,
        Complex.ofReal_div]
      field_simp [hsinhC_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have hinv_z : (1 : ℂ) / z = -(((1 / u : ℝ) : ℂ) * Complex.I) := by
      dsimp [z]; push_cast; field_simp [huC_ne, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
    have htot : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * z) - 1 / z =
        (-((Real.pi * Real.coth (Real.pi * u) - 1 / u : ℝ) : ℂ)) * Complex.I := by
      rw [hcot, hinv_z]; push_cast; ring
    rw [Complex.imCLM_apply, htot, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_re, mul_zero,
      add_zero]
  simp_rw [hterm] at him_sum
  rw [hrhs_im] at him_sum
  simpa [Pi.neg_def] using him_sum.neg

private lemma hasSum_coth_sub_one {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℕ ↦ 2 * Real.exp (-2 * ((n : ℝ) + 1) * y)) (Real.coth y - 1) := by
  let r : ℝ := Real.exp (-2 * y)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 * r)
  have hterm : (fun n : ℕ ↦ (2 * r) * r ^ n) =
      fun n : ℕ ↦ 2 * Real.exp (-2 * ((n : ℝ) + 1) * y) := by
    ext n; dsimp [r]
    rw [← Real.rpow_natCast, ← Real.exp_mul, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hval : (2 * r) * (1 - r)⁻¹ = Real.coth y - 1 := by
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hpos : Real.exp y - Real.exp (-y) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono (by linarith : -y < y)).ne'
    have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
    have hre : r * Real.exp y = Real.exp (-y) := by
      dsimp [r]; rw [← Real.exp_add]; congr 1; ring
    field_simp [hpos, h1r]
    linear_combination 2 * hre
  rwa [hterm, hval] at hgeom

private lemma single_mode_fubini_identity {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    (4 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * Real.exp (-a * y) =
      (4 / Real.pi) * ∫ k in Ioi (0 : ℝ),
        k * Real.exp (-k ^ 2 * t / 2) * (k / (a ^ 2 + k ^ 2)) := by
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let fk : ℝ → ℝ := fun k ↦ (4 / Real.pi) * k * Real.exp (-k ^ 2 * t / 2)
  let fy : ℝ → ℝ := fun y ↦ Real.exp (-a * y)
  have hfk_int : Integrable fk μI := by
    have hmaj : IntegrableOn (fun k : ℝ ↦ (4 / Real.pi) * ((1 + k ^ 2) *
        Real.exp (-(t / 2) * k ^ 2))) (Ioi 0) volume := by
      have h0 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 (half_pos ht)).1
      have h1 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 1 (half_pos ht)).1
      exact IntegrableOn.congr_fun ((h0.add h1).const_mul (4 / Real.pi))
        (fun k _ ↦ by simp [add_mul]) measurableSet_Ioi
    refine hmaj.mono' (Continuous.aestronglyMeasurable (by dsimp [fk]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 ≤ k := (show 0 < k from hk).le
    dsimp only [fk]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / Real.pi),
      abs_of_nonneg hk0, abs_of_pos (Real.exp_pos _),
      show -k ^ 2 * t / 2 = -(t / 2) * k ^ 2 by ring]
    have hk_le : k ≤ 1 + k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
    exact mul_assoc (4 / Real.pi) k _ ▸ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hk_le (Real.exp_pos _).le) (by positivity)
  have hfy_int : Integrable fy μI := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
  let H : ℝ → ℝ → ℝ := fun k y ↦ fk k * (fy y * Real.sin (k * y))
  have hH_int : Integrable (Function.uncurry H) (μI.prod μI) := by
    refine (hfk_int.norm.mul_prod hfy_int).mono'
      (Continuous.aestronglyMeasurable (by dsimp [Function.uncurry, H, fk, fy]; fun_prop))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, H, fy]
    rw [norm_mul, Real.norm_eq_abs (Real.exp (-a * p.2) * Real.sin (p.1 * p.2)), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) (norm_nonneg _)
  have hswap := integral_integral_swap hH_int
  have hlhs_swap : (∫ y, (∫ k, H k y ∂μI) ∂μI) =
      (4 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * Real.exp (-a * y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hinner : ∫ k, H k y ∂μI =
        4 * Real.exp (-a * y) *
          ((1 / Real.pi) *
            ∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * t / 2) * Real.sin (k * y)) := by
      dsimp only [H, fk, fy, μI]
      have hpull : (fun k : ℝ ↦ (4 / Real.pi) * k * Real.exp (-k ^ 2 * t / 2) *
          (Real.exp (-a * y) * Real.sin (k * y))) =
          fun k : ℝ ↦ (4 * Real.exp (-a * y) * (1 / Real.pi)) *
            (k * Real.exp (-k ^ 2 * t / 2) * Real.sin (k * y)) := funext fun _ ↦ by ring
      rw [hpull, integral_const_mul]; ring
    rw [hinner, gaussian_sine_integral_identity ht y]; ring
  have hrhs_swap : (∫ k, (∫ y, H k y ∂μI) ∂μI) =
      (4 / Real.pi) * ∫ k in Ioi (0 : ℝ),
        k * Real.exp (-k ^ 2 * t / 2) * (k / (a ^ 2 + k ^ 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
    dsimp only [H, fk, fy, μI]
    rw [integral_const_mul, integral_exp_neg_mul_sin_Ioi ha k]; ring
  linarith

private lemma mul_coth_le_one_add {u : ℝ} (hu : 0 < u) :
    u * Real.coth u ≤ 1 + u := by
  have hcoth_sub : Real.coth u - 1 = 2 / (Real.exp (2 * u) - 1) := by
    let s : ℝ := Real.exp (2 * u)
    change Real.coth u - 1 = 2 / (s - 1)
    rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
    have hpos1 : Real.exp u - Real.exp (-u) ≠ 0 :=
      sub_ne_zero.mpr (Real.exp_strictMono (by linarith : -u < u)).ne'
    have hpos2 : s - 1 ≠ 0 :=
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (by linarith)).ne'
    have he : Real.exp (-u) * s = Real.exp u := by
      dsimp [s]; rw [← Real.exp_add]; congr 1; ring
    field_simp [hpos1, hpos2]
    linear_combination 2 * he
  have hexp_ge : 1 + 2 * u ≤ Real.exp (2 * u) := by
    simpa [add_comm] using Real.add_one_le_exp (2 * u)
  have hcoth_bd : Real.coth u ≤ 1 + 1 / u := by
    have hle : 2 / (Real.exp (2 * u) - 1) ≤ 1 / u := by
      rw [div_le_div_iff₀ (by linarith : 0 < Real.exp (2 * u) - 1) hu]; linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcoth_bd hu.le
  nlinarith [show u * (1 + 1 / u) = u + 1 by field_simp [hu.ne']]

private lemma integrableOn_mul_exp_mul_coth_scale_Ioi {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun k : ℝ ↦ k * Real.exp (-b * k ^ 2) * Real.coth (c * k))
      (Ioi 0) volume := by
  have hmaj : IntegrableOn (fun k : ℝ ↦ (1 / c + (1 + k ^ 2)) * Real.exp (-b * k ^ 2))
      (Ioi 0) volume := by
    have h0 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 hb).1
    have h1 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 1 hb).1
    exact IntegrableOn.congr_fun ((h0.const_mul (1 / c + 1)).add h1)
      (fun k _ ↦ by simp [ mul_zero, pow_zero, one_mul]; ring) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ ↦ k * Real.exp (-b * k ^ 2) * Real.coth (c * k))
      (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro k hk
    have hk_pos : 0 < k := hk
    have harg_ne : c * k ≠ 0 := mul_ne_zero hc.ne' hk_pos.ne'
    exact (((continuousAt_id.mul
      (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (continuousAt_id.pow 2)))).mul
      ((Real.continuousAt_coth harg_ne).comp
        (continuousAt_const.mul continuousAt_id)))).continuousWithinAt
  refine hmaj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk_pos : 0 < k := hk
  have hck_pos : 0 < c * k := mul_pos hc hk_pos
  have hcoth_pos : 0 < Real.coth (c * k) := Real.coth_pos_of_pos hck_pos
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (mul_pos hk_pos (Real.exp_pos _)) hcoth_pos)]
  have hkcoth := mul_coth_le_one_add hck_pos
  have hk_eq : k * Real.coth (c * k) = (1 / c) * ((c * k) * Real.coth (c * k)) := by
    field_simp [hc.ne']
  have hbd : k * Real.coth (c * k) ≤ 1 / c + (1 + k ^ 2) := by
    rw [hk_eq]
    have h1 : (1 / c) * (1 + c * k) = 1 / c + k := by field_simp [hc.ne']
    have hk_le : k ≤ 1 + k ^ 2 := by nlinarith [sq_nonneg (k - 1)]
    have := mul_le_mul_of_nonneg_left hkcoth (by positivity : 0 ≤ 1 / c)
    linarith
  calc
    k * Real.exp (-b * k ^ 2) * Real.coth (c * k)
        = (k * Real.coth (c * k)) * Real.exp (-b * k ^ 2) := by ring
    _ ≤ (1 / c + (1 + k ^ 2)) * Real.exp (-b * k ^ 2) :=
          mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le

/-- **Integrability of the spectral `coth` Gaussian integrand** on `(0, ∞)` for every `t > 0`. -/
theorem integrableOn_mul_exp_mul_coth_Ioi {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun k : ℝ ↦ k * Real.exp (-k ^ 2 * t / 2) * Real.coth (Real.pi / 2 * k))
      (Ioi 0) volume := by
  refine (integrableOn_mul_exp_mul_coth_scale_Ioi (half_pos ht)
    (div_pos Real.pi_pos zero_lt_two)).congr_fun (fun k _ ↦ ?_) measurableSet_Ioi
  rw [show -k ^ 2 * t / 2 = -(t / 2) * k ^ 2 by ring]

/-- **Pure-analytic `coth` Gaussian integral duality**: for every `t > 0`,
`(2 / √(2 π t³)) * ∫_{y > 0} y * exp(-y² / (2 t)) * coth y dy =
∫_{k > 0} k * exp(-k² t / 2) * coth(π k / 2) dk`. -/
theorem coth_gaussian_integral_duality {t : ℝ} (ht : 0 < t) :
    (2 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * Real.coth y =
      ∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * t / 2) * Real.coth (Real.pi / 2 * k) := by
  let μI : Measure ℝ := volume.restrict (Ioi 0)
  let G (n : ℕ) (y : ℝ) : ℝ :=
    (4 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t)) *
      Real.exp (-2 * ((n : ℝ) + 1) * y)
  have hG_int_and_bd (n : ℕ) :
      Integrable (G n) μI ∧
        ∫ y, ‖G n y‖ ∂μI ≤
          (1 / Real.sqrt (2 * Real.pi * t ^ 3)) * (1 / ((n : ℝ) + 1) ^ 2) := by
    let a : ℝ := 2 * ((n : ℝ) + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    have hgamma := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos ha
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_two, mul_one, Real.rpow_two, one_div]
      at hgamma
    have hmaj_int : IntegrableOn (fun y : ℝ ↦
        (4 / Real.sqrt (2 * Real.pi * t ^ 3)) * (y * Real.exp (-a * y))) (Ioi 0) volume := by
      have hi : IntegrableOn (fun y : ℝ ↦ y ^ ((2 : ℝ) - 1) * Real.exp (-(a * y)))
          (Ioi 0) volume := by
        by_contra hni
        have hu := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) two_pos ha
        rw [integral_undef hni] at hu
        linarith [show (0 : ℝ) < (1 / a) ^ (2 : ℝ) * Real.Gamma 2 by positivity]
      exact (hi.congr_fun (fun y _ ↦ by
          rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul])
        measurableSet_Ioi).const_mul _
    have hpt : ∀ᵐ y ∂μI, ‖G n y‖ ≤
        (4 / Real.sqrt (2 * Real.pi * t ^ 3)) * (y * Real.exp (-a * y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy0 : 0 < y := hy
      dsimp only [G, a]
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp1 : Real.exp (-y ^ 2 / (2 * t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y))
          (by positivity))
      calc
        4 / Real.sqrt (2 * Real.pi * t ^ 3) * y * Real.exp (-y ^ 2 / (2 * t)) *
            Real.exp (-2 * ((n : ℝ) + 1) * y)
            ≤ 4 / Real.sqrt (2 * Real.pi * t ^ 3) * y * 1 *
                Real.exp (-2 * ((n : ℝ) + 1) * y) := by gcongr
        _ = (4 / Real.sqrt (2 * Real.pi * t ^ 3)) *
              (y * Real.exp (-(2 * ((n : ℝ) + 1)) * y)) := by
              ring
    have hGi : Integrable (G n) μI :=
      hmaj_int.mono' (Continuous.aestronglyMeasurable (by dsimp [G]; fun_prop)) hpt
    refine ⟨hGi, (integral_mono_ae hGi.norm hmaj_int hpt).trans_eq ?_⟩
    dsimp only [μI]
    rw [integral_const_mul]
    have hint_eq : ∫ y in Ioi (0 : ℝ), y * Real.exp (-a * y) = a⁻¹ ^ 2 := by
      rw [← hgamma]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by rw [Real.rpow_one]; ring_nf
    rw [hint_eq]; dsimp [a]; field_simp; ring
  have hG_summable : Summable (fun n : ℕ ↦ ∫ y, ‖G n y‖ ∂μI) := by
    have hzeta : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      exact_mod_cast (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hG_int_and_bd n).2) (hzeta.mul_left _)
  have hsum_G := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun n ↦ (hG_int_and_bd n).1) hG_summable
  let K_fn (n : ℕ) (k : ℝ) : ℝ :=
    (4 / Real.pi) * k * Real.exp (-k ^ 2 * t / 2) * (k / (4 * ((n : ℝ) + 1) ^ 2 + k ^ 2))
  have hK_int_and_bd (n : ℕ) :
      Integrable (K_fn n) μI ∧
        ∫ k, ‖K_fn n k‖ ∂μI ≤
          ((1 / Real.pi) * ∫ k in Ioi (0 : ℝ), k ^ 2 * Real.exp (-(t / 2) * k ^ 2)) *
            (1 / ((n : ℝ) + 1) ^ 2) := by
    have hk2 := (integrableOn_and_integral_even_pow_mul_exp_Ioi 1 (half_pos ht)).1
    have hmaj : IntegrableOn (fun k : ℝ ↦
        ((1 / Real.pi) * (1 / ((n : ℝ) + 1) ^ 2)) * (k ^ 2 * Real.exp (-(t / 2) * k ^ 2)))
        (Ioi 0) volume :=
      IntegrableOn.congr_fun (hk2.const_mul ((1 / Real.pi) * (1 / ((n : ℝ) + 1) ^ 2)))
        (fun k _ ↦ by simp) measurableSet_Ioi
    have hpt : ∀ᵐ k ∂μI, ‖K_fn n k‖ ≤
        ((1 / Real.pi) * (1 / ((n : ℝ) + 1) ^ 2)) * (k ^ 2 * Real.exp (-(t / 2) * k ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hk0 : 0 < k := hk
      dsimp only [K_fn]
      rw [Real.norm_of_nonneg (by positivity), show -k ^ 2 * t / 2 = -(t / 2) * k ^ 2 by ring]
      have hden : k / (4 * ((n : ℝ) + 1) ^ 2 + k ^ 2) ≤ k / (4 * ((n : ℝ) + 1) ^ 2) :=
        div_le_div_of_nonneg_left hk0.le (by positivity) (by linarith [sq_nonneg k])
      calc
        4 / Real.pi * k * Real.exp (-(t / 2) * k ^ 2) * (k / (4 * ((n : ℝ) + 1) ^ 2 + k ^ 2))
            ≤ 4 / Real.pi * k * Real.exp (-(t / 2) * k ^ 2) *
                (k / (4 * ((n : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left hden (by positivity)
        _ = ((1 / Real.pi) * (1 / ((n : ℝ) + 1) ^ 2)) *
              (k ^ 2 * Real.exp (-(t / 2) * k ^ 2)) := by
              field_simp [Real.pi_pos.ne']
    have hKi : Integrable (K_fn n) μI :=
      hmaj.mono' (Continuous.aestronglyMeasurable (by
        refine Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
          fun _ ↦ by positivity))) hpt
    refine ⟨hKi, (integral_mono_ae hKi.norm hmaj hpt).trans_eq ?_⟩
    dsimp [μI]; rw [integral_const_mul]; ring
  have hK_summable : Summable (fun n : ℕ ↦ ∫ k, ‖K_fn n k‖ ∂μI) := by
    have hzeta : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      exact_mod_cast (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
    exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (hK_int_and_bd n).2) (hzeta.mul_left _)
  have hsum_K := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun n ↦ (hK_int_and_bd n).1) hK_summable
  have hGK_eq : ∀ n : ℕ, ∫ y, G n y ∂μI = ∫ k, K_fn n k ∂μI := by
    intro n
    have hmode := single_mode_fubini_identity ht (by positivity : 0 < 2 * ((n : ℝ) + 1))
    have hl : (4 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∫ y in Ioi (0 : ℝ),
          y * Real.exp (-y ^ 2 / (2 * t)) * Real.exp (-(2 * ((n : ℝ) + 1)) * y) =
        ∫ y, G n y ∂μI := by
      dsimp only [G, μI]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
    have hr : (4 / Real.pi) * ∫ k in Ioi (0 : ℝ),
        k * Real.exp (-k ^ 2 * t / 2) * (k / ((2 * ((n : ℝ) + 1)) ^ 2 + k ^ 2)) =
        ∫ k, K_fn n k ∂μI := by
      dsimp only [K_fn, μI]; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ by ring
    linarith
  have htsum_eq : ∫ y, (∑' n : ℕ, G n y) ∂μI = ∫ k, (∑' n : ℕ, K_fn n k) ∂μI := by
    rw [← hsum_G.tsum_eq, ← hsum_K.tsum_eq]
    exact tsum_congr hGK_eq
  have hray := integrableOn_and_integral_mul_exp_neg_sq_div_two_Ioi ht
  have hlhs_int_1 : Integrable (fun y : ℝ ↦
      (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * (y * Real.exp (-y ^ 2 / (2 * t)))) μI :=
    hray.1.const_mul _
  have hlhs_int_2 : Integrable (fun y : ℝ ↦
      (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t)) * Real.coth y)
      μI := by
    have hmeas : AEStronglyMeasurable (fun y : ℝ ↦
        (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t)) * Real.coth y)
        μI := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro y hy
      have hy0 : 0 < y := hy
      exact (((continuousAt_const.mul continuousAt_id).mul
        (Real.continuous_exp.continuousAt.comp
          (((continuousAt_id.pow 2).neg).div_const (2 * t)))).mul
        (Real.continuousAt_coth hy0.ne')).continuousWithinAt
    have hmaj : Integrable (fun y : ℝ ↦
        (2 / Real.sqrt (2 * Real.pi * t ^ 3)) *
          ((1 + y) * Real.exp (-y ^ 2 / (2 * t)))) μI := by
      have hexp0 : IntegrableOn (fun y : ℝ ↦ Real.exp (-(1 / (2 * t)) * y ^ 2))
          (Ioi 0) volume :=
        IntegrableOn.congr_fun
          (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 (by positivity : 0 < 1 / (2 * t))).1
          (fun y _ ↦ by simp) measurableSet_Ioi
      have hsum := hexp0.add hray.1
      exact IntegrableOn.congr_fun (hsum.const_mul (2 / Real.sqrt (2 * Real.pi * t ^ 3)))
        (fun y _ ↦ by
          dsimp only [Pi.add_apply]
          rw [show -y ^ 2 / (2 * t) = -(1 / (2 * t)) * y ^ 2 by ring]; ring)
        measurableSet_Ioi
    refine hmaj.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    have hcoth_pos : 0 < Real.coth y := Real.coth_pos_of_pos hy0
    rw [Real.norm_of_nonneg (by positivity)]
    have h1y := mul_coth_le_one_add hy0
    calc
      (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t)) * Real.coth y
          = (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * ((y * Real.coth y) *
              Real.exp (-y ^ 2 / (2 * t))) := by ring
      _ ≤ (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * ((1 + y) * Real.exp (-y ^ 2 / (2 * t))) := by
            gcongr
  have hcongr_G : (fun y : ℝ ↦ ∑' n : ℕ, G n y) =ᵐ[μI] fun y : ℝ ↦
      (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t)) * Real.coth y -
        (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * (y * Real.exp (-y ^ 2 / (2 * t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hs := (hasSum_coth_sub_one hy).mul_left
      ((2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t)))
    have heq : (fun n : ℕ ↦
        ((2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y * Real.exp (-y ^ 2 / (2 * t))) *
          (2 * Real.exp (-2 * ((n : ℝ) + 1) * y))) = fun n : ℕ ↦ G n y :=
      funext fun _ ↦ by dsimp [G]; ring
    rw [← heq, hs.tsum_eq]; ring
  have hk0_int := (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 (half_pos ht)).1
  have hk0_val := (integrableOn_and_integral_even_pow_mul_exp_Ioi 0 (half_pos ht)).2
  have hrhs_int_1 : Integrable (fun k : ℝ ↦ (2 / Real.pi) * Real.exp (-k ^ 2 * t / 2)) μI :=
    IntegrableOn.congr_fun (hk0_int.const_mul (2 / Real.pi))
      (fun k _ ↦ by
        simp only [mul_zero, pow_zero, one_mul]
        rw [show -k ^ 2 * t / 2 = -(t / 2) * k ^ 2 by ring]) measurableSet_Ioi
  have hrhs_int_2 : Integrable
      (fun k : ℝ ↦ k * Real.exp (-k ^ 2 * t / 2) * Real.coth (Real.pi / 2 * k)) μI :=
    integrableOn_mul_exp_mul_coth_Ioi ht
  have hcongr_K : (fun k : ℝ ↦ ∑' n : ℕ, K_fn n k) =ᵐ[μI] fun k : ℝ ↦
      k * Real.exp (-k ^ 2 * t / 2) * Real.coth (Real.pi / 2 * k) -
        (2 / Real.pi) * Real.exp (-k ^ 2 * t / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 < k := hk
    have hs := (hasSum_coth_sub_inv (half_pos hk0)).mul_left
      ((1 / Real.pi) * k * Real.exp (-k ^ 2 * t / 2))
    have heq : (fun n : ℕ ↦
        ((1 / Real.pi) * k * Real.exp (-k ^ 2 * t / 2)) *
          (2 * (k / 2) / (((n : ℝ) + 1) ^ 2 + (k / 2) ^ 2))) = fun n : ℕ ↦ K_fn n k := by
      ext n; dsimp [K_fn]; field_simp [Real.pi_pos.ne']; ring
    rw [← heq, hs.tsum_eq, show Real.pi * (k / 2) = Real.pi / 2 * k by ring]
    field_simp [Real.pi_pos.ne', hk0.ne']
  rw [integral_congr_ae hcongr_G, integral_congr_ae hcongr_K,
    integral_sub hlhs_int_2 hlhs_int_1, integral_sub hrhs_int_2 hrhs_int_1] at htsum_eq
  have hlhs_sub_val : ∫ y, (2 / Real.sqrt (2 * Real.pi * t ^ 3)) *
      (y * Real.exp (-y ^ 2 / (2 * t))) ∂μI = Real.sqrt (2 / (Real.pi * t)) := by
    dsimp only [μI]
    rw [integral_const_mul, hray.2]
    have h1 : Real.sqrt (2 * Real.pi * t ^ 3) = t * Real.sqrt (2 * Real.pi * t) := by
      have hsq1 : (Real.sqrt (2 * Real.pi * t ^ 3)) ^ 2 = 2 * Real.pi * t ^ 3 :=
        Real.sq_sqrt (by positivity)
      have hsq2 : (t * Real.sqrt (2 * Real.pi * t)) ^ 2 = 2 * Real.pi * t ^ 3 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      exact (sq_eq_sq₀ (by positivity) (by positivity)).mp (hsq1.trans hsq2.symm)
    have h2 : Real.sqrt (2 / (Real.pi * t)) * Real.sqrt (2 * Real.pi * t) = 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have heq : (2 / (Real.pi * t)) * (2 * Real.pi * t) = (2 : ℝ) ^ 2 := by
        field_simp [Real.pi_pos.ne', ht.ne']
      rw [heq, Real.sqrt_sq zero_le_two]
    have hrt_ne : Real.sqrt (2 * Real.pi * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h3 : (2 / (t * Real.sqrt (2 * Real.pi * t))) * t = 2 / Real.sqrt (2 * Real.pi * t) := by
      rw [div_mul_eq_mul_div, mul_comm 2 t, mul_div_mul_left _ _ ht.ne']
    rw [h1, h3]
    nth_rw 1 [← h2]
    exact mul_div_cancel_right₀ _ hrt_ne
  have hrhs_sub_val : ∫ k, (2 / Real.pi) * Real.exp (-k ^ 2 * t / 2) ∂μI =
      Real.sqrt (2 / (Real.pi * t)) := by
    dsimp only [μI]
    have hrew : (∫ k in Ioi (0 : ℝ), (2 / Real.pi) * Real.exp (-k ^ 2 * t / 2)) =
        (2 / Real.pi) * ∫ k in Ioi (0 : ℝ), k ^ (2 * 0) * Real.exp (-(t / 2) * k ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun k _ ↦ ?_
      rw [mul_zero, pow_zero, one_mul, show -(t / 2) * k ^ 2 = -k ^ 2 * t / 2 by ring]
    rw [hrew, hk0_val]
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    have hhalf_pow : (t / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 / t) := by
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow, ← Real.inv_rpow (by positivity),
        inv_div]
    rw [hhalf_pow, Real.sqrt_div zero_le_two t, Real.sqrt_div zero_le_two (Real.pi * t),
      Real.sqrt_mul Real.pi_pos.le t]
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hs_pi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs_t : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [Real.pi_pos.ne', hs_pi, hs_t]
    nlinarith [hpi_sq]
  have hlhs_pull : ∫ y, (2 / Real.sqrt (2 * Real.pi * t ^ 3)) * y *
      Real.exp (-y ^ 2 / (2 * t)) * Real.coth y ∂μI =
      (2 / Real.sqrt (2 * Real.pi * t ^ 3)) *
        ∫ y in Ioi (0 : ℝ), y * Real.exp (-y ^ 2 / (2 * t)) * Real.coth y := by
    dsimp only [μI]
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ by ring
  rw [hlhs_sub_val, hrhs_sub_val, hlhs_pull] at htsum_eq
  dsimp only [μI] at htsum_eq
  linarith

end AnalyticDuality

/-! ### 2. Global Taylor Remainders for `u coth u` and Spectral Asymptotic Bounds -/

section CothAsymptotics

private lemma mulCoth_pi_sub_three_term_eq_tsum {u : ℝ} (hu : 0 < u) :
    Real.mulCoth (Real.pi * u) - (1 + (Real.pi * u) ^ 2 / 3 - (Real.pi * u) ^ 4 / 45) =
      2 * u ^ 6 * ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + u ^ 2)) := by
  have hz2 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hz4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
    exact_mod_cast (summable_nat_add_iff 1).mpr hasSum_zeta_four.summable
  have hsum2 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 = Real.pi ^ 2 / 6 := by
    have h0 := hasSum_zeta_two.tsum_eq
    rw [← (hasSum_zeta_two.summable).sum_add_tsum_nat_add 1] at h0
    simpa [Nat.cast_add, Nat.cast_one] using h0
  have hsum4 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4 = Real.pi ^ 4 / 90 := by
    have h0 := hasSum_zeta_four.tsum_eq
    rw [← (hasSum_zeta_four.summable).sum_add_tsum_nat_add 1] at h0
    simpa [Nat.cast_add, Nat.cast_one] using h0
  have hs_tail :
      Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + u ^ 2))) := by
    refine hz4.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hm_pos : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact one_div_le_one_div_of_le hm_pos
      (le_mul_of_one_le_right hm_pos.le (by nlinarith [sq_nonneg u]))
  have hcoth := hasSum_coth_sub_inv hu
  have hml : HasSum (fun n : ℕ ↦ 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2))
      (Real.mulCoth (Real.pi * u) - 1) := by
    have hs := hcoth.mul_left u
    have hterm : (fun n : ℕ ↦ u * (2 * u / (((n : ℝ) + 1) ^ 2 + u ^ 2))) =
        fun n : ℕ ↦ 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) := funext fun _ ↦ by ring
    have hval : u * (Real.pi * Real.coth (Real.pi * u) - 1 / u) =
        Real.mulCoth (Real.pi * u) - 1 := by
      rw [Real.mulCoth_of_ne_zero (mul_pos Real.pi_pos hu).ne']
      field_simp [hu.ne']
    rwa [hterm, hval] at hs
  have hid (n : ℕ) :
      2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) -
          (2 * u ^ 2 / ((n : ℝ) + 1) ^ 2 - 2 * u ^ 4 / ((n : ℝ) + 1) ^ 4) =
        2 * u ^ 6 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + u ^ 2)) := by
    have hm1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((n : ℝ) + 1) ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [hm1, hden]; ring
  have h1 := hml
  have h2 := (hz2.hasSum.mul_left (2 * u ^ 2)).sub (hz4.hasSum.mul_left (2 * u ^ 4))
  have hsub := h1.sub h2
  rw [hsum2, hsum4] at hsub
  have h3 := hs_tail.hasSum.mul_left (2 * u ^ 6)
  have hsum_eq : (fun n : ℕ ↦ 2 * u ^ 2 / (((n : ℝ) + 1) ^ 2 + u ^ 2) -
      (2 * u ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) - 2 * u ^ 4 * (1 / ((n : ℝ) + 1) ^ 4))) =
      fun n : ℕ ↦ (2 * u ^ 6) *
        (1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + u ^ 2))) := by
    ext n; have := hid n; linarith [show 2 * u ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) =
      2 * u ^ 2 / ((n : ℝ) + 1) ^ 2 by ring,
      show 2 * u ^ 4 * (1 / ((n : ℝ) + 1) ^ 4) = 2 * u ^ 4 / ((n : ℝ) + 1) ^ 4 by ring,
      show (2 * u ^ 6) * (1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + u ^ 2))) =
        2 * u ^ 6 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + u ^ 2)) by ring]
  have htot := hsub.unique (hsum_eq ▸ h3)
  linear_combination htot

/-- **Global `O(u⁶)` bound on the three-term Taylor remainder of `u * coth u`**: for all `u : ℝ`,
`|Real.mulCoth u - (1 + u² / 3 - u⁴ / 45)| ≤ u⁶ / 45`. -/
theorem abs_mulCoth_sub_three_term_le (u : ℝ) :
    |Real.mulCoth u - (1 + u ^ 2 / 3 - u ^ 4 / 45)| ≤ u ^ 6 / 45 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    have hp4 : (-u) ^ 4 = u ^ 4 := by ring
    have hp6 : (-u) ^ 6 = u ^ 6 := by ring
    simpa [Real.mulCoth_neg, hp4, hp6] using h
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  let v : ℝ := u / Real.pi
  have hv_pos : 0 < v := div_pos hu_pos Real.pi_pos
  have huv : Real.pi * v = u := mul_div_cancel₀ u Real.pi_pos.ne'
  have hid := mulCoth_pi_sub_three_term_eq_tsum hv_pos
  rw [huv] at hid
  have hs_tail :
      Summable (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + v ^ 2))) := by
    have hz4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
      exact_mod_cast (summable_nat_add_iff 1).mpr hasSum_zeta_four.summable
    refine hz4.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hm_pos : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact one_div_le_one_div_of_le hm_pos
      (le_mul_of_one_le_right hm_pos.le (by nlinarith [sq_nonneg v]))
  have hz6_le : (∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + v ^ 2))) ≤
      ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 4 := by
    have hz4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
      exact_mod_cast (summable_nat_add_iff 1).mpr hasSum_zeta_four.summable
    refine hs_tail.tsum_le_tsum (fun n ↦ ?_) hz4
    have hm_pos : 0 < ((n : ℝ) + 1) ^ 4 := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    exact one_div_le_one_div_of_le hm_pos
      (le_mul_of_one_le_right hm_pos.le (by nlinarith [sq_nonneg v]))
  have hsum4 : ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 4 = Real.pi ^ 4 / 90 := by
    have h0 := hasSum_zeta_four.tsum_eq
    rw [← (hasSum_zeta_four.summable).sum_add_tsum_nat_add 1] at h0
    simpa [Nat.cast_add, Nat.cast_one] using h0
  have htsum_nn : 0 ≤ ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + v ^ 2)) :=
    tsum_nonneg fun _ ↦ by positivity
  have habs : |Real.mulCoth u - (1 + u ^ 2 / 3 - u ^ 4 / 45)| =
      2 * v ^ 6 * ∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + v ^ 2)) := by
    rw [hid, abs_of_nonneg (mul_nonneg (by positivity) htsum_nn)]
  rw [habs]
  have hbd : 2 * v ^ 6 * (∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 4 * (((n : ℝ) + 1) ^ 2 + v ^ 2))) ≤
      2 * v ^ 6 * (Real.pi ^ 4 / 90) := by
    gcongr; exact hsum4 ▸ hz6_le
  have hv_le : 2 * v ^ 6 * (Real.pi ^ 4 / 90) ≤ u ^ 6 / 45 := by
    dsimp [v]
    have hpi1 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hrew : 2 * (u / Real.pi) ^ 6 * (Real.pi ^ 4 / 90) = u ^ 6 / (45 * Real.pi ^ 2) := by
      field_simp [Real.pi_pos.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  exact hbd.trans hv_le

/-- **Pure-analytic three-term asymptotic expansion of the spectral `coth` integral**: for all
`t > 0`,
`|(∫_{k > 0} k * exp(-k² t / 2) * coth(π k / 2) dk) -
  (√(2 / (π t)) + (π^(3/2) / (6 √2)) * t^(-3/2) - (π^(7/2) / (120 √2)) * t^(-5/2))| ≤
  (π⁶ / 192) * √(2 / π) * t^(-7/2)`. -/
theorem coth_integral_three_term_asymptotic {t : ℝ} (ht : 0 < t) :
    |(∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * t / 2) * Real.coth (Real.pi / 2 * k)) -
      (Real.sqrt (2 / (Real.pi * t)) +
        (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * t ^ (-3 / 2 : ℝ) -
        (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * t ^ (-5 / 2 : ℝ))| ≤
      (Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi) * t ^ (-7 / 2 : ℝ) := by
  let b : ℝ := t / 2
  have hb : 0 < b := half_pos ht
  let c : ℝ := Real.pi / 2
  have hc : 0 < c := by positivity
  have hI0 := integrableOn_and_integral_even_pow_mul_exp_Ioi 0 hb
  have hI1 := integrableOn_and_integral_even_pow_mul_exp_Ioi 1 hb
  have hI2 := integrableOn_and_integral_even_pow_mul_exp_Ioi 2 hb
  have hI3 := integrableOn_and_integral_even_pow_mul_exp_Ioi 3 hb
  let f : ℝ → ℝ := fun k ↦ k * Real.exp (-k ^ 2 * t / 2) * Real.coth (c * k)
  let p : ℝ → ℝ := fun k ↦ (1 / c) * (Real.exp (-b * k ^ 2) +
    ((c ^ 2 / 3) * k ^ 2 - (c ^ 4 / 45) * k ^ 4) * Real.exp (-b * k ^ 2))
  have hf_int : IntegrableOn f (Ioi 0) volume := integrableOn_mul_exp_mul_coth_Ioi ht
  have hp_int : IntegrableOn p (Ioi 0) volume := by
    have hp0 := hI0.1.const_mul (1 / c)
    have hp1 := hI1.1.const_mul (c / 3)
    have hp2 := hI2.1.const_mul (-(c ^ 3 / 45))
    refine IntegrableOn.congr_fun ((hp0.add hp1).add hp2) (fun k _ ↦ ?_) measurableSet_Ioi
    dsimp [p]; field_simp [hc.ne']; ring
  have hrem_int : IntegrableOn (fun k : ℝ ↦ ((c ^ 5 / 45) * k ^ 6) * Real.exp (-b * k ^ 2))
      (Ioi 0) volume :=
    IntegrableOn.congr_fun (hI3.1.const_mul (c ^ 5 / 45))
      (fun k _ ↦ by ring) measurableSet_Ioi
  have hpt : ∀ k ∈ Ioi (0 : ℝ),
      |f k - p k| ≤ ((c ^ 5 / 45) * k ^ 6) * Real.exp (-b * k ^ 2) := by
    intro k hk
    have hk0 : 0 < k := hk
    have hck : c * k ≠ 0 := mul_ne_zero hc.ne' hk0.ne'
    have hf_eq : f k = (1 / c) * Real.mulCoth (c * k) * Real.exp (-b * k ^ 2) := by
      dsimp only [f, b]
      rw [Real.mulCoth_of_ne_zero hck, show -k ^ 2 * t / 2 = -(t / 2) * k ^ 2 by ring]
      field_simp [hc.ne']
    have hp_eq : p k = (1 / c) * (1 + (c * k) ^ 2 / 3 - (c * k) ^ 4 / 45) *
        Real.exp (-b * k ^ 2) := by
      dsimp [p]; ring
    rw [hf_eq, hp_eq, ← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hc),
      abs_of_pos (Real.exp_pos _)]
    have hck_bd := abs_mulCoth_sub_three_term_le (c * k)
    have hpow6 : (1 / c) * ((c * k) ^ 6 / 45) = (c ^ 5 / 45) * k ^ 6 := by
      field_simp [hc.ne']
    calc
      (1 / c) * |Real.mulCoth (c * k) - (1 + (c * k) ^ 2 / 3 - (c * k) ^ 4 / 45)| *
          Real.exp (-b * k ^ 2)
          ≤ (1 / c) * ((c * k) ^ 6 / 45) * Real.exp (-b * k ^ 2) := by gcongr
      _ = ((c ^ 5 / 45) * k ^ 6) * Real.exp (-b * k ^ 2) := by rw [hpow6]
  have hint_le : |(∫ k in Ioi (0 : ℝ), f k) - ∫ k in Ioi (0 : ℝ), p k| ≤
      ∫ k in Ioi (0 : ℝ), ((c ^ 5 / 45) * k ^ 6) * Real.exp (-b * k ^ 2) := by
    rw [← integral_sub hf_int hp_int, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hrem_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun k hk ↦ hpt k hk)
  have hp_val : ∫ k in Ioi (0 : ℝ), p k =
      Real.sqrt (2 / (Real.pi * t)) +
        (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * t ^ (-3 / 2 : ℝ) -
        (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * t ^ (-5 / 2 : ℝ) := by
    have hsplit : ∫ k in Ioi (0 : ℝ), p k =
        (1 / c) * (∫ k in Ioi (0 : ℝ), k ^ (2 * 0) * Real.exp (-b * k ^ 2)) +
          ((c / 3) * (∫ k in Ioi (0 : ℝ), k ^ (2 * 1) * Real.exp (-b * k ^ 2)) -
            (c ^ 3 / 45) * (∫ k in Ioi (0 : ℝ), k ^ (2 * 2) * Real.exp (-b * k ^ 2))) := by
      have hp_eq : p = fun k ↦ (1 / c) * (k ^ (2 * 0) * Real.exp (-b * k ^ 2)) +
          ((c / 3) * (k ^ (2 * 1) * Real.exp (-b * k ^ 2)) -
          (c ^ 3 / 45) * (k ^ (2 * 2) * Real.exp (-b * k ^ 2))) := by
        ext k; dsimp [p]; field_simp [hc.ne']
      rw [hp_eq]
      have h12 := integral_sub (hI1.1.const_mul (c / 3)) (hI2.1.const_mul (c ^ 3 / 45))
      have h012 := integral_add (hI0.1.const_mul (1 / c))
        ((hI1.1.const_mul (c / 3)).sub (hI2.1.const_mul (c ^ 3 / 45)))
      dsimp only [Pi.add_apply, Pi.sub_apply] at h012 h12
      rw [h012, h12, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit, hI0.2, hI1.2, hI2.2]
    have hG12 : Real.Gamma ((0 : ℕ) + 1 / 2 : ℝ) = Real.sqrt Real.pi := by
      rw [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
    have hG32 : Real.Gamma ((1 : ℕ) + 1 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
      rw [Nat.cast_one, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
    have hG52 : Real.Gamma ((2 : ℕ) + 1 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
      rw [Nat.cast_ofNat, show (2 : ℝ) + 1 / 2 = (3 / 2 : ℝ) + 1 by ring,
        Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [hG12, hG32, hG52]
    have hb12 : b ^ (-((0 : ℕ) + 1 / 2 : ℝ)) = Real.sqrt 2 * t ^ (-1 / 2 : ℝ) := by
      rw [Nat.cast_zero, zero_add, neg_div, show b = t * (1 / 2) by dsimp [b]; ring,
        Real.mul_rpow ht.le (by norm_num), show (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) = Real.sqrt 2 by
          rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow, ← Real.inv_rpow (by norm_num),
            inv_div, div_one]]
      ring
    have hb32 : b ^ (-((1 : ℕ) + 1 / 2 : ℝ)) = (2 * Real.sqrt 2) * t ^ (-3 / 2 : ℝ) := by
      rw [Nat.cast_one, show -((1 : ℝ) + 1 / 2) = -(3 / 2) by ring,
        show b = t * (1 / 2) by dsimp [b]; ring, Real.mul_rpow ht.le (by norm_num),
        show (1 / 2 : ℝ) ^ (-(3 / 2) : ℝ) = 2 * Real.sqrt 2 by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div, inv_inv,
            show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_one,
            ← Real.sqrt_eq_rpow],
        show -(3 / 2 : ℝ) = -3 / 2 by ring]
      ring
    have hb52 : b ^ (-((2 : ℕ) + 1 / 2 : ℝ)) = (4 * Real.sqrt 2) * t ^ (-5 / 2 : ℝ) := by
      rw [Nat.cast_ofNat, show -((2 : ℝ) + 1 / 2) = -(5 / 2) by ring,
        show b = t * (1 / 2) by dsimp [b]; ring, Real.mul_rpow ht.le (by norm_num),
        show (1 / 2 : ℝ) ^ (-(5 / 2) : ℝ) = 4 * Real.sqrt 2 by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div, inv_inv,
            show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_two,
            ← Real.sqrt_eq_rpow]; norm_num,
        show -(5 / 2 : ℝ) = -5 / 2 by ring]
      ring
    rw [hb12, hb32, hb52]
    have hsqrt_rel : Real.sqrt (2 / (Real.pi * t)) =
        Real.sqrt 2 / Real.sqrt Real.pi * t ^ (-1 / 2 : ℝ) := by
      rw [Real.sqrt_div zero_le_two (Real.pi * t), Real.sqrt_mul Real.pi_pos.le t,
        show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow t,
        div_eq_mul_inv]
      ring
    have hpi_32 : Real.pi ^ (3 / 2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hpi_72 : Real.pi ^ (7 / 2 : ℝ) = Real.pi ^ 3 * Real.sqrt Real.pi := by
      rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_ofNat,
        ← Real.sqrt_eq_rpow]
    have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hrpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hne_rt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hne_rpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [c]
    rw [hsqrt_rel, hpi_32, hpi_72]
    field_simp [Real.pi_pos.ne', hne_rt2, hne_rpi]
    simp_rw [hrt2_sq, hrpi_sq]
    ring
  have hrem_val : ∫ k in Ioi (0 : ℝ), ((c ^ 5 / 45) * k ^ 6) * Real.exp (-b * k ^ 2) =
      (Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi) * t ^ (-7 / 2 : ℝ) := by
    have hrew : (fun k : ℝ ↦ ((c ^ 5 / 45) * k ^ 6) * Real.exp (-b * k ^ 2)) =
        fun k ↦ (c ^ 5 / 45) * (k ^ (2 * 3) * Real.exp (-b * k ^ 2)) := funext fun _ ↦ by ring
    rw [hrew, integral_const_mul, hI3.2]
    have hG72 : Real.Gamma ((3 : ℕ) + 1 / 2 : ℝ) = 15 * Real.sqrt Real.pi / 8 := by
      rw [Nat.cast_ofNat, show (3 : ℝ) + 1 / 2 = (5 / 2 : ℝ) + 1 by ring,
        Real.Gamma_add_one (by norm_num),
        show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    have hb72 : b ^ (-((3 : ℕ) + 1 / 2 : ℝ)) = (8 * Real.sqrt 2) * t ^ (-7 / 2 : ℝ) := by
      rw [Nat.cast_ofNat, show -((3 : ℝ) + 1 / 2) = -(7 / 2) by ring,
        show b = t * (1 / 2) by dsimp [b]; ring, Real.mul_rpow ht.le (by norm_num),
        show (1 / 2 : ℝ) ^ (-(7 / 2) : ℝ) = 8 * Real.sqrt 2 by
          rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num), one_div, inv_inv,
            show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.rpow_add two_pos, Real.rpow_ofNat,
            ← Real.sqrt_eq_rpow]; norm_num,
        show -(7 / 2 : ℝ) = -7 / 2 by ring]
      ring
    rw [hG72, hb72, Real.sqrt_div zero_le_two Real.pi]
    have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hne_rpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    dsimp only [c]
    field_simp [Real.pi_pos.ne', hne_rpi]
    nlinarith [hpi_sq]
  rw [hp_val, hrem_val] at hint_le
  exact hint_le

end CothAsymptotics

/-! ### 3. Bougerol's Identity, `coth` Representation, and Three-Term Asymptotics -/

section BougerolAndCothMoments

/-- **Bougerol's closed-form inverse square-root moment** (Bougerol 1983, *Ann. Probab.* 11,
888–906; Yor 1992, *Adv. Appl. Probab.* 24, 509–531): for any standard Brownian motion
`hB : IsBrownianReal B P` and positive horizon `0 < t`,
`E[(A_t^(0))^(-1/2)] = 1 / √t`. -/
theorem IsBrownianReal.integral_inv_sqrt_expBrownianFunctional
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (expBrownianFunctional 0 B t ω) ^ (-1 / 2 : ℝ) ∂P = 1 / Real.sqrt (t : ℝ) := by
  have hmom := hB.dufresne_zero_drift_rpow_expBrownianFunctional ht (p := -1 / 2) (by norm_num)
  have htR : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hray := integrableOn_and_integral_mul_exp_neg_sq_div_two_Ioi htR
  have hkern : EqOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 (-1 / 2) y)
      (fun y : ℝ ↦ Real.sqrt Real.pi * (y * Real.exp (-y ^ 2 / (2 * (t : ℝ))))) (Ioi 0) := by
    intro y _; dsimp only; rw [realDufresneKernel_zero_neg_half]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hkern, integral_const_mul, hray.2] at hmom
  have h2half : (2 : ℝ) ^ (-(-1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [show -(-1 / 2 : ℝ) = 1 / 2 by ring, Real.sqrt_eq_rpow]
  have hsqrt_t3 : Real.sqrt (2 * Real.pi * (t : ℝ) ^ 3) =
      Real.sqrt 2 * Real.sqrt Real.pi * (t : ℝ) * Real.sqrt (t : ℝ) := by
    rw [show 2 * Real.pi * (t : ℝ) ^ 3 = (2 * Real.pi) * ((t : ℝ) ^ 2 * (t : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _) _, Real.sqrt_sq htR.le,
      Real.sqrt_mul zero_le_two Real.pi]
    ring
  rw [hmom, h2half, hsqrt_t3]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hst : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr htR).ne'
  field_simp [hs2, hspi, htR.ne', hst]

/-- Equivalent `Real.sqrt ((expBrownianFunctional 0 B t ω)⁻¹)` formulation of Bougerol's identity
`E[(A_t^(0))^(-1/2)] = 1 / √t`. -/
theorem IsBrownianReal.integral_inv_sqrt_expBrownianFunctional'
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, Real.sqrt ((expBrownianFunctional 0 B t ω)⁻¹) ∂P = 1 / Real.sqrt (t : ℝ) := by
  have hcongr : (fun ω ↦ Real.sqrt ((expBrownianFunctional 0 B t ω)⁻¹)) =
      fun ω ↦ (expBrownianFunctional 0 B t ω) ^ (-1 / 2 : ℝ) := by
    ext ω
    rw [Real.sqrt_eq_rpow, Real.inv_rpow (expBrownianFunctional_nonneg 0 B t ω),
      ← Real.rpow_neg (expBrownianFunctional_nonneg 0 B t ω), neg_div]
  rw [hcongr]
  exact hB.integral_inv_sqrt_expBrownianFunctional ht

/-- **Donati-Martin–Matsumoto–Yor `coth` integral representation of `E[(A_t^(0))⁻¹]`**
(Donati-Martin, Matsumoto, and Yor 2000, *Statist. Probab. Lett.* 49, 45–52, Theorem 1.1 /
Corollary 2.1): for every `hB : IsBrownianReal B P` and `0 < t`,
`E[(A_t^(0))⁻¹] = ∫_{k > 0} k * exp(-k² t / 2) * coth(π k / 2) dk`. -/
theorem IsBrownianReal.integral_inv_expBrownianFunctional_eq_coth_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    ∫ ω, (expBrownianFunctional 0 B t ω)⁻¹ ∂P =
      ∫ k in Ioi (0 : ℝ), k * Real.exp (-k ^ 2 * (t : ℝ) / 2) * Real.coth (Real.pi / 2 * k) := by
  have hmom := hB.dufresne_zero_drift_rpow_expBrownianFunctional ht (p := -1) (by norm_num)
  simp only [Real.rpow_neg_one] at hmom
  have hneg : (2 : ℝ) ^ (-(-1 : ℝ)) = 2 := by norm_num
  have hcongr : EqOn
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * realDufresneKernel 0 (-1) y)
      (fun y : ℝ ↦ y * Real.exp (-y ^ 2 / (2 * (t : ℝ))) * Real.coth y) (Ioi 0) := by
    intro y _; dsimp only; rw [realDufresneKernel_zero_neg_one]
  rw [hmom, hneg, setIntegral_congr_fun measurableSet_Ioi hcongr]
  exact coth_gaussian_integral_duality (NNReal.coe_pos.mpr ht)

/-- **Uniform explicit bound for the three-term asymptotic expansion of `E[(A_t^(0))⁻¹]`**:
for all `0 < t`, the remainder has uniform bound `C * t^(-7/2)` with `C = (π⁶ / 192) √(2 / π)`. -/
theorem exists_inv_expBrownianFunctional_three_term_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
      (_hB : IsBrownianReal B P) {t : ℝ≥0} (_ht : 0 < t),
      |(∫ ω, (expBrownianFunctional 0 B t ω)⁻¹ ∂P) -
        (Real.sqrt (2 / (Real.pi * (t : ℝ))) +
          (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * (t : ℝ) ^ (-3 / 2 : ℝ) -
          (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * (t : ℝ) ^ (-5 / 2 : ℝ))| ≤
        C * (t : ℝ) ^ (-7 / 2 : ℝ) := by
  refine ⟨(Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi), by positivity, ?_⟩
  intro Ω _ P B hB t ht
  rw [hB.integral_inv_expBrownianFunctional_eq_coth_integral ht]
  exact coth_integral_three_term_asymptotic (NNReal.coe_pos.mpr ht)

/-- **Three-term asymptotic expansion of `E[(A_t^(0))⁻¹]`**: explicit uniform bound
`≤ (π⁶ / 192) √(2 / π) t^(-7/2)` for every `hB : IsBrownianReal B P` and `0 < t`. -/
theorem IsBrownianReal.inv_expBrownianFunctional_three_term_asymptotic
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t) :
    |(∫ ω, (expBrownianFunctional 0 B t ω)⁻¹ ∂P) -
      (Real.sqrt (2 / (Real.pi * (t : ℝ))) +
        (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * (t : ℝ) ^ (-3 / 2 : ℝ) -
        (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * (t : ℝ) ^ (-5 / 2 : ℝ))| ≤
      (Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi) * (t : ℝ) ^ (-7 / 2 : ℝ) := by
  rw [hB.integral_inv_expBrownianFunctional_eq_coth_integral ht]
  exact coth_integral_three_term_asymptotic (NNReal.coe_pos.mpr ht)

/-- **Mathlib `Asymptotics.IsBigO` form of the three-term expansion of `E[(A_t^(0))⁻¹]`** as
`t → ∞`. -/
theorem IsBrownianReal.inv_expBrownianFunctional_three_term_isBigO
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    (fun t : ℝ ↦ (∫ ω, (expBrownianFunctional 0 B t.toNNReal ω)⁻¹ ∂P) -
      (Real.sqrt (2 / (Real.pi * t)) +
        (Real.pi ^ (3 / 2 : ℝ) / (6 * Real.sqrt 2)) * t ^ (-3 / 2 : ℝ) -
        (Real.pi ^ (7 / 2 : ℝ) / (120 * Real.sqrt 2)) * t ^ (-5 / 2 : ℝ)))
      =O[atTop] fun t : ℝ ↦ t ^ (-7 / 2 : ℝ) := by
  refine IsBigO.of_bound ((Real.pi ^ 6 / 192) * Real.sqrt (2 / Real.pi)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have htNN : 0 < t.toNNReal := Real.toNNReal_pos.mpr ht
  have hcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
  have hbd := hB.inv_expBrownianFunctional_three_term_asymptotic htNN
  rw [hcoe] at hbd
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  exact hbd

end BougerolAndCothMoments

end ProbabilityTheory
