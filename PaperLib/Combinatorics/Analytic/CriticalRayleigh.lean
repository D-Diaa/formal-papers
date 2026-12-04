module

public import PaperLib.Combinatorics.Analytic.DeltaDomain
public import PaperLib.Combinatorics.Analytic.RayleighContour
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Combinatorics.Analytic.RayleighTent
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Critical Large Powers and Rayleigh Local Limit Laws on $\Delta$-Domains

This module proves the $\Delta$-domain critical composition large-powers extraction theorem and
order-$1/2$ Rayleigh local limit law using the $\Delta$-domains of
`PaperLib.Combinatorics.Analytic.DeltaDomain`, the tent-contour estimates of
`PaperLib.Combinatorics.Analytic.RayleighTent`, and the V-contour Rayleigh identity of
`PaperLib.Combinatorics.Analytic.RayleighContour`:

1. **Critical large-powers extraction (`isEquivalent_coeff_critical_pow_of_deltaDomain`)**:
   extracts $[z^n]\bigl(f(z) h(z)^{k_n}\bigr) \sim f_0 \rho^{-n}
   \frac{\mathfrak{r}_{1/2}(h_{1/2} x)}{n \Gamma(1/2)}$ whenever $k_n / \sqrt{n} \to x > 0$,
   $h$ has unique boundary modulus maximum $1$ at $\rho$, and
   $h(z) = 1 - h_{1/2} (1 - z / \rho)^{1/2} + O(\lvert 1 - z / \rho \rvert)$ on
   $\Delta_\rho(\varphi, R)$.
2. **Critical composition local limit law
   (`isEquivalent_critical_composition_llt_of_deltaDomain`)**: divides by
   $s_n \sim \frac{f_0 / h_{1/2}}{\Gamma(1/2)} n^{-1/2} \rho^{-n}$ to obtain the unit-normalized
   Rayleigh local limit law $b_{n, k_n} / s_n \sim \frac{h_{1/2}}{\sqrt{n}}
   \mathfrak{r}_{1/2}(h_{1/2} x)$.
3. **Non-vacuity and sharpness witnesses (`exists_critical_rayleigh_witness`,
   `critical_rayleigh_zero_sharpness_witness`)**: concrete witness for $f(z) = 1$,
   $h(z) = 1 - (1 - z)^{1/2}$, and $k_n = \lfloor \sqrt{n} \rfloor$, plus a boundary counterexample
   at $x = 0$ ($k_n = 1$).

## Main declarations

- `Combinatorics.Analytic.isEquivalent_coeff_critical_pow_of_deltaDomain`,
  `Combinatorics.Analytic.isEquivalent_critical_composition_llt_of_deltaDomain`,
  `Combinatorics.Analytic.exists_critical_rayleigh_witness`,
  `Combinatorics.Analytic.critical_rayleigh_zero_sharpness_witness`.
-/

public section

open Asymptotics Filter MeasureTheory
open scoped Topology Asymptotics

namespace Combinatorics.Analytic

/-! ### Slit-Plane, Scaling, and Power-Series Helpers -/

private lemma abs_arg_one_sub_of_mem_deltaDomain {φ R : ℝ} (hφ0 : 0 ≤ φ) {w : ℂ}
    (hw : w ∈ deltaDomain φ R) :
    |Complex.arg (1 - w)| = Real.pi - |Complex.arg (w - 1)| := by
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr hw.2.1
  have h1w : 1 - w = -(w - 1) := by ring
  rw [h1w]
  rcases lt_trichotomy (w - 1).im 0 with him_neg | him_zero | him_pos
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him_neg]
    have harg_neg : Complex.arg (w - 1) < 0 := Complex.arg_neg_iff.mpr him_neg
    have hpi : -Real.pi < Complex.arg (w - 1) := Complex.neg_pi_lt_arg _
    rw [abs_of_neg harg_neg, abs_of_nonneg (by linarith)]
    ring
  · have harg_ne0 : Complex.arg (w - 1) ≠ 0 := fun h0 ↦ by
      have hlt := hφ0.trans_lt hw.2.2
      rw [h0, abs_zero] at hlt
      exact lt_irrefl 0 hlt
    have hre_neg : (w - 1).re < 0 := by
      rcases lt_trichotomy (w - 1).re 0 with h | h | h
      · exact h
      · exact False.elim (hw1 (Complex.ext h him_zero))
      · exact False.elim (harg_ne0 (Complex.arg_eq_zero_iff.mpr ⟨h.le, him_zero⟩))
    have harg_eq : Complex.arg (w - 1) = Real.pi :=
      Complex.arg_eq_pi_iff.mpr ⟨hre_neg, him_zero⟩
    have harg_neg_eq : Complex.arg (-(w - 1)) = 0 :=
      Complex.arg_eq_zero_iff.mpr ⟨by simp only [Complex.neg_re, neg_nonneg]; linarith,
        by simp only [Complex.neg_im, neg_eq_zero]; exact him_zero⟩
    rw [harg_eq, harg_neg_eq, abs_zero, abs_of_pos Real.pi_pos, sub_self]
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos him_pos]
    have harg_nn : 0 ≤ Complex.arg (w - 1) := Complex.arg_nonneg_iff.mpr him_pos.le
    have hpi : Complex.arg (w - 1) ≤ Real.pi := Complex.arg_le_pi _
    rw [abs_of_nonneg harg_nn, abs_of_nonpos (by linarith)]
    ring

private lemma re_one_sub_cpow_half_ge_of_mem_deltaDomain {φ R : ℝ} (hφ0 : 0 < φ)
    (hφπ : φ < Real.pi / 2) {w : ℂ} (hw : w ∈ deltaDomain φ R) :
    Real.sin (φ / 2) * Real.sqrt ‖1 - w‖ ≤ ((1 - w) ^ (1 / 2 : ℂ)).re := by
  have hsl : 1 - w ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_deltaDomain hφ0.le hw
  have hne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero hsl
  have harg_abs : |Complex.arg (1 - w)| < Real.pi - φ := by
    rw [abs_arg_one_sub_of_mem_deltaDomain hφ0.le hw]
    linarith [hw.2.2]
  have hcos_ge : Real.sin (φ / 2) ≤ Real.cos (Complex.arg (1 - w) / 2) := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (Complex.arg (1 - w) / 2)]
    apply Real.strictAntiOn_cos.antitoneOn
    · rw [Set.mem_Icc]
      have hdiv : |Complex.arg (1 - w) / 2| = |Complex.arg (1 - w)| / 2 := by
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact ⟨abs_nonneg _, by linarith⟩
    · rw [Set.mem_Icc]; exact ⟨by linarith [hφπ], by linarith [Real.pi_pos, hφ0]⟩
    · rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; linarith
  have hexp_re : ((1 - w) ^ (1 / 2 : ℂ)).re =
      Real.sqrt ‖1 - w‖ * Real.cos (Complex.arg (1 - w) / 2) := by
    rw [Complex.cpow_def_of_ne_zero hne, Complex.exp_re]
    have hhalf_re : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
    have hhalf_im : (1 / 2 : ℂ).im = 0 := by norm_num
    have hre_prod : (Complex.log (1 - w) * (1 / 2 : ℂ)).re = (1 / 2 : ℝ) * Real.log ‖1 - w‖ := by
      rw [Complex.mul_re, hhalf_re, hhalf_im, mul_zero, sub_zero, Complex.log_re]; ring
    have him_prod : (Complex.log (1 - w) * (1 / 2 : ℂ)).im = Complex.arg (1 - w) / 2 := by
      rw [Complex.mul_im, hhalf_re, hhalf_im, mul_zero, zero_add, Complex.log_im]; ring
    rw [hre_prod, him_prod, mul_comm (1 / 2 : ℝ),
      ← Real.rpow_def_of_pos (norm_pos_iff.mpr hne) (1 / 2 : ℝ), Real.sqrt_eq_rpow]
  rw [hexp_re, mul_comm (Real.sqrt ‖1 - w‖)]
  exact mul_le_mul_of_nonneg_right hcos_ge (Real.sqrt_nonneg _)

private lemma norm_cpow_half_eq_sqrt (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖ = Real.sqrt ‖z‖ := by
  simpa [Real.sqrt_eq_rpow] using Complex.norm_cpow_real z (1 / 2 : ℝ)

private lemma iteratedDeriv_comp_const_mul_eq {U : Set ℂ} (hU : IsOpen U) {E : ℂ → ℂ}
    (hE : DifferentiableOn ℂ E U) (ρ : ℂ) :
    ∀ n : ℕ, ∀ w : ℂ, ρ * w ∈ U →
      iteratedDeriv n (fun u ↦ E (ρ * u)) w = ρ ^ n * iteratedDeriv n E (ρ * w) := by
  intro n
  induction n generalizing E with
  | zero => intro w _; simp
  | succ n ih =>
    intro w hw
    have hopen : IsOpen {u : ℂ | ρ * u ∈ U} := hU.preimage (continuous_const.mul continuous_id)
    have hev : deriv (fun u ↦ E (ρ * u)) =ᶠ[𝓝 w] fun u ↦ ρ * deriv E (ρ * u) := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      have hEat := (hE.differentiableAt (hU.mem_nhds hu)).hasDerivAt
      have hmul : HasDerivAt (fun x ↦ ρ * x) ρ u := by simpa using (hasDerivAt_id u).const_mul ρ
      simpa [Function.comp_def, mul_comm] using (hEat.comp u hmul).deriv
    rw [iteratedDeriv_succ', iteratedDeriv_succ', hev.iteratedDeriv_eq n,
      iteratedDeriv_const_mul_field]
    exact (congrArg (ρ * ·) (ih (hE.analyticOnNhd hU).deriv.differentiableOn w hw)).trans
      (by rw [pow_succ']; ring)

private lemma hasFPowerSeriesOnBall_of_hasSum_ball
    {f : ℂ → ℂ} {c : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsum : ∀ y : ℂ, ‖y‖ < R → HasSum (fun n : ℕ ↦ c n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 (ENNReal.ofReal R) := by
  refine ⟨ENNReal.le_of_forall_nnreal_lt fun r' hr' ↦ ?_,
    ENNReal.ofReal_pos.mpr hR, fun {y} hy ↦ ?_⟩
  · have hr'_lt : (r' : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hr'; exact hr'
    have hs := hsum (r' : ℂ)
      (by simpa [Complex.norm_real, Real.norm_of_nonneg r'.2] using hr'_lt)
    have hbd : Tendsto (fun n : ℕ ↦ ‖c n * (r' : ℂ) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hs.summable.tendsto_atTop_zero
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hbd) 1 zero_lt_one
    let C : ℝ := max 1 ((Finset.range (N + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun n ↦ ‖c n * (r' : ℂ) ^ n‖)
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have hle : ‖c n * (r' : ℂ) ^ n‖ ≤ C := by
      rcases lt_or_ge n (N + 1) with hn | hn
      · exact (Finset.le_sup' (fun k ↦ ‖c k * (r' : ℂ) ^ k‖)
          (Finset.mem_range.mpr hn)).trans (le_max_right (1 : ℝ) _)
      · have hdist := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact hdist.le.trans (le_max_left _ _)
    simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg r'.2] using hle
  · have hy_lt : ‖y‖ < R := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hR] at hy
      exact hy
    simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
      hsum y hy_lt

private lemma hasFPowerSeriesOnBall_iteratedDeriv_div_factorial {f : ℂ → ℂ} {c : ℕ → ℂ}
    {r : ENNReal} (hf : HasFPowerSeriesOnBall f (.ofScalars ℂ c) 0 r) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = c n := by
  have hfac := hf.factorial_smul 1 n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [← hfac, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]

private lemma integrable_rayleighContour_integrand {M a : ℝ} (hM : 0 < M) (ha : 0 < a) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-rayleighContourPath M t -
          (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ)) *
        rayleighContourDeriv M t) := by
  have hIoi : IntegrableOn (fun t : ℝ ↦ Real.exp (-M * t)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 0)
      (by norm_num) zero_lt_one hM
  have hexp_abs : Integrable (fun t : ℝ ↦ Real.exp (-M * |t|)) := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    have hIoi' : IntegrableOn (fun t : ℝ ↦ Real.exp (-M * |t|)) (Set.Ioi 0) :=
      hIoi.congr_fun (fun t ht ↦ by rw [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi
    refine ⟨?_, hIoi'⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    have hpre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext y; simp
    simpa only [Function.comp_def, abs_neg, hpre] using hIoi'
  have hg_meas : AEStronglyMeasurable (fun t : ℝ ↦
      Complex.exp (-rayleighContourPath M t -
          (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ)) *
        rayleighContourDeriv M t) volume := by
    have hw_meas : Measurable (fun t : ℝ ↦ -rayleighContourPath M t) := by
      have hfn : (fun t : ℝ ↦ -rayleighContourPath M t) =
          fun t : ℝ ↦ -(((M * |t| - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
        ext t; exact congrArg Neg.neg (rayleighContourPath_def M t)
      have hcont :
          Continuous fun t : ℝ ↦ -(((M * |t| - 1 : ℝ) : ℂ) + Complex.I * (t : ℂ)) := by
        fun_prop
      rw [hfn]
      exact hcont.measurable
    have hd_meas : Measurable (rayleighContourDeriv M) := by
      have hfn : rayleighContourDeriv M = fun t : ℝ ↦
          (((if 0 ≤ t then M else -M : ℝ) : ℂ) + Complex.I) := by
        ext t; exact rayleighContourDeriv_def M t
      rw [hfn]
      exact (Complex.continuous_ofReal.measurable.comp
        (Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) measurable_const
          measurable_const)).add measurable_const
    exact ((hw_meas.sub (measurable_const.mul (hw_meas.pow measurable_const))).cexp.mul
      hd_meas).aestronglyMeasurable
  refine (hexp_abs.const_mul (Real.exp 1 * Real.sqrt (M ^ 2 + 1))).mono' hg_meas
    (Eventually.of_forall fun t ↦ ?_)
  have hre_cpow : 0 < ((-rayleighContourPath M t) ^ (1 / 2 : ℂ)).re :=
    re_cpow_half_pos_of_mem_slitPlane (neg_rayleighContourPath_mem_slitPlane M t)
  have hexp_norm : ‖Complex.exp (-rayleighContourPath M t -
      (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ))‖ ≤ Real.exp (1 - M * |t|) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul]
    have hw_re : (rayleighContourPath M t).re = M * |t| - 1 := by
      rw [rayleighContourPath_def]; simp
    linarith [mul_pos ha hre_cpow]
  have hderiv_norm : ‖rayleighContourDeriv M t‖ = Real.sqrt (M ^ 2 + 1) := by
    rw [rayleighContourDeriv_def, Complex.norm_def, Complex.normSq_apply]
    split_ifs <;> simp <;> ring_nf
  calc ‖Complex.exp (-rayleighContourPath M t -
          (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ)) * rayleighContourDeriv M t‖
      = ‖Complex.exp (-rayleighContourPath M t -
          (a : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ))‖ * ‖rayleighContourDeriv M t‖ :=
        norm_mul _ _
    _ ≤ Real.exp (1 - M * |t|) * Real.sqrt (M ^ 2 + 1) :=
        mul_le_mul hexp_norm hderiv_norm.le (norm_nonneg _) (Real.exp_pos _).le
    _ = (Real.exp 1 * Real.sqrt (M ^ 2 + 1)) * Real.exp (-M * |t|) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring

/-! ### Critical Large-Powers Theorem and Local Limit Law -/

private noncomputable def tentMid (M δ : ℝ) (n : ℕ) : ℝ :=
  1 - 1 / (n : ℝ) + M * (δ / 2)

private noncomputable def tentSlope (M δ : ℝ) (n : ℕ) : ℝ :=
  (tentMid M δ n - 1) / (δ / 2)

private noncomputable def tentRadius (M δ : ℝ) (n : ℕ) (θ : ℝ) : ℝ :=
  if |θ| ≤ δ / 2 then 1 - 1 / (n : ℝ) + M * |θ|
  else if |θ| ≤ δ then 1 + tentSlope M δ n * (δ - |θ|)
  else 1

private noncomputable def tentIntegrand (f h : ℂ → ℂ) (M δ : ℝ) (n k : ℕ)
    (s θ : ℝ) : ℂ :=
  let r := tentRadius M δ n θ
  ((f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
      h ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k) /
    ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
  (((s : ℂ) + Complex.I * (r : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))

private noncomputable def tentInnerBranch (f h : ℂ → ℂ) (M δ : ℝ) (k : ℕ → ℕ)
    (s_sgn : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ) * ∫ θ in (0 : ℝ)..(δ / 2),
    ((f (((1 - 1 / (n : ℝ) + M * |s_sgn * θ| : ℝ) : ℂ) *
          Complex.exp (((s_sgn * θ : ℝ) : ℂ) * Complex.I)) *
        h (((1 - 1 / (n : ℝ) + M * |s_sgn * θ| : ℝ) : ℂ) *
          Complex.exp (((s_sgn * θ : ℝ) : ℂ) * Complex.I)) ^ k n) /
      (((1 - 1 / (n : ℝ) + M * |s_sgn * θ| : ℝ) : ℂ) *
        Complex.exp (((s_sgn * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
    ((((s_sgn * M : ℝ) : ℂ) +
        Complex.I * ((1 - 1 / (n : ℝ) + M * |s_sgn * θ| : ℝ) : ℂ)) *
      Complex.exp (((s_sgn * θ : ℝ) : ℂ) * Complex.I))

private noncomputable def tentRemainder (f h : ℂ → ℂ) (M δ : ℝ) (k : ℕ → ℕ) (n : ℕ) : ℂ :=
  let αRamp := tentSlope M δ n
  (n : ℂ) * ((∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ) +
    (∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ) +
    (∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ) +
    (∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ))

private lemma tentSlope_mul_half {M δ : ℝ} {n : ℕ} (hδ : δ ≠ 0) :
    tentSlope M δ n * (δ / 2) = tentMid M δ n - 1 := by
  dsimp only [tentSlope]; field_simp [hδ]

private lemma tentRadius_of_abs_le_half {M δ : ℝ} {n : ℕ} {θ : ℝ} (h : |θ| ≤ δ / 2) :
    tentRadius M δ n θ = 1 - 1 / (n : ℝ) + M * |θ| := by
  simp [tentRadius, h]

private lemma tentRadius_of_half_lt_abs_le {M δ : ℝ} {n : ℕ} {θ : ℝ}
    (h1 : δ / 2 < |θ|) (h2 : |θ| ≤ δ) :
    tentRadius M δ n θ = 1 + tentSlope M δ n * (δ - |θ|) := by
  simp [tentRadius, not_le.mpr h1, h2]

private lemma tentRadius_of_delta_lt_abs {M δ : ℝ} {n : ℕ} {θ : ℝ} (h2 : δ < |θ|) :
    tentRadius M δ n θ = 1 := by
  have h1 : δ / 2 < |θ| := by linarith [abs_nonneg θ]
  simp [tentRadius, not_le.mpr h1, not_le.mpr h2]

private lemma tentRadius_of_half_le_abs_le {M δ : ℝ} {n : ℕ} {θ : ℝ} (hδ0 : 0 < δ)
    (h1 : δ / 2 ≤ |θ|) (h2 : |θ| ≤ δ) :
    tentRadius M δ n θ = 1 + tentSlope M δ n * (δ - |θ|) := by
  rcases eq_or_lt_of_le h1 with h_eq | h_lt
  · rw [tentRadius_of_abs_le_half h_eq.symm.le, ← h_eq]
    have hmul := tentSlope_mul_half (M := M) (n := n) hδ0.ne'
    have hd : δ - δ / 2 = δ / 2 := by ring
    rw [hd, hmul]
    dsimp only [tentMid]; ring
  · exact tentRadius_of_half_lt_abs_le h_lt h2

private lemma tentRadius_of_delta_le_abs {M δ : ℝ} {n : ℕ} {θ : ℝ} (hδ0 : 0 < δ)
    (h2 : δ ≤ |θ|) :
    tentRadius M δ n θ = 1 := by
  rcases eq_or_lt_of_le h2 with h_eq | h_lt
  · rw [tentRadius_of_half_le_abs_le hδ0 (by linarith) h_eq.symm.le, ← h_eq, sub_self, mul_zero,
      add_zero]
  · exact tentRadius_of_delta_lt_abs h_lt

private lemma delta_tent_contraction {φ R h_half C_E δ_E δ_f δ_cap δ : ℝ}
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hh_pos : 0 < h_half) (hCE_pos : 0 < C_E)
    (hδE : 4 * δ ≤ δ_E) (hδf : 4 * δ ≤ δ_f) (hδcap : 4 * δ ≤ δ_cap ^ 2)
    (hδcap_pos : 0 < δ_cap)
    (hcap_def : δ_cap ≤ min ((min (1 / 2) (Real.sin (φ / 2) / 2)) / h_half)
      (h_half * Real.sin (φ / 2) / (4 * C_E)))
    {f₀ : ℂ} {f h : ℂ → ℂ}
    (hδE_bd : ∀ ⦃y : ℂ⦄, dist y 1 < δ_E → y ∈ deltaDomain φ R →
      ‖h y - (1 - (h_half : ℂ) * (1 - y) ^ (1 / 2 : ℂ))‖ ≤ C_E * ‖1 - y‖)
    (hδf_bd : ∀ ⦃y : ℂ⦄, dist y 1 < δ_f → y ∈ deltaDomain φ R → ‖f y‖ ≤ ‖f₀‖ + 1)
    {w : ℂ} (hw : w ∈ deltaDomain φ R) (hdist : ‖1 - w‖ < 4 * δ) :
    ‖h w‖ ≤ 1 - ((1 / 2) * h_half * Real.sin (φ / 2)) * Real.sqrt ‖1 - w‖ ∧
      ‖h w‖ ≤ 1 ∧ ‖f w‖ ≤ ‖f₀‖ + 1 := by
  set s_sin : ℝ := Real.sin (φ / 2)
  set c₀ : ℝ := (1 / 2) * h_half * s_sin
  have hs_sin_pos : 0 < s_sin :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hφ0) (by linarith [hφπ, Real.pi_pos])
  have hc₀_pos : 0 < c₀ := by positivity
  have hδ_cap_pos : 0 < δ_cap := hδcap_pos
  have hf_le : ‖f w‖ ≤ ‖f₀‖ + 1 :=
    hδf_bd (by rw [dist_eq_norm, norm_sub_rev]; exact hdist.trans_le hδf) hw
  have hE_le : ‖h w - (1 - (h_half : ℂ) * (1 - w) ^ (1 / 2 : ℂ))‖ ≤ C_E * ‖1 - w‖ :=
    hδE_bd (by rw [dist_eq_norm, norm_sub_rev]; exact hdist.trans_le hδE) hw
  set r : ℝ := Real.sqrt ‖1 - w‖
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ‖1 - w‖ := Real.sq_sqrt (norm_nonneg _)
  have hr_lt_cap : r < δ_cap := by
    have hsq : r ^ 2 < δ_cap ^ 2 := hr_sq.symm ▸ hdist.trans_le hδcap
    nlinarith only [hr_nn, hδ_cap_pos, hsq]
  have hr_cap1 : h_half * r ≤ min (1 / 2) (s_sin / 2) := by
    have hle : r ≤ min (1 / 2) (s_sin / 2) / h_half :=
      hr_lt_cap.le.trans (hcap_def.trans (min_le_left _ _))
    rw [mul_comm]
    exact (le_div_iff₀ hh_pos).mp hle
  have hr_cap2 : r ≤ h_half * s_sin / (4 * C_E) :=
    hr_lt_cap.le.trans (hcap_def.trans (min_le_right _ _))
  set ζ : ℂ := (h_half : ℂ) * (1 - w) ^ (1 / 2 : ℂ)
  have hζ_norm : ‖ζ‖ = h_half * r := by
    dsimp only [ζ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh_pos.le, norm_cpow_half_eq_sqrt]
  have hζ_re : h_half * s_sin * r ≤ ζ.re := by
    have hre := re_one_sub_cpow_half_ge_of_mem_deltaDomain hφ0 hφπ hw
    simpa [ζ, Complex.re_ofReal_mul, mul_assoc] using mul_le_mul_of_nonneg_left hre hh_pos.le
  have h1ζ_sq : ‖1 - ζ‖ ^ 2 ≤ (1 - (3 / 4 : ℝ) * (h_half * s_sin * r)) ^ 2 := by
    have hsq : ‖1 - ζ‖ ^ 2 = 1 - 2 * ζ.re + ‖ζ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        mul_neg, neg_mul, neg_neg]
      ring
    have hζ_sq : ‖ζ‖ ^ 2 ≤ (1 / 2 : ℝ) * ζ.re := by
      rw [hζ_norm]
      have hle : h_half * r ≤ s_sin / 2 := hr_cap1.trans (min_le_right _ _)
      have hr_nn' : 0 ≤ h_half * r := mul_nonneg hh_pos.le hr_nn
      calc (h_half * r) ^ 2 = (h_half * r) * (h_half * r) := sq _
        _ ≤ (s_sin / 2) * (h_half * r) := mul_le_mul_of_nonneg_right hle hr_nn'
        _ = (1 / 2 : ℝ) * (h_half * s_sin * r) := by ring
        _ ≤ (1 / 2 : ℝ) * ζ.re := mul_le_mul_of_nonneg_left hζ_re (by norm_num)
    have hle1 : 1 - 2 * ζ.re + ‖ζ‖ ^ 2 ≤ 1 - (3 / 2 : ℝ) * (h_half * s_sin * r) := by
      linarith only [hζ_re, hζ_sq]
    have hle2 : 1 - (3 / 2 : ℝ) * (h_half * s_sin * r) ≤
        (1 - (3 / 4 : ℝ) * (h_half * s_sin * r)) ^ 2 := by
      nlinarith only [sq_nonneg ((3 / 4 : ℝ) * (h_half * s_sin * r))]
    linarith only [hsq, hle1, hle2]
  have h1ζ_nn : 0 ≤ 1 - (3 / 4 : ℝ) * (h_half * s_sin * r) := by
    have h1 : h_half * r ≤ 1 / 2 := hr_cap1.trans (min_le_left _ _)
    have h2 : s_sin ≤ 1 := Real.sin_le_one _
    have hle : h_half * s_sin * r ≤ 1 / 2 := by
      calc h_half * s_sin * r = (h_half * r) * s_sin := by ring
        _ ≤ (1 / 2) * 1 := mul_le_mul h1 h2 hs_sin_pos.le (by positivity)
        _ = 1 / 2 := mul_one _
    linarith only [hle]
  have h1ζ : ‖1 - ζ‖ ≤ 1 - (3 / 4 : ℝ) * (h_half * s_sin * r) := by
    nlinarith only [norm_nonneg (1 - ζ), h1ζ_nn, h1ζ_sq]
  have hE_le' : ‖h w - (1 - ζ)‖ ≤ (1 / 4 : ℝ) * (h_half * s_sin * r) := by
    have hce_le : C_E * r ≤ (1 / 4 : ℝ) * (h_half * s_sin) := by
      calc C_E * r ≤ C_E * (h_half * s_sin / (4 * C_E)) :=
            mul_le_mul_of_nonneg_left hr_cap2 hCE_pos.le
        _ = (1 / 4 : ℝ) * (h_half * s_sin) := by field_simp [hCE_pos.ne']
    calc ‖h w - (1 - ζ)‖ ≤ C_E * r ^ 2 := by rw [hr_sq]; exact hE_le
      _ = (C_E * r) * r := by ring
      _ ≤ ((1 / 4 : ℝ) * (h_half * s_sin)) * r := mul_le_mul_of_nonneg_right hce_le hr_nn
      _ = (1 / 4 : ℝ) * (h_half * s_sin * r) := by ring
  have hh_le : ‖h w‖ ≤ 1 - c₀ * r := by
    calc ‖h w‖ = ‖(1 - ζ) + (h w - (1 - ζ))‖ := by ring_nf
      _ ≤ ‖1 - ζ‖ + ‖h w - (1 - ζ)‖ := norm_add_le _ _
      _ ≤ (1 - (3 / 4 : ℝ) * (h_half * s_sin * r)) + (1 / 4 : ℝ) * (h_half * s_sin * r) :=
          add_le_add h1ζ hE_le'
      _ = 1 - c₀ * r := by dsimp only [c₀]; ring
  have hc₀r_nn : 0 ≤ c₀ * r := mul_nonneg hc₀_pos.le hr_nn
  exact ⟨hh_le, hh_le.trans (by linarith only [hc₀r_nn]), hf_le⟩

private lemma delta_tent_rem_norm_le {φ R φ' R' M δ c₀ q₁ q₂ M_f_out : ℝ} {f₀ : ℂ}
    {f h : ℂ → ℂ} {k : ℕ → ℕ} {n : ℕ}
    (hφ_lt_φ' : φ ≤ φ') (hR'R : R' ≤ R) (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2)
    (h1Mδ : 1 + M * (δ / 2) < R') (hM0 : 0 < M) (hM14 : M ≤ 1 / 4)
    (hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ')) (hδ0 : 0 < δ) (hδpi4 : δ < Real.pi / 4)
    (hn3 : 3 ≤ n) (hn_big : 1 / (n : ℝ) < M * δ / 4) (hc₀_pos : 0 < c₀)
    (hq₁_def : q₁ = 1 - c₀ * Real.sqrt (Real.sin (δ / 2)))
    (hq₁_nn : 0 ≤ q₁) (hq₂_nn : 0 ≤ q₂) (hMf_nn : 0 ≤ M_f_out)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (hh : DifferentiableOn ℂ h (deltaDomain φ R))
    (hMf_out : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.re ≤ Real.cos δ}, ‖f w‖ ≤ M_f_out)
    (hq₂_bd : ∀ w ∈ Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.re ≤ Real.cos δ}, ‖h w‖ ≤ q₂)
    (hh_contr : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < 4 * δ →
      ‖h w‖ ≤ 1 - c₀ * Real.sqrt ‖1 - w‖ ∧ ‖f w‖ ≤ ‖f₀‖ + 1) :
    ‖tentRemainder f h M δ k n‖ ≤
      (2 * Real.pi) * M_f_out * ((n : ℝ) * q₂ ^ k n) +
        δ * (3 * (‖f₀‖ + 1)) * ((n : ℝ) * q₁ ^ k n) := by
  have hsub_dom : deltaDomain φ' R' ⊆ deltaDomain φ R := deltaDomain_mono hφ_lt_φ' hR'R
  have htent := delta_tent_ramp_mem_and_norm hφ'0 hφ'π h1Mδ hM0 hMcot hδ0 hδpi4 hn3 hn_big
  let rMid : ℝ := tentMid M δ n
  let αRamp : ℝ := tentSlope M δ n
  have hα_pos : 0 < αRamp := by
    have hM_half : 1 / (n : ℝ) < M * (δ / 2) := by
      have hhalf : M * (δ / 2) = M * δ / 2 := by ring
      linarith [hn_big, hhalf, show 0 < M * δ by positivity]
    have hrMid1 : 1 < rMid := by dsimp only [rMid, tentMid]; linarith
    exact div_pos (sub_pos.mpr hrMid1) (half_pos hδ0)
  have hα_le_M : αRamp ≤ M := by
    have hrMid_diff : rMid - 1 ≤ M * (δ / 2) := by
      dsimp only [rMid, tentMid]; linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    calc αRamp = (rMid - 1) / (δ / 2) := rfl
      _ ≤ (M * (δ / 2)) / (δ / 2) := div_le_div_of_nonneg_right hrMid_diff (half_pos hδ0).le
      _ = M := by field_simp [hδ0.ne']
  have hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R := fun θ hθ ↦
    hsub_dom (htent.1 θ hθ).2.2
  have hr_mid : tentRadius M δ n (δ / 2) = rMid := by
    rw [tentRadius_of_abs_le_half (by rw [abs_of_pos (half_pos hδ0)])]
    rw [abs_of_pos (half_pos hδ0)]; rfl
  have hr_neg_δ : tentRadius M δ n (-δ) = 1 :=
    tentRadius_of_delta_le_abs hδ0 (by rw [abs_neg, abs_of_pos hδ0])
  have hI0 : ‖∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ‖ ≤
      (-δ - -Real.pi) * (M_f_out * q₂ ^ k n) := by
    have hraw := delta_tent_outer_arc_bound (A := -Real.pi) (B := -δ) (n := n) (k := k n)
      (by linarith [hδpi4, Real.pi_pos]) le_rfl (by linarith) hδ0
      (hδpi4.trans (by linarith [Real.pi_pos]))
      (fun θ hθ ↦ by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
      hf hh hMf_out hq₂_bd hr_mem
      (fun θ hθ ↦ tentRadius_of_delta_le_abs hδ0
        (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]))
      hMf_nn
    simpa only [tentIntegrand, Complex.ofReal_zero] using hraw
  have hI5 : ‖∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ‖ ≤
      (Real.pi - δ) * (M_f_out * q₂ ^ k n) := by
    have hraw := delta_tent_outer_arc_bound (A := δ) (B := Real.pi) (n := n) (k := k n)
      (by linarith [hδpi4, Real.pi_pos]) (by linarith) le_rfl hδ0
      (hδpi4.trans (by linarith [Real.pi_pos]))
      (fun θ hθ ↦ by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
      hf hh hMf_out hq₂_bd hr_mem
      (fun θ hθ ↦ tentRadius_of_delta_le_abs hδ0
        (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]))
      hMf_nn
    simpa only [tentIntegrand, Complex.ofReal_zero] using hraw
  have hramp_bd : ∀ θ : ℝ, δ / 2 ≤ |θ| → |θ| ≤ δ →
      ‖f ((tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ ‖f₀‖ + 1 ∧
      ‖h ((tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ q₁ := fun θ h1 h2 ↦ by
    have ht2 := htent.2 θ h1 h2
    have hsin_le : Real.sin (δ / 2) ≤
        ‖1 - (tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ := ht2.2.2.1
    have hnorm_le :
        ‖1 - (tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ (M / 2 + 1) * δ :=
      ht2.2.2.2
    have hM_le2 : M / 2 + 1 ≤ 2 := by linarith only [hM14]
    have hdist : ‖1 - (tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ < 4 * δ :=
      hnorm_le.trans_lt (by linarith only [mul_le_mul_of_nonneg_right hM_le2 hδ0.le, hδ0])
    have hθ_pi : θ ∈ Set.Icc (-Real.pi) Real.pi := by
      rcases abs_le.mp h2 with ⟨hl, hr⟩
      exact ⟨by linarith [hl, hδpi4, Real.pi_pos], by linarith [hr, hδpi4, Real.pi_pos]⟩
    have hc := hh_contr _ (hr_mem θ hθ_pi) hdist
    have hsqrt_le : Real.sqrt (Real.sin (δ / 2)) ≤
        Real.sqrt ‖1 - (tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
      Real.sqrt_le_sqrt hsin_le
    have hmul := mul_le_mul_of_nonneg_left hsqrt_le hc₀_pos.le
    refine ⟨hc.2, ?_⟩
    rw [hq₁_def]
    exact hc.1.trans (by linarith only [hmul])
  have hf_ramp_neg : ∀ θ ∈ Set.Icc (-δ) (-(δ / 2)),
      ‖f ((tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ ‖f₀‖ + 1 := fun θ hθ ↦
    (hramp_bd θ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
      (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])).1
  have hh_ramp_neg : ∀ θ ∈ Set.Icc (-δ) (-(δ / 2)),
      ‖h ((tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ q₁ := fun θ hθ ↦
    (hramp_bd θ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
      (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])).2
  have hf_ramp_pos : ∀ θ ∈ Set.Icc (δ / 2) δ,
      ‖f ((tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ ‖f₀‖ + 1 := fun θ hθ ↦
    (hramp_bd θ (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
      (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2])).1
  have hh_ramp_pos : ∀ θ ∈ Set.Icc (δ / 2) δ,
      ‖h ((tentRadius M δ n θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ q₁ := fun θ hθ ↦
    (hramp_bd θ (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
      (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2])).2
  have hI1 : ‖∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ‖ ≤
      (-(δ / 2) - -δ) * (3 * (‖f₀‖ + 1) * q₁ ^ k n) :=
    delta_tent_ramp_arc_bound (A := -δ) (B := -(δ / 2)) (s := αRamp) (n := n)
      (k := k n) (by linarith) (by linarith [hδpi4, Real.pi_pos]) (by linarith [Real.pi_pos, hδ0])
      hM0 hM14 hδpi4 hf hh hr_mem
      (fun θ hθ ↦ by
        rw [hr_neg_δ]
        have h1 : δ / 2 ≤ |θ| := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
        have h2 : |θ| ≤ δ := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]
        rw [tentRadius_of_half_le_abs_le hδ0 h1 h2, abs_of_nonpos (by linarith [hθ.2])]
        dsimp only [αRamp]; ring)
      (by rw [abs_of_pos hα_pos]; exact hα_le_M)
      (fun θ hθ ↦
        let ht2 := htent.2 θ (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2])
          (by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1])
        ⟨ht2.1, ht2.2.1⟩)
      hf_ramp_neg hh_ramp_neg (by positivity) hq₁_nn
  have hI4 : ‖∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ‖ ≤
      (δ - δ / 2) * (3 * (‖f₀‖ + 1) * q₁ ^ k n) :=
    delta_tent_ramp_arc_bound (A := δ / 2) (B := δ) (s := -αRamp) (n := n)
      (k := k n) (by linarith) (by linarith [Real.pi_pos, hδ0]) (by linarith [hδpi4, Real.pi_pos])
      hM0 hM14 hδpi4 hf hh hr_mem
      (fun θ hθ ↦ by
        rw [hr_mid]
        have h1 : δ / 2 ≤ |θ| := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
        have h2 : |θ| ≤ δ := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
        rw [tentRadius_of_half_le_abs_le hδ0 h1 h2, abs_of_nonneg (by linarith [hθ.1])]
        have hmul : tentSlope M δ n * (δ / 2) = tentMid M δ n - 1 := tentSlope_mul_half hδ0.ne'
        calc 1 + tentSlope M δ n * (δ - θ)
            = 1 + tentSlope M δ n * (δ / 2) + (-tentSlope M δ n) * (θ - δ / 2) := by ring
          _ = rMid + -αRamp * (θ - δ / 2) := by
              rw [hmul]; dsimp only [rMid, αRamp]; ring)
      (by rw [abs_neg, abs_of_pos hα_pos]; exact hα_le_M)
      (fun θ hθ ↦
        let ht2 := htent.2 θ (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1])
          (by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2])
        ⟨ht2.1, ht2.2.1⟩)
      hf_ramp_pos hh_ramp_pos (by positivity) hq₁_nn
  dsimp only [tentRemainder]
  rw [norm_mul, Complex.norm_natCast]
  have hsum_norm :
      ‖(∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ) +
          (∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ) +
          (∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ) +
          (∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ)‖ ≤
        ‖∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ‖ +
          ‖∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ‖ +
          ‖∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ‖ +
          ‖∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ‖ :=
    (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  have hsum_le :
      ‖∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ‖ +
        ‖∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ‖ +
        ‖∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ‖ +
        ‖∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ‖ ≤
      (2 * Real.pi) * (M_f_out * q₂ ^ k n) + δ * (3 * (‖f₀‖ + 1) * q₁ ^ k n) := by
    have h05 : ((-δ - -Real.pi) + (Real.pi - δ)) * (M_f_out * q₂ ^ k n) ≤
        (2 * Real.pi) * (M_f_out * q₂ ^ k n) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hMf_nn (pow_nonneg hq₂_nn _))
    have h14 : ((-(δ / 2) - -δ) + (δ - δ / 2)) * (3 * (‖f₀‖ + 1) * q₁ ^ k n) =
        δ * (3 * (‖f₀‖ + 1) * q₁ ^ k n) := by ring
    linarith
  calc (n : ℝ) *
          ‖(∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ) +
              (∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ) +
              (∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ) +
              (∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ)‖
      ≤ (n : ℝ) * ((2 * Real.pi) * (M_f_out * q₂ ^ k n) +
          δ * (3 * (‖f₀‖ + 1) * q₁ ^ k n)) :=
        mul_le_mul_of_nonneg_left (hsum_norm.trans hsum_le) (Nat.cast_nonneg _)
    _ = (2 * Real.pi) * M_f_out * ((n : ℝ) * q₂ ^ k n) +
        δ * (3 * (‖f₀‖ + 1)) * ((n : ℝ) * q₁ ^ k n) := by ring

private lemma delta_tent_cauchy_decomp {φ R φ' R' M δ : ℝ} {f h : ℂ → ℂ} {k : ℕ → ℕ} {n : ℕ}
    (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R)
    (hφ_lt_φ' : φ ≤ φ') (hR'R : R' ≤ R) (hφ'0 : 0 < φ') (hφ'π : φ' < Real.pi / 2)
    (h1Mδ : 1 + M * (δ / 2) < R') (hM0 : 0 < M)
    (hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ')) (hδ0 : 0 < δ) (hδpi4 : δ < Real.pi / 4)
    (hn3 : 3 ≤ n) (hn_big : 1 / (n : ℝ) < M * δ / 4)
    (hf : DifferentiableOn ℂ f (deltaDomain φ R)) (hh : DifferentiableOn ℂ h (deltaDomain φ R)) :
    (n : ℂ) * (iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ)) =
      (2 * Real.pi * Complex.I)⁻¹ *
        (tentInnerBranch f h M δ k (-1) n + tentInnerBranch f h M δ k 1 n +
          tentRemainder f h M δ k n) := by
  have hsub_dom : deltaDomain φ' R' ⊆ deltaDomain φ R := deltaDomain_mono hφ_lt_φ' hR'R
  have htent := delta_tent_ramp_mem_and_norm hφ'0 hφ'π h1Mδ hM0 hMcot hδ0 hδpi4 hn3 hn_big
  let rMid : ℝ := tentMid M δ n
  let αRamp : ℝ := tentSlope M δ n
  let r : ℝ → ℝ := tentRadius M δ n
  let ϑ : Fin 7 → ℝ := ![-Real.pi, -δ, -(δ / 2), 0, δ / 2, δ, Real.pi]
  let slope : Fin 6 → ℝ := ![0, αRamp, -M, M, -αRamp, 0]
  have hϑ_mono : Monotone ϑ := Fin.monotone_iff_le_succ.mpr fun j ↦ by
    fin_cases j <;> simp [ϑ] <;> linarith [hδ0, hδpi4, Real.pi_pos]
  have hr_per : r (-Real.pi) = r Real.pi := by dsimp only [r, tentRadius]; rw [abs_neg]
  have hr_mem : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      0 < r θ ∧ (r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ deltaDomain φ R := fun θ hθ ↦ by
    have ht := htent.1 θ hθ
    refine ⟨?_, hsub_dom ht.2.2⟩
    have hhalf : (1 / 2 : ℝ) < r θ := by
      dsimp only [r, tentRadius, tentSlope, tentMid]
      exact ht.1
    linarith
  have hr_mid : r (δ / 2) = rMid := by
    dsimp only [r, rMid, tentMid]
    rw [tentRadius_of_abs_le_half (by rw [abs_of_pos (half_pos hδ0)]), abs_of_pos (half_pos hδ0)]
  have hr_neg_mid : r (-(δ / 2)) = rMid := by
    dsimp only [r, rMid, tentMid]
    rw [tentRadius_of_abs_le_half (by rw [abs_neg, abs_of_pos (half_pos hδ0)]),
      abs_neg, abs_of_pos (half_pos hδ0)]
  have hr_neg_δ : r (-δ) = 1 :=
    tentRadius_of_delta_le_abs hδ0 (by rw [abs_neg, abs_of_pos hδ0])
  have hr_δ : r δ = 1 :=
    tentRadius_of_delta_le_abs hδ0 (by rw [abs_of_pos hδ0])
  have hr_zero : r 0 = 1 - 1 / (n : ℝ) := by
    dsimp only [r]
    rw [tentRadius_of_abs_le_half (by rw [abs_zero]; exact (half_pos hδ0).le), abs_zero, mul_zero,
      add_zero]
  have hr_aff : ∀ j : Fin 6, ∀ θ ∈ Set.Icc (ϑ j.castSucc) (ϑ j.succ),
      r θ = r (ϑ j.castSucc) + slope j * (θ - ϑ j.castSucc) := by
    intro j θ hθ
    fin_cases j <;> dsimp [ϑ, slope] at hθ ⊢
    · have hpi_ge : δ ≤ |-Real.pi| := by
        rw [abs_neg, abs_of_pos Real.pi_pos]; linarith [hδpi4, Real.pi_pos]
      have hge_δ : δ ≤ |θ| := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
      dsimp only [r]
      rw [tentRadius_of_delta_le_abs hδ0 hge_δ, tentRadius_of_delta_le_abs hδ0 hpi_ge, zero_mul,
        add_zero]
    · rw [hr_neg_δ]
      have h1 : δ / 2 ≤ |θ| := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
      have h2 : |θ| ≤ δ := by rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.1]
      dsimp only [r]
      rw [tentRadius_of_half_le_abs_le hδ0 h1 h2, abs_of_nonpos (by linarith [hθ.2])]
      dsimp only [αRamp]; ring
    · rw [hr_neg_mid]
      have h1 : |θ| ≤ δ / 2 := abs_le.mpr ⟨hθ.1, by linarith [hθ.2, hδ0]⟩
      dsimp only [r]
      rw [tentRadius_of_abs_le_half h1, abs_of_nonpos hθ.2]
      dsimp only [rMid, tentMid]; ring
    · rw [hr_zero]
      have h1 : |θ| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hθ.1, hδ0], hθ.2⟩
      dsimp only [r]
      rw [tentRadius_of_abs_le_half h1, abs_of_nonneg hθ.1]; ring
    · rw [hr_mid]
      have h1 : δ / 2 ≤ |θ| := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
      have h2 : |θ| ≤ δ := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.2]
      dsimp only [r]
      rw [tentRadius_of_half_le_abs_le hδ0 h1 h2, abs_of_nonneg (by linarith [hθ.1])]
      have hmul : tentSlope M δ n * (δ / 2) = tentMid M δ n - 1 := tentSlope_mul_half hδ0.ne'
      calc 1 + tentSlope M δ n * (δ - θ)
          = 1 + tentSlope M δ n * (δ / 2) + (-tentSlope M δ n) * (θ - δ / 2) := by ring
        _ = rMid + -αRamp * (θ - δ / 2) := by
            rw [hmul]; dsimp only [rMid, αRamp]; ring
    · rw [hr_δ]
      have hge_δ : δ ≤ |θ| := by rw [abs_of_nonneg (by linarith [hθ.1])]; linarith [hθ.1]
      dsimp only [r]
      rw [tentRadius_of_delta_le_abs hδ0 hge_δ, zero_mul, add_zero]
  have hcauchy := deltaDomain_iteratedDeriv_div_factorial_eq_polar_integral
    hφ0 hφπ hR (hf.mul (hh.pow (k n))) n hϑ_mono rfl (by simp [ϑ, Fin.last])
    hr_per hr_mem hr_aff
  have h2_eq : ∫ θ in (-(δ / 2))..0,
        ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
          ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        ((((-M : ℝ) : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(δ / 2),
        ((f (((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ) *
              Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) *
            h (((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ) *
              Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) ^ k n) /
          (((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ) *
            Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
        ((((-1 * M : ℝ) : ℂ) +
            Complex.I * ((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ)) *
          Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) := by
    have hcongr : ∫ θ in (-(δ / 2))..0,
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          ((((-M : ℝ) : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ∫ θ in (-(δ / 2))..0,
          ((f (((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ) *
                Complex.exp ((θ : ℂ) * Complex.I)) *
              h (((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ) *
                Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            (((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ) *
              Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          ((((-1 * M : ℝ) : ℂ) + Complex.I * ((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ)) *
            Complex.exp ((θ : ℂ) * Complex.I)) := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have h1 : |θ| ≤ δ / 2 := abs_le.mpr ⟨hθ.1, by linarith [hθ.2, hδ0]⟩
      have hr_in : r θ = 1 - 1 / (n : ℝ) + M * |θ| := tentRadius_of_abs_le_half h1
      rw [hr_in]; norm_num
    rw [hcongr]
    have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := δ / 2)
      (f := fun θ ↦
        ((f (((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            h (((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
          (((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ) *
            Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        ((((-1 * M : ℝ) : ℂ) + Complex.I * ((1 - 1 / (n : ℝ) + M * |θ| : ℝ) : ℂ)) *
          Complex.exp ((θ : ℂ) * Complex.I)))).symm
    simpa only [neg_zero, neg_one_mul] using hcomp
  have h3_eq : ∫ θ in (0 : ℝ)..(δ / 2),
        ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
          ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        (((M : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ∫ θ in (0 : ℝ)..(δ / 2),
        ((f (((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ) *
              Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) *
            h (((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ) *
              Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) ^ k n) /
          (((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ) *
            Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
        ((((1 * M : ℝ) : ℂ) +
            Complex.I * ((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ)) *
          Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at hθ
    have h1 : |θ| ≤ δ / 2 := abs_le.mpr ⟨by linarith [hθ.1, hδ0], hθ.2⟩
    have hr_in : r θ = 1 - 1 / (n : ℝ) + M * |θ| := tentRadius_of_abs_le_half h1
    rw [hr_in]; simp [one_mul]
  simp only [Pi.mul_apply, Pi.pow_apply] at hcauchy
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbneg : tentInnerBranch f h M δ k (-1) n / (n : ℂ) =
      ∫ θ in (0 : ℝ)..(δ / 2),
        ((f (((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ) *
              Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) *
            h (((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ) *
              Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) ^ k n) /
          (((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ) *
            Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
        ((((-1 * M : ℝ) : ℂ) +
            Complex.I * ((1 - 1 / (n : ℝ) + M * |-1 * θ| : ℝ) : ℂ)) *
          Complex.exp (((-1 * θ : ℝ) : ℂ) * Complex.I)) := by
    rw [tentInnerBranch, mul_div_cancel_left₀ _ hn_ne]
  have hbpos : tentInnerBranch f h M δ k 1 n / (n : ℂ) =
      ∫ θ in (0 : ℝ)..(δ / 2),
        ((f (((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ) *
              Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) *
            h (((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ) *
              Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) ^ k n) /
          (((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ) *
            Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) ^ (n + 1)) *
        ((((1 * M : ℝ) : ℂ) +
            Complex.I * ((1 - 1 / (n : ℝ) + M * |1 * θ| : ℝ) : ℂ)) *
          Complex.exp (((1 * θ : ℝ) : ℂ) * Complex.I)) := by
    rw [tentInnerBranch, mul_div_cancel_left₀ _ hn_ne]
  have hsum_split : (∑ j : Fin 6, ∫ θ in ϑ j.castSucc..ϑ j.succ,
        ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
          ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
        (((slope j : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
      (∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ) +
      (∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ) +
      (tentInnerBranch f h M δ k (-1) n / (n : ℂ)) +
      (tentInnerBranch f h M δ k 1 n / (n : ℂ)) +
      (∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ) +
      (∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ) := by
    have h0 : (∫ θ in ϑ (Fin.castSucc 0)..ϑ (Fin.succ 0),
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope 0 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (-Real.pi)..(-δ), tentIntegrand f h M δ n (k n) 0 θ := rfl
    have h1 : (∫ θ in ϑ (Fin.castSucc 1)..ϑ (Fin.succ 1),
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope 1 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (-δ)..(-(δ / 2)), tentIntegrand f h M δ n (k n) αRamp θ := rfl
    have h2 : (∫ θ in ϑ (Fin.castSucc 2)..ϑ (Fin.succ 2),
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope 2 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
        tentInnerBranch f h M δ k (-1) n / (n : ℂ) := h2_eq.trans hbneg.symm
    have h3 : (∫ θ in ϑ (Fin.castSucc 3)..ϑ (Fin.succ 3),
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope 3 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
        tentInnerBranch f h M δ k 1 n / (n : ℂ) := h3_eq.trans hbpos.symm
    have h4 : (∫ θ in ϑ (Fin.castSucc 4)..ϑ (Fin.succ 4),
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope 4 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in (δ / 2)..δ, tentIntegrand f h M δ n (k n) (-αRamp) θ := rfl
    have h5 : (∫ θ in ϑ (Fin.castSucc 5)..ϑ (Fin.succ 5),
          ((f ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
              h ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ k n) /
            ((r θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) ^ (n + 1)) *
          (((slope 5 : ℂ) + Complex.I * (r θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I))) =
        ∫ θ in δ..Real.pi, tentIntegrand f h M δ n (k n) 0 θ := rfl
    rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  change iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ) = _ at hcauchy
  rw [hcauchy, hsum_split]
  dsimp only [tentRemainder, αRamp]
  field_simp [hn_ne]
  ring

private lemma isEquivalent_coeff_critical_pow_of_deltaDomain_one
    {φ R h_half : ℝ} (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2) (hR : 1 < R) (hh_pos : 0 < h_half)
    {f₀ : ℂ} (hf₀ : f₀ ≠ 0) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (deltaDomain φ R))
    (hh : DifferentiableOn ℂ h (deltaDomain φ R))
    (hh_circle : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ‖h z‖ < 1)
    (hf_lim : Tendsto f (𝓝[deltaDomain φ R] 1) (𝓝 f₀))
    (hh_exp : (fun z : ℂ ↦ h z - (1 - (h_half : ℂ) * (1 - z) ^ (1 / 2 : ℂ)))
      =O[𝓝[deltaDomain φ R] 1] (fun z : ℂ ↦ ‖1 - z‖))
    {k : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x)) :
    (fun n : ℕ ↦ iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ)) ~[atTop]
      (fun n : ℕ ↦ f₀ * ((rayleighHalfDensity (h_half * x) /
        ((n : ℝ) * Real.Gamma (1 / 2)) : ℝ) : ℂ)) := by
  let φ' : ℝ := (φ + Real.pi / 2) / 2
  have hφ_lt_φ' : φ < φ' := by dsimp only [φ']; linarith
  have hφ'0 : 0 < φ' := hφ0.trans hφ_lt_φ'
  have hφ'π : φ' < Real.pi / 2 := by dsimp only [φ']; linarith
  have hφ'π' : φ' < Real.pi := hφ'π.trans (half_lt_self Real.pi_pos)
  let R' : ℝ := min ((1 + R) / 2) (3 / 2)
  have hR'1 : 1 < R' := lt_min (by linarith) (by norm_num)
  have hR'R : R' < R := (min_le_left _ _).trans_lt (by linarith)
  have hR'32 : R' ≤ 3 / 2 := min_le_right _ _
  have hsub_dom : deltaDomain φ' R' ⊆ deltaDomain φ R := deltaDomain_mono hφ_lt_φ'.le hR'R.le
  have hsin_pos : 0 < Real.sin φ' := Real.sin_pos_of_pos_of_lt_pi hφ'0 hφ'π'
  have hcos_pos : 0 < Real.cos φ' := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'π⟩
  let M : ℝ := (1 / 4) * min 1 (Real.cos φ' / Real.sin φ')
  have hM0 : 0 < M := mul_pos (by norm_num) (lt_min zero_lt_one (div_pos hcos_pos hsin_pos))
  have hM14 : M ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_eq
    (mul_one _)
  have hMcot : M ≤ (1 / 4) * (Real.cos φ' / Real.sin φ') :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  let s_sin : ℝ := Real.sin (φ / 2)
  have hs_sin_pos : 0 < s_sin :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hφ0) (by linarith [hφπ, Real.pi_pos])
  let c₀ : ℝ := (1 / 2) * h_half * s_sin
  have hc₀_pos : 0 < c₀ := by positivity
  obtain ⟨C_E, hCE_pos, hE_ev⟩ := hh_exp.exists_pos
  have hE_ev' : ∀ᶠ z in 𝓝[deltaDomain φ R] 1,
      ‖h z - (1 - (h_half : ℂ) * (1 - z) ^ (1 / 2 : ℂ))‖ ≤ C_E * ‖1 - z‖ := by
    filter_upwards [hE_ev.bound] with z hz
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hz
  have hf_ev : ∀ᶠ z in 𝓝[deltaDomain φ R] 1, ‖f z‖ ≤ ‖f₀‖ + 1 := by
    filter_upwards [hf_lim.eventually (Metric.ball_mem_nhds f₀ zero_lt_one)] with z hz
    rw [dist_eq_norm] at hz
    calc ‖f z‖ ≤ ‖f₀‖ + ‖f z - f₀‖ := by simpa using norm_add_le f₀ (f z - f₀)
      _ ≤ ‖f₀‖ + 1 := by linarith
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hE_ev' hf_ev
  obtain ⟨δ_E, hδE_pos, hδE_bd⟩ := hE_ev'
  obtain ⟨δ_f, hδf_pos, hδf_bd⟩ := hf_ev
  let δ_cap : ℝ := min ((min (1 / 2) (s_sin / 2)) / h_half) (h_half * s_sin / (4 * C_E))
  have hδ_cap_pos : 0 < δ_cap := by positivity
  let δ : ℝ := min (min (Real.pi / 5) ((R' - 1) / (2 * M)))
    (min ((min δ_E δ_f) / 4) (min (δ_cap ^ 2 / 4) (1 / (4 * c₀ ^ 2))))
  have hδ0 : 0 < δ := by positivity
  have hδpi4 : δ < Real.pi / 4 := by
    have hle : δ ≤ Real.pi / 5 := (min_le_left _ _).trans (min_le_left _ _)
    linarith [Real.pi_pos]
  have h1Mδ : 1 + M * (δ / 2) < R' := by
    have h1 : δ ≤ (R' - 1) / (2 * M) := (min_le_left _ _).trans (min_le_right _ _)
    have hMδ_le : M * δ ≤ (R' - 1) / 2 := by
      calc M * δ ≤ M * ((R' - 1) / (2 * M)) := mul_le_mul_of_nonneg_left h1 hM0.le
        _ = (R' - 1) / 2 := by field_simp [hM0.ne']
    linarith [hR'1]
  have h4δ_E : 4 * δ ≤ δ_E := by
    have hle : δ ≤ (min δ_E δ_f) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [min_le_left δ_E δ_f]
  have h4δ_f : 4 * δ ≤ δ_f := by
    have hle : δ ≤ (min δ_E δ_f) / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [min_le_right δ_E δ_f]
  have h4δ_cap : 4 * δ ≤ δ_cap ^ 2 := by
    have hle : δ ≤ δ_cap ^ 2 / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hc₀_δ : 4 * c₀ ^ 2 * δ ≤ 1 := by
    have hle : δ ≤ 1 / (4 * c₀ ^ 2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    calc 4 * c₀ ^ 2 * δ ≤ 4 * c₀ ^ 2 * (1 / (4 * c₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 := by field_simp [hc₀_pos.ne']
  have h4δ_bd : (M + 1) * (M * δ / 4 + δ / 2) < 4 * δ := by
    have hM_mul : (M + 1) * (M / 4 + 1 / 2) ≤ (1 / 4 + 1 : ℝ) * ((1 / 4 : ℝ) / 4 + 1 / 2) := by
      refine mul_le_mul (by linarith only [hM14]) (by linarith only [hM14]) (by positivity)
        (by positivity)
    calc (M + 1) * (M * δ / 4 + δ / 2) = ((M + 1) * (M / 4 + 1 / 2)) * δ := by ring
      _ ≤ ((1 / 4 + 1 : ℝ) * ((1 / 4 : ℝ) / 4 + 1 / 2)) * δ :=
          mul_le_mul_of_nonneg_right hM_mul hδ0.le
      _ < 4 * δ := by linarith only [hδ0]
  have hE_bd' : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < 4 * δ →
      ‖h w - (1 - (h_half : ℂ) * (1 - w) ^ (1 / 2 : ℂ))‖ ≤ C_E * ‖1 - w‖ := fun w hw hdist ↦
    hδE_bd (by rw [dist_eq_norm, norm_sub_rev]; exact hdist.trans_le h4δ_E) hw
  have hh_contr : ∀ w ∈ deltaDomain φ R, ‖1 - w‖ < 4 * δ →
      ‖h w‖ ≤ 1 - c₀ * Real.sqrt ‖1 - w‖ ∧ ‖h w‖ ≤ 1 ∧ ‖f w‖ ≤ ‖f₀‖ + 1 :=
    fun w hw hdist ↦ delta_tent_contraction hφ0 hφπ hh_pos hCE_pos h4δ_E h4δ_f h4δ_cap
      hδ_cap_pos le_rfl hδE_bd hδf_bd hw hdist
  let K_out : Set ℂ := Metric.sphere (0 : ℂ) 1 ∩ {w : ℂ | w.re ≤ Real.cos δ}
  have hKout_cpt : IsCompact K_out :=
    (isCompact_sphere 0 1).inter_right (isClosed_le Complex.continuous_re continuous_const)
  have hcosδ_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ0.le, by linarith [hδpi4]⟩ hδ0
  have hKout_sub : K_out ⊆ deltaDomain φ R := fun w hw ↦ by
    have hw_ne1 : w ≠ 1 := fun h1 ↦ by subst h1; have hw2 := hw.2; simp at hw2; linarith
    exact hsub_dom <|
      closedBall_sdiff_one_subset_deltaDomain hφ'π hR'1
        ⟨Metric.sphere_subset_closedBall hw.1, hw_ne1⟩
  obtain ⟨q₂, hq₂_nn, hq₂_lt, hq₂_bd⟩ : ∃ q₂ : ℝ, 0 ≤ q₂ ∧ q₂ < 1 ∧ ∀ w ∈ K_out, ‖h w‖ ≤ q₂ := by
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, zero_lt_one, fun w hw ↦ by simp [hemp] at hw⟩
    · obtain ⟨w₀, hw₀_mem, hw₀_max⟩ :=
        hKout_cpt.exists_isMaxOn hne (hh.continuousOn.norm.mono hKout_sub)
      have hw₀_norm : ‖w₀‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hw₀_mem.1
      have hw₀_ne1 : w₀ ≠ 1 := fun h1 ↦ by subst h1; have hw2 := hw₀_mem.2; simp at hw2; linarith
      exact ⟨‖h w₀‖, norm_nonneg _, hh_circle w₀ hw₀_norm hw₀_ne1, fun w hw ↦ hw₀_max hw⟩
  obtain ⟨M_f_out, hMf_nn, hMf_out⟩ : ∃ M_f : ℝ, 0 ≤ M_f ∧ ∀ w ∈ K_out, ‖f w‖ ≤ M_f := by
    rcases K_out.eq_empty_or_nonempty with hemp | hne
    · exact ⟨0, le_rfl, fun w hw ↦ by simp [hemp] at hw⟩
    · obtain ⟨w₀, _, hw₀_max⟩ :=
        hKout_cpt.exists_isMaxOn hne (hf.continuousOn.norm.mono hKout_sub)
      exact ⟨‖f w₀‖, norm_nonneg _, fun w hw ↦ hw₀_max hw⟩
  let q₁ : ℝ := 1 - c₀ * Real.sqrt (Real.sin (δ / 2))
  have hsin_d2_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ0) (by linarith [hδpi4, Real.pi_pos])
  have hq₁_lt : q₁ < 1 := by
    dsimp only [q₁]; linarith [mul_pos hc₀_pos (Real.sqrt_pos.mpr hsin_d2_pos)]
  have hq₁_nn : 0 ≤ q₁ := by
    have hle1 : Real.sin (δ / 2) ≤ δ / 2 := Real.sin_le (half_pos hδ0).le
    have hle2 : c₀ ^ 2 * Real.sin (δ / 2) ≤ 1 := by
      calc c₀ ^ 2 * Real.sin (δ / 2) ≤ c₀ ^ 2 * δ :=
            mul_le_mul_of_nonneg_left (hle1.trans (half_le_self hδ0.le)) (sq_nonneg _)
        _ ≤ 4 * c₀ ^ 2 * δ := by linarith [mul_nonneg (sq_nonneg c₀) hδ0.le]
        _ ≤ 1 := hc₀_δ
    have hsqrt_le : c₀ * Real.sqrt (Real.sin (δ / 2)) ≤ 1 := by
      nlinarith [Real.sq_sqrt hsin_d2_pos.le,
        mul_nonneg hc₀_pos.le (Real.sqrt_nonneg (Real.sin (δ / 2)))]
    dsimp only [q₁]; linarith
  let L : ℂ := f₀ * ((rayleighHalfDensity (h_half * x) / Real.Gamma (1 / 2) : ℝ) : ℂ)
  have hL_ne : L ≠ 0 := by
    have hray_pos : 0 < rayleighHalfDensity (h_half * x) :=
      rayleighHalfDensity_pos (mul_pos hh_pos hx)
    have hgam_pos : 0 < Real.Gamma (1 / 2) := by rw [Real.Gamma_one_half_eq]; positivity
    exact mul_ne_zero hf₀ (Complex.ofReal_ne_zero.mpr (div_pos hray_pos hgam_pos).ne')
  have hev_setup : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ 1 / (n : ℝ) < M * δ / 4 :=
    (eventually_ge_atTop 3).and
      ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (by positivity : 0 < M * δ / 4)))
  have hinner_pos := delta_tent_inner_branch_tendsto hφ0 hφ_lt_φ' hφ'0 hφ'π hR'R h1Mδ hR'32
    hM0 hMcot hδ0 hδpi4 h4δ_bd hx hCE_pos hf hh hf_lim hE_bd'
    (fun w hw hd ↦ ⟨(hh_contr w hw hd).2.1, (hh_contr w hw hd).2.2⟩) hk (s_sgn := 1) (Or.inl rfl)
  have hinner_neg := delta_tent_inner_branch_tendsto hφ0 hφ_lt_φ' hφ'0 hφ'π hR'R h1Mδ hR'32
    hM0 hMcot hδ0 hδpi4 h4δ_bd hx hCE_pos hf hh hf_lim hE_bd'
    (fun w hw hd ↦ ⟨(hh_contr w hw hd).2.1, (hh_contr w hw hd).2.2⟩) hk (s_sgn := -1) (Or.inr rfl)
  have hrem_tend : Tendsto (tentRemainder f h M δ k) atTop (𝓝 0) := by
    have hq2_zero := tendsto_nat_mul_rpow_sqrt_zero hq₂_nn hq₂_lt hx hk
    have hq1_zero := tendsto_nat_mul_rpow_sqrt_zero hq₁_nn hq₁_lt hx hk
    have hbd_tend : Tendsto (fun n : ℕ ↦
        (2 * Real.pi) * M_f_out * ((n : ℝ) * q₂ ^ k n) +
        δ * (3 * (‖f₀‖ + 1)) * ((n : ℝ) * q₁ ^ k n)) atTop (𝓝 0) := by
      simpa using (hq2_zero.const_mul _).add (hq1_zero.const_mul _)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_tend
    filter_upwards [hev_setup] with n ⟨hn3, hn_big⟩
    exact delta_tent_rem_norm_le hφ_lt_φ'.le hR'R.le hφ'0 hφ'π h1Mδ hM0 hM14 hMcot hδ0 hδpi4
      hn3 hn_big hc₀_pos rfl hq₁_nn hq₂_nn hMf_nn hf hh hMf_out hq₂_bd
      (fun w hw hd ↦ ⟨(hh_contr w hw hd).1, (hh_contr w hw hd).2.2⟩)
  have hmain_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℂ) * (iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ)) =
        (2 * Real.pi * Complex.I)⁻¹ *
          (tentInnerBranch f h M δ k (-1) n + tentInnerBranch f h M δ k 1 n +
            tentRemainder f h M δ k n) := by
    filter_upwards [hev_setup] with n ⟨hn3, hn_big⟩
    exact delta_tent_cauchy_decomp hφ0 hφπ hR hφ_lt_φ'.le hR'R.le hφ'0 hφ'π h1Mδ hM0 hMcot
      hδ0 hδpi4 hn3 hn_big hf hh
  change Tendsto (tentInnerBranch f h M δ k 1) atTop _ at hinner_pos
  change Tendsto (tentInnerBranch f h M δ k (-1)) atTop _ at hinner_neg
  let K_int_fn : ℝ → ℂ := fun t ↦
    Complex.exp (-rayleighContourPath M t -
        ((h_half * x : ℝ) : ℂ) * (-rayleighContourPath M t) ^ (1 / 2 : ℂ)) *
      rayleighContourDeriv M t
  have hK_int : Integrable K_int_fn := integrable_rayleighContour_integrand hM0 (mul_pos hh_pos hx)
  have hinner_sum : Tendsto (fun n : ℕ ↦
      tentInnerBranch f h M δ k (-1) n + tentInnerBranch f h M δ k 1 n) atTop
      (𝓝 (f₀ * ∫ t : ℝ, K_int_fn t)) := by
    have hneg_pre : Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi (0 : ℝ) := by ext y; simp
    have hint_neg_eq :
        ∫ t in Set.Ioi (0 : ℝ), K_int_fn (-t) = ∫ t in Set.Iio (0 : ℝ), K_int_fn t := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding K_int_fn (Set.Iio (0 : ℝ))
      simpa only [Function.comp_def, hneg_pre] using hmp
    have hint_Ioi_Ici : ∫ t in Set.Ioi (0 : ℝ), K_int_fn t =
        ∫ t in Set.Ici (0 : ℝ), K_int_fn t :=
      MeasureTheory.integral_Ici_eq_integral_Ioi.symm
    have hint_add : (∫ t in Set.Iio (0 : ℝ), K_int_fn t) +
          (∫ t in Set.Ici (0 : ℝ), K_int_fn t) = ∫ t : ℝ, K_int_fn t := by
      rw [← MeasureTheory.setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici
          hK_int.integrableOn hK_int.integrableOn, Set.Iio_union_Ici,
        MeasureTheory.setIntegral_univ]
    have hinner_pos' : Tendsto (tentInnerBranch f h M δ k 1) atTop
        (𝓝 (f₀ * ∫ t in Set.Ioi (0 : ℝ), K_int_fn t)) := by
      simpa only [one_mul] using hinner_pos
    have hinner_neg' : Tendsto (tentInnerBranch f h M δ k (-1)) atTop
        (𝓝 (f₀ * ∫ t in Set.Ioi (0 : ℝ), K_int_fn (-t))) := by
      simpa only [neg_one_mul] using hinner_neg
    have hrhs_eq : (f₀ * ∫ t in Set.Ioi (0 : ℝ), K_int_fn (-t)) +
          (f₀ * ∫ t in Set.Ioi (0 : ℝ), K_int_fn t) =
        f₀ * ∫ t : ℝ, K_int_fn t := by
      calc (f₀ * ∫ t in Set.Ioi (0 : ℝ), K_int_fn (-t)) +
            (f₀ * ∫ t in Set.Ioi (0 : ℝ), K_int_fn t)
          = f₀ * ((∫ t in Set.Ioi (0 : ℝ), K_int_fn (-t)) +
              (∫ t in Set.Ioi (0 : ℝ), K_int_fn t)) := (mul_add _ _ _).symm
        _ = f₀ * ∫ t : ℝ, K_int_fn t := by rw [hint_neg_eq, hint_Ioi_Ici, hint_add]
    exact hrhs_eq ▸ (hinner_neg'.add hinner_pos')
  have hlimit : Tendsto (fun n : ℕ ↦
      (n : ℂ) * (iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ))) atTop (𝓝 L) := by
    have hray := rayleigh_v_contour_integral hM0 (mul_pos hh_pos hx)
    have hL_eq : (2 * Real.pi * Complex.I)⁻¹ * (f₀ * (∫ t : ℝ, K_int_fn t) + 0) = L := by
      calc (2 * Real.pi * Complex.I)⁻¹ * (f₀ * (∫ t : ℝ, K_int_fn t) + 0)
          = f₀ * ((2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, K_int_fn t) := by ring
        _ = L := by dsimp only [K_int_fn, L]; rw [hray]
    have ht := ((hinner_sum.add hrem_tend).const_mul (2 * Real.pi * Complex.I)⁻¹).congr'
      (EventuallyEq.symm hmain_eq)
    simpa only [hL_eq] using ht
  rw [Asymptotics.isEquivalent_iff_tendsto_one ?_]
  · have hdiv : Tendsto (fun n : ℕ ↦
        (iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ)) /
          (f₀ * ((rayleighHalfDensity (h_half * x) /
            ((n : ℝ) * Real.Gamma (1 / 2)) : ℝ) : ℂ))) atTop (𝓝 1) := by
      simpa only [div_self hL_ne] using (hlimit.div_const L).congr'
        ((eventually_ge_atTop 1).mono fun n hn1 ↦ by
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp only [L]
          push_cast; field_simp [hn_ne, hL_ne])
    simpa only [Pi.div_def] using hdiv
  · filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hray_ne : ((rayleighHalfDensity (h_half * x) /
        ((n : ℝ) * Real.Gamma (1 / 2)) : ℝ) : ℂ) ≠ 0 := by
      have hray_pos : 0 < rayleighHalfDensity (h_half * x) :=
        rayleighHalfDensity_pos (mul_pos hh_pos hx)
      have hgam_pos : 0 < Real.Gamma (1 / 2) := by rw [Real.Gamma_one_half_eq]; positivity
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      exact Complex.ofReal_ne_zero.mpr (div_pos hray_pos (mul_pos hn_pos hgam_pos)).ne'
    exact mul_ne_zero hf₀ hray_ne

/-- **Critical large-powers Rayleigh extraction on a $\Delta$-domain.** Let `ρ > 0`,
`0 < φ < π / 2`, `R > 1`, and `h_half > 0`, and let `f, h : ℂ → ℂ` be holomorphic on
`rescaledDeltaDomain ρ φ R` such that `‖h z‖ < 1` on `‖z‖ = ρ` (`z ≠ ρ`), `f z → f₀ ≠ 0` as
`z → ρ` within `rescaledDeltaDomain ρ φ R`, and
`h z = 1 - h_half * (1 - z / ρ)^(1/2) + O(‖1 - z / ρ‖)` as `z → ρ` in
`rescaledDeltaDomain ρ φ R`. If `k : ℕ → ℕ` satisfies `k n / √n → x > 0`, then
`iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / n!` is asymptotic to
`f₀ * ρ⁻ⁿ * r_{1/2}(h_half * x) / (n * Γ(1/2))`. -/
theorem isEquivalent_coeff_critical_pow_of_deltaDomain
    {ρ φ R h_half : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) (hh_pos : 0 < h_half)
    {f₀ : ℂ} (hf₀ : f₀ ≠ 0) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (rescaledDeltaDomain ρ φ R))
    (hh : DifferentiableOn ℂ h (rescaledDeltaDomain ρ φ R))
    (hh_circle : ∀ z : ℂ, ‖z‖ = ρ → z ≠ ρ → ‖h z‖ < 1)
    (hf_lim : Tendsto f (𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)) (𝓝 f₀))
    (hh_exp : (fun z : ℂ ↦ h z - (1 - (h_half : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)))
      =O[𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)] (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖))
    {k : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x)) :
    (fun n : ℕ ↦ iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ)) ~[atTop]
      (fun n : ℕ ↦ f₀ * ((ρ : ℂ) ^ n)⁻¹ *
        ((rayleighHalfDensity (h_half * x) / ((n : ℝ) * Real.Gamma (1 / 2)) : ℝ) : ℂ)) := by
  let f₁ : ℂ → ℂ := fun w ↦ f ((ρ : ℂ) * w)
  let h₁ : ℂ → ℂ := fun w ↦ h ((ρ : ℂ) * w)
  have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hmem_mul : ∀ w : ℂ, w ∈ deltaDomain φ R → (ρ : ℂ) * w ∈ rescaledDeltaDomain ρ φ R := by
    intro w hw
    rw [mem_rescaledDeltaDomain_iff, mul_div_cancel_left₀ _ hρC]
    exact hw
  have hmul_cont : Differentiable ℂ (fun w : ℂ ↦ (ρ : ℂ) * w) :=
    differentiable_id.const_mul (ρ : ℂ)
  have hf₁ : DifferentiableOn ℂ f₁ (deltaDomain φ R) :=
    hf.comp hmul_cont.differentiableOn hmem_mul
  have hh₁ : DifferentiableOn ℂ h₁ (deltaDomain φ R) :=
    hh.comp hmul_cont.differentiableOn hmem_mul
  have hh₁_circle : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → ‖h₁ w‖ < 1 := fun w hw1 hwne1 ↦ by
    apply hh_circle ((ρ : ℂ) * w)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, hw1, mul_one]
    · intro hEq; apply hwne1
      calc w = ((ρ : ℂ) * w) / (ρ : ℂ) := by field_simp [hρC]
        _ = (ρ : ℂ) / (ρ : ℂ) := by rw [hEq]
        _ = 1 := div_self hρC
  have htend_map : Tendsto (fun w : ℂ ↦ (ρ : ℂ) * w)
      (𝓝[deltaDomain φ R] 1) (𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall hmem_mul⟩
    simpa [mul_one] using
      ((continuousWithinAt_id (s := deltaDomain φ R) (x := (1 : ℂ))).const_mul (ρ : ℂ)).tendsto
  have hf₁_lim : Tendsto f₁ (𝓝[deltaDomain φ R] 1) (𝓝 f₀) := hf_lim.comp htend_map
  have hh₁_exp : (fun w : ℂ ↦ h₁ w - (1 - (h_half : ℂ) * (1 - w) ^ (1 / 2 : ℂ)))
      =O[𝓝[deltaDomain φ R] 1] (fun w : ℂ ↦ ‖1 - w‖) := by
    refine (hh_exp.comp_tendsto htend_map).congr' (Eventually.of_forall fun w ↦ ?_)
      (Eventually.of_forall fun w ↦ ?_)
    · dsimp only [Function.comp_def, h₁]; rw [mul_div_cancel_left₀ _ hρC]
    · dsimp only [Function.comp_def]; rw [mul_div_cancel_left₀ _ hρC]
  have h1 := isEquivalent_coeff_critical_pow_of_deltaDomain_one
    hφ0 hφπ hR hh_pos hf₀ hf₁ hh₁ hh₁_circle hf₁_lim hh₁_exp hx hk
  have hderiv_eq : ∀ n : ℕ,
      iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ) =
        ((ρ : ℂ) ^ n)⁻¹ *
          (iteratedDeriv n (fun w ↦ f₁ w * h₁ w ^ k n) 0 / (n.factorial : ℂ)) := fun n ↦ by
    have h0_mem : (ρ : ℂ) * 0 ∈ rescaledDeltaDomain ρ φ R := by
      rw [mul_zero, mem_rescaledDeltaDomain_iff, zero_div]
      exact zero_mem_deltaDomain (hφπ.trans (half_lt_self Real.pi_pos)) (zero_lt_one.trans hR)
    have hid := iteratedDeriv_comp_const_mul_eq
      (isOpen_rescaledDeltaDomain hφ0.le (hφπ.trans (half_lt_self Real.pi_pos)))
      (hf.mul (hh.pow (k n))) (ρ : ℂ) n 0 h0_mem
    rw [mul_zero] at hid
    change iteratedDeriv n (fun w ↦ f₁ w * h₁ w ^ k n) 0 =
        (ρ : ℂ) ^ n * iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 at hid
    have hρn : (ρ : ℂ) ^ n ≠ 0 := pow_ne_zero n hρC
    rw [hid]; field_simp [hρn]
  have hres := ((Asymptotics.IsEquivalent.refl (l := atTop)).mul h1).congr_left
    (Eventually.of_forall fun n ↦ (hderiv_eq n).symm)
  exact hres.congr_right
    (Eventually.of_forall fun n ↦ by dsimp only [Pi.mul_apply]; push_cast; ring)

/-- **Critical composition Rayleigh local limit law.** Under the hypotheses of
`isEquivalent_coeff_critical_pow_of_deltaDomain` with real `f₀ > 0`, if each `f(z) h(z)^m` has
real Maclaurin coefficients `b n m` near `0` and `s : ℕ → ℝ` satisfies
`s n ~ (f₀ / h_half) / Γ(1/2) * n ^ (-1/2) * ρ⁻ⁿ`, then for any `k n / √n → x > 0`,
`b n (k n) / s n ~ (h_half / √n) * r_{1/2}(h_half * x)`. -/
theorem isEquivalent_critical_composition_llt_of_deltaDomain
    {ρ φ R h_half f₀ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφπ : φ < Real.pi / 2)
    (hR : 1 < R) (hh_pos : 0 < h_half) (hf₀ : 0 < f₀) {f h : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (rescaledDeltaDomain ρ φ R))
    (hh : DifferentiableOn ℂ h (rescaledDeltaDomain ρ φ R))
    (hh_circle : ∀ z : ℂ, ‖z‖ = ρ → z ≠ ρ → ‖h z‖ < 1)
    (hf_lim : Tendsto f (𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)) (𝓝 (f₀ : ℂ)))
    (hh_exp : (fun z : ℂ ↦ h z - (1 - (h_half : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)))
      =O[𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)] (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖))
    {b : ℕ → ℕ → ℝ}
    (hb : ∀ m : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ z : ℂ, ‖z‖ < r → HasSum (fun n : ℕ ↦ (b n m : ℂ) * z ^ n) (f z * h z ^ m))
    {s : ℕ → ℝ}
    (hs : s ~[atTop] (fun n : ℕ ↦
      (f₀ / h_half) / Real.Gamma (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ρ ^ n)⁻¹))
    {k : ℕ → ℕ} {x : ℝ} (hx : 0 < x)
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x)) :
    (fun n : ℕ ↦ b n (k n) / s n) ~[atTop]
      (fun n : ℕ ↦ (h_half / Real.sqrt n) * rayleighHalfDensity (h_half * x)) := by
  have hc := isEquivalent_coeff_critical_pow_of_deltaDomain hρ hφ0 hφπ hR hh_pos
    (Complex.ofReal_ne_zero.mpr hf₀.ne') hf hh hh_circle hf_lim hh_exp hx hk
  have hb_eq : ∀ n : ℕ,
      iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ) = (b n (k n) : ℂ) :=
    fun n ↦ by
      obtain ⟨r, hr_pos, hr_sum⟩ := hb (k n)
      exact hasFPowerSeriesOnBall_iteratedDeriv_div_factorial
        (hasFPowerSeriesOnBall_of_hasSum_ball hr_pos hr_sum) n
  have hreal_b : (fun n : ℕ ↦ b n (k n)) ~[atTop]
      (fun n : ℕ ↦ f₀ * (ρ ^ n)⁻¹ *
        (rayleighHalfDensity (h_half * x) / ((n : ℝ) * Real.Gamma (1 / 2)))) := by
    have hev_ne : ∀ᶠ n : ℕ in atTop,
        ((f₀ * (ρ ^ n)⁻¹ *
          (rayleighHalfDensity (h_half * x) / ((n : ℝ) * Real.Gamma (1 / 2))) : ℝ) : ℂ) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hray : 0 < rayleighHalfDensity (h_half * x) :=
        rayleighHalfDensity_pos (mul_pos hh_pos hx)
      have hgam : 0 < Real.Gamma (1 / 2) := by rw [Real.Gamma_one_half_eq]; positivity
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hlimC := (Asymptotics.isEquivalent_iff_tendsto_one hev_ne).mp
      ((hc.congr_left (Eventually.of_forall hb_eq)).congr_right
        (Eventually.of_forall fun n ↦ by push_cast; rfl))
    have hlimR : Tendsto (fun n : ℕ ↦
        b n (k n) / (f₀ * (ρ ^ n)⁻¹ *
          (rayleighHalfDensity (h_half * x) / ((n : ℝ) * Real.Gamma (1 / 2))))) atTop (𝓝 1) := by
      have hcomp := Complex.continuous_re.continuousAt.tendsto.comp hlimC
      rw [Complex.one_re] at hcomp
      refine hcomp.congr' (Eventually.of_forall fun n ↦ ?_)
      dsimp only [Function.comp_def, Pi.div_apply]
      rw [← Complex.ofReal_div, Complex.ofReal_re]
    refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr hlimR
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hray : 0 < rayleighHalfDensity (h_half * x) :=
      rayleighHalfDensity_pos (mul_pos hh_pos hx)
    have hgam : 0 < Real.Gamma (1 / 2) := by rw [Real.Gamma_one_half_eq]; positivity
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hdiv := hreal_b.div hs
  have hrhs_ev : ∀ᶠ n : ℕ in atTop,
      (f₀ * (ρ ^ n)⁻¹ * (rayleighHalfDensity (h_half * x) / ((n : ℝ) * Real.Gamma (1 / 2)))) /
        ((f₀ / h_half) / Real.Gamma (1 / 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (ρ ^ n)⁻¹) =
      (h_half / Real.sqrt n) * rayleighHalfDensity (h_half * x) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hgam_ne : Real.Gamma (1 / 2) ≠ 0 := by rw [Real.Gamma_one_half_eq]; positivity
    have hρn_ne : (ρ ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hρ.ne')
    have hsqrt_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    have hrpow_eq : (n : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt n)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, Real.sqrt_eq_rpow]
    rw [hrpow_eq]
    have hnsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
    nth_rw 1 [hnsq]
    field_simp [hf₀.ne', hh_pos.ne', hgam_ne, hρn_ne, hsqrt_ne]
  exact hdiv.congr_right hrhs_ev

/-! ### Nontrivial Witness and Hypothesis-Sharpness Counterexample -/

/-- **Non-vacuity witness for critical large-powers Rayleigh extraction.** For `f = 1`,
`h z = 1 - (1 - z) ^ (1 / 2)`, `k n = Nat.sqrt n`, `ρ = 1`, and `h_half = 1`, all hypotheses of
`isEquivalent_coeff_critical_pow_of_deltaDomain` hold on `deltaDomain (π / 4) 2`. -/
theorem exists_critical_rayleigh_witness :
    ∃ (ρ φ R h_half : ℝ) (f₀ : ℂ) (f h : ℂ → ℂ) (k : ℕ → ℕ) (x : ℝ),
      0 < ρ ∧ 0 < φ ∧ φ < Real.pi / 2 ∧ 1 < R ∧ 0 < h_half ∧ f₀ ≠ 0 ∧
      DifferentiableOn ℂ f (rescaledDeltaDomain ρ φ R) ∧
      DifferentiableOn ℂ h (rescaledDeltaDomain ρ φ R) ∧
      (∀ z : ℂ, ‖z‖ = ρ → z ≠ ρ → ‖h z‖ < 1) ∧
      Tendsto f (𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)) (𝓝 f₀) ∧
      ((fun z : ℂ ↦ h z - (1 - (h_half : ℂ) * (1 - z / (ρ : ℂ)) ^ (1 / 2 : ℂ)))
        =O[𝓝[rescaledDeltaDomain ρ φ R] (ρ : ℂ)] (fun z : ℂ ↦ ‖1 - z / (ρ : ℂ)‖)) ∧
      0 < x ∧ Tendsto (fun n : ℕ ↦ (k n : ℝ) / Real.sqrt n) atTop (𝓝 x) ∧
      ((fun n : ℕ ↦ iteratedDeriv n (fun z ↦ f z * h z ^ k n) 0 / (n.factorial : ℂ)) ~[atTop]
        (fun n : ℕ ↦ f₀ * ((ρ : ℂ) ^ n)⁻¹ *
          ((rayleighHalfDensity (h_half * x) / ((n : ℝ) * Real.Gamma (1 / 2)) : ℝ) : ℂ))) := by
  let h : ℂ → ℂ := fun z ↦ 1 - (1 - z) ^ (1 / 2 : ℂ)
  have hres : rescaledDeltaDomain 1 (Real.pi / 4) 2 = deltaDomain (Real.pi / 4) 2 := by
    ext z; simp
  have hh_diff : DifferentiableOn ℂ h (rescaledDeltaDomain 1 (Real.pi / 4) 2) := by
    rw [hres]
    intro z hz
    have hsl : 1 - z ∈ Complex.slitPlane :=
      one_sub_mem_slitPlane_of_mem_deltaDomain (by positivity : (0 : ℝ) ≤ Real.pi / 4) hz
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
    have hd2 := (@Complex.hasStrictDerivAt_cpow_const (1 - z) (1 / 2 : ℂ) hsl).hasDerivAt.scomp
      z hd1
    exact ((hasDerivAt_const z (1 : ℂ)).sub hd2).differentiableAt.differentiableWithinAt
  have hh_circle : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → ‖h z‖ < 1 := fun z hz1 hzne1 ↦ by
    set w : ℂ := 1 - z
    set u : ℂ := w ^ (1 / 2 : ℂ)
    have hw_ne0 : w ≠ 0 := sub_ne_zero.mpr hzne1.symm
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
    have hw_re : w.re = ‖w‖ ^ 2 / 2 := by
      have hz_sq : z.re ^ 2 + z.im ^ 2 = 1 := by
        have hz1sq := congrArg (· ^ 2) hz1
        rw [Complex.sq_norm, Complex.normSq_apply] at hz1sq
        linarith only [hz1sq]
      have hw_sq : ‖w‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [w]; simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
          zero_sub]; ring
      dsimp only [w]; simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hu_sq : u ^ 2 = w := by
      dsimp only [u]
      rw [sq, ← Complex.cpow_add _ _ hw_ne0]
      norm_num
    have hu_re_sq : u.re ^ 2 - u.im ^ 2 = ‖w‖ ^ 2 / 2 := by
      have hre := congrArg Complex.re hu_sq
      rw [sq, Complex.mul_re, ← sq, ← sq, hw_re] at hre
      exact hre
    have hu_norm_sq : u.re ^ 2 + u.im ^ 2 = ‖w‖ := by
      have hnorm : ‖u‖ = Real.sqrt ‖w‖ := norm_cpow_half_eq_sqrt w
      calc u.re ^ 2 + u.im ^ 2 = Complex.normSq u := by simp [Complex.normSq_apply, sq]
        _ = ‖u‖ ^ 2 := Complex.normSq_eq_norm_sq u
        _ = ‖w‖ := by rw [hnorm, Real.sq_sqrt (norm_nonneg _)]
    have hu_re_nn : 0 ≤ u.re := by
      rcases eq_or_ne z.im 0 with him0 | him_ne
      · have hz_neg : z = -1 := by
          have hsq : z.re ^ 2 = 1 := by
            have hz1sq := congrArg (· ^ 2) hz1
            rw [Complex.sq_norm, Complex.normSq_apply, him0] at hz1sq
            linarith
          rcases sq_eq_one_iff.mp hsq with h1 | hm1
          · exact False.elim (hzne1 (Complex.ext h1 him0))
          · exact Complex.ext hm1 (by simpa using him0)
        subst hz_neg
        have hw2 : (w : ℂ) = 2 := by dsimp only [w]; norm_num
        rw [show u = (2 : ℂ) ^ (1 / 2 : ℂ) by dsimp only [u]; rw [hw2]]
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_re]
        exact Real.rpow_nonneg (by norm_num) _
      · have hw_sl : w ∈ Complex.slitPlane := by
          rw [Complex.mem_slitPlane_iff]; right; dsimp only [w]; simp [him_ne]
        exact (re_cpow_half_pos_of_mem_slitPlane hw_sl).le
    have hlt_2u : ‖w‖ < 2 * u.re := by
      have h4sq : ‖w‖ ^ 2 < (2 * u.re) ^ 2 := by
        have hsum : 2 * u.re ^ 2 = ‖w‖ + ‖w‖ ^ 2 / 2 := by linarith
        nlinarith [hw_norm_pos]
      nlinarith [hw_norm_pos, hu_re_nn]
    have h1u_sq : ‖1 - u‖ ^ 2 < 1 := by
      have hsq : ‖1 - u‖ ^ 2 = 1 - 2 * u.re + ‖u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
          mul_neg, neg_mul, neg_neg]
        ring
      have hunorm : ‖u‖ ^ 2 = ‖w‖ := by
        rw [norm_cpow_half_eq_sqrt, Real.sq_sqrt (norm_nonneg _)]
      rw [hsq, hunorm]; linarith
    change ‖1 - u‖ < 1
    nlinarith [norm_nonneg (1 - u)]
  have hk_tend : Tendsto (fun n : ℕ ↦ (Nat.sqrt n : ℝ) / Real.sqrt n) atTop (𝓝 1) := by
    have h_bd : ∀ n ≥ (1 : ℕ), 1 - 1 / Real.sqrt n ≤ (Nat.sqrt n : ℝ) / Real.sqrt n ∧
        (Nat.sqrt n : ℝ) / Real.sqrt n ≤ 1 := fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hs1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hn_pos.le, ← Nat.cast_pow, Nat.cast_le]
        simpa [sq] using Nat.sqrt_le n
      have hs2 : Real.sqrt n - 1 < (Nat.sqrt n : ℝ) := by
        have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
        have hltR : (n : ℝ) < ((Nat.sqrt n : ℝ) + 1) ^ 2 := by
          exact_mod_cast (by simpa [sq] using hlt)
        have hr : Real.sqrt n < (Nat.sqrt n : ℝ) + 1 :=
          Real.sqrt_lt' (by positivity) |>.mpr hltR
        linarith
      constructor
      · have hle : 1 ≤ 1 / Real.sqrt n + (Nat.sqrt n : ℝ) / Real.sqrt n := by
          rw [← add_div, one_le_div hsqrt_pos]
          linarith
        linarith
      · exact (div_le_one hsqrt_pos).mpr hs1
    have hlow : Tendsto (fun n : ℕ ↦ 1 - 1 / Real.sqrt n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    rw [sub_zero] at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
      ((eventually_ge_atTop 1).mono fun n hn ↦ (h_bd n hn).1)
      ((eventually_ge_atTop 1).mono fun n hn ↦ (h_bd n hn).2)
  have hh_exp : (fun z : ℂ ↦ h z - (1 - (1 : ℂ) * (1 - z / (1 : ℂ)) ^ (1 / 2 : ℂ)))
      =O[𝓝[rescaledDeltaDomain 1 (Real.pi / 4) 2] (1 : ℂ)]
        (fun z : ℂ ↦ ‖1 - z / (1 : ℂ)‖) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_)
    have hzero : h z - (1 - (1 : ℂ) * (1 - z / (1 : ℂ)) ^ (1 / 2 : ℂ)) = 0 := by
      dsimp only [h]; simp
    rw [hzero, norm_zero, one_mul, Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_nonneg _
  refine ⟨1, Real.pi / 4, 2, 1, 1, fun _ ↦ 1, h, Nat.sqrt, 1,
    one_pos, by positivity, by linarith [Real.pi_pos], one_lt_two, one_pos, one_ne_zero,
    differentiableOn_const 1, hh_diff, hh_circle, tendsto_const_nhds, hh_exp,
    one_pos, hk_tend, ?_⟩
  exact isEquivalent_coeff_critical_pow_of_deltaDomain one_pos (by positivity)
    (by linarith [Real.pi_pos]) one_lt_two one_pos one_ne_zero
    (differentiableOn_const 1) hh_diff hh_circle tendsto_const_nhds hh_exp one_pos hk_tend

/-- **Hypothesis sharpness at `x = 0` (`k_n = 1`).** For `f = 1` and
`h z = 1 - (1 - z) ^ (1 / 2)`, choosing `k n = 1` gives `k n / √n → 0`, and `[z^n](h z)` decays
like `O(n ^ (-3/2))` rather than `c / n` for any `c ≠ 0`. -/
theorem critical_rayleigh_zero_sharpness_witness {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((1 : ℕ → ℕ) n : ℝ) / Real.sqrt n) atTop (𝓝 0) ∧
    ¬ ((fun n : ℕ ↦
        iteratedDeriv n (fun z : ℂ ↦ (1 : ℂ) * (1 - (1 - z) ^ (1 / 2 : ℂ)) ^ (1 : ℕ)) 0 /
          (n.factorial : ℂ)) ~[atTop]
        (fun n : ℕ ↦ c / (n : ℂ))) := by
  refine ⟨?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  · intro heq
    have hps := Complex.hasFPowerSeriesOnBall_one_div_one_sub_cpow_multichoose (-(1 / 2 : ℂ))
    have hps_sqrt : HasFPowerSeriesOnBall (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ))
        (.ofScalars ℂ fun n ↦ Ring.multichoose (-(1 / 2 : ℂ)) n) 0 1 := by
      refine hps.congr fun z _ ↦ ?_
      dsimp only; rw [one_div, Complex.cpow_neg, inv_inv]
    have hcoeff : ∀ᶠ n : ℕ in atTop,
        iteratedDeriv n (fun z : ℂ ↦ (1 : ℂ) * (1 - (1 - z) ^ (1 / 2 : ℂ)) ^ (1 : ℕ)) 0 /
          (n.factorial : ℂ) = -Ring.multichoose (-(1 / 2 : ℂ)) n := by
      filter_upwards [eventually_ge_atTop 1] with n hn1
      have hfun : (fun z : ℂ ↦ (1 : ℂ) * (1 - (1 - z) ^ (1 / 2 : ℂ)) ^ (1 : ℕ)) =
          (fun _ : ℂ ↦ (1 : ℂ)) - (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) := by
        ext z; simp
      have hderiv_sub : iteratedDeriv n
            ((fun _ : ℂ ↦ (1 : ℂ)) - (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ))) 0 =
          iteratedDeriv n (fun _ : ℂ ↦ (1 : ℂ)) 0 -
            iteratedDeriv n (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) 0 := by
        have hdiff1 : ContDiffAt ℂ n (fun _ : ℂ ↦ (1 : ℂ)) 0 := contDiffAt_const
        have hdiff2 : ContDiffAt ℂ n (fun z : ℂ ↦ (1 - z) ^ (1 / 2 : ℂ)) 0 :=
          (hps_sqrt.analyticAt_of_mem (by simp)).contDiffAt.of_le le_top
        exact iteratedDeriv_fun_sub hdiff1 hdiff2
      have hconst0 : iteratedDeriv n (fun _ : ℂ ↦ (1 : ℂ)) 0 = 0 := by
        rw [iteratedDeriv_const]; simp [show n ≠ 0 by omega]
      have hmc := hasFPowerSeriesOnBall_iteratedDeriv_div_factorial hps_sqrt n
      rw [hfun, hderiv_sub, hconst0, zero_sub, neg_div, hmc]
    have hα_ne : ∀ k : ℕ, -(1 / 2 : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
      have hre := congrArg Complex.re hk
      simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re,
        Complex.div_ofNat_re, neg_inj] at hre
      have h1 : (1 : ℝ) = 2 * (k : ℝ) := by linarith
      have h1N : 1 = 2 * k := by exact_mod_cast h1
      omega
    have hmc_eq := Complex.isEquivalent_multichoose hα_ne
    have hratio : Tendsto (fun n : ℕ ↦
        iteratedDeriv n (fun z : ℂ ↦ (1 : ℂ) * (1 - (1 - z) ^ (1 / 2 : ℂ)) ^ (1 : ℕ)) 0 /
          (n.factorial : ℂ) / (c / (n : ℂ))) atTop (𝓝 1) := by
      refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mp heq
      filter_upwards [eventually_ge_atTop 1] with n hn1
      exact div_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))
    have hzero : Tendsto (fun n : ℕ ↦
        (-Ring.multichoose (-(1 / 2 : ℂ)) n) / (c / (n : ℂ))) atTop (𝓝 0) := by
      have hmc_bd : (fun n : ℕ ↦ -Ring.multichoose (-(1 / 2 : ℂ)) n) ~[atTop]
          (fun n : ℕ ↦ -((n : ℂ) ^ (-(3 / 2 : ℂ)) / Complex.Gamma (-(1 / 2 : ℂ)))) :=
        (hmc_eq.neg).congr_right (Eventually.of_forall fun n ↦ by
          have hexp : -(1 / 2 : ℂ) - 1 = -(3 / 2 : ℂ) := by ring
          rw [hexp])
      have hbigO : (fun n : ℕ ↦ (-Ring.multichoose (-(1 / 2 : ℂ)) n) / (c / (n : ℂ))) =O[atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
        have heq_O :=
          (hmc_bd.div (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ c / (n : ℂ)))).isBigO
        refine heq_O.trans (IsBigO.of_bound (‖Complex.Gamma (-(1 / 2 : ℂ))‖⁻¹ * ‖c‖⁻¹)
          (Eventually.of_forall fun n ↦ ?_))
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          have hnorm1 : ‖(n : ℂ) ^ (-(3 / 2 : ℂ))‖ = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
            simp
          have hnorm2 : ‖c / (n : ℂ)‖ = ‖c‖ / (n : ℝ) := by
            rw [norm_div, Complex.norm_natCast]
          have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add_one hn_pos.ne']; ring_nf
          simp only [Pi.div_apply]
          rw [norm_div, norm_neg, norm_div, hnorm1, hnorm2, Real.norm_of_nonneg
            (Real.rpow_nonneg hn_pos.le _)]
          refine le_of_eq ?_
          calc (n : ℝ) ^ (-(3 / 2 : ℝ)) / ‖Complex.Gamma (-(1 / 2 : ℂ))‖ / (‖c‖ / (n : ℝ))
              = (‖Complex.Gamma (-(1 / 2 : ℂ))‖⁻¹ * ‖c‖⁻¹) *
                  ((n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ)) := by
                simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
            _ = (‖Complex.Gamma (-(1 / 2 : ℂ))‖⁻¹ * ‖c‖⁻¹) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
                rw [hrpow]
      have hrpow_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop
      exact hbigO.trans_tendsto hrpow_zero
    have hzero' : Tendsto (fun n : ℕ ↦
        iteratedDeriv n (fun z : ℂ ↦ (1 : ℂ) * (1 - (1 - z) ^ (1 / 2 : ℂ)) ^ (1 : ℕ)) 0 /
          (n.factorial : ℂ) / (c / (n : ℂ))) atTop (𝓝 0) :=
      hzero.congr' (hcoeff.mono fun n hn ↦ by dsimp only; rw [hn])
    have h01 : (0 : ℂ) = 1 := tendsto_nhds_unique hzero' hratio
    exact one_ne_zero h01.symm

end Combinatorics.Analytic
