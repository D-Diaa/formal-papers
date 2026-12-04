module

public import PaperLib.Analysis.SpecialFunctions.Mehler

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cramér's Uniform Inequality for Normalized Hermite Functions

This module proves Cramér's uniform inequality for normalized real Hermite functions:
extending `Real.hasSum_hermiteFunction_bilinear` to the open complex unit disk `‖z‖ < 1` via the
identity theorem, extracting diagonal Taylor coefficients by circle integration, and applying
Jordan's inequality `2 / π * θ ≤ sin θ` on `[0, π / 2]` yields
`|TauCeti.hermiteFunction n x| ≤ (2 / π) ^ (1 / 4) < 1` uniformly in `n : ℕ` and `x : ℝ`.

## Main declarations

* `Real.abs_hermiteFunction_le`: `|TauCeti.hermiteFunction n x| ≤ (2 / π) ^ (1 / 4)`.
* `Real.abs_hermiteFunction_lt_one`: `|TauCeti.hermiteFunction n x| < 1`.
-/

noncomputable section

open Filter MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal Real

namespace Real

section HermiteCramerBound

private lemma norm_cpow_ofReal_of_ne_zero {w : ℂ} (hw : w ≠ 0) (s : ℝ) :
    ‖w ^ (s : ℂ)‖ = ‖w‖ ^ s := by
  rw [Complex.cpow_def_of_ne_zero hw, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.log_re,
    Real.rpow_def_of_pos (norm_pos_iff.2 hw), mul_comm]

private lemma one_sub_sq_re_pos {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < ((Real.pi : ℂ) * (1 - z ^ 2)).re := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hre : (1 - z ^ 2).re = 1 - (z ^ 2).re := by simp
  have hle : (z ^ 2).re ≤ ‖z‖ ^ 2 := by
    calc (z ^ 2).re ≤ ‖z ^ 2‖ := Complex.re_le_norm _
      _ = ‖z‖ ^ 2 := norm_pow z 2
  have h1z : 0 < (1 - z ^ 2).re := by rw [hre]; nlinarith [norm_nonneg z]
  simpa only [Complex.re_ofReal_mul] using mul_pos Real.pi_pos h1z

private lemma one_add_ne_zero_of_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  intro h0
  have hnorm : ‖z‖ = 1 := by
    have : z = -1 := eq_neg_of_add_eq_zero_right h0
    simp [this]
  linarith

private lemma re_one_sub_div_one_add_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ ((1 - z) / (1 + z)).re := by
  rw [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.add_re, Complex.one_re,
    Complex.sub_im, Complex.one_im, Complex.add_im, Complex.one_im, zero_sub, zero_add,
    ← add_div]
  have hnum : (1 - z.re) * (1 + z.re) + (-z.im) * z.im = 1 - Complex.normSq z := by
    rw [Complex.normSq_apply]; ring
  rw [hnum]
  refine div_nonneg ?_ (Complex.normSq_nonneg _)
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

private lemma two_mul_norm_sin_le_norm_one_sub_sq {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    2 * r * |Real.sin θ| ≤ ‖1 - ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ 2‖ := by
  set z : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
  have hz2 : z ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2; rw [Complex.ofReal_mul]; push_cast; ring
  have hnsq : ‖1 - z ^ 2‖ ^ 2 = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2 := by
    rw [hz2, ← Complex.normSq_eq_norm_sq]
    have hexp : Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
        (Real.cos (2 * θ) : ℂ) + (Real.sin (2 * θ) : ℂ) * Complex.I := by
      simpa only [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.exp_mul_I ((2 * θ : ℝ) : ℂ)
    have hval : 1 - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) =
        ((1 - r ^ 2 * Real.cos (2 * θ) : ℝ) : ℂ) +
          ((-(r ^ 2 * Real.sin (2 * θ)) : ℝ) : ℂ) * Complex.I := by
      rw [hexp]; push_cast; ring
    have hre : (1 - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)).re =
        1 - r ^ 2 * Real.cos (2 * θ) := by
      rw [hval, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    have him : (1 - ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I)).im =
        -(r ^ 2 * Real.sin (2 * θ)) := by
      rw [hval, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rw [Complex.normSq_apply, hre, him]
    have hcs : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * θ)
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul' θ]
      linarith [Real.cos_sq_add_sin_sq θ]
    calc (1 - r ^ 2 * Real.cos (2 * θ)) * (1 - r ^ 2 * Real.cos (2 * θ)) +
          -(r ^ 2 * Real.sin (2 * θ)) * -(r ^ 2 * Real.sin (2 * θ))
        = 1 - 2 * r ^ 2 * Real.cos (2 * θ) +
            r ^ 4 * (Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2) := by ring
      _ = 1 - 2 * r ^ 2 * (1 - 2 * Real.sin θ ^ 2) + r ^ 4 * 1 := by rw [hcs, hc2]
      _ = (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2 := by ring
  have hsq : (2 * r * |Real.sin θ|) ^ 2 ≤ ‖1 - z ^ 2‖ ^ 2 := by
    rw [hnsq, mul_pow, mul_pow, sq_abs]
    linarith [sq_nonneg (1 - r ^ 2)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 hsq

private lemma analyticOnNhd_hermiteSqSeries (x : ℝ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * z ^ n)
      (Metric.ball (0 : ℂ) 1) := by
  let a : ℕ → ℂ := fun n ↦ ((hermiteFunction n x ^ 2 : ℝ) : ℂ)
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ a
  let F : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum a
  have hrad_r {r : ℝ≥0} (hr : (r : ℝ) < 1) : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_summable ?_
    have hsum := Real.hasSum_hermiteFunction_bilinear
      (abs_lt.2 ⟨by linarith [NNReal.coe_nonneg r], hr⟩) x x
    have hs : Summable fun n : ℕ ↦ ‖p n‖ * (r : ℝ) ^ n := by
      refine hsum.summable.congr fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg (sq_nonneg _)]
      ring
    exact hs
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    by_contra! hlt
    obtain ⟨r, hrp, hr1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
    have hr_lt : (r : ℝ) < 1 := by
      exact_mod_cast ENNReal.coe_lt_coe.1 (hr1.trans_eq ENNReal.coe_one.symm)
    exact hrp.not_ge (hrad_r hr_lt)
  have hF_eq : F = fun z : ℂ ↦ ∑' n : ℕ, a n * z ^ n := by
    ext w; dsimp only [F]; rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp_rw [smul_eq_mul]
  rw [← hF_eq]
  have hp_ball : HasFPowerSeriesOnBall F p 0 1 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  intro w hw
  have hw_eb : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [← ENNReal.ofReal_one, ← edist_zero_right, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 hw
  exact hp_ball.analyticAt_of_mem hw_eb

private lemma mehlerDiagComplex_eq_tsum (x : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑' n : ℕ, ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * z ^ n) =
      ((Real.pi : ℂ) * (1 - z ^ 2)) ^ (-(1 / 2 : ℂ)) *
        Complex.exp (-((1 - z) / (1 + z)) * (x ^ 2 : ℂ)) := by
  let F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * w ^ n
  let G : ℂ → ℂ := fun w ↦
    ((Real.pi : ℂ) * (1 - w ^ 2)) ^ (-(1 / 2 : ℂ)) *
      Complex.exp (-((1 - w) / (1 + w)) * (x ^ 2 : ℂ))
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball (0 : ℂ) 1) := analyticOnNhd_hermiteSqSeries x
  have hG_an : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1) := by
    have h1 : AnalyticOnNhd ℂ (fun w : ℂ ↦ (Real.pi : ℂ) * (1 - w ^ 2)) (Metric.ball 0 1) :=
      analyticOnNhd_const.mul (analyticOnNhd_const.sub (analyticOnNhd_id.pow 2))
    have h2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ ((Real.pi : ℂ) * (1 - w ^ 2)) ^ (-(1 / 2 : ℂ)))
        (Metric.ball 0 1) :=
      h1.cpow analyticOnNhd_const fun w hw ↦
        Complex.mem_slitPlane_iff.2 (.inl (one_sub_sq_re_pos hw))
    have h3 : AnalyticOnNhd ℂ (fun w : ℂ ↦ (1 - w) / (1 + w)) (Metric.ball 0 1) :=
      (analyticOnNhd_const.sub analyticOnNhd_id).div
        (analyticOnNhd_const.add analyticOnNhd_id) (fun w hw ↦ one_add_ne_zero_of_ball hw)
    have h4 : AnalyticOnNhd ℂ (fun w : ℂ ↦ Complex.exp (-((1 - w) / (1 + w)) * (x ^ 2 : ℂ)))
        (Metric.ball 0 1) :=
      (h3.neg.mul analyticOnNhd_const).cexp
    exact h2.mul h4
  have hreal {t : ℝ} (ht : |t| < 1) : F (t : ℂ) = G (t : ℂ) := by
    have h1t2 : 0 < 1 - t ^ 2 :=
      sub_pos.2 (by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg t) ht two_ne_zero)
    have h1ta : 0 < 1 + t := by linarith [(abs_lt.1 ht).1]
    have h1tb : 0 < 1 - t := sub_pos.2 (abs_lt.1 ht).2
    have hF_real : F (t : ℂ) = (Real.mehlerKernel t x x : ℂ) := by
      have hreal_has := Real.hasSum_hermiteFunction_bilinear ht x x
      have hC := (hreal_has.mapL Complex.ofRealCLM).tsum_eq
      simp only [Complex.ofRealCLM_apply] at hC
      dsimp only [F]; rw [← hC]
      refine tsum_congr fun n ↦ ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    have hG_real : G (t : ℂ) = (Real.mehlerKernel t x x : ℂ) := by
      dsimp only [G]
      have hdiag := Real.mehlerKernel_def t x x
      have harg : Real.pi * (1 - t ^ 2) > 0 := mul_pos Real.pi_pos h1t2
      have hsqrt : (((Real.pi : ℂ) * (1 - (t : ℂ) ^ 2)) ^ (-(1 / 2 : ℂ))) =
          ((1 / Real.sqrt (Real.pi * (1 - t ^ 2)) : ℝ) : ℂ) := by
        rw [show (Real.pi : ℂ) * (1 - (t : ℂ) ^ 2) = ((Real.pi * (1 - t ^ 2) : ℝ) : ℂ) by
            push_cast; rfl,
          show (-(1 / 2 : ℂ)) = ((-((1 : ℝ) / 2) : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow harg.le]
        congr 1
        rw [Real.rpow_neg harg.le, ← Real.sqrt_eq_rpow, one_div]
      have hexp : Complex.exp (-((1 - (t : ℂ)) / (1 + (t : ℂ))) * (x ^ 2 : ℂ)) =
          ((Real.exp (-(((1 + t ^ 2) * (x ^ 2 + x ^ 2) - 4 * t * x * x) /
            (2 * (1 - t ^ 2)))) : ℝ) : ℂ) := by
        rw [show -((1 - (t : ℂ)) / (1 + (t : ℂ))) * (x ^ 2 : ℂ) =
            (((-(1 - t) / (1 + t)) * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]
        congr 2
        rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring]
        field_simp [h1tb.ne', h1ta.ne']; ring
      rw [hsqrt, hexp, ← Complex.ofReal_mul, ← hdiag]
    rw [hF_real, hG_real]
  let seq : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ)
  have hseq_ne : ∀ k : ℕ, seq k ≠ 0 := fun k ↦ by
    dsimp only [seq]; rw [Complex.ofReal_ne_zero]; positivity
  have hseq_tend : Tendsto seq atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hseq_ne⟩
    have ht_real : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact (Complex.continuous_ofReal.tendsto 0).comp ht_real |>.trans (by simp)
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
    refine hseq_tend.frequently (.of_forall fun k ↦ hreal ?_)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).2 (by linarith)
  exact hF_an.eqOn_of_preconnected_of_frequently_eq hG_an
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq hz

/-- **Cramér's inequality for normalized Hermite functions**: for every `n : ℕ` and `x : ℝ`,
`|TauCeti.hermiteFunction n x| ≤ (2 / Real.pi) ^ (1 / 4 : ℝ)`. -/
public theorem abs_hermiteFunction_le (n : ℕ) (x : ℝ) :
    |hermiteFunction n x| ≤ (2 / Real.pi) ^ ((1 : ℝ) / 4) := by
  have h_r {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
      hermiteFunction n x ^ 2 * r ^ n ≤ Real.sqrt (2 / Real.pi) / Real.sqrt r := by
    let z : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (θ * Complex.I)
    have hz_norm (θ : ℝ) : ‖z θ‖ = r := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hz_ball (θ : ℝ) : z θ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hz_norm θ]; exact hr1
    let F : ℂ → ℂ := fun w ↦ ∑' m : ℕ, ((hermiteFunction m x ^ 2 : ℝ) : ℂ) * w ^ m
    have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 1) := analyticOnNhd_hermiteSqSeries x
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    have hcoeff_int :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I) =
          (2 * Real.pi : ℂ) * ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ n := by
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      let term : ℕ → ℝ → ℂ := fun m θ ↦
        ((hermiteFunction m x ^ 2 : ℝ) : ℂ) * z θ ^ m * Complex.exp (-(n : ℂ) * θ * Complex.I)
      have hterm_cont (m : ℕ) : Continuous (term m) := by dsimp only [term, z]; fun_prop
      have hterm_int (m : ℕ) : Integrable (term m) μ :=
        (hterm_cont m).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      have hterm_norm (m : ℕ) (θ : ℝ) : ‖term m θ‖ = hermiteFunction m x ^ 2 * r ^ m := by
        dsimp only [term]
        rw [norm_mul, norm_mul, norm_pow, hz_norm θ, Complex.norm_real,
          Real.norm_of_nonneg (sq_nonneg _), show -(n : ℂ) * θ * Complex.I =
            ((-(n * θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hnorm_sum : Summable fun m : ℕ ↦ ∫ θ, ‖term m θ‖ ∂μ := by
        have hconst :
            ∀ m : ℕ, ∫ θ, ‖term m θ‖ ∂μ = (2 * Real.pi) * (hermiteFunction m x ^ 2 * r ^ m) :=
          fun m ↦ by
            simp_rw [hterm_norm m]
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity),
              sub_zero, mul_comm]
        simp_rw [hconst]
        have hs : Summable fun m : ℕ ↦ hermiteFunction m x ^ 2 * r ^ m :=
          (Real.hasSum_hermiteFunction_bilinear
            (abs_lt.2 ⟨by linarith, hr1⟩) x x).summable.congr fun m ↦ by ring
        exact hs.mul_left (2 * Real.pi)
      have htsum := hasSum_integral_of_summable_integral_norm hterm_int hnorm_sum
      have hpt (θ : ℝ) :
          F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I) = ∑' m : ℕ, term m θ := by
        dsimp only [F, term]; rw [← tsum_mul_right]
      simp_rw [hpt]
      have h_single (m : ℕ) : ∫ θ, term m θ ∂μ =
          if m = n then (2 * Real.pi : ℂ) * ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ n
          else 0 := by
        rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
        have hrew : (fun θ : ℝ ↦ term m θ) = fun θ : ℝ ↦
            (((hermiteFunction m x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ m) *
              Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
          ext θ; dsimp only [term, z]; rw [mul_pow, ← Complex.exp_nat_mul]
          have hexp : Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I)) *
              Complex.exp (-(n : ℂ) * θ * Complex.I) =
              Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc ((hermiteFunction m x ^ 2 : ℝ) : ℂ) *
                  ((r : ℂ) ^ m * Complex.exp (↑m * (↑θ * Complex.I))) *
                Complex.exp (-(↑n : ℂ) * ↑θ * Complex.I)
              = (((hermiteFunction m x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ m) *
                  (Complex.exp ((m : ℕ) * ((θ : ℂ) * Complex.I)) *
                    Complex.exp (-(n : ℂ) * θ * Complex.I)) := by ring
            _ = (((hermiteFunction m x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ m) *
                  Complex.exp ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * θ) := by rw [hexp]
        rw [hrew, intervalIntegral.integral_const_mul]
        by_cases hmn : m = n
        · subst hmn; simp [mul_assoc, mul_comm, mul_left_comm]
        · rw [ite_eq_right_iff.2 fun h ↦ False.elim (hmn h)]
          let k : ℂ := (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I
          have hne : k ≠ 0 := by
            dsimp only [k]
            exact mul_ne_zero (by exact_mod_cast sub_ne_zero.2 (Int.ofNat_inj.ne.2 hmn))
              Complex.I_ne_zero
          have hderiv (θ : ℝ) (_ : θ ∈ Set.uIcc 0 (2 * Real.pi)) :
              HasDerivAt (fun t : ℝ ↦ Complex.exp (k * t) / k) (Complex.exp (k * θ)) θ := by
            have hd0 : HasDerivAt (fun t : ℝ ↦ k * (t : ℂ)) k θ := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul k
            simpa only [mul_div_cancel_right₀ _ hne] using hd0.cexp.div_const k
          have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (k * θ) = 0 := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp (k * θ)).intervalIntegrable _ _)]
            have hper : Complex.exp (k * (2 * Real.pi : ℝ)) = 1 := by
              dsimp only [k]
              rw [show ((((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) =
                (((m : ℤ) - (n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
              exact Complex.exp_int_mul_two_pi_mul_I _
            rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]
          change _ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (k * θ) = 0
          rw [hint0, mul_zero]
      exact htsum.unique ((hasSum_ite_eq n
        ((2 * Real.pi : ℂ) * ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ n)).congr_fun
          fun m ↦ (h_single m).trans (by simp [eq_comm]))
    have hnorm_lhs :
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)‖ =
          (2 * Real.pi) * (hermiteFunction n x ^ 2 * r ^ n) := by
      rw [hcoeff_int, show (2 * (Real.pi : ℂ)) * ((hermiteFunction n x ^ 2 : ℝ) : ℂ) * (r : ℂ) ^ n =
          (((2 * Real.pi) * (hermiteFunction n x ^ 2 * r ^ n) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    let H : ℝ → ℝ := fun θ ↦ (Real.pi * ‖1 - z θ ^ 2‖) ^ (-(1 / 2 : ℝ))
    have hH_cont : Continuous H := by
      refine Continuous.rpow_const ?_ fun θ ↦ Or.inl ?_
      · dsimp only [z]; fun_prop
      · refine (mul_pos Real.pi_pos (norm_pos_iff.2 (sub_ne_zero.2 ?_))).ne'
        intro h1
        have : ‖z θ‖ ^ 2 = 1 := by rw [← norm_pow, ← h1, norm_one]
        rw [hz_norm θ] at this
        nlinarith
    have hpt_bd (θ : ℝ) : ‖F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)‖ ≤ H θ := by
      rw [norm_mul, show -(n : ℂ) * θ * Complex.I = ((-(n * θ) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one,
        show F (z θ) = _ from mehlerDiagComplex_eq_tsum x (hz_ball θ), norm_mul]
      have hpow_norm : ‖((Real.pi : ℂ) * (1 - z θ ^ 2)) ^ (-(1 / 2 : ℂ))‖ = H θ := by
        have hne : (Real.pi : ℂ) * (1 - z θ ^ 2) ≠ 0 := by
          have := one_sub_sq_re_pos (hz_ball θ)
          intro h0; rw [h0, Complex.zero_re] at this; exact lt_irrefl 0 this
        rw [show (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          norm_cpow_ofReal_of_ne_zero hne, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le]
      have hexp_le : ‖Complex.exp (-((1 - z θ) / (1 + z θ)) * (x ^ 2 : ℂ))‖ ≤ 1 := by
        rw [Complex.norm_exp, show (-((1 - z θ) / (1 + z θ)) * (x ^ 2 : ℂ)).re =
            -(((1 - z θ) / (1 + z θ)).re * x ^ 2) by
          rw [← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal]]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg
          (re_one_sub_div_one_add_nonneg (by rw [hz_norm θ]; exact hr1.le))
          (sq_nonneg x)))
      rw [hpow_norm]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _) hexp_le
    have hH_sym_pi (θ : ℝ) : H (Real.pi - θ) = H θ := by
      dsimp only [H, z]
      have hconj : starRingEnd ℂ (1 - ((r : ℂ) * Complex.exp (θ * Complex.I)) ^ 2) =
          1 - ((r : ℂ) * Complex.exp (((Real.pi - θ : ℝ) : ℂ) * Complex.I)) ^ 2 := by
        rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
        simp only [map_sub, map_one, map_mul, map_pow, Complex.conj_ofReal, ← Complex.exp_conj,
          map_natCast, Complex.conj_I, mul_neg]
        congr 2
        rw [show (2 : ℕ) * (((Real.pi - θ : ℝ) : ℂ) * Complex.I) =
          2 * Real.pi * Complex.I + -((2 : ℕ) * ((θ : ℂ) * Complex.I)) by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
      rw [← hconj, Complex.norm_conj]
    have hH_per_pi (θ : ℝ) : H (θ + Real.pi) = H θ := by
      dsimp only [H, z]
      congr 3
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        show (2 : ℕ) * (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
          (2 : ℕ) * ((θ : ℂ) * Complex.I) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hquad_eq :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), H θ := by
      have hi1 := hH_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2)
      have hi2 := hH_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi
      have hi3 := hH_cont.intervalIntegrable (μ := volume) Real.pi (3 * Real.pi / 2)
      have hi4 := hH_cont.intervalIntegrable (μ := volume) (3 * Real.pi / 2) (2 * Real.pi)
      have hi0pi := hi1.trans hi2
      have hi34 := hi3.trans hi4
      have h12 : ∫ θ in (Real.pi / 2)..Real.pi, H θ = ∫ θ in (0 : ℝ)..(Real.pi / 2), H θ := by
        have hsub := intervalIntegral.integral_comp_sub_left H Real.pi
          (a := 0) (b := Real.pi / 2)
        have hrew : ∫ θ in (0 : ℝ)..(Real.pi / 2), H (Real.pi - θ) =
            ∫ θ in (Real.pi - Real.pi / 2)..(Real.pi - 0), H θ := hsub
        simp_rw [hH_sym_pi] at hrew
        rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_zero] at hrew
        exact hrew.symm
      have h0pi : ∫ θ in (0 : ℝ)..Real.pi, H θ = 2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), H θ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, h12]; ring
      have hpi2pi : ∫ θ in Real.pi..(2 * Real.pi), H θ = ∫ θ in (0 : ℝ)..Real.pi, H θ := by
        have hadd := intervalIntegral.integral_comp_add_right H Real.pi (a := 0) (b := Real.pi)
        simp_rw [hH_per_pi] at hadd
        rw [zero_add, ← two_mul] at hadd
        exact hadd.symm
      rw [← intervalIntegral.integral_add_adjacent_intervals hi0pi hi34, hpi2pi, h0pi]; ring
    have hhalf_le : ∫ θ in (0 : ℝ)..(Real.pi / 2), H θ ≤
        (4 * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (Real.pi / 2)) := by
      have hrpow_int :
          IntervalIntegrable (fun θ : ℝ ↦ (4 * r) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)))
            volume 0 (Real.pi / 2) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
      have hmono : ∫ θ in (0 : ℝ)..(Real.pi / 2), H θ ≤
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (4 * r) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)) := by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
        refine integral_mono_ae
          ((hH_cont.intervalIntegrable 0 (Real.pi / 2)).1) hrpow_int.1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
        have hθ_pos : 0 < θ := hθ.1
        have hθ_le : θ ≤ Real.pi / 2 := hθ.2
        have hjor : 2 / Real.pi * θ ≤ |Real.sin θ| :=
          (Real.mul_le_sin hθ_pos.le hθ_le).trans (le_abs_self _)
        have hsin_le := two_mul_norm_sin_le_norm_one_sub_sq hr0.le θ
        have hlow : 4 * r * θ ≤ Real.pi * ‖1 - z θ ^ 2‖ := by
          calc
            4 * r * θ = Real.pi * (2 * r * (2 / Real.pi * θ)) := by
              field_simp [Real.pi_ne_zero]; ring
            _ ≤ Real.pi * (2 * r * |Real.sin θ|) := by gcongr
            _ ≤ Real.pi * ‖1 - z θ ^ 2‖ := by gcongr
        have h4rθ : 0 < 4 * r * θ := by positivity
        calc
          H θ = (Real.pi * ‖1 - z θ ^ 2‖) ^ (-(1 / 2 : ℝ)) := rfl
          _ ≤ (4 * r * θ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos h4rθ hlow (by norm_num)
          _ = (4 * r) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)) :=
              Real.mul_rpow (by positivity) hθ_pos.le
      have hint_val :
          ∫ θ in (0 : ℝ)..(Real.pi / 2), (4 * r) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)) =
            (4 * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (Real.pi / 2)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))),
          Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0), sub_zero]
        congr 1
        rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        ring
      exact hmono.trans_eq hint_val
    have hint_norm :
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)‖ ≤
          ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := by
      have hf_cont : Continuous fun θ : ℝ ↦ F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I) := by
        have hF_cont : Continuous fun θ : ℝ ↦ F (z θ) := by
          have : ContinuousOn F (Metric.ball 0 1) := by
            intro w hw; exact (hF_an w hw).continuousAt.continuousWithinAt
          exact this.comp_continuous (by dsimp only [z]; fun_prop) hz_ball
        exact hF_cont.mul (by fun_prop)
      calc
        ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)‖
          ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by positivity)
        _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ :=
            intervalIntegral.integral_mono_on (by positivity)
              (hf_cont.norm.intervalIntegrable 0 (2 * Real.pi))
              (hH_cont.intervalIntegrable 0 (2 * Real.pi)) fun θ _ ↦ hpt_bd θ
    have hmain : (2 * Real.pi) * (hermiteFunction n x ^ 2 * r ^ n) ≤
        4 * ((4 * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (Real.pi / 2))) := by
      calc
        (2 * Real.pi) * (hermiteFunction n x ^ 2 * r ^ n)
          = ‖∫ θ in (0 : ℝ)..(2 * Real.pi), F (z θ) * Complex.exp (-(n : ℂ) * θ * Complex.I)‖ :=
            hnorm_lhs.symm
        _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), H θ := hint_norm
        _ = 4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), H θ := hquad_eq
        _ ≤ 4 * ((4 * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (Real.pi / 2))) := by gcongr
    have hrhs_eq :
        4 * ((4 * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (Real.pi / 2))) / (2 * Real.pi) =
          Real.sqrt (2 / Real.pi) / Real.sqrt r := by
      have h4r_inv : (4 * r) ^ (-(1 / 2 : ℝ)) = 1 / (2 * Real.sqrt r) := by
        rw [show (-(1 / 2 : ℝ)) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
          ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le],
          one_div]
      rw [h4r_inv, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity)]
      have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.2 hr0).ne'
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
      field_simp [Real.pi_ne_zero, hsr, hsp, hs2]
      rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt two_pos.le]
      ring
    calc
      hermiteFunction n x ^ 2 * r ^ n
        ≤ (4 * ((4 * r) ^ (-(1 / 2 : ℝ)) * (2 * Real.sqrt (Real.pi / 2)))) / (2 * Real.pi) :=
          (le_div_iff₀ (by positivity)).2 (by linarith)
      _ = Real.sqrt (2 / Real.pi) / Real.sqrt r := hrhs_eq
  have htend_lhs : Tendsto (fun r : ℝ ↦ hermiteFunction n x ^ 2 * r ^ n)
      (𝓝[<] 1) (𝓝 (hermiteFunction n x ^ 2)) := by
    have hcont : Continuous fun r : ℝ ↦ hermiteFunction n x ^ 2 * r ^ n := by fun_prop
    simpa only [one_pow, mul_one] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun r : ℝ ↦ Real.sqrt (2 / Real.pi) / Real.sqrt r)
      (𝓝[<] 1) (𝓝 (Real.sqrt (2 / Real.pi))) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (2 / Real.pi) / Real.sqrt r) 1 :=
      continuousAt_const.div Real.continuous_sqrt.continuousAt
        (by rw [Real.sqrt_one]; exact one_ne_zero)
    simpa only [Real.sqrt_one, div_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsq_le : hermiteFunction n x ^ 2 ≤ Real.sqrt (2 / Real.pi) := by
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with r hr1 hr0
    exact h_r hr0 hr1
  have hsq_eq : Real.sqrt (2 / Real.pi) = ((2 / Real.pi) ^ ((1 : ℝ) / 4)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hsq_eq, ← sq_abs (hermiteFunction n x)] at hsq_le
  exact (sq_le_sq₀ (abs_nonneg _) (Real.rpow_nonneg (by positivity) _)).1 hsq_le

/-- Strict uniform bound `|TauCeti.hermiteFunction n x| < 1` from Cramér's inequality and
`2 < π`. -/
public theorem abs_hermiteFunction_lt_one (n : ℕ) (x : ℝ) : |hermiteFunction n x| < 1 := by
  have h2pi : (2 / Real.pi : ℝ) < 1 :=
    (div_lt_one Real.pi_pos).2 (by linarith [Real.pi_gt_three])
  have hlt : (2 / Real.pi : ℝ) ^ ((1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one (by positivity) h2pi (by norm_num)
  exact (abs_hermiteFunction_le n x).trans_lt hlt

end HermiteCramerBound

end Real
