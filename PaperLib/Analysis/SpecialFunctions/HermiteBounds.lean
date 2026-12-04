/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.SpecialFunctions.Mehler
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Cramér's Inequality, Zero-Point Values, and Mehler Abel Summation for Hermite Functions

This module establishes pointwise uniform bounds, exact values at the origin, and the Mehler
approximate-identity Abel summation limit at `x = 0` for the orthonormal Hermite functions
`ψₙ(x) = Heₙ(x√2) exp (-x² / 2) / √(n! √π)` (`TauCeti.hermiteFunction`).

## Main results

- `PaperLib.Real.hermiteFunction_odd_zero`, `PaperLib.Real.hermiteFunction_even_zero`:
  exact values of `TauCeti.hermiteFunction n 0` (vanishing for odd `n` and closed factorial ratio
  for even `n`).
- `PaperLib.Real.hermiteFunction_sq_le_sqrt_two_div_pi`,
  `PaperLib.Real.abs_hermiteFunction_lt_one`, `PaperLib.Real.abs_hermiteFunction_le_one`,
  `PaperLib.Real.abs_aeval_hermite_mul_exp_le`,
  `PaperLib.Real.abs_aeval_hermite_mul_exp_quarter_le`:
  Cramér's inequality `ψₙ(x)² ≤ √(2 / π) < 1`, hence `|ψₙ(x)| < 1`, proved by continuing
  Mehler's diagonal generating series `∑ wⁿ ψₙ(x)²` to the complex unit disk and estimating
  its Fourier circle integral on `|w| = r < 1` via `2 / π * θ ≤ sin θ`.
- `PaperLib.Real.tendsto_hermite_abel_at_zero`,
  `PaperLib.Real.tsum_hermiteFunction_zero_eq_of_summable`:
  Mehler approximate-identity Abel limit at `x = 0` and its Abel-summable series corollary.

## References

- G. Szegő, *Orthogonal Polynomials*, AMS Colloquium Publications **23** (1939), Chapter V,
  §5.5 and §8.22.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set
open scoped ENNReal Nat RealInnerProductSpace Topology

namespace PaperLib.Real

/-! ### Exact values at the origin -/

/-- Every odd-index orthonormal Hermite function vanishes at the origin. -/
theorem hermiteFunction_odd_zero (k : ℕ) : TauCeti.hermiteFunction (2 * k + 1) 0 = 0 := by
  have h0 : (Polynomial.hermite (2 * k + 1)).coeff 0 = 0 := by
    simpa using Polynomial.coeff_hermite_of_odd_add (n := 2 * k + 1) (k := 0) (by simp)
  rw [TauCeti.hermiteFunction_def, zero_mul, ← Polynomial.coeff_zero_eq_aeval_zero', eq_intCast,
    h0, Int.cast_zero, zero_mul, zero_div]

/-- Exact closed form for even-index orthonormal Hermite functions at the origin:
`ψ_{2k}(0) = (-1)^k * (2k)! / (k! * 2^k * √((2k)! √π))`. -/
theorem hermiteFunction_even_zero (k : ℕ) :
    TauCeti.hermiteFunction (2 * k) 0 =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) /
        ((k.factorial : ℝ) * (2 : ℝ) ^ k *
          Real.sqrt (((2 * k).factorial : ℝ) * Real.sqrt Real.pi)) := by
  rw [TauCeti.hermiteFunction_def, zero_mul, zero_pow two_ne_zero, zero_div, neg_zero,
    Real.exp_zero, mul_one, ← Polynomial.coeff_zero_eq_aeval_zero', eq_intCast]
  have hcoeff := Polynomial.coeff_hermite_of_even_add (n := 2 * k) (k := 0) (by simp)
  rw [hcoeff]
  simp only [Nat.sub_zero, Nat.mul_div_cancel_left _ two_pos, Nat.choose_zero_right,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.cast_one,
    mul_one]
  have hdf : ((2 * k - 1)‼ : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) =
      ((2 * k).factorial : ℝ) := by
    have hnat : (2 * k - 1)‼ * (2 ^ k * k !) = (2 * k)! := by
      cases k with
      | zero => simp
      | succ m =>
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub]
        calc (2 * m + 1)‼ * (2 ^ (m + 1) * (m + 1)!)
            = (2 * m + 1)‼ * (2 * (m + 1))‼ := by rw [Nat.doubleFactorial_two_mul]
          _ = (2 * (m + 1))‼ * (2 * m + 1)‼ := mul_comm _ _
          _ = (2 * (m + 1))! := (Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)).symm
    exact_mod_cast hnat
  have h2k_ne : ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≠ 0 := by positivity
  rw [← hdf]
  field_simp [h2k_ne]

/-! ### Cramér's inequality via complex Mehler continuation -/

private noncomputable def complexMehlerDiag (x : ℝ) (w : ℂ) : ℂ :=
  ((Real.sqrt Real.pi : ℝ) : ℂ)⁻¹ * (1 - w ^ 2) ^ (-(1 / 2 : ℂ)) *
    Complex.exp (-((1 - w) / (1 + w)) * (x ^ 2 : ℂ))

private lemma normSq_lt_one_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) :
    w.re ^ 2 + w.im ^ 2 < 1 := by
  have hsq : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have hns : Complex.normSq w = ‖w‖ ^ 2 := by rw [Complex.normSq_eq_norm_sq]
  rw [← hns] at hsq
  simpa [Complex.normSq_apply, sq] using hsq

private lemma re_one_sub_sq_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w ^ 2).re := by
  have hnorm := normSq_lt_one_of_norm_lt_one hw
  have hre : (1 - w ^ 2).re = 1 - w.re ^ 2 + w.im ^ 2 := by
    simp [sq, Complex.mul_re]
    ring
  linarith [sq_nonneg w.im]

private lemma re_one_add_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 + w).re := by
  have hre : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h1 : -1 < w.re := by linarith [(abs_le.mp hre).1]
  simpa using by linarith

private lemma one_sub_sq_mem_slitPlane {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - w ^ 2) ∈ Complex.slitPlane :=
  Or.inl (re_one_sub_sq_pos hw)

private lemma one_sub_sq_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ^ 2 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.zero_re] at this
  linarith [re_one_sub_sq_pos hw]

private lemma one_add_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.zero_re] at this
  linarith [re_one_add_pos hw]

private lemma re_one_sub_div_one_add_nonneg {w : ℂ} (hw : ‖w‖ < 1) :
    0 ≤ ((1 - w) / (1 + w)).re := by
  have hdiv : ((1 - w) / (1 + w)).re =
      ((1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im) / Complex.normSq (1 + w) := by
    rw [Complex.div_re]
    ring
  rw [hdiv]
  have hnum : (1 - w).re * (1 + w).re + (1 - w).im * (1 + w).im =
      1 - (w.re ^ 2 + w.im ^ 2) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
      Complex.add_im, zero_sub, zero_add]
    ring
  rw [hnum]
  exact div_nonneg (sub_nonneg.mpr (normSq_lt_one_of_norm_lt_one hw).le)
    (Complex.normSq_nonneg _)

private lemma analyticOnNhd_complexMehlerDiag (x : ℝ) :
    AnalyticOnNhd ℂ (complexMehlerDiag x) (Metric.ball 0 1) := by
  intro w hw
  have hw1 : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h1w2 : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) w :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  have hcpow : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z ^ 2) ^ (-(1 / 2 : ℂ))) w :=
    h1w2.cpow analyticAt_const (one_sub_sq_mem_slitPlane hw1)
  have hfrac : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) / (1 + z)) w :=
    (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id)
      (one_add_ne_zero hw1)
  have hexp :
      AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (-((1 - z) / (1 + z)) * (x ^ 2 : ℂ))) w :=
    ((hfrac.neg).mul analyticAt_const).cexp
  exact (analyticAt_const.mul hcpow).mul hexp

private lemma complexMehlerDiag_ofReal (x : ℝ) {w : ℝ} (hw : |w| < 1) :
    complexMehlerDiag x (w : ℂ) = (Real.mehlerKernel w x x : ℂ) := by
  have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw two_ne_zero
  have h1w2 : 0 < 1 - w ^ 2 := sub_pos.mpr hw2
  have h1wa : 1 + w ≠ 0 := by linarith [(abs_lt.mp hw).1]
  have hcpow : ((1 - (w : ℂ) ^ 2) ^ (-(1 / 2 : ℂ))) =
      ((Real.sqrt (1 - w ^ 2))⁻¹ : ℝ) := by
    have hre : (1 - (w : ℂ) ^ 2) = ((1 - w ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have hexp : (-(1 / 2 : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; ring
    rw [hre, hexp, ← Complex.ofReal_cpow h1w2.le]
    congr 1
    rw [Real.rpow_neg h1w2.le, ← Real.sqrt_eq_rpow]
  have hexp : Complex.exp (-((1 - (w : ℂ)) / (1 + (w : ℂ))) * (x ^ 2 : ℂ)) =
      (Real.exp (-((1 - w) / (1 + w)) * x ^ 2) : ℝ) := by
    push_cast
    rfl
  have hker : Real.mehlerKernel w x x =
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (1 - w ^ 2))⁻¹ *
        Real.exp (-((1 - w) / (1 + w)) * x ^ 2) := by
    rw [Real.mehlerKernel_def, Real.sqrt_mul Real.pi_pos.le]
    have hpow : (1 + w ^ 2) * (x ^ 2 + x ^ 2) - 4 * w * x * x = 2 * (1 - w) ^ 2 * x ^ 2 := by
      ring
    have hden : 2 * (1 - w ^ 2) = 2 * (1 - w) * (1 + w) := by ring
    have h1w : 1 - w ≠ 0 := (sub_pos.mpr (abs_lt.mp hw).2).ne'
    rw [hpow, hden, show 2 * (1 - w) ^ 2 * x ^ 2 / (2 * (1 - w) * (1 + w)) =
      ((1 - w) / (1 + w)) * x ^ 2 by field_simp [h1w, h1wa]]
    rw [one_div, mul_inv, neg_mul]
  rw [complexMehlerDiag, hcpow, hexp, hker]
  push_cast
  ring

private lemma summable_hermiteFunction_sq_mul_pow (x : ℝ) {r : ℝ} (hr : |r| < 1) :
    Summable fun n : ℕ ↦ TauCeti.hermiteFunction n x ^ 2 * r ^ n := by
  have hs := (Real.hasSum_hermiteFunction_bilinear hr x x).summable
  refine hs.congr fun n ↦ ?_
  ring

private noncomputable def hermiteSqSeries (x : ℝ) (w : ℂ) : ℂ :=
  ∑' n : ℕ, (TauCeti.hermiteFunction n x ^ 2 : ℂ) * w ^ n

private lemma hasFPowerSeriesOnBall_hermiteSqSeries (x : ℝ) :
    HasFPowerSeriesOnBall (hermiteSqSeries x)
      (FormalMultilinearSeries.ofScalars ℂ
        fun n : ℕ ↦ (TauCeti.hermiteFunction n x ^ 2 : ℂ))
      0 1 := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (TauCeti.hermiteFunction n x ^ 2 : ℂ)
  have hr_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    have hrtop : r ≠ ⊤ := hr.ne_top
    set r' : ℝ := r.toReal
    have hr'0 : 0 ≤ r' := ENNReal.toReal_nonneg
    have hr'1 : r' < 1 := ENNReal.toReal_lt_of_lt_ofReal (by simpa using hr)
    have hs : Summable fun n : ℕ ↦ TauCeti.hermiteFunction n x ^ 2 * r' ^ n :=
      summable_hermiteFunction_sq_mul_pow x (by rw [abs_of_nonneg hr'0]; exact hr'1)
    obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.bddAbove_range
    have hrle : (r'.toNNReal : ℝ≥0∞) ≤ p.radius := by
      refine p.le_radius_of_bound C fun n ↦ ?_
      have hnorm : ‖p n‖ = TauCeti.hermiteFunction n x ^ 2 := by
        simp [p]
      have hmul : ‖p n‖ * r' ^ n ≤ C := by
        rw [hnorm]
        exact hC ⟨n, rfl⟩
      simpa [Real.toNNReal_of_nonneg hr'0] using hmul
    rw [← ENNReal.ofReal_toReal hrtop, ENNReal.ofReal_eq_coe_nnreal hr'0]
    simpa [Real.toNNReal_of_nonneg hr'0] using hrle
  refine ⟨hr_rad, zero_lt_one, fun {y} hy ↦ ?_⟩
  have hy1 : ‖y‖ < 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    exact (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg y) ENNReal.one_ne_top).mp
      (by simpa using hy)
  have hsum : HasSum (fun n : ℕ ↦ (TauCeti.hermiteFunction n x ^ 2 : ℂ) * y ^ n)
      (hermiteSqSeries x y) := by
    refine Summable.hasSum ?_
    have hs_norm : Summable fun n ↦ TauCeti.hermiteFunction n x ^ 2 * ‖y‖ ^ n :=
      summable_hermiteFunction_sq_mul_pow x (by rw [abs_of_nonneg (norm_nonneg y)]; exact hy1)
    refine Summable.of_norm_bounded hs_norm fun n ↦ ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, le_refl]
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, zero_add, mul_comm] using hsum

private lemma hermiteSqSeries_eq_complexMehlerDiag (x : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    hermiteSqSeries x w = complexMehlerDiag x w := by
  have han1 : AnalyticOnNhd ℂ (hermiteSqSeries x) (Metric.ball 0 1) :=
    (hasFPowerSeriesOnBall_hermiteSqSeries x).analyticOnNhd.mono fun z hz ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [Metric.mem_eball, edist_dist, dist_zero_right]
      exact (ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg z) ENNReal.one_ne_top).mpr
        (by simpa using hz)
  have han2 : AnalyticOnNhd ℂ (complexMehlerDiag x) (Metric.ball 0 1) :=
    analyticOnNhd_complexMehlerDiag x
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have hreal : ∀ r : ℝ, |r| < 1 → hermiteSqSeries x (r : ℂ) = complexMehlerDiag x (r : ℂ) := by
    intro r hr
    have hsum_real := Real.hasSum_hermiteFunction_bilinear hr x x
    have hsum_c := Complex.ofRealCLM.hasSum hsum_real
    have hsq : hermiteSqSeries x (r : ℂ) = (Real.mehlerKernel r x x : ℂ) := by
      refine HasSum.tsum_eq ?_
      refine hsum_c.congr_fun fun n ↦ ?_
      rw [Complex.ofRealCLM_apply]
      push_cast
      ring
    rw [hsq, complexMehlerDiag_ofReal x hr]
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), hermiteSqSeries x z = complexMehlerDiag x z := by
    have htend : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun r hr ↦
        Complex.ofReal_ne_zero.mpr hr
    have hev : ∀ᶠ r : ℝ in 𝓝 0,
        hermiteSqSeries x (r : ℂ) = complexMehlerDiag x (r : ℂ) :=
      Metric.eventually_nhds_iff.mpr ⟨1, one_pos, fun {r} hr ↦
        hreal r (by simpa [Real.dist_eq] using hr)⟩
    have hev' : ∀ᶠ r : ℝ in 𝓝[≠] 0,
        hermiteSqSeries x (r : ℂ) = complexMehlerDiag x (r : ℂ) :=
      nhdsWithin_le_nhds hev
    exact htend.frequently (p := fun z : ℂ ↦ hermiteSqSeries x z = complexMehlerDiag x z)
      hev'.frequently
  exact han1.eqOn_of_preconnected_of_frequently_eq han2 hpre (Metric.mem_ball_self zero_lt_one)
    hfreq (by simpa [Metric.mem_ball, dist_zero_right] using hw)

private lemma norm_one_sub_sq_mul_exp_sq (r θ : ℝ) :
    ‖1 - ((r : ℂ) * Complex.exp (Complex.I * θ)) ^ 2‖ ^ 2 =
      (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin θ ^ 2 := by
  set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hw2 : w ^ 2 = ((r ^ 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2
    ring
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hw2, Complex.exp_ofReal_mul_I]
  have hre : (1 - ((r ^ 2 : ℝ) : ℂ) * (↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I)).re =
      1 - r ^ 2 * Real.cos (2 * θ) := by
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (1 - ((r ^ 2 : ℝ) : ℂ) * (↑(Real.cos (2 * θ)) + ↑(Real.sin (2 * θ)) * Complex.I)).im =
      -(r ^ 2 * Real.sin (2 * θ)) := by
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [hre, him]
  have hcos : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := Real.cos_two_mul_eq_one_sub θ
  have htrig : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (2 * θ)
  nlinarith [hcos, htrig]

private lemma norm_complexMehlerDiag_le (x : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (θ : ℝ)
    (hsin : Real.sin θ ≠ 0) :
    ‖complexMehlerDiag x ((r : ℂ) * Complex.exp (Complex.I * θ))‖ ≤
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
  set w : ℂ := (r : ℂ) * Complex.exp (Complex.I * θ)
  have hwnorm : ‖w‖ = r := by
    dsimp only [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw1 : ‖w‖ < 1 := hwnorm ▸ hr1
  have hexp_le : ‖Complex.exp (-((1 - w) / (1 + w)) * (x ^ 2 : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre_div : 0 ≤ ((1 - w) / (1 + w)).re := re_one_sub_div_one_add_nonneg hw1
    have hre : (-((1 - w) / (1 + w)) * (x ^ 2 : ℂ)).re =
        -((1 - w) / (1 + w)).re * x ^ 2 := by
      have hcast : (x ^ 2 : ℂ) = ((x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hre_div) (sq_nonneg x)
  have hcpow_norm : ‖(1 - w ^ 2) ^ (-(1 / 2 : ℂ))‖ = ‖1 - w ^ 2‖ ^ (-(1 / 2 : ℝ)) := by
    rw [Complex.norm_cpow_of_ne_zero (one_sub_sq_ne_zero hw1)]
    have him : (-(1 / 2 : ℂ)).im = 0 := by simp
    have hre : (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) := by simp
    rw [him, hre, mul_zero, Real.exp_zero, div_one]
  have hlower : 2 * r * |Real.sin θ| ≤ ‖1 - w ^ 2‖ := by
    have hsq := norm_one_sub_sq_mul_exp_sq r θ
    have hle_sq : (2 * r * |Real.sin θ|) ^ 2 ≤ ‖1 - w ^ 2‖ ^ 2 := by
      rw [hsq, mul_pow, mul_pow, sq_abs]
      nlinarith [sq_nonneg (1 - r ^ 2)]
    exact (abs_le_of_sq_le_sq' hle_sq (norm_nonneg _)).2
  have hpos_sin : 0 < 2 * r * |Real.sin θ| := mul_pos (by positivity) (abs_pos.mpr hsin)
  have hcpow_le : ‖(1 - w ^ 2) ^ (-(1 / 2 : ℂ))‖ ≤
      (Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
    rw [hcpow_norm]
    have hle1 : ‖1 - w ^ 2‖ ^ (-(1 / 2 : ℝ)) ≤ (2 * r * |Real.sin θ|) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos_sin hlower (by norm_num)
    refine hle1.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (abs_nonneg _), Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]
  rw [complexMehlerDiag, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc (Real.sqrt Real.pi)⁻¹ * ‖(1 - w ^ 2) ^ (-(1 / 2 : ℂ))‖ *
        ‖Complex.exp (-((1 - w) / (1 + w)) * (x ^ 2 : ℂ))‖
      ≤ (Real.sqrt Real.pi)⁻¹ * ((Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) * 1 := by
        gcongr
    _ = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by ring

private lemma intervalIntegrable_abs_sin_rpow :
    IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) volume 0 (Real.pi / 2) := by
  have hmaj : IntervalIntegrable (fun θ : ℝ ↦ Real.sqrt (Real.pi / 2) * θ ^ (-(1 / 2 : ℝ)))
      volume 0 (Real.pi / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
  refine hmaj.mono_fun ?_ ?_
  · exact (by measurability :
      Measurable fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))).aestronglyMeasurable
  · rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
    have h0 : 0 < θ := hθ.1
    have hle : θ ≤ Real.pi / 2 := hθ.2
    have hsin : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin h0.le hle
    have hsin_pos : 0 < 2 / Real.pi * θ := by positivity
    have hsin_nn : 0 ≤ Real.sin θ := hsin_pos.le.trans hsin
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg h0.le _)),
      abs_of_nonneg hsin_nn]
    calc (Real.sin θ) ^ (-(1 / 2 : ℝ))
        ≤ (2 / Real.pi * θ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hsin_pos hsin (by norm_num)
      _ = (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)) :=
          Real.mul_rpow (by positivity) h0.le
      _ = Real.sqrt (Real.pi / 2) * θ ^ (-(1 / 2 : ℝ)) := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
            inv_div, ← Real.sqrt_div Real.pi_pos.le]

private lemma intervalIntegrable_abs_sin_rpow_two_pi :
    IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) volume 0 (2 * Real.pi) := by
  have h0 : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
      volume 0 (Real.pi / 2) := intervalIntegrable_abs_sin_rpow
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
      volume (Real.pi / 2) Real.pi := by
    have hsub := h0.comp_sub_left Real.pi
    have heq : (fun θ : ℝ ↦ (|Real.sin (Real.pi - θ)|) ^ (-(1 / 2 : ℝ))) =
        fun θ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
      ext θ
      rw [Real.sin_pi_sub]
    rw [heq, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    exact hsub.symm
  have hpi : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) volume 0 Real.pi :=
    h0.trans h1
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
      volume Real.pi (2 * Real.pi) := by
    have hadd := hpi.comp_sub_right Real.pi
    have heq : (fun θ : ℝ ↦ (|Real.sin (θ - Real.pi)|) ^ (-(1 / 2 : ℝ))) =
        fun θ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
      ext θ
      rw [Real.sin_sub_pi, abs_neg]
    rw [heq, zero_add, ← two_mul] at hadd
    exact hadd
  exact hpi.trans h2

private lemma integral_abs_sin_rpow_two_pi_le :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) ≤ 4 * Real.pi := by
  have h0 : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
      volume 0 (Real.pi / 2) := intervalIntegrable_abs_sin_rpow
  have h1 : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
      volume (Real.pi / 2) Real.pi := by
    have hsub := h0.comp_sub_left Real.pi
    have heq : (fun θ : ℝ ↦ (|Real.sin (Real.pi - θ)|) ^ (-(1 / 2 : ℝ))) =
        fun θ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
      ext θ
      rw [Real.sin_pi_sub]
    rw [heq, sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hsub
    exact hsub.symm
  have hpi : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) volume 0 Real.pi :=
    h0.trans h1
  have h2 : IntervalIntegrable (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
      volume Real.pi (2 * Real.pi) := by
    have hadd := hpi.comp_sub_right Real.pi
    have heq : (fun θ : ℝ ↦ (|Real.sin (θ - Real.pi)|) ^ (-(1 / 2 : ℝ))) =
        fun θ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
      ext θ
      rw [Real.sin_sub_pi, abs_neg]
    rw [heq, zero_add, ← two_mul] at hadd
    exact hadd
  have hsym1 : (∫ θ in (Real.pi / 2)..Real.pi, (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.sin_pi_sub]
  have hsym2 : (∫ θ in Real.pi..(2 * Real.pi), (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) =
      ∫ θ in (0 : ℝ)..Real.pi, (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
    have h := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) Real.pi (a := 0) (b := Real.pi)
    simp only [Real.sin_add_pi, abs_neg, zero_add, ← two_mul] at h
    exact h.symm
  have hsplit : (∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hpi h2, hsym2,
      ← intervalIntegral.integral_add_adjacent_intervals h0 h1, hsym1]
    ring
  have hhalf : (∫ θ in (0 : ℝ)..(Real.pi / 2), (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) ≤ Real.pi := by
    have hmaj : IntervalIntegrable (fun θ : ℝ ↦ Real.sqrt (Real.pi / 2) * θ ^ (-(1 / 2 : ℝ)))
        volume 0 (Real.pi / 2) :=
      (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul _
    have hmono : (∫ θ in (0 : ℝ)..(Real.pi / 2), (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.pi / 2) * θ ^ (-(1 / 2 : ℝ)) := by
      refine intervalIntegral.integral_mono_ae_restrict Real.pi_div_two_pos.le h0 hmaj ?_
      rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      rcases eq_or_lt_of_le hθ.1 with rfl | h0θ
      · simp [Real.zero_rpow]
      · have hle : θ ≤ Real.pi / 2 := hθ.2
        have hsin : 2 / Real.pi * θ ≤ Real.sin θ := Real.mul_le_sin h0θ.le hle
        have hsin_pos : 0 < 2 / Real.pi * θ := by positivity
        rw [abs_of_nonneg (hsin_pos.le.trans hsin)]
        calc (Real.sin θ) ^ (-(1 / 2 : ℝ))
            ≤ (2 / Real.pi * θ) ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hsin_pos hsin (by norm_num)
          _ = (2 / Real.pi) ^ (-(1 / 2 : ℝ)) * θ ^ (-(1 / 2 : ℝ)) :=
              Real.mul_rpow (by positivity) h0θ.le
          _ = Real.sqrt (Real.pi / 2) * θ ^ (-(1 / 2 : ℝ)) := by
              rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num),
                inv_div, ← Real.sqrt_div Real.pi_pos.le]
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    have hhalf_eq : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
    rw [hhalf_eq, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
    have hsqrt_sq : Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2) = Real.pi / 2 :=
      Real.mul_self_sqrt (by positivity)
    calc Real.sqrt (Real.pi / 2) * (Real.sqrt (Real.pi / 2) / (1 / 2))
        = 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) := by ring
      _ = 2 * (Real.pi / 2) := by rw [hsqrt_sq]
      _ = Real.pi := by ring
  rw [hsplit]
  linarith

private lemma integral_cexp_int_two_pi (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * m * θ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hIm : Complex.I * (m : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt
          (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * θ)) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (m : ℂ) * (t : ℂ))
          (Complex.I * (m : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (Complex.I * (m : ℂ))
      refine (hlin.cexp.div_const (Complex.I * (m : ℂ))).congr_deriv ?_
      change Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)) * (Complex.I * (m : ℂ)) /
          (Complex.I * (m : ℂ)) = Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ))
      field_simp [hIm]
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * t)) volume 0
        (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      · fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp (Complex.I * (m : ℂ) * (2 * Real.pi : ℝ)) = 1 := by
      have hmul : Complex.I * (m : ℂ) * (2 * Real.pi : ℝ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma hermiteFunction_sq_mul_pow_le (n : ℕ) (x : ℝ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    TauCeti.hermiteFunction n x ^ 2 * r ^ n ≤ Real.sqrt (2 / (Real.pi * r)) := by
  let w : ℝ → ℂ := fun θ ↦ (r : ℂ) * Complex.exp (Complex.I * θ)
  let u : ℕ → ℝ → ℂ := fun k θ ↦
    (TauCeti.hermiteFunction k x ^ 2 * r ^ k : ℂ) * Complex.exp (Complex.I * ((k : ℤ) - n) * θ)
  have hsum_pt : ∀ θ : ℝ,
      HasSum (fun k : ℕ ↦ u k θ)
        (Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)) := by
    intro θ
    have hwnorm_eq : ‖w θ‖ = r := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hwnorm : ‖w θ‖ < 1 := hwnorm_eq ▸ hr1
    rw [← hermiteSqSeries_eq_complexMehlerDiag x hwnorm]
    have hs : Summable fun k : ℕ ↦ (TauCeti.hermiteFunction k x ^ 2 : ℂ) * (w θ) ^ k := by
      refine Summable.of_norm_bounded (g := fun k ↦ TauCeti.hermiteFunction k x ^ 2 * r ^ k)
        (summable_hermiteFunction_sq_mul_pow x (by rw [abs_of_pos hr0]; exact hr1)) fun k ↦ ?_
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hwnorm_eq,
        le_refl]
    have hsmul := hs.hasSum.mul_left (Complex.exp (-Complex.I * n * θ))
    refine hsmul.congr_fun fun k ↦ ?_
    dsimp only [u, w]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hexp_mul : Complex.exp (-Complex.I * n * θ) *
        ((TauCeti.hermiteFunction k x ^ 2 : ℂ) *
          ((r : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * θ)))) =
        (TauCeti.hermiteFunction k x ^ 2 * (r : ℂ) ^ k) *
          (Complex.exp (-Complex.I * n * θ) * Complex.exp ((k : ℂ) * (Complex.I * θ))) := by ring
    rw [hexp_mul, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  have htsum_eq : ∀ θ : ℝ,
      Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ) = ∑' k : ℕ, u k θ :=
    fun θ ↦ (hsum_pt θ).tsum_eq.symm
  have hmeas_u : ∀ k : ℕ, AEStronglyMeasurable (u k) (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    fun k ↦ (Continuous.aestronglyMeasurable (by dsimp only [u]; fun_prop)).restrict
  have hfin : (∑' k : ℕ, ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖u k θ‖ₑ) ≠ ⊤ := by
    have hterm : ∀ k : ℕ, ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖u k θ‖ₑ =
        ENNReal.ofReal (2 * Real.pi) *
          ENNReal.ofReal (TauCeti.hermiteFunction k x ^ 2 * r ^ k) := by
      intro k
      have hnorm_u : ∀ θ : ℝ, ‖u k θ‖ₑ =
          ENNReal.ofReal (TauCeti.hermiteFunction k x ^ 2 * r ^ k) := by
        intro θ
        rw [← ofReal_norm]
        congr 1
        dsimp only [u]
        have harg : Complex.I * ((k : ℤ) - n) * (θ : ℂ) =
            ((((((k : ℤ) - n : ℤ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, mul_one,
          norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg hr0.le]
      simp_rw [hnorm_u]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    simp_rw [hterm, ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have hs := summable_hermiteFunction_sq_mul_pow x (by rw [abs_of_pos hr0]; exact hr1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  have hint_tsum := MeasureTheory.integral_tsum hmeas_u hfin
  have hcoeff_eq :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)) =
      (2 * Real.pi : ℂ) * (TauCeti.hermiteFunction n x ^ 2 * r ^ n : ℂ) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      show (fun θ : ℝ ↦ Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)) =
        fun θ : ℝ ↦ ∑' k : ℕ, u k θ from funext htsum_eq,
      hint_tsum]
    have heval : ∀ k : ℕ, ∫ θ in Ioc 0 (2 * Real.pi), u k θ =
        if k = n then (2 * Real.pi : ℂ) * (TauCeti.hermiteFunction n x ^ 2 * r ^ n : ℂ)
        else 0 := by
      intro k
      rw [← intervalIntegral.integral_of_le (by positivity)]
      have heq_u : (fun θ : ℝ ↦ u k θ) =
          fun θ : ℝ ↦ (TauCeti.hermiteFunction k x ^ 2 * r ^ k : ℂ) *
            Complex.exp (Complex.I * (((k : ℤ) - n : ℤ) : ℂ) * θ) := by
        ext θ; dsimp only [u]; push_cast; rfl
      rw [heq_u, intervalIntegral.integral_const_mul, integral_cexp_int_two_pi ((k : ℤ) - n)]
      split_ifs with hkn hkn2
      · subst hkn2; ring
      · exfalso; apply hkn2; omega
      · exfalso; apply hkn; omega
      · simp
    simp_rw [heval, tsum_ite_eq]
  have hnorm_lhs : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)‖ =
      2 * Real.pi * (TauCeti.hermiteFunction n x ^ 2 * r ^ n) := by
    rw [hcoeff_eq, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      show (TauCeti.hermiteFunction n x ^ 2 * (r : ℂ) ^ n) =
        ((TauCeti.hermiteFunction n x ^ 2 * r ^ n : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hnorm_le :
      ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)‖ ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
    have hcont_lhs : IntervalIntegrable
        (fun θ ↦ Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ))
        volume 0 (2 * Real.pi) := by
      refine Continuous.intervalIntegrable ?_ 0 (2 * Real.pi)
      have hcont_mehl : Continuous (fun θ : ℝ ↦ complexMehlerDiag x (w θ)) :=
        ((analyticOnNhd_complexMehlerDiag x).continuousOn).comp_continuous
          (continuous_const.mul ((continuous_const.mul Complex.continuous_ofReal).cexp))
          fun θ ↦ by
            rw [Metric.mem_ball, dist_zero_right]
            dsimp only [w]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
              mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
            exact hr1
      exact ((continuous_const.mul Complex.continuous_ofReal).cexp).mul hcont_mehl
    have hcont_rhs : IntervalIntegrable
        (fun θ : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ *
          (|Real.sin θ|) ^ (-(1 / 2 : ℝ)))
        volume 0 (2 * Real.pi) :=
      intervalIntegrable_abs_sin_rpow_two_pi.const_mul _
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)‖
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖Complex.exp (-Complex.I * n * θ) * complexMehlerDiag x (w θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ)) := by
          refine intervalIntegral.integral_mono_ae_restrict (by positivity)
            hcont_lhs.norm hcont_rhs ?_
          rw [Filter.EventuallyLE, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
          have hfin_pts : ∀ᵐ θ ∂volume, θ ∉ ({(0 : ℝ), Real.pi, 2 * Real.pi} : Set ℝ) := by
            rw [ae_iff]
            have heq : {θ : ℝ | ¬θ ∉ ({(0 : ℝ), Real.pi, 2 * Real.pi} : Set ℝ)} =
                {(0 : ℝ), Real.pi, 2 * Real.pi} := by
              ext θ; exact not_not
            rw [heq]
            exact (Set.toFinite _).measure_zero volume
          filter_upwards [hfin_pts] with θ hnot hθ
          have hsin : Real.sin θ ≠ 0 := by
            have hne_0 : θ ≠ 0 := fun h ↦ hnot (by simp [h])
            have hne_pi : θ ≠ Real.pi := fun h ↦ hnot (by simp [h])
            have hne_2pi : θ ≠ 2 * Real.pi := fun h ↦ hnot (by simp [h])
            have h0_lt : 0 < θ := lt_of_le_of_ne hθ.1 hne_0.symm
            rcases lt_or_gt_of_ne hne_pi with hlt | hgt
            · exact (Real.sin_pos_of_pos_of_lt_pi h0_lt hlt).ne'
            · have hlt2 : θ < 2 * Real.pi := lt_of_le_of_ne hθ.2 hne_2pi
              have hs_pos : 0 < Real.sin (θ - Real.pi) :=
                Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith)
              rw [← neg_ne_zero, ← Real.sin_sub_pi]
              exact hs_pos.ne'
          have hcexp : ‖Complex.exp (-Complex.I * n * θ)‖ = 1 := by
            have harg : -Complex.I * (n : ℂ) * (θ : ℂ) =
                ((((-(n : ℝ) * θ) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I]
          rw [norm_mul, hcexp, one_mul]
          exact norm_complexMehlerDiag_le x hr0 hr1 θ hsin
  have hint_const :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (|Real.sin θ|) ^ (-(1 / 2 : ℝ))) ≤
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (4 * Real.pi) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left integral_abs_sin_rpow_two_pi_le (by positivity)
  have hcomb : 2 * Real.pi * (TauCeti.hermiteFunction n x ^ 2 * r ^ n) ≤
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * (4 * Real.pi) :=
    hnorm_lhs ▸ (hnorm_le.trans hint_const)
  have hdiv : TauCeti.hermiteFunction n x ^ 2 * r ^ n ≤
      (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * 2 := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    nlinarith [hcomb]
  refine hdiv.trans_eq ?_
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * r))⁻¹ * 2)]
  congr 1
  rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- **Cramér's inequality for orthonormal Hermite functions**: `ψₙ(x)² ≤ √(2 / π)` for all
`n : ℕ` and `x : ℝ`. -/
theorem hermiteFunction_sq_le_sqrt_two_div_pi (n : ℕ) (x : ℝ) :
    TauCeti.hermiteFunction n x ^ 2 ≤ Real.sqrt (2 / Real.pi) := by
  have ht1 : Filter.Tendsto (fun r : ℝ ↦ TauCeti.hermiteFunction n x ^ 2 * r ^ n)
      (𝓝[<] 1) (𝓝 (TauCeti.hermiteFunction n x ^ 2)) := by
    have hpow : Filter.Tendsto (fun r : ℝ ↦ r ^ n) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ n)) :=
      ((continuous_id (X := ℝ)).pow n).continuousWithinAt.tendsto
    simpa using (tendsto_const_nhds.mul hpow)
  have ht2 : Filter.Tendsto (fun r : ℝ ↦ Real.sqrt (2 / (Real.pi * r)))
      (𝓝[<] 1) (𝓝 (Real.sqrt (2 / Real.pi))) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ Real.sqrt (2 / (Real.pi * r))) 1 := by
      refine ContinuousAt.sqrt ?_
      exact continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero Real.pi_pos.ne' one_ne_zero)
    simpa using hcont.continuousWithinAt.tendsto
  refine le_of_tendsto_of_tendsto ht1 ht2 ?_
  exact Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun r hr ↦
    hermiteFunction_sq_mul_pow_le n x hr.1 hr.2

/-- Strict Cramér bound: `|ψₙ(x)| < 1` for all `n : ℕ` and `x : ℝ`. -/
theorem abs_hermiteFunction_lt_one (n : ℕ) (x : ℝ) :
    |TauCeti.hermiteFunction n x| < 1 := by
  have hsq : |TauCeti.hermiteFunction n x| ^ 2 < 1 := by
    rw [sq_abs]
    have hlt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    exact (hermiteFunction_sq_le_sqrt_two_div_pi n x).trans_lt
      (by simpa using Real.sqrt_lt_sqrt (by positivity) hlt)
  nlinarith [abs_nonneg (TauCeti.hermiteFunction n x)]

/-- Non-strict Cramér bound: `|ψₙ(x)| ≤ 1` for all `n : ℕ` and `x : ℝ`. -/
theorem abs_hermiteFunction_le_one (n : ℕ) (x : ℝ) :
    |TauCeti.hermiteFunction n x| ≤ 1 :=
  (abs_hermiteFunction_lt_one n x).le

/-- Unnormalized Hermite bound: `|Heₙ(x√2) exp (-x² / 2)| ≤ √(n! √π)`. -/
theorem abs_aeval_hermite_mul_exp_le (n : ℕ) (x : ℝ) :
    |aeval (x * Real.sqrt 2) (hermite n) * Real.exp (-(x ^ 2 / 2))| ≤
      Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  have hle := abs_hermiteFunction_le_one n x
  rw [TauCeti.hermiteFunction_def, abs_div,
    abs_of_pos (TauCeti.sqrt_factorial_mul_sqrt_pi_pos n)] at hle
  exact (div_le_one (TauCeti.sqrt_factorial_mul_sqrt_pi_pos n)).mp hle

/-- Probabilists' Hermite bound: `|Heₙ(y) exp (-y² / 4)| ≤ √(n! √π)`. -/
theorem abs_aeval_hermite_mul_exp_quarter_le (n : ℕ) (y : ℝ) :
    |aeval y (hermite n) * Real.exp (-(y ^ 2 / 4))| ≤
      Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) := by
  have h := abs_aeval_hermite_mul_exp_le n (y / Real.sqrt 2)
  have harg : y / Real.sqrt 2 * Real.sqrt 2 = y :=
    div_mul_cancel₀ y (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hexp : (y / Real.sqrt 2) ^ 2 / 2 = y ^ 2 / 4 := by
    rw [div_pow, Real.sq_sqrt zero_lt_two.le]
    ring
  simpa only [harg, hexp] using h

/-! ### Mehler approximate-identity Abel summation at the origin -/

private lemma abel_hermite_pairing_eq {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun x : ℝ ↦ g x ^ 2 * Real.exp (-x ^ 2)) volume)
    {w : ℝ} (hw : |w| < 1) :
    HasSum
      (fun n : ℕ ↦
        w ^ n * (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
          TauCeti.hermiteFunction n 0)
      (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * Real.mehlerKernel w x 0) ∧
      Integrable (fun x : ℝ ↦ g x * Real.exp (-(x ^ 2 / 2)) * Real.mehlerKernel w x 0) volume := by
  let f : ℝ → ℝ := fun x ↦ g x * Real.exp (-(x ^ 2 / 2))
  have hf_meas : AEStronglyMeasurable f volume :=
    hg_meas.mul (Continuous.aestronglyMeasurable (by fun_prop))
  have hf_sq : Integrable (fun x : ℝ ↦ f x ^ 2) volume := by
    refine hg_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring_nf
  have hf_mem : MemLp f 2 volume := (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq
  let F : Lp ℝ 2 volume := hf_mem.toLp f
  let u : ℕ → Lp ℝ 2 volume := fun n ↦
    (w ^ n * TauCeti.hermiteFunction n 0) • TauCeti.hermiteFunctionLp ℝ n
  have hu_norm : ∀ n : ℕ, ‖u n‖ ≤ |w| ^ n := by
    intro n
    dsimp only [u]
    rw [norm_smul, TauCeti.norm_hermiteFunctionLp, mul_one, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg w) n) (abs_hermiteFunction_le_one n 0)
  have hu_summable_norm : Summable fun n : ℕ ↦ ‖u n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hu_norm
      (summable_geometric_of_lt_one (abs_nonneg w) hw)
  have hu_summable : Summable u := hu_summable_norm.of_norm
  have hu_enorm : (∑' n : ℕ, ‖u n‖ₑ) ≠ ⊤ := by
    have heq : ∀ n : ℕ, ‖u n‖ₑ = ENNReal.ofReal ‖u n‖ := fun n ↦ (ofReal_norm (u n)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hu_summable_norm]
    exact ENNReal.ofReal_ne_top
  let S : Lp ℝ 2 volume := ∑' n : ℕ, u n
  have hS_ae : ⇑S =ᵐ[volume] fun x : ℝ ↦ Real.mehlerKernel w x 0 := by
    have hcoe := MeasureTheory.Lp.coeFn_tsum hu_enorm
    have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, (u n) x =
        w ^ n * TauCeti.hermiteFunction n x * TauCeti.hermiteFunction n 0 := by
      rw [ae_all_iff]
      intro n
      have hsm : ⇑(u n) =ᵐ[volume]
          fun x ↦ (w ^ n * TauCeti.hermiteFunction n 0) • ⇑(TauCeti.hermiteFunctionLp ℝ n) x :=
        Lp.coeFn_smul _ _
      filter_upwards [hsm, TauCeti.coeFn_hermiteFunctionLp_real n] with x h1 h2
      rw [h1, h2, smul_eq_mul]
      ring
    filter_upwards [hcoe, hall] with x hx1 hx2
    rw [hx1]
    simp_rw [hx2]
    exact (Real.hasSum_hermiteFunction_bilinear hw x 0).tsum_eq
  have hint_prod : Integrable (fun x : ℝ ↦ f x * Real.mehlerKernel w x 0) volume := by
    have hmem_m : MemLp (fun x : ℝ ↦ Real.mehlerKernel w x 0) 2 volume :=
      (Lp.memLp S).ae_eq hS_ae
    exact (hf_mem.integrable_mul hmem_m).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨?_, hint_prod⟩
  let L : Lp ℝ 2 volume →L[ℝ] ℝ := innerSL ℝ F
  have hhas_sum := L.hasSum hu_summable.hasSum
  have hinner_S : L S = ∫ x : ℝ, f x * Real.mehlerKernel w x 0 := by
    change inner ℝ F S = ∫ x : ℝ, f x * Real.mehlerKernel w x 0
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, hS_ae] with x hFx hSx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hFx, hSx, mul_comm]
  rw [hinner_S] at hhas_sum
  refine hhas_sum.congr_fun fun n ↦ ?_
  change (w ^ n * ∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
      TauCeti.hermiteFunction n 0 = inner ℝ F (u n)
  dsimp only [u]
  rw [inner_smul_right, MeasureTheory.L2.inner_def]
  have hint_n : (∫ x : ℝ, inner ℝ (F x) ((TauCeti.hermiteFunctionLp ℝ n) x)) =
      ∫ x : ℝ, f x * TauCeti.hermiteFunction n x := by
    refine integral_congr_ae ?_
    filter_upwards [hf_mem.coeFn_toLp, TauCeti.coeFn_hermiteFunctionLp_real n] with x hFx hpx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hFx, hpx, mul_comm]
  rw [hint_n]
  dsimp only [f]
  ring

private noncomputable def abelGaussKernel (w x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi * (1 - w ^ 2)))⁻¹ * Real.exp (-(x ^ 2 / (1 - w ^ 2)))

private lemma mul_mehlerKernel_zero_eq (w x : ℝ) (hw : |w| < 1) :
    Real.exp (-(x ^ 2 / 2)) * Real.mehlerKernel w x 0 = abelGaussKernel w x := by
  have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw two_ne_zero
  have h1w2 : (1 - w ^ 2 : ℝ) ≠ 0 := (sub_pos.mpr hw2).ne'
  rw [Real.mehlerKernel_def, abelGaussKernel, one_div, mul_comm (Real.exp (-(x ^ 2 / 2)))]
  simp only [zero_pow two_ne_zero, add_zero, mul_zero, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp [h1w2]
  ring

private lemma integral_abelGaussKernel {w : ℝ} (hw : |w| < 1) :
    (∫ x : ℝ, abelGaussKernel w x) = 1 := by
  have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw two_ne_zero
  have h1w2 : 0 < 1 - w ^ 2 := sub_pos.mpr hw2
  rw [show (fun x ↦ abelGaussKernel w x) =
      fun x ↦ (Real.sqrt (Real.pi * (1 - w ^ 2)))⁻¹ * Real.exp (-(1 - w ^ 2)⁻¹ * x ^ 2) from
    funext fun x ↦ by simp [abelGaussKernel, div_eq_inv_mul, neg_mul]]
  rw [integral_const_mul, integral_gaussian (1 - w ^ 2)⁻¹, div_inv_eq_mul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr (mul_pos Real.pi_pos h1w2)).ne']

private lemma integrable_abelGaussKernel {w : ℝ} (hw : |w| < 1) :
    Integrable (abelGaussKernel w) volume := by
  have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw two_ne_zero
  have h1w2 : 0 < 1 - w ^ 2 := sub_pos.mpr hw2
  have hb : 0 < (1 - w ^ 2)⁻¹ := inv_pos.mpr h1w2
  rw [show (abelGaussKernel w) =
      fun x ↦ (Real.sqrt (Real.pi * (1 - w ^ 2)))⁻¹ * Real.exp (-(1 - w ^ 2)⁻¹ * x ^ 2) from
    funext fun x ↦ by simp [abelGaussKernel, div_eq_inv_mul, neg_mul]]
  exact (integrable_exp_neg_mul_sq hb).const_mul _

/-- **Mehler approximate-identity Abel limit at `x = 0`**: for any measurable function `g : ℝ → ℝ`
that is continuous at `0` and satisfies `g(x)² exp (-x²) ∈ L¹(ℝ)`, the Abel-weighted Hermite
expansion `∑' n, wⁿ (∫ x, g(x) exp (-x² / 2) ψₙ(x)) ψₙ(0)` converges to `g(0)` as
`w → 1⁻`. -/
theorem tendsto_hermite_abel_at_zero {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun x : ℝ ↦ g x ^ 2 * Real.exp (-x ^ 2)) volume)
    (hg_cont : ContinuousAt g 0) :
    Filter.Tendsto
      (fun w : ℝ ↦ ∑' n : ℕ,
        w ^ n * (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
          TauCeti.hermiteFunction n 0)
      (𝓝[<] 1) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  let hfun : ℝ → ℝ := fun x ↦ |g x - g 0| * Real.exp (-(x ^ 2 / 2))
  have hh_meas : AEStronglyMeasurable hfun volume :=
    ((hg_meas.sub aestronglyMeasurable_const).norm).mul
      (Continuous.aestronglyMeasurable (f := fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) (by fun_prop))
  have hh_sq_bound : ∀ x : ℝ, ‖hfun x ^ 2‖ ≤
      2 * (g x ^ 2 * Real.exp (-x ^ 2)) + 2 * (g 0 ^ 2 * Real.exp (-x ^ 2)) := by
    intro x
    dsimp only [hfun]
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq_abs, ← Real.exp_nat_mul]
    have hexp_eq : Real.exp ((2 : ℕ) * -(x ^ 2 / 2)) = Real.exp (-x ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hsq : (g x - g 0) ^ 2 ≤ 2 * g x ^ 2 + 2 * g 0 ^ 2 := by nlinarith [sq_nonneg (g x + g 0)]
    have hexp_nn : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right hsq hexp_nn]
  have hh_sq_int : Integrable (fun x : ℝ ↦ hfun x ^ 2) volume := by
    have hmaj : Integrable (fun x : ℝ ↦
        2 * (g x ^ 2 * Real.exp (-x ^ 2)) + 2 * (g 0 ^ 2 * Real.exp (-x ^ 2))) volume :=
      (hg_int.const_mul 2).add
        (((integrable_exp_neg_mul_sq one_pos).const_mul (g 0 ^ 2)).const_mul 2 |>.congr
          (Filter.Eventually.of_forall fun x ↦ by simp))
    exact hmaj.mono' (hh_meas.pow 2) (Filter.Eventually.of_forall hh_sq_bound)
  have hh_mem : MemLp hfun 2 volume := (memLp_two_iff_integrable_sq hh_meas).mpr hh_sq_int
  let qfun : ℝ → ℝ := fun x ↦ Real.exp (-(x ^ 2 / 4))
  have hq_mem : MemLp qfun 2 volume := by
    refine (memLp_two_iff_integrable_sq
      (Continuous.aestronglyMeasurable (by fun_prop))).mpr ?_
    have hq_int : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by positivity)
    refine hq_int.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [qfun]
    rw [← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hhq_int : Integrable (fun x : ℝ ↦ hfun x * qfun x) volume :=
    (hh_mem.integrable_mul hq_mem).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  set IH : ℝ := ∫ x : ℝ, hfun x * qfun x
  have hscale_tend : Filter.Tendsto
      (fun w : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
        Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹)) * IH)
      (𝓝[<] 1) (𝓝 0) := by
    have hlim_u : Filter.Tendsto (fun t : ℝ ↦ t * Real.exp (-(δ ^ 2 / 4) * t))
        atTop (𝓝 0) := by
      have hc : 0 < δ ^ 2 / 4 := by positivity
      have hlim_c : Filter.Tendsto (fun t : ℝ ↦ (δ ^ 2 / 4) * t) atTop atTop :=
        tendsto_const_nhds.pos_mul_atTop hc tendsto_id
      have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hlim_c).const_mul
        (δ ^ 2 / 4)⁻¹
      rw [mul_zero] at hlim
      refine hlim.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      rw [pow_one, neg_mul]
      field_simp [hc.ne']
    have hinv_tend : Filter.Tendsto (fun w : ℝ ↦ (1 - w ^ 2)⁻¹) (𝓝[<] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : ContinuousAt (fun w : ℝ ↦ 1 - w ^ 2) 1 := by fun_prop
        simpa using hcont.continuousWithinAt.tendsto
      · exact Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun w hw ↦ by
          change 0 < 1 - w ^ 2
          nlinarith [hw.1, hw.2]
    have hmul := (tendsto_const_nhds (x := (Real.sqrt Real.pi)⁻¹).mul
      (hlim_u.comp hinv_tend)).mul_const IH
    simpa using hmul
  have hev_w : ∀ᶠ w in 𝓝[<] (1 : ℝ), w ∈ Ioo (0 : ℝ) 1 ∧
      (Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
        Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹)) * IH < ε / 2 := by
    have hioo : ∀ᶠ w in 𝓝[<] (1 : ℝ), w ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    refine hioo.and ?_
    refine (Metric.tendsto_nhds.mp hscale_tend (ε / 2) (half_pos hε)).mono fun w hw ↦ ?_
    have hlt := hw
    rw [Real.dist_eq, sub_zero, abs_lt] at hlt
    exact hlt.2
  refine hev_w.mono fun w ⟨hw_ioo, hw_small⟩ ↦ ?_
  have hw_abs : |w| < 1 := abs_lt.mpr ⟨by linarith [hw_ioo.1], hw_ioo.2⟩
  obtain ⟨hhas, hint_mehl⟩ := abel_hermite_pairing_eq hg_meas hg_int hw_abs
  have hsum_eq : (∑' n : ℕ,
      w ^ n * (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
        TauCeti.hermiteFunction n 0) = ∫ x : ℝ, g x * abelGaussKernel w x := by
    rw [hhas.tsum_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, mul_mehlerKernel_zero_eq w x hw_abs]
  have hint_g : Integrable (fun x : ℝ ↦ g x * abelGaussKernel w x) volume := by
    refine hint_mehl.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [mul_assoc, mul_mehlerKernel_zero_eq w x hw_abs]
  have hint_diff : Integrable (fun x : ℝ ↦ (g x - g 0) * abelGaussKernel w x) volume :=
    (hint_g.sub ((integrable_abelGaussKernel hw_abs).const_mul (g 0))).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [Pi.sub_apply]; ring)
  have hint_abs : Integrable (fun x : ℝ ↦ |g x - g 0| * abelGaussKernel w x) volume := by
    refine hint_diff.norm.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (a := abelGaussKernel w x) (by dsimp only [abelGaussKernel]; positivity)]
  rw [hsum_eq, Real.dist_eq]
  have hconst_int : g 0 = ∫ x : ℝ, g 0 * abelGaussKernel w x := by
    rw [integral_const_mul, integral_abelGaussKernel hw_abs, mul_one]
  have hdiff_int : (∫ x : ℝ, g x * abelGaussKernel w x) - g 0 =
      ∫ x : ℝ, (g x - g 0) * abelGaussKernel w x := by
    conv_lhs => rw [hconst_int]
    rw [← integral_sub hint_g ((integrable_abelGaussKernel hw_abs).const_mul (g 0))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  rw [hdiff_int]
  have hle_norm : |∫ x : ℝ, (g x - g 0) * abelGaussKernel w x| ≤
      ∫ x : ℝ, |g x - g 0| * abelGaussKernel w x := by
    calc |∫ x : ℝ, (g x - g 0) * abelGaussKernel w x|
        = ‖∫ x : ℝ, (g x - g 0) * abelGaussKernel w x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : ℝ, ‖(g x - g 0) * abelGaussKernel w x‖ := norm_integral_le_integral_norm _
      _ = ∫ x : ℝ, |g x - g 0| * abelGaussKernel w x := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (a := abelGaussKernel w x) (by dsimp only [abelGaussKernel]; positivity)]
  let s : Set ℝ := {x : ℝ | |x| < δ}
  have hs_meas : MeasurableSet s := measurableSet_lt measurable_norm measurable_const
  have hsplit : (∫ x : ℝ, |g x - g 0| * abelGaussKernel w x) =
      (∫ x in s, |g x - g 0| * abelGaussKernel w x) +
        (∫ x in sᶜ, |g x - g 0| * abelGaussKernel w x) :=
    (integral_add_compl hs_meas hint_abs).symm
  have hpart1 : (∫ x in s, |g x - g 0| * abelGaussKernel w x) ≤ ε / 2 := by
    have hmono1 : (∫ x in s, |g x - g 0| * abelGaussKernel w x) ≤
        ∫ x in s, (ε / 2) * abelGaussKernel w x := by
      refine setIntegral_mono_on (hint_abs.integrableOn)
        (((integrable_abelGaussKernel hw_abs).const_mul (ε / 2)).integrableOn) hs_meas ?_
      intro x hx
      have hgx : |g x - g 0| < ε / 2 := by
        simpa [Real.dist_eq] using hδ (by simpa [s, Real.dist_eq] using hx)
      exact mul_le_mul_of_nonneg_right hgx.le (by dsimp only [abelGaussKernel]; positivity)
    have hmono2 : (∫ x in s, (ε / 2) * abelGaussKernel w x) ≤
        ∫ x : ℝ, (ε / 2) * abelGaussKernel w x :=
      setIntegral_le_integral ((integrable_abelGaussKernel hw_abs).const_mul (ε / 2))
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [abelGaussKernel]; positivity)
    have heq2 : (∫ x : ℝ, (ε / 2) * abelGaussKernel w x) = ε / 2 := by
      rw [integral_const_mul, integral_abelGaussKernel hw_abs, mul_one]
    exact (hmono1.trans hmono2).trans_eq heq2
  have hpart2 : (∫ x in sᶜ, |g x - g 0| * abelGaussKernel w x) < ε / 2 := by
    have hw2 : w ^ 2 < 1 := by simpa [sq_abs] using pow_lt_one₀ (abs_nonneg w) hw_abs two_ne_zero
    have h1w2 : 0 < 1 - w ^ 2 := sub_pos.mpr hw2
    have h1w2_le : 1 - w ^ 2 ≤ 1 := by nlinarith [sq_nonneg w]
    have hpt_bound : ∀ x ∈ sᶜ, |g x - g 0| * abelGaussKernel w x ≤
        ((Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
          Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹))) * (hfun x * qfun x) := by
      intro x hx
      have hdx : δ ≤ |x| := by simpa [s] using hx
      have hx2 : δ ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x]
        nlinarith [hδ_pos]
      have heq_mehl : |g x - g 0| * abelGaussKernel w x = hfun x * Real.mehlerKernel w x 0 := by
        dsimp only [hfun]
        rw [mul_assoc, mul_mehlerKernel_zero_eq w x hw_abs]
      rw [heq_mehl]
      have hmehl_le : Real.mehlerKernel w x 0 ≤
          (Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ * Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹)) *
            qfun x := by
        rw [Real.mehlerKernel_def]
        simp only [zero_pow two_ne_zero, add_zero, mul_zero, sub_zero]
        have hsqrt_le : 1 / Real.sqrt (Real.pi * (1 - w ^ 2)) ≤
            (Real.sqrt Real.pi)⁻¹ * (1 - w ^ 2)⁻¹ := by
          rw [one_div, Real.sqrt_mul Real.pi_pos.le, mul_inv]
          have hsq1 : 1 ≤ Real.sqrt (1 - w ^ 2)⁻¹ := by
            rw [Real.sqrt_inv]
            exact (one_le_inv₀ (Real.sqrt_pos.mpr h1w2)).mpr (Real.sqrt_le_one.mpr h1w2_le)
          have hsq2 : (Real.sqrt (1 - w ^ 2))⁻¹ ≤ (1 - w ^ 2)⁻¹ := by
            rw [← Real.sqrt_inv]
            have hinv_ge : 1 ≤ (1 - w ^ 2)⁻¹ := (one_le_inv₀ h1w2).mpr h1w2_le
            nlinarith [Real.sq_sqrt (inv_nonneg.mpr h1w2.le), Real.sqrt_nonneg (1 - w ^ 2)⁻¹]
          gcongr
        have hexp_le : Real.exp (-((1 + w ^ 2) * x ^ 2 / (2 * (1 - w ^ 2)))) ≤
            Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹) * qfun x := by
          dsimp only [qfun]
          rw [← Real.exp_add, Real.exp_le_exp]
          have ht1 : δ ^ 2 / (4 * (1 - w ^ 2)) ≤ (1 + w ^ 2) * x ^ 2 / (4 * (1 - w ^ 2)) := by
            gcongr
            nlinarith [hx2, sq_nonneg w]
          have ht2 : x ^ 2 / 4 ≤ (1 + w ^ 2) * x ^ 2 / (4 * (1 - w ^ 2)) := by
            have hfrac : (1 : ℝ) ≤ (1 + w ^ 2) / (1 - w ^ 2) :=
              (one_le_div h1w2).mpr (by linarith [sq_nonneg w])
            calc x ^ 2 / 4 = 1 * x ^ 2 / 4 := by ring
              _ ≤ ((1 + w ^ 2) / (1 - w ^ 2)) * x ^ 2 / 4 := by gcongr
              _ = (1 + w ^ 2) * x ^ 2 / (4 * (1 - w ^ 2)) := by field_simp [h1w2.ne']
          have hadd : (1 + w ^ 2) * x ^ 2 / (2 * (1 - w ^ 2)) =
              (1 + w ^ 2) * x ^ 2 / (4 * (1 - w ^ 2)) +
                (1 + w ^ 2) * x ^ 2 / (4 * (1 - w ^ 2)) := by
            field_simp [h1w2.ne']; ring
          have heq_lhs : -(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹ + -(x ^ 2 / 4) =
              -(δ ^ 2 / (4 * (1 - w ^ 2)) + x ^ 2 / 4) := by
            field_simp [h1w2.ne']; ring
          linarith [heq_lhs, hadd]
        calc 1 / Real.sqrt (Real.pi * (1 - w ^ 2)) *
              Real.exp (-((1 + w ^ 2) * x ^ 2 / (2 * (1 - w ^ 2))))
            ≤ (Real.sqrt Real.pi)⁻¹ * (1 - w ^ 2)⁻¹ *
                (Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹) * qfun x) := by gcongr
          _ = (Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
                Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹)) * qfun x := by ring
      calc hfun x * Real.mehlerKernel w x 0
          ≤ hfun x * ((Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
              Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹)) * qfun x) :=
            mul_le_mul_of_nonneg_left hmehl_le (by dsimp only [hfun]; positivity)
        _ = ((Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
              Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹))) * (hfun x * qfun x) := by ring
    set cw : ℝ := (Real.sqrt Real.pi)⁻¹ * ((1 - w ^ 2)⁻¹ *
      Real.exp (-(δ ^ 2 / 4) * (1 - w ^ 2)⁻¹))
    have hmono_c1 : (∫ x in sᶜ, |g x - g 0| * abelGaussKernel w x) ≤
        ∫ x in sᶜ, cw * (hfun x * qfun x) :=
      setIntegral_mono_on (hint_abs.integrableOn) ((hhq_int.const_mul cw).integrableOn)
        hs_meas.compl hpt_bound
    have hmono_c2 : (∫ x in sᶜ, cw * (hfun x * qfun x)) ≤ ∫ x : ℝ, cw * (hfun x * qfun x) :=
      setIntegral_le_integral (hhq_int.const_mul cw)
        (Filter.Eventually.of_forall fun x ↦ by dsimp only [cw, hfun, qfun]; positivity)
    have heq_c2 : (∫ x : ℝ, cw * (hfun x * qfun x)) = cw * IH := integral_const_mul cw _
    exact ((hmono_c1.trans hmono_c2).trans_eq heq_c2).trans_lt hw_small
  linarith [hle_norm, hsplit, hpart1, hpart2]

/-- **Abel theorem corollary for Hermite expansions at `x = 0`**: if `g : ℝ → ℝ` is measurable,
continuous at `0`, `g(x)² exp (-x²) ∈ L¹(ℝ)`, and its Hermite series at `0` is summable, then
the sum equals `g(0)`. -/
theorem tsum_hermiteFunction_zero_eq_of_summable {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_int : Integrable (fun x : ℝ ↦ g x ^ 2 * Real.exp (-x ^ 2)) volume)
    (hg_cont : ContinuousAt g 0)
    (hsum : Summable fun n : ℕ ↦
      (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
        TauCeti.hermiteFunction n 0) :
    (∑' n : ℕ,
      (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
        TauCeti.hermiteFunction n 0) = g 0 := by
  have h1 := tendsto_hermite_abel_at_zero hg_meas hg_int hg_cont
  have h2 := Real.tendsto_tsum_powerSeries_nhdsWithin_lt hsum.hasSum.tendsto_sum_nat
  have h2' : Filter.Tendsto
      (fun w : ℝ ↦ ∑' n : ℕ,
        w ^ n * (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
          TauCeti.hermiteFunction n 0)
      (𝓝[<] 1)
      (𝓝 (∑' n : ℕ,
        (∫ x : ℝ, g x * Real.exp (-(x ^ 2 / 2)) * TauCeti.hermiteFunction n x) *
          TauCeti.hermiteFunction n 0)) := by
    refine h2.congr fun w ↦ ?_
    congr 1
    ext n
    ring
  exact tendsto_nhds_unique h2' h1

end PaperLib.Real
