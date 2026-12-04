/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Dirichlet
import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDerivNearOne

/-!
# Left Vertical Line Estimate for the Gonek–Landau Explicit Formula

This module proves the uniform left-vertical-line bound along `Re s = 1 - c`
(`c = 1 + 1 / log(3x)`) for the Gonek–Landau contour integral of `(ζ'/ζ)(s) x^s`, via the
functional equation `riemannZeta_eq_zetaChi_mul`, Cauchy differentiation of Stirling's formula
(`TauCeti.norm_logGamma_sub_stirling_le`), integration by parts for `∫ log(t / 2π) x^{it} dt`,
and Dirichlet series expansion on `Re(1 - s) = c > 1`.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.exists_gonek_landau_left_line_bound`: uniform bound along
  `Re s = 1 - c`.

## References

* S. M. Gonek, *An explicit formula of Landau and its applications to the theory of the
  zeta-function*, Contemporary Mathematics **143** (1993), 395–413, Lemma 3 & Theorem 1.
* H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics **74**,
  Springer-Verlag (1980), Chapter 17.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped ArithmeticFunction Topology Interval

namespace PaperLib.ZetaDerivativeMoments

/-- Cauchy derivative bound on Stirling's formula: for `1 < c < 2` and `1 ≤ t`,
`‖Complex.digamma (c - t * I) - Complex.log (c - t * I)‖ ≤ 9 / t`. -/
private lemma norm_digamma_sub_log_le {c t : ℝ} (hc1 : 1 < c) (ht1 : 1 ≤ t) :
    ‖Complex.digamma ((c : ℂ) - (t : ℂ) * I) - Complex.log ((c : ℂ) - (t : ℂ) * I)‖ ≤ 9 / t := by
  set w : ℂ := (c : ℂ) - (t : ℂ) * I
  set E : ℂ → ℂ := fun z ↦
    TauCeti.logGamma z - ((z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))
  have hball_re : ∀ z ∈ closedBall w (1 / 2), (1 / 2 : ℝ) < z.re := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hre := (abs_le.mp ((Complex.abs_re_le_norm (z - w)).trans hz)).1
    simp only [w, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, sub_zero] at hre
    linarith
  have hball_slit : closedBall w (1 / 2) ⊆ Complex.slitPlane := fun z hz ↦
    Or.inl (lt_trans (by norm_num) (hball_re z hz))
  have hE_diff : DifferentiableOn ℂ E (closedBall w (1 / 2)) := by
    intro z hz
    have hslit := hball_slit hz
    have h1 : DifferentiableWithinAt ℂ TauCeti.logGamma (closedBall w (1 / 2)) z :=
      (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hslit)).differentiableWithinAt
    have hlog : DifferentiableWithinAt ℂ Complex.log (closedBall w (1 / 2)) z :=
      (Complex.differentiableAt_log hslit).differentiableWithinAt
    have h2 : DifferentiableWithinAt ℂ
        (fun z : ℂ ↦ (z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))
        (closedBall w (1 / 2)) z :=
      (((differentiableWithinAt_id.sub (differentiableWithinAt_const _)).mul
        hlog).sub differentiableWithinAt_id).add (differentiableWithinAt_const _)
    exact h1.sub h2
  have hE_cl : DiffContOnCl ℂ E (ball w (1 / 2)) := by
    refine ⟨hE_diff.mono ball_subset_closedBall, ?_⟩
    rw [closure_ball w (by norm_num)]
    exact hE_diff.continuousOn
  have hE_sphere : ∀ z ∈ sphere w (1 / 2), ‖E z‖ ≤ 4 / t := by
    intro z hz
    have hz_cl : z ∈ closedBall w (1 / 2) := sphere_subset_closedBall hz
    have hre : 0 < z.re := lt_trans (by norm_num) (hball_re z hz_cl)
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; linarith
    have harg : |z.arg| ≤ Real.pi - Real.pi / 2 := by
      have h1 : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
      linarith
    have hnorm_ge : t / 2 ≤ ‖z‖ := by
      rw [Metric.mem_sphere, dist_eq_norm] at hz
      have him := (abs_le.mp ((Complex.abs_im_le_norm (z - w)).trans hz.le)).2
      simp only [w, sub_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one,
        zero_sub, sub_neg_eq_add] at him
      have h1 : t - 1 / 2 ≤ |z.im| := by rw [abs_of_neg (by linarith)]; linarith
      exact (by linarith : t / 2 ≤ t - 1 / 2).trans (h1.trans (Complex.abs_im_le_norm z))
    have hst := TauCeti.norm_logGamma_sub_stirling_le (s := z) (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) harg hz0
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
    calc ‖E z‖ ≤ 2 / ‖z‖ := hst
      _ ≤ 2 / (t / 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm_ge
      _ = 4 / t := by ring
  have hderiv_bd : ‖deriv E w‖ ≤ 8 / t := by
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (R := 1 / 2) (by norm_num)
      hE_cl hE_sphere
    simpa [div_div] using h1.trans_eq (by ring : (4 / t) / (1 / 2) = 8 / t)
  have hw_slit : w ∈ Complex.slitPlane := hball_slit (mem_closedBall_self (by norm_num))
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw_slit
  have hderiv_eq : deriv E w = Complex.digamma w - Complex.log w + 1 / (2 * w) := by
    have hd_lg : HasDerivAt TauCeti.logGamma (Complex.digamma w) w := by
      rw [← TauCeti.deriv_logGamma hw_slit]
      exact (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hw_slit)).hasDerivAt
    have hd_st : HasDerivAt
        (fun z : ℂ ↦ (z - 1 / 2) * Complex.log z - z + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))
        (Complex.log w - 1 / (2 * w)) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ z - 1 / 2) 1 w := (hasDerivAt_id w).sub_const _
      have h2 : HasDerivAt Complex.log w⁻¹ w := Complex.hasDerivAt_log hw_slit
      have h3 := ((h1.mul h2).sub (hasDerivAt_id w)).add_const
        ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)
      have hval : 1 * Complex.log w + (w - 1 / 2) * w⁻¹ - 1 = Complex.log w - 1 / (2 * w) := by
        field_simp [hw0]; ring
      rwa [hval] at h3
    have hdE : HasDerivAt E (Complex.digamma w - (Complex.log w - 1 / (2 * w))) w :=
      hd_lg.sub hd_st
    rw [hdE.deriv]
    ring
  have hw_norm_ge : t ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    simpa [w, abs_of_pos (by linarith : 0 < t)] using this
  have h12w : ‖(1 : ℂ) / (2 * w)‖ ≤ 1 / t := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
    calc 1 / (2 * ‖w‖) ≤ 1 / (2 * t) := by gcongr
      _ ≤ 1 / t := by gcongr; linarith
  have htri : ‖Complex.digamma w - Complex.log w‖ ≤ ‖deriv E w‖ + ‖(1 : ℂ) / (2 * w)‖ := by
    have : Complex.digamma w - Complex.log w = deriv E w - 1 / (2 * w) := by
      rw [hderiv_eq]; ring
    rw [this]; exact norm_sub_le _ _
  linarith [show 8 / t + 1 / t = 9 / t by ring]

/-- Principal-branch logarithm bound: for `1 < c < 2` and `1 ≤ t`,
`‖Complex.log (c - t * I) - (Real.log t - (π / 2) * I)‖ ≤ (2 + π) / t`. -/
private lemma norm_log_sub_real_log_sub_pi_div_two_I_le {c t : ℝ} (hc1 : 1 < c) (hc2 : c < 2)
    (ht1 : 1 ≤ t) :
    ‖Complex.log ((c : ℂ) - (t : ℂ) * I) -
        ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)‖ ≤
      (2 + Real.pi) / t := by
  set w : ℂ := (c : ℂ) - (t : ℂ) * I
  have hw_re : w.re = c := by simp [w]
  have hw_im : w.im = -t := by simp [w]
  have hw_norm_ge : t ≤ ‖w‖ := by
    have := Complex.abs_im_le_norm w
    rw [hw_im, abs_neg, abs_of_pos (by linarith)] at this
    exact this
  have hw_norm_pos : 0 < ‖w‖ := lt_of_lt_of_le (by linarith) hw_norm_ge
  have hw_norm_le : ‖w‖ ≤ t + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im w
    rw [hw_re, hw_im, abs_of_pos (by linarith), abs_neg, abs_of_pos (by linarith)] at h1
    linarith
  have hre_bd : |Real.log ‖w‖ - Real.log t| ≤ 2 / t := by
    rw [← Real.log_div hw_norm_pos.ne' (by linarith),
      abs_of_nonneg (Real.log_nonneg ((one_le_div (by linarith)).mpr hw_norm_ge))]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hw_norm_pos (by linarith : 0 < t))
    have h2 : ‖w‖ / t - 1 ≤ 2 / t := by
      have ht0 : t ≠ 0 := by linarith
      have hsub : ‖w‖ / t - 1 = (‖w‖ - t) / t := by field_simp [ht0]
      rw [hsub]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact h1.trans h2
  have him_bd : |w.arg + Real.pi / 2| ≤ Real.pi / t := by
    have harg_lt0 : w.arg < 0 := Complex.arg_neg_iff.mpr (by rw [hw_im]; linarith)
    have harg_gt : -(Real.pi / 2) < w.arg := by
      have := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by rw [hw_re]; linarith))
      exact (abs_lt.mp this).1
    set θ : ℝ := w.arg + Real.pi / 2
    have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < Real.pi / 2 := by dsimp only [θ]; linarith
    have hsin : Real.sin θ = c / ‖w‖ := by
      dsimp only [θ]
      rw [Real.sin_add_pi_div_two, Complex.cos_arg (norm_pos_iff.mp hw_norm_pos), hw_re]
    have hmul := Real.mul_le_sin hθ_pos.le hθ_lt.le
    rw [abs_of_pos hθ_pos]
    have hθ_le : θ ≤ (Real.pi / 2) * (c / ‖w‖) := by
      rw [← hsin]
      have hpi : 0 < Real.pi := Real.pi_pos
      have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ Real.pi / 2)
      have hlhs : Real.pi / 2 * (2 / Real.pi * θ) = θ := by field_simp [hpi.ne']
      linarith
    calc θ ≤ (Real.pi / 2) * (c / ‖w‖) := hθ_le
      _ ≤ (Real.pi / 2) * (2 / t) := by
          gcongr
      _ = Real.pi / t := by ring
  have hlog_eq : Complex.log w - ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I) =
      ((Real.log ‖w‖ - Real.log t : ℝ) : ℂ) + ((w.arg + Real.pi / 2 : ℝ) : ℂ) * I := by
    rw [Complex.log]
    push_cast
    ring
  rw [hlog_eq]
  calc ‖((Real.log ‖w‖ - Real.log t : ℝ) : ℂ) + ((w.arg + Real.pi / 2 : ℝ) : ℂ) * I‖
      ≤ ‖((Real.log ‖w‖ - Real.log t : ℝ) : ℂ)‖ +
          ‖((w.arg + Real.pi / 2 : ℝ) : ℂ) * I‖ := norm_add_le _ _
    _ = |Real.log ‖w‖ - Real.log t| + |w.arg + Real.pi / 2| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 / t + Real.pi / t := add_le_add hre_bd him_bd
    _ = (2 + Real.pi) / t := by ring

/-- Upper-half-plane cotangent bound: for `1 < c < 2` and `1 ≤ t`,
`‖cos(π(1 - c + it)/2) / sin(π(1 - c + it)/2) + I‖ ≤ 4 / (π * t)`. -/
private lemma norm_cot_add_I_le {c t : ℝ} (ht1 : 1 ≤ t) :
    let s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    ‖Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2) + I‖ ≤
      4 / (Real.pi * t) := by
  intro s
  set u : ℂ := (Real.pi : ℂ) * s / 2
  have hu_im : u.im = Real.pi * t / 2 := by
    simp [u, s]
  have hpi_t_pos : 0 < Real.pi * t / 2 := by positivity
  have hnorm_pos : ‖Complex.exp (u * I)‖ = Real.exp (-(Real.pi * t / 2)) := by
    rw [Complex.norm_exp]
    simp [hu_im]
  have hnorm_neg : ‖Complex.exp (-(u * I))‖ = Real.exp (Real.pi * t / 2) := by
    rw [Complex.norm_exp]
    simp [hu_im]
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp (Real.pi * t) := by
    have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := Real.add_one_le_exp _
    have h2 : (3 : ℝ) ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
    linarith
  have hden_ge : Real.exp (Real.pi * t / 2) / 2 ≤
      ‖Complex.exp (u * I) - Complex.exp (-(u * I))‖ := by
    have h1 : ‖Complex.exp (-(u * I))‖ - ‖Complex.exp (u * I)‖ ≤
        ‖Complex.exp (u * I) - Complex.exp (-(u * I))‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    rw [hnorm_pos, hnorm_neg] at h1
    have h2 : Real.exp (-(Real.pi * t / 2)) ≤ Real.exp (Real.pi * t / 2) / 2 := by
      rw [Real.exp_neg, le_div_iff₀ two_pos]
      have hsq : Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2) =
          Real.exp (Real.pi * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos := Real.exp_pos (Real.pi * t / 2)
      have hmul : (Real.exp (Real.pi * t / 2))⁻¹ * 2 * Real.exp (Real.pi * t / 2) = 2 := by
        field_simp [hpos.ne']
      nlinarith
    linarith
  have hdiff_ne : Complex.exp (u * I) - Complex.exp (-(u * I)) ≠ 0 := by
    intro h0
    have hnorm0 : ‖Complex.exp (u * I) - Complex.exp (-(u * I))‖ = 0 := by rw [h0, norm_zero]
    linarith [Real.exp_pos (Real.pi * t / 2)]
  have hsin_ne : Complex.sin u ≠ 0 := by
    rw [Complex.sin]
    intro h0
    have h1 := (div_eq_zero_iff.mp h0).resolve_right two_ne_zero
    have h2 := (mul_eq_zero.mp h1).resolve_right Complex.I_ne_zero
    rw [show -(u * I) = -u * I by ring] at hdiff_ne
    exact hdiff_ne (by linear_combination -h2)
  have halg : Complex.cos u / Complex.sin u + I =
      2 * I * Complex.exp (u * I) / (Complex.exp (u * I) - Complex.exp (-(u * I))) := by
    rw [Complex.cos, Complex.sin]
    have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hdiff_ne' : Complex.exp (-u * I) - Complex.exp (u * I) ≠ 0 := by
      rw [show -u * I = -(u * I) by ring]
      intro h; exact hdiff_ne (by linear_combination -h)
    have hrew : -u * I = -(u * I) := by ring
    rw [hrew] at hdiff_ne' ⊢
    field_simp [h2I, hdiff_ne, hdiff_ne']
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [halg, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hnorm_pos]
  calc 2 * Real.exp (-(Real.pi * t / 2)) / ‖Complex.exp (u * I) - Complex.exp (-(u * I))‖
      ≤ 2 * Real.exp (-(Real.pi * t / 2)) / (Real.exp (Real.pi * t / 2) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = 4 * Real.exp (-(Real.pi * t)) := by
        rw [Real.exp_neg, Real.exp_neg,
          show Real.exp (Real.pi * t) = Real.exp (Real.pi * t / 2) * Real.exp (Real.pi * t / 2) by
            rw [← Real.exp_add]; congr 1; ring]
        field_simp [(Real.exp_pos _).ne']
        ring
    _ ≤ 4 / (Real.pi * t) := by
        rw [Real.exp_neg, ← div_eq_mul_inv]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        linarith [Real.add_one_le_exp (Real.pi * t)]

/-- Functional-equation logarithmic derivative identity on the left vertical line
`s = (1 - c) + t * I` (`1 < c < 2`, `1 ≤ t`). -/
private lemma logDeriv_riemannZeta_left_eq {c t : ℝ} (hc1 : 1 < c) (ht1 : 1 ≤ t) :
    let s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    logDeriv riemannZeta s =
      (Real.log (2 * Real.pi) : ℂ) - Complex.digamma (1 - s) +
        ((Real.pi : ℂ) / 2) *
          (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) -
        logDeriv riemannZeta (1 - s) := by
  intro s
  have hs_im : s.im = t := by simp [s]
  have h1s_re : (1 - s).re = c := by simp [s]
  have hU_nhds : {z : ℂ | 0 < z.im ∧ z.re < 1} ∈ 𝓝 s := by
    refine IsOpen.mem_nhds ?_ ⟨by linarith [hs_im], by simp [s]; linarith⟩
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hgerm : riemannZeta =ᶠ[𝓝 s] fun z : ℂ ↦
      RiemannZeta.DerivativeMoments.zetaChi z * riemannZeta (1 - z) := by
    filter_upwards [hU_nhds] with z hz
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; linarith [hz.1]
    have hz_nat : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n h ↦ by
      have := congrArg Complex.im h
      simp at this
      linarith [hz.1]
    exact RiemannZeta.DerivativeMoments.riemannZeta_eq_zetaChi_mul hz0 hz_nat
  have h1s_ne1 : 1 - s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; rw [h1s_re, one_re] at this; linarith
  have hζ1s_ne : riemannZeta (1 - s) ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by rw [h1s_re]; linarith)
  have hζ1s_diff : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (1 - z)) s :=
    (differentiableAt_riemannZeta h1s_ne1).comp s
      ((differentiableAt_const 1).sub differentiableAt_id)
  -- Differentiability and nonvanishing of the 4 factors of `zetaChi`.
  have hf1_ne : (2 : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero two_ne_zero]; exact Complex.exp_ne_zero _
  have hf2_ne : (Real.pi : ℂ) ^ (s - 1) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)]
    exact Complex.exp_ne_zero _
  have h1s_not_neg : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m h ↦ by
    have := congrArg Complex.re h; rw [h1s_re] at this; simp at this; linarith
  have hf3_ne : Complex.Gamma (1 - s) ≠ 0 := Complex.Gamma_ne_zero h1s_not_neg
  have hf4_ne : Complex.sin ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    have := congrArg Complex.im hk
    simp [s] at this
    nlinarith [Real.pi_pos]
  have hf1_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z) s :=
    Differentiable.const_cpow differentiable_id (Or.inl two_ne_zero) s
  have hf2_diff : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (z - 1)) s :=
    Differentiable.const_cpow (differentiable_id.sub (differentiable_const 1))
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)) s
  have hf3_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) s :=
    (Complex.differentiableAt_Gamma _ h1s_not_neg).comp s
      ((differentiableAt_const 1).sub differentiableAt_id)
  have hf4_diff : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z / 2)) s := by
    fun_prop
  have hχ_ne : RiemannZeta.DerivativeMoments.zetaChi s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne) hf4_ne
  have hχ_diff : DifferentiableAt ℂ RiemannZeta.DerivativeMoments.zetaChi s :=
    ((hf1_diff.mul hf2_diff).mul hf3_diff).mul hf4_diff
  have hlog_eq : logDeriv riemannZeta s =
      logDeriv RiemannZeta.DerivativeMoments.zetaChi s +
        logDeriv (fun z : ℂ ↦ riemannZeta (1 - z)) s := by
    have hld_eq : logDeriv riemannZeta s =
        logDeriv (RiemannZeta.DerivativeMoments.zetaChi * fun z : ℂ ↦ riemannZeta (1 - z)) s := by
      rw [logDeriv_apply, logDeriv_apply, hgerm.deriv_eq, hgerm.eq_of_nhds]
      rfl
    rw [hld_eq, logDeriv_mul s hχ_ne hζ1s_ne hχ_diff hζ1s_diff]
  have hlog_1s : logDeriv (fun z : ℂ ↦ riemannZeta (1 - z)) s = -logDeriv riemannZeta (1 - s) := by
    have hd : HasDerivAt (fun z : ℂ ↦ riemannZeta (1 - z)) (-deriv riemannZeta (1 - s)) s := by
      have h1 := (differentiableAt_riemannZeta h1s_ne1).hasDerivAt.comp s
        ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
      simpa [Function.comp_def] using h1
    rw [logDeriv_apply, logDeriv_apply, hd.deriv, neg_div]
  have hlog_χ : logDeriv RiemannZeta.DerivativeMoments.zetaChi s =
      (Real.log (2 * Real.pi) : ℂ) - Complex.digamma (1 - s) +
        ((Real.pi : ℂ) / 2) *
          (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) := by
    let f1 : ℂ → ℂ := fun z ↦ (2 : ℂ) ^ z
    let f2 : ℂ → ℂ := fun z ↦ (Real.pi : ℂ) ^ (z - 1)
    let f3 : ℂ → ℂ := fun z ↦ Complex.Gamma (1 - z)
    let f4 : ℂ → ℂ := fun z ↦ Complex.sin ((Real.pi : ℂ) * z / 2)
    change logDeriv (((f1 * f2) * f3) * f4) s = _
    rw [logDeriv_mul (f := (f1 * f2) * f3) (g := f4) s
        (mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne) hf4_ne
        ((hf1_diff.mul hf2_diff).mul hf3_diff) hf4_diff,
      logDeriv_mul (f := f1 * f2) (g := f3) s
        (mul_ne_zero hf1_ne hf2_ne) hf3_ne (hf1_diff.mul hf2_diff) hf3_diff,
      logDeriv_mul (f := f1) (g := f2) s hf1_ne hf2_ne hf1_diff hf2_diff]
    have hld1 : logDeriv (fun z : ℂ ↦ (2 : ℂ) ^ z) s = (Real.log 2 : ℂ) := by
      have hd : HasDerivAt (fun z : ℂ ↦ (2 : ℂ) ^ z) ((2 : ℂ) ^ s * Complex.log 2) s := by
        simpa using (hasDerivAt_id s).const_cpow (Or.inl two_ne_zero)
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hf1_ne, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_log two_pos.le]
    have hld2 : logDeriv (fun z : ℂ ↦ (Real.pi : ℂ) ^ (z - 1)) s = (Real.log Real.pi : ℂ) := by
      have hd : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) ^ (z - 1))
          ((Real.pi : ℂ) ^ (s - 1) * Complex.log (Real.pi : ℂ)) s := by
        simpa using ((hasDerivAt_id s).sub_const 1).const_cpow
          (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
      rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ hf2_ne,
        ← Complex.ofReal_log Real.pi_pos.le]
    have hld3 : logDeriv (fun z : ℂ ↦ Complex.Gamma (1 - z)) s = -Complex.digamma (1 - s) := by
      have hd : HasDerivAt (fun z : ℂ ↦ Complex.Gamma (1 - z))
          (-deriv Complex.Gamma (1 - s)) s := by
        have h1 := (Complex.differentiableAt_Gamma _ h1s_not_neg).hasDerivAt.comp s
          ((hasDerivAt_const s (1 : ℂ)).sub (hasDerivAt_id s))
        simpa [Function.comp_def] using h1
      rw [logDeriv_apply, hd.deriv, neg_div, Complex.digamma, logDeriv_apply]
    have hld4 : logDeriv (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z / 2)) s =
        ((Real.pi : ℂ) / 2) *
          (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) := by
      have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) s := by
        simpa using ((hasDerivAt_id s).const_mul (Real.pi : ℂ)).div_const 2
      have hd := hlin.csin
      rw [logDeriv_apply, hd.deriv]
      ring
    rw [hld1, hld2, hld3, hld4, Real.log_mul two_ne_zero Real.pi_ne_zero, Complex.ofReal_add]
    ring
  rw [hlog_eq, hlog_χ, hlog_1s]
  ring

/-- Integration-by-parts and direct bound for `∫_{t₀}^{T'} log(t / 2π) * x^(t * I) dt`. -/
private lemma norm_integral_log_mul_cpow_le {x T t₀ T' : ℝ} (hx : 1 < x) (hT : 10 ≤ T)
    (ht₀1 : 1 ≤ t₀) (ht₀2 : t₀ ≤ 2) (hTT' : T ≤ T') (hT'1 : T' ≤ T + 1) :
    ‖∫ t in t₀..T', ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * (x : ℂ) ^ ((t : ℂ) * I)‖ ≤
      12 * Real.log (2 * T) * min T (1 / Real.log x) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hlog2T_gt2 : 2 < Real.log (2 * T) := by
    have h : Real.exp 2 < 2 * T := by
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) h
  have hlog2pi_le : Real.log (2 * Real.pi) ≤ 2 := by
    have h : 2 * Real.pi ≤ Real.exp 2 := by
      have h1 : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.pi_lt_d4]
    simpa [Real.log_exp] using Real.log_le_log (by positivity) h
  have hlog_pt : ∀ t ∈ Set.Icc t₀ T', |Real.log (t / (2 * Real.pi))| ≤ 2 * Real.log (2 * T) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    rw [Real.log_div ht_pos.ne' (by positivity)]
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    have hlogt_le : Real.log t ≤ Real.log (2 * T) := Real.log_le_log ht_pos (by linarith [ht.2])
    have hlog2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    rw [abs_le]; constructor <;> linarith
  have hnorm_cpow : ∀ t : ℝ, ‖(x : ℂ) ^ ((t : ℂ) * I)‖ = 1 := fun t ↦ by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_log hx_pos.le,
      show (Real.log x : ℂ) * ((t : ℂ) * I) = ((Real.log x * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 12 * Real.log (2 * T))]
  refine le_min ?_ ?_
  · -- Direct bound `≤ 12 * log(2T) * T`.
    have hbd : ∀ t ∈ Set.uIoc t₀ T',
        ‖((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * (x : ℂ) ^ ((t : ℂ) * I)‖ ≤
          2 * Real.log (2 * T) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_cpow, mul_one]
      exact hlog_pt t ⟨ht.1.le, ht.2⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |T' - t₀| ≤ T := by rw [abs_of_nonneg (by linarith)]; linarith
    calc _ ≤ 2 * Real.log (2 * T) * |T' - t₀| := h1
      _ ≤ 2 * Real.log (2 * T) * T := by gcongr
      _ ≤ 12 * Real.log (2 * T) * T := by nlinarith
  · -- Integration by parts: `≤ 12 * log(2T) / log x`.
    set α : ℂ := (Real.log x : ℂ) * I
    have hα_ne : α ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hlogx_pos.ne') Complex.I_ne_zero
    have hα_norm : ‖α‖ = Real.log x := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogx_pos, Complex.norm_I,
        mul_one]
    set f : ℝ → ℂ := fun t ↦ ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)
    set f' : ℝ → ℂ := fun t ↦ ((t⁻¹ : ℝ) : ℂ)
    set G : ℝ → ℂ := fun t ↦ Complex.exp (α * (t : ℂ)) / α
    set G' : ℝ → ℂ := fun t ↦ (x : ℂ) ^ ((t : ℂ) * I)
    have hG_eq : ∀ t : ℝ, G' t = Complex.exp (α * (t : ℂ)) := fun t ↦ by
      dsimp only [G', α]
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx_pos.ne'),
        ← Complex.ofReal_log hx_pos.le]
      congr 1; ring
    have hf_deriv : ∀ t ∈ Set.uIcc t₀ T', HasDerivAt f (f' t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_ne : t ≠ 0 := by linarith [ht.1]
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (u / (2 * Real.pi))) t⁻¹ t := by
        have h := ((hasDerivAt_id t).div_const (2 * Real.pi)).log
          (div_ne_zero ht_ne (by positivity))
        have hval : (1 / (2 * Real.pi)) / (t / (2 * Real.pi)) = t⁻¹ := by
          field_simp [ht_ne, Real.pi_ne_zero]
        dsimp only [id_eq] at h
        rwa [hval] at h
      exact h1.ofReal_comp
    have hG_deriv : ∀ t ∈ Set.uIcc t₀ T', HasDerivAt G (G' t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ α * (u : ℂ)) α t := by
        simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
      have h2 := h1.cexp.div_const α
      have hval : Complex.exp (α * (t : ℂ)) * α / α = G' t := by
        rw [mul_div_cancel_right₀ _ hα_ne, hG_eq]
      rwa [hval] at h2
    have hf'_int : IntervalIntegrable f' volume t₀ T' := by
      refine ContinuousOn.intervalIntegrable ?_
      refine Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_id.inv₀ fun u hu ↦ ?_)
      rw [Set.uIcc_of_le (by linarith)] at hu; dsimp only [id_eq]; linarith [hu.1]
    have hG'_int : IntervalIntegrable G' volume t₀ T' := by
      have hcont : Continuous G' := by
        have : G' = fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) := funext hG_eq
        rw [this]; fun_prop
      exact hcont.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hG_deriv hf'_int hG'_int
    have hG_norm : ∀ t : ℝ, ‖G t‖ = 1 / Real.log x := fun t ↦ by
      dsimp only [G]
      rw [norm_div, hα_norm, ← hG_eq, hnorm_cpow]
    have htail_bd : ‖∫ t in t₀..T', f' t * G t‖ ≤ Real.log (2 * T) / Real.log x := by
      have h1 : ‖∫ t in t₀..T', f' t * G t‖ ≤ ∫ t in t₀..T', (1 / Real.log x) * t⁻¹ := by
        refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
        · filter_upwards with t ht
          rw [norm_mul, hG_norm, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (by linarith [ht.1]))]
          linarith [mul_comm (t⁻¹) (1 / Real.log x)]
        · refine ContinuousOn.intervalIntegrable ?_
          refine continuousOn_const.mul (continuousOn_id.inv₀ fun u hu ↦ ?_)
          rw [Set.uIcc_of_le (by linarith)] at hu; dsimp only [id_eq]; linarith [hu.1]
      have hint_inv : ∫ t in t₀..T', t⁻¹ = Real.log (T' / t₀) := by
        rw [integral_inv_of_pos (by linarith) (by linarith)]
      have hlog_rat : Real.log (T' / t₀) ≤ Real.log (2 * T) :=
        Real.log_le_log (div_pos (by linarith) (by linarith))
          ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
      calc ‖∫ t in t₀..T', f' t * G t‖
          ≤ ∫ t in t₀..T', (1 / Real.log x) * t⁻¹ := h1
        _ = (1 / Real.log x) * ∫ t in t₀..T', t⁻¹ := intervalIntegral.integral_const_mul _ _
        _ = (1 / Real.log x) * Real.log (T' / t₀) := by rw [hint_inv]
        _ ≤ (1 / Real.log x) * Real.log (2 * T) := by gcongr
        _ = Real.log (2 * T) / Real.log x := by ring
    change ‖∫ t in t₀..T', f t * G' t‖ ≤ _
    rw [hibp]
    calc ‖f T' * G T' - f t₀ * G t₀ - ∫ t in t₀..T', f' t * G t‖
        ≤ ‖f T' * G T' - f t₀ * G t₀‖ + ‖∫ t in t₀..T', f' t * G t‖ := norm_sub_le _ _
      _ ≤ (‖f T'‖ * ‖G T'‖ + ‖f t₀‖ * ‖G t₀‖) + ‖∫ t in t₀..T', f' t * G t‖ := by
          gcongr
          calc ‖f T' * G T' - f t₀ * G t₀‖ ≤ ‖f T' * G T'‖ + ‖f t₀ * G t₀‖ := norm_sub_le _ _
            _ = ‖f T'‖ * ‖G T'‖ + ‖f t₀‖ * ‖G t₀‖ := by rw [norm_mul, norm_mul]
      _ ≤ (2 * Real.log (2 * T) * (1 / Real.log x) + 2 * Real.log (2 * T) * (1 / Real.log x)) +
            Real.log (2 * T) / Real.log x := by
          have hfT' : ‖f T'‖ ≤ 2 * Real.log (2 * T) := by
            simpa [f, Complex.norm_real, Real.norm_eq_abs] using hlog_pt T' ⟨by linarith, le_rfl⟩
          have hft₀ : ‖f t₀‖ ≤ 2 * Real.log (2 * T) := by
            simpa [f, Complex.norm_real, Real.norm_eq_abs] using hlog_pt t₀ ⟨le_rfl, by linarith⟩
          rw [hG_norm T', hG_norm t₀]
          gcongr
      _ = 5 * Real.log (2 * T) * (1 / Real.log x) := by ring
      _ ≤ 12 * Real.log (2 * T) * (1 / Real.log x) := by
          gcongr; norm_num

/-- Uniform bound on `∑' n, Λ n / n ^ c` for `c = 1 + 1 / Real.log (3 * x)` (`x > 1`). -/
private lemma exists_tsum_vonMangoldt_div_rpow_le_aux :
    ∃ C > 0, ∀ {x : ℝ}, 1 < x →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ c) ∧
      ∑' n : ℕ, Λ n / (n : ℝ) ^ c ≤ C * Real.log (3 * x) := by
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  refine ⟨1 + |C₀| / Real.log 3 + 1, by positivity, fun {x} hx1 ↦ ?_⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog3x_ge : Real.log 3 ≤ Real.log (3 * x) := Real.log_le_log (by norm_num) (by linarith)
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by
    dsimp only [c]; linarith [div_pos one_pos (zero_lt_one.trans hlog3x_gt1)]
  have hη_le1 : 1 / Real.log (3 * x) ≤ 1 :=
    (div_le_one (zero_lt_one.trans hlog3x_gt1)).mpr hlog3x_gt1.le
  have hLsum : LSeriesSummable (fun n ↦ (Λ n : ℂ)) (c : ℂ) := by
    have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc_gt1)
    simpa only [LSeriesSummable, LSeries.term] using h
  have hsum_real : Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ c) := by
    refine hLsum.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ArithmeticFunction.map_zero]
    · simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_re]
  refine ⟨hsum_real, ?_⟩
  have hL_eq : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) =
      ((∑' n : ℕ, Λ n / (n : ℝ) ^ c : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term, ArithmeticFunction.map_zero]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div,
        Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
  have hneg : LSeries (fun n ↦ (Λ n : ℂ)) (c : ℂ) = -logDeriv riemannZeta (c : ℂ) := by
    have h := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
      (s := (c : ℂ)) (by simpa using hc_gt1)
    rw [logDeriv_apply, ← neg_div]
    simpa only [LSeries] using h
  have htsum_nn : 0 ≤ ∑' n : ℕ, Λ n / (n : ℝ) ^ c :=
    tsum_nonneg fun n ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have hnorm_eq : ∑' n : ℕ, Λ n / (n : ℝ) ^ c = ‖-logDeriv riemannZeta (c : ℂ)‖ := by
    rw [← hneg, hL_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htsum_nn]
  have hnear := hC₀ (1 / Real.log (3 * x)) (div_pos one_pos (zero_lt_one.trans hlog3x_gt1)) hη_le1
  have hinv_eq : ((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹ = (Real.log (3 * x) : ℂ) := by
    push_cast; simp
  have hc_cast : (c : ℂ) = 1 + ((1 / Real.log (3 * x) : ℝ) : ℂ) := by dsimp only [c]; push_cast; rfl
  rw [hnorm_eq, hc_cast]
  have htri : ‖-logDeriv riemannZeta (1 + ((1 / Real.log (3 * x) : ℝ) : ℂ))‖ ≤
      ‖-logDeriv riemannZeta (1 + ((1 / Real.log (3 * x) : ℝ) : ℂ)) -
        ((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹‖ + ‖((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹‖ := by
    simpa [sub_add_cancel] using
      norm_add_le (-logDeriv riemannZeta (1 + ((1 / Real.log (3 * x) : ℝ) : ℂ)) -
        ((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹) ((1 / Real.log (3 * x) : ℝ) : ℂ)⁻¹
  rw [hinv_eq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hlog3x_gt1)] at htri
  rw [hinv_eq] at hnear
  have hC0_le : C₀ ≤ |C₀| / Real.log 3 * Real.log (3 * x) := by
    calc C₀ ≤ |C₀| := le_abs_self C₀
      _ = |C₀| / Real.log 3 * Real.log 3 := by field_simp [hlog3_pos.ne']
      _ ≤ |C₀| / Real.log 3 * Real.log (3 * x) := by gcongr
  nlinarith [zero_lt_one.trans hlog3x_gt1]

/-- Uniform left-vertical-line bound along `Re s = 1 - c`:
`‖∫_{t₀}^{T'} (ζ'/ζ)(1 - c + it) x^(1 - c + it) dt‖` is
`O(x log(2xT) log log(3x) + log(2T) min(T, 1/log x))`. -/
theorem exists_gonek_landau_left_line_bound :
    ∃ C > 0, ∀ {x T t₀ T' : ℝ}, 1 < x → 10 ≤ T → 1 ≤ t₀ → t₀ ≤ 2 → T ≤ T' → T' ≤ T + 1 →
      let c : ℝ := 1 + 1 / Real.log (3 * x)
      ‖∫ t in t₀..T',
          logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        C * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by
  obtain ⟨C_L, hC_L, hL_tsum⟩ := exists_tsum_vonMangoldt_div_rpow_le_aux
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hll3_pos : 0 < Real.log (Real.log 3) :=
    Real.log_pos (by
      have h : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h)
  set C₁ : ℝ := (2 * C_L / Real.log 2 + (13 + Real.pi)) / Real.log (Real.log 3)
  refine ⟨max C₁ 12, lt_max_of_lt_right (by norm_num),
    fun {x T t₀ T'} hx1 hT ht₀1 ht₀2 hTT' hT'1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog3x_gt1 : 1 < Real.log (3 * x) := by
    have h : Real.exp 1 < 3 * x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h
  have hlog3x_pos : 0 < Real.log (3 * x) := zero_lt_one.trans hlog3x_gt1
  set c : ℝ := 1 + 1 / Real.log (3 * x)
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog3x_pos]
  have hc_lt2 : c < 2 := by
    have : 1 / Real.log (3 * x) < 1 := (div_lt_one hlog3x_pos).mpr hlog3x_gt1
    dsimp only [c]; linarith
  have hx1c_le1 : x ^ (1 - c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  have hx1c_pos : 0 < x ^ (1 - c) := Real.rpow_pos_of_pos hx_pos _
  have hll3x_ge : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * x)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have h1_le_ll : 1 ≤ Real.log (Real.log (3 * x)) / Real.log (Real.log 3) :=
    (one_le_div hll3_pos).mpr hll3x_ge
  have hlog3x_le : Real.log (3 * x) ≤ Real.log (2 * x * T) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have hlog2T_le : Real.log (2 * T) ≤ Real.log (2 * x * T) :=
    Real.log_le_log (by positivity) (by nlinarith)
  -- Factor `x^(1 - c + it) = x^(1 - c) * x^(it)`.
  have hpow_fac : ∀ t : ℝ, (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) =
      ((x ^ (1 - c) : ℝ) : ℂ) * (x : ℂ) ^ ((t : ℂ) * I) := fun t ↦ by
    rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hx_pos.ne'),
      ← Complex.ofReal_cpow hx_pos.le]
  -- Split `logDeriv ζ(1 - c + it) = -log(t / 2π) + E_χ(t) + (-logDeriv ζ(c - it))`.
  set E_χ : ℝ → ℂ := fun t ↦
    let s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    (Real.log (2 * Real.pi) : ℂ) - Complex.digamma (1 - s) +
      ((Real.pi : ℂ) / 2) *
        (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2)) +
      ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ)
  have hE_χ_bd : ∀ t : ℝ, 1 ≤ t → ‖E_χ t‖ ≤ (13 + Real.pi) / t := by
    intro t ht1
    set s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    have h1s_eq : 1 - s = (c : ℂ) - (t : ℂ) * I := by dsimp only [s]; push_cast; ring
    have h1 := norm_digamma_sub_log_le hc_gt1 ht1
    have h2 := norm_log_sub_real_log_sub_pi_div_two_I_le hc_gt1 hc_lt2 ht1
    have h3 := norm_cot_add_I_le (c := c) ht1
    have halg : E_χ t =
        -(Complex.digamma ((c : ℂ) - (t : ℂ) * I) - Complex.log ((c : ℂ) - (t : ℂ) * I)) -
        (Complex.log ((c : ℂ) - (t : ℂ) * I) -
          ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)) +
        ((Real.pi : ℂ) / 2) *
          (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2) + I) := by
      dsimp only [E_χ]
      rw [show ((1 - c : ℝ) : ℂ) + (t : ℂ) * I = s from rfl, h1s_eq,
        Real.log_div (by linarith) (by positivity), Complex.ofReal_sub]
      push_cast; ring
    rw [halg]
    have h3' : ‖((Real.pi : ℂ) / 2) *
        (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2) + I)‖ ≤
        2 / t := by
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        Complex.norm_ofNat]
      calc (Real.pi / 2) * ‖Complex.cos ((Real.pi : ℂ) * s / 2) /
              Complex.sin ((Real.pi : ℂ) * s / 2) + I‖
          ≤ (Real.pi / 2) * (4 / (Real.pi * t)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 / t := by field_simp [Real.pi_ne_zero]; ring
    have htri : ‖-(Complex.digamma ((c : ℂ) - (t : ℂ) * I) - Complex.log ((c : ℂ) - (t : ℂ) * I)) -
          (Complex.log ((c : ℂ) - (t : ℂ) * I) -
            ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)) +
          ((Real.pi : ℂ) / 2) *
            (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2) + I)‖ ≤
        ‖Complex.digamma ((c : ℂ) - (t : ℂ) * I) - Complex.log ((c : ℂ) - (t : ℂ) * I)‖ +
        ‖Complex.log ((c : ℂ) - (t : ℂ) * I) -
          ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)‖ +
        ‖((Real.pi : ℂ) / 2) *
          (Complex.cos ((Real.pi : ℂ) * s / 2) / Complex.sin ((Real.pi : ℂ) * s / 2) + I)‖ := by
      calc _ ≤ ‖-(Complex.digamma ((c : ℂ) - (t : ℂ) * I) - Complex.log ((c : ℂ) - (t : ℂ) * I)) -
              (Complex.log ((c : ℂ) - (t : ℂ) * I) -
                ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I))‖ + _ := norm_add_le _ _
        _ ≤ (‖-(Complex.digamma ((c : ℂ) - (t : ℂ) * I) - Complex.log ((c : ℂ) - (t : ℂ) * I))‖ +
              ‖Complex.log ((c : ℂ) - (t : ℂ) * I) -
                ((Real.log t : ℂ) - ((Real.pi / 2 : ℝ) : ℂ) * I)‖) + _ := by
              gcongr; exact norm_sub_le _ _
        _ = _ := by rw [norm_neg]
    linarith [show 9 / t + (2 + Real.pi) / t + 2 / t = (13 + Real.pi) / t by ring]
  -- Continuity of the 3 pieces on `[t₀, T']`.
  have hpow_cont : Continuous (fun t : ℝ ↦ (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) :=
    (Differentiable.const_cpow differentiable_id
      (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).continuous.comp (by fun_prop)
  have hmain_int : IntervalIntegrable
      (fun t : ℝ ↦ -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) volume t₀ T' := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (ContinuousOn.neg (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_id.div_const _).log fun u hu ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hu; dsimp only [id_eq]
        exact div_ne_zero (by linarith [hu.1])
          (by positivity)))).mul hpow_cont.continuousOn
  have hdir_cont : ContinuousOn
      (fun t : ℝ ↦ -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) (Set.uIcc t₀ T') := by
    intro t _
    set w : ℂ := (c : ℂ) - (t : ℂ) * I
    have hw1 : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [w] at this; linarith
    have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [w]; linarith)
    have han : AnalyticAt ℂ (logDeriv riemannZeta) w := by
      have hfun : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z :=
        funext fun z ↦ logDeriv_apply riemannZeta z
      rw [hfun]
      exact (analyticOn_riemannZeta w hw1).deriv.div (analyticOn_riemannZeta w hw1) hζw
    have hcont_lin : Continuous (fun u : ℝ ↦ (c : ℂ) - (u : ℂ) * I) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    have hca : ContinuousAt (fun u : ℝ ↦ -logDeriv riemannZeta ((c : ℂ) - (u : ℂ) * I)) t :=
      ContinuousAt.comp (g := fun z ↦ -logDeriv riemannZeta z)
        (f := fun u : ℝ ↦ (c : ℂ) - (u : ℂ) * I) han.continuousAt.neg hcont_lin.continuousAt
    exact hca.continuousWithinAt
  have hdir_int : IntervalIntegrable
      (fun t : ℝ ↦ -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) volume t₀ T' :=
    (hdir_cont.mul hpow_cont.continuousOn).intervalIntegrable
  have hleft_cont : ContinuousOn
      (fun t : ℝ ↦ logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) (Set.uIcc t₀ T') := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    set s : ℂ := ((1 - c : ℝ) : ℂ) + (t : ℂ) * I
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [s] at this; linarith
    have hζs : riemannZeta s ≠ 0 := fun h0 ↦ by
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (by simp [s]; linarith)).mp h0
      have := congrArg Complex.im hn; simp [s] at this; linarith [ht.1]
    have han : AnalyticAt ℂ (logDeriv riemannZeta) s := by
      have hfun : logDeriv riemannZeta = fun z ↦ deriv riemannZeta z / riemannZeta z :=
        funext fun z ↦ logDeriv_apply riemannZeta z
      rw [hfun]
      exact (analyticOn_riemannZeta s hs1).deriv.div (analyticOn_riemannZeta s hs1) hζs
    have hcont_lin : Continuous (fun u : ℝ ↦ ((1 - c : ℝ) : ℂ) + (u : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hca : ContinuousAt
        (fun u : ℝ ↦ logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (u : ℂ) * I)) t :=
      ContinuousAt.comp (g := logDeriv riemannZeta)
        (f := fun u : ℝ ↦ ((1 - c : ℝ) : ℂ) + (u : ℂ) * I) han.continuousAt hcont_lin.continuousAt
    exact hca.continuousWithinAt
  have hsplit_fun : ∀ t ∈ Set.uIcc t₀ T',
      logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) =
      -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) +
      E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) +
      (-logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) := by
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have h1 := logDeriv_riemannZeta_left_eq hc_gt1 (by linarith [ht.1] : 1 ≤ t)
    dsimp only at h1
    have h1s : 1 - (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) = (c : ℂ) - (t : ℂ) * I := by
      push_cast; ring
    rw [h1s] at h1
    rw [h1]
    dsimp only [E_χ]
    rw [h1s]
    ring
  have hE_int : IntervalIntegrable
      (fun t : ℝ ↦ E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) volume t₀ T' := by
    have hcongr : Set.EqOn
        (fun t : ℝ ↦ E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I))
        (fun t : ℝ ↦ logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) -
          (-((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) -
          (-logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I)) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I))
        (Set.uIcc t₀ T') := fun t ht ↦ by
      linear_combination -(hsplit_fun t ht)
    exact (((hleft_cont.mul hpow_cont.continuousOn).intervalIntegrable.sub hmain_int).sub
      hdir_int).congr (fun t ht ↦ (hcongr (Set.Ioc_subset_Icc_self ht)).symm)
  -- Piece 1: main oscillatory integral.
  have hP1 : ‖∫ t in t₀..T', -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      12 * Real.log (2 * T) * min T (1 / Real.log x) := by
    have hrew : (∫ t in t₀..T', -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
          (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) =
        -((x ^ (1 - c) : ℝ) : ℂ) *
          ∫ t in t₀..T', ((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) * (x : ℂ) ^ ((t : ℂ) * I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hpow_fac]; ring
    rw [hrew, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx1c_pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx1c_le1).trans
      (norm_integral_log_mul_cpow_le hx1 hT ht₀1 ht₀2 hTT' hT'1)
  -- Piece 2: `E_χ` error integral `≤ (13 + π) * log(2T)`.
  have hP2 : ‖∫ t in t₀..T', E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (13 + Real.pi) * Real.log (2 * T) := by
    have h1 : ‖∫ t in t₀..T', E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        ∫ t in t₀..T', (13 + Real.pi) * t⁻¹ := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
      · filter_upwards with t ht
        have hpow_le : ‖(x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
          simpa using hx1c_le1
        rw [norm_mul]
        calc ‖E_χ t‖ * ‖(x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖
            ≤ ((13 + Real.pi) / t) * 1 :=
              mul_le_mul (hE_χ_bd t (by linarith [ht.1])) hpow_le (norm_nonneg _)
                (div_nonneg (by positivity) (by linarith [ht.1]))
          _ = (13 + Real.pi) * t⁻¹ := by ring
      · refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (continuousOn_id.inv₀ fun u hu ↦ ?_)
        rw [Set.uIcc_of_le (by linarith)] at hu; dsimp only [id_eq]; linarith [hu.1]
    have hint_inv : ∫ t in t₀..T', t⁻¹ = Real.log (T' / t₀) :=
      integral_inv_of_pos (by linarith) (by linarith)
    have hlog_rat : Real.log (T' / t₀) ≤ Real.log (2 * T) :=
      Real.log_le_log (div_pos (by linarith) (by linarith))
        ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
    calc _ ≤ ∫ t in t₀..T', (13 + Real.pi) * t⁻¹ := h1
      _ = (13 + Real.pi) * Real.log (T' / t₀) := by
          rw [intervalIntegral.integral_const_mul, hint_inv]
      _ ≤ (13 + Real.pi) * Real.log (2 * T) := by gcongr
  -- Piece 3: `-logDeriv ζ(c - it)` Dirichlet series integral `≤ (2 * C_L / log 2) * log(3x)`.
  have hP3 : ‖∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (2 * C_L / Real.log 2) * Real.log (3 * x) := by
    obtain ⟨hsum_real, htsum_bd⟩ := hL_tsum hx1
    change Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ c) at hsum_real
    change ∑' n : ℕ, Λ n / (n : ℝ) ^ c ≤ C_L * Real.log (3 * x) at htsum_bd
    let G : ℕ → ℝ → ℂ := fun n t ↦
      if n = 0 then 0 else
        ((Λ n : ℝ) : ℂ) * (((x ^ (1 - c) / (n : ℝ) ^ c : ℝ) : ℂ)) *
          (((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I))
    have hG_norm : ∀ n t, ‖G n t‖ ≤ Λ n / (n : ℝ) ^ c := by
      intro n t
      dsimp only [G]
      split_ifs with hn
      · subst hn; simp [ArithmeticFunction.map_zero]
      · have hxn_pos : 0 < x * (n : ℝ) := mul_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hunit : ‖((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
          rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hxn_pos.ne'),
            ← Complex.ofReal_log hxn_pos.le,
            show (Real.log (x * (n : ℝ)) : ℂ) * ((t : ℂ) * I) =
              ((Real.log (x * (n : ℝ)) * t : ℝ) : ℂ) * I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, hunit, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (by positivity)]
        calc Λ n * (x ^ (1 - c) / (n : ℝ) ^ c) ≤ Λ n * (1 / (n : ℝ) ^ c) := by
              gcongr
          _ = Λ n / (n : ℝ) ^ c := by ring
    have hG_hasSum : ∀ t : ℝ, HasSum (fun n ↦ G n t)
        (-logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
          (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) := by
      intro t
      set w : ℂ := (c : ℂ) - (t : ℂ) * I
      have hw_re : 1 < w.re := by simp [w, hc_gt1]
      have hL := (ArithmeticFunction.LSeriesSummable_vonMangoldt hw_re).hasSum
      have hLeq := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw_re
      rw [LSeries] at hLeq
      have h1 : HasSum (fun n ↦ LSeries.term (fun k ↦ (Λ k : ℂ)) w n)
          (-logDeriv riemannZeta w) := by
        rw [logDeriv_apply, ← neg_div, ← hLeq]
        exact hL
      refine (h1.mul_right ((x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I))).congr_fun fun n ↦ ?_
      dsimp only [G, LSeries.term]
      split_ifs with hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hnc : ((n : ℂ) ^ w)⁻¹ = (((n : ℝ) ^ c : ℝ) : ℂ)⁻¹ * (n : ℂ) ^ ((t : ℂ) * I) := by
          dsimp only [w]
          rw [sub_eq_add_neg, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), mul_inv,
            show ((n : ℂ) ^ (-((t : ℂ) * I)))⁻¹ = (n : ℂ) ^ ((t : ℂ) * I) by
              rw [← Complex.cpow_neg, neg_neg],
            ← Complex.ofReal_natCast n, ← Complex.ofReal_cpow hn_pos.le]
        have hmul_pow : (x : ℂ) ^ ((t : ℂ) * I) * (n : ℂ) ^ ((t : ℂ) * I) =
            ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
          rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx_pos.le hn_pos.le,
            Complex.ofReal_natCast]
        rw [Complex.ofReal_div, hpow_fac,
          show ((Λ n : ℝ) : ℂ) / (n : ℂ) ^ w = ((Λ n : ℝ) : ℂ) * ((n : ℂ) ^ w)⁻¹ from
            div_eq_mul_inv _ _, hnc]
        linear_combination
          -(((Λ n : ℝ) : ℂ) * ((x ^ (1 - c) : ℝ) : ℂ) * (((n : ℝ) ^ c : ℝ) : ℂ)⁻¹ * hmul_pow)
    have hG_meas : ∀ n, AEStronglyMeasurable (G n) (volume.restrict (Set.uIoc t₀ T')) := by
      intro n
      dsimp only [G]
      split_ifs with hn
      · exact aestronglyMeasurable_const
      · have hxn_pos : 0 < x * (n : ℝ) := mul_pos hx_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        have hcont : Continuous (fun t : ℝ ↦
            ((Λ n : ℝ) : ℂ) * ((x ^ (1 - c) / (n : ℝ) ^ c : ℝ) : ℂ) *
              ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)) := by
          have hrew : ∀ t : ℝ, ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
              Complex.exp ((Real.log (x * (n : ℝ)) : ℂ) * ((t : ℂ) * I)) := fun t ↦ by
            rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hxn_pos.ne'),
              ← Complex.ofReal_log hxn_pos.le]
          simp_rw [hrew]; fun_prop
        exact hcont.aestronglyMeasurable
    have hint_hasSum : HasSum (fun n : ℕ ↦ ∫ t in t₀..T', G n t)
        (∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
          (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) :=
      intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ ↦ Λ n / (n : ℝ) ^ c) hG_meas
        (fun n ↦ ae_of_all _ fun t _ ↦ hG_norm n t)
        (ae_of_all _ fun _ _ ↦ hsum_real)
        intervalIntegrable_const
        (ae_of_all _ fun t _ ↦ hG_hasSum t)
    have hterm_bd : ∀ n : ℕ, ‖∫ t in t₀..T', G n t‖ ≤ (2 / Real.log 2) * (Λ n / (n : ℝ) ^ c) := by
      intro n
      rcases lt_or_ge n 2 with hn2 | hn2
      · have hΛ0 : Λ n = 0 := by
          interval_cases n
          · exact ArithmeticFunction.map_zero
          · exact ArithmeticFunction.vonMangoldt_apply_one
        have hG0 : ∀ t, G n t = 0 := fun t ↦ by dsimp only [G]; split_ifs <;> simp [hΛ0]
        simp [hG0, hΛ0]
      · have hn0 : n ≠ 0 := by omega
        have hxn_ge2 : (2 : ℝ) ≤ x * (n : ℝ) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          nlinarith
        have hxn_pos : 0 < x * (n : ℝ) := by linarith
        have hlog_ge : Real.log 2 ≤ Real.log (x * (n : ℝ)) := Real.log_le_log two_pos hxn_ge2
        have hlog_pos : 0 < Real.log (x * (n : ℝ)) := hlog2_pos.trans_le hlog_ge
        have hG_int : ∫ t in t₀..T', G n t =
            ((Λ n : ℝ) : ℂ) * ((x ^ (1 - c) / (n : ℝ) ^ c : ℝ) : ℂ) *
              ∫ t in t₀..T', ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [G]; simp only [hn0, ↓reduceIte]
        -- Oscillatory integral bound `‖∫_{t₀}^{T'} (xn)^{it} dt‖ ≤ 2 / log(xn) ≤ 2 / log 2`.
        have hosc : ‖∫ t in t₀..T', ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)‖ ≤ 2 / Real.log 2 := by
          set β : ℂ := (Real.log (x * (n : ℝ)) : ℂ) * I
          have hβ_ne : β ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hlog_pos.ne') Complex.I_ne_zero
          have hrew : ∀ t : ℝ, ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) =
              Complex.exp (β * (t : ℂ)) := fun t ↦ by
            rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hxn_pos.ne'),
              ← Complex.ofReal_log hxn_pos.le]
            congr 1; dsimp only [β]; ring
          have hd : ∀ t ∈ Set.uIcc t₀ T',
              HasDerivAt (fun u : ℝ ↦ Complex.exp (β * (u : ℂ)) / β)
                (((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)) t := fun t _ ↦ by
            have h1 : HasDerivAt (fun u : ℝ ↦ β * (u : ℂ)) β t := by
              simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul β
            have h2 := h1.cexp.div_const β
            have hval : Complex.exp (β * (t : ℂ)) * β / β =
                ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I) := by
              rw [mul_div_cancel_right₀ _ hβ_ne, hrew]
            rwa [hval] at h2
          have hcont : Continuous (fun t : ℝ ↦ ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)) := by
            have : (fun t : ℝ ↦ ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)) =
                fun t : ℝ ↦ Complex.exp (β * (t : ℂ)) := funext hrew
            rw [this]; fun_prop
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _),
            ← sub_div, norm_div]
          have hnum : ‖Complex.exp (β * (T' : ℂ)) - Complex.exp (β * (t₀ : ℂ))‖ ≤ 2 := by
            have hu : ∀ u : ℝ, ‖Complex.exp (β * (u : ℂ))‖ = 1 := fun u ↦ by
              rw [show β * (u : ℂ) = ((Real.log (x * (n : ℝ)) * u : ℝ) : ℂ) * I by
                dsimp only [β]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
            calc _ ≤ ‖Complex.exp (β * (T' : ℂ))‖ + ‖Complex.exp (β * (t₀ : ℂ))‖ := norm_sub_le _ _
              _ = 2 := by rw [hu T', hu t₀]; norm_num
          have hden : ‖β‖ = Real.log (x * (n : ℝ)) := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos,
              Complex.norm_I, mul_one]
          rw [hden]
          exact (div_le_div_of_nonneg_right hnum hlog_pos.le).trans
            (div_le_div_of_nonneg_left zero_le_two hlog2_pos hlog_ge)
        rw [hG_int, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
          abs_of_nonneg (by positivity)]
        calc Λ n * (x ^ (1 - c) / (n : ℝ) ^ c) *
              ‖∫ t in t₀..T', ((x * (n : ℝ) : ℝ) : ℂ) ^ ((t : ℂ) * I)‖
            ≤ Λ n * (1 / (n : ℝ) ^ c) * (2 / Real.log 2) := by
              gcongr
          _ = (2 / Real.log 2) * (Λ n / (n : ℝ) ^ c) := by ring
    have hnorm_le := norm_tsum_le_tsum_norm (hsum_real.mul_left (2 / Real.log 2) |>.of_norm_bounded
      (fun n ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hterm_bd n))
    rw [hint_hasSum.tsum_eq] at hnorm_le
    calc ‖∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ ∑' n : ℕ, ‖∫ t in t₀..T', G n t‖ := hnorm_le
      _ ≤ ∑' n : ℕ, (2 / Real.log 2) * (Λ n / (n : ℝ) ^ c) :=
          Summable.tsum_le_tsum hterm_bd
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
              (hsum_real.mul_left (2 / Real.log 2)))
            (hsum_real.mul_left (2 / Real.log 2))
      _ = (2 / Real.log 2) * ∑' n : ℕ, Λ n / (n : ℝ) ^ c := tsum_mul_left
      _ ≤ (2 / Real.log 2) * (C_L * Real.log (3 * x)) := by gcongr
      _ = (2 * C_L / Real.log 2) * Real.log (3 * x) := by ring
  -- Combine the 3 pieces.
  have hcongr_int :
      (∫ t in t₀..T', logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) =
        (∫ t in t₀..T', -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
        (∫ t in t₀..T', E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
        (∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) := by
    rw [intervalIntegral.integral_congr hsplit_fun,
      intervalIntegral.integral_add (hmain_int.add hE_int) hdir_int,
      intervalIntegral.integral_add hmain_int hE_int]
  have htot : ‖∫ t in t₀..T', logDeriv riemannZeta (((1 - c : ℝ) : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      12 * Real.log (2 * T) * min T (1 / Real.log x) +
      (2 * C_L / Real.log 2 + (13 + Real.pi)) * Real.log (2 * x * T) := by
    rw [hcongr_int]
    have htri : ‖(∫ t in t₀..T', -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
              (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
            (∫ t in t₀..T', E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)) +
            (∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
              (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I))‖ ≤
        ‖∫ t in t₀..T', -((Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ t in t₀..T', E_χ t * (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ +
        ‖∫ t in t₀..T', -logDeriv riemannZeta ((c : ℂ) - (t : ℂ) * I) *
            (x : ℂ) ^ (((1 - c : ℝ) : ℂ) + (t : ℂ) * I)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hP2' : (13 + Real.pi) * Real.log (2 * T) ≤ (13 + Real.pi) * Real.log (2 * x * T) := by
      gcongr
    have hP3' : (2 * C_L / Real.log 2) * Real.log (3 * x) ≤
        (2 * C_L / Real.log 2) * Real.log (2 * x * T) := by gcongr
    linarith
  have hlog2xT_nn : 0 ≤ Real.log (2 * x * T) := Real.log_nonneg (by nlinarith)
  have hterm2 : (2 * C_L / Real.log 2 + (13 + Real.pi)) * Real.log (2 * x * T) ≤
      C₁ * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) := by
    dsimp only [C₁]
    calc (2 * C_L / Real.log 2 + (13 + Real.pi)) * Real.log (2 * x * T)
        = (2 * C_L / Real.log 2 + (13 + Real.pi)) * (1 * Real.log (2 * x * T) * 1) := by ring
      _ ≤ (2 * C_L / Real.log 2 + (13 + Real.pi)) *
            (x * Real.log (2 * x * T) *
              (Real.log (Real.log (3 * x)) / Real.log (Real.log 3))) := by
          gcongr
      _ = _ := by ring
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have hmin_nn : 0 ≤ Real.log (2 * T) * min T (1 / Real.log x) :=
    mul_nonneg (Real.log_nonneg (by linarith)) (le_min (by linarith) (by positivity))
  have hxll_nn : 0 ≤ x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) :=
    mul_nonneg (mul_nonneg hx_pos.le hlog2xT_nn) (hll3_pos.trans_le hll3x_ge).le
  calc ‖∫ t in t₀..T', _‖
      ≤ C₁ * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
          12 * (Real.log (2 * T) * min T (1 / Real.log x)) := by linarith
    _ ≤ max C₁ 12 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x))) +
          max C₁ 12 * (Real.log (2 * T) * min T (1 / Real.log x)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hxll_nn)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hmin_nn)
    _ = max C₁ 12 * (x * Real.log (2 * x * T) * Real.log (Real.log (3 * x)) +
          Real.log (2 * T) * min T (1 / Real.log x)) := by ring


end PaperLib.ZetaDerivativeMoments
