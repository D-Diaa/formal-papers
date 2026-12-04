module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannPerronKernel
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroCount

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannContourShift
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Contour.Residue.LogDeriv

/-!
# Explicit Formula for Hann-Smoothed Chebyshev `ψ`

This module combines `hann_perron_formula`, `finite_rect_explicit_formula`, and the pigeonhole
horizontal decay from `HannContourShift` with an explicit bound on the `Re s = -1/2` line to prove:

1. `hann_explicit_formula_abs_le`: explicit bound comparing the Hann-smoothed Chebyshev `ψ`
   average against `x * Re(Φ_L(1)) - Re(ζ'/ζ(0))`.
2. `abs_logDeriv_riemannZeta_zero_re_le`: applying the explicit formula at `x = 1, L = 1`
   immediately bounds `|(logDeriv riemannZeta 0).re|`.
3. `hann_psi_lower_bound`: explicit lower bound on `Chebyshev.psi x`.
-/

open Complex Real MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace ExplicitPrimeAbundancy

public section

/-! ### 1. Public definitions -/

/-- Explicit upper bound on the magnitude of the `Re s = -1/2` vertical integral divided by `2π`. -/
noncomputable def hannLeftLineBound (L x : ℝ) : ℝ :=
  x ^ (-(1 / 2 : ℝ)) *
    (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L)

theorem hannLeftLineBound_eq (L x : ℝ) :
    hannLeftLineBound L x =
      x ^ (-(1 / 2 : ℝ)) *
        (40 + (Real.log (4 * π / L + 2) + 28) * Real.log (4 * π / L) + 1 / L) := by
  rw [hannLeftLineBound]

/-- Upper-half-plane zero sum up to height `T` for the Hann-smoothed explicit formula. -/
noncomputable def zetaZeroSum (L x T : ℝ) : ℝ :=
  ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
      x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
  else 0

theorem zetaZeroSum_eq (L x T : ℝ) :
    zetaZeroSum L x T =
      ∑ᶠ ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ T then
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) *
          x ^ ρ.re * ‖hannLaplace L ρ / ρ‖
      else 0 := by
  rw [zetaZeroSum]

/-! ### 2. Integrability on `Re s = 2` and `Re s = -1/2`, and the left-line bound -/

private lemma norm_neg_logDeriv_riemannZeta_two_le_twenty (t : ℝ) :
    ‖-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤ 20 := by
  set s : ℂ := (2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  rw [norm_neg, logDeriv_apply]
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (by linarith : 1 < s.re)
  have hnegL : deriv riemannZeta s / riemannZeta s =
      -LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [hL]; ring
  rw [hnegL, norm_neg, LSeries]
  have hsumm_dom : Summable (fun n : ℕ ↦ 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 4
  have hterm_le : ∀ n : ℕ,
      ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ ≤
      4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.norm_term_eq]
      simp only [hn, ↓reduceIte, hs_re, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hΛ : ArithmeticFunction.vonMangoldt n ≤ Real.log n :=
        ArithmeticFunction.vonMangoldt_le_log
      have hlog_le : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 4 : ℝ))
        rw [Real.log_rpow hn0] at h1
        linarith
      have hpow_le : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      calc ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (2 : ℝ)
          ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity) hpow_le
        _ ≤ (4 * (n : ℝ) ^ (1 / 4 : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ) :=
            div_le_div_of_nonneg_right (hΛ.trans hlog_le) (by positivity)
        _ = 4 * ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
            rw [mul_div_assoc, ← Real.rpow_sub hn0,
              show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4 : ℝ) by norm_num, Real.rpow_neg hn0.le]
  have hsumm_norm : Summable (fun n : ℕ ↦
      ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
    hsumm_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
  refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
  refine (hsumm_norm.tsum_le_tsum hterm_le hsumm_dom).trans ?_
  rw [tsum_mul_left]
  have hz54 : ∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤ 5 := by
    have hzeta := zeta_eq_tsum_one_div_nat_cpow (s := ((5 / 4 : ℝ) : ℂ)) (by norm_num)
    have heq_sum :
        (∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹) = (riemannZeta (5 / 4 : ℝ)).re := by
      rw [hzeta]
      have hre : (∑' n : ℕ, 1 / (n : ℂ) ^ ((5 / 4 : ℝ) : ℂ)) =
          ((∑' n : ℕ, ((n : ℝ) ^ (5 / 4 : ℝ))⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_tsum]
        congr 1 with n
        rw [one_div, Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n),
          Complex.ofReal_natCast]
      rw [hre, Complex.ofReal_re]
    rw [heq_sum]
    refine (Complex.re_le_norm _).trans ?_
    have hne : ((5 / 4 : ℝ) : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hb := norm_riemannZeta_le_of_re_pos (s := ((5 / 4 : ℝ) : ℂ)) (by norm_num) hne
    have h1 : ‖((5 / 4 : ℝ) : ℂ) - 1‖ = 1 / 4 := by
      rw [show ((5 / 4 : ℝ) : ℂ) - 1 = ((1 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]
      norm_num
    have h2 : ‖((5 / 4 : ℝ) : ℂ)‖ = 5 / 4 := by rw [Complex.norm_real]; norm_num
    rw [h1, h2] at hb
    norm_num at hb
    simpa using hb
  linarith

private lemma integrable_hannIntegrand_two {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ hannIntegrand L x ((2 : ℂ) + (t : ℂ) * I)) := by
  have hvi := verticalIntegrable_hannLaplace_div hL (by norm_num : (0 : ℝ) < 2)
  have hdom : Integrable (fun t : ℝ ↦
      (x ^ (2 : ℝ) * 20) * ‖hannLaplace L ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)‖) :=
    hvi.norm.const_mul (x ^ (2 : ℝ) * 20)
  have hcont : Continuous (fun t : ℝ ↦ hannIntegrand L x ((2 : ℂ) + (t : ℂ) * I)) := by
    have hline : Continuous (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have heq : (fun t : ℝ ↦ hannIntegrand L x ((2 : ℂ) + (t : ℂ) * I)) = fun t : ℝ ↦
        ((x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) * (-logDeriv riemannZeta ((2 : ℂ) + (t : ℂ) * I))) *
          (hannLaplace L ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)) := by
      ext t; exact hannIntegrand_def L x _
    rw [heq]
    refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ ?_
      · exact continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.comp (g := fun z : ℂ ↦ (x : ℂ) ^ z)
            (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
            (analyticAt_ofReal_cpow hx _).continuousAt hline.continuousAt
      · refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
        have hs1 : ((2 : ℂ) + (t : ℂ) * I) ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; norm_num at this
        have hζne : riemannZeta ((2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
          riemannZeta_ne_zero_of_one_le_re (by simp)
        exact ContinuousAt.comp (g := logDeriv riemannZeta)
          (f := fun y : ℝ ↦ (2 : ℂ) + (y : ℂ) * I)
          (AnalyticAt.logDeriv
            (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
    · refine Continuous.div ((differentiable_hannLaplace hL).continuous.comp hline) hline fun t ↦ ?_
      intro h; have := congrArg Complex.re h; norm_num at this
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [hannIntegrand_def, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    show ((2 : ℂ) + (t : ℂ) * I).re = 2 by simp]
  have h1 := norm_neg_logDeriv_riemannZeta_two_le_twenty t
  have h2 : 0 ≤ ‖hannLaplace L ((2 : ℂ) + (t : ℂ) * I) / ((2 : ℂ) + (t : ℂ) * I)‖ :=
    norm_nonneg _
  have h3 : 0 ≤ x ^ (2 : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h3) h2

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma integrable_and_norm_left_vertical_integral_le {L x : ℝ}
    (hL : 0 < L) (hL1 : L ≤ 1) (hx : 0 < x) :
    Integrable (fun t : ℝ ↦ hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)) ∧
      ‖(1 / (2 * (π : ℂ))) *
        ∫ t : ℝ, hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ hannLeftLineBound L x := by
  set f : ℝ → ℂ := fun t ↦ hannIntegrand L x (-(1 / 2 : ℂ) + (t : ℂ) * I)
  set A : ℝ := 4 * π / L
  have hA_gt12 : 12 < A := by
    have h1 : 12 < 4 * π := by linarith [Real.pi_gt_three]
    have h2 : 4 * π ≤ 4 * π / L := (le_div_iff₀ hL).mpr (by nlinarith [Real.pi_pos])
    linarith
  have hA_gt1 : 1 < A := by linarith
  have hA_pos : 0 < A := by linarith
  have hexpL : Real.exp (L / 2) ≤ 2 :=
    (Real.exp_le_exp.mpr (by linarith)).trans exp_half_le_two
  set g : ℝ → ℝ := fun t ↦
    if |t| ≤ 1 then x ^ (-(1 / 2 : ℝ)) * 120
    else if |t| ≤ A then x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (A + 2) + 28) / |t|)
    else x ^ (-(1 / 2 : ℝ)) * (64 * π ^ 2 / L ^ 3) * |t| ^ (-(3 : ℝ))
  have hpt : ∀ t : ℝ, ‖f t‖ ≤ g t := by
    intro t
    set s : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
    have hs_re : s.re = -(1 / 2 : ℝ) := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hx_pow : ‖(x : ℂ) ^ s‖ = x ^ (-(1 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, hs_re]
    have hld : ‖-logDeriv riemannZeta s‖ ≤ Real.log (|t| + 2) + 28 := by
      rw [norm_neg]; exact norm_logDeriv_riemannZeta_neg_half t
    have hΦ_le2 : ‖hannLaplace L s‖ ≤ 2 := by
      have h1 := norm_hannLaplace_le_exp_of_re_ge (σ₀ := -(1 / 2 : ℝ)) hL (by rw [hs_re])
      have hmax : max (0 : ℝ) (-(-(1 / 2 : ℝ)) * L) = L / 2 := by
        rw [max_eq_right (by linarith)]; ring
      rw [hmax] at h1
      exact h1.trans hexpL
    have hf_eq :
        ‖f t‖ = x ^ (-(1 / 2 : ℝ)) * ‖-logDeriv riemannZeta s‖ * ‖hannLaplace L s / s‖ := by
      simp only [f, hannIntegrand_def, s, norm_mul, hx_pow]
    rw [hf_eq]
    have hx_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
    simp only [g]
    split_ifs with h1 h2
    · have hns : (1 / 2 : ℝ) ≤ ‖s‖ := by
        have := Complex.abs_re_le_norm s
        rw [hs_re] at this; norm_num at this; exact this
      have hdiv : ‖hannLaplace L s / s‖ ≤ 4 := by
        rw [norm_div]
        calc ‖hannLaplace L s‖ / ‖s‖ ≤ 2 / (1 / 2 : ℝ) :=
              div_le_div₀ (by norm_num) hΦ_le2 (by norm_num) hns
          _ = 4 := by norm_num
      have hlog3 : Real.log (|t| + 2) ≤ 2 := by
        have h3le : |t| + 2 ≤ Real.exp 2 := by
          have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
          nlinarith
        exact (Real.log_le_iff_le_exp (by linarith [abs_nonneg t])).mpr h3le
      have hprod : ‖-logDeriv riemannZeta s‖ * ‖hannLaplace L s / s‖ ≤ 120 := by
        have hld' : ‖-logDeriv riemannZeta s‖ ≤ 30 := by linarith
        nlinarith [norm_nonneg (-logDeriv riemannZeta s), norm_nonneg (hannLaplace L s / s)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hx_nn
    · push Not at h1
      have hns : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
      have hdiv : ‖hannLaplace L s / s‖ ≤ 2 / |t| := by
        rw [norm_div]
        exact div_le_div₀ (by norm_num) hΦ_le2 (by linarith) hns
      have hlogA : Real.log (|t| + 2) ≤ Real.log (A + 2) :=
        Real.log_le_log (by linarith) (by linarith)
      have hprod : ‖-logDeriv riemannZeta s‖ * ‖hannLaplace L s / s‖ ≤
          2 * (Real.log (A + 2) + 28) / |t| := by
        have hld' : ‖-logDeriv riemannZeta s‖ ≤ Real.log (A + 2) + 28 := by linarith
        calc ‖-logDeriv riemannZeta s‖ * ‖hannLaplace L s / s‖
            ≤ (Real.log (A + 2) + 28) * (2 / |t|) :=
              mul_le_mul hld' hdiv (norm_nonneg _)
                (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ A + 2)])
          _ = 2 * (Real.log (A + 2) + 28) / |t| := by ring
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hx_nn
    · push Not at h1 h2
      have hA_eq : A = 2 * (2 * π / L) := by simp only [A]; ring
      have hω : 2 * π / L < |s.im| := by
        rw [hs_im]
        have : 0 < 2 * π / L := by positivity
        linarith
      have hdec := norm_hannLaplace_decay_of_re_ge (σ₀ := -(1 / 2 : ℝ)) hL (by rw [hs_re]) hω
      rw [hs_im] at hdec
      have hden_ge : (3 / 4 : ℝ) * |t| ^ 2 ≤ t ^ 2 - (2 * π / L) ^ 2 := by
        have hsq : |t| ^ 2 = t ^ 2 := sq_abs t
        have h2' : 2 * (2 * π / L) < |t| := by linarith
        nlinarith [show (0 : ℝ) < 2 * π / L by positivity]
      have hns : |t| ≤ ‖s‖ := by simpa [hs_im] using Complex.abs_im_le_norm s
      have hdiv : ‖hannLaplace L s / s‖ ≤ (16 * π ^ 2 / L ^ 3) / |t| ^ 4 := by
        rw [norm_div]
        have hnum_le : (1 + Real.exp (-L * -(1 / 2 : ℝ))) * (4 * π ^ 2 / L ^ 3) ≤
            12 * π ^ 2 / L ^ 3 := by
          have hex : Real.exp (-L * -(1 / 2 : ℝ)) = Real.exp (L / 2) := by congr 1; ring
          rw [hex]
          have h1' : (1 + Real.exp (L / 2)) * (4 * π ^ 2 / L ^ 3) ≤ 3 * (4 * π ^ 2 / L ^ 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact h1'.trans_eq (by ring)
        have ht_pos : 0 < |t| := by linarith
        have hΦ_bd : ‖hannLaplace L s‖ ≤ (16 * π ^ 2 / L ^ 3) / |t| ^ 3 := by
          calc ‖hannLaplace L s‖
              ≤ (1 + Real.exp (-L * -(1 / 2 : ℝ))) * (4 * π ^ 2 / L ^ 3) /
                  (|t| * (t ^ 2 - (2 * π / L) ^ 2)) := hdec
            _ ≤ (12 * π ^ 2 / L ^ 3) / (|t| * ((3 / 4 : ℝ) * |t| ^ 2)) :=
                  div_le_div₀ (by positivity) hnum_le (by positivity)
                    (mul_le_mul_of_nonneg_left hden_ge ht_pos.le)
            _ = (16 * π ^ 2 / L ^ 3) / |t| ^ 3 := by field_simp [ht_pos.ne', hL.ne']; ring
        calc ‖hannLaplace L s‖ / ‖s‖
            ≤ ((16 * π ^ 2 / L ^ 3) / |t| ^ 3) / |t| :=
              div_le_div₀ (by positivity) hΦ_bd ht_pos hns
          _ = (16 * π ^ 2 / L ^ 3) / |t| ^ 4 := by rw [div_div]; ring
      have hld_lin : ‖-logDeriv riemannZeta s‖ ≤ 4 * |t| := by
        have hlog_lin : Real.log (|t| + 2) ≤ |t| + 1 := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < |t| + 2); linarith
        linarith
      have ht_pos : 0 < |t| := by linarith
      have hrpow : |t| ^ (-(3 : ℝ)) = 1 / |t| ^ 3 := by
        rw [Real.rpow_neg ht_pos.le, one_div]; norm_cast
      have hprod : ‖-logDeriv riemannZeta s‖ * ‖hannLaplace L s / s‖ ≤
          (64 * π ^ 2 / L ^ 3) * |t| ^ (-(3 : ℝ)) := by
        calc ‖-logDeriv riemannZeta s‖ * ‖hannLaplace L s / s‖
            ≤ (4 * |t|) * ((16 * π ^ 2 / L ^ 3) / |t| ^ 4) :=
              mul_le_mul hld_lin hdiv (norm_nonneg _) (by positivity)
          _ = (64 * π ^ 2 / L ^ 3) * (1 / |t| ^ 3) := by field_simp [ht_pos.ne', hL.ne']; ring
          _ = (64 * π ^ 2 / L ^ 3) * |t| ^ (-(3 : ℝ)) := by rw [hrpow]
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod hx_nn
  have hcont_f : Continuous f := by
    have hline : Continuous (fun t : ℝ ↦ -(1 / 2 : ℂ) + (t : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have heq : f = fun t : ℝ ↦
        ((x : ℂ) ^ (-(1 / 2 : ℂ) + (t : ℂ) * I) *
          (-logDeriv riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I))) *
          (hannLaplace L (-(1 / 2 : ℂ) + (t : ℂ) * I) / (-(1 / 2 : ℂ) + (t : ℂ) * I)) := by
      ext t; exact hannIntegrand_def L x _
    rw [heq]
    refine Continuous.mul ?_ ?_
    · refine Continuous.mul ?_ ?_
      · exact continuous_iff_continuousAt.mpr fun t ↦
          ContinuousAt.comp (g := fun z : ℂ ↦ (x : ℂ) ^ z)
            (f := fun y : ℝ ↦ -(1 / 2 : ℂ) + (y : ℂ) * I)
            (analyticAt_ofReal_cpow hx _).continuousAt hline.continuousAt
      · refine Continuous.neg (continuous_iff_continuousAt.mpr fun t ↦ ?_)
        have hs1 : -(1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; norm_num at this
        have hζne : riemannZeta (-(1 / 2 : ℂ) + (t : ℂ) * I) ≠ 0 :=
          riemannZeta_ne_zero_of_neg_three_quarters_le_re_of_le_zero (by simp; norm_num)
            (by simp)
        exact ContinuousAt.comp (g := logDeriv riemannZeta)
          (f := fun y : ℝ ↦ -(1 / 2 : ℂ) + (y : ℂ) * I)
          (AnalyticAt.logDeriv
            (analyticOn_riemannZeta _ hs1) hζne).continuousAt hline.continuousAt
    · refine Continuous.div ((differentiable_hannLaplace hL).continuous.comp hline) hline fun t ↦ ?_
      intro h; have := congrArg Complex.re h; norm_num at this
  have hg_even : ∀ t : ℝ, g (-t) = g t := fun t ↦ by simp [g]
  have hcongr1 : EqOn g (fun _ : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * 120) (Ioc 0 1) := by
    intro t ht; simp [g, abs_of_pos ht.1, ht.2]
  have hcongr2 : EqOn g (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (A + 2) + 28) / t))
      (Ioc 1 A) := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    simp [g, abs_of_pos ht_pos, not_le.mpr ht.1, ht.2]
  have hcongr3 : EqOn g
      (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (64 * π ^ 2 / L ^ 3) * t ^ (-(3 : ℝ))) (Ioi A) := by
    intro t ht
    have hgtA : A < t := mem_Ioi.mp ht
    have ht_pos : 0 < t := hA_pos.trans hgtA
    have hgt1 : ¬(t ≤ 1) := by linarith
    simp [g, abs_of_pos ht_pos, hgt1, not_le.mpr hgtA]
  have hg1 : IntegrableOn g (Ioc 0 1) volume :=
    (integrableOn_const (by simp : volume (Ioc (0 : ℝ) 1) ≠ ⊤)).congr_fun hcongr1.symm
      measurableSet_Ioc
  have hg2 : IntegrableOn g (Ioc 1 A) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (A + 2) + 28) / t))
        (Icc 1 A) :=
      continuousOn_const.mul (continuousOn_const.div continuousOn_id fun t ht ↦ by linarith [ht.1])
    exact (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun hcongr2.symm
      measurableSet_Ioc
  have hg3 : IntegrableOn g (Ioi A) volume := by
    have hbase : IntegrableOn
        (fun t : ℝ ↦ (x ^ (-(1 / 2 : ℝ)) * (64 * π ^ 2 / L ^ 3)) * t ^ (-(3 : ℝ)))
        (Ioi A) volume :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hA_pos).const_mul _
    exact hbase.congr_fun hcongr3.symm measurableSet_Ioi
  have hg_Ioi : IntegrableOn g (Ioi 0) volume := by
    have hun1 : Ioc (0 : ℝ) 1 ∪ Ioc 1 A = Ioc 0 A := Ioc_union_Ioc_eq_Ioc (by norm_num) hA_gt1.le
    have hun2 : Ioc (0 : ℝ) A ∪ Ioi A = Ioi 0 := Ioc_union_Ioi_eq_Ioi hA_pos.le
    rw [← hun2, ← hun1]
    exact (hg1.union hg2).union hg3
  have hg_Iic : IntegrableOn g (Iic 0) volume := by
    have hIio : IntegrableOn g (Iio 0) volume := by
      have hcomp := hg_Ioi.comp_neg
      simpa only [neg_Ioi, neg_zero, hg_even] using hcomp
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hg_int : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hg_Iic.union hg_Ioi
  have hf_int : Integrable f :=
    hg_int.mono' hcont_f.aestronglyMeasurable (Filter.Eventually.of_forall hpt)
  refine ⟨hf_int, ?_⟩
  have hint_g_Ioi : ∫ t in Ioi (0 : ℝ), g t =
      x ^ (-(1 / 2 : ℝ)) * (120 + 2 * (Real.log (A + 2) + 28) * Real.log A + 2 / L) := by
    have hun1 : Ioc (0 : ℝ) 1 ∪ Ioc 1 A = Ioc 0 A := Ioc_union_Ioc_eq_Ioc (by norm_num) hA_gt1.le
    have hun2 : Ioc (0 : ℝ) A ∪ Ioi A = Ioi 0 := Ioc_union_Ioi_eq_Ioi hA_pos.le
    have hdisj1 : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 A) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, h2.1]
    have hdisj2 : Disjoint (Ioc (0 : ℝ) A) (Ioi A) :=
      Set.disjoint_left.mpr fun t h1 h2 ↦ by linarith [h1.2, mem_Ioi.mp h2]
    rw [← hun2, setIntegral_union hdisj2 measurableSet_Ioi (hun1 ▸ hg1.union hg2) hg3,
      ← hun1, setIntegral_union hdisj1 measurableSet_Ioc hg1 hg2]
    have hi1 : ∫ t in Ioc (0 : ℝ) 1, g t = x ^ (-(1 / 2 : ℝ)) * 120 := by
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr1]
      simp
    have hi2 : ∫ t in Ioc (1 : ℝ) A, g t =
        x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (A + 2) + 28) * Real.log A) := by
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr2,
        ← intervalIntegral.integral_of_le hA_gt1.le]
      have hrew : (fun t : ℝ ↦ x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (A + 2) + 28) / t)) =
          fun t : ℝ ↦ (x ^ (-(1 / 2 : ℝ)) * (2 * (Real.log (A + 2) + 28))) * t⁻¹ := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one hA_pos, div_one]
      ring
    have hi3 : ∫ t in Ioi A, g t = x ^ (-(1 / 2 : ℝ)) * (2 / L) := by
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr3, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : -(3 : ℝ) < -1) hA_pos]
      have hr : -A ^ (-(3 : ℝ) + 1) / (-(3 : ℝ) + 1) = 1 / (2 * A ^ 2) := by
        rw [show -(3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg hA_pos.le, Real.rpow_two]
        field_simp [hA_pos.ne']
      rw [hr, mul_assoc]
      congr 1
      simp only [A]
      field_simp [Real.pi_pos.ne', hL.ne']
      ring
    rw [hi1, hi2, hi3]; ring
  have hint_g : ∫ t : ℝ, g t = 2 * ∫ t in Ioi (0 : ℝ), g t := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := g)
    simp only [neg_zero, hg_even] at hneg
    rw [← intervalIntegral.integral_Iic_add_Ioi hg_Iic hg_Ioi, hneg]
    ring
  have hnorm_le : ‖(1 / (2 * (π : ℂ))) * ∫ t : ℝ, f t‖ ≤ (1 / π) * ∫ t in Ioi (0 : ℝ), g t := by
    rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have h1 : ‖∫ t : ℝ, f t‖ ≤ ∫ t : ℝ, g t :=
      (norm_integral_le_integral_norm f).trans (integral_mono hf_int.norm hg_int hpt)
    rw [hint_g] at h1
    calc 1 / (2 * π) * ‖∫ t : ℝ, f t‖ ≤ 1 / (2 * π) * (2 * ∫ t in Ioi (0 : ℝ), g t) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / π) * ∫ t in Ioi (0 : ℝ), g t := by field_simp [Real.pi_pos.ne']
  refine hnorm_le.trans ?_
  rw [hint_g_Ioi]
  unfold hannLeftLineBound
  have hx_nn : 0 ≤ x ^ (-(1 / 2 : ℝ)) := by positivity
  have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
  have h1 : 120 / π ≤ 40 := by rw [div_le_iff₀ Real.pi_pos]; linarith
  have h2 : 2 / π ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
  have hlogA_nn : 0 ≤ Real.log A := Real.log_nonneg hA_gt1.le
  have hlogA2_nn : 0 ≤ Real.log (A + 2) + 28 := by
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ A + 2)]
  have hprod_le : (2 / π) * ((Real.log (A + 2) + 28) * Real.log A) ≤
      (Real.log (A + 2) + 28) * Real.log A := by
    nlinarith [mul_nonneg hlogA2_nn hlogA_nn]
  have hL_le : (2 / π) * (1 / L) ≤ 1 / L := by
    nlinarith [show (0 : ℝ) < 1 / L by positivity]
  have hrew : (1 / π) * (x ^ (-(1 / 2 : ℝ)) *
      (120 + 2 * (Real.log (A + 2) + 28) * Real.log A + 2 / L)) =
      x ^ (-(1 / 2 : ℝ)) *
        (120 / π + (2 / π) * ((Real.log (A + 2) + 28) * Real.log A) + (2 / π) * (1 / L)) := by
    ring
  rw [hrew]
  refine mul_le_mul_of_nonneg_left ?_ hx_nn
  change 120 / π + (2 / π) * ((Real.log (A + 2) + 28) * Real.log A) + (2 / π) * (1 / L) ≤
    40 + (Real.log (A + 2) + 28) * Real.log A + 1 / L
  linarith

/-! ### 3. Main explicit formula bounds -/

private lemma norm_zero_sum_le_two_mul_zetaZeroSum {L x T : ℝ} (hx : 0 < x) :
    ‖∑ ρ ∈ (finite_zeros_zetaEntireCompletion_strip T).toFinset,
        (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
          ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ))‖ ≤ 2 * zetaZeroSum L x T := by
  classical
  set ξ := TauCeti.LFunctions.zetaEntireCompletion
  have hfinT := finite_zeros_zetaEntireCompletion_strip T
  set Z : Finset ℂ := hfinT.toFinset
  set Zpos : Finset ℂ := Z.filter (fun ρ ↦ 0 < ρ.im)
  set Zneg : Finset ℂ := Z.filter (fun ρ ↦ ρ.im < 0)
  have hterm_norm : ∀ ρ : ℂ,
      ‖(analyticOrderNatAt ξ ρ : ℂ) * ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ))‖ =
        (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ := by
    intro ρ
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hx, mul_assoc]
  have hsplit : Z = Zpos ∪ Zneg := by
    ext ρ
    simp only [Zpos, Zneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hρ
      have hξ0 : ξ ρ = 0 := (hfinT.mem_toFinset.mp hρ).1
      have hne : ρ.im ≠ 0 := fun h ↦ zetaEntireCompletion_ne_zero_of_im_eq_zero_aux h hξ0
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inr ⟨hρ, h⟩
      · exact Or.inl ⟨hρ, h⟩
    · rintro (⟨hρ, _⟩ | ⟨hρ, _⟩) <;> exact hρ
  have hdisj : Disjoint Zpos Zneg :=
    Finset.disjoint_left.mpr fun ρ h1 h2 ↦ by
      linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  have hconj_sum :
      ∑ ρ ∈ Zneg, (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ =
        ∑ ρ ∈ Zpos, (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ := by
    refine Finset.sum_bij (fun ρ _ ↦ conj ρ) ?_ ?_ ?_ ?_
    · intro ρ hρ
      obtain ⟨hρZ, hρim⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hξ0, hρT⟩ := hfinT.mem_toFinset.mp hρZ
      refine Finset.mem_filter.mpr ⟨hfinT.mem_toFinset.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [zetaEntireCompletion_conj, hξ0, map_zero]
      · simpa using hρT
      · simp; linarith
    · intro a _ b _ hab
      simpa using congrArg conj hab
    · intro ρ hρ
      obtain ⟨hρZ, hρim⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hξ0, hρT⟩ := hfinT.mem_toFinset.mp hρZ
      refine ⟨conj ρ, Finset.mem_filter.mpr ⟨hfinT.mem_toFinset.mpr ⟨?_, ?_⟩, ?_⟩,
        Complex.conj_conj ρ⟩
      · rw [zetaEntireCompletion_conj, hξ0, map_zero]
      · simpa using hρT
      · simp; linarith
    · intro ρ _
      rw [analyticOrderNatAt_zetaEntireCompletion_conj_aux ρ]
      simp only [Complex.conj_re]
      have hdiv : hannLaplace L (conj ρ) / conj ρ = conj (hannLaplace L ρ / ρ) := by
        rw [hannLaplace_conj, map_div₀]
      rw [hdiv, Complex.norm_conj]
  have hZpos_eq :
      ∑ ρ ∈ Zpos, (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ =
        zetaZeroSum L x T := by
    unfold zetaZeroSum
    rw [finsum_eq_sum_of_support_subset _ (s := Zpos)]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      obtain ⟨hρZ, hρim⟩ := Finset.mem_filter.mp hρ
      obtain ⟨_, hρT⟩ := hfinT.mem_toFinset.mp hρZ
      rw [abs_of_pos hρim] at hρT
      simp [ξ, hρim, hρT]
    · intro ρ hρ
      rw [Function.mem_support] at hρ
      have hcond : 0 < ρ.im ∧ ρ.im ≤ T := by
        by_contra h
        exact hρ (by simp [h])
      have hord_ne : analyticOrderNatAt ξ ρ ≠ 0 := by
        intro h0
        apply hρ
        simp [ξ, hcond, h0]
      have hξ0 : ξ ρ = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hord_ne
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hfinT.mem_toFinset.mpr ⟨hξ0, by rw [abs_of_pos hcond.1]; exact hcond.2⟩, hcond.1⟩)
  calc ‖∑ ρ ∈ Z, (analyticOrderNatAt ξ ρ : ℂ) * ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ))‖
      ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt ξ ρ : ℂ) * ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ))‖ :=
        norm_sum_le _ _
    _ = ∑ ρ ∈ Z, (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖ := by
        refine Finset.sum_congr rfl fun ρ _ ↦ hterm_norm ρ
    _ = (∑ ρ ∈ Zpos, (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) +
          (∑ ρ ∈ Zneg, (analyticOrderNatAt ξ ρ : ℝ) * x ^ ρ.re * ‖hannLaplace L ρ / ρ‖) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ = 2 * zetaZeroSum L x T := by rw [hconj_sum, hZpos_eq]; ring

/-- **Explicit formula error bound for Hann-smoothed Chebyshev `ψ`**:
for `0 < L ≤ 1`, `1 ≤ x`, and any uniform bound `B` on the upper-half-plane zero sum
`zetaZeroSum L x T` (`1 ≤ T`), the Hann-smoothed average of `Chebyshev.psi` differs from
`x * Re(Φ_L(1)) - Re(ζ'/ζ(0))` by at most `hannLeftLineBound L x + 2 * B`. -/
theorem hann_explicit_formula_abs_le {L x B : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hx : 1 ≤ x)
    (hB : ∀ T : ℝ, 1 ≤ T → zetaZeroSum L x T ≤ B) :
    |(∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u) -
        (x * (hannLaplace L 1).re - (logDeriv riemannZeta 0).re)| ≤
      hannLeftLineBound L x + 2 * B := by
  have hx_pos : 0 < x := by linarith
  have hint_two := integrable_hannIntegrand_two hL hx_pos
  obtain ⟨hint_neg, hleft_bd⟩ := integrable_and_norm_left_vertical_integral_le hL hL1 hx_pos
  obtain ⟨C, hC_pos, hgood⟩ := exists_good_height_and_logDeriv_bound
  choose Tseq hT_gt hT_lt hT_no hT_ld using hgood
  have hT_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hT_gt k).le)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hT_bot : Tendsto (fun k ↦ -Tseq k) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hT_top
  set Rseq : ℕ → ℂ := fun k ↦
    (1 / (2 * (π : ℂ))) * (∫ y in (-Tseq k)..(Tseq k), hannIntegrand L x ((2 : ℂ) + (y : ℂ) * I))
  set Lseq : ℕ → ℂ := fun k ↦
    (1 / (2 * (π : ℂ))) *
      (∫ y in (-Tseq k)..(Tseq k), hannIntegrand L x (-(1 / 2 : ℂ) + (y : ℂ) * I))
  set Hseq : ℕ → ℂ := fun k ↦
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)) -
    (1 / (2 * (π : ℂ) * I)) *
      (∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + (Tseq k : ℂ) * I))
  set Rlim : ℂ :=
    (1 / (2 * (π : ℂ))) * ∫ y : ℝ, hannIntegrand L x ((2 : ℂ) + (y : ℂ) * I)
  set Llim : ℂ :=
    (1 / (2 * (π : ℂ))) * ∫ y : ℝ, hannIntegrand L x (-(1 / 2 : ℂ) + (y : ℂ) * I)
  set M₀ : ℂ := (x : ℂ) * hannLaplace L 1 - logDeriv riemannZeta 0
  have hR_tend : Tendsto Rseq atTop (𝓝 Rlim) :=
    (intervalIntegral_tendsto_integral hint_two hT_bot hT_top).const_mul _
  have hL_tend : Tendsto Lseq atTop (𝓝 Llim) :=
    (intervalIntegral_tendsto_integral hint_neg hT_bot hT_top).const_mul _
  have hH_tend : Tendsto (fun k ↦ ‖Hseq k‖) atTop (𝓝 0) := by
    set C_H : ℝ := 5 / (2 * π) * x ^ (2 : ℝ) * C * (16 * π ^ 2 / L ^ 3)
    have hK_tend : Tendsto (fun k : ℕ ↦ C_H / ((k : ℝ) + 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 4) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    refine squeeze_zero_norm' ?_ hK_tend
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (4 * π / L)
    filter_upwards [Filter.eventually_ge_atTop k₀] with k hk
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hK_ge : 4 * π / L < (k : ℝ) + 4 := by
      have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hT_ge : 4 * π / L < Tseq k := hK_ge.trans (hT_gt k)
    have hT_pos : 0 < Tseq k := lt_trans (by positivity) hT_ge
    have hK_pos : 0 < (k : ℝ) + 4 := by positivity
    have hedge : ∀ (t : ℝ), |t| = Tseq k →
        (∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 2 →
          ‖logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * ((k : ℝ) + 4) ^ 3) →
        ‖(1 / (2 * (π : ℂ) * I)) *
          ∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
          (1 / 2) * (C_H / ((k : ℝ) + 4)) := by
      intro t ht_abs hld_bd
      have hpt_bd : ∀ σ ∈ uIoc (-(1 / 2 : ℝ)) 2,
          ‖hannIntegrand L x ((σ : ℂ) + (t : ℂ) * I)‖ ≤
            x ^ (2 : ℝ) * (C * ((k : ℝ) + 4) ^ 3) * ((16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4) := by
        intro σ hσ
        rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hσ
        set s : ℂ := (σ : ℂ) + (t : ℂ) * I
        have hs_re : s.re = σ := by simp [s]
        have hs_im : s.im = t := by simp [s]
        have hx_le : ‖(x : ℂ) ^ s‖ ≤ x ^ (2 : ℝ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, hs_re]
          exact Real.rpow_le_rpow_of_exponent_le hx hσ.2
        have hld' : ‖-logDeriv riemannZeta s‖ ≤ C * ((k : ℝ) + 4) ^ 3 := by
          rw [norm_neg]; exact hld_bd σ hσ.1.le hσ.2
        have hω : 2 * π / L < |s.im| := by
          rw [hs_im, ht_abs]
          have : 0 < 2 * π / L := by positivity
          have : 4 * π / L = 2 * (2 * π / L) := by ring
          linarith
        have hdec := norm_hannLaplace_decay_of_re_ge (σ₀ := -(1 / 2 : ℝ)) hL
          (by rw [hs_re]; exact hσ.1.le) hω
        rw [hs_im, ht_abs] at hdec
        have hsq : t ^ 2 = (Tseq k) ^ 2 := by rw [← sq_abs t, ht_abs]
        rw [hsq] at hdec
        have hden_ge : (3 / 4 : ℝ) * (Tseq k) ^ 2 ≤ (Tseq k) ^ 2 - (2 * π / L) ^ 2 := by
          have h2' : 2 * (2 * π / L) < Tseq k := by
            have : 4 * π / L = 2 * (2 * π / L) := by ring
            linarith
          nlinarith [show (0 : ℝ) < 2 * π / L by positivity]
        have hexp_le : 1 + Real.exp (-L * -(1 / 2 : ℝ)) ≤ 3 := by
          have : Real.exp (-L * -(1 / 2 : ℝ)) = Real.exp (L / 2) := by congr 1; ring
          rw [this]
          linarith [(Real.exp_le_exp.mpr (by linarith : L / 2 ≤ 1 / 2)).trans exp_half_le_two]
        have hΦ_div : ‖hannLaplace L s / s‖ ≤ (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4 := by
          rw [norm_div]
          have hns : Tseq k ≤ ‖s‖ := by rw [← ht_abs, ← hs_im]; exact Complex.abs_im_le_norm s
          have hΦ_le : ‖hannLaplace L s‖ ≤ (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 3 := by
            calc ‖hannLaplace L s‖
                ≤ (1 + Real.exp (-L * -(1 / 2 : ℝ))) * (4 * π ^ 2 / L ^ 3) /
                    (Tseq k * ((Tseq k) ^ 2 - (2 * π / L) ^ 2)) := hdec
              _ ≤ (3 * (4 * π ^ 2 / L ^ 3)) / (Tseq k * ((3 / 4 : ℝ) * (Tseq k) ^ 2)) :=
                  div_le_div₀ (by positivity)
                    (mul_le_mul_of_nonneg_right hexp_le (by positivity))
                    (by positivity)
                    (mul_le_mul_of_nonneg_left hden_ge hT_pos.le)
              _ = (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 3 := by
                  field_simp [hT_pos.ne', hL.ne']; ring
          calc ‖hannLaplace L s‖ / ‖s‖
              ≤ ((16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 3) / Tseq k :=
                div_le_div₀ (by positivity) hΦ_le hT_pos hns
            _ = (16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4 := by rw [div_div]; ring
        rw [hannIntegrand_def, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hx_le hld' (norm_nonneg _) (by positivity))
          hΦ_div (norm_nonneg _) (by positivity)
      have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_bd
      rw [show |(2 : ℝ) - -(1 / 2 : ℝ)| = 5 / 2 by norm_num] at hint_bd
      rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hK3T4 : ((k : ℝ) + 4) ^ 3 / (Tseq k) ^ 4 ≤ 1 / ((k : ℝ) + 4) := by
        have hT4 : ((k : ℝ) + 4) ^ 4 ≤ (Tseq k) ^ 4 :=
          pow_le_pow_left₀ hK_pos.le (hT_gt k).le 4
        rw [div_le_div_iff₀ (pow_pos hT_pos 4) hK_pos]
        nlinarith
      calc 1 / (2 * π) * ‖∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + (t : ℂ) * I)‖
          ≤ 1 / (2 * π) *
              (x ^ (2 : ℝ) * (C * ((k : ℝ) + 4) ^ 3) * ((16 * π ^ 2 / L ^ 3) / (Tseq k) ^ 4) *
                (5 / 2)) :=
            mul_le_mul_of_nonneg_left hint_bd (by positivity)
        _ = (1 / 2) * C_H * (((k : ℝ) + 4) ^ 3 / (Tseq k) ^ 4) := by
            simp only [C_H]; field_simp [Real.pi_pos.ne', hL.ne', hT_pos.ne']
        _ ≤ (1 / 2) * C_H * (1 / ((k : ℝ) + 4)) := by
            refine mul_le_mul_of_nonneg_left hK3T4 (by positivity)
        _ = (1 / 2) * (C_H / ((k : ℝ) + 4)) := by ring
    have hbot := hedge (-Tseq k) (by rw [abs_neg, abs_of_pos hT_pos])
      (fun σ h1 h2 ↦ (hT_ld k σ h1 h2).2)
    have htop := hedge (Tseq k) (abs_of_pos hT_pos)
      (fun σ h1 h2 ↦ (hT_ld k σ h1 h2).1)
    calc ‖Hseq k‖
        ≤ ‖(1 / (2 * (π : ℂ) * I)) *
            ∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + ((-Tseq k : ℝ) : ℂ) * I)‖ +
          ‖(1 / (2 * (π : ℂ) * I)) *
            ∫ σ in (-(1 / 2 : ℝ))..2, hannIntegrand L x ((σ : ℂ) + (Tseq k : ℂ) * I)‖ :=
          norm_sub_le _ _
      _ ≤ (1 / 2) * (C_H / ((k : ℝ) + 4)) + (1 / 2) * (C_H / ((k : ℝ) + 4)) :=
          add_le_add hbot htop
      _ = C_H / ((k : ℝ) + 4) := by ring
  have hineq : ∀ k : ℕ, ‖Rseq k - M₀‖ ≤ ‖Lseq k‖ + ‖Hseq k‖ + 2 * B := by
    intro k
    have hTk1 : 1 ≤ Tseq k := by linarith [hT_gt k]
    have hrect := finite_rect_explicit_formula (L := L) (x := x) (T := Tseq k) hL hx_pos hTk1
      (hT_no k)
    set Zsum : ℂ := ∑ ρ ∈ (finite_zeros_zetaEntireCompletion_strip (Tseq k)).toFinset,
      (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℂ) *
        ((x : ℂ) ^ ρ * (hannLaplace L ρ / ρ))
    have hdiff_eq : Rseq k - M₀ = Lseq k - Hseq k - Zsum := by
      simp only [Rseq, Lseq, Hseq, M₀, Zsum] at hrect ⊢
      linear_combination hrect
    have hZ_bd : ‖Zsum‖ ≤ 2 * B :=
      (norm_zero_sum_le_two_mul_zetaZeroSum hx_pos).trans (by linarith [hB (Tseq k) hTk1])
    rw [hdiff_eq]
    calc ‖Lseq k - Hseq k - Zsum‖
        ≤ ‖Lseq k - Hseq k‖ + ‖Zsum‖ := norm_sub_le _ _
      _ ≤ (‖Lseq k‖ + ‖Hseq k‖) + 2 * B := add_le_add (norm_sub_le _ _) hZ_bd
  have hlim_le : ‖Rlim - M₀‖ ≤ ‖Llim‖ + 0 + 2 * B :=
    le_of_tendsto_of_tendsto ((hR_tend.sub tendsto_const_nhds).norm)
      (((hL_tend.norm.add hH_tend).add tendsto_const_nhds))
      (Filter.Eventually.of_forall hineq)
  have hperron := hann_perron_formula hL hx
  have hRlim_eq : Rlim =
      ((∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u : ℝ) : ℂ) := by
    simpa [Rlim, hannIntegrand_def] using hperron.symm
  have hre_eq :
      (Rlim - M₀).re =
        (∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u) -
          (x * (hannLaplace L 1).re - (logDeriv riemannZeta 0).re) := by
    rw [hRlim_eq]
    simp [M₀]
  calc |(∫ u in (0 : ℝ)..L, Chebyshev.psi (x * Real.exp (-u)) * hannWeight L u) -
          (x * (hannLaplace L 1).re - (logDeriv riemannZeta 0).re)|
      = |(Rlim - M₀).re| := by rw [hre_eq]
    _ ≤ ‖Rlim - M₀‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Llim‖ + 2 * B := by linarith
    _ ≤ hannLeftLineBound L x + 2 * B := by linarith

/-- Explicit bound on `|(logDeriv riemannZeta 0).re|`, obtained by applying
`hann_explicit_formula_abs_le` at `L = 1` and `x = 1`. -/
theorem abs_logDeriv_riemannZeta_zero_re_le {B₁ : ℝ}
    (hB₁ : ∀ T : ℝ, 1 ≤ T → zetaZeroSum 1 1 T ≤ B₁) :
    |(logDeriv riemannZeta 0).re| ≤ 135 + 2 * B₁ := by
  have hexp := hann_explicit_formula_abs_le (L := 1) (x := 1) (B := B₁)
    zero_lt_one le_rfl le_rfl hB₁
  have hpsi_zero :
      ∫ u in (0 : ℝ)..1, Chebyshev.psi (1 * Real.exp (-u)) * hannWeight 1 u = 0 := by
    have hcongr : ∀ u ∈ uIoc (0 : ℝ) 1,
        Chebyshev.psi (1 * Real.exp (-u)) * hannWeight 1 u = 0 := by
      intro u hu
      rw [uIoc_of_le zero_le_one] at hu
      have hle1 : 1 * Real.exp (-u) ≤ 1 := by
        rw [one_mul, Real.exp_le_one_iff]; linarith [hu.1]
      have hpsi : Chebyshev.psi (1 * Real.exp (-u)) = 0 := by
        unfold Chebyshev.psi
        have hfl : ⌊1 * Real.exp (-u)⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one hle1
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [Finset.mem_Ioc] at hn
        have hn1 : n = 1 := by omega
        simp [hn1]
      rw [hpsi, zero_mul]
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ hcongr u hu),
      intervalIntegral.integral_zero]
  rw [hpsi_zero, one_mul, zero_sub, abs_neg] at hexp
  have hΦ1 : |(hannLaplace 1 1).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (norm_hannLaplace_le_of_re_nonneg zero_lt_one (by simp))
  have hleft1 : hannLeftLineBound 1 1 ≤ 134 := by
    unfold hannLeftLineBound
    simp only [Real.one_rpow, one_mul, div_one]
    have hpi : 4 * π < 13 := by linarith [Real.pi_lt_d2]
    have hexp3 : (20 : ℝ) < Real.exp 3 := by
      have he1 : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
      nlinarith
    have hlog1 : Real.log (4 * π + 2) ≤ 3 :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith)
    have hlog2 : Real.log (4 * π) ≤ 3 :=
      (Real.log_le_iff_le_exp (by positivity)).mpr (by linarith)
    have hlog2_nn : 0 ≤ Real.log (4 * π) :=
      Real.log_nonneg (by linarith [Real.pi_gt_three])
    nlinarith
  have htri : |(logDeriv riemannZeta 0).re| ≤
      |(hannLaplace 1 1).re - (logDeriv riemannZeta 0).re| + |(hannLaplace 1 1).re| := by
    have h1 := abs_add_le ((hannLaplace 1 1).re - (logDeriv riemannZeta 0).re)
      (-(hannLaplace 1 1).re)
    rw [abs_neg] at h1
    have heq : (hannLaplace 1 1).re - (logDeriv riemannZeta 0).re + -(hannLaplace 1 1).re =
        -(logDeriv riemannZeta 0).re := by ring
    rw [heq, abs_neg] at h1
    exact h1
  linarith

/-- Explicit lower bound for `Chebyshev.psi x` from the Hann-smoothed explicit formula. -/
theorem hann_psi_lower_bound {L x B B₁ : ℝ} (hL : 0 < L) (hL1 : L ≤ 1) (hx : 1 ≤ x)
    (hB : ∀ T : ℝ, 1 ≤ T → zetaZeroSum L x T ≤ B)
    (hB₁ : ∀ T : ℝ, 1 ≤ T → zetaZeroSum 1 1 T ≤ B₁) :
    x * (1 - L / 2) - (135 + 2 * B₁) - hannLeftLineBound L x - 2 * B ≤ Chebyshev.psi x := by
  have h1 := hann_chebyshevPsi_le hL (by linarith : 0 < x)
  have h2 := (abs_le.mp (hann_explicit_formula_abs_le hL hL1 hx hB)).1
  have h3 := one_sub_hannLaplace_one_re_le hL
  have h4 := (abs_le.mp (abs_logDeriv_riemannZeta_zero_re_le hB₁)).2
  have h5 : x * (1 - L / 2) ≤ x * (hannLaplace L 1).re := by nlinarith
  linarith

end

end ExplicitPrimeAbundancy
