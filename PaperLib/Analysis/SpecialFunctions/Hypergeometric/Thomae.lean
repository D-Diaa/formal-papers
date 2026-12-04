module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Kummer–Thomae and Thomae Transformations for Unit-Argument Regularized `₃F₂(1)`

This module develops the analytic convergence, affine-parameter holomorphy, and classical
Kummer–Thomae and Thomae transformations for the regularized generalized hypergeometric function
`Complex.regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1` (`₃F̃₂(a₁, a₂, a₃; b₁, b₂; 1)`) at unit
argument:

1. **Absolute convergence, series representation, and `Hypergeometric.generalized` bridge**:
   - locally uniform Stirling power-law decay of `regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n`
     and absolute summability `Complex.summable_norm_regularizedHGFunCoeff_three_two` on the open
     parametric excess half-space `0 < (b₁ + b₂ - a₁ - a₂ - a₃).re`;
   - unconditional series identity `Complex.regularizedHGFun_three_two_one_eq_tsum`, convergent
     `HasSum` evaluation `Complex.hasSum_regularizedHGFun_three_two_one`, and normalization bridge
     `Complex.gamma_mul_regularizedHGFun_three_two_one_eq_generalized`.
2. **Holomorphy in affine parameter families**:
   - locally uniform convergence on compact subsets and complex analyticity
     `Complex.analyticOnNhd_regularizedHGFun_three_two_one_of_affine` whenever the parametric
     excess has positive real part on an open domain `U ⊆ ℂ`.
3. **Kummer–Thomae first transformation and Thomae's second transformation**:
   - Kummer–Thomae first transformation `Complex.regularizedHGFun_three_two_one_kummer_thomae`
     under `0 < (d + e - a - b - c).re` and `0 < (d - c).re`, proved via Euler's `₂F₁`
     transformation integrated against a Beta kernel on real open intervals and extended by
     five-variable identity-theorem analytic continuation;
   - Thomae's second transformation `Complex.regularizedHGFun_three_two_one_thomae` under
     `0 < (d + e - a - b - c).re` and `0 < a.re`, deduced by iterating Kummer–Thomae on an open
     sub-half-plane in `d` and continuing analytically across `0 < (d + e - a - b - c).re`.
4. **Concrete evaluations and boundary sharpness**:
   - terminating evaluation at `a = 0` (`Complex.regularizedHGFun_three_two_one_zero_left`),
     Gauss cancellation `c = e` (`Complex.regularizedHGFun_three_two_one_gauss`), and divergence
     at zero parametric excess (`Complex.not_summable_regularizedHGFunCoeff_one_one_one_one_two`).

## Main declarations

* `Complex.regularizedHGFun_three_two_one_eq_tsum`,
  `Complex.summable_norm_regularizedHGFunCoeff_three_two`,
  `Complex.summable_regularizedHGFunCoeff_three_two`,
  `Complex.hasSum_regularizedHGFun_three_two_one`,
  `Complex.gamma_mul_regularizedHGFun_three_two_one_eq_generalized`.
* `Complex.analyticOnNhd_regularizedHGFun_three_two_one_of_affine`.
* `Complex.regularizedHGFun_three_two_one_kummer_thomae`,
  `Complex.regularizedHGFun_three_two_one_thomae`.
* `Complex.regularizedHGFun_three_two_one_zero_left`,
  `Complex.regularizedHGFun_three_two_one_gauss`,
  `Complex.not_summable_regularizedHGFunCoeff_one_one_one_one_two`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology

namespace Complex

/-! ### 1. Coefficient Formula, Stirling Bounds, and Convergence at `z = 1` -/

private lemma regularizedHGFunCoeff_three_two_eq (a₁ a₂ a₃ b₁ b₂ : ℂ) (n : ℕ) :
    regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n =
      ((ascPochhammer ℂ n).eval a₁ * (ascPochhammer ℂ n).eval a₂ *
        (ascPochhammer ℂ n).eval a₃) *
        ((n ! : ℂ)⁻¹ * (Gamma (b₁ + n))⁻¹ * (Gamma (b₂ + n))⁻¹) := by
  rw [regularizedHGFunCoeff]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, div_eq_mul_inv, mul_inv]
  ring

/-- Unconditional series expansion of `regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1` as the `tsum`
of its coefficients. -/
theorem regularizedHGFun_three_two_one_eq_tsum (a₁ a₂ a₃ b₁ b₂ : ℂ) :
    regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1 =
      ∑' n : ℕ, regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n := by
  rw [regularizedHGFun, regularizedHGFunSeries, ← FormalMultilinearSeries.ofScalarsSum,
    FormalMultilinearSeries.ofScalars_sum_eq]
  simp

private lemma abs_log_norm_Gamma_add_nat_sub_le (R : ℝ) (hR : 1 ≤ R) :
    ∃ C : ℝ, ∀ w : ℂ, ‖w‖ ≤ R → ∀ n : ℕ, 2 * R ≤ (n : ℝ) →
      |Real.log ‖Gamma (w + n)‖ -
        (((n : ℝ) + w.re - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
          Real.log (2 * Real.pi) / 2)| ≤ C := by
  refine ⟨2 + 2 * R + (R + 1 / 2) + R * (Real.pi / 2) + R, fun w hw n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by linarith
  have hwre : |w.re| ≤ R := (abs_re_le_norm w).trans hw
  have hwim : |w.im| ≤ R := (abs_im_le_norm w).trans hw
  have hs_re : (n : ℝ) / 2 ≤ (w + n).re := by
    rw [add_re, natCast_re]; linarith [(abs_le.mp hwre).1]
  have hs_ne : w + n ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; rw [zero_re] at this; linarith
  have hs_norm_pos : 0 < ‖w + n‖ := norm_pos_iff.mpr hs_ne
  have hs_norm_lo : (n : ℝ) / 2 ≤ ‖w + n‖ := hs_re.trans (re_le_norm _)
  have hnorm_sub : |‖w + n‖ - (n : ℝ)| ≤ R := by
    rw [abs_le]
    have h1 := norm_add_le w (n : ℂ); rw [Complex.norm_natCast] at h1
    have h2 := norm_sub_le (w + n) w; rw [add_sub_cancel_left, Complex.norm_natCast] at h2
    exact ⟨by linarith, by linarith⟩
  have hs_arg : |(w + n).arg| ≤ Real.pi / 2 := abs_arg_le_pi_div_two_iff.mpr (by linarith)
  have hst2 : |Real.log ‖Gamma (w + n)‖ -
      (((w + n).re - 1 / 2) * Real.log ‖w + n‖ - (w + n).im * (w + n).arg - (w + n).re +
        Real.log (2 * Real.pi) / 2)| ≤ 2 := by
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2) (by positivity)
      (by linarith [Real.pi_pos]) (by simpa [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
        using hs_arg) hs_ne
    refine hst.trans ?_
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul]
    exact div_le_self zero_le_two (by linarith)
  have hupper : Real.log ‖w + n‖ - Real.log (n : ℝ) ≤ R / (n : ℝ) := by
    rw [← Real.log_div hs_norm_pos.ne' hn_pos.ne']
    calc Real.log (‖w + n‖ / (n : ℝ))
        ≤ ‖w + n‖ / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos hs_norm_pos hn_pos)
      _ = (‖w + n‖ - (n : ℝ)) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ R / (n : ℝ) := div_le_div_of_nonneg_right (abs_le.mp hnorm_sub).2 hn_pos.le
  have hlower : -(2 * R / (n : ℝ)) ≤ Real.log ‖w + n‖ - Real.log (n : ℝ) := by
    have hinv := Real.log_le_sub_one_of_pos (div_pos hn_pos hs_norm_pos)
    rw [Real.log_div hn_pos.ne' hs_norm_pos.ne',
      show (n : ℝ) / ‖w + n‖ - 1 = ((n : ℝ) - ‖w + n‖) / ‖w + n‖ by
        field_simp [hs_norm_pos.ne']] at hinv
    have h2 : ((n : ℝ) - ‖w + n‖) / ‖w + n‖ ≤ 2 * R / (n : ℝ) :=
      calc ((n : ℝ) - ‖w + n‖) / ‖w + n‖
          ≤ R / ‖w + n‖ :=
            div_le_div_of_nonneg_right (by linarith [(abs_le.mp hnorm_sub).1]) (norm_nonneg _)
        _ ≤ R / ((n : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hs_norm_lo
        _ = 2 * R / (n : ℝ) := by field_simp [hn_pos.ne']
    linarith
  have hlog_abs : |Real.log ‖w + n‖ - Real.log (n : ℝ)| ≤ 2 * R / (n : ℝ) :=
    abs_le.mpr ⟨hlower, hupper.trans (div_le_div_of_nonneg_right (by linarith) hn_pos.le)⟩
  have hlog_diff : |Real.log ‖w + n‖ - Real.log (n : ℝ)| ≤ 1 :=
    hlog_abs.trans ((div_le_one hn_pos).mpr hn)
  have hn_log : |(n : ℝ) * (Real.log ‖w + n‖ - Real.log (n : ℝ))| ≤ 2 * R := by
    rw [abs_mul, abs_of_pos hn_pos]
    exact (mul_le_mul_of_nonneg_left hlog_abs hn_pos.le).trans_eq (mul_div_cancel₀ _ hn_pos.ne')
  have hw_log : |(w.re - 1 / 2) * (Real.log ‖w + n‖ - Real.log (n : ℝ))| ≤ R + 1 / 2 := by
    rw [abs_mul]
    have h1 : |w.re - 1 / 2| ≤ R + 1 / 2 :=
      (abs_sub _ _).trans (by rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]; linarith)
    exact (mul_le_mul h1 hlog_diff (abs_nonneg _) (by linarith)).trans_eq (mul_one _)
  have him_arg : |w.im * (w + n).arg| ≤ R * (Real.pi / 2) := by
    rw [abs_mul]; exact mul_le_mul hwim hs_arg (abs_nonneg _) (by linarith)
  set A := Real.log ‖Gamma (w + n)‖ -
    (((w + n).re - 1 / 2) * Real.log ‖w + n‖ - (w + n).im * (w + n).arg - (w + n).re +
      Real.log (2 * Real.pi) / 2)
  set B := (n : ℝ) * (Real.log ‖w + n‖ - Real.log (n : ℝ))
  set D := (w.re - 1 / 2) * (Real.log ‖w + n‖ - Real.log (n : ℝ))
  set E := w.im * (w + n).arg
  rw [show Real.log ‖Gamma (w + n)‖ -
      (((n : ℝ) + w.re - 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + Real.log (2 * Real.pi) / 2) =
      (((A + B) + D) - E) - w.re by
    simp only [A, B, D, E, add_re, add_im, natCast_re, natCast_im, add_zero]; ring]
  have h1 := abs_sub (((A + B) + D) - E) w.re
  have h2 := abs_sub ((A + B) + D) E
  have h3 := abs_add_le (A + B) D
  have h4 := abs_add_le A B
  linarith

private lemma ascPochhammer_eval_add_nat_complex (m n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (m + n)).eval a =
      (ascPochhammer ℂ m).eval a * (ascPochhammer ℂ n).eval (a + m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih, Nat.cast_add]; ring

private lemma norm_ascPochhammer_le_gamma_add (R : ℝ) :
    ∃ A > 0, ∀ a : ℂ, ‖a‖ ≤ R → ∀ n : ℕ, ⌈R⌉₊ + 1 ≤ n →
      ‖(ascPochhammer ℂ n).eval a‖ ≤ A * ‖Gamma (a + n)‖ := by
  set k₀ : ℕ := ⌈R⌉₊ + 1
  have hk₀_gt : R < (k₀ : ℝ) := by
    dsimp only [k₀]; push_cast; linarith [Nat.le_ceil R]
  have hcont : ContinuousOn
      (fun a : ℂ ↦ ‖(ascPochhammer ℂ k₀).eval a / Gamma (a + k₀)‖)
      (Metric.closedBall (0 : ℂ) R) := by
    refine ContinuousOn.norm (ContinuousOn.div ?_ ?_ ?_)
    · exact Polynomial.continuousOn (p := ascPochhammer ℂ k₀)
    · intro a ha
      rw [Metric.mem_closedBall, dist_zero_right] at ha
      have hre : 0 < (a + k₀).re := by
        rw [add_re, natCast_re]; linarith [(abs_le.mp ((abs_re_le_norm a).trans ha)).1]
      have hnp : ∀ m : ℕ, a + k₀ ≠ -(m : ℂ) := fun m hm ↦ by
        have := congrArg Complex.re hm; rw [neg_re, natCast_re] at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      exact (ContinuousAt.comp (g := Gamma) (f := fun z : ℂ ↦ z + k₀)
        (differentiableAt_Gamma _ hnp).continuousAt (by fun_prop)).continuousWithinAt
    · intro a ha
      rw [Metric.mem_closedBall, dist_zero_right] at ha
      exact Gamma_ne_zero_of_re_pos (by
        rw [add_re, natCast_re]; linarith [(abs_le.mp ((abs_re_le_norm a).trans ha)).1])
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
  refine ⟨max B 0 + 1, by positivity, fun a ha n hn ↦ ?_⟩
  have ha_ball : a ∈ Metric.closedBall (0 : ℂ) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hak₀_re : 0 < (a + k₀).re := by
    rw [add_re, natCast_re]; linarith [(abs_le.mp ((abs_re_le_norm a).trans ha)).1]
  have hak₀_np : ∀ m : ℕ, a + k₀ ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm; rw [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGak₀ : Gamma (a + k₀) ≠ 0 := Gamma_ne_zero_of_re_pos hak₀_re
  have hsplit : (ascPochhammer ℂ n).eval a =
      ((ascPochhammer ℂ k₀).eval a / Gamma (a + k₀)) * Gamma (a + n) := by
    conv_lhs => rw [← Nat.add_sub_of_le hn, ascPochhammer_eval_add_nat_complex]
    have hG := (div_eq_iff hGak₀).mp (Gamma_add_nat_div_Gamma_eq (a + k₀) hak₀_np (n := n - k₀))
    have harg : a + (k₀ : ℂ) + ((n - k₀ : ℕ) : ℂ) = a + n := by
      rw [Nat.cast_sub hn]; ring
    rw [harg] at hG; rw [hG]; field_simp [hGak₀]
  have hBle : ‖(ascPochhammer ℂ k₀).eval a / Gamma (a + k₀)‖ ≤ max B 0 + 1 := by
    have h1 := hB a ha_ball
    rw [Real.norm_eq_abs, abs_norm] at h1
    linarith [le_max_left B 0]
  rw [hsplit, norm_mul]
  exact mul_le_mul_of_nonneg_right hBle (norm_nonneg _)

private lemma norm_regularizedHGFunCoeff_three_two_bound {R : ℝ} (hR : 1 ≤ R) (ε : ℝ) :
    ∃ M > 0, ∃ N : ℕ, ∀ a₁ a₂ a₃ b₁ b₂ : ℂ,
      ‖a₁‖ ≤ R → ‖a₂‖ ≤ R → ‖a₃‖ ≤ R → ‖b₁‖ ≤ R → ‖b₂‖ ≤ R →
      ε ≤ (b₁ + b₂ - a₁ - a₂ - a₃).re →
      ∀ n : ℕ, N ≤ n →
        ‖regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n‖ ≤ M * (n : ℝ) ^ (-(1 + ε)) := by
  obtain ⟨C, hC⟩ := abs_log_norm_Gamma_add_nat_sub_le R hR
  obtain ⟨A, hA, hA_bound⟩ := norm_ascPochhammer_le_gamma_add R
  refine ⟨A ^ 3 * Real.exp (6 * C), by positivity,
    max (⌈2 * R⌉₊ + 1) (⌈R⌉₊ + 1), fun a₁ a₂ a₃ b₁ b₂ ha₁ ha₂ ha₃ hb₁ hb₂ hre n hn ↦ ?_⟩
  have hn_2R : 2 * R ≤ (n : ℝ) := by
    have : (⌈2 * R⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    linarith [Nat.le_ceil (2 * R)]
  have hn_k0 : ⌈R⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hpos_arg : ∀ w : ℂ, ‖w‖ ≤ R → 0 < (w + n).re := fun w hw ↦ by
    rw [add_re, natCast_re]; linarith [(abs_le.mp ((abs_re_le_norm w).trans hw)).1]
  have hGa₁ : 0 < ‖Gamma (a₁ + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg a₁ ha₁))
  have hGa₂ : 0 < ‖Gamma (a₂ + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg a₂ ha₂))
  have hGa₃ : 0 < ‖Gamma (a₃ + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg a₃ ha₃))
  have hGb₁ : 0 < ‖Gamma (b₁ + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg b₁ hb₁))
  have hGb₂ : 0 < ‖Gamma (b₂ + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hpos_arg b₂ hb₂))
  have hG1 : 0 < ‖Gamma (1 + n)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos
    (hpos_arg 1 (by rw [norm_one]; exact hR)))
  have hfac_eq : ‖(n ! : ℂ)‖ = ‖Gamma (1 + n)‖ := by
    rw [add_comm (1 : ℂ), Gamma_nat_eq_factorial]
  set Q : ℝ := (‖Gamma (a₁ + n)‖ * ‖Gamma (a₂ + n)‖ * ‖Gamma (a₃ + n)‖) /
    (‖Gamma (1 + n)‖ * ‖Gamma (b₁ + n)‖ * ‖Gamma (b₂ + n)‖)
  have hQ_pos : 0 < Q := by dsimp only [Q]; positivity
  have hstep1 : ‖regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n‖ ≤ A ^ 3 * Q := by
    rw [regularizedHGFunCoeff_three_two_eq]
    simp only [norm_mul, norm_inv, hfac_eq]
    have hp1 := hA_bound a₁ ha₁ n hn_k0
    have hp2 := hA_bound a₂ ha₂ n hn_k0
    have hp3 := hA_bound a₃ ha₃ n hn_k0
    have hp12 : ‖(ascPochhammer ℂ n).eval a₁‖ * ‖(ascPochhammer ℂ n).eval a₂‖ ≤
        (A * ‖Gamma (a₁ + n)‖) * (A * ‖Gamma (a₂ + n)‖) :=
      mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
    have hp123 : ‖(ascPochhammer ℂ n).eval a₁‖ * ‖(ascPochhammer ℂ n).eval a₂‖ *
          ‖(ascPochhammer ℂ n).eval a₃‖ ≤
        A ^ 3 * (‖Gamma (a₁ + n)‖ * ‖Gamma (a₂ + n)‖ * ‖Gamma (a₃ + n)‖) := by
      calc _ ≤ ((A * ‖Gamma (a₁ + n)‖) * (A * ‖Gamma (a₂ + n)‖)) * (A * ‖Gamma (a₃ + n)‖) :=
            mul_le_mul hp12 hp3 (norm_nonneg _) (by positivity)
        _ = A ^ 3 * (‖Gamma (a₁ + n)‖ * ‖Gamma (a₂ + n)‖ * ‖Gamma (a₃ + n)‖) := by ring
    calc _ ≤ (A ^ 3 * (‖Gamma (a₁ + n)‖ * ‖Gamma (a₂ + n)‖ * ‖Gamma (a₃ + n)‖)) *
          (‖Gamma (1 + n)‖⁻¹ * ‖Gamma (b₁ + n)‖⁻¹ * ‖Gamma (b₂ + n)‖⁻¹) :=
          mul_le_mul_of_nonneg_right hp123 (by positivity)
      _ = _ := by dsimp only [Q]; rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
  have hlog_ratio : Real.log Q ≤ 6 * C + (-(1 + ε)) * Real.log (n : ℝ) := by
    dsimp only [Q]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) hGa₃.ne', Real.log_mul hGa₁.ne' hGa₂.ne',
      Real.log_mul (by positivity) hGb₂.ne', Real.log_mul hG1.ne' hGb₁.ne']
    have hc1 := abs_le.mp (hC a₁ ha₁ n hn_2R)
    have hc2 := abs_le.mp (hC a₂ ha₂ n hn_2R)
    have hc3 := abs_le.mp (hC a₃ ha₃ n hn_2R)
    have hc4 := abs_le.mp (hC 1 (by rw [norm_one]; exact hR) n hn_2R)
    have hc5 := abs_le.mp (hC b₁ hb₁ n hn_2R)
    have hc6 := abs_le.mp (hC b₂ hb₂ n hn_2R)
    rw [one_re] at hc4
    have hre_diff : a₁.re + a₂.re + a₃.re - 1 - b₁.re - b₂.re ≤ -(1 + ε) := by
      simp only [sub_re, add_re] at hre; linarith
    have hlog_nn := mul_le_mul_of_nonneg_right hre_diff
      (Real.log_nonneg (by linarith : (1 : ℝ) ≤ n))
    linarith
  have hratio_le : Q ≤ Real.exp (6 * C) * (n : ℝ) ^ (-(1 + ε)) := by
    rw [← Real.exp_log hQ_pos, Real.rpow_def_of_pos hn_pos, ← Real.exp_add,
      mul_comm (Real.log (n : ℝ))]
    exact Real.exp_le_exp.mpr hlog_ratio
  calc ‖regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n‖
      ≤ A ^ 3 * (Real.exp (6 * C) * (n : ℝ) ^ (-(1 + ε))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hratio_le (by positivity))
    _ = A ^ 3 * Real.exp (6 * C) * (n : ℝ) ^ (-(1 + ε)) := by ring

/-- **Absolute convergence of the regularized `₃F₂(1)` series**: for complex parameters
`a₁, a₂, a₃, b₁, b₂ : ℂ` with `0 < (b₁ + b₂ - a₁ - a₂ - a₃).re`, the coefficient sequence
`regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂}` is absolutely summable. -/
theorem summable_norm_regularizedHGFunCoeff_three_two {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hre : 0 < (b₁ + b₂ - a₁ - a₂ - a₃).re) :
    Summable (fun n : ℕ ↦ ‖regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂} n‖) := by
  let ε : ℝ := (b₁ + b₂ - a₁ - a₂ - a₃).re
  let R : ℝ := max 1 (max (max ‖a₁‖ ‖a₂‖) (max ‖a₃‖ (max ‖b₁‖ ‖b₂‖)))
  obtain ⟨M, _, N, hbound⟩ := norm_regularizedHGFunCoeff_three_two_bound (R := R)
    (le_max_left _ _) ε
  have hmaj : Summable (fun n : ℕ ↦ M * (n : ℝ) ^ (-(1 + ε))) :=
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).mul_left M
  rw [← summable_nat_add_iff N] at hmaj ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmaj
  exact hbound a₁ a₂ a₃ b₁ b₂
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
    le_rfl (k + N) (Nat.le_add_left N k)

/-- Summability of `regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂}` when
`0 < (b₁ + b₂ - a₁ - a₂ - a₃).re`. -/
theorem summable_regularizedHGFunCoeff_three_two {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hre : 0 < (b₁ + b₂ - a₁ - a₂ - a₃).re) :
    Summable (regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂}) :=
  (summable_norm_regularizedHGFunCoeff_three_two hre).of_norm

/-- **`HasSum` evaluation of `regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1`** on the open half-space
`0 < (b₁ + b₂ - a₁ - a₂ - a₃).re`. -/
theorem hasSum_regularizedHGFun_three_two_one {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hre : 0 < (b₁ + b₂ - a₁ - a₂ - a₃).re) :
    HasSum (regularizedHGFunCoeff {a₁, a₂, a₃} {b₁, b₂})
      (regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1) := by
  rw [regularizedHGFun_three_two_one_eq_tsum]
  exact (summable_regularizedHGFunCoeff_three_two hre).hasSum

/-- **Connection to `Hypergeometric.generalized` at `z = 1`**: away from nonpositive integer poles
of `b₁` and `b₂`, multiplying `regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1` by `Γ(b₁) * Γ(b₂)`
recovers `Hypergeometric.generalized ![a₁, a₂, a₃] ![b₁, b₂] 1`. -/
theorem gamma_mul_regularizedHGFun_three_two_one_eq_generalized {a₁ a₂ a₃ b₁ b₂ : ℂ}
    (hb₁ : ∀ n : ℕ, b₁ + n ≠ 0) (hb₂ : ∀ n : ℕ, b₂ + n ≠ 0) :
    Gamma b₁ * Gamma b₂ * regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1 =
      Hypergeometric.generalized ![a₁, a₂, a₃] ![b₁, b₂] 1 := by
  rw [regularizedHGFun_three_two_one_eq_tsum, Hypergeometric.generalized_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hb : ∀ j : Fin 2, ∀ n : ℕ, (![b₁, b₂] j) + (n : ℂ) ≠ 0 := by
    intro j; fin_cases j <;> simp [hb₁, hb₂]
  have hcoeff := Hypergeometric.gamma_prod_mul_regularizedHGFunCoeff_eq_generalizedCoeff
    ![a₁, a₂, a₃] ![b₁, b₂] 1 k hb
  have hma : Multiset.ofList (List.ofFn ![a₁, a₂, a₃]) = {a₁, a₂, a₃} := by
    simp [List.ofFn_succ, Multiset.insert_eq_cons, ← Multiset.cons_coe]
  have hmb : Multiset.ofList (List.ofFn ![b₁, b₂]) = {b₁, b₂} := by
    simp [List.ofFn_succ, Multiset.insert_eq_cons, ← Multiset.cons_coe]
  rw [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero,
    hma, hmb, one_pow, mul_one] at hcoeff
  exact hcoeff

/-! ### 2. Analyticity in Affine Parameter Families -/

/-- **Holomorphy of `regularizedHGFun {a₁, a₂, a₃} {b₁, b₂} 1` along affine parameter families**:
if `U ⊆ ℂ` is open and the parametric excess has positive real part throughout `U`, then
`w ↦ regularizedHGFun {a₁₀ + α₁ * w, a₂₀ + α₂ * w, a₃₀ + α₃ * w} {b₁₀ + β₁ * w, b₂₀ + β₂ * w} 1`
is complex-analytic on `U`. -/
theorem analyticOnNhd_regularizedHGFun_three_two_one_of_affine
    {a₁₀ a₂₀ a₃₀ b₁₀ b₂₀ α₁ α₂ α₃ β₁ β₂ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ w ∈ U, 0 <
      ((b₁₀ + β₁ * w) + (b₂₀ + β₂ * w) -
        (a₁₀ + α₁ * w) - (a₂₀ + α₂ * w) - (a₃₀ + α₃ * w)).re) :
    AnalyticOnNhd ℂ
      (fun w ↦ regularizedHGFun
        {a₁₀ + α₁ * w, a₂₀ + α₂ * w, a₃₀ + α₃ * w}
        {b₁₀ + β₁ * w, b₂₀ + β₂ * w} 1) U := by
  refine DifferentiableOn.analyticOnNhd ?_ hU
  let F : ℕ → ℂ → ℂ := fun n w ↦
    regularizedHGFunCoeff
      {a₁₀ + α₁ * w, a₂₀ + α₂ * w, a₃₀ + α₃ * w}
      {b₁₀ + β₁ * w, b₂₀ + β₂ * w} n
  have hloc : HasSumLocallyUniformlyOn F (fun w ↦ ∑' n : ℕ, F n w) U := by
    apply hasSumLocallyUniformlyOn_of_forall_compact hU
    intro K hKU hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact HasSumUniformlyOn.of_norm_le_summable (u := fun _ : ℕ ↦ (0 : ℝ)) summable_zero
        fun _ _ hx ↦ hx.elim
    obtain ⟨Rw, hRw⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    let g : ℂ → ℝ := fun w ↦
      ((b₁₀ + β₁ * w) + (b₂₀ + β₂ * w) -
        (a₁₀ + α₁ * w) - (a₂₀ + α₂ * w) - (a₃₀ + α₃ * w)).re
    obtain ⟨w₀, hw₀K, hw₀_min⟩ := hK.exists_isMinOn hKne (by fun_prop : Continuous g).continuousOn
    let ε : ℝ := g w₀
    have hε : 0 < ε := hre w₀ (hKU hw₀K)
    set R₀ : ℝ := max Rw 0
    let R : ℝ := max 1 (max
      (max (‖a₁₀‖ + ‖α₁‖ * R₀) (‖a₂₀‖ + ‖α₂‖ * R₀))
      (max (‖a₃₀‖ + ‖α₃‖ * R₀) (max (‖b₁₀‖ + ‖β₁‖ * R₀) (‖b₂₀‖ + ‖β₂‖ * R₀))))
    obtain ⟨M, _, N, hbound⟩ := norm_regularizedHGFunCoeff_three_two_bound (R := R)
      (le_max_left _ _) ε
    have hmaj : Summable (fun n : ℕ ↦ M * (n : ℝ) ^ (-(1 + ε))) :=
      (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1)).mul_left M
    refine HasSumUniformlyOn.of_norm_le_summable_eventually hmaj ?_
    rw [Filter.eventually_cofinite]
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq] at hn ⊢
    by_contra hNle
    have hle : N ≤ n := not_lt.mp hNle
    apply hn; intro w hw
    have hwn : ‖w‖ ≤ R₀ := by
      have h1 := hRw w hw; rw [id_eq] at h1; exact h1.trans (le_max_left _ _)
    have haff : ∀ z₀ γ : ℂ, ‖z₀ + γ * w‖ ≤ ‖z₀‖ + ‖γ‖ * R₀ := fun z₀ γ ↦
      (norm_add_le _ _).trans (by rw [norm_mul]; gcongr)
    exact hbound _ _ _ _ _
      ((haff a₁₀ α₁).trans ((le_max_left _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _))))
      ((haff a₂₀ α₂).trans ((le_max_right _ _).trans
        ((le_max_left _ _).trans (le_max_right _ _))))
      ((haff a₃₀ α₃).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
      ((haff b₁₀ β₁).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
      ((haff b₂₀ β₂).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))
      (hw₀_min hw) n hle
  have hdiff_F : ∀ n : ℕ, Differentiable ℂ (F n) := fun n ↦ by
    have hfun : F n = fun w ↦
        ((ascPochhammer ℂ n).eval (a₁₀ + α₁ * w) *
          (ascPochhammer ℂ n).eval (a₂₀ + α₂ * w) *
          (ascPochhammer ℂ n).eval (a₃₀ + α₃ * w)) *
          ((n ! : ℂ)⁻¹ * (Gamma (b₁₀ + β₁ * w + n))⁻¹ * (Gamma (b₂₀ + β₂ * w + n))⁻¹) :=
      funext fun w ↦ regularizedHGFunCoeff_three_two_eq _ _ _ _ _ n
    rw [hfun]
    have hp : ∀ z₀ γ : ℂ, Differentiable ℂ (fun w ↦ (ascPochhammer ℂ n).eval (z₀ + γ * w)) :=
      fun z₀ γ ↦ (Polynomial.differentiable (p := ascPochhammer ℂ n)).comp (by fun_prop)
    have hg : ∀ z₀ γ : ℂ, Differentiable ℂ (fun w ↦ (Gamma (z₀ + γ * w + n))⁻¹) :=
      fun z₀ γ ↦ differentiable_one_div_Gamma.comp (by fun_prop)
    exact (((hp a₁₀ α₁).mul (hp a₂₀ α₂)).mul (hp a₃₀ α₃)).mul
      (((differentiable_const _).mul (hg b₁₀ β₁)).mul (hg b₂₀ β₂))
  have htsum_diff : DifferentiableOn ℂ (fun w ↦ ∑' n : ℕ, F n w) U :=
    hloc.tendstoLocallyUniformlyOn_finsetRange.differentiableOn
      (Eventually.of_forall fun _ ↦ DifferentiableOn.fun_sum fun n _ ↦
        (hdiff_F n).differentiableOn) hU
  exact htsum_diff.congr fun _ _ ↦ regularizedHGFun_three_two_one_eq_tsum _ _ _ _ _

/-! ### 3. Real Beta-Integral Kernel and Kummer–Thomae First Transformation -/

private lemma ofReal_ascPochhammer_eval (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]; push_cast; rw [ih]

private lemma ascPochhammer_eval_nonneg_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp
  | succ _ ih => rw [ascPochhammer_succ_eval]; positivity

private lemma beta_integral_ordinaryHypergeometric_eq_regularizedHGFun
    {a b c s e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (he : 0 < e)
    (hse : 0 < s + e - a - b) :
    (((Real.Gamma c * Real.Gamma s * Real.Gamma e)⁻¹ *
      ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (c - 1) * (1 - t) ^ (s - 1) * ordinaryHypergeometric a b e t : ℝ) : ℂ) =
      regularizedHGFun {(a : ℂ), (b : ℂ), (c : ℂ)} {((c + s : ℝ) : ℂ), (e : ℂ)} 1 := by
  let coeffC : ℕ → ℂ := fun n ↦
    regularizedHGFunCoeff {(a : ℂ), (b : ℂ), (c : ℂ)} {((c + s : ℝ) : ℂ), (e : ℂ)} n
  let u : ℕ → ℝ := fun n ↦ ordinaryHypergeometricCoefficient a b e n
  let F : ℕ → ℝ → ℝ := fun n t ↦ u n * (t ^ (c + (n : ℝ) - 1) * (1 - t) ^ (s - 1))
  have hGc : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hGs : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hGe : Real.Gamma e ≠ 0 := (Real.Gamma_pos_of_pos he).ne'
  have hpoch_e_pos : ∀ n : ℕ, 0 < (ascPochhammer ℝ n).eval e := by
    intro n; induction n with
    | zero => simp
    | succ _ ih => rw [ascPochhammer_succ_eval]; positivity
  have hu_nn : ∀ n : ℕ, 0 ≤ u n := fun n ↦ by
    dsimp only [u, ordinaryHypergeometricCoefficient]
    have ha_nn := ascPochhammer_eval_nonneg_of_nonneg n ha.le
    have hb_nn := ascPochhammer_eval_nonneg_of_nonneg n hb.le
    have he_pos := hpoch_e_pos n
    positivity
  have hterm_eq : ∀ n : ℕ,
      (((Real.Gamma c * Real.Gamma s * Real.Gamma e)⁻¹ *
        (u n * ProbabilityTheory.beta (c + n) s) : ℝ) : ℂ) = coeffC n := by
    intro n
    have hcsn_pos : 0 < c + s + (n : ℝ) := by positivity
    have hen_pos : 0 < e + (n : ℝ) := by positivity
    have hGcsn : Real.Gamma (c + s + n) ≠ 0 := (Real.Gamma_pos_of_pos hcsn_pos).ne'
    have hGen : Real.Gamma (e + n) ≠ 0 := (Real.Gamma_pos_of_pos hen_pos).ne'
    have hpoch_e : (ascPochhammer ℝ n).eval e ≠ 0 := (hpoch_e_pos n).ne'
    have hGcn_eq : Real.Gamma (c + n) = (ascPochhammer ℝ n).eval c * Real.Gamma c :=
      (div_eq_iff hGc).mp
        (Real.Gamma_add_nat_div_Gamma_eq c fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hGen_eq : Real.Gamma (e + n) = (ascPochhammer ℝ n).eval e * Real.Gamma e :=
      (div_eq_iff hGe).mp
        (Real.Gamma_add_nat_div_Gamma_eq e fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hreal_id : (Real.Gamma c * Real.Gamma s * Real.Gamma e)⁻¹ *
        (u n * ProbabilityTheory.beta (c + n) s) =
        ((ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          (ascPochhammer ℝ n).eval c) *
          ((n ! : ℝ)⁻¹ * (Real.Gamma (c + s + n))⁻¹ * (Real.Gamma (e + n))⁻¹) := by
      dsimp only [u, ProbabilityTheory.beta, ordinaryHypergeometricCoefficient]
      rw [show c + (n : ℝ) + s = c + s + n by ring, hGcn_eq, hGen_eq]
      field_simp [hGc, hGs, hGe, hGcsn, hGen, hpoch_e, hn_ne]
    rw [hreal_id]
    dsimp only [coeffC]
    rw [regularizedHGFunCoeff_three_two_eq]
    have hG1 : ((Real.Gamma (c + s + (n : ℝ)) : ℝ) : ℂ) = Gamma (((c + s : ℝ) : ℂ) + n) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    have hG2 : ((Real.Gamma (e + (n : ℝ)) : ℝ) : ℂ) = Gamma ((e : ℂ) + n) := by
      rw [← Complex.Gamma_ofReal]; push_cast; rfl
    simp only [ofReal_mul, ofReal_inv, ofReal_natCast, ofReal_ascPochhammer_eval, hG1, hG2]
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun n ↦
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by positivity, hs⟩).const_mul (u n)
  have hF_int_eval : ∀ n : ℕ,
      (∫ t in Set.Ioo (0 : ℝ) 1, F n t) = u n * ProbabilityTheory.beta (c + n) s := fun n ↦ by
    dsimp only [F]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hs]
  have hF_norm_eval : ∀ n : ℕ,
      (∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) = u n * ProbabilityTheory.beta (c + n) s := fun n ↦ by
    rw [← hF_int_eval n]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hF_nn : 0 ≤ F n t := by dsimp only [F]; exact mul_nonneg (hu_nn n) (by positivity)
    exact Real.norm_of_nonneg hF_nn
  have hre_excess : 0 < (((c + s : ℝ) : ℂ) + (e : ℂ) - (a : ℂ) - (b : ℂ) - (c : ℂ)).re := by
    simp only [sub_re, add_re, ofReal_re]; linarith
  have hsum_coeffC := summable_norm_regularizedHGFunCoeff_three_two hre_excess
  have hGprod_pos : 0 < Real.Gamma c * Real.Gamma s * Real.Gamma e :=
    mul_pos (mul_pos (Real.Gamma_pos_of_pos hc) (Real.Gamma_pos_of_pos hs))
      (Real.Gamma_pos_of_pos he)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖F n t‖) := by
    refine (hsum_coeffC.mul_left (Real.Gamma c * Real.Gamma s * Real.Gamma e)).congr fun n ↦ ?_
    have hn_norm := congrArg Norm.norm (hterm_eq n)
    have hbeta_nn : 0 ≤ ProbabilityTheory.beta (c + (n : ℝ)) s := by
      rw [← TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) hs,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_nonneg measurableSet_Ioo fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)
    rw [Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (inv_nonneg.mpr hGprod_pos.le) (mul_nonneg (hu_nn n) hbeta_nn))] at hn_norm
    rw [hF_norm_eval n, ← hn_norm]
    field_simp [hGprod_pos.ne']
  have hswap := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (∑' n : ℕ, F n t) =
        t ^ (c - 1) * (1 - t) ^ (s - 1) * ordinaryHypergeometric a b e t := by
    intro t ht
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have hs_hg := (hasSum_ordinaryHypergeometric a b e
      (by simpa [Real.norm_eq_abs] using ht_abs)).mul_left (t ^ (c - 1) * (1 - t) ^ (s - 1))
    refine (hs_hg.congr_fun fun n ↦ ?_).tsum_eq
    dsimp only [F, u]
    have ht_pow : t ^ (c - 1) * t ^ n = t ^ (c + (n : ℝ) - 1) := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_add ht.1]; congr 1; ring
    calc ordinaryHypergeometricCoefficient a b e n * (t ^ (c + (n : ℝ) - 1) * (1 - t) ^ (s - 1))
        = ordinaryHypergeometricCoefficient a b e n *
            ((t ^ (c - 1) * t ^ n) * (1 - t) ^ (s - 1)) := by rw [ht_pow]
      _ = t ^ (c - 1) * (1 - t) ^ (s - 1) *
            (ordinaryHypergeometricCoefficient a b e n * t ^ n) := by ring
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (c - 1) * (1 - t) ^ (s - 1) * ordinaryHypergeometric a b e t :=
    setIntegral_congr_fun measurableSet_Ioo hpt
  rw [hint_eq] at hswap
  have hswap_scaled := (hswap.mul_left (Real.Gamma c * Real.Gamma s * Real.Gamma e)⁻¹).congr_fun
    fun n ↦ by rw [hF_int_eval n]
  have hcpx : HasSum coeffC
      (((Real.Gamma c * Real.Gamma s * Real.Gamma e)⁻¹ *
        ∫ t in Set.Ioo (0 : ℝ) 1,
          t ^ (c - 1) * (1 - t) ^ (s - 1) * ordinaryHypergeometric a b e t : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasSum hswap_scaled).congr_fun fun n ↦ by
      rw [ofRealCLM_apply]; exact (hterm_eq n).symm
  exact hcpx.unique (hasSum_regularizedHGFun_three_two_one hre_excess)

private def ktLhs (a b c d e : ℂ) : ℂ :=
  regularizedHGFun {a, b, c} {d, e} 1

private def ktRhs (a b c d e : ℂ) : ℂ :=
  Gamma (d + e - a - b - c) / Gamma (d - c) *
    regularizedHGFun {e - a, e - b, c} {d + e - a - b, e} 1

private lemma kummer_thomae_real_box {a b c d e : ℝ}
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hc : 0 < c) (hdc : c < d) (he1 : 1 < e) (hs_pos : 0 < d + e - a - b - c) :
    ktLhs a b c d e = ktRhs a b c d e := by
  dsimp only [ktLhs, ktRhs]
  set s : ℝ := d - c
  set s' : ℝ := d + e - a - b - c
  have hs : 0 < s := sub_pos.mpr hdc
  have he : 0 < e := zero_lt_one.trans he1
  have hea : 0 < e - a := by linarith
  have heb : 0 < e - b := by linarith
  have hlhs := beta_integral_ordinaryHypergeometric_eq_regularizedHGFun ha0 hb0 hc hs he
    (by dsimp only [s]; linarith)
  have hrhs := beta_integral_ordinaryHypergeometric_eq_regularizedHGFun hea heb hc hs_pos he
    (by dsimp only [s']; linarith)
  rw [show c + s = d by dsimp only [s]; ring] at hlhs
  rw [show c + s' = d + e - a - b by dsimp only [s']; ring] at hrhs
  have hint_eq : (∫ t in Set.Ioo (0 : ℝ) 1,
      t ^ (c - 1) * (1 - t) ^ (s - 1) * ordinaryHypergeometric a b e t) =
      ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (c - 1) * (1 - t) ^ (s' - 1) * ordinaryHypergeometric (e - a) (e - b) e t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_abs : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have he_ne : ∀ n : ℕ, e + (n : ℝ) ≠ 0 := fun n ↦ by positivity
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    rw [Real.ordinaryHypergeometric_euler_transform a b he_ne ht_abs,
      ← mul_assoc, mul_assoc (t ^ (c - 1)), ← Real.rpow_add h1t,
      show s - 1 + (e - a - b) = s' - 1 by dsimp only [s, s']; ring]
  have hGs'_ne : Real.Gamma s' ≠ 0 := (Real.Gamma_pos_of_pos hs_pos).ne'
  have hGc_ne : Real.Gamma c ≠ 0 := (Real.Gamma_pos_of_pos hc).ne'
  have hGe_ne : Real.Gamma e ≠ 0 := (Real.Gamma_pos_of_pos he).ne'
  have hGs_real_ne : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have hcast1 : ((e - a : ℝ) : ℂ) = (e : ℂ) - a := by push_cast; rfl
  have hcast2 : ((e - b : ℝ) : ℂ) = (e : ℂ) - b := by push_cast; rfl
  have hcast3 : ((d + e - a - b : ℝ) : ℂ) = (d : ℂ) + e - a - b := by push_cast; rfl
  rw [hcast1, hcast2, hcast3] at hrhs
  rw [← hlhs, ← hrhs, hint_eq]
  have hG_s' : Gamma ((d : ℂ) + e - a - b - c) = (Real.Gamma s' : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; dsimp only [s']; push_cast; rfl
  have hG_s : Gamma ((d : ℂ) - c) = (Real.Gamma s : ℂ) := by
    rw [← Complex.Gamma_ofReal]; congr 1; dsimp only [s]; push_cast; rfl
  rw [hG_s', hG_s]
  push_cast
  field_simp [hGc_ne, hGe_ne, hGs_real_ne, hGs'_ne]

private lemma eq_of_analyticOnNhd_real_Ioo {f g : ℂ → ℂ} {U : Set ℂ} {u v : ℝ} {z : ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (hU : IsPreconnected U) (hz : z ∈ U) (huv : u < v)
    (hmid : (((u + v) / 2 : ℝ) : ℂ) ∈ U)
    (heq : ∀ x ∈ Set.Ioo u v, f (x : ℂ) = g (x : ℂ)) :
    f z = g z := by
  set x₀ : ℝ := (u + v) / 2
  have hfreq : ∃ᶠ w in 𝓝[≠] (x₀ : ℂ), f w = g w := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [mem_nhdsWithin] at hV
    obtain ⟨W, hW_open, hx₀W, hWV⟩ := hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open (x₀ : ℂ) hx₀W
    set η : ℝ := min (δ / 2) ((v - u) / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by linarith)
    refine ⟨((x₀ + η : ℝ) : ℂ), hWV ⟨hball ?_, ?_⟩, heq (x₀ + η) ⟨?_, ?_⟩⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((x₀ + η : ℝ) : ℂ) - x₀ = (η : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · rw [Set.mem_compl_singleton_iff]
      exact ofReal_injective.ne (by linarith)
    · dsimp only [x₀]; linarith [min_le_right (δ / 2) ((v - u) / 4)]
    · dsimp only [x₀]; linarith [min_le_right (δ / 2) ((v - u) / 4)]
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU hmid hfreq hz

private lemma analyticOnNhd_gamma_of_affine {s₀ σ : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hre : ∀ w ∈ U, 0 < (s₀ + σ * w).re) :
    AnalyticOnNhd ℂ (fun w ↦ Gamma (s₀ + σ * w)) U := by
  refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hU
  have hnp : ∀ m : ℕ, s₀ + σ * w ≠ -(m : ℂ) := fun m hm ↦ by
    have := congrArg Complex.re hm; rw [neg_re, natCast_re] at this
    linarith [hre w hw, Nat.cast_nonneg (α := ℝ) m]
  exact ((differentiableAt_Gamma _ hnp).comp w (by fun_prop)).differentiableWithinAt

private lemma analyticOnNhd_inv_gamma_of_affine (s₀ σ : ℂ) {U : Set ℂ} (hU : IsOpen U) :
    AnalyticOnNhd ℂ (fun w ↦ (Gamma (s₀ + σ * w))⁻¹) U :=
  DifferentiableOn.analyticOnNhd
    ((differentiable_one_div_Gamma.comp (by fun_prop)).differentiableOn) hU

private lemma analyticOnNhd_ktLhs_of_affine
    {a₀ b₀ c₀ d₀ e₀ α β γ δ ε : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hs : ∀ w ∈ U, 0 < ((d₀ + δ * w) + (e₀ + ε * w) -
      (a₀ + α * w) - (b₀ + β * w) - (c₀ + γ * w)).re) :
    AnalyticOnNhd ℂ
      (fun w ↦ ktLhs (a₀ + α * w) (b₀ + β * w) (c₀ + γ * w) (d₀ + δ * w) (e₀ + ε * w)) U :=
  analyticOnNhd_regularizedHGFun_three_two_one_of_affine hU hs

private lemma analyticOnNhd_ktRhs_of_affine
    {a₀ b₀ c₀ d₀ e₀ α β γ δ ε : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hs : ∀ w ∈ U, 0 < ((d₀ + δ * w) + (e₀ + ε * w) -
      (a₀ + α * w) - (b₀ + β * w) - (c₀ + γ * w)).re)
    (hdc : ∀ w ∈ U, 0 < ((d₀ + δ * w) - (c₀ + γ * w)).re) :
    AnalyticOnNhd ℂ
      (fun w ↦ ktRhs (a₀ + α * w) (b₀ + β * w) (c₀ + γ * w) (d₀ + δ * w) (e₀ + ε * w)) U := by
  have hG1 : AnalyticOnNhd ℂ (fun w ↦ Gamma (((d₀ + e₀ - a₀ - b₀ - c₀) +
      (δ + ε - α - β - γ) * w))) U :=
    analyticOnNhd_gamma_of_affine hU fun w hw ↦ by
      simpa only [show (d₀ + e₀ - a₀ - b₀ - c₀) + (δ + ε - α - β - γ) * w =
        (d₀ + δ * w) + (e₀ + ε * w) - (a₀ + α * w) - (b₀ + β * w) - (c₀ + γ * w) by ring]
        using hs w hw
  have hG2 : AnalyticOnNhd ℂ (fun w ↦ (Gamma ((d₀ - c₀) + (δ - γ) * w))⁻¹) U :=
    analyticOnNhd_inv_gamma_of_affine _ _ hU
  have hF : AnalyticOnNhd ℂ (fun w ↦ regularizedHGFun
      {(e₀ - a₀) + (ε - α) * w, (e₀ - b₀) + (ε - β) * w, c₀ + γ * w}
      {(d₀ + e₀ - a₀ - b₀) + (δ + ε - α - β) * w, e₀ + ε * w} 1) U :=
    analyticOnNhd_regularizedHGFun_three_two_one_of_affine hU fun w hw ↦ by
      simpa only [show ((d₀ + e₀ - a₀ - b₀) + (δ + ε - α - β) * w) + (e₀ + ε * w) -
        ((e₀ - a₀) + (ε - α) * w) - ((e₀ - b₀) + (ε - β) * w) - (c₀ + γ * w) =
        (d₀ + δ * w) - (c₀ + γ * w) by ring] using hdc w hw
  refine ((hG1.mul hG2).mul hF).congr hU fun w _ ↦ ?_
  dsimp only [ktRhs]
  rw [div_eq_mul_inv,
    show (d₀ + e₀ - a₀ - b₀ - c₀) + (δ + ε - α - β - γ) * w =
      (d₀ + δ * w) + (e₀ + ε * w) - (a₀ + α * w) - (b₀ + β * w) - (c₀ + γ * w) by ring,
    show (d₀ - c₀) + (δ - γ) * w = (d₀ + δ * w) - (c₀ + γ * w) by ring,
    show (e₀ - a₀) + (ε - α) * w = (e₀ + ε * w) - (a₀ + α * w) by ring,
    show (e₀ - b₀) + (ε - β) * w = (e₀ + ε * w) - (b₀ + β * w) by ring,
    show (d₀ + e₀ - a₀ - b₀) + (δ + ε - α - β) * w =
      (d₀ + δ * w) + (e₀ + ε * w) - (a₀ + α * w) - (b₀ + β * w) by ring]

private lemma kt_step1 {a : ℂ} {b c d e : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) (hc0 : 0 < c) (hc1 : c < 1) (hd2 : 2 < d) (he2 : 2 < e)
    (hs : 0 < ((d : ℂ) + e - a - b - c).re) :
    ktLhs a b c d e = ktRhs a b c d e := by
  set M : ℝ := d + e - b - c
  have ha_lt : a.re < M := by
    simp only [sub_re, add_re, ofReal_re] at hs; dsimp only [M]; linarith
  have hs_U : ∀ w ∈ {w : ℂ | w.re < M},
      0 < (((d : ℂ) + 0 * w) + ((e : ℂ) + 0 * w) - (0 + 1 * w) -
        ((b : ℂ) + 0 * w) - ((c : ℂ) + 0 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, add_re, ofReal_re]
    dsimp only [M] at hw; linarith
  have hdc_U : ∀ w ∈ {w : ℂ | w.re < M}, 0 < (((d : ℂ) + 0 * w) - ((c : ℂ) + 0 * w)).re := by
    intro _ _; simp only [zero_mul, add_zero, sub_re, ofReal_re]; linarith
  have hf := analyticOnNhd_ktLhs_of_affine (isOpen_re_lt M) hs_U
  have hg := analyticOnNhd_ktRhs_of_affine (isOpen_re_lt M) hs_U hdc_U
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_real_Ioo hf hg (convex_halfSpace_re_lt M).isPreconnected ha_lt zero_lt_one
      (by simp only [Set.mem_ofPred_eq, ofReal_re]; dsimp only [M]; linarith)
      (fun x hx ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          kummer_thomae_real_box hx.1 hx.2 hb0 hb1 hc0 (by linarith) (by linarith)
            (by linarith [hx.2]))

private lemma kt_step2 {a b : ℂ} {c d e : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hd2 : 2 < d) (he : max 2 (a.re + 2) < e)
    (hs : 0 < ((d : ℂ) + e - a - b - c).re) :
    ktLhs a b c d e = ktRhs a b c d e := by
  set M : ℝ := d + e - a.re - c
  have he2 : 2 < e := (le_max_left _ _).trans_lt he
  have hea : a.re + 2 < e := (le_max_right _ _).trans_lt he
  have hb_lt : b.re < M := by
    simp only [sub_re, add_re, ofReal_re] at hs; dsimp only [M]; linarith
  have hs_U : ∀ w ∈ {w : ℂ | w.re < M},
      0 < (((d : ℂ) + 0 * w) + ((e : ℂ) + 0 * w) - (a + 0 * w) -
        (0 + 1 * w) - ((c : ℂ) + 0 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, add_re, ofReal_re]
    dsimp only [M] at hw; linarith
  have hdc_U : ∀ w ∈ {w : ℂ | w.re < M}, 0 < (((d : ℂ) + 0 * w) - ((c : ℂ) + 0 * w)).re := by
    intro _ _; simp only [zero_mul, add_zero, sub_re, ofReal_re]; linarith
  have hf := analyticOnNhd_ktLhs_of_affine (isOpen_re_lt M) hs_U
  have hg := analyticOnNhd_ktRhs_of_affine (isOpen_re_lt M) hs_U hdc_U
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_real_Ioo hf hg (convex_halfSpace_re_lt M).isPreconnected hb_lt zero_lt_one
      (by simp only [Set.mem_ofPred_eq, ofReal_re]; dsimp only [M]; linarith)
      (fun x hx ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          kt_step1 hx.1 hx.2 hc0 hc1 hd2 he2
            (by simp only [sub_re, add_re, ofReal_re]; linarith [hx.2]))

private lemma kt_step3 {a b e : ℂ} {c d : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hd2 : 2 < d)
    (hs : 0 < ((d : ℂ) + e - a - b - c).re) :
    ktLhs a b c d e = ktRhs a b c d e := by
  set M : ℝ := a.re + b.re + c - d
  have he_gt : M < e.re := by
    simp only [sub_re, add_re, ofReal_re] at hs; dsimp only [M]; linarith
  set u : ℝ := max (max 2 (a.re + 2)) (M + 1)
  have hs_U : ∀ w ∈ {w : ℂ | M < w.re},
      0 < (((d : ℂ) + 0 * w) + (0 + 1 * w) - (a + 0 * w) -
        (b + 0 * w) - ((c : ℂ) + 0 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, add_re, ofReal_re]
    dsimp only [M] at hw; linarith
  have hdc_U : ∀ w ∈ {w : ℂ | M < w.re}, 0 < (((d : ℂ) + 0 * w) - ((c : ℂ) + 0 * w)).re := by
    intro _ _; simp only [zero_mul, add_zero, sub_re, ofReal_re]; linarith
  have hf := analyticOnNhd_ktLhs_of_affine (isOpen_re_gt M) hs_U
  have hg := analyticOnNhd_ktRhs_of_affine (isOpen_re_gt M) hs_U hdc_U
  have hu_gt : M + 1 ≤ u := le_max_right _ _
  have hu_base : max 2 (a.re + 2) ≤ u := le_max_left _ _
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_real_Ioo hf hg (convex_halfSpace_re_gt M).isPreconnected he_gt
      (by linarith : u < u + 1)
      (by simp only [Set.mem_ofPred_eq, ofReal_re]; linarith)
      (fun x hx ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          kt_step2 hc0 hc1 hd2 (hu_base.trans_lt hx.1)
            (by simp only [sub_re, add_re, ofReal_re]; dsimp only [M] at hu_gt; linarith [hx.1]))

private lemma kt_step4 {a b c e : ℂ} {d : ℝ}
    (hd : max 2 (2 - (e - a - b).re) < d)
    (hs : 0 < ((d : ℂ) + e - a - b - c).re) (hdc : 0 < ((d : ℂ) - c).re) :
    ktLhs a b c d e = ktRhs a b c d e := by
  set M : ℝ := min d (d + (e - a - b).re)
  have hd2 : 2 < d := (le_max_left _ _).trans_lt hd
  have hde : 2 < d + (e - a - b).re := by
    linarith [(le_max_right 2 (2 - (e - a - b).re)).trans_lt hd]
  have hM2 : 2 < M := lt_min hd2 hde
  have hc_lt : c.re < M := lt_min
    (by simp only [sub_re, ofReal_re] at hdc; linarith)
    (by simp only [sub_re, add_re, ofReal_re] at hs ⊢; linarith)
  have hs_U : ∀ w ∈ {w : ℂ | w.re < M},
      0 < (((d : ℂ) + 0 * w) + (e + 0 * w) - (a + 0 * w) -
        (b + 0 * w) - (0 + 1 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    have hw' : w.re < d + (e - a - b).re := hw.trans_le (min_le_right _ _)
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, add_re, ofReal_re] at hw' ⊢
    linarith
  have hdc_U : ∀ w ∈ {w : ℂ | w.re < M}, 0 < (((d : ℂ) + 0 * w) - (0 + 1 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    have hw' : w.re < d := hw.trans_le (min_le_left _ _)
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, ofReal_re]; linarith
  have hf := analyticOnNhd_ktLhs_of_affine (isOpen_re_lt M) hs_U
  have hg := analyticOnNhd_ktRhs_of_affine (isOpen_re_lt M) hs_U hdc_U
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_real_Ioo hf hg (convex_halfSpace_re_lt M).isPreconnected hc_lt zero_lt_one
      (by simp only [Set.mem_ofPred_eq, ofReal_re]; linarith)
      (fun x hx ↦ by
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          kt_step3 hx.1 hx.2 hd2
            (by simp only [sub_re, add_re, ofReal_re] at hde ⊢; linarith [hx.2]))

/-- **Kummer–Thomae first transformation for `regularizedHGFun` (`₃F̃₂`) at `z = 1`**:
for complex parameters `a, b, c, d, e : ℂ` with `0 < (d + e - a - b - c).re` and `0 < (d - c).re`,
`regularizedHGFun {a, b, c} {d, e} 1 =`
`Γ(d + e - a - b - c) / Γ(d - c) * regularizedHGFun {e - a, e - b, c} {d + e - a - b, e} 1`. -/
theorem regularizedHGFun_three_two_one_kummer_thomae {a b c d e : ℂ}
    (hs : 0 < (d + e - a - b - c).re) (hdc : 0 < (d - c).re) :
    regularizedHGFun {a, b, c} {d, e} 1 =
      Gamma (d + e - a - b - c) / Gamma (d - c) *
        regularizedHGFun {e - a, e - b, c} {d + e - a - b, e} 1 := by
  change ktLhs a b c d e = ktRhs a b c d e
  set M : ℝ := max c.re (a + b + c - e).re
  have hd_gt : M < d.re := max_lt
    (by simp only [sub_re] at hdc; linarith)
    (by simp only [sub_re, add_re] at hs ⊢; linarith)
  set u : ℝ := max (max 2 (2 - (e - a - b).re)) (M + 1)
  have hs_U : ∀ w ∈ {w : ℂ | M < w.re},
      0 < ((0 + 1 * w) + (e + 0 * w) - (a + 0 * w) - (b + 0 * w) - (c + 0 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    have hw' : (a + b + c - e).re < w.re := (le_max_right _ _).trans_lt hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, add_re] at hw' ⊢; linarith
  have hdc_U : ∀ w ∈ {w : ℂ | M < w.re}, 0 < ((0 + 1 * w) - (c + 0 * w)).re := by
    intro w hw; simp only [Set.mem_ofPred_eq] at hw
    have hw' : c.re < w.re := (le_max_left _ _).trans_lt hw
    simp only [zero_mul, add_zero, zero_add, one_mul, sub_re]; linarith
  have hf := analyticOnNhd_ktLhs_of_affine (isOpen_re_gt M) hs_U
  have hg := analyticOnNhd_ktRhs_of_affine (isOpen_re_gt M) hs_U hdc_U
  have hu_gt : M + 1 ≤ u := le_max_right _ _
  have hu_base : max 2 (2 - (e - a - b).re) ≤ u := le_max_left _ _
  simpa only [zero_mul, add_zero, zero_add, one_mul] using
    eq_of_analyticOnNhd_real_Ioo hf hg (convex_halfSpace_re_gt M).isPreconnected hd_gt
      (by linarith : u < u + 1)
      (by simp only [Set.mem_ofPred_eq, ofReal_re]; linarith)
      (fun x hx ↦ by
        have hxM : M < x := by linarith [hx.1]
        have hx1 : (a + b + c - e).re < x := (le_max_right _ _).trans_lt hxM
        have hx2 : c.re < x := (le_max_left _ _).trans_lt hxM
        simpa only [zero_mul, add_zero, zero_add, one_mul] using
          kt_step4 (hu_base.trans_lt hx.1)
            (by simp only [sub_re, add_re, ofReal_re] at hx1 ⊢; linarith)
            (by simp only [sub_re, ofReal_re]; linarith))

/-! ### 4. Thomae's Second Transformation -/

private lemma multiset_triple_swap_12 (x y z : ℂ) :
    ({x, y, z} : Multiset ℂ) = {y, x, z} := by
  simp only [Multiset.insert_eq_cons]; exact Multiset.cons_swap x y {z}

private lemma multiset_triple_swap_13 (x y z : ℂ) :
    ({x, y, z} : Multiset ℂ) = {z, y, x} := by
  simp only [Multiset.insert_eq_cons]
  calc x ::ₘ y ::ₘ {z}
      = y ::ₘ x ::ₘ {z} := Multiset.cons_swap x y {z}
    _ = y ::ₘ z ::ₘ {x} := congrArg (y ::ₘ ·) (Multiset.pair_comm x z)
    _ = z ::ₘ y ::ₘ {x} := Multiset.cons_swap y z {x}

private lemma multiset_triple_cycle_left (x y z : ℂ) :
    ({x, y, z} : Multiset ℂ) = {y, z, x} := by
  rw [multiset_triple_swap_13, multiset_triple_swap_12]

private lemma multiset_triple_cycle_right (x y z : ℂ) :
    ({x, y, z} : Multiset ℂ) = {z, x, y} :=
  (multiset_triple_cycle_left z x y).symm

/-- **Thomae's second transformation for `regularizedHGFun` (`₃F̃₂`) at `z = 1`**:
for complex parameters `a, b, c, d, e : ℂ` with `0 < (d + e - a - b - c).re` and `0 < a.re`,
`regularizedHGFun {a, b, c} {d, e} 1` equals `Γ(d + e - a - b - c) / Γ(a)` times
`regularizedHGFun {d - a, e - a, d + e - a - b - c} {d + e - a - b, d + e - a - c} 1`. -/
theorem regularizedHGFun_three_two_one_thomae {a b c d e : ℂ}
    (hs : 0 < (d + e - a - b - c).re) (ha : 0 < a.re) :
    regularizedHGFun {a, b, c} {d, e} 1 =
      Gamma (d + e - a - b - c) / Gamma a *
        regularizedHGFun {d - a, e - a, d + e - a - b - c}
          {d + e - a - b, d + e - a - c} 1 := by
  set M : ℝ := a.re + b.re + c.re - e.re
  have hd_gt : M < d.re := by simp only [sub_re, add_re] at hs; dsimp only [M]; linarith
  let f : ℂ → ℂ := fun w ↦ regularizedHGFun {a, b, c} {w, e} 1
  let g : ℂ → ℂ := fun w ↦
    Gamma (w + e - a - b - c) / Gamma a *
      regularizedHGFun {w - a, e - a, w + e - a - b - c}
        {w + e - a - b, w + e - a - c} 1
  have hU_open : IsOpen {w : ℂ | M < w.re} := isOpen_re_gt M
  have hf_an : AnalyticOnNhd ℂ f {w : ℂ | M < w.re} := by
    simpa only [zero_mul, add_zero, zero_add, one_mul] using
      analyticOnNhd_regularizedHGFun_three_two_one_of_affine
        (a₁₀ := a) (a₂₀ := b) (a₃₀ := c) (b₁₀ := 0) (b₂₀ := e)
        (α₁ := 0) (α₂ := 0) (α₃ := 0) (β₁ := 1) (β₂ := 0) hU_open
        (fun w hw ↦ by
          simp only [Set.mem_ofPred_eq] at hw
          simp only [zero_mul, add_zero, zero_add, one_mul, sub_re, add_re]
          dsimp only [M] at hw; linarith)
  have hg_an : AnalyticOnNhd ℂ g {w : ℂ | M < w.re} := by
    have hG : AnalyticOnNhd ℂ (fun w ↦ Gamma ((e - a - b - c) + 1 * w)) {w : ℂ | M < w.re} :=
      analyticOnNhd_gamma_of_affine hU_open fun w hw ↦ by
        simp only [Set.mem_ofPred_eq] at hw
        simp only [one_mul, sub_re, add_re]; dsimp only [M] at hw; linarith
    have hF : AnalyticOnNhd ℂ (fun w ↦ regularizedHGFun
        {-a + 1 * w, e - a + 0 * w, (e - a - b - c) + 1 * w}
        {(e - a - b) + 1 * w, (e - a - c) + 1 * w} 1) {w : ℂ | M < w.re} :=
      analyticOnNhd_regularizedHGFun_three_two_one_of_affine hU_open fun w _ ↦ by
        have hid : ((e - a - b) + 1 * w) + ((e - a - c) + 1 * w) -
            (-a + 1 * w) - (e - a + 0 * w) - ((e - a - b - c) + 1 * w) = a := by ring
        rwa [hid]
    refine ((hG.mul (analyticOnNhd_const (v := (Gamma a)⁻¹))).mul hF).congr hU_open fun w _ ↦ ?_
    dsimp only [g]
    rw [div_eq_mul_inv,
      show (e - a - b - c) + 1 * w = w + e - a - b - c by ring,
      show -a + 1 * w = w - a by ring,
      show e - a + 0 * w = e - a by ring,
      show (e - a - b) + 1 * w = w + e - a - b by ring,
      show (e - a - c) + 1 * w = w + e - a - c by ring]
  set M₂ : ℝ := max M c.re
  set w₀ : ℂ := ((M₂ + 1 : ℝ) : ℂ)
  have hw₀_U : w₀ ∈ {w : ℂ | M < w.re} := by
    simp only [Set.mem_ofPred_eq, w₀, ofReal_re]; linarith [le_max_left M c.re]
  have hw₀_M₂ : w₀ ∈ {w : ℂ | M₂ < w.re} := by
    simp only [Set.mem_ofPred_eq, w₀, ofReal_re]; linarith
  have heq_V : ∀ w : ℂ, M₂ < w.re → f w = g w := by
    intro w hw
    have hws : 0 < (w + e - a - b - c).re := by
      have hw1 : M < w.re := (le_max_left _ _).trans_lt hw
      simp only [sub_re, add_re]; dsimp only [M] at hw1; linarith
    have hwdc : 0 < (w - c).re := by
      have hw2 : c.re < w.re := (le_max_right _ _).trans_lt hw
      simp only [sub_re]; linarith
    have hkt1 := regularizedHGFun_three_two_one_kummer_thomae
      (a := a) (b := b) (c := c) (d := w) (e := e) hws hwdc
    have hmu1 : ({e - a, e - b, c} : Multiset ℂ) = {c, e - b, e - a} :=
      multiset_triple_swap_13 (e - a) (e - b) c
    have hml1 : ({w + e - a - b, e} : Multiset ℂ) = {e, w + e - a - b} :=
      Multiset.pair_comm (w + e - a - b) e
    have hkt2 := regularizedHGFun_three_two_one_kummer_thomae
      (a := c) (b := e - b) (c := e - a) (d := e) (e := w + e - a - b)
      (by simpa only [show e + (w + e - a - b) - c - (e - b) - (e - a) = w - c by ring]
        using hwdc)
      (by simpa only [show e - (e - a) = a by ring] using ha)
    have hmu2 : ({w + e - a - b - c, w + e - a - b - (e - b), e - a} : Multiset ℂ) =
        {w - a, e - a, w + e - a - b - c} := by
      rw [show w + e - a - b - (e - b) = w - a by ring]
      exact multiset_triple_cycle_left (w + e - a - b - c) (w - a) (e - a)
    have hml2 : ({e + (w + e - a - b) - c - (e - b), w + e - a - b} : Multiset ℂ) =
        {w + e - a - b, w + e - a - c} := by
      rw [show e + (w + e - a - b) - c - (e - b) = w + e - a - c by ring]
      exact Multiset.pair_comm (w + e - a - c) (w + e - a - b)
    have hGwc : Gamma (w - c) ≠ 0 := Gamma_ne_zero_of_re_pos hwdc
    have hGa : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha
    dsimp only [f, g]
    rw [hkt1, hmu1, hml1, hkt2,
      show e + (w + e - a - b) - c - (e - b) - (e - a) = w - c by ring,
      show e - (e - a) = a by ring, hmu2, hml2]
    field_simp [hGwc, hGa]
  have hfreq : ∃ᶠ w in 𝓝[≠] w₀, f w = g w :=
    (Filter.Eventually.mono
      (nhdsWithin_le_nhds ((isOpen_re_gt M₂).mem_nhds hw₀_M₂)) fun w hw ↦ heq_V w hw).frequently
  exact hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    (convex_halfSpace_re_gt M).isPreconnected hw₀_U hfreq hd_gt

/-! ### 5. Concrete Evaluations and Boundary Sharpness -/

/-- **Terminating evaluation at `a = 0`**: `regularizedHGFun {0, b, c} {d, e} 1 = (Γ(d) * Γ(e))⁻¹`
unconditionally for all `b, c, d, e : ℂ`. -/
theorem regularizedHGFun_three_two_one_zero_left (b c d e : ℂ) :
    regularizedHGFun {0, b, c} {d, e} 1 = (Gamma d)⁻¹ * (Gamma e)⁻¹ := by
  rw [regularizedHGFun_three_two_one_eq_tsum, tsum_eq_single 0]
  · rw [regularizedHGFunCoeff_three_two_eq]; simp
  · intro n hn
    rw [regularizedHGFunCoeff_three_two_eq]
    have h0 : (ascPochhammer ℂ n).eval 0 = 0 := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ k => rw [ascPochhammer_succ_left, eval_mul, eval_X, zero_mul]
    rw [h0, zero_mul, zero_mul, zero_mul]

/-- **Gauss reduction of `regularizedHGFun {a, b, e} {d, e} 1`**: when the third upper parameter
cancels the second lower parameter `e` with `0 < e.re` and `0 < (d - a - b).re`, the unit-argument
regularized `₃F̃₂` evaluates in closed form via Thomae's second transformation and vanishing at
`0` to `Γ(d - a - b) / (Γ(d - a) * Γ(d - b) * Γ(e))`. -/
theorem regularizedHGFun_three_two_one_gauss {a b d e : ℂ}
    (hdab : 0 < (d - a - b).re) (he : 0 < e.re) :
    regularizedHGFun {a, b, e} {d, e} 1 =
      Gamma (d - a - b) / (Gamma (d - a) * Gamma (d - b) * Gamma e) := by
  have hmu : ({a, b, e} : Multiset ℂ) = {e, a, b} := multiset_triple_cycle_right a b e
  have hth := regularizedHGFun_three_two_one_thomae
    (a := e) (b := a) (c := b) (d := d) (e := e)
    (by simpa only [show d + e - e - a - b = d - a - b by ring] using hdab) he
  have hmu_zero : ({d - e, e - e, d + e - e - a - b} : Multiset ℂ) =
      {0, d - e, d - a - b} := by
    rw [sub_self, show d + e - e - a - b = d - a - b by ring]
    exact multiset_triple_swap_12 (d - e) 0 (d - a - b)
  have hml_zero : ({d + e - e - a, d + e - e - b} : Multiset ℂ) = {d - a, d - b} := by
    rw [show d + e - e - a = d - a by ring, show d + e - e - b = d - b by ring]
  rw [hmu, hth, hmu_zero, hml_zero, show d + e - e - a - b = d - a - b by ring,
    regularizedHGFun_three_two_one_zero_left]
  ring

/-- **Boundary sharpness at zero parametric excess**: at `(a₁, a₂, a₃; b₁, b₂) = (1, 1, 1; 1, 2)`
the parametric excess satisfies `(1 + 2 - 1 - 1 - 1).re = 0`, and
`regularizedHGFunCoeff {1, 1, 1} {1, 2} n = (n + 1)⁻¹` is not summable. -/
theorem not_summable_regularizedHGFunCoeff_one_one_one_one_two :
    ¬ Summable (regularizedHGFunCoeff {1, 1, 1} {1, 2}) := by
  intro hs
  have hre := Complex.reCLM.summable hs
  have hterm : (fun n : ℕ ↦ Complex.reCLM (regularizedHGFunCoeff {1, 1, 1} {1, 2} n)) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) := by
    funext n
    have hG1 : Gamma ((1 : ℂ) + n) = (n ! : ℂ) := by
      rw [add_comm (1 : ℂ), Gamma_nat_eq_factorial]
    have hG2 : Gamma ((2 : ℂ) + n) = (((n + 1)! : ℕ) : ℂ) := by
      rw [show (2 : ℂ) + n = ((n + 1 : ℕ) : ℂ) + 1 by push_cast; ring, Gamma_nat_eq_factorial]
    have hn_fac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hn1_ne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hcoeff : regularizedHGFunCoeff {1, 1, 1} {1, 2} n = ((n : ℂ) + 1)⁻¹ := by
      rw [regularizedHGFunCoeff_three_two_eq, ascPochhammer_eval_one, hG1, hG2,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hn_fac, hn1_ne]
    rw [hcoeff, reCLM_apply]
    simp only [← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_inv, ofReal_re, one_div]
  rw [hterm] at hre
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hre))

end Complex

end
