module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hyperbolic Majorants and Exact Fourier Transforms for Short-Interval Mean Values

Constructs the smooth hyperbolic-tangent and hyperbolic-secant pointwise majorant on $[0, D]$,
$$\mathbf{1}_{[0, D]}(t) \le \Phi_{\beta, D}(t) +
  \frac{1}{2 \cosh(\pi t / (2\beta))} + \frac{1}{2 \cosh(\pi (t - D) / (2\beta))},$$
where $\Phi_{\beta, D}(t) = \frac{1}{2}(\tanh(\pi t / (2\beta)) - \tanh(\pi (t - D) / (2\beta)))$,
and evaluates the exact Fourier transforms of both kernels over $\mathbb{R}$ via dominated
convergence on paired geometric series and Mittag-Leffler cotangent partial fractions.

## Main declarations

- `AnalyticNumberTheory.phiKernel`: the smooth hyperbolic-tangent window kernel $\Phi_{\beta, D}$.
- `AnalyticNumberTheory.indicator_le_phiKernel_add_cosh`: pointwise majorant bound on $\mathbb{R}$.
- `AnalyticNumberTheory.integrable_phiKernel`,
  `AnalyticNumberTheory.integrable_inv_two_cosh_scaled`: global $L^1(\mathbb{R})$ integrability
  of the majorant kernels.
- `AnalyticNumberTheory.integral_inv_two_cosh_scaled_mul_exp`,
  `AnalyticNumberTheory.integral_inv_two_cosh_shift_mul_exp`,
  `AnalyticNumberTheory.integral_phiKernel_mul_exp`: exact Fourier transforms over $\mathbb{R}$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real

namespace AnalyticNumberTheory

/-! ### Elementary Exponential-Trigonometric Integrals on $(0, \infty)$ -/

private lemma integrableOn_exp_neg_mul_cos_Ioi {c : ℝ} (hc : 0 < c) (η : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u)) * Real.cos (η * u)) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u))) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hc
  refine hint.mono' (by fun_prop) (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

private lemma integrableOn_exp_neg_mul_sin_Ioi {c : ℝ} (hc : 0 < c) (η : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u)) * Real.sin (η * u)) (Ioi 0) := by
  have hint : IntegrableOn (fun u : ℝ ↦ Real.exp (-(c * u))) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hc
  refine hint.mono' (by fun_prop) (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma tendsto_exp_neg_mul_trig_zero {c : ℝ} (hc : 0 < c) (A B η : ℝ) :
    Tendsto (fun u : ℝ ↦
        Real.exp (-(c * u)) * (A * Real.cos (η * u) + B * Real.sin (η * u)))
      atTop (nhds 0) := by
  have hbound : Tendsto (fun u : ℝ ↦ (|A| + |B|) * Real.exp (-(c * u))) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-(c * u))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp <|
        tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using h1.const_mul (|A| + |B|)
  refine squeeze_zero_norm (fun u ↦ ?_) hbound
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (|A| + |B|)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc |A * Real.cos (η * u) + B * Real.sin (η * u)|
      ≤ |A * Real.cos (η * u)| + |B * Real.sin (η * u)| := abs_add_le _ _
    _ = |A| * |Real.cos (η * u)| + |B| * |Real.sin (η * u)| := by rw [abs_mul, abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (abs_nonneg _)) (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = |A| + |B| := by ring

private lemma integral_exp_neg_mul_cos_Ioi {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(c * u)) * Real.cos (η * u) = c / (c ^ 2 + η ^ 2) := by
  have hd : c ^ 2 + η ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg η)).ne'
  let F : ℝ → ℝ := fun u ↦
    Real.exp (-(c * u)) * (-c * Real.cos (η * u) + η * Real.sin (η * u)) / (c ^ 2 + η ^ 2)
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(c * u)) * Real.cos (η * u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-(c * x))) (Real.exp (-(c * u)) * (-c)) u :=
      (((hasDerivAt_id u).const_mul c).neg.exp).congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt (fun x ↦ -c * Real.cos (η * x) + η * Real.sin (η * x))
        (c * η * Real.sin (η * u) + η ^ 2 * Real.cos (η * u)) u := by
      have hc' : HasDerivAt (fun x ↦ -c * Real.cos (η * x)) (c * η * Real.sin (η * u)) u :=
        ((((hasDerivAt_id u).const_mul η).cos).const_mul (-c)).congr_deriv (by simp; ring)
      have hs' : HasDerivAt (fun x ↦ η * Real.sin (η * x)) (η ^ 2 * Real.cos (η * u)) u :=
        ((((hasDerivAt_id u).const_mul η).sin).const_mul η).congr_deriv (by simp; ring)
      exact hc'.add hs'
    refine ((h1.mul h2).div_const (c ^ 2 + η ^ 2)).congr_deriv ?_
    field_simp [hd]; ring
  have htend : Tendsto F atTop (nhds 0) := by
    simpa [F, div_eq_mul_inv] using (tendsto_exp_neg_mul_trig_zero hc (-c) η η).div_const
      (c ^ 2 + η ^ 2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_cos_Ioi hc η) htend]
  simp [F, neg_div]

private lemma integral_exp_neg_mul_sin_Ioi {c : ℝ} (hc : 0 < c) (η : ℝ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(c * u)) * Real.sin (η * u) = η / (c ^ 2 + η ^ 2) := by
  have hd : c ^ 2 + η ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg η)).ne'
  let F : ℝ → ℝ := fun u ↦
    Real.exp (-(c * u)) * (-η * Real.cos (η * u) - c * Real.sin (η * u)) / (c ^ 2 + η ^ 2)
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt F (Real.exp (-(c * u)) * Real.sin (η * u)) u := fun u _ ↦ by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-(c * x))) (Real.exp (-(c * u)) * (-c)) u :=
      (((hasDerivAt_id u).const_mul c).neg.exp).congr_deriv (by simp [mul_comm])
    have h2 : HasDerivAt (fun x ↦ -η * Real.cos (η * x) - c * Real.sin (η * x))
        (η ^ 2 * Real.sin (η * u) - c * η * Real.cos (η * u)) u := by
      have hc' : HasDerivAt (fun x ↦ -η * Real.cos (η * x)) (η ^ 2 * Real.sin (η * u)) u :=
        ((((hasDerivAt_id u).const_mul η).cos).const_mul (-η)).congr_deriv (by simp; ring)
      have hs' : HasDerivAt (fun x ↦ c * Real.sin (η * x)) (c * η * Real.cos (η * u)) u :=
        ((((hasDerivAt_id u).const_mul η).sin).const_mul c).congr_deriv (by simp; ring)
      exact hc'.sub hs'
    refine ((h1.mul h2).div_const (c ^ 2 + η ^ 2)).congr_deriv ?_
    field_simp [hd]; ring
  have htend : Tendsto F atTop (nhds 0) := by
    have h := tendsto_exp_neg_mul_trig_zero hc (-η) (-c) η
    simpa [F, sub_eq_add_neg, neg_mul] using h.div_const (c ^ 2 + η ^ 2)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_neg_mul_sin_Ioi hc η) htend]
  simp [F, neg_div]

/-! ### Alternating Geometric Series and Cotangent Partial-Fraction Identities -/

private lemma hasSum_paired_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun m : ℕ ↦ r ^ (2 * m) - r ^ (2 * m + 1)) (1 / (1 + r)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hgeom : HasSum (fun m : ℕ ↦ (r ^ 2) ^ m) (1 - r ^ 2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg r) hr2
  have h1 : HasSum (fun m : ℕ ↦ (1 - r) * (r ^ 2) ^ m) ((1 - r) * (1 - r ^ 2)⁻¹) :=
    hgeom.mul_left (1 - r)
  have hval : (1 - r) * (1 - r ^ 2)⁻¹ = 1 / (1 + r) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have h1pr : 1 + r ≠ 0 := by linarith
    rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]
    field_simp [h1r, h1pr]
  rw [hval] at h1
  refine h1.congr_fun fun m ↦ ?_
  rw [← pow_mul, pow_succ]; ring

private lemma re_cot_pi_div_four_add_mul_I (a : ℝ) :
    (Complex.cot ((Real.pi / 4 : ℝ) + (a : ℂ) * Complex.I)).re = 1 / Real.cosh (2 * a) := by
  have hcos : Complex.cos ((Real.pi / 4 : ℝ) + (a : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.cosh a : ℂ) - (Real.sinh a : ℂ) * Complex.I) := by
    rw [Complex.cos_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]; ring
  have hsin : Complex.sin ((Real.pi / 4 : ℝ) + (a : ℂ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.cosh a : ℂ) + (Real.sinh a : ℂ) * Complex.I) := by
    rw [Complex.sin_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.cos_mul_I, Complex.sin_mul_I,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]; ring
  have hsqrt : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hch : (Real.cosh (2 * a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hden : ((Real.cosh a : ℂ) + (Real.sinh a : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.zero_re] at hre
    linarith [Real.cosh_pos a]
  have hcot : Complex.cot ((Real.pi / 4 : ℝ) + (a : ℂ) * Complex.I) =
      ((1 : ℂ) - (Real.sinh (2 * a) : ℂ) * Complex.I) / (Real.cosh (2 * a) : ℂ) := by
    rw [Complex.cot_eq_cos_div_sin, hcos, hsin, mul_div_mul_left _ _ hsqrt,
      div_eq_div_iff hden hch]
    have hc2 : (Real.cosh (2 * a) : ℂ) = (Real.cosh a : ℂ) ^ 2 + (Real.sinh a : ℂ) ^ 2 := by
      exact_mod_cast Real.cosh_two_mul a
    have hs2 : (Real.sinh (2 * a) : ℂ) = 2 * (Real.sinh a : ℂ) * (Real.cosh a : ℂ) := by
      exact_mod_cast Real.sinh_two_mul a
    have hcsC : (Real.cosh a : ℂ) ^ 2 - (Real.sinh a : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cosh_sq_sub_sinh_sq a
    rw [hc2, hs2]
    linear_combination ((Real.cosh a : ℂ) + (Real.sinh a : ℂ) * Complex.I) * hcsC +
      (2 * (Real.cosh a : ℂ) * (Real.sinh a : ℂ) ^ 2) * Complex.I_sq
  rw [hcot, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul]
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, sub_zero, mul_one, one_div]

private lemma hasSum_sech_partial_fractions (η : ℝ) :
    HasSum (fun m : ℕ ↦
        (4 * (m : ℝ) + 1) / ((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) -
          (4 * (m : ℝ) + 3) / ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2))
      (Real.pi / (4 * Real.cosh (Real.pi * η / 2))) := by
  let z : ℂ := ((1 / 4 : ℝ) : ℂ) + ((η / 4 : ℝ) : ℂ) * Complex.I
  have hz : z ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨k, hk⟩
    have hre := congrArg Complex.re hk
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.intCast_re] at hre
    have h4 : (4 * k : ℤ) = 1 := by
      have h4r : ((4 * k : ℤ) : ℝ) = (1 : ℝ) := by push_cast; linarith
      exact_mod_cast h4r
    omega
  have hcot := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at hcot
  have hre_hasSum : HasSum (fun n : ℕ ↦ (cotTerm z n).re)
      ((Real.pi * Complex.cot (Real.pi * z) - 1 / z).re) :=
    Complex.reCLM.hasSum hcot
  have hre_one_div_z : (1 / z).re = 4 / (1 ^ 2 + η ^ 2) := by
    rw [one_div, Complex.inv_re]
    have hre_z : z.re = 1 / 4 := by simp [z]
    have him_z : z.im = η / 4 := by simp [z]
    rw [Complex.normSq_apply, hre_z, him_z]
    have hd : (1 : ℝ) ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp [hd]
  have hre_cotTerm : ∀ n : ℕ, (cotTerm z n).re =
      -4 * (4 * (n : ℝ) + 3) / ((4 * (n : ℝ) + 3) ^ 2 + η ^ 2) +
        4 * (4 * (n : ℝ) + 5) / ((4 * (n : ℝ) + 5) ^ 2 + η ^ 2) := fun n ↦ by
    rw [cotTerm, Complex.add_re, one_div, one_div, Complex.inv_re, Complex.inv_re,
      Complex.normSq_apply, Complex.normSq_apply]
    have h1re : (z - ((n : ℂ) + 1)).re = -(4 * (n : ℝ) + 3) / 4 := by simp [z]; ring
    have h1im : (z - ((n : ℂ) + 1)).im = η / 4 := by simp [z]
    have h2re : (z + ((n : ℂ) + 1)).re = (4 * (n : ℝ) + 5) / 4 := by simp [z]; ring
    have h2im : (z + ((n : ℂ) + 1)).im = η / 4 := by simp [z]
    rw [h1re, h1im, h2re, h2im]
    have hd1 : (4 * (n : ℝ) + 3) ^ 2 + η ^ 2 ≠ 0 := by positivity
    have hd2 : (4 * (n : ℝ) + 5) ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp [hd1, hd2]
  have hre_cot : (Real.pi * Complex.cot (Real.pi * z)).re =
      Real.pi / Real.cosh (Real.pi * η / 2) := by
    have harg : (Real.pi : ℂ) * z =
        ((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi * η / 4 : ℝ) : ℂ) * Complex.I := by
      dsimp [z]; push_cast; ring
    rw [harg, Complex.re_ofReal_mul, re_cot_pi_div_four_add_mul_I,
      show 2 * (Real.pi * η / 4) = Real.pi * η / 2 by ring, mul_one_div]
  let a : ℕ → ℝ := fun n ↦ 4 * (4 * (n : ℝ) + 1) / ((4 * (n : ℝ) + 1) ^ 2 + η ^ 2)
  let b : ℕ → ℝ := fun n ↦ 4 * (4 * (n : ℝ) + 3) / ((4 * (n : ℝ) + 3) ^ 2 + η ^ 2)
  have hpartial : ∀ N : ℕ,
      (1 / z).re + ∑ n ∈ Finset.range N, (cotTerm z n).re =
        (∑ m ∈ Finset.range N, (a m - b m)) + a N := fun N ↦ by
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, a, hre_one_div_z]
      norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih, Finset.sum_range_succ, hre_cotTerm]
      have ha : a (N + 1) = 4 * (4 * (N : ℝ) + 5) / ((4 * (N : ℝ) + 5) ^ 2 + η ^ 2) := by
        dsimp [a]; push_cast; ring_nf
      rw [ha]; dsimp [b]; ring
  have htend_a : Tendsto a atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ 4 / (4 * (n : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop <|
        ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
          tendsto_const_nhds)
    refine squeeze_zero (fun n ↦ by dsimp [a]; positivity) (fun n ↦ ?_) h0
    dsimp [a]
    have hpos : 0 < 4 * (n : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith [sq_nonneg η]
  have htend_lhs : Tendsto (fun N : ℕ ↦ (1 / z).re + ∑ n ∈ Finset.range N, (cotTerm z n).re)
      atTop (nhds (Real.pi / Real.cosh (Real.pi * η / 2))) := by
    have h := hre_hasSum.tendsto_sum_nat.const_add (1 / z).re
    simpa only [Complex.sub_re, add_sub_cancel, hre_cot] using h
  have htend_ab : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (a m - b m))
      atTop (nhds (Real.pi / Real.cosh (Real.pi * η / 2))) := by
    have hsub := htend_lhs.sub htend_a
    simp only [sub_zero] at hsub
    exact hsub.congr fun N ↦ by rw [hpartial N, add_sub_cancel_right]
  have hsumm : Summable fun m : ℕ ↦ a m - b m := by
    have hdom : Summable fun m : ℕ ↦ (8 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
      have htel : HasSum (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) 1 := by
        refine (hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by
          rw [sub_nonneg]; gcongr; linarith) 1).mpr ?_
        have hsum : ∀ N : ℕ, ∑ m ∈ Finset.range N, ((1 : ℝ) / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
            1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
          induction N with
          | zero => simp
          | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        simp_rw [hsum]
        have ht : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub ht
      refine (htel.summable.mul_left 16).of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      rw [show 16 * (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 2)) =
        16 / (((m : ℝ) + 1) * ((m : ℝ) + 2)) by field_simp [hm1.ne', hm2.ne']; ring]
      rw [div_le_div_iff₀ (sq_pos_of_pos hm1) (mul_pos hm1 hm2)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    dsimp [a, b]
    have h1 : 0 < (4 * (m : ℝ) + 1) ^ 2 + η ^ 2 := by positivity
    have h3 : 0 < (4 * (m : ℝ) + 3) ^ 2 + η ^ 2 := by positivity
    have hsub : 4 * (4 * (m : ℝ) + 1) / ((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) -
        4 * (4 * (m : ℝ) + 3) / ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2) =
        8 * ((4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) - η ^ 2) /
          (((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) * ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2)) := by
      field_simp [h1.ne', h3.ne']; ring
    rw [hsub, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 8),
      abs_of_pos (mul_pos h1 h3)]
    have hnum : |(4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) - η ^ 2| ≤
        (4 * (m : ℝ) + 3) ^ 2 + η ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (m : ℝ), sq_nonneg η]
    have hden1 : ((m : ℝ) + 1) ^ 2 ≤ (4 * (m : ℝ) + 1) ^ 2 + η ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg η]
    calc 8 * |(4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) - η ^ 2| /
            (((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) * ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2))
        ≤ 8 * ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2) /
            (((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) * ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2)) := by gcongr
      _ = 8 / ((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) := by field_simp [h1.ne', h3.ne']
      _ ≤ 8 / ((m : ℝ) + 1) ^ 2 := by gcongr
  have hsum_ab : HasSum (fun m : ℕ ↦ a m - b m) (Real.pi / Real.cosh (Real.pi * η / 2)) :=
    (hsumm.hasSum_iff_tendsto_nat).mpr htend_ab
  have hdiv := hsum_ab.div_const 4
  rw [div_div, mul_comm (Real.cosh _) 4] at hdiv
  refine hdiv.congr_fun fun m ↦ ?_
  dsimp [a, b]; ring

private lemma hasSum_csch_partial_fractions {η : ℝ} (hη : η ≠ 0) :
    HasSum (fun m : ℕ ↦
        η / ((4 * (m : ℝ) + 2) ^ 2 + η ^ 2) - η / ((4 * (m : ℝ) + 4) ^ 2 + η ^ 2))
      (1 / (2 * η) - Real.pi / (4 * Real.sinh (Real.pi * η / 2))) := by
  set y : ℝ := η / 2
  have hy : y ≠ 0 := div_ne_zero hη two_ne_zero
  set w : ℝ := y / 2
  have hw : w ≠ 0 := div_ne_zero hy two_ne_zero
  have hz2 : (w : ℂ) * Complex.I ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    exact hw (by simpa using congrArg Complex.im hk.symm)
  have hodd_c : HasSum (fun m : ℕ ↦ Complex.I * cotTerm ((w : ℂ) * Complex.I) m)
      (Complex.I * (Real.pi * Complex.cot (Real.pi * ((w : ℂ) * Complex.I)) -
        1 / ((w : ℂ) * Complex.I))) := by
    have h := (summable_cotTerm hz2).hasSum
    rw [← cot_series_rep' hz2] at h
    exact h.mul_left Complex.I
  have hterm_odd : ∀ m : ℕ, Complex.I * cotTerm ((w : ℂ) * Complex.I) m =
      ((2 * w / (w ^ 2 + ((m : ℝ) + 1) ^ 2) : ℝ) : ℂ) := fun m ↦ by
    have hd : ((w : ℂ) ^ 2 + ((m : ℂ) + 1) ^ 2) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < w ^ 2 + ((m : ℝ) + 1) ^ 2).ne'
    have h1 : (w : ℂ) * Complex.I - ((m : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      simpa [hw] using congrArg Complex.im h0
    have h2 : (w : ℂ) * Complex.I + ((m : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      simpa [hw] using congrArg Complex.im h0
    rw [cotTerm]; push_cast
    rw [div_add_div _ _ h1 h2, mul_div_assoc', div_eq_div_iff (mul_ne_zero h1 h2) hd]
    linear_combination (2 * (w : ℂ) * ((m : ℂ) + 1) ^ 2) * Complex.I_sq
  have hval_odd : Complex.I * (Real.pi * Complex.cot (Real.pi * ((w : ℂ) * Complex.I)) -
      1 / ((w : ℂ) * Complex.I)) =
      ((Real.pi * (Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) - 1 / w : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) * ((w : ℂ) * Complex.I) =
      ((Real.pi * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.cot_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← div_div, Complex.div_I,
      Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_div (Real.cosh (Real.pi * w)) (Real.sinh (Real.pi * w)),
      Complex.ofReal_div 1 w, Complex.ofReal_one]
    linear_combination (-(Real.pi : ℂ) *
      ((Real.cosh (Real.pi * w) : ℂ) / (Real.sinh (Real.pi * w) : ℂ)) + 1 / (w : ℂ)) *
      Complex.I_sq
  rw [hval_odd] at hodd_c
  simp_rw [hterm_odd] at hodd_c
  have hodd : HasSum (fun m : ℕ ↦ w / (w ^ 2 + ((m : ℝ) + 1) ^ 2))
      ((Real.pi * (Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) - 1 / w) / 2) := by
    refine ((Complex.hasSum_ofReal.mp hodd_c).div_const 2).congr_fun fun m ↦ by ring
  have heven : HasSum (fun m : ℕ ↦ 2 * y / (y ^ 2 + (2 * (m : ℝ) + 1) ^ 2))
      (Real.pi / 2 * Real.tanh (Real.pi * y / 2)) := TauCeti.hasSum_pi_div_two_mul_tanh y
  have hdiff := (heven.sub hodd).div_const 4
  have htrig : (Real.pi / 2 * Real.tanh (Real.pi * y / 2) -
      (Real.pi * (Real.cosh (Real.pi * w) / Real.sinh (Real.pi * w)) - 1 / w) / 2) / 4 =
      1 / (2 * η) - Real.pi / (4 * Real.sinh (Real.pi * η / 2)) := by
    set u : ℝ := Real.pi * η / 4
    have hu1 : Real.pi * y / 2 = u := by dsimp [u, y]; ring
    have hu2 : Real.pi * w = u := by dsimp [u, w, y]; ring
    have hu3 : Real.pi * η / 2 = 2 * u := by dsimp [u]; ring
    rw [hu1, hu2, hu3, Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
    have hsh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr <|
      div_ne_zero (mul_ne_zero Real.pi_ne_zero hη) (by norm_num)
    have hch : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
    have hcs := Real.cosh_sq_sub_sinh_sq u
    dsimp [w, y]
    field_simp [hη, hsh, hch]
    linear_combination -Real.pi * η * hcs
  rw [htrig] at hdiff
  refine hdiff.congr_fun fun m ↦ ?_
  dsimp [w, y]
  have hd1 : (4 * (m : ℝ) + 2) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have hd2 : (4 * (m : ℝ) + 4) ^ 2 + η ^ 2 ≠ 0 := by positivity
  have hd1' : (η / 2) ^ 2 + (2 * (m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  have hd2' : (η / 2 / 2) ^ 2 + ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp [hd1, hd2, hd1', hd2']; ring

/-! ### Fourier Transforms of the Hyperbolic-Secant and Hyperbolic-Tangent Majorants -/

private lemma integrable_inv_two_cosh : Integrable fun u : ℝ ↦ (2 * Real.cosh u)⁻¹ := by
  refine (TauCeti.integrable_exp_neg_mul_abs one_pos).mono' (by fun_prop) (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), one_mul]
  have hle : Real.exp |u| ≤ 2 * Real.cosh u := by
    rw [← Real.cosh_abs, Real.cosh_eq]; linarith [Real.exp_pos (-|u|)]
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) hle

private lemma integral_inv_two_cosh_mul_cos_Ioi (η : ℝ) :
    ∫ u in Ioi (0 : ℝ), (2 * Real.cosh u)⁻¹ * Real.cos (η * u) =
      Real.pi / (4 * Real.cosh (Real.pi * η / 2)) := by
  let F : ℕ → ℝ → ℝ := fun m u ↦
    (Real.exp (-((4 * (m : ℝ) + 1) * u)) - Real.exp (-((4 * (m : ℝ) + 3) * u))) * Real.cos (η * u)
  let B : ℕ → ℝ → ℝ := fun m u ↦
    Real.exp (-((4 * (m : ℝ) + 1) * u)) - Real.exp (-((4 * (m : ℝ) + 3) * u))
  have hB_nn : ∀ m : ℕ, ∀ u ∈ Ioi (0 : ℝ), 0 ≤ B m u := fun m u hu ↦ by
    dsimp [B]; rw [sub_nonneg]; apply Real.exp_le_exp.mpr
    have hu0 : (0 : ℝ) < u := hu; nlinarith
  have hB_sum : ∀ u ∈ Ioi (0 : ℝ), HasSum (fun m : ℕ ↦ B m u) (2 * Real.cosh u)⁻¹ := fun u hu ↦ by
    have hu0 : (0 : ℝ) < u := hu
    have hr0 : 0 ≤ Real.exp (-(2 * u)) := (Real.exp_pos _).le
    have hr1 : Real.exp (-(2 * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hgeom := (hasSum_paired_geom hr0 hr1).mul_left (Real.exp (-u))
    have hval : Real.exp (-u) * (1 / (1 + Real.exp (-(2 * u)))) = (2 * Real.cosh u)⁻¹ := by
      rw [show -(2 * u) = -(u + u) by ring, Real.exp_neg, Real.exp_neg, Real.exp_add, Real.cosh_eq,
        Real.exp_neg]
      have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
      field_simp [he]
    rw [hval] at hgeom
    refine hgeom.congr_fun fun m ↦ ?_
    dsimp [B]
    rw [mul_sub, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> push_cast <;> ring
  have htsum_B : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      (∑' m : ℕ, B m u) = (2 * Real.cosh u)⁻¹ :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ (hB_sum u hu).tsum_eq)
  have hF_dom : HasSum (fun m : ℕ ↦ ∫ u in Ioi (0 : ℝ), F m u)
      (∫ u in Ioi (0 : ℝ), (2 * Real.cosh u)⁻¹ * Real.cos (η * u)) := by
    refine hasSum_integral_of_dominated_convergence B (fun m ↦ by fun_prop) (fun m ↦ ?_) ?_ ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ ?_)
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (hB_nn m u hu)]
      exact mul_le_of_le_one_right (hB_nn m u hu) (Real.abs_cos_le_one _)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ (hB_sum u hu).summable)
    · exact integrable_inv_two_cosh.integrableOn.congr (htsum_B.mono fun u hu ↦ hu.symm)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ ?_)
      simpa only [F, B] using (hB_sum u hu).mul_right (Real.cos (η * u))
  have hF_int : ∀ m : ℕ, ∫ u in Ioi (0 : ℝ), F m u =
      (4 * (m : ℝ) + 1) / ((4 * (m : ℝ) + 1) ^ 2 + η ^ 2) -
        (4 * (m : ℝ) + 3) / ((4 * (m : ℝ) + 3) ^ 2 + η ^ 2) := fun m ↦ by
    have h1 : 0 < 4 * (m : ℝ) + 1 := by positivity
    have h3 : 0 < 4 * (m : ℝ) + 3 := by positivity
    have hsub : F m = fun u ↦ Real.exp (-((4 * (m : ℝ) + 1) * u)) * Real.cos (η * u) -
        Real.exp (-((4 * (m : ℝ) + 3) * u)) * Real.cos (η * u) := funext fun u ↦ by dsimp [F]; ring
    rw [hsub, integral_sub (integrableOn_exp_neg_mul_cos_Ioi h1 η)
      (integrableOn_exp_neg_mul_cos_Ioi h3 η), integral_exp_neg_mul_cos_Ioi h1,
      integral_exp_neg_mul_cos_Ioi h3]
  simp_rw [hF_int] at hF_dom
  exact hF_dom.unique (hasSum_sech_partial_fractions η)

private lemma integral_inv_two_cosh_mul_exp (η : ℝ) :
    ∫ u : ℝ, ((2 * Real.cosh u)⁻¹ : ℂ) * Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) =
      ((Real.pi / (2 * Real.cosh (Real.pi * η / 2)) : ℝ) : ℂ) := by
  have hint_re : Integrable fun u : ℝ ↦ (2 * Real.cosh u)⁻¹ * Real.cos (η * u) :=
    integrable_inv_two_cosh.mono' (by fun_prop) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.cosh u)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
  have hint_im : Integrable fun u : ℝ ↦ (2 * Real.cosh u)⁻¹ * Real.sin (η * u) :=
    integrable_inv_two_cosh.mono' (by fun_prop) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.cosh u)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
  have hexp : ∀ u : ℝ, ((2 * Real.cosh u)⁻¹ : ℂ) * Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) =
      (((2 * Real.cosh u)⁻¹ * Real.cos (η * u) : ℝ) : ℂ) +
        (((2 * Real.cosh u)⁻¹ * Real.sin (η * u) : ℝ) : ℂ) * Complex.I := fun u ↦ by
    rw [show Complex.I * (η : ℂ) * (u : ℂ) = ((η * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have him_zero : ∫ u : ℝ, (2 * Real.cosh u)⁻¹ * Real.sin (η * u) = 0 := by
    have hneg := integral_neg_eq_self (fun u : ℝ ↦ (2 * Real.cosh u)⁻¹ * Real.sin (η * u)) volume
    have hodd : (fun u : ℝ ↦ (2 * Real.cosh (-u))⁻¹ * Real.sin (η * -u)) =
        fun u : ℝ ↦ -((2 * Real.cosh u)⁻¹ * Real.sin (η * u)) :=
      funext fun u ↦ by rw [Real.cosh_neg, mul_neg, Real.sin_neg]; ring
    rw [hodd, integral_neg] at hneg; linarith
  have hre_val : ∫ u : ℝ, (2 * Real.cosh u)⁻¹ * Real.cos (η * u) =
      Real.pi / (2 * Real.cosh (Real.pi * η / 2)) := by
    have heven : (fun u : ℝ ↦ (2 * Real.cosh u)⁻¹ * Real.cos (η * u)) =
        fun u : ℝ ↦ (2 * Real.cosh |u|)⁻¹ * Real.cos (η * |u|) := funext fun u ↦ by
      rw [Real.cosh_abs]
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_neg hu, mul_neg, Real.cos_neg]
    rw [heven, integral_comp_abs (f := fun u : ℝ ↦ (2 * Real.cosh u)⁻¹ * Real.cos (η * u)),
      integral_inv_two_cosh_mul_cos_Ioi]
    ring
  simp_rw [hexp]
  rw [integral_add
      (f := fun u : ℝ ↦ (((2 * Real.cosh u)⁻¹ * Real.cos (η * u) : ℝ) : ℂ))
      (g := fun u : ℝ ↦ (((2 * Real.cosh u)⁻¹ * Real.sin (η * u) : ℝ) : ℂ) * Complex.I)
      hint_re.ofReal (hint_im.ofReal.mul_const Complex.I),
    integral_complex_ofReal, integral_mul_const, integral_complex_ofReal, him_zero, hre_val]
  simp

/-- Exact Fourier transform of $(2 \cosh(\pi t / (2\beta)))^{-1}$ over $\mathbb{R}$. -/
theorem integral_inv_two_cosh_scaled_mul_exp {β : ℝ} (hβ : 0 < β) (ξ : ℝ) :
    ∫ t : ℝ, ((2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      ((β / Real.cosh (β * ξ) : ℝ) : ℂ) := by
  set a : ℝ := Real.pi / (2 * β)
  have ha : 0 < a := by positivity
  have hcomp := Measure.integral_comp_mul_left
    (g := fun u : ℝ ↦ ((2 * Real.cosh u)⁻¹ : ℂ) *
      Complex.exp (Complex.I * ((2 * β * ξ / Real.pi : ℝ) : ℂ) * (u : ℂ))) a
  rw [abs_of_pos (inv_pos.mpr ha), Complex.real_smul] at hcomp
  have heq : (fun t : ℝ ↦ ((2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ((2 * Real.cosh (a * t))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((2 * β * ξ / Real.pi : ℝ) : ℂ) * ((a * t : ℝ) : ℂ)) :=
    funext fun t ↦ by
      have h1 : a * t = Real.pi * t / (2 * β) := by dsimp [a]; ring
      have h2 : (2 * β * ξ / Real.pi) * (a * t) = ξ * t := by
        dsimp [a]; field_simp [Real.pi_ne_zero, hβ.ne']
      rw [h1]
      congr 2
      have h2C : ((2 * β * ξ / Real.pi : ℝ) : ℂ) * ((Real.pi * t / (2 * β) : ℝ) : ℂ) =
          (ξ : ℂ) * (t : ℂ) := by exact_mod_cast (h1 ▸ h2)
      rw [mul_assoc, ← h2C, ← mul_assoc]
  rw [heq, hcomp, integral_inv_two_cosh_mul_exp]
  rw [show Real.pi * (2 * β * ξ / Real.pi) / 2 = β * ξ by field_simp [Real.pi_ne_zero]]
  rw [← Complex.ofReal_mul]
  congr 1; dsimp [a]; field_simp [Real.pi_ne_zero, hβ.ne']

private noncomputable def tanhTail (u : ℝ) : ℝ :=
  if 0 < u then (1 - Real.tanh u) / 2 else if u < 0 then (-1 - Real.tanh u) / 2 else 0

private lemma tanhTail_neg (u : ℝ) : tanhTail (-u) = -tanhTail u := by
  dsimp [tanhTail]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpos : 0 < -u := by linarith
    simp [hpos, hu, hu.not_gt, Real.tanh_neg]; ring
  · simp
  · have hneg : -u < 0 := by linarith
    simp [hu, hneg, hneg.not_gt, Real.tanh_neg]; ring

private lemma abs_tanhTail_le (u : ℝ) : |tanhTail u| ≤ Real.exp (-(2 * |u|)) := by
  have hpos_bound : ∀ x : ℝ, 0 < x → |(1 - Real.tanh x) / 2| ≤ Real.exp (-(2 * x)) := fun x hx ↦ by
    have heq : (1 - Real.tanh x) / 2 = Real.exp (-(2 * x)) / (1 + Real.exp (-(2 * x))) := by
      rw [show -(2 * x) = -(x + x) by ring, Real.exp_neg, Real.exp_add, Real.tanh_eq_sinh_div_cosh,
        Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
      have he : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
      have hch : (Real.exp x + (Real.exp x)⁻¹) / 2 ≠ 0 := by
        rw [← Real.exp_neg, ← Real.cosh_eq]; exact (Real.cosh_pos x).ne'
      field_simp [he, hch]; ring
    rw [heq, abs_of_pos (by positivity)]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-(2 * x))])
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hpu : 0 < -u := by linarith
    rw [← abs_neg, ← tanhTail_neg]
    dsimp [tanhTail]; simp only [hpu, ↓reduceIte, abs_of_neg hu]
    exact hpos_bound (-u) hpu
  · simp [tanhTail]
  · dsimp [tanhTail]; simp only [hu, ↓reduceIte, abs_of_pos hu]
    exact hpos_bound u hu

private lemma integrable_tanhTail : Integrable tanhTail := by
  have htanh : Measurable Real.tanh := by
    rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
    fun_prop
  have hmeas : Measurable tanhTail := by
    refine Measurable.ite measurableSet_Ioi ((measurable_const.sub htanh).div_const 2) ?_
    exact Measurable.ite measurableSet_Iio ((measurable_const.sub htanh).div_const 2)
      measurable_const
  exact (TauCeti.integrable_exp_neg_mul_abs two_pos).mono' hmeas.aestronglyMeasurable
    (.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact abs_tanhTail_le u)

private lemma integral_tanhTail_mul_sin_Ioi {η : ℝ} (hη : η ≠ 0) :
    ∫ u in Ioi (0 : ℝ), ((1 - Real.tanh u) / 2) * Real.sin (η * u) =
      1 / (2 * η) - Real.pi / (4 * Real.sinh (Real.pi * η / 2)) := by
  let F : ℕ → ℝ → ℝ := fun m u ↦
    (Real.exp (-((4 * (m : ℝ) + 2) * u)) - Real.exp (-((4 * (m : ℝ) + 4) * u))) * Real.sin (η * u)
  let B : ℕ → ℝ → ℝ := fun m u ↦
    Real.exp (-((4 * (m : ℝ) + 2) * u)) - Real.exp (-((4 * (m : ℝ) + 4) * u))
  have hB_nn : ∀ m : ℕ, ∀ u ∈ Ioi (0 : ℝ), 0 ≤ B m u := fun m u hu ↦ by
    dsimp [B]; rw [sub_nonneg]; apply Real.exp_le_exp.mpr
    have hu0 : (0 : ℝ) < u := hu; nlinarith
  have hB_sum : ∀ u ∈ Ioi (0 : ℝ), HasSum (fun m : ℕ ↦ B m u) ((1 - Real.tanh u) / 2) :=
    fun u hu ↦ by
      have hu0 : (0 : ℝ) < u := hu
      have hr0 : 0 ≤ Real.exp (-(2 * u)) := (Real.exp_pos _).le
      have hr1 : Real.exp (-(2 * u)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hgeom := (hasSum_paired_geom hr0 hr1).mul_left (Real.exp (-(2 * u)))
      have hval : Real.exp (-(2 * u)) * (1 / (1 + Real.exp (-(2 * u)))) =
          (1 - Real.tanh u) / 2 := by
        rw [show -(2 * u) = -(u + u) by ring, Real.exp_neg, Real.exp_add,
          Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
        have he : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
        have hch : (Real.exp u + (Real.exp u)⁻¹) / 2 ≠ 0 := by
          rw [← Real.exp_neg, ← Real.cosh_eq]; exact (Real.cosh_pos u).ne'
        field_simp [he, hch]; ring
      rw [hval] at hgeom
      refine hgeom.congr_fun fun m ↦ ?_
      dsimp [B]
      rw [mul_sub, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 2 <;> push_cast <;> ring
  have htsum_B : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))),
      (∑' m : ℕ, B m u) = (1 - Real.tanh u) / 2 :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ (hB_sum u hu).tsum_eq)
  have hint_tail : IntegrableOn (fun u : ℝ ↦ (1 - Real.tanh u) / 2) (Ioi (0 : ℝ)) := by
    refine integrable_tanhTail.integrableOn.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu0 : 0 < u := hu
    dsimp [tanhTail]; simp only [hu0, ↓reduceIte]
  have hF_dom : HasSum (fun m : ℕ ↦ ∫ u in Ioi (0 : ℝ), F m u)
      (∫ u in Ioi (0 : ℝ), ((1 - Real.tanh u) / 2) * Real.sin (η * u)) := by
    refine hasSum_integral_of_dominated_convergence B (fun m ↦ by fun_prop) (fun m ↦ ?_) ?_ ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ ?_)
      dsimp [F]
      rw [abs_mul, abs_of_nonneg (hB_nn m u hu)]
      exact mul_le_of_le_one_right (hB_nn m u hu) (Real.abs_sin_le_one _)
    · exact (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ (hB_sum u hu).summable)
    · exact hint_tail.congr (htsum_B.mono fun u hu ↦ hu.symm)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun u hu ↦ ?_)
      simpa only [F, B] using (hB_sum u hu).mul_right (Real.sin (η * u))
  have hF_int : ∀ m : ℕ, ∫ u in Ioi (0 : ℝ), F m u =
      η / ((4 * (m : ℝ) + 2) ^ 2 + η ^ 2) - η / ((4 * (m : ℝ) + 4) ^ 2 + η ^ 2) := fun m ↦ by
    have h2 : 0 < 4 * (m : ℝ) + 2 := by positivity
    have h4 : 0 < 4 * (m : ℝ) + 4 := by positivity
    have hsub : F m = fun u ↦ Real.exp (-((4 * (m : ℝ) + 2) * u)) * Real.sin (η * u) -
        Real.exp (-((4 * (m : ℝ) + 4) * u)) * Real.sin (η * u) := funext fun u ↦ by dsimp [F]; ring
    rw [hsub, integral_sub (integrableOn_exp_neg_mul_sin_Ioi h2 η)
      (integrableOn_exp_neg_mul_sin_Ioi h4 η), integral_exp_neg_mul_sin_Ioi h2,
      integral_exp_neg_mul_sin_Ioi h4]
  simp_rw [hF_int] at hF_dom
  exact hF_dom.unique (hasSum_csch_partial_fractions hη)

private lemma integral_tanhTail_mul_exp {η : ℝ} (hη : η ≠ 0) :
    ∫ u : ℝ, (tanhTail u : ℂ) * Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) =
      Complex.I * ((1 / η - Real.pi / (2 * Real.sinh (Real.pi * η / 2)) : ℝ) : ℂ) := by
  have hmeas_t : AEStronglyMeasurable tanhTail volume := integrable_tanhTail.aestronglyMeasurable
  have hint_re : Integrable fun u : ℝ ↦ tanhTail u * Real.cos (η * u) :=
    integrable_tanhTail.norm.mono' (hmeas_t.mul (by fun_prop)) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hint_im : Integrable fun u : ℝ ↦ tanhTail u * Real.sin (η * u) :=
    integrable_tanhTail.norm.mono' (hmeas_t.mul (by fun_prop)) (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have hexp : ∀ u : ℝ, (tanhTail u : ℂ) * Complex.exp (Complex.I * (η : ℂ) * (u : ℂ)) =
      ((tanhTail u * Real.cos (η * u) : ℝ) : ℂ) +
        ((tanhTail u * Real.sin (η * u) : ℝ) : ℂ) * Complex.I := fun u ↦ by
    rw [show Complex.I * (η : ℂ) * (u : ℂ) = ((η * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hre_zero : ∫ u : ℝ, tanhTail u * Real.cos (η * u) = 0 := by
    have hneg := integral_neg_eq_self (fun u : ℝ ↦ tanhTail u * Real.cos (η * u)) volume
    have hodd : (fun u : ℝ ↦ tanhTail (-u) * Real.cos (η * -u)) =
        fun u : ℝ ↦ -(tanhTail u * Real.cos (η * u)) :=
      funext fun u ↦ by rw [tanhTail_neg, mul_neg, Real.cos_neg]; ring
    rw [hodd, integral_neg] at hneg; linarith
  have him_val : ∫ u : ℝ, tanhTail u * Real.sin (η * u) =
      1 / η - Real.pi / (2 * Real.sinh (Real.pi * η / 2)) := by
    have heven : (fun u : ℝ ↦ tanhTail u * Real.sin (η * u)) =
        fun u : ℝ ↦ tanhTail |u| * Real.sin (η * |u|) := funext fun u ↦ by
      rcases le_or_gt 0 u with hu | hu
      · rw [abs_of_nonneg hu]
      · rw [abs_of_neg hu, tanhTail_neg, mul_neg, Real.sin_neg]; ring
    rw [heven, integral_comp_abs (f := fun u : ℝ ↦ tanhTail u * Real.sin (η * u))]
    have hcongr : ∫ u in Ioi (0 : ℝ), tanhTail u * Real.sin (η * u) =
        ∫ u in Ioi (0 : ℝ), ((1 - Real.tanh u) / 2) * Real.sin (η * u) :=
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        have hu0 : 0 < u := hu
        dsimp [tanhTail]; simp only [hu0, ↓reduceIte]
    rw [hcongr, integral_tanhTail_mul_sin_Ioi hη]; ring
  simp_rw [hexp]
  rw [integral_add
      (f := fun u : ℝ ↦ ((tanhTail u * Real.cos (η * u) : ℝ) : ℂ))
      (g := fun u : ℝ ↦ ((tanhTail u * Real.sin (η * u) : ℝ) : ℂ) * Complex.I)
      hint_re.ofReal (hint_im.ofReal.mul_const Complex.I),
    integral_complex_ofReal, integral_mul_const, integral_complex_ofReal, hre_zero, him_val]
  simp [mul_comm]

/-- Smooth hyperbolic-tangent window kernel
$\Phi_{\beta, D}(t) = \frac{1}{2}(\tanh(\pi t / (2\beta)) - \tanh(\pi (t - D) / (2\beta)))$. -/
noncomputable def phiKernel (β D t : ℝ) : ℝ :=
  (Real.tanh (Real.pi * t / (2 * β)) - Real.tanh (Real.pi * (t - D) / (2 * β))) / 2

/-- Definitional equality for `AnalyticNumberTheory.phiKernel`. -/
theorem phiKernel_def (β D t : ℝ) :
    phiKernel β D t =
      (Real.tanh (Real.pi * t / (2 * β)) - Real.tanh (Real.pi * (t - D) / (2 * β))) / 2 := rfl

/-- Nonnegativity of `AnalyticNumberTheory.phiKernel` for $\beta > 0$ and $D \ge 0$. -/
theorem phiKernel_nonneg {β D : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) (t : ℝ) :
    0 ≤ phiKernel β D t := by
  dsimp [phiKernel]
  have hle : Real.pi * (t - D) / (2 * β) ≤ Real.pi * t / (2 * β) := by
    gcongr; linarith
  have ht : Real.tanh (Real.pi * (t - D) / (2 * β)) ≤ Real.tanh (Real.pi * t / (2 * β)) := by
    have hmono : Monotone Real.tanh := fun x y hxy ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_le_div_iff₀ (Real.cosh_pos x) (Real.cosh_pos y)]
      have hsub : Real.sinh y * Real.cosh x - Real.sinh x * Real.cosh y = Real.sinh (y - x) := by
        rw [Real.sinh_sub]; ring
      have hnn : 0 ≤ Real.sinh (y - x) := Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hxy)
      linarith
    exact hmono hle
  linarith

/-- Pointwise nonnegative majorant of $\mathbf{1}_{[0, D]}$ by `phiKernel` and two
hyperbolic-secant endpoint kernels. -/
theorem indicator_le_phiKernel_add_cosh {β D : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) (t : ℝ) :
    (Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t ≤
      phiKernel β D t + (2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹ +
        (2 * Real.cosh (Real.pi * (t - D) / (2 * β)))⁻¹ := by
  by_cases ht : t ∈ Icc 0 D
  · rw [indicator_of_mem ht]
    have h1 : ∀ x : ℝ, 0 ≤ x → (1 - Real.tanh x) / 2 ≤ (2 * Real.cosh x)⁻¹ := fun x hx ↦ by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hch : 0 < (Real.exp x + Real.exp (-x)) / 2 := by
        rw [← Real.cosh_eq]; exact Real.cosh_pos x
      have hexp : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have heq : (1 - (Real.exp x - Real.exp (-x)) / 2 / ((Real.exp x + Real.exp (-x)) / 2)) / 2 =
          Real.exp (-x) / (Real.exp x + Real.exp (-x)) := by
        field_simp [hch.ne']; ring
      have heq2 : (2 * ((Real.exp x + Real.exp (-x)) / 2))⁻¹ =
          1 / (Real.exp x + Real.exp (-x)) := by
        field_simp [hch.ne']
      rw [heq, heq2]
      exact div_le_div_of_nonneg_right hexp (by linarith)
    have hu : 0 ≤ Real.pi * t / (2 * β) := by
      have := ht.1; positivity
    have hv : 0 ≤ Real.pi * (D - t) / (2 * β) := by
      have : 0 ≤ D - t := sub_nonneg.mpr ht.2; positivity
    have hneg1 : Real.pi * (t - D) / (2 * β) = -(Real.pi * (D - t) / (2 * β)) := by ring
    dsimp [phiKernel]
    rw [hneg1, Real.tanh_neg, Real.cosh_neg]
    linarith [h1 _ hu, h1 _ hv]
  · rw [indicator_of_notMem ht]
    linarith [phiKernel_nonneg hβ hD t,
      inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.cosh (Real.pi * t / (2 * β))),
      inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.cosh (Real.pi * (t - D) / (2 * β)))]

private lemma phiKernel_ae_eq {β D : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) :
    ∀ᵐ t : ℝ, phiKernel β D t =
      (Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t - tanhTail (Real.pi * t / (2 * β)) +
        tanhTail (Real.pi * (t - D) / (2 * β)) := by
  have hnull : ∀ᵐ t : ℝ, t ∉ ({0, D} : Set ℝ) := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬a ∉ ({0, D} : Set ℝ)} = ({0, D} : Set ℝ) := by
      ext a; simp only [Set.mem_ofPred_eq, Classical.not_not]
    rw [hset]
    exact (Set.toFinite ({0, D} : Set ℝ)).measure_zero volume
  refine hnull.mono fun t ht ↦ ?_
  have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
  have htD : t ≠ D := fun h ↦ ht (by simp [h])
  have h2β : 0 < 2 * β := by positivity
  dsimp [phiKernel, tanhTail]
  by_cases hlt0 : t < 0
  · have h1 : Real.pi * t / (2 * β) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hlt0) h2β
    have h2 : Real.pi * (t - D) / (2 * β) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (by linarith)) h2β
    have hnot : t ∉ Icc 0 D := fun h ↦ by linarith [h.1]
    simp only [indicator_of_notMem hnot, h1, h1.not_gt, h2, h2.not_gt, ↓reduceIte]; ring
  · have hpos0 : 0 < t := lt_of_le_of_ne (not_lt.mp hlt0) ht0.symm
    have h1 : 0 < Real.pi * t / (2 * β) := by positivity
    by_cases hltD : t < D
    · have h2 : Real.pi * (t - D) / (2 * β) < 0 :=
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos (by linarith)) h2β
      have hmem : t ∈ Icc 0 D := ⟨hpos0.le, hltD.le⟩
      simp only [indicator_of_mem hmem, h1, h2, h2.not_gt, ↓reduceIte]; ring
    · have hposD : 0 < t - D := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hltD) htD.symm)
      have h2 : 0 < Real.pi * (t - D) / (2 * β) := by positivity
      have hnot : t ∉ Icc 0 D := fun h ↦ by linarith [h.2]
      simp only [indicator_of_notMem hnot, h1, h2, ↓reduceIte]; ring

/-- Global $L^1(\mathbb{R})$ integrability of `AnalyticNumberTheory.phiKernel`. -/
theorem integrable_phiKernel {β D : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) :
    Integrable (phiKernel β D) := by
  have ha : Real.pi / (2 * β) ≠ 0 := (by positivity : (0 : ℝ) < Real.pi / (2 * β)).ne'
  have h1 : Integrable ((Icc 0 D).indicator (fun _ ↦ (1 : ℝ))) :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable_indicator measurableSet_Icc
  have h2 : Integrable fun t : ℝ ↦ tanhTail (Real.pi * t / (2 * β)) := by
    refine (integrable_tanhTail.comp_mul_left' ha).congr (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]; congr 1; ring
  have h3 : Integrable fun t : ℝ ↦ tanhTail (Real.pi * (t - D) / (2 * β)) :=
    h2.comp_sub_right D
  have hae : (fun t : ℝ ↦
        (Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t - tanhTail (Real.pi * t / (2 * β)) +
          tanhTail (Real.pi * (t - D) / (2 * β))) =ᵐ[volume] phiKernel β D :=
    (phiKernel_ae_eq hβ hD).mono fun _ h ↦ h.symm
  exact ((h1.sub h2).add h3).congr hae

/-- Exact Fourier transform of `AnalyticNumberTheory.phiKernel` over $\mathbb{R}$. -/
theorem integral_phiKernel_mul_exp {β D : ℝ} (hβ : 0 < β) (hD : 0 ≤ D) (ξ : ℝ) :
    ∫ t : ℝ, (phiKernel β D t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      if ξ = 0 then (D : ℂ)
      else (β : ℂ) * (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) - 1) /
        (Complex.I * (Real.sinh (β * ξ) : ℂ)) := by
  have ha_pos : 0 < Real.pi / (2 * β) := by positivity
  have h1_int : Integrable fun t : ℝ ↦
      (((Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    have h0 : Integrable ((Icc 0 D).indicator (fun _ ↦ (1 : ℝ))) :=
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).integrable_indicator measurableSet_Icc
    refine h0.norm.mono' (h0.ofReal.aestronglyMeasurable.mul (by fun_prop)) (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, show Complex.I * (ξ : ℂ) * (t : ℂ) =
      ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2_int : Integrable fun t : ℝ ↦
      (tanhTail (Real.pi * t / (2 * β)) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    have hbase : Integrable fun t : ℝ ↦ tanhTail (Real.pi * t / (2 * β)) := by
      refine (integrable_tanhTail.comp_mul_left' ha_pos.ne').congr (.of_forall fun t ↦ ?_)
      dsimp only [Function.comp_apply]; congr 1; ring
    refine hbase.norm.mono' (hbase.ofReal.aestronglyMeasurable.mul (by fun_prop))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_real, show Complex.I * (ξ : ℂ) * (t : ℂ) =
      ((ξ * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h3_int : Integrable fun t : ℝ ↦
      (tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    have hshift := h2_int.comp_sub_right D
    have hmul := hshift.const_mul (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)))
    refine hmul.congr (.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [show Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
        ((tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * ((t - D : ℝ) : ℂ))) =
        (tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) * ((t - D : ℝ) : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hae : (fun t : ℝ ↦
        (phiKernel β D t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =ᵐ[volume]
      fun t : ℝ ↦
        ((((Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) -
          (tanhTail (Real.pi * t / (2 * β)) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) +
          (tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) :=
    (phiKernel_ae_eq hβ hD).mono fun t ht ↦ by dsimp only; rw [ht]; push_cast; ring
  rw [show (∫ t : ℝ, (phiKernel β D t : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ∫ t : ℝ, ((((Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) -
        (tanhTail (Real.pi * t / (2 * β)) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) +
        (tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) from integral_congr_ae hae,
    integral_add
      (f := fun t : ℝ ↦
        (((Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) -
          (tanhTail (Real.pi * t / (2 * β)) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))
      (g := fun t : ℝ ↦
        (tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)))
      (h1_int.sub h2_int) h3_int,
    integral_sub h1_int h2_int]
  have hI3 : ∫ t : ℝ, (tanhTail (Real.pi * (t - D) / (2 * β)) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
        ∫ t : ℝ, (tanhTail (Real.pi * t / (2 * β)) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    rw [← integral_const_mul, ← integral_add_right_eq_self _ D]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [add_sub_cancel_right,
      show Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
          ((tanhTail (Real.pi * t / (2 * β)) : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
        (tanhTail (Real.pi * t / (2 * β)) : ℂ) *
          (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) by ring, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hI1 : ∫ t : ℝ, (((Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      ∫ t in (0 : ℝ)..D, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) := by
    have heq : (fun t : ℝ ↦ (((Icc 0 D).indicator (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
        (Icc 0 D).indicator (fun t : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) :=
      funext fun t ↦ by by_cases ht : t ∈ Icc 0 D <;> simp [ht]
    rw [heq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hD]
  rw [hI1, hI3]
  by_cases hξ : ξ = 0
  · subst hξ
    simp [intervalIntegral.integral_const, Complex.real_smul]
  · simp only [hξ, ↓reduceIte]
    have hI1_val : ∫ t in (0 : ℝ)..D, Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
        (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) - 1) / (Complex.I * (ξ : ℂ)) := by
      have hden : Complex.I * (ξ : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hξ)
      have hderiv : ∀ t ∈ Set.uIcc 0 D,
          HasDerivAt (fun x : ℝ ↦ Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)) /
              (Complex.I * (ξ : ℂ)))
            (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) t := fun t _ ↦ by
        have h0 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (ξ : ℂ) * (x : ℂ)) (Complex.I * (ξ : ℂ)) t :=
          by simpa using h0.const_mul (Complex.I * (ξ : ℂ))
        exact (h1.cexp.div_const (Complex.I * (ξ : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hden)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable 0 D)]
      simp [sub_div]
    have hI2_val : ∫ t : ℝ, (tanhTail (Real.pi * t / (2 * β)) : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
        (β : ℂ) / (Complex.I * (Real.sinh (β * ξ) : ℂ)) - 1 / (Complex.I * (ξ : ℂ)) := by
      set a : ℝ := Real.pi / (2 * β)
      set η : ℝ := 2 * β * ξ / Real.pi
      have hη : η ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hβ.ne') hξ)
        Real.pi_ne_zero
      have hcomp := Measure.integral_comp_mul_left
        (g := fun u : ℝ ↦ (tanhTail u : ℂ) * Complex.exp (Complex.I * (η : ℂ) * (u : ℂ))) a
      rw [abs_of_pos (inv_pos.mpr ha_pos), Complex.real_smul] at hcomp
      have heq : (fun t : ℝ ↦ (tanhTail (Real.pi * t / (2 * β)) : ℂ) *
            Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
          fun t : ℝ ↦ (tanhTail (a * t) : ℂ) *
            Complex.exp (Complex.I * (η : ℂ) * ((a * t : ℝ) : ℂ)) := funext fun t ↦ by
        have h1 : a * t = Real.pi * t / (2 * β) := by dsimp [a]; ring
        have h2 : η * (a * t) = ξ * t := by
          dsimp [a, η]; field_simp [Real.pi_ne_zero, hβ.ne']
        rw [h1]; congr 2
        have h2C : (η : ℂ) * ((Real.pi * t / (2 * β) : ℝ) : ℂ) = (ξ : ℂ) * (t : ℂ) := by
          exact_mod_cast (h1 ▸ h2)
        rw [mul_assoc, ← h2C, ← mul_assoc]
      rw [heq, hcomp, integral_tanhTail_mul_exp hη,
        show Real.pi * η / 2 = β * ξ by dsimp [η]; field_simp [Real.pi_ne_zero]]
      have hshC : (Real.sinh (β * ξ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero hβ.ne' hξ))
      have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
      have ha_inv : ((a⁻¹ : ℝ) : ℂ) = ((2 * β / Real.pi : ℝ) : ℂ) := by
        dsimp [a]; rw [inv_div]
      rw [ha_inv]
      have hreal : (2 * β / Real.pi) * (1 / η - Real.pi / (2 * Real.sinh (β * ξ))) =
          1 / ξ - β / Real.sinh (β * ξ) := by
        dsimp [η]
        have hshR : Real.sinh (β * ξ) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero hβ.ne' hξ)
        field_simp [Real.pi_ne_zero, hβ.ne', hξ, hshR]
      rw [show ((2 * β / Real.pi : ℝ) : ℂ) *
          (Complex.I * ((1 / η - Real.pi / (2 * Real.sinh (β * ξ)) : ℝ) : ℂ)) =
          Complex.I * (((2 * β / Real.pi) * (1 / η - Real.pi / (2 * Real.sinh (β * ξ))) : ℝ) : ℂ)
        by push_cast; ring, hreal]
      have h1ξ : ((1 / ξ : ℝ) : ℂ) = 1 / (ξ : ℂ) := by rw [Complex.ofReal_div, Complex.ofReal_one]
      have hβsh : ((β / Real.sinh (β * ξ) : ℝ) : ℂ) = (β : ℂ) / (Real.sinh (β * ξ) : ℂ) := by
        rw [Complex.ofReal_div]
      rw [Complex.ofReal_sub, h1ξ, hβsh]
      field_simp [Complex.I_ne_zero, hshC, hξC]
      linear_combination ((Real.sinh (β * ξ) : ℂ) - (β : ℂ) * (ξ : ℂ)) * Complex.I_sq
    rw [hI1_val, hI2_val]
    have hshC : (Real.sinh (β * ξ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr (mul_ne_zero hβ.ne' hξ))
    have hξC : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    field_simp [Complex.I_ne_zero, hshC, hξC]; ring

/-- Exact Fourier transform of the shifted endpoint kernel
$(2 \cosh(\pi (t - D) / (2\beta)))^{-1}$ over $\mathbb{R}$. -/
theorem integral_inv_two_cosh_shift_mul_exp {β : ℝ} (hβ : 0 < β) (D ξ : ℝ) :
    ∫ t : ℝ, ((2 * Real.cosh (Real.pi * (t - D) / (2 * β)))⁻¹ : ℂ) *
        Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
      Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) * ((β / Real.cosh (β * ξ) : ℝ) : ℂ) := by
  rw [← integral_inv_two_cosh_scaled_mul_exp hβ ξ, ← integral_const_mul,
    ← integral_add_right_eq_self _ D]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [add_sub_cancel_right,
    show Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
        (((2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹ : ℂ) *
          Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) =
      ((2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹ : ℂ) *
        (Complex.exp (Complex.I * (ξ : ℂ) * (D : ℂ)) *
          Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) by ring, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Global $L^1(\mathbb{R})$ integrability of $(2 \cosh(\pi t / (2\beta)))^{-1}$. -/
theorem integrable_inv_two_cosh_scaled {β : ℝ} (hβ : 0 < β) :
    Integrable fun t : ℝ ↦ (2 * Real.cosh (Real.pi * t / (2 * β)))⁻¹ := by
  have ha : Real.pi / (2 * β) ≠ 0 := (by positivity : (0 : ℝ) < Real.pi / (2 * β)).ne'
  refine (integrable_inv_two_cosh.comp_mul_left' ha).congr (.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]; congr 3; ring

end AnalyticNumberTheory
