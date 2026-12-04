module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fractional Correlation Kernel, Spectral Density, and Damped Incomplete-Gamma Integrals

This module develops the real-analytic and measure-theoretic kernel calculus underlying fractional
Brownian motion and fractional Ornstein–Uhlenbeck dynamics in the persistent Hurst regime
`1 / 2 < H`, proved unconditionally under standard Lean axioms:

1. **Singular fractional correlation kernel (`PaperLib.ProbabilityTheory.fbmPhi`)**: symmetry,
   vanishing at `H = 1 / 2` and along the diagonal (`H ≠ 1`), constant reduction `fbmPhi 1 = 1`,
   translation, reflection, and power-law scaling, strict positivity off the diagonal for
   `1 / 2 < H` versus strict negativity off the diagonal in the anti-persistent regime
   `0 < H < 1 / 2`, compact interval integrability for `1 / 2 < H`, and non-integrability across
   the diagonal for `0 < H < 1 / 2`.
2. **Fractional shift profile (`PaperLib.ProbabilityTheory.fbmShiftProfile`) and covariance
   reproduction**: explicit piecewise and signed-power formulas for `∫ u in 0..t, fbmPhi H r u`,
   the diagonal identity `∫ s in 0..t, fbmPhi H t s = H * t ^ (2 * H - 1)`, joint continuity and
   strict monotonicity on `ℝ`, the covariance increment formula
   `fbmCov H b t - fbmCov H a t = ∫ r in a..b, fbmShiftProfile H r t`, and the double-integral
   reproducing bridge `∫ u in 0..s, ∫ v in 0..t, fbmPhi H u v = fbmCov H s t`.
3. **Fractional Gaussian noise spectral density (`PaperLib.ProbabilityTheory.fgnSpectralDensity`)**:
   evenness, white-noise reduction `fgnSpectralDensity (1 / 2) ω = 1 / (2 * π)`, strict positivity
   for `0 < H < 1` and `ω ≠ 0`, boundary vanishing at `H = 0`, `H = 1`, and `ω = 0` (`H ≠ 1 / 2`),
   and homogeneous scaling.
4. **Upper incomplete-Gamma memory integrals and damped double integral**: the incomplete-Gamma
   complement helper `PaperLib.Real.gamma_sub_upperIncompleteGamma_eq_integral`, evaluation of the
   damped memory integral `∫ s in 0..t, exp (-α * (t - s)) * fbmPhi H t s` in terms of
   `Real.upperIncompleteGamma` and `TauCeti.lowerIncompleteGamma`, exponential factorization and
   Fubini triangular symmetry reduction of `fbmDampedDoubleIntegral`, strict positivity on
   `(0, ∞)`, and the everywhere differentiable Leibniz linear ODE
   `hasDerivAt_fbmDampedDoubleIntegral`.

## Main definitions

* `PaperLib.ProbabilityTheory.fbmPhi`: singular fractional correlation kernel
  `H * (2 * H - 1) * |t - s| ^ (2 * H - 2)`.
* `PaperLib.ProbabilityTheory.fbmShiftProfile`: fractional shift profile
  `∫ u in (0 : ℝ)..t, fbmPhi H r u` anchored at `r`.
* `PaperLib.ProbabilityTheory.fgnSpectralDensity`: fractional Gaussian noise power spectral density
  `H * Γ(2 * H) * sin (H * π) / π * |ω| ^ (1 - 2 * H)`.
* `PaperLib.ProbabilityTheory.fbmDampedDoubleIntegral`: damped double fractional integral
  `∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, exp (-α * (t - u)) * exp (-α * (t - v)) * fbmPhi H u v`.

## Main results

* `PaperLib.ProbabilityTheory.fbmPhi_symm`, `PaperLib.ProbabilityTheory.fbmPhi_self`,
  `PaperLib.ProbabilityTheory.fbmPhi_half`, `PaperLib.ProbabilityTheory.fbmPhi_inv_two`,
  `PaperLib.ProbabilityTheory.fbmPhi_one`, `PaperLib.ProbabilityTheory.fbmPhi_nonneg`,
  `PaperLib.ProbabilityTheory.fbmPhi_pos`, `PaperLib.ProbabilityTheory.fbmPhi_neg`: singular
  fractional correlation kernel and Hurst sign dichotomy.
* `PaperLib.ProbabilityTheory.intervalIntegrable_fbmPhi_right`,
  `PaperLib.ProbabilityTheory.intervalIntegrable_fbmPhi_left`,
  `PaperLib.ProbabilityTheory.integrableOn_fbmPhi_Icc`,
  `PaperLib.ProbabilityTheory.not_integrableOn_fbmPhi_Icc_of_lt_half`: compact-interval
  integrability for `1 / 2 < H` and sharpness below `1 / 2`.
* `PaperLib.ProbabilityTheory.fbmShiftProfile_eq`,
  `PaperLib.ProbabilityTheory.fbmShiftProfile_of_le`,
  `PaperLib.ProbabilityTheory.fbmShiftProfile_of_ge`,
  `PaperLib.ProbabilityTheory.integral_fbmPhi_self_right`,
  `PaperLib.ProbabilityTheory.strictMono_fbmShiftProfile`,
  `PaperLib.ProbabilityTheory.fbmCov_sub_fbmCov_eq_integral_fbmShiftProfile`,
  `PaperLib.ProbabilityTheory.integral_integral_fbmPhi_eq_fbmCov`: shift profile, monotonicity, and
  double-integral reproducing identities.
* `PaperLib.ProbabilityTheory.fgnSpectralDensity_half`,
  `PaperLib.ProbabilityTheory.fgnSpectralDensity_inv_two`,
  `PaperLib.ProbabilityTheory.fgnSpectralDensity_pos`,
  `PaperLib.ProbabilityTheory.fgnSpectralDensity_mul`: fractional Gaussian noise power spectral
  density.
* `PaperLib.Real.gamma_sub_upperIncompleteGamma_eq_integral`,
  `PaperLib.ProbabilityTheory.integral_exp_neg_mul_fbmPhi`,
  `PaperLib.ProbabilityTheory.fbmDampedDoubleIntegral_eq_two_mul_triangular`,
  `PaperLib.ProbabilityTheory.fbmDampedDoubleIntegral_pos`,
  `PaperLib.ProbabilityTheory.hasDerivAt_fbmDampedDoubleIntegral`: incomplete-Gamma damped memory
  integral, triangular symmetry reduction, and Leibniz linear differential equation.

## References

* B. B. Mandelbrot and J. W. Van Ness, *Fractional Brownian motions, fractional noises and
  applications*, SIAM Review 10(4) (1968), 422–437, doi:10.1137/1010093.
* T. E. Duncan, Y. Hu, and B. Pasik-Duncan, *Stochastic calculus for fractional Brownian motion
  I. Theory*, SIAM Journal on Control and Optimization 38(2) (2000), 582–612,
  doi:10.1137/s036301299834171x.
* Y. S. Mishura, *Stochastic Calculus for Fractional Brownian Motion and Related Processes*,
  Springer, 2008, doi:10.1007/978-3-540-75873-0.
* D. Nualart, *The Malliavin Calculus and Related Topics*, Springer, 2006,
  doi:10.1007/3-540-28329-3.

## Tags

fractional calculus, fractional Brownian motion, correlation kernel, spectral density,
incomplete Gamma function, Leibniz rule
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Interval NNReal Real Topology

/-- Complement integral identity for the upper incomplete Gamma function: for `0 < a` and `0 ≤ z`,
`Real.Gamma a - Real.upperIncompleteGamma a z = ∫ u in 0..z, u ^ (a - 1) * Real.exp (-u)`. -/
theorem PaperLib.Real.gamma_sub_upperIncompleteGamma_eq_integral {a z : ℝ} (ha : 0 < a)
    (hz : 0 ≤ z) :
    Real.Gamma a - Real.upperIncompleteGamma a z =
      ∫ u in (0 : ℝ)..z, u ^ (a - 1) * Real.exp (-u) := by
  rw [Real.upperIncompleteGamma_eq_gamma_sub ha z, sub_sub_cancel,
    TauCeti.lowerIncompleteGamma_eq_integral hz]

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Singular fractional correlation kernel -/

section FbmPhi

/-- The **singular fractional correlation kernel** with Hurst exponent `H : ℝ`:
`fbmPhi H t s = H * (2 * H - 1) * |t - s| ^ (2 * H - 2)`. -/
noncomputable def fbmPhi (H t s : ℝ) : ℝ := H * (2 * H - 1) * |t - s| ^ (2 * H - 2)

/-- Definitional expansion of `fbmPhi`. -/
theorem fbmPhi_def (H : ℝ) : fbmPhi H = fun t s : ℝ ↦ H * (2 * H - 1) * |t - s| ^ (2 * H - 2) :=
  by rfl

/-- Pointwise evaluation formula for `fbmPhi`. -/
@[grind =]
theorem fbmPhi_apply (H t s : ℝ) :
    fbmPhi H t s = H * (2 * H - 1) * |t - s| ^ (2 * H - 2) := by rfl

/-- Symmetry of the fractional correlation kernel: `fbmPhi H t s = fbmPhi H s t`. -/
theorem fbmPhi_symm (H t s : ℝ) : fbmPhi H t s = fbmPhi H s t := by
  rw [fbmPhi_apply, fbmPhi_apply, abs_sub_comm]

/-- Diagonal vanishing of `fbmPhi`: for `H ≠ 1`, `fbmPhi H t t = 0`. -/
@[simp, grind =]
theorem fbmPhi_self {H : ℝ} (hH : H ≠ 1) (t : ℝ) : fbmPhi H t t = 0 := by
  rw [fbmPhi_apply, sub_self, abs_zero, Real.zero_rpow (fun h ↦ hH (by linarith)), mul_zero]

/-- At the Brownian Hurst exponent `H = 1 / 2`, `fbmPhi (1 / 2)` vanishes identically. -/
@[grind =]
theorem fbmPhi_half (t s : ℝ) : fbmPhi (1 / 2) t s = 0 := by rw [fbmPhi_apply]; norm_num

/-- Simp normal-form companion of `fbmPhi_half` at `2⁻¹`. -/
@[simp]
theorem fbmPhi_inv_two (t s : ℝ) : fbmPhi 2⁻¹ t s = 0 := by rw [fbmPhi_apply]; norm_num

/-- At `H = 0`, `fbmPhi 0` vanishes identically. -/
@[simp, grind =]
theorem fbmPhi_zero (t s : ℝ) : fbmPhi 0 t s = 0 := by rw [fbmPhi_apply, zero_mul, zero_mul]

/-- At `H = 1`, `fbmPhi 1` is identically `1` (showing sharpness of `H ≠ 1` in `fbmPhi_self`). -/
@[simp, grind =]
theorem fbmPhi_one (t s : ℝ) : fbmPhi 1 t s = 1 := by
  rw [fbmPhi_apply, show (2 : ℝ) * 1 - 2 = 0 by norm_num, Real.rpow_zero]; norm_num

/-- Right translation invariance of `fbmPhi`. -/
theorem fbmPhi_add_right (H t s c : ℝ) : fbmPhi H (t + c) (s + c) = fbmPhi H t s := by
  rw [fbmPhi_apply, fbmPhi_apply, add_sub_add_right_eq_sub]

/-- Left translation invariance of `fbmPhi`. -/
theorem fbmPhi_add_left (H c t s : ℝ) : fbmPhi H (c + t) (c + s) = fbmPhi H t s := by
  rw [fbmPhi_apply, fbmPhi_apply, add_sub_add_left_eq_sub]

/-- Difference reduction `fbmPhi H (t - s) 0 = fbmPhi H t s`. -/
theorem fbmPhi_sub_zero (H t s : ℝ) : fbmPhi H (t - s) 0 = fbmPhi H t s := by
  rw [fbmPhi_apply, fbmPhi_apply, sub_zero]

/-- Reflection invariance `fbmPhi H (-t) (-s) = fbmPhi H t s`. -/
theorem fbmPhi_neg_neg (H t s : ℝ) : fbmPhi H (-t) (-s) = fbmPhi H t s := by
  rw [fbmPhi_apply, fbmPhi_apply, neg_sub_neg, abs_sub_comm]

/-- Homogeneous scaling `fbmPhi H (c * t) (c * s) = |c| ^ (2 * H - 2) * fbmPhi H t s`. -/
theorem fbmPhi_mul (H c t s : ℝ) :
    fbmPhi H (c * t) (c * s) = |c| ^ (2 * H - 2) * fbmPhi H t s := by
  rw [fbmPhi_apply, fbmPhi_apply, ← mul_sub, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg (t - s))]
  ring

/-- Nonnegativity of `fbmPhi H` throughout `1 / 2 ≤ H`. -/
theorem fbmPhi_nonneg {H : ℝ} (hH : 1 / 2 ≤ H) (t s : ℝ) : 0 ≤ fbmPhi H t s :=
  mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Strict off-diagonal positivity of `fbmPhi H` in the persistent regime `1 / 2 < H`. -/
theorem fbmPhi_pos {H t s : ℝ} (hH : 1 / 2 < H) (hts : t ≠ s) : 0 < fbmPhi H t s :=
  mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (abs_sub_pos.mpr hts) _)

/-- Strict off-diagonal negativity of `fbmPhi H` in the anti-persistent regime `0 < H < 1 / 2`. -/
theorem fbmPhi_neg {H t s : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2) (hts : t ≠ s) :
    fbmPhi H t s < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hH0 (by linarith))
    (Real.rpow_pos_of_pos (abs_sub_pos.mpr hts) _)

/-- Joint Borel measurability of `fbmPhi H` on `ℝ × ℝ`. -/
@[fun_prop]
theorem measurable_fbmPhi_uncurry (H : ℝ) : Measurable (Function.uncurry (fbmPhi H)) := by
  change Measurable fun p : ℝ × ℝ ↦ H * (2 * H - 1) * |p.1 - p.2| ^ (2 * H - 2); fun_prop

/-- Measurability of the right section `s ↦ fbmPhi H t s`. -/
@[fun_prop]
theorem measurable_fbmPhi_right (H t : ℝ) : Measurable (fbmPhi H t) := by rw [fbmPhi_def]; fun_prop

/-- Measurability of the left section `t ↦ fbmPhi H t s`. -/
@[fun_prop]
theorem measurable_fbmPhi_left (H s : ℝ) : Measurable (fun t ↦ fbmPhi H t s) := by
  change Measurable fun t : ℝ ↦ H * (2 * H - 1) * |t - s| ^ (2 * H - 2); fun_prop

end FbmPhi

/-! ### Compact-interval integrability and sharpness -/

section Integrability

private lemma intervalIntegrable_abs_rpow {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ p) volume a b := by
  have hzero : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ |x| ^ p) volume 0 c := fun c ↦ by
    have hnn : ∀ d : ℝ, 0 ≤ d → IntervalIntegrable (fun x : ℝ ↦ |x| ^ p) volume 0 d :=
      fun d hd ↦ by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hd]
        refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hd).mp
          (intervalIntegral.intervalIntegrable_rpow' hp)).congr_fun ?_ measurableSet_Ioc
        intro x hx; dsimp only; rw [abs_of_pos hx.1]
    rcases le_total 0 c with hc | hc
    · exact hnn c hc
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      simpa only [abs_neg] using hnn (-c) (neg_nonneg.mpr hc)
  exact (hzero a).symm.trans (hzero b)

/-- For `1 / 2 < H` and any `t, a, b : ℝ`, the section `s ↦ fbmPhi H t s` is interval-integrable
from `a` to `b`. -/
theorem intervalIntegrable_fbmPhi_right {H : ℝ} (hH : 1 / 2 < H) (t a b : ℝ) :
    IntervalIntegrable (fbmPhi H t) volume a b := by
  have hsub : IntervalIntegrable (fun s : ℝ ↦ |s - t| ^ (2 * H - 2)) volume a b := by
    simpa using (intervalIntegrable_abs_rpow (by linarith) (a - t) (b - t)).comp_sub_right t
  refine (hsub.const_mul (H * (2 * H - 1))).congr fun s _ ↦ ?_
  simp only [fbmPhi_apply, abs_sub_comm]

/-- For `1 / 2 < H` and any `s, a, b : ℝ`, the section `t ↦ fbmPhi H t s` is interval-integrable
from `a` to `b`. -/
theorem intervalIntegrable_fbmPhi_left {H : ℝ} (hH : 1 / 2 < H) (s a b : ℝ) :
    IntervalIntegrable (fun t ↦ fbmPhi H t s) volume a b := by
  rw [show (fun t ↦ fbmPhi H t s) = fbmPhi H s from funext fun t ↦ fbmPhi_symm H t s]
  exact intervalIntegrable_fbmPhi_right hH s a b

/-- For `1 / 2 < H`, `s ↦ fbmPhi H t s` is Lebesgue integrable on `Set.Icc a b`. -/
theorem integrableOn_fbmPhi_Icc {H : ℝ} (hH : 1 / 2 < H) (t a b : ℝ) :
    IntegrableOn (fbmPhi H t) (Icc a b) := by
  rcases le_or_gt a b with hab | hab
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (intervalIntegrable_fbmPhi_right hH t a b)
  · rw [Icc_eq_empty_of_lt hab]; exact integrableOn_empty

/-- For `1 / 2 < H`, `s ↦ fbmPhi H t s` is Lebesgue integrable on `Set.Ioc a b`. -/
theorem integrableOn_fbmPhi_Ioc {H : ℝ} (hH : 1 / 2 < H) (t a b : ℝ) :
    IntegrableOn (fbmPhi H t) (Ioc a b) :=
  (integrableOn_fbmPhi_Icc hH t a b).mono_set Ioc_subset_Icc_self

/-- For `1 / 2 < H`, `s ↦ fbmPhi H t s` is Lebesgue integrable on `Set.Ioo a b`. -/
theorem integrableOn_fbmPhi_Ioo {H : ℝ} (hH : 1 / 2 < H) (t a b : ℝ) :
    IntegrableOn (fbmPhi H t) (Ioo a b) :=
  (integrableOn_fbmPhi_Icc hH t a b).mono_set Ioo_subset_Icc_self

/-- Sharpness of `1 / 2 < H` for local integrability: in the anti-persistent regime
`0 < H < 1 / 2`, `fbmPhi H t` is not integrable on any non-degenerate `[a, b]` containing `t`. -/
theorem not_integrableOn_fbmPhi_Icc_of_lt_half {H a b t : ℝ} (hH0 : 0 < H) (hH : H < 1 / 2)
    (hat : a ≤ t) (htb : t ≤ b) (hab : a < b) :
    ¬ IntegrableOn (fbmPhi H t) (Icc a b) := by
  intro hint
  have hc_ne : H * (2 * H - 1) ≠ 0 := mul_ne_zero hH0.ne' (by linarith)
  have hii := (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hint
  have hnot : ∀ {d : ℝ}, 0 < d →
      ¬ IntervalIntegrable (fun x : ℝ ↦ x ^ (2 * H - 2)) volume 0 d := fun {d} hd h ↦ by
    linarith [(intervalIntegral.integrableOn_Ioo_rpow_iff hd).mp
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).mp h)]
  rcases lt_or_eq_of_le htb with htb_lt | rfl
  · have hsub := hii.mono_set (by
      rw [uIcc_of_le htb_lt.le, uIcc_of_le hab.le]; exact Icc_subset_Icc hat le_rfl)
    have htr : IntervalIntegrable (fun x : ℝ ↦ fbmPhi H t (x + t)) volume 0 (b - t) := by
      simpa using hsub.comp_add_right t
    refine hnot (sub_pos.mpr htb_lt) ((htr.const_mul (H * (2 * H - 1))⁻¹).congr fun x hx ↦ ?_)
    rw [uIoc_of_le (sub_pos.mpr htb_lt).le] at hx
    change (H * (2 * H - 1))⁻¹ * fbmPhi H t (x + t) = x ^ (2 * H - 2)
    rw [fbmPhi_apply, inv_mul_cancel_left₀ hc_ne, show t - (x + t) = -x by ring, abs_neg,
      abs_of_pos hx.1]
  · have htr : IntervalIntegrable (fun x : ℝ ↦ fbmPhi H t (t - x)) volume 0 (t - a) := by
      simpa using hii.symm.comp_sub_left t
    refine hnot (sub_pos.mpr hab) ((htr.const_mul (H * (2 * H - 1))⁻¹).congr fun x hx ↦ ?_)
    rw [uIoc_of_le (sub_pos.mpr hab).le] at hx
    change (H * (2 * H - 1))⁻¹ * fbmPhi H t (t - x) = x ^ (2 * H - 2)
    rw [fbmPhi_apply, inv_mul_cancel_left₀ hc_ne, sub_sub_cancel, abs_of_pos hx.1]

end Integrability

/-! ### Signed-power primitives, fractional shift profile, and reproducing bridge -/

section ShiftProfileAndReproducing

private lemma sign_mul_abs_rpow_of_nonneg {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    Real.sign x * |x| ^ p = x ^ p := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [abs_zero, Real.zero_rpow hp.ne', mul_zero]
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]

private lemma sign_mul_abs_rpow_of_nonpos {p x : ℝ} (hp : 0 < p) (hx : x ≤ 0) :
    Real.sign x * |x| ^ p = -(-x) ^ p := by
  rcases hx.eq_or_lt with rfl | hneg
  · rw [abs_zero, neg_zero, Real.zero_rpow hp.ne', mul_zero, neg_zero]
  · rw [Real.sign_of_neg hneg, neg_one_mul, abs_of_neg hneg]

private lemma sign_mul_abs_rpow_neg (p x : ℝ) :
    Real.sign (-x) * |-x| ^ p = -(Real.sign x * |x| ^ p) := by
  rw [Real.sign_neg, abs_neg, neg_mul]

private lemma continuous_sign_mul_abs_rpow {p : ℝ} (hp : 0 < p) :
    Continuous (fun x : ℝ ↦ Real.sign x * |x| ^ p) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact ContinuousAt.congr ((continuous_neg.continuousAt.rpow_const (Or.inr hp.le)).neg)
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy ↦
        (sign_mul_abs_rpow_of_nonpos hp (le_of_lt hy)).symm)
  · rw [ContinuousAt, abs_zero, Real.zero_rpow hp.ne', mul_zero, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : Tendsto (fun y : ℝ ↦ |y| ^ p) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow hp.ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hp.le).continuousAt (x := (0 : ℝ))).tendsto
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hnorm
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) p)]
    rcases Real.sign_apply_eq y with hs | hs | hs <;> rw [hs]
    · simp
    · simp only [abs_zero, zero_mul]; positivity
    · simp
  · exact ContinuousAt.congr (continuousAt_id.rpow_const (Or.inl hx.ne'))
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy ↦
        (sign_mul_abs_rpow_of_nonneg hp (le_of_lt hy)).symm)

private lemma strictMono_sign_mul_abs_rpow {p : ℝ} (hp : 0 < p) :
    StrictMono (fun x : ℝ ↦ Real.sign x * |x| ^ p) := fun x y hxy ↦ by
  dsimp only
  rcases lt_or_ge x 0 with hx | hx
  · rcases le_or_gt y 0 with hy | hy
    · rw [sign_mul_abs_rpow_of_nonpos hp hx.le, sign_mul_abs_rpow_of_nonpos hp hy, neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (neg_nonneg.mpr hy) (neg_lt_neg hxy) hp
    · have h1 : Real.sign x * |x| ^ p < 0 := by
        rw [sign_mul_abs_rpow_of_nonpos hp hx.le, Left.neg_neg_iff]
        exact Real.rpow_pos_of_pos (neg_pos.mpr hx) p
      have h2 : 0 < Real.sign y * |y| ^ p := by
        rw [sign_mul_abs_rpow_of_nonneg hp hy.le]; exact Real.rpow_pos_of_pos hy p
      exact h1.trans h2
  · rw [sign_mul_abs_rpow_of_nonneg hp hx, sign_mul_abs_rpow_of_nonneg hp (hx.trans_lt hxy).le]
    exact Real.rpow_lt_rpow hx hxy hp

private lemma integral_abs_rpow_eq_sign {p : ℝ} (hp : -1 < p) (a b : ℝ) :
    ∫ x in a..b, (p + 1) * |x| ^ p =
      Real.sign b * |b| ^ (p + 1) - Real.sign a * |a| ^ (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hzero : ∀ c : ℝ, ∫ x in (0 : ℝ)..c, (p + 1) * |x| ^ p = Real.sign c * |c| ^ (p + 1) :=
    fun c ↦ by
      have hnn : ∀ d : ℝ, 0 ≤ d → ∫ x in (0 : ℝ)..d, (p + 1) * |x| ^ p = d ^ (p + 1) :=
        fun d hd ↦ by
          have hc : ∫ x in (0 : ℝ)..d, (p + 1) * |x| ^ p = (p + 1) * ∫ x in (0 : ℝ)..d, x ^ p := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x hx ↦ ?_
            rw [uIcc_of_le hd] at hx; rw [abs_of_nonneg hx.1]
          rw [hc, integral_rpow (Or.inl hp), Real.zero_rpow hp1.ne', sub_zero,
            mul_div_cancel₀ _ hp1.ne']
      rcases le_total 0 c with hc | hc
      · rw [hnn c hc, sign_mul_abs_rpow_of_nonneg hp1 hc]
      · have hcomp := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ (p + 1) * |x| ^ p)
          (a := 0) (b := -c)
        simp only [neg_zero, neg_neg, abs_neg] at hcomp
        rw [intervalIntegral.integral_symm c 0, ← hcomp, hnn (-c) (neg_nonneg.mpr hc),
          sign_mul_abs_rpow_of_nonpos hp1 hc]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_abs_rpow hp a 0).const_mul (p + 1))
    ((intervalIntegrable_abs_rpow hp 0 b).const_mul (p + 1)),
    intervalIntegral.integral_symm 0 a, hzero a, hzero b, neg_add_eq_sub]

private lemma hasDerivAt_abs_rpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ |y| ^ q) (q * Real.sign x * |x| ^ (q - 1)) x := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · refine (((hasDerivAt_neg x).rpow_const (p := q)
        (Or.inl (neg_ne_zero.mpr hx.ne))).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hx] with y hy using (abs_of_neg hy).symm ▸ rfl
    · rw [Real.sign_of_neg hx, abs_of_neg hx]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [zero_add, abs_zero, Real.zero_rpow hq0.ne', Real.zero_rpow hq1.ne', sub_zero,
      mul_zero, smul_eq_mul]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ |t| ^ (q - 1)) (𝓝 0) (𝓝 0) := by
      simpa [abs_zero, Real.zero_rpow hq1.ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hq1.le).continuousAt (x := (0 : ℝ))).tendsto
    refine tendsto_nhdsWithin_of_tendsto_nhds (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      hnorm)
    rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) q)]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [Real.zero_rpow hq1.ne']
    · refine le_of_eq ?_
      rw [← Real.rpow_neg_one |t|, ← Real.rpow_add (abs_pos.mpr ht)]; congr 1; ring
  · refine ((Real.hasDerivAt_rpow_const (x := x) (p := q)
        (Or.inl hx.ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y hy using (abs_of_pos hy).symm ▸ rfl
    · rw [Real.sign_of_pos hx, abs_of_pos hx]; ring

/-- The **fractional shift profile** anchored at `r : ℝ`:
`fbmShiftProfile H r t = ∫ u in (0 : ℝ)..t, fbmPhi H r u`. -/
noncomputable def fbmShiftProfile (H r t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, fbmPhi H r u

/-- Definitional expansion of `fbmShiftProfile`. -/
theorem fbmShiftProfile_def (H : ℝ) :
    fbmShiftProfile H = fun r t : ℝ ↦ ∫ u in (0 : ℝ)..t, fbmPhi H r u := by rfl

/-- Pointwise evaluation formula for `fbmShiftProfile`. -/
@[grind =]
theorem fbmShiftProfile_apply (H r t : ℝ) :
    fbmShiftProfile H r t = ∫ u in (0 : ℝ)..t, fbmPhi H r u := by rfl

/-- Right boundary value `fbmShiftProfile H r 0 = 0`. -/
@[simp, grind =]
theorem fbmShiftProfile_zero_right (H r : ℝ) : fbmShiftProfile H r 0 = 0 := by
  rw [fbmShiftProfile_apply, intervalIntegral.integral_same]

/-- At `H = 1 / 2`, `fbmShiftProfile (1 / 2)` vanishes identically. -/
@[grind =]
theorem fbmShiftProfile_half (r t : ℝ) : fbmShiftProfile (1 / 2) r t = 0 := by
  simp [fbmShiftProfile_apply]

/-- Simp normal-form companion of `fbmShiftProfile_half` at `2⁻¹`. -/
@[simp]
theorem fbmShiftProfile_inv_two (r t : ℝ) : fbmShiftProfile 2⁻¹ r t = 0 := by
  simp [fbmShiftProfile_apply]

/-- Increment identity `fbmShiftProfile H r b - fbmShiftProfile H r a = ∫ u in a..b, fbmPhi H r u`
for `1 / 2 < H`. -/
theorem fbmShiftProfile_sub_eq_integral {H : ℝ} (hH : 1 / 2 < H) (r a b : ℝ) :
    fbmShiftProfile H r b - fbmShiftProfile H r a = ∫ u in a..b, fbmPhi H r u :=
  intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_fbmPhi_right hH r 0 b) (intervalIntegrable_fbmPhi_right hH r 0 a)

/-- Unified signed-power closed form of `fbmShiftProfile` for `1 / 2 < H` and all `r, t : ℝ`. -/
theorem fbmShiftProfile_eq {H : ℝ} (hH : 1 / 2 < H) (r t : ℝ) :
    fbmShiftProfile H r t =
      H * (Real.sign r * |r| ^ (2 * H - 1) + Real.sign (t - r) * |t - r| ^ (2 * H - 1)) := by
  have hcomp := intervalIntegral.integral_comp_sub_right
    (fun x : ℝ ↦ ((2 * H - 2) + 1) * |x| ^ (2 * H - 2)) r (a := 0) (b := t)
  rw [zero_sub] at hcomp
  have hchg : ∫ u in (0 : ℝ)..t, fbmPhi H r u =
      H * ∫ x in (-r)..(t - r), ((2 * H - 2) + 1) * |x| ^ (2 * H - 2) := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [fbmPhi_apply, abs_sub_comm]; ring
  rw [fbmShiftProfile_apply, hchg, integral_abs_rpow_eq_sign (by linarith) (-r) (t - r),
    show (2 * H - 2) + 1 = 2 * H - 1 by ring, sign_mul_abs_rpow_neg]
  ring

/-- Signed-power formula for `fbmShiftProfile H r t` when `1 / 2 < H` and `0 ≤ r`. -/
theorem fbmShiftProfile_eq_of_nonneg_left {H r : ℝ} (hH : 1 / 2 < H) (hr : 0 ≤ r) (t : ℝ) :
    fbmShiftProfile H r t =
      H * (r ^ (2 * H - 1) + Real.sign (t - r) * |t - r| ^ (2 * H - 1)) := by
  rw [fbmShiftProfile_eq hH r t, sign_mul_abs_rpow_of_nonneg (by linarith) hr]

/-- Closed form of `fbmShiftProfile H r t` in the pre-anchor regime `0 ≤ t ≤ r` (`1 / 2 < H`). -/
theorem fbmShiftProfile_of_le {H r t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) (htr : t ≤ r) :
    fbmShiftProfile H r t = H * (r ^ (2 * H - 1) - (r - t) ^ (2 * H - 1)) := by
  rw [fbmShiftProfile_eq_of_nonneg_left hH (ht.trans htr) t,
    sign_mul_abs_rpow_of_nonpos (by linarith) (sub_nonpos.mpr htr), neg_sub]
  ring

/-- Closed form of `fbmShiftProfile H r t` in the post-anchor regime `0 ≤ r ≤ t` (`1 / 2 < H`). -/
theorem fbmShiftProfile_of_ge {H r t : ℝ} (hH : 1 / 2 < H) (hr : 0 ≤ r) (hrt : r ≤ t) :
    fbmShiftProfile H r t = H * (r ^ (2 * H - 1) + (t - r) ^ (2 * H - 1)) := by
  rw [fbmShiftProfile_eq_of_nonneg_left hH hr t,
    sign_mul_abs_rpow_of_nonneg (by linarith) (sub_nonneg.mpr hrt)]

/-- Anchor-at-zero specialization: for `1 / 2 < H` and `0 ≤ t`,
`fbmShiftProfile H 0 t = H * t ^ (2 * H - 1)`. -/
theorem fbmShiftProfile_zero_left {H t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) :
    fbmShiftProfile H 0 t = H * t ^ (2 * H - 1) := by
  rw [fbmShiftProfile_of_ge hH le_rfl ht, Real.zero_rpow (by linarith), zero_add, sub_zero]

/-- Diagonal boundary integral: for `1 / 2 < H` and `0 ≤ t`,
`∫ s in (0 : ℝ)..t, fbmPhi H t s = H * t ^ (2 * H - 1)`. -/
@[grind =]
theorem integral_fbmPhi_self_right {H t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, fbmPhi H t s) = H * t ^ (2 * H - 1) := by
  simpa only [fbmShiftProfile_apply, sub_self, Real.zero_rpow (by linarith : 2 * H - 1 ≠ 0),
    add_zero] using fbmShiftProfile_of_ge hH ht le_rfl

/-- Diagonal value `fbmShiftProfile H t t = H * t ^ (2 * H - 1)` for `1 / 2 < H` and `0 ≤ t`. -/
@[grind =]
theorem fbmShiftProfile_self {H t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) :
    fbmShiftProfile H t t = H * t ^ (2 * H - 1) :=
  integral_fbmPhi_self_right hH ht

/-- Set-integral form of `integral_fbmPhi_self_right` over `Set.Ioc 0 t` (`1 / 2 < H`, `0 ≤ t`). -/
theorem setIntegral_fbmPhi_self_Ioc {H t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) :
    (∫ s in Ioc (0 : ℝ) t, fbmPhi H t s) = H * t ^ (2 * H - 1) := by
  rw [← intervalIntegral.integral_of_le ht, integral_fbmPhi_self_right hH ht]

/-- Set-integral form of `integral_fbmPhi_self_right` over `Set.Icc 0 t` (`1 / 2 < H`, `0 ≤ t`). -/
theorem setIntegral_fbmPhi_self_Icc {H t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) :
    (∫ s in Icc (0 : ℝ) t, fbmPhi H t s) = H * t ^ (2 * H - 1) := by
  rw [integral_Icc_eq_integral_Ioc, setIntegral_fbmPhi_self_Ioc hH ht]

/-- Joint continuity of `(r, t) ↦ fbmShiftProfile H r t` on `ℝ × ℝ` for `1 / 2 < H`. -/
theorem continuous_fbmShiftProfile_uncurry {H : ℝ} (hH : 1 / 2 < H) :
    Continuous (Function.uncurry (fbmShiftProfile H)) := by
  have hp : 0 < 2 * H - 1 := by linarith
  have hfun : Function.uncurry (fbmShiftProfile H) =
      fun p : ℝ × ℝ ↦ H * ((fun x ↦ Real.sign x * |x| ^ (2 * H - 1)) p.1 +
        (fun x ↦ Real.sign x * |x| ^ (2 * H - 1)) (p.2 - p.1)) := by
    ext ⟨r, t⟩; exact fbmShiftProfile_eq hH r t
  rw [hfun]
  exact continuous_const.mul (((continuous_sign_mul_abs_rpow hp).comp continuous_fst).add
    ((continuous_sign_mul_abs_rpow hp).comp (continuous_snd.sub continuous_fst)))

/-- Continuity of `t ↦ fbmShiftProfile H r t` on `ℝ` for `1 / 2 < H`. -/
theorem continuous_fbmShiftProfile_right {H : ℝ} (hH : 1 / 2 < H) (r : ℝ) :
    Continuous (fbmShiftProfile H r) :=
  (continuous_fbmShiftProfile_uncurry hH).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `t ↦ fbmShiftProfile H r t` on `Set.Ici 0` for `1 / 2 < H`. -/
theorem continuousOn_fbmShiftProfile_Ici {H : ℝ} (hH : 1 / 2 < H) (r : ℝ) :
    ContinuousOn (fbmShiftProfile H r) (Ici 0) :=
  (continuous_fbmShiftProfile_right hH r).continuousOn

/-- Continuity of `r ↦ fbmShiftProfile H r t` on `ℝ` for `1 / 2 < H`. -/
theorem continuous_fbmShiftProfile_left {H : ℝ} (hH : 1 / 2 < H) (t : ℝ) :
    Continuous (fun r ↦ fbmShiftProfile H r t) :=
  (continuous_fbmShiftProfile_uncurry hH).comp (continuous_id.prodMk continuous_const)

/-- Strict monotonicity of `t ↦ fbmShiftProfile H r t` on `ℝ` for `1 / 2 < H`. -/
theorem strictMono_fbmShiftProfile {H : ℝ} (hH : 1 / 2 < H) (r : ℝ) :
    StrictMono (fbmShiftProfile H r) := fun t₁ t₂ ht ↦ by
  rw [fbmShiftProfile_eq hH r t₁, fbmShiftProfile_eq hH r t₂]
  have hlt : Real.sign (t₁ - r) * |t₁ - r| ^ (2 * H - 1) <
      Real.sign (t₂ - r) * |t₂ - r| ^ (2 * H - 1) :=
    strictMono_sign_mul_abs_rpow (by linarith) (sub_lt_sub_right ht r)
  exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

/-- Strict monotonicity of `t ↦ fbmShiftProfile H r t` on `Set.Ici 0` for `1 / 2 < H`. -/
theorem strictMonoOn_fbmShiftProfile_Ici {H : ℝ} (hH : 1 / 2 < H) (r : ℝ) :
    StrictMonoOn (fbmShiftProfile H r) (Ici 0) :=
  (strictMono_fbmShiftProfile hH r).strictMonoOn _

/-- Monotonicity of `t ↦ fbmShiftProfile H r t` on `ℝ` for `1 / 2 ≤ H`. -/
theorem monotone_fbmShiftProfile {H : ℝ} (hH : 1 / 2 ≤ H) (r : ℝ) :
    Monotone (fbmShiftProfile H r) := by
  rcases hH.eq_or_lt with rfl | hH_lt
  · intro t₁ t₂ _; rw [fbmShiftProfile_half, fbmShiftProfile_half]
  · exact (strictMono_fbmShiftProfile hH_lt r).monotone

/-- Nonnegativity `0 ≤ fbmShiftProfile H r t` for `1 / 2 ≤ H` and `0 ≤ t`. -/
theorem fbmShiftProfile_nonneg {H r t : ℝ} (hH : 1 / 2 ≤ H) (ht : 0 ≤ t) :
    0 ≤ fbmShiftProfile H r t := by
  simpa only [fbmShiftProfile_zero_right] using monotone_fbmShiftProfile hH r ht

/-- Strict positivity `0 < fbmShiftProfile H r t` for `1 / 2 < H` and `0 < t`. -/
theorem fbmShiftProfile_pos {H r t : ℝ} (hH : 1 / 2 < H) (ht : 0 < t) :
    0 < fbmShiftProfile H r t := by
  simpa only [fbmShiftProfile_zero_right] using strictMono_fbmShiftProfile hH r ht

private lemma hasDerivAt_fbmCovExt {H : ℝ} (hH : 1 / 2 < H) (t u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (|x| ^ (2 * H) + t ^ (2 * H) - |t - x| ^ (2 * H)))
      (fbmShiftProfile H u t) u := by
  have hq : 1 < 2 * H := by linarith
  have h2 : HasDerivAt (fun x : ℝ ↦ |t - x| ^ (2 * H))
      (-(2 * H * Real.sign (t - u) * |t - u| ^ (2 * H - 1))) u :=
    (((hasDerivAt_abs_rpow hq (t - u)).comp u
      ((hasDerivAt_const u t).sub (hasDerivAt_id u)))).congr_deriv (by ring)
  refine ((((hasDerivAt_abs_rpow hq u).add_const (t ^ (2 * H))).sub h2).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  rw [fbmShiftProfile_eq hH u t]; ring

/-- Covariance increment representation: for `1 / 2 < H` and `a, b, t : ℝ≥0`,
`fbmCov H b t - fbmCov H a t = ∫ r in (a : ℝ)..(b : ℝ), fbmShiftProfile H r (t : ℝ)`. -/
theorem fbmCov_sub_fbmCov_eq_integral_fbmShiftProfile {H : ℝ} (hH : 1 / 2 < H) (a b t : ℝ≥0) :
    fbmCov H b t - fbmCov H a t = ∫ r in (a : ℝ)..(b : ℝ), fbmShiftProfile H r (t : ℝ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hasDerivAt_fbmCovExt hH (t : ℝ) r)
    ((continuous_fbmShiftProfile_left hH (t : ℝ)).intervalIntegrable _ _)]
  simp only [fbmCov_apply, abs_of_nonneg a.coe_nonneg, abs_of_nonneg b.coe_nonneg]

/-- Real-time double-integral reproducing formula for `1 / 2 < H` and `0 ≤ s, t`. -/
theorem integral_integral_fbmPhi_of_nonneg {H s t : ℝ} (hH : 1 / 2 < H) (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..s, ∫ v in (0 : ℝ)..t, fbmPhi H u v) =
      (1 / 2 : ℝ) * (s ^ (2 * H) + t ^ (2 * H) - |t - s| ^ (2 * H)) := by
  let snn : ℝ≥0 := ⟨s, hs⟩
  let tnn : ℝ≥0 := ⟨t, ht⟩
  have h := fbmCov_sub_fbmCov_eq_integral_fbmShiftProfile hH 0 snn tnn
  rw [fbmCov_zero_left (by linarith), sub_zero, fbmCov_apply] at h
  exact h.symm

/-- Reproducing double-integral bridge to `fbmCov`: for `1 / 2 < H` and `s, t : ℝ≥0`,
`∫ u in 0..(s : ℝ), ∫ v in 0..(t : ℝ), fbmPhi H u v = fbmCov H s t`. -/
theorem integral_integral_fbmPhi_eq_fbmCov {H : ℝ} (hH : 1 / 2 < H) (s t : ℝ≥0) :
    (∫ u in (0 : ℝ)..(s : ℝ), ∫ v in (0 : ℝ)..(t : ℝ), fbmPhi H u v) = fbmCov H s t := by
  rw [integral_integral_fbmPhi_of_nonneg hH s.coe_nonneg t.coe_nonneg, fbmCov_apply]

/-- Iterated set-integral reproducing identity over `Icc 0 s` and `Icc 0 t` (`1 / 2 < H`). -/
theorem setIntegral_setIntegral_fbmPhi_Icc_eq_fbmCov {H : ℝ} (hH : 1 / 2 < H) (s t : ℝ≥0) :
    (∫ u in Icc (0 : ℝ) (s : ℝ), ∫ v in Icc (0 : ℝ) (t : ℝ), fbmPhi H u v) = fbmCov H s t := by
  simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le t.coe_nonneg,
    ← intervalIntegral.integral_of_le s.coe_nonneg]
  exact integral_integral_fbmPhi_eq_fbmCov hH s t

end ShiftProfileAndReproducing

/-! ### Fractional Gaussian noise power spectral density -/

section SpectralDensity

/-- The **fractional Gaussian noise power spectral density** with Hurst parameter `H : ℝ`:
`fgnSpectralDensity H ω = H * Γ(2 * H) * sin (H * π) / π * |ω| ^ (1 - 2 * H)`. -/
noncomputable def fgnSpectralDensity (H ω : ℝ) : ℝ :=
  H * Real.Gamma (2 * H) * Real.sin (H * Real.pi) / Real.pi * |ω| ^ (1 - 2 * H)

/-- Definitional expansion of `fgnSpectralDensity`. -/
theorem fgnSpectralDensity_def (H : ℝ) :
    fgnSpectralDensity H = fun ω : ℝ ↦
      H * Real.Gamma (2 * H) * Real.sin (H * Real.pi) / Real.pi * |ω| ^ (1 - 2 * H) := by rfl

/-- Pointwise evaluation formula for `fgnSpectralDensity`. -/
@[grind =]
theorem fgnSpectralDensity_apply (H ω : ℝ) :
    fgnSpectralDensity H ω =
      H * Real.Gamma (2 * H) * Real.sin (H * Real.pi) / Real.pi * |ω| ^ (1 - 2 * H) := by rfl

/-- Evenness `fgnSpectralDensity H (-ω) = fgnSpectralDensity H ω`. -/
theorem fgnSpectralDensity_neg (H ω : ℝ) :
    fgnSpectralDensity H (-ω) = fgnSpectralDensity H ω := by
  rw [fgnSpectralDensity_apply, fgnSpectralDensity_apply, abs_neg]

/-- White-noise reduction at `H = 1 / 2`: `fgnSpectralDensity (1 / 2) ω = 1 / (2 * Real.pi)`. -/
@[grind =]
theorem fgnSpectralDensity_half (ω : ℝ) :
    fgnSpectralDensity (1 / 2) ω = 1 / (2 * Real.pi) := by
  rw [fgnSpectralDensity_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.Gamma_one,
    show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two, sub_self,
    Real.rpow_zero]
  ring

/-- Simp normal-form companion of `fgnSpectralDensity_half` at `2⁻¹`. -/
@[simp]
theorem fgnSpectralDensity_inv_two (ω : ℝ) :
    fgnSpectralDensity 2⁻¹ ω = (2 * Real.pi)⁻¹ := by
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, fgnSpectralDensity_half, one_div]

/-- Boundary vanishing at `H = 0`. -/
@[simp, grind =]
theorem fgnSpectralDensity_zero_left (ω : ℝ) : fgnSpectralDensity 0 ω = 0 := by
  simp [fgnSpectralDensity_apply]

/-- Boundary vanishing at `H = 1` (since `sin π = 0`). -/
@[simp, grind =]
theorem fgnSpectralDensity_one (ω : ℝ) : fgnSpectralDensity 1 ω = 0 := by
  simp [fgnSpectralDensity_apply]

/-- Zero-frequency evaluation `fgnSpectralDensity H 0 = 0` for `H ≠ 1 / 2`. -/
theorem fgnSpectralDensity_zero_right {H : ℝ} (hH : H ≠ 1 / 2) :
    fgnSpectralDensity H 0 = 0 := by
  rw [fgnSpectralDensity_apply, abs_zero, Real.zero_rpow (fun h ↦ hH (by linarith)), mul_zero]

/-- Strict positivity of `fgnSpectralDensity H ω` for `0 < H < 1` and `ω ≠ 0`. -/
theorem fgnSpectralDensity_pos {H ω : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hω : ω ≠ 0) :
    0 < fgnSpectralDensity H ω := by
  rw [fgnSpectralDensity_apply]
  exact mul_pos (div_pos (mul_pos (mul_pos hH0 (Real.Gamma_pos_of_pos (by linarith)))
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos hH0 Real.pi_pos)
      (mul_lt_of_lt_one_left Real.pi_pos hH1))) Real.pi_pos)
    (Real.rpow_pos_of_pos (abs_pos.mpr hω) _)

/-- Nonnegativity of `fgnSpectralDensity H ω` for `0 ≤ H ≤ 1` and all `ω : ℝ`. -/
theorem fgnSpectralDensity_nonneg {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1) (ω : ℝ) :
    0 ≤ fgnSpectralDensity H ω := by
  rcases hH0.eq_or_lt with rfl | hH0_lt
  · simp
  · rcases hH1.eq_or_lt with rfl | hH1_lt
    · simp
    · rcases eq_or_ne ω 0 with rfl | hω
      · by_cases hhalf : H = 1 / 2
        · subst hhalf; rw [fgnSpectralDensity_half]; positivity
        · rw [fgnSpectralDensity_zero_right hhalf]
      · exact (fgnSpectralDensity_pos hH0_lt hH1_lt hω).le

/-- Homogeneous power-law scaling:
`fgnSpectralDensity H (c * ω) = |c| ^ (1 - 2 * H) * fgnSpectralDensity H ω`. -/
theorem fgnSpectralDensity_mul (H c ω : ℝ) :
    fgnSpectralDensity H (c * ω) = |c| ^ (1 - 2 * H) * fgnSpectralDensity H ω := by
  rw [fgnSpectralDensity_apply, fgnSpectralDensity_apply, abs_mul,
    Real.mul_rpow (abs_nonneg c) (abs_nonneg ω)]
  ring

end SpectralDensity

/-! ### Damped fractional memory integrals and Leibniz differential equation -/

section DampedMemory

private lemma intervalIntegral_pos_of_contOn_pos {f : ℝ → ℝ} {a b c d : ℝ}
    (hint : IntervalIntegrable f volume a b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) (hcont : ContinuousOn f (Icc c d))
    (hpos : ∀ x ∈ Icc c d, 0 < f x) :
    0 < ∫ x in a..b, f x := by
  have hab : a ≤ b := hac.trans (hcd.le.trans hdb)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd.le) hcont
  have hsub : Ioc c d ⊆ Ioc a b := Ioc_subset_Ioc hac hdb
  have hint_ab := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint
  have hlow : (d - c) * f x₀ ≤ ∫ x in Ioc c d, f x := by
    rw [← Real.volume_real_Ioc_of_le hcd.le, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (by simp)) (hint_ab.mono_set hsub)
      measurableSet_Ioc fun x hx ↦ hx₀_min ⟨hx.1.le, hx.2⟩
  have hmono : (∫ x in Ioc c d, f x) ≤ ∫ x in Ioc a b, f x :=
    setIntegral_mono_set hint_ab
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hnn x ⟨hx.1.le, hx.2⟩)
      (Eventually.of_forall hsub)
  rw [intervalIntegral.integral_of_le hab]
  exact (mul_pos (sub_pos.mpr hcd) (hpos x₀ hx₀_mem)).trans_le (hlow.trans hmono)

private lemma intervalIntegral_zero_neg (f : ℝ → ℝ) (x : ℝ) :
    (∫ u in (0 : ℝ)..(-x), f u) = -∫ v in (0 : ℝ)..x, f (-v) := by
  have hc := intervalIntegral.integral_comp_neg f (a := 0) (b := x)
  rw [neg_zero, intervalIntegral.integral_symm 0 (-x)] at hc
  linarith [hc]

/-- Compact-interval integrability of `s ↦ exp (β * s) * fbmPhi H t s` for `1 / 2 < H`. -/
theorem intervalIntegrable_exp_mul_fbmPhi_right {H : ℝ} (hH : 1 / 2 < H) (β t a b : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (β * s) * fbmPhi H t s) volume a b :=
  (intervalIntegrable_fbmPhi_right hH t a b).continuousOn_mul (by fun_prop)

/-- Compact-interval integrability of `s ↦ exp (-α * (t - s)) * fbmPhi H t s` for `1 / 2 < H`. -/
theorem intervalIntegrable_exp_neg_mul_fbmPhi {H : ℝ} (hH : 1 / 2 < H) (α t a b : ℝ) :
    IntervalIntegrable (fun s ↦ Real.exp (-α * (t - s)) * fbmPhi H t s) volume a b :=
  (intervalIntegrable_fbmPhi_right hH t a b).continuousOn_mul (by fun_prop)

/-- Exact evaluation of the damped fractional memory integral via `Real.upperIncompleteGamma`
for `1 / 2 < H`, `0 < α`, and `0 ≤ t`. -/
theorem integral_exp_neg_mul_fbmPhi {H α t : ℝ} (hH : 1 / 2 < H) (hα : 0 < α) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s) =
      H * (2 * H - 1) * α ^ (1 - 2 * H) *
        (Real.Gamma (2 * H - 1) - Real.upperIncompleteGamma (2 * H - 1) (α * t)) := by
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun w : ℝ ↦ Real.exp (-α * w) * (H * (2 * H - 1) * |w| ^ (2 * H - 2))) t (a := 0) (b := t)
  rw [sub_self, sub_zero] at hsub
  have hinv : α ^ (2 - 2 * H) * α ^ (2 * H - 2) = 1 := by
    rw [← Real.rpow_add hα, show (2 - 2 * H) + (2 * H - 2) = 0 by ring, Real.rpow_zero]
  have hstep : (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s) =
      H * (2 * H - 1) * α ^ (2 - 2 * H) *
        ∫ w in (0 : ℝ)..t, (α * w) ^ ((2 * H - 1) - 1) * Real.exp (-(α * w)) := by
    simp_rw [fbmPhi_apply]
    rw [hsub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_le ht] at hw
    rw [abs_of_nonneg hw.1, show (2 * H - 1) - 1 = 2 * H - 2 by ring,
      Real.mul_rpow hα.le hw.1, show -(α * w) = -α * w by ring]
    linear_combination H * (2 * H - 1) * w ^ (2 * H - 2) * Real.exp (-α * w) * hinv.symm
  have hm := intervalIntegral.integral_comp_mul_left
    (fun u : ℝ ↦ u ^ ((2 * H - 1) - 1) * Real.exp (-u)) hα.ne' (a := 0) (b := t)
  rw [mul_zero] at hm
  rw [hstep, hm, smul_eq_mul,
    ← Real.gamma_sub_upperIncompleteGamma_eq_integral (by linarith) (mul_nonneg hα.le ht)]
  have hexp : α ^ (2 - 2 * H) * α⁻¹ = α ^ (1 - 2 * H) := by
    rw [← Real.rpow_neg_one α, ← Real.rpow_add hα]; congr 1; ring
  linear_combination H * (2 * H - 1) *
    (Real.Gamma (2 * H - 1) - Real.upperIncompleteGamma (2 * H - 1) (α * t)) * hexp

/-- Companion evaluation of the damped fractional memory integral in terms of
`TauCeti.lowerIncompleteGamma` (`1 / 2 < H`, `0 < α`, `0 ≤ t`). -/
theorem integral_exp_neg_mul_fbmPhi_eq_lowerIncompleteGamma {H α t : ℝ} (hH : 1 / 2 < H)
    (hα : 0 < α) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s) =
      H * (2 * H - 1) * α ^ (1 - 2 * H) * TauCeti.lowerIncompleteGamma (2 * H - 1) (α * t) := by
  rw [integral_exp_neg_mul_fbmPhi hH hα ht,
    Real.upperIncompleteGamma_eq_gamma_sub (by linarith) (α * t), sub_sub_cancel]

/-- Nonnegativity of the damped fractional memory integral for `1 / 2 ≤ H` and `0 ≤ t`. -/
theorem integral_exp_neg_mul_fbmPhi_nonneg {H α t : ℝ} (hH : 1 / 2 ≤ H) (ht : 0 ≤ t) :
    0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s :=
  intervalIntegral.integral_nonneg ht fun s _ ↦
    mul_nonneg (Real.exp_nonneg _) (fbmPhi_nonneg hH t s)

/-- Strict positivity of the damped fractional memory integral for `1 / 2 < H` and `0 < t`. -/
theorem integral_exp_neg_mul_fbmPhi_pos {H α t : ℝ} (hH : 1 / 2 < H) (ht : 0 < t) :
    0 < ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s := by
  refine intervalIntegral_pos_of_contOn_pos
    (intervalIntegrable_exp_neg_mul_fbmPhi hH α t 0 t)
    le_rfl (half_pos ht) (half_le_self ht.le)
    (fun s _ ↦ mul_nonneg (Real.exp_nonneg _) (fbmPhi_nonneg hH.le t s))
    ?_ (fun s hs ↦ mul_pos (Real.exp_pos _) (fbmPhi_pos hH (by linarith [hs.2])))
  refine ContinuousOn.mul (by fun_prop) (continuousOn_const.mul ?_)
  refine (continuous_const.sub continuous_id).abs.continuousOn.rpow_const fun s hs ↦ Or.inl ?_
  simp only [Pi.sub_apply, id_eq]; exact abs_ne_zero.mpr (by linarith [hs.2])

/-- The **damped double fractional integral** with Hurst parameter `H : ℝ` and damping rate
`α : ℝ` on `0..t`. -/
noncomputable def fbmDampedDoubleIntegral (H α t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
    Real.exp (-α * (t - u)) * Real.exp (-α * (t - v)) * fbmPhi H u v

/-- Definitional expansion of `fbmDampedDoubleIntegral`. -/
theorem fbmDampedDoubleIntegral_def (H α : ℝ) :
    fbmDampedDoubleIntegral H α = fun t : ℝ ↦
      ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (-α * (t - u)) * Real.exp (-α * (t - v)) * fbmPhi H u v := by rfl

/-- Pointwise evaluation formula for `fbmDampedDoubleIntegral`. -/
@[grind =]
theorem fbmDampedDoubleIntegral_apply (H α t : ℝ) :
    fbmDampedDoubleIntegral H α t =
      ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (-α * (t - u)) * Real.exp (-α * (t - v)) * fbmPhi H u v := by rfl

/-- Initial value `fbmDampedDoubleIntegral H α 0 = 0`. -/
@[simp, grind =]
theorem fbmDampedDoubleIntegral_zero (H α : ℝ) : fbmDampedDoubleIntegral H α 0 = 0 := by
  rw [fbmDampedDoubleIntegral_apply, intervalIntegral.integral_same]

/-- At `H = 1 / 2`, `fbmDampedDoubleIntegral (1 / 2)` vanishes identically. -/
@[grind =]
theorem fbmDampedDoubleIntegral_half (α t : ℝ) : fbmDampedDoubleIntegral (1 / 2) α t = 0 := by
  simp [fbmDampedDoubleIntegral_apply]

/-- Simp normal-form companion of `fbmDampedDoubleIntegral_half` at `2⁻¹`. -/
@[simp]
theorem fbmDampedDoubleIntegral_inv_two (α t : ℝ) : fbmDampedDoubleIntegral 2⁻¹ α t = 0 := by
  simp [fbmDampedDoubleIntegral_apply]

/-- Undamped (`α = 0`) benchmark evaluation: for `1 / 2 < H` and `0 ≤ t`,
`fbmDampedDoubleIntegral H 0 t = t ^ (2 * H)`. -/
theorem fbmDampedDoubleIntegral_zero_damp {H t : ℝ} (hH : 1 / 2 < H) (ht : 0 ≤ t) :
    fbmDampedDoubleIntegral H 0 t = t ^ (2 * H) := by
  let tnn : ℝ≥0 := ⟨t, ht⟩
  have h1 : fbmDampedDoubleIntegral H 0 t =
      ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, fbmPhi H u v := by simp [fbmDampedDoubleIntegral_apply]
  have h2 := integral_integral_fbmPhi_eq_fbmCov hH tnn tnn
  rw [fbmCov_self (by linarith)] at h2
  exact h1.trans h2

/-- Nonnegativity of `fbmDampedDoubleIntegral H α t` for `1 / 2 ≤ H` and `0 ≤ t`. -/
theorem fbmDampedDoubleIntegral_nonneg {H α t : ℝ} (hH : 1 / 2 ≤ H) (ht : 0 ≤ t) :
    0 ≤ fbmDampedDoubleIntegral H α t :=
  intervalIntegral.integral_nonneg ht fun u _ ↦
    intervalIntegral.integral_nonneg ht fun v _ ↦
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (fbmPhi_nonneg hH u v)

/-- Exponential factorization factoring `exp (-2 * α * t)` out of `fbmDampedDoubleIntegral H α t`.
-/
theorem fbmDampedDoubleIntegral_eq_exp_mul_integral (H α t : ℝ) :
    fbmDampedDoubleIntegral H α t =
      Real.exp (-2 * α * t) *
        ∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
          Real.exp (α * u) * Real.exp (α * v) * fbmPhi H u v := by
  rw [fbmDampedDoubleIntegral_apply, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

private noncomputable def dampedSlice (H α u : ℝ) : ℝ :=
  Real.exp (α * u) * ∫ v in (0 : ℝ)..u, Real.exp (α * v) * fbmPhi H u v

private lemma dampedSlice_eq_primitive (H α u : ℝ) :
    dampedSlice H α u =
      Real.exp (2 * α * u) * ∫ w in (0 : ℝ)..u, Real.exp (-α * w) * fbmPhi H w 0 := by
  rw [dampedSlice]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun w : ℝ ↦ Real.exp (-α * w) * fbmPhi H w 0) u (a := 0) (b := u)
  rw [sub_self, sub_zero] at hsub
  have hcongr : (∫ v in (0 : ℝ)..u, Real.exp (α * v) * fbmPhi H u v) =
      Real.exp (α * u) * ∫ w in (0 : ℝ)..u, Real.exp (-α * w) * fbmPhi H w 0 := by
    rw [← hsub, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun v _ ↦ by
      rw [fbmPhi_sub_zero, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hcongr, ← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma continuous_dampedSlice {H : ℝ} (hH : 1 / 2 < H) (α : ℝ) :
    Continuous (dampedSlice H α) := by
  rw [funext (dampedSlice_eq_primitive H α)]
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
  refine intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0
  exact (intervalIntegrable_exp_mul_fbmPhi_right hH (-α) 0 a b).congr fun w _ ↦ by
    rw [fbmPhi_symm, neg_mul]

private lemma dampedSlice_neg (H α x : ℝ) :
    dampedSlice H α (-x) = -dampedSlice H (-α) x := by
  rw [dampedSlice, dampedSlice,
    intervalIntegral_zero_neg (fun v ↦ Real.exp (α * v) * fbmPhi H (-x) v) x]
  have hcongr : (∫ v in (0 : ℝ)..x, Real.exp (α * -v) * fbmPhi H (-x) (-v)) =
      ∫ v in (0 : ℝ)..x, Real.exp (-α * v) * fbmPhi H x v :=
    intervalIntegral.integral_congr fun v _ ↦ by rw [fbmPhi_neg_neg, mul_neg, neg_mul]
  rw [hcongr, mul_neg, mul_neg, neg_mul]

private lemma integral_integral_exp_fbmPhi_eq_two_mul_of_nonneg {H α t : ℝ} (hH : 1 / 2 < H)
    (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, Real.exp (α * u) * Real.exp (α * v) * fbmPhi H u v) =
      2 * ∫ u in (0 : ℝ)..t, dampedSlice H α u := by
  let h : ℝ → ℝ → ℝ := fun u v ↦ Real.exp (α * u) * Real.exp (α * v) * fbmPhi H u v
  let F : ℝ → ℝ → ℝ := fun u v ↦ if v ≤ u then h u v else 0
  have hF_meas : Measurable F.uncurry := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    change Measurable fun p : ℝ × ℝ ↦ Real.exp (α * p.1) * Real.exp (α * p.2) * fbmPhi H p.1 p.2
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).measurable.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable).mul
      (measurable_fbmPhi_uncurry H)
  have h_symm : ∀ u v, h v u = h u v := fun u v ↦ by dsimp [h]; rw [fbmPhi_symm]; ring
  have h_nn : ∀ u v, 0 ≤ h u v := fun u v ↦
    mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) (fbmPhi_nonneg hH.le u v)
  have hF_nn : ∀ u v, 0 ≤ F u v := fun u v ↦ by dsimp [F]; split_ifs <;> [exact h_nn u v; rfl]
  have h_int : ∀ u a b, IntervalIntegrable (h u) volume a b := fun u a b ↦
    ((intervalIntegrable_exp_mul_fbmPhi_right hH α u a b).const_mul (Real.exp (α * u))).congr
      fun v _ ↦ by dsimp [h]; ring
  have hF_int : ∀ u a b, a ≤ b → IntervalIntegrable (F u) volume a b := fun u a b hab ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (h_int u a b)).mono'
      (hF_meas.comp measurable_prodMk_left).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
    rw [Real.norm_of_nonneg (hF_nn u v)]; dsimp [F]; split_ifs <;> [rfl; exact h_nn u v]
  have hF_swap_int : ∀ u a b, a ≤ b → IntervalIntegrable (fun v ↦ F v u) volume a b :=
    fun u a b hab ↦ by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (h_int u a b)).mono'
        (hF_meas.comp measurable_prodMk_right).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v _
      rw [Real.norm_of_nonneg (hF_nn v u)]; dsimp [F]; split_ifs <;> [rw [h_symm]; exact h_nn u v]
  have hF_lower : ∀ u ∈ Icc (0 : ℝ) t, (∫ v in (0 : ℝ)..t, F u v) = dampedSlice H α u := by
    intro u hu
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_int u 0 u hu.1) (hF_int u u t hu.2)]
    have h1 : (∫ v in (0 : ℝ)..u, F u v) = dampedSlice H α u := by
      rw [intervalIntegral.integral_of_le hu.1, dampedSlice, ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_of_le hu.1]
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        dsimp [F, h]; rw [ite_eq_left hv.2]; ring
    have h2 : (∫ v in u..t, F u v) = 0 := by
      rw [intervalIntegral.integral_of_le hu.2, setIntegral_congr_fun measurableSet_Ioc
        (g := fun _ ↦ (0 : ℝ)) (fun v hv ↦ ite_eq_right (not_le.mpr hv.1)), integral_zero]
    rw [h1, h2, add_zero]
  have hF_upper : ∀ u ∈ Icc (0 : ℝ) t, (∫ v in (0 : ℝ)..t, F v u) = ∫ v in u..t, h u v := by
    intro u hu
    rw [← intervalIntegral.integral_add_adjacent_intervals (hF_swap_int u 0 u hu.1)
      (hF_swap_int u u t hu.2)]
    have h1 : (∫ v in (0 : ℝ)..u, F v u) = 0 := by
      rw [intervalIntegral.integral_of_le hu.1, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ (0 : ℝ))
          (fun v hv ↦ ite_eq_right (not_le.mpr hv.2)), integral_zero]
    have h2 : (∫ v in u..t, F v u) = ∫ v in u..t, h u v := by
      rw [intervalIntegral.integral_of_le hu.2, intervalIntegral.integral_of_le hu.2]
      exact setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ by
        dsimp [F]; rw [ite_eq_left hv.1.le, h_symm]
    rw [h1, h2, zero_add]
  have hF_prod_meas :
      Integrable F.uncurry ((volume.restrict (Ioc (0 : ℝ) t)).prod
        (volume.restrict (Ioc (0 : ℝ) t))) := by
    refine (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun u ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hF_int u 0 t ht)
    · refine ((continuous_dampedSlice hH α).continuousOn.integrableOn_Icc.mono_set
        Ioc_subset_Icc_self).congr_fun (fun u hu ↦ ?_) measurableSet_Ioc
      have hnorm : (∫ v in Ioc (0 : ℝ) t, ‖F u v‖) = ∫ v in (0 : ℝ)..t, F u v := by
        rw [intervalIntegral.integral_of_le ht]
        exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ Real.norm_of_nonneg (hF_nn u v)
      change dampedSlice H α u = ∫ v in Ioc (0 : ℝ) t, ‖F u v‖
      rw [hnorm, hF_lower u ⟨hu.1.le, hu.2⟩]
  have hF_prod : IntegrableOn F.uncurry (uIoc 0 t ×ˢ uIoc 0 t) := by
    rw [uIoc_of_le ht, IntegrableOn]
    change Integrable F.uncurry
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioc 0 t ×ˢ Ioc 0 t))
    rwa [← Measure.prod_restrict]
  have hInt_lower : IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..t, F u v) volume 0 t :=
    ((continuous_dampedSlice hH α).intervalIntegrable 0 t).congr fun u hu ↦ by
      rw [uIoc_of_le ht] at hu; exact (hF_lower u ⟨hu.1.le, hu.2⟩).symm
  have hInt_upper : IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..t, F v u) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    refine hF_prod_meas.swap.integral_prod_left.congr ?_
    filter_upwards with u; rw [intervalIntegral.integral_of_le ht]; rfl
  have hsum : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, h u v) =
      (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, F u v) +
        (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, F v u) := by
    rw [← intervalIntegral.integral_add hInt_lower hInt_upper]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le ht] at hu
    change (∫ v in (0 : ℝ)..t, h u v) = (∫ v in (0 : ℝ)..t, F u v) + ∫ v in (0 : ℝ)..t, F v u
    have hlu : dampedSlice H α u = ∫ v in (0 : ℝ)..u, h u v := by
      rw [dampedSlice, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by dsimp [h]; ring
    rw [hF_lower u hu, hF_upper u hu, hlu,
      intervalIntegral.integral_add_adjacent_intervals (h_int u 0 u) (h_int u u t)]
  have hlhs : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, F u v) =
      ∫ u in (0 : ℝ)..t, dampedSlice H α u :=
    intervalIntegral.integral_congr fun u hu ↦ hF_lower u (by rwa [uIcc_of_le ht] at hu)
  rw [hsum, ← intervalIntegral_intervalIntegral_swap hF_prod, hlhs, two_mul]

private lemma integral_integral_exp_fbmPhi_eq_two_mul {H : ℝ} (hH : 1 / 2 < H) (α t : ℝ) :
    (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t, Real.exp (α * u) * Real.exp (α * v) * fbmPhi H u v) =
      2 * ∫ u in (0 : ℝ)..t, dampedSlice H α u := by
  rcases le_total 0 t with ht | ht
  · exact integral_integral_exp_fbmPhi_eq_two_mul_of_nonneg hH ht
  · have hs : 0 ≤ -t := neg_nonneg.mpr ht
    have hrefl : ∀ g : ℝ → ℝ, (∫ u in (0 : ℝ)..t, g u) = -∫ x in (0 : ℝ)..(-t), g (-x) := fun g ↦ by
      simpa only [neg_neg] using intervalIntegral_zero_neg g (-t)
    have hlhs : (∫ u in (0 : ℝ)..t, ∫ v in (0 : ℝ)..t,
        Real.exp (α * u) * Real.exp (α * v) * fbmPhi H u v) =
      ∫ x in (0 : ℝ)..(-t), ∫ y in (0 : ℝ)..(-t),
        Real.exp (-α * x) * Real.exp (-α * y) * fbmPhi H x y := by
      rw [hrefl (fun u ↦ ∫ v in (0 : ℝ)..t, Real.exp (α * u) * Real.exp (α * v) * fbmPhi H u v),
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      change -(∫ v in (0 : ℝ)..t, Real.exp (α * -x) * Real.exp (α * v) * fbmPhi H (-x) v) = _
      rw [hrefl (fun v ↦ Real.exp (α * -x) * Real.exp (α * v) * fbmPhi H (-x) v), neg_neg]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        rw [fbmPhi_neg_neg, mul_neg, neg_mul, mul_neg, neg_mul]
    have hrhs : (∫ u in (0 : ℝ)..t, dampedSlice H α u) =
        ∫ x in (0 : ℝ)..(-t), dampedSlice H (-α) x := by
      rw [hrefl (dampedSlice H α), ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        change -dampedSlice H α (-x) = dampedSlice H (-α) x; rw [dampedSlice_neg, neg_neg]
    rw [hlhs, hrhs, integral_integral_exp_fbmPhi_eq_two_mul_of_nonneg hH hs]

/-- Symmetric triangular reduction of `fbmDampedDoubleIntegral` for `1 / 2 < H` and all
`α, t : ℝ`. -/
theorem fbmDampedDoubleIntegral_eq_two_mul_triangular {H : ℝ} (hH : 1 / 2 < H) (α t : ℝ) :
    fbmDampedDoubleIntegral H α t =
      2 * Real.exp (-2 * α * t) *
        ∫ u in (0 : ℝ)..t, Real.exp (α * u) * ∫ v in (0 : ℝ)..u, Real.exp (α * v) * fbmPhi H u v :=
  by
  rw [fbmDampedDoubleIntegral_eq_exp_mul_integral,
    integral_integral_exp_fbmPhi_eq_two_mul hH α t]
  dsimp [dampedSlice]; ring

/-- Strict positivity `0 < fbmDampedDoubleIntegral H α t` for `1 / 2 < H` and `0 < t`. -/
theorem fbmDampedDoubleIntegral_pos {H α t : ℝ} (hH : 1 / 2 < H) (ht : 0 < t) :
    0 < fbmDampedDoubleIntegral H α t := by
  rw [fbmDampedDoubleIntegral_eq_two_mul_triangular hH α t]
  have hslice_eq : ∀ u : ℝ, dampedSlice H α u =
      Real.exp (2 * α * u) * ∫ v in (0 : ℝ)..u, Real.exp (-α * (u - v)) * fbmPhi H u v := fun u ↦ by
    rw [dampedSlice]
    have h1 : (∫ v in (0 : ℝ)..u, Real.exp (α * v) * fbmPhi H u v) =
        Real.exp (α * u) * ∫ v in (0 : ℝ)..u, Real.exp (-α * (u - v)) * fbmPhi H u v := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun v _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h1, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hpos_int : 0 < ∫ u in (0 : ℝ)..t, dampedSlice H α u :=
    intervalIntegral_pos_of_contOn_pos
      ((continuous_dampedSlice hH α).intervalIntegrable 0 t)
      (half_pos ht).le (half_lt_self ht) le_rfl
      (fun u hu ↦ by
        rw [hslice_eq u]
        exact mul_nonneg (Real.exp_nonneg _) (integral_exp_neg_mul_fbmPhi_nonneg hH.le hu.1))
      (continuous_dampedSlice hH α).continuousOn
      (fun u hu ↦ by
        rw [hslice_eq u]
        exact mul_pos (Real.exp_pos _)
          (integral_exp_neg_mul_fbmPhi_pos hH ((half_pos ht).trans_le hu.1)))
  change 0 < 2 * Real.exp (-2 * α * t) * ∫ u in (0 : ℝ)..t, dampedSlice H α u
  exact mul_pos (mul_pos two_pos (Real.exp_pos _)) hpos_int

/-- Exact Leibniz differential equation for `fbmDampedDoubleIntegral` for `1 / 2 < H` and all
`α, t : ℝ`. -/
theorem hasDerivAt_fbmDampedDoubleIntegral {H : ℝ} (hH : 1 / 2 < H) (α t : ℝ) :
    HasDerivAt (fbmDampedDoubleIntegral H α)
      (-2 * α * fbmDampedDoubleIntegral H α t +
        2 * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s) t := by
  have hfun : fbmDampedDoubleIntegral H α =
      fun x : ℝ ↦ Real.exp (-2 * α * x) * (2 * ∫ u in (0 : ℝ)..x, dampedSlice H α u) := by
    ext x; rw [fbmDampedDoubleIntegral_eq_two_mul_triangular hH α x]; dsimp [dampedSlice]; ring
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * α * x))
      ((-2 * α) * Real.exp (-2 * α * t)) t :=
    (((hasDerivAt_id t).const_mul (-2 * α)).exp).congr_deriv (by simp [mul_comm])
  have hd_int : HasDerivAt (fun x : ℝ ↦ 2 * ∫ u in (0 : ℝ)..x, dampedSlice H α u)
      (2 * dampedSlice H α t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      ((continuous_dampedSlice hH α).intervalIntegrable 0 t)
      ((continuous_dampedSlice hH α).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_dampedSlice hH α).continuousAt).const_mul 2
  rw [hfun]
  refine (hd_exp.mul hd_int).congr_deriv ?_
  have hterm2 : Real.exp (-2 * α * t) * (2 * dampedSlice H α t) =
      2 * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s := by
    rw [dampedSlice, ← mul_assoc,
      show Real.exp (-2 * α * t) * 2 = 2 * Real.exp (-2 * α * t) by ring,
      mul_assoc, ← mul_assoc (Real.exp (-2 * α * t)), ← Real.exp_add,
      show -2 * α * t + α * t = -α * t by ring, ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun s _ ↦ by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hterm2]; ring

/-- Derivative formula `deriv (fbmDampedDoubleIntegral H α) t` for `1 / 2 < H`. -/
theorem deriv_fbmDampedDoubleIntegral {H : ℝ} (hH : 1 / 2 < H) (α t : ℝ) :
    deriv (fbmDampedDoubleIntegral H α) t =
      -2 * α * fbmDampedDoubleIntegral H α t +
        2 * ∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * fbmPhi H t s :=
  (hasDerivAt_fbmDampedDoubleIntegral hH α t).deriv

/-- Continuity of `t ↦ fbmDampedDoubleIntegral H α t` on `ℝ` for `1 / 2 < H`. -/
theorem continuous_fbmDampedDoubleIntegral {H : ℝ} (hH : 1 / 2 < H) (α : ℝ) :
    Continuous (fbmDampedDoubleIntegral H α) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_fbmDampedDoubleIntegral hH α t).continuousAt

/-- Incomplete-Gamma closed-form Leibniz ODE for `fbmDampedDoubleIntegral` when `1 / 2 < H`,
`0 < α`, and `0 ≤ t`. -/
theorem hasDerivAt_fbmDampedDoubleIntegral_eq_upperIncompleteGamma {H α t : ℝ} (hH : 1 / 2 < H)
    (hα : 0 < α) (ht : 0 ≤ t) :
    HasDerivAt (fbmDampedDoubleIntegral H α)
      (-2 * α * fbmDampedDoubleIntegral H α t +
        2 * (H * (2 * H - 1) * α ^ (1 - 2 * H) *
          (Real.Gamma (2 * H - 1) - Real.upperIncompleteGamma (2 * H - 1) (α * t)))) t := by
  simpa only [integral_exp_neg_mul_fbmPhi hH hα ht] using
    hasDerivAt_fbmDampedDoubleIntegral hH α t

end DampedMemory

end PaperLib.ProbabilityTheory
