module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.Analysis.PSeries

/-!
# Absolute Convergence and Quantitative Tail Bounds for Periodic Fourier Series

This module develops Bernstein's absolute-convergence theorem and quantitative Fourier tail bounds
for `2r`-periodic complex-valued functions (`r > 0`) admitting a bounded measurable density on
`[0, 2r]`:
$$\varphi(t) - \varphi(0) = \int_0^t \psi(s)\,\mathrm{d}s \qquad (t \in [0, 2r]).$$

1. **Period-`2r` Fourier coefficients and integration-by-parts relation**:
   `FourierSeries.periodicFourierCoeff r φ k` defines
   $(2r)^{-1} \int_0^{2r} e^{-i t \pi k / r} \varphi(t)\,\mathrm{d}t$, which agrees with
   Mathlib's `fourierCoeffOn` on `[0, 2r]` (`FourierSeries.periodicFourierCoeff_eq_fourierCoeffOn`).
   Periodicity $\varphi(2r) = \varphi(0)$ forces the zero-frequency density coefficient to vanish
   (`FourierSeries.periodicFourierCoeff_zero_density_eq_zero`), and a direct Fubini exchange on
   $(0, 2r] \times (0, 2r]$ with $s \le t$ proves
   $a_k = \frac{r}{i \pi k}\,b_k$ for $k \ne 0$
   (`FourierSeries.periodicFourierCoeff_eq_mul_density`), with no almost-everywhere
   differentiability machinery needed.
2. **Tail reciprocal-square estimate, Parseval bound, and Cauchy–Schwarz**:
   Using `TauCeti.hasSum_int_inv_sq` at $n = 0$ and telescoping for $n \ge 1$,
   `FourierSeries.tsum_inv_sq_tail_le` proves
   $\sum_{|k| > n} k^{-2} \le \frac{\pi^2}{3 \max(1, n)}$;
   `FourierSeries.tsum_sq_norm_fourierCoeffOn_le` proves Parseval's bound
   $\sum_{k \in \mathbb{Z}} \|b_k\|^2 \le M^2$; and
   `FourierSeries.summable_and_tsum_mul_le_sqrt_mul_sqrt` packages Cauchy–Schwarz for nonnegative
   infinite series.
3. **Absolute summability, quantitative tail bound, and uniform Fourier reconstruction**:
   Combining the coefficient relation, Cauchy–Schwarz, Parseval, and the reciprocal-square tail
   yields `FourierSeries.tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le` (and its `sSup` form
   `FourierSeries.tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le_sSup`),
   $$\sum_{|k| > n} |a_k| \le \frac{r M}{\sqrt{3 \max(1, n)}},$$
   absolute summability `FourierSeries.summable_norm_periodicFourierCoeff`, everywhere pointwise
   representation `FourierSeries.hasSum_periodicFourierCoeff_mul_exp`, global uniform convergence
   `FourierSeries.tendstoUniformly_partialSum_periodicFourierCoeff` on $\mathbb{R}$, and explicit
   uniform truncation error `FourierSeries.norm_sub_partialSum_periodicFourierCoeff_le`.
4. **Non-vacuity and sharpness witnesses**:
   A non-differentiable `2`-periodic triangle wave (`FourierSeries.triangleWave`) and the
   `2`-periodic sine wave (`FourierSeries.sineWave`) provide concrete non-vacuity witnesses, while
   the `2`-periodic half-period step wave (`FourierSeries.halfPeriodStepWave`) has Fourier
   coefficients decaying at rate $(\pi(2m+1))^{-1}$ and fails both absolute summability and the
   integral representation.

## Main declarations

* `FourierSeries.periodicFourierCoeff`, `FourierSeries.periodicFourierCoeff_def`,
  `FourierSeries.periodicFourierCoeff_zero`,
  `FourierSeries.periodicFourierCoeff_eq_fourierCoeffOn`
* `FourierSeries.periodicFourierCoeff_zero_density_eq_zero`,
  `FourierSeries.periodicFourierCoeff_eq_mul_density`,
  `FourierSeries.fourierCoeffOn_eq_mul_density`,
  `FourierSeries.periodicFourierCoeff_density_eq_mul`
* `FourierSeries.tsum_inv_sq_tail_zero`, `FourierSeries.tsum_inv_sq_tail_le_two_div`,
  `FourierSeries.tsum_inv_sq_tail_le`, `FourierSeries.tsum_sq_norm_fourierCoeffOn_le`,
  `FourierSeries.tsum_sq_norm_periodicFourierCoeff_le`,
  `FourierSeries.summable_and_tsum_mul_le_sqrt_mul_sqrt`
* `FourierSeries.summable_norm_periodicFourierCoeff_of_norm_le`,
  `FourierSeries.summable_norm_periodicFourierCoeff`,
  `FourierSeries.tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le`,
  `FourierSeries.tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le_sSup`
* `FourierSeries.continuous_of_periodic_of_sub_eq_integral`,
  `FourierSeries.hasSum_periodicFourierCoeff_mul_exp`,
  `FourierSeries.tsum_periodicFourierCoeff_mul_exp`,
  `FourierSeries.tendstoUniformly_finset_periodicFourierCoeff`,
  `FourierSeries.tendstoUniformly_partialSum_periodicFourierCoeff`,
  `FourierSeries.norm_sub_partialSum_periodicFourierCoeff_le`,
  `FourierSeries.norm_sub_partialSum_periodicFourierCoeff_le_sSup`
* `FourierSeries.triangleWave`, `FourierSeries.not_differentiableAt_triangleWave_one`,
  `FourierSeries.triangleWave_tail_bound`, `FourierSeries.hasSum_triangleWave`,
  `FourierSeries.sineWave`, `FourierSeries.periodicFourierCoeff_sineWave`,
  `FourierSeries.sineWave_tail_zero_eq_one`, `FourierSeries.sineWave_tail_bound`,
  `FourierSeries.halfPeriodStepWave`,
  `FourierSeries.norm_periodicFourierCoeff_halfPeriodStepWave_odd`,
  `FourierSeries.not_summable_norm_periodicFourierCoeff_halfPeriodStepWave`,
  `FourierSeries.not_summable_norm_fourierCoeffOn_halfPeriodStepWave`,
  `FourierSeries.not_exists_integral_rep_halfPeriodStepWave`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped Interval Real

namespace FourierSeries

/-! ### 1. Period-`2r` Complex Fourier Coefficients and Bridge to `fourierCoeffOn` -/

section Coeffs

/-- The `k`-th period-`2r` complex Fourier coefficient of `φ : ℝ → ℂ` on `[0, 2r]`:
`a_k = (2r)⁻¹ ∫₀^{2r} exp (-i t π k / r) φ(t) dt`. -/
def periodicFourierCoeff (r : ℝ) (φ : ℝ → ℂ) (k : ℤ) : ℂ :=
  (2 * r : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * r), Complex.exp (-Complex.I * t * Real.pi * k / r) * φ t

/-- Definitional unfolding of `FourierSeries.periodicFourierCoeff`. -/
theorem periodicFourierCoeff_def (r : ℝ) (φ : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff r φ k =
      (2 * r : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..(2 * r), Complex.exp (-Complex.I * t * Real.pi * k / r) * φ t := rfl

/-- The `0`-th period-`2r` Fourier coefficient is the interval average of `φ` on `[0, 2r]`. -/
@[simp, grind =]
theorem periodicFourierCoeff_zero (r : ℝ) (φ : ℝ → ℂ) :
    periodicFourierCoeff r φ 0 = (2 * r : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * r), φ t := by
  simp [periodicFourierCoeff]

/-- Identification of `periodicFourierCoeff r φ k` with Mathlib's `fourierCoeffOn` on `[0, 2r]`
for `r > 0`. -/
theorem periodicFourierCoeff_eq_fourierCoeffOn {r : ℝ} (hr : 0 < r) (φ : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff r φ k = fourierCoeffOn (by positivity : 0 < 2 * r) φ k := by
  rw [periodicFourierCoeff_def, fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [fourier_coe_apply, smul_eq_mul]
  congr 2
  push_cast
  field_simp [hr.ne']

/-- Linearity (addition) of `periodicFourierCoeff` for interval-integrable functions
on `[0, 2r]`. -/
theorem periodicFourierCoeff_add {r : ℝ} {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IntervalIntegrable φ₁ volume 0 (2 * r))
    (h₂ : IntervalIntegrable φ₂ volume 0 (2 * r)) (k : ℤ) :
    periodicFourierCoeff r (fun t ↦ φ₁ t + φ₂ t) k =
      periodicFourierCoeff r φ₁ k + periodicFourierCoeff r φ₂ k := by
  have he : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * t * Real.pi * k / r) := by fun_prop
  simp only [periodicFourierCoeff_def, mul_add]
  rw [intervalIntegral.integral_add (h₁.continuousOn_mul he.continuousOn)
    (h₂.continuousOn_mul he.continuousOn), mul_add]

/-- Linearity (subtraction) of `periodicFourierCoeff` for interval-integrable functions on
`[0, 2r]`. -/
theorem periodicFourierCoeff_sub {r : ℝ} {φ₁ φ₂ : ℝ → ℂ}
    (h₁ : IntervalIntegrable φ₁ volume 0 (2 * r))
    (h₂ : IntervalIntegrable φ₂ volume 0 (2 * r)) (k : ℤ) :
    periodicFourierCoeff r (fun t ↦ φ₁ t - φ₂ t) k =
      periodicFourierCoeff r φ₁ k - periodicFourierCoeff r φ₂ k := by
  have he : Continuous fun t : ℝ ↦ Complex.exp (-Complex.I * t * Real.pi * k / r) := by fun_prop
  simp only [periodicFourierCoeff_def, mul_sub]
  rw [intervalIntegral.integral_sub (h₁.continuousOn_mul he.continuousOn)
    (h₂.continuousOn_mul he.continuousOn), mul_sub]

/-- Scalar homogeneity of `periodicFourierCoeff`. -/
theorem periodicFourierCoeff_smul (r : ℝ) (c : ℂ) (φ : ℝ → ℂ) (k : ℤ) :
    periodicFourierCoeff r (fun t ↦ c * φ t) k = c * periodicFourierCoeff r φ k := by
  simp only [periodicFourierCoeff_def]
  have hmul : (fun t : ℝ ↦ Complex.exp (-Complex.I * t * Real.pi * k / r) * (c * φ t)) =
      fun t : ℝ ↦ c * (Complex.exp (-Complex.I * t * Real.pi * k / r) * φ t) := by
    ext t; ring
  rw [hmul, intervalIntegral.integral_const_mul, mul_left_comm]

/-- For `r > 0`, the period-`2r` Fourier coefficients of a constant `c` are `c` at `k = 0` and
`0` for `k ≠ 0`. -/
theorem periodicFourierCoeff_const {r : ℝ} (hr : 0 < r) (c : ℂ) (k : ℤ) :
    periodicFourierCoeff r (fun _ ↦ c) k = if k = 0 then c else 0 := by
  rw [periodicFourierCoeff_eq_fourierCoeffOn hr]
  have h := TauCeti.fourierCoeffOn_const_add_mul_fourier (by positivity : (0 : ℝ) < 2 * r) c 0 0 k
  simpa [Pi.single_apply] using h

end Coeffs

/-! ### 2. Integration-by-Parts Coefficient Relation via Fubini Swap -/

section IntegrationByParts

private lemma norm_exp_neg_I_mul_div {r : ℝ} (t : ℝ) (k : ℤ) :
    ‖Complex.exp (-Complex.I * t * Real.pi * k / r)‖ = 1 := by
  have hre : (-Complex.I * (t : ℂ) * Real.pi * k / r).re = 0 := by
    have h : -Complex.I * (t : ℂ) * Real.pi * k / r =
        ((-(t * Real.pi * k / r) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h]
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma intervalIntegral_exp_period_eq_zero {r : ℝ} (hr : 0 < r) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * r), Complex.exp (-Complex.I * t * Real.pi * k / r) = 0 := by
  set c : ℂ := -Complex.I * Real.pi * k / r
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero,
      Complex.ofReal_eq_zero, Real.pi_ne_zero, Int.cast_eq_zero, or_self, hk, hr.ne',
      not_false_eq_true]
  have heq : (fun t : ℝ ↦ Complex.exp (-Complex.I * t * Real.pi * k / r)) =
      fun t : ℝ ↦ Complex.exp (c * t) := by
    ext t; congr 1; simp only [c]; ring
  rw [heq, integral_exp_mul_complex hc]
  have h2r : c * ((2 * r : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [c]; push_cast; field_simp [hr.ne']
  rw [h2r, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    sub_self, zero_div]

private lemma intervalIntegral_exp_tail_eq {r : ℝ} (hr : 0 < r) {k : ℤ} (hk : k ≠ 0) (s : ℝ) :
    ∫ t in s..(2 * r), Complex.exp (-Complex.I * t * Real.pi * k / r) =
      (r : ℂ) / (Complex.I * Real.pi * k) *
        (Complex.exp (-Complex.I * s * Real.pi * k / r) - 1) := by
  set c : ℂ := -Complex.I * Real.pi * k / r
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, div_eq_zero_iff, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero,
      Complex.ofReal_eq_zero, Real.pi_ne_zero, Int.cast_eq_zero, or_self, hk, hr.ne',
      not_false_eq_true]
  have heq : (fun t : ℝ ↦ Complex.exp (-Complex.I * t * Real.pi * k / r)) =
      fun t : ℝ ↦ Complex.exp (c * t) := by
    ext t; congr 1; simp only [c]; ring
  rw [heq, integral_exp_mul_complex hc]
  have h2r : c * ((2 * r : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [c]; push_cast; field_simp [hr.ne']
  have hcs : c * (s : ℂ) = -Complex.I * s * Real.pi * k / r := by
    simp only [c]; ring
  rw [h2r, Complex.exp_int_mul_two_pi_mul_I, hcs]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  simp only [c]
  field_simp [hr0, hk0, Complex.I_ne_zero, Complex.ofReal_ne_zero.2 Real.pi_ne_zero]
  ring

private lemma intervalIntegrable_of_aestronglyMeasurable_of_norm_le {a b M : ℝ} (hab : a ≤ b)
    {ψ : ℝ → ℂ} (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc a b)))
    (hM : ∀ t ∈ Icc a b, ‖ψ t‖ ≤ M) : IntervalIntegrable ψ volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 ?_
  refine (integrable_const M).mono' hψm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hM t (Ioc_subset_Icc_self ht)

private lemma memLp_two_of_aestronglyMeasurable_of_norm_le {a b M : ℝ}
    {ψ : ℝ → ℂ} (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc a b)))
    (hM : ∀ t ∈ Ioc a b, ‖ψ t‖ ≤ M) : MemLp ψ 2 (volume.restrict (Ioc a b)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.2 (by simp)
  refine (memLp_top_of_bound hψm M ?_).mono_exponent le_top
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hM t ht

/-- **Continuity from periodicity and integral representation.** If `r > 0`, `φ` is `2r`-periodic,
`ψ` is interval integrable on `[0, 2r]`, and `φ t - φ 0 = ∫ s in 0..t, ψ s` on `[0, 2r]`, then
`φ` is continuous on `ℝ` (and its period lift on `AddCircle (2 * r)` is continuous). -/
theorem continuous_of_periodic_of_sub_eq_integral {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r)) (hψ : IntervalIntegrable ψ volume 0 (2 * r))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) : Continuous φ := by
  have hr2 : 0 < 2 * r := by positivity
  have hprim : ContinuousOn (fun t : ℝ ↦ φ 0 + ∫ s in (0 : ℝ)..t, ψ s) (Icc 0 (2 * r)) := by
    refine continuousOn_const.add ?_
    simpa [uIcc_of_le hr2.le] using
      intervalIntegral.continuousOn_primitive_interval' hψ (by simp [hr2.le])
  have hφ_on : ContinuousOn φ (Icc 0 (2 * r)) := by
    refine hprim.congr fun t ht ↦ ?_
    dsimp only
    rw [← hint t ht]
    ring
  have hφ_end : φ 0 = φ (2 * r) := by simpa using (hper 0).symm
  have : Fact (0 < 2 * r) := ⟨hr2⟩
  have hlift_cont : Continuous (AddCircle.liftIoc (2 * r) 0 φ) :=
    AddCircle.liftIoc_zero_continuous hφ_end hφ_on
  have hcomp : φ = (AddCircle.liftIoc (2 * r) 0 φ) ∘ ((↑) : ℝ → AddCircle (2 * r)) := by
    ext t
    have heq : (AddCircle.liftIoc (2 * r) 0 φ) (t : AddCircle (2 * r)) = hper.lift t := by
      obtain ⟨s, hs, hst⟩ := AddCircle.eq_coe_Ioc (t : AddCircle (2 * r))
      rw [← hst, AddCircle.liftIoc_zero_coe_apply hs, Function.Periodic.lift_coe]
    rw [Function.comp_apply, heq, hper.lift_coe]
  rw [hcomp]
  exact hlift_cont.comp (AddCircle.continuous_mk' (2 * r))

/-- **Zero-mode vanishing of the density**: if `r > 0`, `φ` is `2r`-periodic, and
`φ t - φ 0 = ∫ s in 0..t, ψ s` for `t ∈ [0, 2r]`, then `periodicFourierCoeff r ψ 0 = 0`
(equivalently `∫ s in 0..(2 * r), ψ s = 0`). -/
theorem periodicFourierCoeff_zero_density_eq_zero {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) :
    periodicFourierCoeff r ψ 0 = 0 := by
  have h2r : (2 * r : ℝ) ∈ Icc 0 (2 * r) := ⟨by positivity, le_rfl⟩
  have hper0 : φ (2 * r) = φ 0 := by simpa using hper 0
  have hint0 : ∫ s in (0 : ℝ)..(2 * r), ψ s = 0 := by
    rw [← hint (2 * r) h2r, hper0, sub_self]
  rw [periodicFourierCoeff_zero, hint0, mul_zero]

/-- **Integration-by-parts relation via Fubini swap**: for `r > 0`, `φ` `2r`-periodic,
`ψ` interval integrable on `[0, 2r]` with `φ t - φ 0 = ∫ s in 0..t, ψ s` on `[0, 2r]`, and any
nonzero integer `k`,
`periodicFourierCoeff r φ k = (r / (I * π * k)) * periodicFourierCoeff r ψ k`. -/
theorem periodicFourierCoeff_eq_mul_density {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r)) (hψ : IntervalIntegrable ψ volume 0 (2 * r))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) {k : ℤ} (hk : k ≠ 0) :
    periodicFourierCoeff r φ k =
      (r : ℂ) / (Complex.I * Real.pi * k) * periodicFourierCoeff r ψ k := by
  have hr2 : 0 ≤ 2 * r := by positivity
  set e : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * t * Real.pi * k / r) with he_def
  have he_cont : Continuous e := by simp only [he_def]; fun_prop
  have hφ_cont : Continuous φ := continuous_of_periodic_of_sub_eq_integral hr hper hψ hint
  have hφ_int : IntervalIntegrable φ volume 0 (2 * r) := hφ_cont.intervalIntegrable 0 (2 * r)
  -- Split `a_k` via `φ(t) = φ(0) + (φ(t) - φ(0))`, noting `∫₀^{2r} e(t) dt = 0`.
  have ha_sub : periodicFourierCoeff r φ k =
      (2 * r : ℂ)⁻¹ * ∫ t in (0 : ℝ)..(2 * r), e t * (φ t - φ 0) := by
    have hsplit : (fun t : ℝ ↦ e t * φ t) =
        fun t ↦ e t * (φ t - φ 0) + φ 0 * e t := by ext t; ring
    rw [periodicFourierCoeff_def, hsplit, intervalIntegral.integral_add
      ((hφ_int.sub (continuous_const.intervalIntegrable 0 (2 * r))).continuousOn_mul
        he_cont.continuousOn)
      ((he_cont.intervalIntegrable 0 (2 * r)).const_mul (φ 0)),
      intervalIntegral.integral_const_mul, intervalIntegral_exp_period_eq_zero hr hk,
      mul_zero, add_zero]
  -- Define the triangular kernel `G(t, s) = 1_{s ≤ t} e(t) ψ(s)` on `(0, 2r] × (0, 2r]`.
  set G : ℝ → ℝ → ℂ := fun t s ↦ if s ≤ t then e t * ψ s else 0 with hG_def
  have hGi : IntegrableOn (Function.uncurry G) (Ι 0 (2 * r) ×ˢ Ι 0 (2 * r)) := by
    rw [uIoc_of_le hr2]
    have hψi : Integrable ψ (volume.restrict (Ioc 0 (2 * r))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr2).1 hψ
    have hfin : IsFiniteMeasure (volume.restrict (Ioc 0 (2 * r))) :=
      isFiniteMeasure_restrict.2 (by simp [ENNReal.mul_ne_top])
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine Integrable.mono' ((integrable_const (1 : ℝ)).mul_prod hψi.norm) ?_ ?_
    · have heq : Function.uncurry G = fun p : ℝ × ℝ ↦
          {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun q ↦ e q.1 * ψ q.2) p := by
        ext ⟨t, s⟩; simp [G, indicator]
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ e p.1 * ψ p.2)
          ((volume.restrict (Ioc 0 (2 * r))).prod (volume.restrict (Ioc 0 (2 * r)))) :=
        (he_cont.comp continuous_fst).aestronglyMeasurable.mul
          hψi.aestronglyMeasurable.comp_snd
      rw [heq]
      exact hm.indicator (measurableSet_le measurable_snd measurable_fst)
    · rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p _
      simp only [Function.uncurry, G]
      split_ifs
      · rw [norm_mul, norm_exp_neg_I_mul_div, one_mul]
      · simp
  -- Evaluate the `s`-integral first (`e(t) (φ(t) - φ(0))`), then the `t`-integral first.
  have hleft : EqOn (fun t ↦ ∫ s in (0 : ℝ)..(2 * r), G t s)
      (fun t ↦ e t * (φ t - φ 0)) (Ioc 0 (2 * r)) := by
    intro t ht
    dsimp only
    have ht_icc : t ∈ Icc 0 (2 * r) := Ioc_subset_Icc_self ht
    have hset : Ioc 0 (2 * r) ∩ Iic t = Ioc 0 t := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans ht_icc.2⟩, h.2⟩⟩
    have hGs : (fun s ↦ G t s) = (Iic t).indicator (fun s ↦ e t * ψ s) := by
      ext s; simp [G, indicator]
    rw [intervalIntegral.integral_of_le hr2, hGs, setIntegral_indicator measurableSet_Iic, hset,
      ← intervalIntegral.integral_of_le ht_icc.1, intervalIntegral.integral_const_mul,
      ← hint t ht_icc]
  have hright : EqOn (fun s ↦ ∫ t in (0 : ℝ)..(2 * r), G t s)
      (fun s ↦ (r : ℂ) / (Complex.I * Real.pi * k) * (e s * ψ s - ψ s)) (Ioc 0 (2 * r)) := by
    intro s hs
    dsimp only
    have hset : Ioc 0 (2 * r) ∩ Ici s = Icc s (2 * r) := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩
    have hGt : (fun t ↦ G t s) = fun t ↦ (Ici s).indicator e t * ψ s := by
      ext t; by_cases hst : s ≤ t <;> simp [G, indicator, hst]
    rw [intervalIntegral.integral_of_le hr2]
    simp_rw [hGt]
    rw [integral_mul_const, setIntegral_indicator measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral_exp_tail_eq hr hk s]
    ring
  have hswap : ∫ t in (0 : ℝ)..(2 * r), ∫ s in (0 : ℝ)..(2 * r), G t s =
      ∫ t in (0 : ℝ)..(2 * r), e t * (φ t - φ 0) :=
    intervalIntegral.integral_congr_ae <| ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hr2] at ht
      exact hleft ht
  have hswap' : ∫ s in (0 : ℝ)..(2 * r), ∫ t in (0 : ℝ)..(2 * r), G t s =
      ∫ s in (0 : ℝ)..(2 * r),
        (r : ℂ) / (Complex.I * Real.pi * k) * (e s * ψ s - ψ s) :=
    intervalIntegral.integral_congr_ae <| ae_of_all _ fun s hs ↦ by
      rw [uIoc_of_le hr2] at hs
      exact hright hs
  have hswap_eq : ∫ t in (0 : ℝ)..(2 * r), e t * (φ t - φ 0) =
      ∫ s in (0 : ℝ)..(2 * r), (r : ℂ) / (Complex.I * Real.pi * k) * (e s * ψ s - ψ s) := by
    rw [← hswap, intervalIntegral_intervalIntegral_swap hGi, hswap']
  have hzero : ∫ s in (0 : ℝ)..(2 * r), ψ s = 0 := by
    have hz := periodicFourierCoeff_zero_density_eq_zero hr hper hint
    rw [periodicFourierCoeff_zero] at hz
    have h2r_ne : (2 * r : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'))
    exact (mul_eq_zero.mp hz).resolve_left h2r_ne
  rw [ha_sub, hswap_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hψ.continuousOn_mul he_cont.continuousOn) hψ, hzero, sub_zero,
    ← mul_assoc, mul_comm ((2 * r : ℂ)⁻¹), mul_assoc]
  simp only [he_def, periodicFourierCoeff_def]

/-- `fourierCoeffOn` form of `FourierSeries.periodicFourierCoeff_eq_mul_density`. -/
theorem fourierCoeffOn_eq_mul_density {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r)) (hψ : IntervalIntegrable ψ volume 0 (2 * r))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeffOn (by positivity : 0 < 2 * r) φ k =
      (r : ℂ) / (Complex.I * Real.pi * k) *
        fourierCoeffOn (by positivity : 0 < 2 * r) ψ k := by
  rw [← periodicFourierCoeff_eq_fourierCoeffOn hr, ← periodicFourierCoeff_eq_fourierCoeffOn hr]
  exact periodicFourierCoeff_eq_mul_density hr hper hψ hint hk

/-- Universal coefficient identity valid for every integer frequency `k : ℤ` (including `k = 0`):
`periodicFourierCoeff r ψ k = (Complex.I * Real.pi * k / r) * periodicFourierCoeff r φ k`. -/
theorem periodicFourierCoeff_density_eq_mul {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r)) (hψ : IntervalIntegrable ψ volume 0 (2 * r))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (k : ℤ) :
    periodicFourierCoeff r ψ k =
      (Complex.I * Real.pi * k / r) * periodicFourierCoeff r φ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [periodicFourierCoeff_zero_density_eq_zero hr hper hint]
  · rw [periodicFourierCoeff_eq_mul_density hr hper hψ hint hk, ← mul_assoc]
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    have hk0 : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp [hr0, hk0, hpi0, Complex.I_ne_zero]

end IntegrationByParts

/-! ### 3. Tail Reciprocal-Square Bounds, Parseval Bound, and Cauchy–Schwarz -/

section TailAndParseval

private lemma rpow_neg_two_eq (x : ℝ) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]

private lemma summable_inv_sq_tail (n : ℕ) :
    Summable fun k : ℤ ↦ if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0 := by
  refine (TauCeti.hasSum_int_inv_sq.summable).of_nonneg_of_le (fun k ↦ by
    split_ifs
    · rw [rpow_neg_two_eq]; positivity
    · exact le_rfl) fun k ↦ by
    split_ifs
    · rw [rpow_neg_two_eq]
    · positivity

/-- **Exact Basel sum over nonzero integers**:
`∑' k : ℤ, (if 0 < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) = Real.pi ^ 2 / 3`. -/
theorem tsum_inv_sq_tail_zero :
    ∑' k : ℤ, (if (0 : ℕ) < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) = Real.pi ^ 2 / 3 := by
  have heq : (fun k : ℤ ↦ if (0 : ℕ) < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) =
      fun k : ℤ ↦ ((k : ℝ) ^ 2)⁻¹ := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [Int.natAbs_pos.mpr hk]
  rw [heq]
  exact TauCeti.hasSum_int_inv_sq.tsum_eq

private lemma tsum_nat_shift_inv_sq_le {n : ℕ} (hn : 1 ≤ n) :
    ∑' m : ℕ, ((n + m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤ 1 / (n : ℝ) := by
  have hs : Summable fun m : ℕ ↦ ((n + m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    have hnat : Summable fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ 2 := by
      simp [one_div]
    have hshift := (summable_nat_add_iff (n + 1)).2 hnat
    refine hshift.congr fun m ↦ ?_
    rw [rpow_neg_two_eq, one_div]
    congr 2
    push_cast
    ring
  refine Real.tsum_le_of_sum_range_le (fun m ↦ by positivity) fun K ↦ ?_
  have htele (m : ℕ) :
      ((n + m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) ≤
        1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ) := by
    have hm0 : (0 : ℝ) < (n + m : ℕ) := by exact_mod_cast (by omega : 0 < n + m)
    have hcast : ((n + (m + 1) : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast' : ((n + m + 1 : ℕ) : ℝ) = ((n + m : ℕ) : ℝ) + 1 := by push_cast; ring
    have hlhs : ((n + m + 1 : ℕ) : ℝ) ^ (-2 : ℝ) = 1 / (((n + m : ℕ) : ℝ) + 1) ^ 2 := by
      rw [rpow_neg_two_eq, one_div, hcast']
    have hrhs : 1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ) =
        1 / (((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) := by
      rw [hcast]
      field_simp [hm0.ne']
      ring
    rw [hlhs, hrhs, sq]
    gcongr
    linarith
  calc ∑ m ∈ Finset.range K, ((n + m + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
      ≤ ∑ m ∈ Finset.range K,
          (1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ htele m
    _ = 1 / (n : ℝ) - 1 / ((n + K : ℕ) : ℝ) := by
        simpa using Finset.sum_range_sub' (fun m : ℕ ↦ (1 : ℝ) / ((n + m : ℕ) : ℝ)) K
    _ ≤ 1 / (n : ℝ) := by
        linarith [show (0 : ℝ) ≤ 1 / ((n + K : ℕ) : ℝ) by positivity]

/-- **Telescoping reciprocal-square tail bound for `1 ≤ n`**:
`∑' k : ℤ, (if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) ≤ 2 / n`. -/
theorem tsum_inv_sq_tail_le_two_div {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℤ, (if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) ≤ 2 / (n : ℝ) := by
  let f : ℤ → ℝ := fun k ↦ if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0
  have hsum : Summable f := summable_inv_sq_tail n
  have hsplit := hsum.hasSum.nat_add_neg
  have h0 : f 0 = 0 := by simp [f]
  have hneg (m : ℕ) : f (-(m : ℤ)) = f (m : ℤ) := by
    simp only [f, Int.natAbs_neg, Int.cast_neg, rpow_neg_two_eq, neg_sq]
  have hpos_part : Summable (fun m : ℕ ↦ f (m : ℤ)) := hsum.comp_injective Int.ofNat_injective
  have hneg_summ : Summable (fun m : ℕ ↦ f (-(m : ℤ))) := by
    simpa only [hneg] using hpos_part
  -- Reindex `m ≥ n + 1` via `m = (n + 1) + j`.
  have heq_shift : ∑' m : ℕ, f (m : ℤ) = ∑' j : ℕ, ((n + j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    rw [← hpos_part.sum_add_tsum_nat_add (n + 1)]
    have hfin : ∑ m ∈ Finset.range (n + 1), f (m : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp [f, Nat.not_lt.mpr hmn]
    rw [hfin, zero_add]
    refine tsum_congr fun j ↦ ?_
    have hlt : n < (j + (n + 1) : ℤ).natAbs := by omega
    simp only [f]
    rw [ite_eq_left_iff.mpr (by omega)]
    congr 1
    push_cast
    ring
  have hneg_part : ∑' m : ℕ, f (-(m : ℤ)) = ∑' m : ℕ, f (m : ℤ) :=
    tsum_congr hneg
  have htot : ∑' k : ℤ, f k = 2 * ∑' j : ℕ, ((n + j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
    calc ∑' k : ℤ, f k = (∑' k : ℤ, f k) + f 0 := by rw [h0, add_zero]
      _ = ∑' m : ℕ, (f (m : ℤ) + f (-(m : ℤ))) := hsplit.tsum_eq.symm
      _ = (∑' m : ℕ, f (m : ℤ)) + ∑' m : ℕ, f (-(m : ℤ)) := hpos_part.tsum_add hneg_summ
      _ = 2 * ∑' j : ℕ, ((n + j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
          rw [hneg_part, ← two_mul, heq_shift]
  rw [htot]
  calc 2 * ∑' j : ℕ, ((n + j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
      ≤ 2 * (1 / (n : ℝ)) := by gcongr; exact tsum_nat_shift_inv_sq_le hn
    _ = 2 / (n : ℝ) := by ring

/-- **Reciprocal-square tail bound for all `n : ℕ`**:
`∑' k : ℤ, (if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) ≤ Real.pi ^ 2 / (3 * max 1 n)`. -/
theorem tsum_inv_sq_tail_le (n : ℕ) :
    ∑' k : ℤ, (if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0) ≤
      Real.pi ^ 2 / (3 * max 1 (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, max_eq_left zero_le_one, mul_one]
    exact tsum_inv_sq_tail_zero.le
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [max_eq_right hn1]
    refine (tsum_inv_sq_tail_le_two_div hn).trans ?_
    have hpi : (6 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Parseval's inequality for bounded measurable functions on `(a, b]`**: if `a < b`,
`ψ` is `AEStronglyMeasurable` on `Ioc a b`, and `‖ψ t‖ ≤ M` on `Ioc a b`, then the squared
Fourier coefficients of `ψ` on `[a, b]` are summable with sum at most `M ^ 2`. -/
theorem tsum_sq_norm_fourierCoeffOn_le {a b M : ℝ} (hab : a < b) {ψ : ℝ → ℂ}
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc a b)))
    (hM : ∀ t ∈ Ioc a b, ‖ψ t‖ ≤ M) :
    Summable (fun k : ℤ ↦ ‖fourierCoeffOn hab ψ k‖ ^ 2) ∧
      ∑' k : ℤ, ‖fourierCoeffOn hab ψ k‖ ^ 2 ≤ M ^ 2 := by
  have hM0 : 0 ≤ M := (norm_nonneg (ψ b)).trans (hM b ⟨hab, le_rfl⟩)
  have hL2 : MemLp ψ 2 (volume.restrict (Ioc a b)) :=
    memLp_two_of_aestronglyMeasurable_of_norm_le hψm hM
  have hparseval := hasSum_sq_fourierCoeffOn hab hL2
  refine ⟨hparseval.summable, ?_⟩
  rw [hparseval.tsum_eq, smul_eq_mul]
  have hba : 0 < b - a := sub_pos.2 hab
  have hsq_int : ∫ x in a..b, ‖ψ x‖ ^ 2 ≤ (M ^ 2) * (b - a) := by
    rw [intervalIntegral.integral_of_le hab.le]
    have hconst : Integrable (fun _ : ℝ ↦ M ^ 2) (volume.restrict (Ioc a b)) :=
      integrableOn_const (by simp)
    have hmono : ∫ x in Ioc a b, ‖ψ x‖ ^ 2 ≤ ∫ _ in Ioc a b, M ^ 2 := by
      refine integral_mono_ae hL2.norm.integrable_sq hconst ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hM x hx) 2
    refine hmono.trans_eq ?_
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_comm]
    congr 1
    simp [Measure.real, hab.le]
  calc (b - a)⁻¹ * ∫ x in a..b, ‖ψ x‖ ^ 2
      ≤ (b - a)⁻¹ * (M ^ 2 * (b - a)) := by gcongr
    _ = M ^ 2 := by field_simp [hba.ne']

/-- Period-`2r` Parseval bound in terms of `FourierSeries.periodicFourierCoeff`. -/
theorem tsum_sq_norm_periodicFourierCoeff_le {r M : ℝ} (hr : 0 < r) {ψ : ℝ → ℂ}
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hM : ∀ t ∈ Ioc 0 (2 * r), ‖ψ t‖ ≤ M) :
    Summable (fun k : ℤ ↦ ‖periodicFourierCoeff r ψ k‖ ^ 2) ∧
      ∑' k : ℤ, ‖periodicFourierCoeff r ψ k‖ ^ 2 ≤ M ^ 2 := by
  simpa only [periodicFourierCoeff_eq_fourierCoeffOn hr] using
    tsum_sq_norm_fourierCoeffOn_le (by positivity : (0 : ℝ) < 2 * r) hψm hM

/-- **Cauchy–Schwarz inequality for infinite series of nonnegative reals**: if `0 ≤ f i`,
`0 ≤ g i`, and both `∑ f i ^ 2` and `∑ g i ^ 2` converge, then `∑ f i * g i` converges and
`∑' i, f i * g i ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2)`. -/
theorem summable_and_tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {f g : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf2 : Summable fun i ↦ f i ^ 2) (hg2 : Summable fun i ↦ g i ^ 2) :
    Summable (fun i ↦ f i * g i) ∧
      ∑' i, f i * g i ≤ Real.sqrt (∑' i, f i ^ 2) * Real.sqrt (∑' i, g i ^ 2) := by
  have hf2' : Summable fun i ↦ f i ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hf2
  have hg2' : Summable fun i ↦ g i ^ (2 : ℝ) := by simpa only [Real.rpow_two] using hg2
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two hf hg hf2' hg2'
  refine ⟨hs, hle.trans_eq ?_⟩
  simp only [Real.rpow_two, Real.sqrt_eq_rpow]

end TailAndParseval

/-! ### 4. Absolute Convergence, Quantitative Tail Bounds, and Series Reconstruction -/

section MainTheorems

private lemma summable_and_tail_bound_aux {r M : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hM : ∀ t ∈ Icc 0 (2 * r), ‖ψ t‖ ≤ M)
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (n : ℕ) :
    Summable (fun k : ℤ ↦ if n < k.natAbs then ‖periodicFourierCoeff r φ k‖ else 0) ∧
      ∑' k : ℤ, (if n < k.natAbs then ‖periodicFourierCoeff r φ k‖ else 0) ≤
        r * M / Real.sqrt (3 * max 1 (n : ℝ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 ⟨le_rfl, by positivity⟩)
  have hψ_int : IntervalIntegrable ψ volume 0 (2 * r) :=
    intervalIntegrable_of_aestronglyMeasurable_of_norm_le (by positivity) hψm hM
  obtain ⟨hb2_summ, hb2_le⟩ := tsum_sq_norm_periodicFourierCoeff_le hr hψm
    fun t ht ↦ hM t (Ioc_subset_Icc_self ht)
  let w : ℤ → ℝ := fun k ↦ if n < k.natAbs then |(k : ℝ)|⁻¹ else 0
  let c : ℤ → ℝ := fun k ↦ if n < k.natAbs then ‖periodicFourierCoeff r ψ k‖ else 0
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; split_ifs <;> positivity
  have hc0 : ∀ k, 0 ≤ c k := fun k ↦ by dsimp [c]; split_ifs <;> positivity
  have hw2_eq (k : ℤ) : w k ^ 2 = if n < k.natAbs then (k : ℝ) ^ (-2 : ℝ) else 0 := by
    dsimp [w]
    split_ifs
    · rw [rpow_neg_two_eq, inv_pow, sq_abs]
    · simp
  have hw2_summ : Summable fun k : ℤ ↦ w k ^ 2 := by
    simp_rw [hw2_eq]
    exact summable_inv_sq_tail n
  have hc2_eq (k : ℤ) : c k ^ 2 = if n < k.natAbs then ‖periodicFourierCoeff r ψ k‖ ^ 2 else 0 := by
    dsimp [c]; split_ifs <;> simp
  have hc2_summ : Summable fun k : ℤ ↦ c k ^ 2 := by
    simp_rw [hc2_eq]
    exact hb2_summ.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      fun k ↦ by split_ifs <;> [exact le_rfl; positivity]
  obtain ⟨hwc_summ, hwc_le⟩ := summable_and_tsum_mul_le_sqrt_mul_sqrt hw0 hc0 hw2_summ hc2_summ
  have hterm (k : ℤ) :
      (if n < k.natAbs then ‖periodicFourierCoeff r φ k‖ else 0) =
        (r / Real.pi) * (w k * c k) := by
    by_cases hk : n < k.natAbs
    · have hk0 : k ≠ 0 := Int.natAbs_pos.mp (lt_of_le_of_lt (Nat.zero_le n) hk)
      have hik : ‖(r : ℂ) / (Complex.I * Real.pi * k)‖ = r / (Real.pi * |(k : ℝ)|) := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_mul, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      rw [ite_eq_left_iff.mpr (by omega),
        periodicFourierCoeff_eq_mul_density hr hper hψ_int hint hk0, norm_mul, hik]
      simp only [w, c, hk, ↓reduceIte]
      ring
    · simp [w, c, hk]
  have hw2_le : ∑' k : ℤ, w k ^ 2 ≤ Real.pi ^ 2 / (3 * max 1 (n : ℝ)) := by
    simp_rw [hw2_eq]; exact tsum_inv_sq_tail_le n
  have hc2_le : ∑' k : ℤ, c k ^ 2 ≤ M ^ 2 := by
    calc ∑' k : ℤ, c k ^ 2
        ≤ ∑' k : ℤ, ‖periodicFourierCoeff r ψ k‖ ^ 2 := by
          refine hc2_summ.tsum_le_tsum (fun k ↦ ?_) hb2_summ
          rw [hc2_eq]; split_ifs <;> [exact le_rfl; positivity]
      _ ≤ M ^ 2 := hb2_le
  refine ⟨by simp_rw [hterm]; exact hwc_summ.mul_left _, ?_⟩
  simp_rw [hterm, tsum_mul_left]
  have hsqrt_w : Real.sqrt (∑' k : ℤ, w k ^ 2) ≤
      Real.pi / Real.sqrt (3 * max 1 (n : ℝ)) := by
    calc Real.sqrt (∑' k : ℤ, w k ^ 2)
        ≤ Real.sqrt (Real.pi ^ 2 / (3 * max 1 (n : ℝ))) := Real.sqrt_le_sqrt hw2_le
      _ = Real.pi / Real.sqrt (3 * max 1 (n : ℝ)) := by
          rw [Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le]
  have hsqrt_c : Real.sqrt (∑' k : ℤ, c k ^ 2) ≤ M :=
    (Real.sqrt_le_sqrt hc2_le).trans_eq (Real.sqrt_sq hM0)
  calc (r / Real.pi) * ∑' k : ℤ, w k * c k
      ≤ (r / Real.pi) * (Real.sqrt (∑' k : ℤ, w k ^ 2) * Real.sqrt (∑' k : ℤ, c k ^ 2)) := by
        gcongr
    _ ≤ (r / Real.pi) * ((Real.pi / Real.sqrt (3 * max 1 (n : ℝ))) * M) := by
        gcongr
    _ = r * M / Real.sqrt (3 * max 1 (n : ℝ)) := by
        field_simp [Real.pi_ne_zero]

/-- **Quantitative tail bound on Fourier coefficients**: under periodicity of `φ`, measurability
and uniform bound `‖ψ t‖ ≤ M` on `[0, 2r]`, and `φ t - φ 0 = ∫₀ᵗ ψ`,
`∑_{|k| > n} ‖a_k‖ ≤ r * M / √(3 * max 1 n)` for every `n : ℕ`. -/
theorem tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le {r M : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hM : ∀ t ∈ Icc 0 (2 * r), ‖ψ t‖ ≤ M)
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (n : ℕ) :
    ∑' k : ℤ, (if n < k.natAbs then ‖periodicFourierCoeff r φ k‖ else 0) ≤
      r * M / Real.sqrt (3 * max 1 (n : ℝ)) :=
  (summable_and_tail_bound_aux hr hper hψm hM hint n).2

/-- **Absolute summability of Fourier coefficients** under a uniform density bound `‖ψ t‖ ≤ M`
on `[0, 2r]`. -/
theorem summable_norm_periodicFourierCoeff_of_norm_le {r M : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hM : ∀ t ∈ Icc 0 (2 * r), ‖ψ t‖ ≤ M)
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) :
    Summable fun k : ℤ ↦ ‖periodicFourierCoeff r φ k‖ := by
  have htail := (summable_and_tail_bound_aux hr hper hψm hM hint 0).1
  have hsingle : Summable fun k : ℤ ↦ if k = 0 then ‖periodicFourierCoeff r φ 0‖ else 0 :=
    (hasSum_ite_eq (0 : ℤ) ‖periodicFourierCoeff r φ 0‖).summable
  have hsum := htail.add hsingle
  refine hsum.congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp [Int.natAbs_pos.mpr hk, hk]

/-- **Absolute summability of Fourier coefficients** using `BddAbove` on `[0, 2r]`. -/
theorem summable_norm_periodicFourierCoeff {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) :
    Summable fun k : ℤ ↦ ‖periodicFourierCoeff r φ k‖ := by
  obtain ⟨M, hM⟩ := hbdd
  exact summable_norm_periodicFourierCoeff_of_norm_le hr hper hψm
    (fun t ht ↦ hM ⟨t, ht, rfl⟩) hint

/-- **Quantitative tail bound in `sSup` form** matching the supremum formulation over `[0, 2r]`. -/
theorem tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le_sSup {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (n : ℕ) :
    ∑' k : ℤ, (if n < k.natAbs then ‖periodicFourierCoeff r φ k‖ else 0) ≤
      r * sSup ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)) / Real.sqrt (3 * max 1 (n : ℝ)) :=
  tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le hr hper hψm
    (fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩) hint n

private lemma hasSum_circle_fourier_of_periodic {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) :
    ∃ F : C(AddCircle (2 * r), ℂ),
      (∀ x : ℝ, F (x : AddCircle (2 * r)) = φ x) ∧
        HasSum (fun k : ℤ ↦ periodicFourierCoeff r φ k • fourier (T := 2 * r) k) F := by
  have hr2 : 0 < 2 * r := by positivity
  have : Fact (0 < 2 * r) := ⟨hr2⟩
  obtain ⟨M, hM⟩ := hbdd
  have hψ_int : IntervalIntegrable ψ volume 0 (2 * r) :=
    intervalIntegrable_of_aestronglyMeasurable_of_norm_le hr2.le hψm fun s hs ↦ hM ⟨s, hs, rfl⟩
  have hφ_cont : Continuous φ := continuous_of_periodic_of_sub_eq_integral hr hper hψ_int hint
  have hφ_end : φ 0 = φ (2 * r) := by simpa using (hper 0).symm
  let F : C(AddCircle (2 * r), ℂ) :=
    ⟨AddCircle.liftIoc (2 * r) 0 φ, AddCircle.liftIoc_zero_continuous hφ_end hφ_cont.continuousOn⟩
  have hFt (x : ℝ) : F (x : AddCircle (2 * r)) = φ x := by
    change AddCircle.liftIoc (2 * r) 0 φ (x : AddCircle (2 * r)) = φ x
    have heq : AddCircle.liftIoc (2 * r) 0 φ (x : AddCircle (2 * r)) =
        hper.lift (x : AddCircle (2 * r)) := by
      obtain ⟨s, hs, hst⟩ := AddCircle.eq_coe_Ioc (x : AddCircle (2 * r))
      rw [← hst, AddCircle.liftIoc_zero_coe_apply hs, Function.Periodic.lift_coe]
    exact heq.trans (hper.lift_coe x)
  have hF_coeff (k : ℤ) : fourierCoeff (⇑F) k = periodicFourierCoeff r φ k := by
    rw [fourierCoeff_eq_intervalIntegral (⇑F) k 0, zero_add,
      periodicFourierCoeff_eq_fourierCoeffOn hr, fourierCoeffOn_eq_integral, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [hFt x]
  have hsumm : Summable (fourierCoeff (⇑F)) := by
    refine Summable.of_norm ?_
    simp_rw [hF_coeff]
    exact summable_norm_periodicFourierCoeff_of_norm_le hr hper hψm
      (fun s hs ↦ hM ⟨s, hs, rfl⟩) hint
  refine ⟨F, hFt, ?_⟩
  simpa only [hF_coeff] using hasSum_fourier_series_of_summable hsumm

private lemma fourier_mul_coeff_eq {r : ℝ} (hr : 0 < r) (a : ℤ → ℂ) (k : ℤ) (t : ℝ) :
    (a k • fourier (T := 2 * r) k) (t : AddCircle (2 * r)) =
      a k * Complex.exp (Complex.I * t * Real.pi * k / r) := by
  rw [ContinuousMap.smul_apply, smul_eq_mul, fourier_coe_apply]
  congr 2
  push_cast
  field_simp [hr.ne']

/-- **Everywhere pointwise Fourier series reconstruction**: under the hypotheses of
`summable_norm_periodicFourierCoeff`, for every `t : ℝ`,
`HasSum (fun k ↦ periodicFourierCoeff r φ k * exp (I * t * π * k / r)) (φ t)`. -/
theorem hasSum_periodicFourierCoeff_mul_exp {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (t : ℝ) :
    HasSum
      (fun k : ℤ ↦ periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r))
      (φ t) := by
  obtain ⟨F, hFt, hF_sum⟩ := hasSum_circle_fourier_of_periodic hr hper hψm hbdd hint
  have hpt := (ContinuousMap.evalCLM ℂ (t : AddCircle (2 * r))).hasSum hF_sum
  rw [ContinuousMap.evalCLM_apply, hFt t] at hpt
  exact hpt.congr_fun fun k ↦ by
    simpa only [ContinuousMap.evalCLM_apply] using
      (fourier_mul_coeff_eq hr (periodicFourierCoeff r φ) k t).symm

/-- **Unconditional global uniform convergence on `ℝ`**: the finite partial sums over `Finset ℤ`
converge uniformly on all of `ℝ` to `φ`. -/
theorem tendstoUniformly_finset_periodicFourierCoeff {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) :
    TendstoUniformly
      (fun S : Finset ℤ ↦ fun t : ℝ ↦
        ∑ k ∈ S, periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r))
      φ atTop := by
  obtain ⟨F, hFt, hF_sum⟩ := hasSum_circle_fourier_of_periodic hr hper hψm hbdd hint
  have : Fact (0 < 2 * r) := ⟨by positivity⟩
  rw [HasSum, SummationFilter.unconditional_filter] at hF_sum
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hF_sum (Metric.ball_mem_nhds F hε)] with S hS t
  rw [dist_comm]
  have hdiff :
      (∑ k ∈ S, periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r)) - φ t =
      ((∑ k ∈ S, periodicFourierCoeff r φ k • fourier (T := 2 * r) k) - F)
        (t : AddCircle (2 * r)) := by
    rw [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply, hFt t]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (fourier_mul_coeff_eq hr (periodicFourierCoeff r φ) k t).symm
  rw [dist_eq_norm, hdiff]
  exact (ContinuousMap.norm_coe_le_norm _ _).trans_lt
    (by simpa [Metric.mem_ball, dist_eq_norm] using hS)

/-- `tsum` form of `FourierSeries.hasSum_periodicFourierCoeff_mul_exp`. -/
theorem tsum_periodicFourierCoeff_mul_exp {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (t : ℝ) :
    ∑' k : ℤ, periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r) = φ t :=
  (hasSum_periodicFourierCoeff_mul_exp hr hper hψm hbdd hint t).tsum_eq

/-- **Uniform symmetric-partial-sum error bound** for `n : ℕ` and every `t : ℝ`. -/
theorem norm_sub_partialSum_periodicFourierCoeff_le {r M : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hM : ∀ t ∈ Icc 0 (2 * r), ‖ψ t‖ ≤ M)
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (n : ℕ) (t : ℝ) :
    ‖φ t - ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r)‖ ≤
      r * M / Real.sqrt (3 * max 1 (n : ℝ)) := by
  have hbdd : BddAbove ((fun s ↦ ‖ψ s‖) '' Icc 0 (2 * r)) :=
    ⟨M, by rintro _ ⟨s, hs, rfl⟩; exact hM s hs⟩
  have hpt := hasSum_periodicFourierCoeff_mul_exp hr hper hψm hbdd hint t
  let f : ℤ → ℂ := fun k ↦
    periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r)
  let S : Finset ℤ := Finset.Icc (-(n : ℤ)) n
  have hfin : HasSum (fun k : ℤ ↦ if k ∈ S then f k else 0) (∑ k ∈ S, f k) := by
    have h0 : HasSum (fun k : ℤ ↦ if k ∈ S then f k else 0)
        (∑ k ∈ S, if k ∈ S then f k else 0) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ (hk h).elim
    rwa [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun h ↦ (h hk).elim] at h0
  have htail_hasSum :
      HasSum (fun k : ℤ ↦ if n < k.natAbs then f k else 0) (φ t - ∑ k ∈ S, f k) := by
    refine (hpt.sub hfin).congr_fun fun k ↦ ?_
    have hmem : k ∈ S ↔ k.natAbs ≤ n := by simp only [S, Finset.mem_Icc]; omega
    by_cases hk : n < k.natAbs
    · have hnot : k ∉ S := by rw [hmem]; omega
      simp [hk, hnot, f]
    · have hin : k ∈ S := by rw [hmem]; omega
      simp [hk, hin, f]
  have hnorm_eq (k : ℤ) : ‖if n < k.natAbs then f k else 0‖ =
      if n < k.natAbs then ‖periodicFourierCoeff r φ k‖ else 0 := by
    split_ifs
    · have hre : (Complex.I * (t : ℂ) * Real.pi * k / r).re = 0 := by
        have h : Complex.I * (t : ℂ) * Real.pi * k / r =
            (((t * Real.pi * k / r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [h]; simp
      simp only [f, norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
    · simp
  have hsumm_norm : Summable fun k : ℤ ↦ ‖if n < k.natAbs then f k else 0‖ := by
    simp_rw [hnorm_eq]
    exact (summable_and_tail_bound_aux hr hper hψm hM hint n).1
  rw [← htail_hasSum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hsumm_norm).trans ?_
  simp_rw [hnorm_eq]
  exact tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le hr hper hψm hM hint n

/-- `sSup` version of `FourierSeries.norm_sub_partialSum_periodicFourierCoeff_le`. -/
theorem norm_sub_partialSum_periodicFourierCoeff_le_sSup {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) (n : ℕ) (t : ℝ) :
    ‖φ t - ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r)‖ ≤
      r * sSup ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)) / Real.sqrt (3 * max 1 (n : ℝ)) :=
  norm_sub_partialSum_periodicFourierCoeff_le hr hper hψm
    (fun s hs ↦ le_csSup hbdd ⟨s, hs, rfl⟩) hint n t

/-- **Global uniform convergence on `ℝ`** of the symmetric Fourier partial sums to `φ`. -/
theorem tendstoUniformly_partialSum_periodicFourierCoeff {r : ℝ} (hr : 0 < r) {φ ψ : ℝ → ℂ}
    (hper : Function.Periodic φ (2 * r))
    (hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * r))))
    (hbdd : BddAbove ((fun t ↦ ‖ψ t‖) '' Icc 0 (2 * r)))
    (hint : ∀ t ∈ Icc 0 (2 * r), φ t - φ 0 = ∫ s in (0 : ℝ)..t, ψ s) :
    TendstoUniformly
      (fun N : ℕ ↦ fun t : ℝ ↦
        ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
          periodicFourierCoeff r φ k * Complex.exp (Complex.I * t * Real.pi * k / r))
      φ atTop := by
  obtain ⟨M, hM_raw⟩ := hbdd
  have hM : ∀ s ∈ Icc 0 (2 * r), ‖ψ s‖ ≤ M := fun s hs ↦ hM_raw ⟨s, hs, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg (ψ 0)).trans (hM 0 ⟨le_rfl, by positivity⟩)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have htend : Tendsto (fun N : ℕ ↦ r * M / Real.sqrt (3 * max 1 (N : ℝ))) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun N : ℕ ↦ Real.sqrt (3 * max 1 (N : ℝ))) atTop atTop := by
      refine Real.tendsto_sqrt_atTop.comp ?_
      refine Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) ?_
      exact tendsto_atTop_mono (fun N : ℕ ↦ le_max_right (1 : ℝ) (N : ℝ))
        tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.div_atTop hsqrt
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with N hN t
  rw [dist_eq_norm]
  exact (norm_sub_partialSum_periodicFourierCoeff_le hr hper hψm hM hint N t).trans_lt hN

end MainTheorems

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- A `2`-periodic piecewise-linear triangle wave (`r = 1`), continuous and Lipschitz but not
differentiable at `t = 1`. -/
def triangleWave (t : ℝ) : ℂ := ((|2 * Int.fract (t / 2) - 1| : ℝ) : ℂ)

/-- Definitional unfolding of `FourierSeries.triangleWave`. -/
theorem triangleWave_def (t : ℝ) :
    triangleWave t = ((|2 * Int.fract (t / 2) - 1| : ℝ) : ℂ) := rfl

/-- Bounded measurable density for `triangleWave` on `[0, 2]`: `-1` on `[0, 1]` and `1` on
`(1, 2]`. -/
def triangleWaveDeriv (s : ℝ) : ℂ := if s ≤ 1 then -1 else 1

/-- Definitional unfolding of `FourierSeries.triangleWaveDeriv`. -/
theorem triangleWaveDeriv_def (s : ℝ) :
    triangleWaveDeriv s = if s ≤ 1 then -1 else 1 := rfl

/-- `triangleWave` is `2`-periodic (`2 * 1`-periodic). -/
theorem periodic_triangleWave : Function.Periodic triangleWave (2 * 1) := by
  intro t
  simp only [triangleWave_def, mul_one]
  congr 2
  rw [add_div, div_self two_ne_zero, Int.fract_add_one]

private lemma triangleWave_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc 0 2) :
    triangleWave t = ((|t - 1| : ℝ) : ℂ) := by
  rw [triangleWave_def]
  rcases lt_or_eq_of_le ht.2 with hlt | rfl
  · have hfr : Int.fract (t / 2) = t / 2 :=
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith⟩
    rw [hfr]
    congr 2
    ring
  · norm_num

/-- On `[0, 2]`, `triangleWave` is the indefinite integral of `triangleWaveDeriv`. -/
theorem triangleWave_sub_eq_integral {t : ℝ} (ht : t ∈ Icc 0 (2 * 1)) :
    triangleWave t - triangleWave 0 = ∫ s in (0 : ℝ)..t, triangleWaveDeriv s := by
  have ht' : t ∈ Icc (0 : ℝ) 2 := by simpa using ht
  rw [triangleWave_eq_of_mem_Icc ht', triangleWave_eq_of_mem_Icc ⟨le_rfl, by norm_num⟩]
  simp only [zero_sub, abs_neg, abs_one, Complex.ofReal_one]
  rcases le_or_gt t 1 with hle | hgt
  · have hcongr : EqOn triangleWaveDeriv (fun _ ↦ (-1 : ℂ)) (uIoc 0 t) := by
      intro s hs
      rw [uIoc_of_le ht'.1] at hs
      simp [triangleWaveDeriv_def, hs.2.trans hle]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hcongr hs)]
    simp only [intervalIntegral.integral_const, Complex.real_smul, sub_zero]
    rw [abs_of_nonpos (by linarith)]
    push_cast
    ring
  · have hint1 : IntervalIntegrable triangleWaveDeriv volume 0 1 := by
      refine ((continuous_const : Continuous fun _ : ℝ ↦ (-1 : ℂ)).intervalIntegrable
        (0 : ℝ) 1).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine ae_of_all _ fun s hs ↦ ?_
      rw [uIoc_of_le zero_le_one] at hs
      simp [triangleWaveDeriv_def, hs.2]
    have hint2 : IntervalIntegrable triangleWaveDeriv volume 1 t := by
      refine ((continuous_const : Continuous fun _ : ℝ ↦ (1 : ℂ)).intervalIntegrable
        (1 : ℝ) t).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine ae_of_all _ fun s hs ↦ ?_
      rw [uIoc_of_le hgt.le] at hs
      simp [triangleWaveDeriv_def, not_le.mpr hs.1]
    have h1 : ∫ s in (0 : ℝ)..1, triangleWaveDeriv s = -1 := by
      have hcongr : EqOn triangleWaveDeriv (fun _ ↦ (-1 : ℂ)) (uIoc 0 1) := by
        intro s hs
        rw [uIoc_of_le zero_le_one] at hs
        simp [triangleWaveDeriv_def, hs.2]
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hcongr hs)]
      simp
    have h2 : ∫ s in (1 : ℝ)..t, triangleWaveDeriv s = ((t - 1 : ℝ) : ℂ) := by
      have hcongr : EqOn triangleWaveDeriv (fun _ ↦ (1 : ℂ)) (uIoc 1 t) := by
        intro s hs
        rw [uIoc_of_le hgt.le] at hs
        simp [triangleWaveDeriv_def, not_le.mpr hs.1]
      rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ hcongr hs)]
      simp [Complex.real_smul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, h1, h2,
      abs_of_nonneg (by linarith)]
    push_cast
    ring

/-- The real profile of `triangleWave` is not differentiable at the corner `t = 1`. -/
theorem not_differentiableAt_triangleWave_one :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ |2 * Int.fract (t / 2) - 1|) 1 := by
  intro hdiff
  have hagree : (fun t : ℝ ↦ |2 * Int.fract (t / 2) - 1|) =ᶠ[𝓝 (1 : ℝ)]
      (fun t : ℝ ↦ |t - 1|) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)] with t ht
    have hfr : Int.fract (t / 2) = t / 2 :=
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hfr]
    congr 1
    ring
  have hd_abs : HasDerivAt (fun t : ℝ ↦ |t - 1|) (deriv (fun t : ℝ ↦ |t - 1|) 1) 1 :=
    (hdiff.congr_of_eventuallyEq hagree.symm).hasDerivAt
  have hd_right : HasDerivWithinAt (fun t : ℝ ↦ t - 1) (deriv (fun t : ℝ ↦ |t - 1|) 1) (Ici 1) 1 :=
    hd_abs.hasDerivWithinAt.congr (fun t ht ↦ (abs_of_nonneg (sub_nonneg.2 ht)).symm) (by simp)
  have hd_left : HasDerivWithinAt (fun t : ℝ ↦ 1 - t) (deriv (fun t : ℝ ↦ |t - 1|) 1) (Iic 1) 1 :=
    hd_abs.hasDerivWithinAt.congr
      (fun t ht ↦ by rw [abs_of_nonpos (sub_nonpos.2 ht)]; ring) (by simp)
  have h1 : deriv (fun t : ℝ ↦ |t - 1|) 1 = 1 :=
    (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv _ hd_right
      (((hasDerivAt_id (1 : ℝ)).sub_const 1).hasDerivWithinAt)
  have hneg1 : deriv (fun t : ℝ ↦ |t - 1|) 1 = -1 :=
    (uniqueDiffWithinAt_Iic (1 : ℝ)).eq_deriv _ hd_left
      (((hasDerivAt_id (1 : ℝ)).const_sub 1).hasDerivWithinAt)
  linarith

private lemma aestronglyMeasurable_triangleWaveDeriv :
    AEStronglyMeasurable triangleWaveDeriv (volume.restrict (Ioc 0 (2 * 1))) := by
  have hmeas : Measurable triangleWaveDeriv :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact hmeas.aestronglyMeasurable

private lemma norm_triangleWaveDeriv_eq_one (s : ℝ) : ‖triangleWaveDeriv s‖ = 1 := by
  rw [triangleWaveDeriv_def]; split_ifs <;> simp

/-- **Non-vacuity witness 1**: the non-differentiable `2`-periodic triangle wave satisfies the
quantitative Fourier tail bound `∑_{|k|>n} |a_k| ≤ 1 / √(3 * max 1 n)`. -/
theorem triangleWave_tail_bound (n : ℕ) :
    ∑' k : ℤ, (if n < k.natAbs then ‖periodicFourierCoeff 1 triangleWave k‖ else 0) ≤
      1 / Real.sqrt (3 * max 1 (n : ℝ)) := by
  simpa using tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le (r := 1) (M := 1) one_pos
    periodic_triangleWave aestronglyMeasurable_triangleWaveDeriv
    (fun s _ ↦ (norm_triangleWaveDeriv_eq_one s).le)
    (fun t ht ↦ triangleWave_sub_eq_integral ht) n

/-- **Non-vacuity witness 1 (Fourier representation)**: the Fourier series of `triangleWave`
converges unconditionally everywhere on `ℝ` to `triangleWave t`. -/
theorem hasSum_triangleWave (t : ℝ) :
    HasSum
      (fun k : ℤ ↦
        periodicFourierCoeff 1 triangleWave k * Complex.exp (Complex.I * t * Real.pi * k))
      (triangleWave t) := by
  have hbdd : BddAbove ((fun s ↦ ‖triangleWaveDeriv s‖) '' Icc 0 (2 * 1)) :=
    ⟨1, by rintro _ ⟨s, _, rfl⟩; exact (norm_triangleWaveDeriv_eq_one s).le⟩
  simpa using hasSum_periodicFourierCoeff_mul_exp one_pos periodic_triangleWave
    aestronglyMeasurable_triangleWaveDeriv hbdd (fun s hs ↦ triangleWave_sub_eq_integral hs) t

/-- A `2`-periodic sine wave `t ↦ sin (π t)` (`r = 1`), giving a smooth non-vacuity witness with
explicit Fourier coefficients. -/
def sineWave (t : ℝ) : ℂ := (Real.sin (Real.pi * t) : ℂ)

/-- Definitional unfolding of `FourierSeries.sineWave`. -/
theorem sineWave_def (t : ℝ) : sineWave t = (Real.sin (Real.pi * t) : ℂ) := rfl

/-- Exact Fourier coefficients of `sineWave`: `1 / (2i)` at `k = 1`, `-1 / (2i)` at `k = -1`,
and `0` elsewhere. -/
theorem periodicFourierCoeff_sineWave (k : ℤ) :
    periodicFourierCoeff 1 sineWave k =
      if k = 1 then (2 * Complex.I)⁻¹ else if k = -1 then -(2 * Complex.I)⁻¹ else 0 := by
  rw [periodicFourierCoeff_eq_fourierCoeffOn one_pos]
  have heq : sineWave = fun t : ℝ ↦
      (2 * Complex.I)⁻¹ * fourier (1 : ℤ) (t : AddCircle (2 * (1 : ℝ) - 0)) +
        (-(2 * Complex.I)⁻¹) * fourier (-1 : ℤ) (t : AddCircle (2 * (1 : ℝ) - 0)) := by
    ext t
    rw [sineWave_def, fourier_coe_apply, fourier_coe_apply, Complex.ofReal_sin, Complex.sin]
    push_cast
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * 1 * t / (2 * 1 - 0) =
        (Real.pi * t : ℂ) * Complex.I := by ring
    have h2 : 2 * (Real.pi : ℂ) * Complex.I * (-1 : ℂ) * t / (2 * 1 - 0) =
        -((Real.pi * t : ℂ) * Complex.I) := by ring
    rw [h1, h2]
    field_simp [Complex.I_ne_zero]
    simp only [Complex.I_sq]
    ring
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (2 * Complex.I)⁻¹ * fourier (1 : ℤ) (t : AddCircle (2 * (1 : ℝ) - 0)))
      volume 0 (2 * 1) :=
    (Continuous.const_mul
      ((fourier (1 : ℤ)).continuous.comp (AddCircle.continuous_mk' _)) _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (-(2 * Complex.I)⁻¹) * fourier (-1 : ℤ) (t : AddCircle (2 * (1 : ℝ) - 0)))
      volume 0 (2 * 1) :=
    (Continuous.const_mul
      ((fourier (-1 : ℤ)).continuous.comp (AddCircle.continuous_mk' _)) _).intervalIntegrable _ _
  rw [heq, TauCeti.fourierCoeffOn_add (by norm_num : (0 : ℝ) < 2 * 1) hint1 hint2,
    fourierCoeffOn.const_mul, fourierCoeffOn.const_mul,
    TauCeti.fourierCoeffOn_fourier, TauCeti.fourierCoeffOn_fourier]
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

/-- Exact `n = 0` tail sum of `sineWave`, verifying `∑_{|k|>0} |a_k| = 1 ≤ π / √3`. -/
theorem sineWave_tail_zero_eq_one :
    ∑' k : ℤ, (if (0 : ℕ) < k.natAbs then ‖periodicFourierCoeff 1 sineWave k‖ else 0) = 1 := by
  have hsupp : ∀ k : ℤ, k ∉ ({1, -1} : Finset ℤ) →
      (if (0 : ℕ) < k.natAbs then ‖periodicFourierCoeff 1 sineWave k‖ else 0) = 0 := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    split_ifs with hpos
    · simp [periodicFourierCoeff_sineWave, hk.1, hk.2]
    · rfl
  rw [tsum_eq_sum hsupp]
  have h1ne : (1 : ℤ) ≠ -1 := by decide
  rw [Finset.sum_pair h1ne]
  simp [periodicFourierCoeff_sineWave, Complex.norm_I]
  norm_num

/-- **Non-vacuity witness 2**: the `2`-periodic sine wave satisfies the exact tail sum bound
with `M = π`. -/
theorem sineWave_tail_bound (n : ℕ) :
    ∑' k : ℤ, (if n < k.natAbs then ‖periodicFourierCoeff 1 sineWave k‖ else 0) ≤
      Real.pi / Real.sqrt (3 * max 1 (n : ℝ)) := by
  have hper : Function.Periodic sineWave (2 * 1) := fun t ↦ by
    simp only [sineWave_def, mul_one]
    rw [show Real.pi * (t + 2) = Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]
  let ψ : ℝ → ℂ := fun s ↦ ((Real.pi * Real.cos (Real.pi * s) : ℝ) : ℂ)
  have hψm : AEStronglyMeasurable ψ (volume.restrict (Ioc 0 (2 * 1))) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
  have hM : ∀ s ∈ Icc 0 (2 * 1), ‖ψ s‖ ≤ Real.pi := fun s _ ↦ by
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.pi_pos]
    exact mul_le_of_le_one_right Real.pi_pos.le (Real.abs_cos_le_one _)
  have hint : ∀ t ∈ Icc 0 (2 * 1), sineWave t - sineWave 0 = ∫ s in (0 : ℝ)..t, ψ s := fun t _ ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt sineWave (ψ s) s := fun s _ ↦ by
      have hmul : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi s := by
        simpa [mul_comm] using (hasDerivAt_id s).mul_const Real.pi
      have hreal : HasDerivAt (fun u : ℝ ↦ Real.sin (Real.pi * u))
          (Real.pi * Real.cos (Real.pi * s)) s := by
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (Real.pi * s)).comp s hmul
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hreal
    have hci : IntervalIntegrable ψ volume 0 t :=
      (Complex.continuous_ofReal.comp (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci).symm
  simpa using tsum_ite_natAbs_gt_norm_periodicFourierCoeff_le one_pos hper hψm hM hint n

/-- A `2`-periodic jump step function (`1` on `(0, 1)` mod `2`, `0` on `[1, 2)` mod `2`), bounded
and measurable, demonstrating sharpness of the integral-representation hypothesis. -/
def halfPeriodStepWave (t : ℝ) : ℂ := if Int.fract (t / 2) < 1 / 2 then 1 else 0

/-- Definitional unfolding of `FourierSeries.halfPeriodStepWave`. -/
theorem halfPeriodStepWave_def (t : ℝ) :
    halfPeriodStepWave t = if Int.fract (t / 2) < 1 / 2 then 1 else 0 := rfl

/-- `halfPeriodStepWave` is `2`-periodic (`2 * 1`-periodic). -/
theorem periodic_halfPeriodStepWave : Function.Periodic halfPeriodStepWave (2 * 1) := by
  intro t
  simp only [halfPeriodStepWave_def, mul_one]
  rw [add_div, div_self two_ne_zero, Int.fract_add_one]

/-- `halfPeriodStepWave` is uniformly bounded by `1` on `ℝ`. -/
theorem norm_halfPeriodStepWave_le_one (t : ℝ) : ‖halfPeriodStepWave t‖ ≤ 1 := by
  rw [halfPeriodStepWave_def]; split_ifs <;> norm_num

/-- At every odd positive frequency `2m + 1`, the Fourier coefficient of `halfPeriodStepWave`
has modulus `(π (2m + 1))⁻¹`. -/
theorem norm_periodicFourierCoeff_halfPeriodStepWave_odd (m : ℕ) :
    ‖periodicFourierCoeff 1 halfPeriodStepWave (2 * (m : ℤ) + 1)‖ =
      1 / (Real.pi * (2 * (m : ℝ) + 1)) := by
  set k : ℤ := 2 * (m : ℤ) + 1
  have hk_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
  have hk_cast : (k : ℝ) = 2 * (m : ℝ) + 1 := by simp [k]
  set c : ℂ := -Complex.I * Real.pi * k
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, Complex.I_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Int.cast_eq_zero, false_or]
    omega
  have hcoeff : periodicFourierCoeff 1 halfPeriodStepWave k =
      (Complex.exp c - 1) / (2 * c) := by
    rw [periodicFourierCoeff_def]
    have hind : EqOn
        (fun t : ℝ ↦ Complex.exp (-Complex.I * t * Real.pi * k / (1 : ℝ)) * halfPeriodStepWave t)
        (Set.indicator (Ioo 0 1) fun t : ℝ ↦ Complex.exp (c * t)) (Ioo 0 2) := by
      intro t ht
      dsimp only
      have hct : -Complex.I * (t : ℂ) * Real.pi * k / ((1 : ℝ) : ℂ) = c * t := by
        simp only [c, Complex.ofReal_one, div_one]
        ring
      rw [hct]
      by_cases ht1 : t < 1
      · have hfr : Int.fract (t / 2) = t / 2 :=
          Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hlt : Int.fract (t / 2) < 2⁻¹ := by rw [hfr]; linarith
        simp [halfPeriodStepWave_def, hlt, indicator_of_mem (show t ∈ Ioo 0 1 from ⟨ht.1, ht1⟩)]
      · have hfr : Int.fract (t / 2) = t / 2 :=
          Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hnlt : ¬ Int.fract (t / 2) < 2⁻¹ := by rw [hfr]; linarith
        simp [halfPeriodStepWave_def, hnlt,
          indicator_of_notMem (show t ∉ Ioo 0 1 from fun h ↦ ht1 h.2)]
    have hinter : Ioo (0 : ℝ) 2 ∩ Ioo 0 1 = Ioo 0 1 :=
      inter_eq_right.2 (Ioo_subset_Ioo_right (by norm_num))
    rw [show (2 * (1 : ℝ) : ℂ) = 2 by norm_num,
      show (2 * (1 : ℝ)) = 2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc,
      integral_Icc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hind,
      setIntegral_indicator measurableSet_Ioo, hinter, ← integral_Icc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex hc_ne, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
    ring
  have hexp : Complex.exp c = -1 := by
    have hsplit : c = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
      simp only [c, k]; push_cast; ring
    rw [hsplit, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    norm_num
  rw [hcoeff, hexp, norm_div]
  have hnum : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
  have hden : ‖2 * c‖ = 2 * Real.pi * (2 * (m : ℝ) + 1) := by
    simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, ← Complex.ofReal_intCast,
      hk_cast, Real.norm_of_nonneg hk_pos.le]
    ring
  rw [hnum, hden]
  field_simp

/-- **Sharpness witness (failure of absolute summability)**: the bounded `2`-periodic jump step
function `halfPeriodStepWave` does not have absolutely summable Fourier coefficients. -/
theorem not_summable_norm_periodicFourierCoeff_halfPeriodStepWave :
    ¬ Summable fun k : ℤ ↦ ‖periodicFourierCoeff 1 halfPeriodStepWave k‖ := by
  intro hs
  have hinj : Function.Injective fun m : ℕ ↦ (2 * (m : ℤ) + 1 : ℤ) := fun a b h ↦ by
    dsimp only at h; omega
  have hodd : Summable fun m : ℕ ↦ 1 / (Real.pi * (2 * (m : ℝ) + 1)) := by
    simpa only [Function.comp_def, norm_periodicFourierCoeff_halfPeriodStepWave_odd] using
      hs.comp_injective hinj
  have hharm : Summable fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (hodd.mul_left (2 * Real.pi))
    have hle : 2 * (m : ℝ) + 1 ≤ 2 * ((m : ℝ) + 1) := by linarith
    calc (((m + 1 : ℕ) : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by push_cast; rw [one_div]
      _ = 2 * Real.pi * (1 / (Real.pi * (2 * ((m : ℝ) + 1)))) := by field_simp
      _ ≤ 2 * Real.pi * (1 / (Real.pi * (2 * (m : ℝ) + 1))) := by gcongr
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hharm)

/-- `fourierCoeffOn` version of
`FourierSeries.not_summable_norm_periodicFourierCoeff_halfPeriodStepWave`. -/
theorem not_summable_norm_fourierCoeffOn_halfPeriodStepWave :
    ¬ Summable fun k : ℤ ↦
      ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 2) halfPeriodStepWave k‖ := by
  have heq :
      (fun k : ℤ ↦ ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 2) halfPeriodStepWave k‖) =
        fun k : ℤ ↦ ‖periodicFourierCoeff 1 halfPeriodStepWave k‖ := by
    ext k
    congr 1
    rw [periodicFourierCoeff_def, fourierCoeffOn_eq_integral, sub_zero, one_div,
      Complex.real_smul]
    simp only [Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_one, mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [fourier_coe_apply, smul_eq_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (-k : ℤ) * t / (2 : ℝ)) =
        Complex.exp (-Complex.I * t * Real.pi * k / (1 : ℝ)) := by
      congr 1
      push_cast
      ring
    rw [hexp, Complex.ofReal_one]
  rw [heq]
  exact not_summable_norm_periodicFourierCoeff_halfPeriodStepWave

/-- **Sharpness witness (obstruction to integral representation)**: `halfPeriodStepWave` cannot
satisfy `φ t - φ 0 = ∫ s in 0..t, ψ s` on `[0, 2]` for any interval-integrable density `ψ`. -/
theorem not_exists_integral_rep_halfPeriodStepWave :
    ¬ ∃ ψ : ℝ → ℂ, IntervalIntegrable ψ volume 0 2 ∧
      ∀ t ∈ Icc 0 2, halfPeriodStepWave t - halfPeriodStepWave 0 = ∫ s in (0 : ℝ)..t, ψ s := by
  rintro ⟨ψ, hψ, hint⟩
  have hcont : Continuous halfPeriodStepWave :=
    continuous_of_periodic_of_sub_eq_integral one_pos periodic_halfPeriodStepWave
      (by simpa using hψ) (by simpa using hint)
  have hlim : Tendsto halfPeriodStepWave (𝓝[<] 1) (𝓝 (halfPeriodStepWave 1)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : halfPeriodStepWave 1 = 0 := by norm_num [halfPeriodStepWave_def]
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), halfPeriodStepWave t = 1 := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hfr : Int.fract (t / 2) = t / 2 :=
      Int.fract_eq_self.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlt : Int.fract (t / 2) < 1 / 2 := by rw [hfr]; linarith [ht.2]
    have hlt' : Int.fract (t / 2) < 2⁻¹ := by simpa only [one_div] using hlt
    simp [halfPeriodStepWave_def, hlt']
  have hlim1 : Tendsto halfPeriodStepWave (𝓝[<] 1) (𝓝 1) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have h01 : (0 : ℂ) = 1 := h1 ▸ tendsto_nhds_unique hlim hlim1
  norm_num at h01

end Witnesses

end FourierSeries

end
