/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ExponentialSectionAsymptotics
public import PaperLib.Analysis.Complex.MeasureCauchyTransform.PolynomialZero
public import PaperLib.Analysis.Complex.SzegoCurve
public import PaperLib.Analysis.SpecialFunctions.ConfluentHypergeometric
public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# Szegő's Limit Theorem for Zeros of Rescaled Exponential Partial Sums

This module formalizes Szegő's (1924) zero-distribution limit theorem for the rescaled
exponential Taylor section polynomials $p_r(r z) = \sum_{k=0}^r \frac{(r z)^k}{k!}$, building
on the uniform asymptotics in `PaperLib.Analysis.Complex.ExponentialSectionAsymptotics`:

1. **Laguerre identity and Eneström–Kakeya root enclosure**:
   `Complex.expSectionPoly r` equals `((-1)^r • L_r^{(-r - 1)})(r z)` and has all roots in
   `Metric.closedBall (0 : ℂ) 1` via `Polynomial.norm_le_one_of_monotone_coeff`.
2. **Normalized empirical zero-counting measure and Cauchy-transform limits**:
   `Complex.expSectionZeroMeasure r` (`Complex.expSectionZeroProbMeasure r hr` for `1 ≤ r`) is
   supported in `Metric.closedBall (0 : ℂ) 1`, and its Cauchy transform converges to that of
   `Complex.szegoMeasure` on `Complex.szegoInterior` and `Complex.szegoExterior`.
3. **Cauchy–Pompeiu uniqueness and Prokhorov convergence**:
   Any probability measure supported in `Metric.closedBall (0 : ℂ) 1` whose Cauchy transform
   agrees with that of `Complex.szegoMeasure` off `Complex.szegoCurve` equals
   `Complex.szegoMeasure` (proved via Cauchy–Pompeiu and Stone–Weierstrass), whence Prokhorov
   compactness gives `Tendsto (fun n ↦ expSectionZeroProbMeasure (n + 1) _) atTop (𝓝 szegoMeasure)`
   under standard Lean axioms.

## Main declarations

* `Complex.genLaguerre_neg_succ_comp_eq_expSectionPoly`,
  `Complex.norm_le_one_of_mem_roots_expSectionPoly`: Laguerre identity and unit-disk root bound.
* `Complex.expSectionZeroMeasure`, `Complex.expSectionZeroProbMeasure`,
  `Complex.support_expSectionZeroMeasure_subset_closedBall`: normalized empirical zero-counting
  measure and support enclosure.
* `Complex.tendsto_cauchyTransform_expSectionZeroMeasure_szegoInterior`,
  `Complex.tendsto_cauchyTransform_expSectionZeroMeasure_szegoExterior`: Cauchy-transform limits.
* `Complex.eq_szegoMeasure_of_support_subset_of_cauchyTransform_eq`,
  `Complex.tendsto_expSectionZeroProbMeasure_szegoMeasure`: uniqueness and Szegő's 1924 limit
  theorem under standard Lean axioms.
-/

public section

namespace Complex

open Filter MeasureTheory Metric Polynomial Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Polynomial

/-! ### 1. Generalized Laguerre identity and Eneström–Kakeya root enclosure -/

/-- Generalized Laguerre polynomial identity:
`(-1 : ℂ) ^ r • genLaguerre ℂ (-(r : ℂ) - 1) r = ∑ k ∈ range (r + 1), C (k ! : ℂ)⁻¹ * X ^ k`. -/
theorem genLaguerre_neg_succ_eq (r : ℕ) :
    (-1 : ℂ) ^ r • genLaguerre ℂ (-(r : ℂ) - 1) r =
      ∑ k ∈ Finset.range (r + 1), C ((Nat.factorial k : ℂ)⁻¹) * X ^ k := by
  ext k
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_genLaguerre, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, smul_eq_mul]
      have harg : (-(r : ℂ) - 1) + (r : ℂ) = (-1 : ℂ) := by ring
      have hch : Ring.choose (-1 : ℂ) (r - k) = (-1 : ℂ) ^ (r - k) := by
        rw [Ring.choose_neg (1 : ℂ) (r - k), add_sub_cancel_left, Ring.choose_natCast,
          Nat.choose_self, Nat.cast_one, Int.negOnePow_def, Units.smul_def]
        simp
      rw [harg, hch]
      calc (-1 : ℂ) ^ r * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (r - k) / (Nat.factorial k : ℂ))
          = ((-1 : ℂ) ^ (r + k + (r - k))) / (Nat.factorial k : ℂ) := by
            rw [← mul_div_assoc, ← mul_assoc, ← pow_add, ← pow_add]
        _ = (Nat.factorial k : ℂ)⁻¹ := by
            rw [show r + k + (r - k) = 2 * r by omega, pow_mul, neg_one_sq, one_pow, one_div]
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · simp only [hk, ↓reduceIte, smul_zero]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

/-- Rescaled Laguerre identity:
`((-1 : ℂ) ^ r • genLaguerre ℂ (-(r : ℂ) - 1) r).comp (C (r : ℂ) * X) = expSectionPoly r`. -/
theorem genLaguerre_neg_succ_comp_eq_expSectionPoly (r : ℕ) :
    ((-1 : ℂ) ^ r • genLaguerre ℂ (-(r : ℂ) - 1) r).comp (C (r : ℂ) * X) = expSectionPoly r := by
  rw [genLaguerre_neg_succ_eq, expSectionPoly_def, sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
    inv_mul_eq_div]

/-- Evaluation identity linking generalized Laguerre polynomials to exponential partial sums:
`(-1 : ℂ) ^ r * (genLaguerre ℂ (-(r : ℂ) - 1) r).eval ((r : ℂ) * z) =`
`expPartialSum r ((r : ℂ) * z)`. -/
theorem genLaguerre_neg_succ_eval_eq_expPartialSum (r : ℕ) (z : ℂ) :
    (-1 : ℂ) ^ r * (genLaguerre ℂ (-(r : ℂ) - 1) r).eval ((r : ℂ) * z) =
      expPartialSum r ((r : ℂ) * z) := by
  have h := congrArg (eval z) (genLaguerre_neg_succ_comp_eq_expSectionPoly r)
  simpa [eval_comp, eval_expSectionPoly] using h

private noncomputable def expSectionPolyReal (r : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (r + 1), C (((r : ℝ) ^ k) / (Nat.factorial k : ℝ)) * X ^ k

private lemma coeff_expSectionPolyReal (r k : ℕ) :
    (expSectionPolyReal r).coeff k =
      if k ≤ r then ((r : ℝ) ^ k) / (Nat.factorial k : ℝ) else 0 := by
  rw [expSectionPolyReal, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k ≤ r
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : k ≠ j := by have := Finset.mem_range.mp hj; omega
    simp [hjk]

private lemma map_expSectionPolyReal (r : ℕ) :
    (expSectionPolyReal r).map (algebraMap ℝ ℂ) = expSectionPoly r := by
  rw [expSectionPolyReal, expSectionPoly_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.map_C]

/-- **Eneström–Kakeya root bound**: for `1 ≤ r`, every complex root `z` of
`Complex.expSectionPoly r` satisfies `‖z‖ ≤ 1`. -/
theorem norm_le_one_of_mem_roots_expSectionPoly {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : z ∈ (expSectionPoly r).roots) : ‖z‖ ≤ 1 := by
  have hdeg : ∀ k > r, (expSectionPolyReal r).coeff k = 0 := fun k hk ↦ by
    rw [coeff_expSectionPolyReal]; simp only [not_le.mpr hk, ↓reduceIte]
  have h0 : 0 ≤ (expSectionPolyReal r).coeff 0 := by
    rw [coeff_expSectionPolyReal]; simp only [Nat.zero_le, ↓reduceIte]; positivity
  have hmono :
      ∀ k < r, (expSectionPolyReal r).coeff k ≤ (expSectionPolyReal r).coeff (k + 1) := by
    intro k hk
    rw [coeff_expSectionPolyReal, coeff_expSectionPolyReal]
    simp only [hk.le, ↓reduceIte, show k + 1 ≤ r from hk]
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_div_mul_comm]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [one_le_div (Nat.cast_pos.mpr (Nat.succ_pos k))]
    exact_mod_cast (by omega : k + 1 ≤ r)
  have hr_pos : 0 < (expSectionPolyReal r).coeff r := by
    rw [coeff_expSectionPolyReal]; simp only [le_rfl, ↓reduceIte]
    have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    positivity
  have haeval : aeval z (expSectionPolyReal r) = 0 := by
    rw [aeval_def, ← eval_map, map_expSectionPolyReal]
    exact (mem_roots (expSectionPoly_ne_zero r)).mp hz
  exact norm_le_one_of_monotone_coeff hdeg h0 hmono hr_pos haeval

/-- For `1 ≤ r`, `Complex.expSectionPoly r` has no zeros outside `Metric.closedBall 0 1`. -/
theorem eval_expSectionPoly_ne_zero_of_one_lt_norm {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : 1 < ‖z‖) : (expSectionPoly r).eval z ≠ 0 := by
  intro hev
  have hmem : z ∈ (expSectionPoly r).roots :=
    (mem_roots (expSectionPoly_ne_zero r)).mpr hev
  exact (norm_le_one_of_mem_roots_expSectionPoly hr hmem).not_gt hz

/-! ### 2. Normalized empirical zero-counting measure -/

/-- The normalized empirical zero-counting measure
`μ_r = (r : ℝ≥0∞)⁻¹ • (expSectionPoly r).zeroCountingMeasure` of the `r`-th rescaled exponential
section polynomial (equal to `0` at `r = 0`). -/
noncomputable def expSectionZeroMeasure (r : ℕ) : Measure ℂ :=
  ((r : ℝ≥0∞)⁻¹) • (expSectionPoly r).zeroCountingMeasure

/-- Definitional unfolding of `Complex.expSectionZeroMeasure`. -/
theorem expSectionZeroMeasure_def (r : ℕ) :
    expSectionZeroMeasure r = ((r : ℝ≥0∞)⁻¹) • (expSectionPoly r).zeroCountingMeasure := by
  rfl

/-- At `r = 0`, `Complex.expSectionZeroMeasure 0 = 0`. -/
@[simp, grind =]
theorem expSectionZeroMeasure_zero : expSectionZeroMeasure 0 = 0 := by
  simp [expSectionZeroMeasure_def]

/-- Every `Complex.expSectionZeroMeasure r` is a finite Borel measure on `ℂ`. -/
instance instIsFiniteMeasureExpSectionZeroMeasure (r : ℕ) :
    IsFiniteMeasure (expSectionZeroMeasure r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [expSectionZeroMeasure_zero]; infer_instance
  · rw [expSectionZeroMeasure_def]
    exact Measure.smul_finite _ (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hr.ne'))

/-- For `1 ≤ r`, `Complex.expSectionZeroMeasure r` is a probability measure on `ℂ`. -/
theorem isProbabilityMeasure_expSectionZeroMeasure {r : ℕ} (hr : 1 ≤ r) :
    IsProbabilityMeasure (expSectionZeroMeasure r) := by
  refine ⟨?_⟩
  rw [expSectionZeroMeasure_def, smul_apply, zeroCountingMeasure_univ,
    natDegree_expSectionPoly, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top r)]

/-- The normalized empirical zero-counting measure `Complex.expSectionZeroMeasure r` packaged as a
`ProbabilityMeasure ℂ` for `1 ≤ r`. -/
noncomputable def expSectionZeroProbMeasure (r : ℕ) (hr : 1 ≤ r) : ProbabilityMeasure ℂ :=
  ⟨expSectionZeroMeasure r, isProbabilityMeasure_expSectionZeroMeasure hr⟩

/-- Underlying Borel measure of `Complex.expSectionZeroProbMeasure`. -/
@[simp, grind =]
theorem coe_expSectionZeroProbMeasure (r : ℕ) (hr : 1 ≤ r) :
    (expSectionZeroProbMeasure r hr : Measure ℂ) = expSectionZeroMeasure r := by
  rfl

/-- Support enclosure: for every `r : ℕ`,
`(expSectionZeroMeasure r).support ⊆ Metric.closedBall 0 1`. -/
theorem support_expSectionZeroMeasure_subset_closedBall (r : ℕ) :
    (expSectionZeroMeasure r).support ⊆ Metric.closedBall 0 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · intro z hz
    have hz_supp : z ∈ (expSectionPoly r).zeroCountingMeasure.support := by
      by_contra hz'
      obtain ⟨U, hU, hμU⟩ := Measure.notMem_support_iff_exists.mp hz'
      exact Measure.notMem_support_iff_exists.mpr
        ⟨U, hU, by rw [expSectionZeroMeasure_def, smul_apply, hμU, smul_zero]⟩ hz
    rw [support_zeroCountingMeasure_eq_coe_roots] at hz_supp
    exact mem_closedBall_zero_iff.mpr (norm_le_one_of_mem_roots_expSectionPoly hr hz_supp)

/-- Cauchy transform of `Complex.expSectionZeroMeasure r` at any point where
`(expSectionPoly r).eval z ≠ 0` (`1 ≤ r`):
`C^{μ_r}(z) = (expSectionPoly r).derivative.eval z / (r * (expSectionPoly r).eval z)`. -/
theorem complexCauchyTransform_expSectionZeroMeasure {r : ℕ} (hr : 1 ≤ r) {z : ℂ}
    (hz : (expSectionPoly r).eval z ≠ 0) :
    complexCauchyTransform (expSectionZeroMeasure r) z =
      (expSectionPoly r).derivative.eval z / ((r : ℂ) * (expSectionPoly r).eval z) := by
  have hsmul : expSectionZeroMeasure r =
      ((r : ℝ≥0)⁻¹) • (expSectionPoly r).zeroCountingMeasure := by
    rw [expSectionZeroMeasure_def, ENNReal.smul_def,
      ENNReal.coe_inv (Nat.cast_ne_zero.mpr (by omega)), ENNReal.coe_natCast]
  rw [hsmul, complexCauchyTransform_smul_nnreal, NNReal.coe_inv, NNReal.coe_natCast,
    Complex.ofReal_inv, Complex.ofReal_natCast, complexCauchyTransform_zeroCountingMeasure hz,
    inv_mul_eq_div, div_div, mul_comm]

/-! ### 3. Convergence of Cauchy transforms off `szegoCurve` -/

private lemma pow_div_factorial_mul_exp_le_one {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ r / ((r.factorial : ℝ) * Real.exp r) ≤ 1 := by
  have hst := Stirling.le_factorial_stirling r
  have hsqrt : 1 ≤ Real.sqrt (2 * Real.pi * r) := by
    refine Real.one_le_sqrt.mpr ?_
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hr' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    nlinarith
  have hexp : (r / Real.exp 1) ^ r = (r : ℝ) ^ r / Real.exp r := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
  rw [hexp] at hst
  have hle : (r : ℝ) ^ r / Real.exp r ≤ (r.factorial : ℝ) :=
    (one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans hst)
  rw [mul_comm (r.factorial : ℝ), ← div_div]
  exact (div_le_one (Nat.cast_pos.mpr r.factorial_pos)).mpr hle

/-- **Interior Cauchy-transform convergence**: for every `z ∈ Complex.szegoInterior`,
`complexCauchyTransform (expSectionZeroMeasure r) z → ∫ w, (z - w)⁻¹ ∂szegoMeasure = 1`. -/
theorem tendsto_cauchyTransform_expSectionZeroMeasure_szegoInterior {z : ℂ}
    (hz : z ∈ szegoInterior) :
    Tendsto (fun r : ℕ ↦ complexCauchyTransform (expSectionZeroMeasure r) z) atTop
      (𝓝 (∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ))) := by
  rw [integral_inv_sub_szegoMeasure_of_mem_szegoInterior hz]
  have hne := eventually_eval_expSectionPoly_ne_zero_on_compact_szegoInterior isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)
  have hlim_den := tendsto_expPartialSum_mul_exp_neg_of_mem_szegoInterior hz
  have hθ₂_lt : ‖szegoMap z‖ < 1 := by
    simpa [szegoMap_def] using (mem_szegoInterior_iff.mp hz).2
  have hlim_num : Tendsto (fun r : ℕ ↦
      Complex.exp (-((r : ℂ) * z)) * (((r : ℂ) * z) ^ r / (Nat.factorial r : ℂ)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hθ₂_lt)
    filter_upwards [eventually_ge_atTop 1] with r hr
    rw [norm_mul, Complex.norm_exp, norm_div, norm_pow, norm_mul, Complex.norm_natCast,
      Complex.norm_natCast]
    simp only [neg_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero]
    have hnorm_eq :
        Real.exp (-(r : ℝ) * z.re) * ((r : ℝ) ^ r * ‖z‖ ^ r / (r.factorial : ℝ)) =
          ((r : ℝ) ^ r / ((r.factorial : ℝ) * Real.exp r)) * ‖szegoMap z‖ ^ r := by
      rw [norm_szegoMap, mul_pow, ← Real.exp_nat_mul]
      have hre : Real.exp (-(r : ℝ) * z.re) =
          Real.exp (-r) * Real.exp ((r : ℝ) * (1 - z.re)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hre, Real.exp_neg]
      field_simp [Real.exp_ne_zero]
    rw [← neg_mul, mul_pow, hnorm_eq]
    exact mul_le_of_le_one_left (by positivity) (pow_div_factorial_mul_exp_le_one hr)
  have hratio : Tendsto (fun r : ℕ ↦
      1 - (Complex.exp (-((r : ℂ) * z)) * (((r : ℂ) * z) ^ r / (Nat.factorial r : ℂ))) /
        (Complex.exp (-((r : ℂ) * z)) * expPartialSum r ((r : ℂ) * z))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hlim_num.div hlim_den one_ne_zero)
  refine hratio.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hne] with r hr hpoly
  have hpoly' : (expSectionPoly r).eval z ≠ 0 := hpoly z (Set.mem_singleton z)
  have hp_ne : expPartialSum r ((r : ℂ) * z) ≠ 0 := by rwa [← eval_expSectionPoly]
  have hexp_ne : Complex.exp (-((r : ℂ) * z)) ≠ 0 := Complex.exp_ne_zero _
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [complexCauchyTransform_expSectionZeroMeasure hr hpoly',
    derivative_expSectionPoly_eval hr, eval_expSectionPoly]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hsucc : expPartialSum m (((m + 1 : ℕ) : ℂ) * z) =
      expPartialSum (m + 1) (((m + 1 : ℕ) : ℂ) * z) -
        (((m + 1 : ℕ) : ℂ) * z) ^ (m + 1) / (Nat.factorial (m + 1) : ℂ) := by
    rw [expPartialSum_succ]; ring
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsucc]
  field_simp [hr_ne, hp_ne, hexp_ne]

private lemma hasDerivAt_scaledExpSectionPoly {r : ℕ} (hr : 1 ≤ r) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (scaledExpSectionPoly r)
      (((Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r) *
        ((expSectionPoly r).derivative.eval z -
          ((r : ℂ) / z) * (expSectionPoly r).eval z)) z := by
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (-(r : ℤ)))
      ((-(r : ℂ)) * z ^ (-(r : ℤ) - 1)) z := by
    simpa using hasDerivAt_zpow (-(r : ℤ)) z (Or.inl hz)
  have hconst : HasDerivAt
      (fun w : ℂ ↦ ((Nat.factorial r : ℂ) / (r : ℂ) ^ r) * w ^ (-(r : ℤ)))
      (((Nat.factorial r : ℂ) / (r : ℂ) ^ r) * ((-(r : ℂ)) * z ^ (-(r : ℤ) - 1))) z :=
    hpow.const_mul _
  have hpoly : HasDerivAt (fun w : ℂ ↦ (expSectionPoly r).eval w)
      ((expSectionPoly r).derivative.eval z) z :=
    (expSectionPoly r).hasDerivAt z
  have hprod : HasDerivAt (fun w : ℂ ↦ ((Nat.factorial r : ℂ) / (r : ℂ) ^ r) * w ^ (-(r : ℤ)) *
      (expSectionPoly r).eval w)
      (((Nat.factorial r : ℂ) / (r : ℂ) ^ r) * ((-(r : ℂ)) * z ^ (-(r : ℤ) - 1)) *
          (expSectionPoly r).eval z +
        ((Nat.factorial r : ℂ) / (r : ℂ) ^ r) * z ^ (-(r : ℤ)) *
          (expSectionPoly r).derivative.eval z) z :=
    hconst.mul hpoly
  have heq : (fun w : ℂ ↦ ((Nat.factorial r : ℂ) / (r : ℂ) ^ r) * w ^ (-(r : ℤ)) *
      (expSectionPoly r).eval w) = scaledExpSectionPoly r := by
    funext w
    rw [scaledExpSectionPoly_apply, mul_pow, zpow_neg, zpow_natCast, div_eq_mul_inv,
      div_eq_mul_inv, mul_inv]
    ring
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [zpow_sub_one₀ hz, zpow_neg, zpow_natCast]
  field_simp [hz, hr_ne]
  ring

/-- **Exterior Cauchy-transform convergence**: for every `z ∈ Complex.szegoExterior`,
`complexCauchyTransform (expSectionZeroMeasure r) z → ∫ w, (z - w)⁻¹ ∂szegoMeasure = z⁻¹`. -/
theorem tendsto_cauchyTransform_expSectionZeroMeasure_szegoExterior {z : ℂ}
    (hz : z ∈ szegoExterior) :
    Tendsto (fun r : ℕ ↦ complexCauchyTransform (expSectionZeroMeasure r) z) atTop
      (𝓝 (∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ))) := by
  rw [integral_inv_sub_szegoMeasure_of_mem_szegoExterior hz]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_szegoExterior z hz
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hcball_sub : Metric.closedBall z δ ⊆ szegoExterior :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball
  have hball_sub : Metric.ball z δ ⊆ szegoExterior :=
    Metric.ball_subset_closedBall.trans hcball_sub
  have hunif := tendsto_scaled_expSectionPoly_on_compact_szegoExterior
    (isCompact_closedBall z δ) hcball_sub
  have hloc : TendstoLocallyUniformlyOn (fun r : ℕ ↦ scaledExpSectionPoly r)
      (fun w : ℂ ↦ w / (w - 1)) atTop (Metric.ball z δ) :=
    hunif.tendstoLocallyUniformlyOn.mono Metric.ball_subset_closedBall
  have hdiff :
      ∀ᶠ r : ℕ in atTop, DifferentiableOn ℂ (scaledExpSectionPoly r) (Metric.ball z δ) := by
    filter_upwards [eventually_ge_atTop 1] with r hr w hw
    have hw0 : w ≠ 0 := fun h0 ↦
      Set.disjoint_left.mp disjoint_szegoInterior_szegoExterior
        (h0 ▸ zero_mem_szegoInterior) (hball_sub hw)
    exact (hasDerivAt_scaledExpSectionPoly hr hw0).differentiableAt.differentiableWithinAt
  have hderiv_lim := (hloc.deriv hdiff Metric.isOpen_ball).tendsto_at (Metric.mem_ball_self hδ)
  have hval_lim := tendsto_scaledExpSectionPoly_of_mem_szegoExterior hz
  have hz0 : z ≠ 0 := fun h0 ↦
    Set.disjoint_left.mp disjoint_szegoInterior_szegoExterior (h0 ▸ zero_mem_szegoInterior) hz
  have hz1 : z ≠ 1 := fun h1 ↦
    Set.disjoint_left.mp disjoint_szegoCurve_szegoExterior (h1 ▸ one_mem_szegoCurve) hz
  have hlim_val_ne : z / (z - 1) ≠ 0 := div_ne_zero hz0 (sub_ne_zero.mpr hz1)
  have hinv_r : Tendsto (fun r : ℕ ↦ (r : ℂ)⁻¹) atTop (𝓝 0) := by
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).congr fun r ↦ ?_
    simp
  have hcorr : Tendsto (fun r : ℕ ↦
      z⁻¹ + (r : ℂ)⁻¹ * (deriv (scaledExpSectionPoly r) z / scaledExpSectionPoly r z))
      atTop (𝓝 z⁻¹) := by
    have h0 := hinv_r.mul (hderiv_lim.div hval_lim hlim_val_ne)
    simpa using tendsto_const_nhds.add h0
  have hne := eventually_eval_expSectionPoly_ne_zero_on_compact_szegoExterior isCompact_singleton
    (Set.singleton_subset_iff.mpr hz)
  refine hcorr.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hne] with r hr hpoly
  have hpoly' : (expSectionPoly r).eval z ≠ 0 := hpoly z (Set.mem_singleton z)
  have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd := (hasDerivAt_scaledExpSectionPoly hr hz0).deriv
  rw [complexCauchyTransform_expSectionZeroMeasure hr hpoly', hd, scaledExpSectionPoly_apply]
  have hfac_ne : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hterm_ne : (Nat.factorial r : ℂ) / ((r : ℂ) * z) ^ r ≠ 0 :=
    div_ne_zero hfac_ne (pow_ne_zero _ (mul_ne_zero hr_ne hz0))
  field_simp [hr_ne, hz0, hpoly', hfac_ne, hterm_ne]
  ring

/-! ### 4. Cauchy–Pompeiu uniqueness and Prokhorov convergence to `szegoMeasure` -/

private lemma integral_monomial_eq_of_cauchyTransform_eq {ν : ProbabilityMeasure ℂ}
    (hsupp : (ν : Measure ℂ).support ⊆ Metric.closedBall 0 1)
    (hcauchy : ∀ z ∉ szegoCurve,
      complexCauchyTransform (ν : Measure ℂ) z =
        complexCauchyTransform (szegoMeasure : Measure ℂ) z)
    (m n : ℕ) :
    ∫ w, w ^ m * (starRingEnd ℂ w) ^ n ∂(ν : Measure ℂ) =
      ∫ w, w ^ m * (starRingEnd ℂ w) ^ n ∂(szegoMeasure : Measure ℂ) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : ℂ → ℂ := fun w ↦ (b w : ℂ) * w ^ m * (starRingEnd ℂ w) ^ n
  let g : ℂ → ℂ := fun z ↦ TauCeti.conjWirtingerDeriv u z 1
  have hu_cd : ContDiff ℝ 1 u := by
    have hb_cd : ContDiff ℝ 1 (fun w : ℂ ↦ (b w : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (b.contDiff (n := 1))
    have hconj_cd : ContDiff ℝ 1 (fun w : ℂ ↦ (starRingEnd ℂ w)) :=
      Complex.conjCLE.contDiff
    exact (hb_cd.mul (contDiff_id.pow m)).mul (hconj_cd.pow n)
  have hu_supp : HasCompactSupport u := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun w hw ↦ ?_
    have hb0 : b w = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right]; exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hw))
    simp [u, hb0]
  have hg_cont : Continuous g := by
    have hfderiv : Continuous (fderiv ℝ u) := hu_cd.continuous_fderiv one_ne_zero
    simp only [g, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one]
    fun_prop
  have hg_zero : ∀ z ∉ Metric.closedBall (0 : ℂ) 2, g z = 0 := fun z hz ↦ by
    have hev : u =ᶠ[𝓝 z] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have hb0 : b w = 0 := b.zero_of_le_dist (by
        rw [dist_zero_right]; exact le_of_not_ge (by simpa [Metric.mem_closedBall] using hw))
      simp [u, hb0]
    dsimp only [g]
    rw [hev.conjWirtingerDeriv_eq]
    simp
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn hg_cont.continuousOn
  have hpomp : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      w ^ m * (starRingEnd ℂ w) ^ n =
        (Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 2, (w - z)⁻¹ * g z := by
    intro w hw
    have hu_w : u w = w ^ m * (starRingEnd ℂ w) ^ n := by
      simp [u, b.one_of_mem_closedBall hw]
    rw [← hu_w, ← hu_supp.cauchyTransform_conjWirtingerDeriv hu_cd w,
      TauCeti.cauchyTransform_apply]
    simp only [smul_eq_mul]
    congr 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by simp [hg_zero z hz]]
  have hswap : ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ],
      μ.support ⊆ Metric.closedBall 0 1 →
      ∫ w, w ^ m * (starRingEnd ℂ w) ^ n ∂μ =
        -(Real.pi : ℂ)⁻¹ *
          ∫ z in Metric.closedBall (0 : ℂ) 2, g z * (∫ w, (z - w)⁻¹ ∂μ) := by
    intro μ _ hμ_supp
    have hμ_compl : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hμ_supp) μ.measure_compl_support
    have hcongr1 : ∫ w, w ^ m * (starRingEnd ℂ w) ^ n ∂μ =
        ∫ w, ((Real.pi : ℂ)⁻¹ * ∫ z in Metric.closedBall (0 : ℂ) 2, (w - z)⁻¹ * g z) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [mem_ae_iff.mpr hμ_compl] with w hw
      exact hpomp w hw
    rw [hcongr1, integral_const_mul]
    let ρ : Measure ℂ := volume.restrict (Metric.closedBall (0 : ℂ) 2)
    have hprod_int : Integrable (fun p : ℂ × ℂ ↦ (p.1 - p.2)⁻¹ * g p.2) (μ.prod ρ) := by
      have haesm : AEStronglyMeasurable (fun p : ℂ × ℂ ↦ (p.1 - p.2)⁻¹ * g p.2) (μ.prod ρ) :=
        ((measurable_inv.comp (measurable_fst.sub measurable_snd)).mul
          (hg_cont.measurable.comp measurable_snd)).aestronglyMeasurable
      rw [integrable_prod_iff haesm]
      refine ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
      · have hk : IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹) (Metric.closedBall 0 2) :=
          (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall 0 2)
        refine (hk.norm.const_mul M).mono'
          (((measurable_inv.comp (measurable_const.sub measurable_id)).mul
            hg_cont.measurable).aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet] with z hz
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _)
      · refine Integrable.mono' (integrable_const (M * (2 * Real.pi * 3)))
          haesm.norm.integral_prod_right' ?_
        filter_upwards [mem_ae_iff.mpr hμ_compl] with w hw
        have h1 : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, ‖(w - z)⁻¹ * g z‖ ≤ M * ‖z - w‖⁻¹ :=
          fun z hz ↦ by
            rw [norm_mul, norm_inv, norm_sub_rev, mul_comm]
            exact mul_le_mul_of_nonneg_right (hM z hz) (inv_nonneg.mpr (norm_nonneg _))
        have hker : IntegrableOn (fun z : ℂ ↦ M * ‖z - w‖⁻¹) (Metric.closedBall 0 2) :=
          (IntegrableOn.congr_fun
            ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
              (isCompact_closedBall 0 2)).norm
            (fun z _ ↦ by simp [norm_sub_rev]) isClosed_closedBall.measurableSet).const_mul M
        have hint_le : ∫ z in Metric.closedBall (0 : ℂ) 2, ‖(w - z)⁻¹ * g z‖ ≤
            M * ∫ z in Metric.closedBall (0 : ℂ) 2, ‖z - w‖⁻¹ := by
          rw [← integral_const_mul]
          refine setIntegral_mono_on ?_ hker isClosed_closedBall.measurableSet h1
          have hk : IntegrableOn (fun z : ℂ ↦ (w - z)⁻¹) (Metric.closedBall 0 2) :=
            (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
              (isCompact_closedBall 0 2)
          exact ((hk.norm.const_mul M).mono'
            (((measurable_inv.comp (measurable_const.sub measurable_id)).mul
              hg_cont.measurable).aestronglyMeasurable)
            (ae_restrict_of_forall_mem isClosed_closedBall.measurableSet fun z hz ↦ by
              dsimp only [Pi.mul_apply, Pi.inv_apply, Pi.sub_apply, id_eq]
              rw [norm_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hM z hz) (norm_nonneg _))).norm
        have hball_le : ∫ z in Metric.closedBall (0 : ℂ) 2, ‖z - w‖⁻¹ ≤ 2 * Real.pi * 3 :=
          (TauCeti.integral_norm_sub_inv_closedBall_le_add (c := (0 : ℂ)) (r := 2)
            (R := 1) (by norm_num) hw).trans_eq (by ring)
        have hM_nn : 0 ≤ M :=
          (norm_nonneg (g 0)).trans (hM 0 (Metric.mem_closedBall_self (by norm_num)))
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        exact hint_le.trans (mul_le_mul_of_nonneg_left hball_le hM_nn)
    rw [show ∫ w, (∫ z in Metric.closedBall (0 : ℂ) 2, (w - z)⁻¹ * g z) ∂μ =
        ∫ z in Metric.closedBall (0 : ℂ) 2, ∫ w, (w - z)⁻¹ * g z ∂μ from
      (integral_prod _ hprod_int).symm.trans (integral_prod_symm _ hprod_int)]
    rw [neg_mul, ← mul_neg]
    refine congrArg ((Real.pi : ℂ)⁻¹ * ·) ?_
    rw [← integral_neg]
    refine setIntegral_congr_fun isClosed_closedBall.measurableSet fun z _ ↦ ?_
    have heq_neg : (fun w : ℂ ↦ (w - z)⁻¹ * g z) = fun w : ℂ ↦ (-g z) * (z - w)⁻¹ := by
      funext w; rw [← neg_sub z w, inv_neg]; ring
    rw [heq_neg, integral_const_mul]
    ring
  have hsz_supp : (szegoMeasure : Measure ℂ).support ⊆ Metric.closedBall 0 1 :=
    support_szegoMeasure_subset_szegoCurve.trans fun _ hz ↦
      Metric.mem_closedBall.mpr (by simpa using (mem_szegoCurve_iff.mp hz).2)
  rw [hswap (ν : Measure ℂ) hsupp, hswap (szegoMeasure : Measure ℂ) hsz_supp]
  congr 1
  refine setIntegral_congr_ae isClosed_closedBall.measurableSet ?_
  filter_upwards [compl_mem_ae_iff.mpr volume_szegoCurve] with z hz _
  have hceq := hcauchy z hz
  simp only [complexCauchyTransform_eq_integral] at hceq
  rw [hceq]

/-- **Cauchy–Pompeiu uniqueness on the unit disk**: if a Borel probability measure `ν` on `ℂ` is
supported in `Metric.closedBall 0 1` and its Cauchy transform agrees with that of
`Complex.szegoMeasure` everywhere outside `Complex.szegoCurve`, then
`ν = Complex.szegoMeasure`. -/
theorem eq_szegoMeasure_of_support_subset_of_cauchyTransform_eq {ν : ProbabilityMeasure ℂ}
    (hsupp : (ν : Measure ℂ).support ⊆ Metric.closedBall 0 1)
    (hcauchy : ∀ z ∉ szegoCurve,
      complexCauchyTransform (ν : Measure ℂ) z =
        complexCauchyTransform (szegoMeasure : Measure ℂ) z) :
    ν = szegoMeasure := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let genSet : Set C(K, ℂ) :=
    {f : C(K, ℂ) | ∃ m n : ℕ, ∀ w : K, f w = (w : ℂ) ^ m * (starRingEnd ℂ (w : ℂ)) ^ n}
  let S : Submodule ℂ C(K, ℂ) := Submodule.span ℂ genSet
  have h1_mem : (1 : C(K, ℂ)) ∈ S :=
    Submodule.subset_span ⟨0, 0, fun w ↦ by simp⟩
  have hmul_mem : ∀ f g : C(K, ℂ), f ∈ S → g ∈ S → f * g ∈ S := by
    intro f g hf hg
    refine Submodule.span_induction (fun f₀ hf₀ ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by rw [add_mul]; exact S.add_mem h₁ h₂)
      (fun c f₁ _ h₁ ↦ by rw [smul_mul_assoc]; exact S.smul_mem c h₁) hf
    refine Submodule.span_induction (fun g₀ hg₀ ↦ ?_) (by simp)
      (fun g₁ g₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact S.add_mem h₁ h₂)
      (fun c g₁ _ h₁ ↦ by rw [mul_smul_comm]; exact S.smul_mem c h₁) hg
    obtain ⟨m₁, n₁, hm₁⟩ := hf₀
    obtain ⟨m₂, n₂, hm₂⟩ := hg₀
    refine Submodule.subset_span ⟨m₁ + m₂, n₁ + n₂, fun w ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, hm₁ w, hm₂ w, pow_add]
    ring
  have hstar_mem : ∀ f : C(K, ℂ), f ∈ S → star f ∈ S := by
    intro f hf
    refine Submodule.span_induction (fun f₀ hf₀ ↦ ?_) (by simp)
      (fun f₁ f₂ _ _ h₁ h₂ ↦ by rw [star_add]; exact S.add_mem h₁ h₂)
      (fun c f₁ _ h₁ ↦ by rw [star_smul]; exact S.smul_mem (star c) h₁) hf
    obtain ⟨m, n, hmn⟩ := hf₀
    refine Submodule.subset_span ⟨n, m, fun w ↦ ?_⟩
    simp only [ContinuousMap.star_apply, Complex.star_def, hmn w, map_mul, map_pow,
      starRingEnd_self_apply]
    ring
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { carrier := S
      add_mem' := S.add_mem
      zero_mem' := S.zero_mem
      one_mem' := h1_mem
      mul_mem' := fun {f g} hf hg ↦ hmul_mem f g hf hg
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one]
        exact S.smul_mem c h1_mem
      star_mem' := fun {f} hf ↦ hstar_mem f hf }
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    let zCoord : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
    refine ⟨zCoord, ⟨zCoord, Submodule.subset_span ⟨1, 0, fun w ↦ by simp [zCoord]⟩, rfl⟩,
      fun heq ↦ hxy (Subtype.ext heq)⟩
  have htop : A.topologicalClosure = ⊤ :=
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hint_S : ∀ f : C(K, ℂ), f ∈ S → ∃ g : C(ℂ, ℂ), (∀ w : K, g w = f w) ∧
      ∫ w, g w ∂(ν : Measure ℂ) = ∫ w, g w ∂(szegoMeasure : Measure ℂ) := by
    intro f hf
    refine Submodule.span_induction (fun f₀ hf₀ ↦ ?_) ⟨0, fun _ ↦ rfl, by simp⟩
      (fun f₁ f₂ _ _ ⟨g₁, hg₁, heq₁⟩ ⟨g₂, hg₂, heq₂⟩ ↦ ?_)
      (fun c f₁ _ ⟨g₁, hg₁, heq₁⟩ ↦ ?_) hf
    · obtain ⟨m, n, hmn⟩ := hf₀
      refine ⟨⟨fun w : ℂ ↦ w ^ m * (starRingEnd ℂ w) ^ n, by fun_prop⟩,
        fun w ↦ (hmn w).symm, ?_⟩
      exact integral_monomial_eq_of_cauchyTransform_eq hsupp hcauchy m n
    · have hint_comp : ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ] (g : C(ℂ, ℂ)),
          μ Kᶜ = 0 → Integrable g μ := fun μ _ g hμK ↦ by
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
          g.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) g.continuous.aestronglyMeasurable ?_
        filter_upwards [mem_ae_iff.mpr hμK] with w hw
        exact hC w hw
      have hνK : (ν : Measure ℂ) Kᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr hsupp) (ν : Measure ℂ).measure_compl_support
      have hszK : (szegoMeasure : Measure ℂ) Kᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr fun _ hz ↦
          Metric.mem_closedBall.mpr (by simpa using (mem_szegoCurve_iff.mp hz).2))
          szegoMeasure_compl_szegoCurve
      refine ⟨g₁ + g₂, fun w ↦ by simp [hg₁ w, hg₂ w], ?_⟩
      simp only [ContinuousMap.coe_add, Pi.add_apply]
      rw [integral_add (hint_comp _ g₁ hνK) (hint_comp _ g₂ hνK),
        integral_add (hint_comp _ g₁ hszK) (hint_comp _ g₂ hszK), heq₁, heq₂]
    · refine ⟨c • g₁, fun w ↦ by simp [hg₁ w], ?_⟩
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, integral_const_mul, heq₁]
  have hνK : (ν : Measure ℂ) Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsupp) (ν : Measure ℂ).measure_compl_support
  have hszK : (szegoMeasure : Measure ℂ) Kᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr fun _ hz ↦
      Metric.mem_closedBall.mpr (by simpa using (mem_szegoCurve_iff.mp hz).2))
      szegoMeasure_compl_szegoCurve
  have hbcf : ∀ F : ℂ →ᵇ ℝ,
      ∫ w, F w ∂(ν : Measure ℂ) = ∫ w, F w ∂(szegoMeasure : Measure ℂ) := by
    intro F
    let F₀ : C(K, ℂ) :=
      ⟨fun w : K ↦ (F w.1 : ℂ),
        Complex.continuous_ofReal.comp (F.continuous.comp continuous_subtype_val)⟩
    have hmem_cl : F₀ ∈ closure (A : Set C(K, ℂ)) := by
      have h := htop ▸ StarSubalgebra.mem_top (R := ℂ) (x := F₀)
      exact h
    have hdiff_zero : ∀ ε > 0,
        ‖∫ w, (F w : ℂ) ∂(ν : Measure ℂ) - ∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ)‖ ≤
          2 * ε := by
      intro ε hε
      rw [Metric.mem_closure_iff] at hmem_cl
      obtain ⟨p, hpA, hdist⟩ := hmem_cl ε hε
      obtain ⟨g, hgp, hgeq⟩ := hint_S p hpA
      have hint_F_ν : Integrable (fun w : ℂ ↦ (F w : ℂ)) (ν : Measure ℂ) :=
        (F.integrable (ν : Measure ℂ)).ofReal
      have hint_F_sz : Integrable (fun w : ℂ ↦ (F w : ℂ)) (szegoMeasure : Measure ℂ) :=
        (F.integrable (szegoMeasure : Measure ℂ)).ofReal
      have hint_g_ν : Integrable g (ν : Measure ℂ) := by
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
          g.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) g.continuous.aestronglyMeasurable ?_
        filter_upwards [mem_ae_iff.mpr hνK] with w hw; exact hC w hw
      have hint_g_sz : Integrable g (szegoMeasure : Measure ℂ) := by
        obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
          g.continuous.continuousOn
        refine Integrable.mono' (integrable_const C) g.continuous.aestronglyMeasurable ?_
        filter_upwards [mem_ae_iff.mpr hszK] with w hw; exact hC w hw
      have hbound_int : ∀ (μ : Measure ℂ) [IsProbabilityMeasure μ], μ Kᶜ = 0 →
          Integrable (fun w : ℂ ↦ (F w : ℂ)) μ → Integrable g μ →
          ‖∫ w, (F w : ℂ) ∂μ - ∫ w, g w ∂μ‖ ≤ ε := fun μ _ hμK hFμ hgμ ↦ by
        rw [← integral_sub hFμ hgμ]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hae : ∀ᵐ w ∂μ, ‖(F w : ℂ) - g w‖ ≤ ε := by
          filter_upwards [mem_ae_iff.mpr hμK] with w hw
          have hnorm : ‖F₀ ⟨w, hw⟩ - p ⟨w, hw⟩‖ ≤ dist F₀ p :=
            (ContinuousMap.norm_coe_le_norm (F₀ - p) ⟨w, hw⟩).trans_eq (dist_eq_norm F₀ p).symm
          have hval : F₀ ⟨w, hw⟩ - p ⟨w, hw⟩ = (F w : ℂ) - g w := by
            simp [F₀, hgp ⟨w, hw⟩]
          rw [← hval]
          exact hnorm.trans hdist.le
        exact (integral_mono_ae (hFμ.sub hgμ).norm (integrable_const ε) hae).trans
          (by simp)
      have hb1 := hbound_int (ν : Measure ℂ) hνK hint_F_ν hint_g_ν
      have hb2 := hbound_int (szegoMeasure : Measure ℂ) hszK hint_F_sz hint_g_sz
      calc ‖∫ w, (F w : ℂ) ∂(ν : Measure ℂ) - ∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ)‖
          = ‖(∫ w, (F w : ℂ) ∂(ν : Measure ℂ) - ∫ w, g w ∂(ν : Measure ℂ)) -
              (∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ) -
                ∫ w, g w ∂(szegoMeasure : Measure ℂ))‖ := by rw [hgeq]; ring_nf
        _ ≤ ‖∫ w, (F w : ℂ) ∂(ν : Measure ℂ) - ∫ w, g w ∂(ν : Measure ℂ)‖ +
              ‖∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ) -
                ∫ w, g w ∂(szegoMeasure : Measure ℂ)‖ := norm_sub_le _ _
        _ ≤ ε + ε := add_le_add hb1 hb2
        _ = 2 * ε := by ring
    have heqC :
        ∫ w, (F w : ℂ) ∂(ν : Measure ℂ) = ∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ) := by
      rw [← sub_eq_zero, ← norm_eq_zero]
      by_contra hpos
      have hlt : 0 < ‖∫ w, (F w : ℂ) ∂(ν : Measure ℂ) -
          ∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ)‖ := norm_pos_iff.mpr (by simpa using hpos)
      have hbad := hdiff_zero
        (‖∫ w, (F w : ℂ) ∂(ν : Measure ℂ) - ∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ)‖ / 4)
        (by positivity)
      linarith
    have hre1 : (∫ w, (F w : ℂ) ∂(ν : Measure ℂ)).re = ∫ w, F w ∂(ν : Measure ℂ) := by
      have hc := Complex.ofRealCLM.integral_comp_comm (F.integrable (ν : Measure ℂ))
      simpa using congrArg Complex.re hc
    have hre2 : (∫ w, (F w : ℂ) ∂(szegoMeasure : Measure ℂ)).re =
        ∫ w, F w ∂(szegoMeasure : Measure ℂ) := by
      have hc := Complex.ofRealCLM.integral_comp_comm (F.integrable (szegoMeasure : Measure ℂ))
      simpa using congrArg Complex.re hc
    rw [← hre1, ← hre2, heqC]
  have hconst_tendsto : Tendsto (fun _ : ℕ ↦ ν) atTop (𝓝 szegoMeasure) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro F
    rw [hbcf F]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ν) atTop (𝓝 ν))
    hconst_tendsto

private noncomputable def invSubCutoff (z : ℂ) {r : ℝ} (hr : 0 < r) : ℂ →ᵇ ℂ where
  toFun w := ((min 1 (max 0 (4 / r * ‖w - z‖ - 1)) : ℝ) : ℂ) * (z - w)⁻¹
  continuous_toFun := by
    let ψ : ℂ → ℝ := fun w ↦ min 1 (max 0 (4 / r * ‖w - z‖ - 1))
    have hψ_cont : Continuous ψ := by
      simp only [ψ]; fun_prop
    rw [continuous_iff_continuousAt]
    intro w
    rcases eq_or_ne w z with rfl | hwz
    · have hev : (fun x : ℂ ↦ ((ψ x : ℝ) : ℂ) * (w - x)⁻¹) =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
        filter_upwards [Metric.ball_mem_nhds w (by positivity : 0 < r / 4)] with x hx
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have hle : 4 / r * ‖x - w‖ - 1 ≤ 0 := by
          have h1 : 4 / r * ‖x - w‖ ≤ 4 / r * (r / 4) :=
            mul_le_mul_of_nonneg_left hx.le (by positivity)
          have h2 : 4 / r * (r / 4) = 1 := by field_simp [hr.ne']
          linarith
        have hψ0 : ψ x = 0 := by
          simp [ψ, max_eq_left hle]
        simp [hψ0]
      exact (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) w).congr hev.symm
    · exact (Complex.continuous_ofReal.comp hψ_cont).continuousAt.mul
        ((continuousAt_const.sub continuousAt_id).inv₀ (sub_ne_zero.mpr hwz.symm))
  map_bounded' := by
    refine ⟨8 / r, fun x y ↦ ?_⟩
    have hbound : ∀ w : ℂ, ‖((min 1 (max 0 (4 / r * ‖w - z‖ - 1)) : ℝ) : ℂ) * (z - w)⁻¹‖ ≤
        4 / r := fun w ↦ by
      by_cases hw : ‖w - z‖ ≤ r / 4
      · have hle : 4 / r * ‖w - z‖ - 1 ≤ 0 := by
          have h1 : 4 / r * ‖w - z‖ ≤ 4 / r * (r / 4) :=
            mul_le_mul_of_nonneg_left hw (by positivity)
          have h2 : 4 / r * (r / 4) = 1 := by field_simp [hr.ne']
          linarith
        have hψ0 : min 1 (max 0 (4 / r * ‖w - z‖ - 1)) = 0 := by simp [max_eq_left hle]
        rw [hψ0, Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
      · have hgt : r / 4 < ‖w - z‖ := lt_of_not_ge hw
        have hψ_nn : 0 ≤ min 1 (max 0 (4 / r * ‖w - z‖ - 1)) :=
          le_min zero_le_one (le_max_left _ _)
        have hψ_le1 : min 1 (max 0 (4 / r * ‖w - z‖ - 1)) ≤ 1 := min_le_left _ _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ_nn, norm_inv, norm_sub_rev z w]
        have hinv_le : ‖w - z‖⁻¹ ≤ 4 / r := by
          have hwz_pos : 0 < ‖w - z‖ := lt_trans (by positivity) hgt
          rw [inv_le_iff_one_le_mul₀' hwz_pos]
          calc 1 = 4 * (r / 4) / r := by field_simp [hr.ne']
            _ ≤ 4 * ‖w - z‖ / r := by gcongr
            _ = ‖w - z‖ * (4 / r) := by ring
        exact (mul_le_mul hψ_le1 hinv_le (inv_nonneg.mpr (norm_nonneg _)) zero_le_one).trans_eq
          (one_mul _)
    calc dist _ _ = ‖_ - _‖ := dist_eq_norm _ _
      _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ 4 / r + 4 / r := add_le_add (hbound x) (hbound y)
      _ = 8 / r := by ring

private lemma invSubCutoff_eq_of_notMem_ball {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∉ Metric.ball z (r / 2)) :
    invSubCutoff z hr w = (z - w)⁻¹ := by
  have hge : r / 2 ≤ ‖w - z‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have h1 : 1 ≤ 4 / r * ‖w - z‖ - 1 := by
    have : 2 ≤ 4 / r * ‖w - z‖ := by
      calc 4 / r * ‖w - z‖ ≥ 4 / r * (r / 2) := by gcongr
        _ = 2 := by field_simp [hr.ne']; norm_num
    linarith
  have hψ1 : min 1 (max 0 (4 / r * ‖w - z‖ - 1)) = 1 := by
    rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  simp [invSubCutoff, hψ1]

/-- **Szegő's 1924 limit theorem**: the normalized empirical zero-counting measures of the
rescaled exponential partial sums `expSectionPoly (n + 1)` converge weakly to
`Complex.szegoMeasure` in `ProbabilityMeasure ℂ`. -/
theorem tendsto_expSectionZeroProbMeasure_szegoMeasure :
    Tendsto (fun n : ℕ ↦ expSectionZeroProbMeasure (n + 1) (Nat.succ_pos n))
      atTop (𝓝 szegoMeasure) := by
  let μs : ℕ → ProbabilityMeasure ℂ := fun n ↦ expSectionZeroProbMeasure (n + 1) (Nat.succ_pos n)
  let S : Set (ProbabilityMeasure ℂ) :=
    {μ : ProbabilityMeasure ℂ | ∀ _ : ℕ, μ (Metric.closedBall (0 : ℂ) 1)ᶜ ≤ 0}
  have hS_comp : IsCompact S :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (u := fun _ ↦ 0) (K := fun _ ↦ Metric.closedBall (0 : ℂ) 1)
      tendsto_const_nhds (fun _ ↦ isCompact_closedBall 0 1) (Or.inr fun _ _ _ ↦ Subset.rfl)
  have hμ_mem : ∀ n : ℕ, μs n ∈ S := fun n _ ↦ by
    rw [le_zero_iff, ProbabilityMeasure.null_iff_toMeasure_null, coe_expSectionZeroProbMeasure]
    exact measure_mono_null
      (Set.compl_subset_compl.mpr (support_expSectionZeroMeasure_subset_closedBall (n + 1)))
      (expSectionZeroMeasure (n + 1)).measure_compl_support
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hnot_ev⟩ := hnot
  have hfreq : ∃ᶠ n in atTop, μs n ∉ U := Filter.not_eventually.mp hnot_ev
  obtain ⟨ψ, hψ_mono, hψ_out⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ν, hνS, θ, hθ_mono, hlim⟩ := hS_comp.isSeqCompact fun k ↦ hμ_mem (ψ k)
  let φ : ℕ → ℕ := ψ ∘ θ
  have hφ_mono : StrictMono φ := hψ_mono.comp hθ_mono
  have hν_compl : (ν : Measure ℂ) (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 := by
    have h0 := hνS 0
    rw [le_zero_iff, ProbabilityMeasure.null_iff_toMeasure_null] at h0
    exact h0
  have hν_supp : (ν : Measure ℂ).support ⊆ Metric.closedBall 0 1 :=
    Measure.support_subset_of_isClosed isClosed_closedBall (mem_ae_iff.mpr hν_compl)
  have hν_ball_zero : ∀ z ∉ szegoCurve, ∃ r > 0,
      Metric.closedBall z r ⊆ szegoCurveᶜ ∧
        (ν : Measure ℂ) (Metric.ball z (r / 2)) = 0 ∧
        (∀ᶠ k in atTop, (μs (φ k) : Measure ℂ) (Metric.ball z (r / 2)) = 0) := by
    intro z hz
    have hpart := szegoInterior_union_szegoCurve_union_szegoExterior
    have hz_mem : z ∈ szegoInterior ∪ szegoExterior := by
      have := Set.eq_univ_iff_forall.mp hpart z
      simp only [Set.mem_union] at this
      rcases this with (hzI | hzC) | hzE
      · exact Or.inl hzI
      · exact absurd hzC hz
      · exact Or.inr hzE
    obtain ⟨r, hr, hcball, hev⟩ : ∃ r > 0, Metric.closedBall z r ⊆ szegoCurveᶜ ∧
        ∀ᶠ n in atTop, ∀ w ∈ Metric.closedBall z (r / 2), (expSectionPoly n).eval w ≠ 0 := by
      rcases hz_mem with hzI | hzE
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_szegoInterior z hzI
        have hcball_sub : Metric.closedBall z (ε / 2) ⊆ szegoInterior :=
          (Metric.closedBall_subset_ball (by linarith)).trans hball
        refine ⟨ε / 2, half_pos hε,
          hcball_sub.trans (Set.disjoint_left.mp disjoint_szegoInterior_szegoCurve), ?_⟩
        exact eventually_eval_expSectionPoly_ne_zero_on_compact_szegoInterior
          (isCompact_closedBall z _)
          (Metric.closedBall_subset_closedBall (by linarith) |>.trans hcball_sub)
      · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_szegoExterior z hzE
        have hcball_sub : Metric.closedBall z (ε / 2) ⊆ szegoExterior :=
          (Metric.closedBall_subset_ball (by linarith)).trans hball
        refine ⟨ε / 2, half_pos hε,
          hcball_sub.trans (Set.disjoint_right.mp disjoint_szegoCurve_szegoExterior), ?_⟩
        exact eventually_eval_expSectionPoly_ne_zero_on_compact_szegoExterior
          (isCompact_closedBall z _)
          (Metric.closedBall_subset_closedBall (by linarith) |>.trans hcball_sub)
    have hev_φ : ∀ᶠ k in atTop, (μs (φ k) : Measure ℂ) (Metric.ball z (r / 2)) = 0 := by
      filter_upwards [((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop).eventually hev] with
        k hk
      rw [coe_expSectionZeroProbMeasure]
      have hsub : Metric.ball z (r / 2) ⊆ (expSectionZeroMeasure (φ k + 1)).supportᶜ := by
        intro w hw hw_supp
        have hw_ball : w ∈ Metric.closedBall z (r / 2) := Metric.ball_subset_closedBall hw
        have hz_supp : w ∈ (expSectionPoly (φ k + 1)).zeroCountingMeasure.support := by
          by_contra hw'
          obtain ⟨V, hV, hμV⟩ := Measure.notMem_support_iff_exists.mp hw'
          exact Measure.notMem_support_iff_exists.mpr
            ⟨V, hV, by rw [expSectionZeroMeasure_def, smul_apply, hμV, smul_zero]⟩ hw_supp
        rw [support_zeroCountingMeasure_eq_rootSet (expSectionPoly_ne_zero _),
          mem_rootSet_of_ne (expSectionPoly_ne_zero _), coe_aeval_eq_eval] at hz_supp
        exact hk w hw_ball hz_supp
      exact measure_mono_null hsub (expSectionZeroMeasure (φ k + 1)).measure_compl_support
    have hν0 : (ν : Measure ℂ) (Metric.ball z (r / 2)) = 0 := by
      have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim
        (Metric.isOpen_ball : IsOpen (Metric.ball z (r / 2)))
      have hliminf0 :
          liminf (fun k ↦ (μs (φ k) : Measure ℂ) (Metric.ball z (r / 2))) atTop = 0 := by
        have hev0 : (fun k ↦ (μs (φ k) : Measure ℂ) (Metric.ball z (r / 2))) =ᶠ[atTop] 0 := hev_φ
        rw [liminf_congr hev0]
        exact liminf_const 0
      change (ν : Measure ℂ) (Metric.ball z (r / 2)) ≤
        liminf (fun k ↦ (μs (φ k) : Measure ℂ) (Metric.ball z (r / 2))) atTop at hport
      rw [hliminf0, le_zero_iff] at hport
      exact hport
    exact ⟨r, hr, hcball, hν0, hev_φ⟩
  have hcauchy : ∀ z ∉ szegoCurve,
      complexCauchyTransform (ν : Measure ℂ) z =
        complexCauchyTransform (szegoMeasure : Measure ℂ) z := by
    intro z hz
    obtain ⟨r, hr, _, hν0, hev_φ⟩ := hν_ball_zero z hz
    let f : ℂ →ᵇ ℂ := invSubCutoff z hr
    have hlim_f : Tendsto (fun k ↦ ∫ w, f w ∂(μs (φ k) : Measure ℂ)) atTop
        (𝓝 (∫ w, f w ∂(ν : Measure ℂ))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hlim f
    have hlim_μs : Tendsto (fun k ↦ complexCauchyTransform (μs (φ k) : Measure ℂ) z) atTop
        (𝓝 (∫ w, f w ∂(ν : Measure ℂ))) := by
      refine hlim_f.congr' ?_
      filter_upwards [hev_φ] with k hk
      rw [complexCauchyTransform_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hk] with w hw
      exact invSubCutoff_eq_of_notMem_ball hr hw
    have hν_eq : ∫ w, f w ∂(ν : Measure ℂ) = complexCauchyTransform (ν : Measure ℂ) z := by
      rw [complexCauchyTransform_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr hν0] with w hw
      exact invSubCutoff_eq_of_notMem_ball hr hw
    have hsz_lim : Tendsto (fun k ↦ complexCauchyTransform (μs (φ k) : Measure ℂ) z) atTop
        (𝓝 (complexCauchyTransform (szegoMeasure : Measure ℂ) z)) := by
      rw [complexCauchyTransform_eq_integral]
      have hpart := szegoInterior_union_szegoCurve_union_szegoExterior
      have hz_mem : z ∈ szegoInterior ∪ szegoExterior := by
        have := Set.eq_univ_iff_forall.mp hpart z
        simp only [Set.mem_union] at this
        rcases this with (hzI | hzC) | hzE
        · exact Or.inl hzI
        · exact absurd hzC hz
        · exact Or.inr hzE
      have hraw : Tendsto (fun n : ℕ ↦ complexCauchyTransform (expSectionZeroMeasure n) z) atTop
          (𝓝 (∫ w, (z - w)⁻¹ ∂(szegoMeasure : Measure ℂ))) :=
        hz_mem.elim tendsto_cauchyTransform_expSectionZeroMeasure_szegoInterior
          tendsto_cauchyTransform_expSectionZeroMeasure_szegoExterior
      exact hraw.comp ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
    exact hν_eq.symm.trans (tendsto_nhds_unique hlim_μs hsz_lim)
  have hν_eq_sz : ν = szegoMeasure :=
    eq_szegoMeasure_of_support_subset_of_cauchyTransform_eq hν_supp hcauchy
  subst hν_eq_sz
  obtain ⟨k, hk⟩ := (hlim.eventually hU_nhds).exists
  exact hψ_out (θ k) hk

/-- Bounded-continuous integral convergence form of Szegő's 1924 limit theorem:
for every bounded continuous `f : ℂ →ᵇ ℝ`,
`∫ z, f z ∂(expSectionZeroMeasure (n + 1)) → ∫ z, f z ∂szegoMeasure`. -/
theorem tendsto_integral_expSectionZeroProbMeasure_szegoMeasure (f : ℂ →ᵇ ℝ) :
    Tendsto (fun n : ℕ ↦ ∫ z, f z ∂(expSectionZeroMeasure (n + 1))) atTop
      (𝓝 (∫ z, f z ∂(szegoMeasure : Measure ℂ))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    tendsto_expSectionZeroProbMeasure_szegoMeasure) f

/-- Concrete `r = 1` witness under standard Lean axioms: `expSectionPoly 1 = X + 1`, its
normalized zero-counting measure equals `Measure.dirac (-1)`, its Cauchy transform at `z = 2`
equals `1 / 3`, and `(-1 : ℂ)` lies in `Complex.szegoExterior`. -/
theorem expSectionZeroProbMeasure_one_witness :
    expSectionPoly 1 = X + 1 ∧
      expSectionZeroMeasure 1 = Measure.dirac (-1) ∧
      complexCauchyTransform (expSectionZeroMeasure 1) 2 = (3 : ℂ)⁻¹ ∧
      (-1 : ℂ) ∈ szegoExterior := by
  have hpoly : expSectionPoly 1 = X + 1 := expSectionPoly_one
  have hmeas : expSectionZeroMeasure 1 = Measure.dirac (-1) := by
    rw [expSectionZeroMeasure_def, Nat.cast_one, inv_one, one_smul, hpoly, ← C_1,
      zeroCountingMeasure_X_add_C]
  have hcauchy : complexCauchyTransform (expSectionZeroMeasure 1) 2 = (3 : ℂ)⁻¹ := by
    rw [hmeas, complexCauchyTransform_dirac]
    norm_num
  have hext : (-1 : ℂ) ∈ szegoExterior := mem_szegoExterior_iff.mpr <| Or.inr <| by
    rw [norm_mul, norm_neg, norm_one, one_mul, Complex.norm_exp,
      show ((1 : ℂ) - (-1 : ℂ)).re = 2 by norm_num]
    exact Real.one_lt_exp_iff.mpr zero_lt_two
  exact ⟨hpoly, hmeas, hcauchy, hext⟩

end Complex
