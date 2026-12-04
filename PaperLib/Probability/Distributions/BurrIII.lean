/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Beta
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.Weibull.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The Burr Type III Distribution

This module develops the two-parameter Burr Type III distribution
`ProbabilityTheory.burrIIIMeasure c k` on `ℝ` with positive shape parameters `c > 0` and `k > 0`
(I. W. Burr, *Annals of Mathematical Statistics* 13(2):215–232, 1942), together with its explicit
Lebesgue density, normalization, atomlessness, closed-form cumulative distribution and survival
functions, strict monotonicity on `(0, ∞)`, and exact total and upper-tail real-power moments in
terms of Euler's beta function and the regularized incomplete beta function.

Invalid parameters (`c ≤ 0` or `k ≤ 0`) yield the zero measure, matching
`TauCeti.Probability.weibullMeasure` and `ProbabilityTheory.frechetScaleMeasure` so that
`burrIIIMeasure` forms a total family of finite atomless measures without conflating nonpositive
parameters with probability laws.

## Main declarations

* `ProbabilityTheory.burrIIIPDFReal`, `ProbabilityTheory.burrIIIPDF`,
  `ProbabilityTheory.burrIIIMeasure`: density and law of the Burr Type III distribution, with
  `burrIIIMeasure_def`, `burrIIIPDF_eq_ofReal`, `burrIIIPDFReal_of_pos`,
  `burrIIIPDFReal_of_nonpos`, `burrIIIPDFReal_of_first_shape_nonpos`,
  `burrIIIPDFReal_of_second_shape_nonpos`, `burrIIIPDF_of_nonpos`,
  `burrIIIPDF_of_first_shape_nonpos`, `burrIIIPDF_of_second_shape_nonpos`,
  `burrIIIPDF_of_pos`, `burrIIIPDFReal_nonneg`, `burrIIIPDFReal_pos_iff`,
  `toReal_burrIIIPDF`, `measurable_burrIIIPDFReal`, `measurable_burrIIIPDF`,
  `burrIIIMeasure_of_not_pos`, `burrIIIMeasure_Iic_zero`, `ae_pos_burrIIIMeasure`,
  `instNullSingletonClassBurrIIIMeasure`, `integrable_burrIIIMeasure_iff`, and
  `integral_burrIIIMeasure_eq`.
* `ProbabilityTheory.integrable_burrIIIPDFReal`,
  `ProbabilityTheory.integral_burrIIIPDFReal_Ioc_zero`,
  `ProbabilityTheory.integral_burrIIIPDFReal`, `ProbabilityTheory.lintegral_burrIIIPDF_eq_one`,
  `ProbabilityTheory.isProbabilityMeasure_burrIIIMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_burrIIIMeasure_iff`,
  `ProbabilityTheory.instIsFiniteMeasureBurrIIIMeasure`,
  `ProbabilityTheory.cdf_burrIIIMeasure_of_pos`,
  `ProbabilityTheory.cdf_burrIIIMeasure_of_nonpos`,
  `ProbabilityTheory.cdf_burrIIIMeasure_eq`,
  `ProbabilityTheory.survivalFun_burrIIIMeasure_of_pos`,
  `ProbabilityTheory.survivalFun_burrIIIMeasure_of_nonpos`,
  `ProbabilityTheory.survivalFun_burrIIIMeasure_eq`,
  `ProbabilityTheory.continuous_cdf_burrIIIMeasure`,
  `ProbabilityTheory.strictMonoOn_cdf_burrIIIMeasure`, and
  `ProbabilityTheory.strictAntiOn_survivalFun_burrIIIMeasure`: normalization, probability measure
  characterization, closed-form CDF and survival function via the explicit antiderivative
  `t ↦ (1 + t ^ (-c)) ^ (-k)`, continuity on `ℝ`, and strict monotonicity on `(0, ∞)`.
* `ProbabilityTheory.integrable_rpow_burrIIIMeasure_of_bounds`,
  `ProbabilityTheory.integral_rpow_burrIIIMeasure`, and
  `ProbabilityTheory.integral_rpow_burrIIIMeasure_Ioi`: real-power moment integrability for
  `-c * k < r < c`, exact total moment `k * beta (k + r / c) (1 - r / c)`, and upper-tail
  incomplete moment on `(t, ∞)` for `t > 0`.
* `ProbabilityTheory.exists_isProbabilityMeasure_burrIIIMeasure` and
  `ProbabilityTheory.not_isProbabilityMeasure_burrIIIMeasure_zero`: non-vacuity and
  parameter-sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {c k r x : ℝ}

/-! ### Density and measure -/

/-- The real-valued Burr Type III density with shape parameters `c` and `k`.

It vanishes unless `c`, `k`, and the sample point `x` are all strictly positive. -/
def burrIIIPDFReal (c k x : ℝ) : ℝ :=
  if 0 < c ∧ 0 < k ∧ 0 < x then
    c * k * x ^ (-c - 1) * (1 + x ^ (-c)) ^ (-k - 1)
  else 0

/-- The Burr Type III density, valued in `ℝ≥0∞`. -/
def burrIIIPDF (c k x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (burrIIIPDFReal c k x)

/-- The Burr Type III distribution on `ℝ` with shape parameters `c` and `k`.

At nonpositive shape parameters this equals the zero measure. -/
def burrIIIMeasure (c k : ℝ) : Measure ℝ :=
  volume.withDensity (burrIIIPDF c k)

/-- Unfolding formula expressing `burrIIIMeasure c k` as Lebesgue measure weighted by
`burrIIIPDF c k`. -/
theorem burrIIIMeasure_def (c k : ℝ) :
    burrIIIMeasure c k = volume.withDensity (burrIIIPDF c k) := by rfl

/-- The `ℝ≥0∞`-valued Burr Type III density is `ENNReal.ofReal` of `burrIIIPDFReal`. -/
theorem burrIIIPDF_eq_ofReal (c k x : ℝ) :
    burrIIIPDF c k x = ENNReal.ofReal (burrIIIPDFReal c k x) := by rw [burrIIIPDF]

/-- The real Burr Type III density takes its explicit formula when both shape parameters and the
sample point are positive. -/
@[simp, grind =]
theorem burrIIIPDFReal_of_pos (hc : 0 < c) (hk : 0 < k) (hx : 0 < x) :
    burrIIIPDFReal c k x = c * k * x ^ (-c - 1) * (1 + x ^ (-c)) ^ (-k - 1) := by
  simp [burrIIIPDFReal, hc, hk, hx]

/-- The real Burr Type III density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem burrIIIPDFReal_of_nonpos (hx : x ≤ 0) (c k : ℝ) : burrIIIPDFReal c k x = 0 := by
  simp [burrIIIPDFReal, not_lt.mpr hx]

/-- The real Burr Type III density vanishes when the first shape parameter is nonpositive. -/
@[simp, grind =]
theorem burrIIIPDFReal_of_first_shape_nonpos (hc : c ≤ 0) (k x : ℝ) :
    burrIIIPDFReal c k x = 0 := by
  simp [burrIIIPDFReal, not_lt.mpr hc]

/-- The real Burr Type III density vanishes when the second shape parameter is nonpositive. -/
@[simp, grind =]
theorem burrIIIPDFReal_of_second_shape_nonpos (hk : k ≤ 0) (c x : ℝ) :
    burrIIIPDFReal c k x = 0 := by
  simp [burrIIIPDFReal, not_lt.mpr hk]

/-- The `ℝ≥0∞`-valued Burr Type III density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem burrIIIPDF_of_nonpos (hx : x ≤ 0) (c k : ℝ) : burrIIIPDF c k x = 0 := by
  rw [burrIIIPDF_eq_ofReal, burrIIIPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Burr Type III density vanishes when the first shape parameter is
nonpositive. -/
@[simp, grind =]
theorem burrIIIPDF_of_first_shape_nonpos (hc : c ≤ 0) (k x : ℝ) : burrIIIPDF c k x = 0 := by
  rw [burrIIIPDF_eq_ofReal, burrIIIPDFReal_of_first_shape_nonpos hc, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Burr Type III density vanishes when the second shape parameter is
nonpositive. -/
@[simp, grind =]
theorem burrIIIPDF_of_second_shape_nonpos (hk : k ≤ 0) (c x : ℝ) : burrIIIPDF c k x = 0 := by
  rw [burrIIIPDF_eq_ofReal, burrIIIPDFReal_of_second_shape_nonpos hk, ENNReal.ofReal_zero]

/-- At positive parameters and a positive point, `burrIIIPDF` equals `ENNReal.ofReal` of the
explicit Burr Type III density formula. -/
@[simp, grind =]
theorem burrIIIPDF_of_pos (hc : 0 < c) (hk : 0 < k) (hx : 0 < x) :
    burrIIIPDF c k x =
      ENNReal.ofReal (c * k * x ^ (-c - 1) * (1 + x ^ (-c)) ^ (-k - 1)) := by
  rw [burrIIIPDF_eq_ofReal, burrIIIPDFReal_of_pos hc hk hx]

/-- The real-valued Burr Type III density is everywhere nonnegative. -/
theorem burrIIIPDFReal_nonneg (c k x : ℝ) : 0 ≤ burrIIIPDFReal c k x := by
  rw [burrIIIPDFReal]
  split_ifs with h
  · have hxpow : 0 ≤ x ^ (-c) := Real.rpow_nonneg h.2.2.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg h.1.le h.2.1.le)
      (Real.rpow_nonneg h.2.2.le _)) (Real.rpow_nonneg (by linarith) _)
  · exact le_rfl

/-- At positive parameters, `burrIIIPDFReal c k x` is strictly positive iff `0 < x`. -/
theorem burrIIIPDFReal_pos_iff (hc : 0 < c) (hk : 0 < k) : 0 < burrIIIPDFReal c k x ↔ 0 < x := by
  constructor
  · contrapose!
    intro hx
    rw [burrIIIPDFReal_of_nonpos hx c k]
  · intro hx
    rw [burrIIIPDFReal_of_pos hc hk hx]
    have hxpow : 0 < x ^ (-c) := Real.rpow_pos_of_pos hx _
    have hbase : 0 < 1 + x ^ (-c) := by linarith
    positivity

/-- Converting `burrIIIPDF` back to `ℝ` recovers `burrIIIPDFReal`. -/
@[simp]
theorem toReal_burrIIIPDF (c k x : ℝ) : (burrIIIPDF c k x).toReal = burrIIIPDFReal c k x :=
  ENNReal.toReal_ofReal (burrIIIPDFReal_nonneg c k x)

/-- The real-valued Burr Type III density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_burrIIIPDFReal (c k : ℝ) : Measurable (burrIIIPDFReal c k) := by
  rw [show burrIIIPDFReal c k = fun y ↦
      if 0 < c ∧ 0 < k ∧ 0 < y then
        c * k * y ^ (-c - 1) * (1 + y ^ (-c)) ^ (-k - 1)
      else 0 by funext y; rfl]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The `ℝ≥0∞`-valued Burr Type III density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_burrIIIPDF (c k : ℝ) : Measurable (burrIIIPDF c k) :=
  (measurable_burrIIIPDFReal c k).ennreal_ofReal

/-- If either shape parameter is nonpositive, `burrIIIMeasure c k` is the zero measure. -/
@[simp]
theorem burrIIIMeasure_of_not_pos (h : ¬ (0 < c ∧ 0 < k)) : burrIIIMeasure c k = 0 := by
  have hpdf : burrIIIPDF c k = 0 := by
    funext y
    simp only [burrIIIPDF, burrIIIPDFReal]
    rw [ite_eq_right_iff.mpr (fun hy ↦ absurd ⟨hy.1, hy.2.1⟩ h), ENNReal.ofReal_zero]
    rfl
  rw [burrIIIMeasure_def, hpdf, withDensity_zero]

/-- Every Burr Type III measure assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem burrIIIMeasure_Iic_zero (c k : ℝ) : burrIIIMeasure c k (Iic 0) = 0 := by
  rw [burrIIIMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simpa only [Pi.zero_apply] using burrIIIPDF_of_nonpos hy c k

/-- Every Burr Type III measure is concentrated on the open positive half-line `(0, ∞)`. -/
theorem ae_pos_burrIIIMeasure (c k : ℝ) : ∀ᵐ x ∂burrIIIMeasure c k, 0 < x := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using burrIIIMeasure_Iic_zero c k

/-- Every Burr Type III measure has null singletons (is atomless). -/
instance instNullSingletonClassBurrIIIMeasure (c k : ℝ) :
    NullSingletonClass (burrIIIMeasure c k) := by
  rw [burrIIIMeasure_def]
  infer_instance

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `burrIIIMeasure c k` iff its
density-weighted version is Lebesgue integrable. -/
theorem integrable_burrIIIMeasure_iff (c k : ℝ) {g : ℝ → E} :
    Integrable g (burrIIIMeasure c k) ↔
      Integrable (fun y ↦ burrIIIPDFReal c k y • g y) := by
  rw [burrIIIMeasure_def, funext (burrIIIPDF_eq_ofReal c k)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_burrIIIPDFReal c k).aemeasurable
    (ae_of_all _ (burrIIIPDFReal_nonneg c k))

/-- **Integral transfer.** An integral against `burrIIIMeasure c k` equals the density-weighted
Lebesgue integral. -/
theorem integral_burrIIIMeasure_eq (c k : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂burrIIIMeasure c k = ∫ y, burrIIIPDFReal c k y • g y := by
  rw [burrIIIMeasure_def, funext (burrIIIPDF_eq_ofReal c k)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_burrIIIPDFReal c k).aemeasurable
    (ae_of_all _ (burrIIIPDFReal_nonneg c k)) g

end Transfer

/-! ### Antiderivative, normalization, probability measure, CDF, and survival function -/

private def burrIIIAuxCDF (c k t : ℝ) : ℝ :=
  if 0 < t then (1 + t ^ (-c)) ^ (-k) else 0

private lemma hasDerivAt_burrIIIAuxCDF (hc : 0 < c) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (burrIIIAuxCDF c k) (burrIIIPDFReal c k t) t := by
  have hbase_pos : 0 < 1 + t ^ (-c) := by
    have : 0 < t ^ (-c) := Real.rpow_pos_of_pos ht _
    linarith
  have hraw : HasDerivAt (fun z ↦ (1 + z ^ (-c)) ^ (-k)) (burrIIIPDFReal c k t) t := by
    have hinner : HasDerivAt (fun z : ℝ ↦ 1 + z ^ (-c)) (-c * t ^ (-c - 1)) t := by
      simpa using ((hasDerivAt_id t).rpow_const (p := -c) (Or.inl ht.ne')).const_add (1 : ℝ)
    have houter := hinner.rpow_const (p := -k) (Or.inl hbase_pos.ne')
    rw [burrIIIPDFReal_of_pos hc hk ht]
    refine houter.congr_deriv ?_
    ring
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with z hz
  exact ite_eq_left_iff.mpr (fun hnot ↦ absurd hz hnot)

private lemma tendsto_burrIIIAuxCDF_nhdsGT_zero (hc : 0 < c) (hk : 0 < k) :
    Tendsto (burrIIIAuxCDF c k) (𝓝[>] 0) (𝓝 0) := by
  have hpow : Tendsto (fun t : ℝ ↦ t ^ (-c)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun t : ℝ ↦ (t⁻¹) ^ c) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop hc).comp tendsto_inv_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  have hbase : Tendsto (fun t : ℝ ↦ 1 + t ^ (-c)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (1 : ℝ) hpow
  have hlim : Tendsto (fun t : ℝ ↦ (1 + t ^ (-c)) ^ (-k)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hk).comp hbase
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot)).symm

private lemma continuousWithinAt_burrIIIAuxCDF_zero (hc : 0 < c) (hk : 0 < k) :
    ContinuousWithinAt (burrIIIAuxCDF c k) (Ici 0) 0 := by
  have h0 : burrIIIAuxCDF c k 0 = 0 := by simp [burrIIIAuxCDF]
  have hIci : Ici (0 : ℝ) = insert 0 (Ioi 0) := by
    ext t
    simp [le_iff_eq_or_lt, eq_comm]
  rw [ContinuousWithinAt, h0, hIci, nhdsWithin_insert, tendsto_sup]
  exact ⟨by simpa [h0] using tendsto_pure_nhds (burrIIIAuxCDF c k) 0,
    tendsto_burrIIIAuxCDF_nhdsGT_zero hc hk⟩

private lemma tendsto_burrIIIAuxCDF_atTop (hc : 0 < c) (k : ℝ) :
    Tendsto (burrIIIAuxCDF c k) atTop (𝓝 1) := by
  have hbase : Tendsto (fun t : ℝ ↦ 1 + t ^ (-c)) atTop (𝓝 1) := by
    simpa using (tendsto_rpow_neg_atTop hc).const_add (1 : ℝ)
  have hcont : ContinuousAt (fun u : ℝ ↦ u ^ (-k)) 1 :=
    Real.continuousAt_rpow_const 1 (-k) (Or.inl one_ne_zero)
  have hlim : Tendsto (fun t : ℝ ↦ (1 + t ^ (-c)) ^ (-k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using hcont.tendsto.comp hbase
  refine hlim.congr' ?_
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with t ht
  exact (ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot)).symm

/-- The real Burr Type III density is Lebesgue integrable for all parameters `c, k : ℝ`. -/
theorem integrable_burrIIIPDFReal (c k : ℝ) : Integrable (burrIIIPDFReal c k) := by
  by_cases hvalid : 0 < c ∧ 0 < k
  · rcases hvalid with ⟨hc, hk⟩
    have hIoi : IntegrableOn (burrIIIPDFReal c k) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (continuousWithinAt_burrIIIAuxCDF_zero hc hk)
        (fun t ht ↦ hasDerivAt_burrIIIAuxCDF hc hk ht)
        (fun t _ ↦ burrIIIPDFReal_nonneg c k t)
        (tendsto_burrIIIAuxCDF_atTop hc k)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
    by_contra hy'
    exact hy (burrIIIPDFReal_of_nonpos (not_lt.mp hy') c k)
  · have hzero : burrIIIPDFReal c k = fun _ ↦ 0 := by
      funext z
      simp only [burrIIIPDFReal]
      exact ite_eq_right_iff.mpr (fun hz ↦ absurd ⟨hz.1, hz.2.1⟩ hvalid)
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For `0 < c`, `0 < k`, and `0 < x`, the integral of `burrIIIPDFReal c k` on `(0, x]` equals
`(1 + x ^ (-c)) ^ (-k)`. -/
theorem integral_burrIIIPDFReal_Ioc_zero (hc : 0 < c) (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    ∫ t in Ioc 0 x, burrIIIPDFReal c k t = (1 + x ^ (-c)) ^ (-k) := by
  have hcont : ContinuousOn (burrIIIAuxCDF c k) (Icc 0 x) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact (continuousWithinAt_burrIIIAuxCDF_zero hc hk).mono Icc_subset_Ici_self
    · exact (hasDerivAt_burrIIIAuxCDF hc hk ht0).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Ioo 0 x, HasDerivAt (burrIIIAuxCDF c k) (burrIIIPDFReal c k t) t :=
    fun t ht ↦ hasDerivAt_burrIIIAuxCDF hc hk ht.1
  have hint : IntervalIntegrable (burrIIIPDFReal c k) volume 0 x :=
    (integrable_burrIIIPDFReal c k).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv hint]
  simp [burrIIIAuxCDF, hx]

/-- For positive shape parameters, `burrIIIPDFReal c k` integrates to `1` over `ℝ`. -/
theorem integral_burrIIIPDFReal (hc : 0 < c) (hk : 0 < k) :
    ∫ t, burrIIIPDFReal c k t = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun t ht ↦ burrIIIPDFReal_of_nonpos (not_lt.mp ht) c k),
    integral_Ioi_of_hasDerivAt_of_nonneg (continuousWithinAt_burrIIIAuxCDF_zero hc hk)
      (fun t ht ↦ hasDerivAt_burrIIIAuxCDF hc hk ht)
      (fun t _ ↦ burrIIIPDFReal_nonneg c k t)
      (tendsto_burrIIIAuxCDF_atTop hc k)]
  simp [burrIIIAuxCDF]

/-- For positive shape parameters, `burrIIIPDF c k` has Lebesgue integral `1`. -/
theorem lintegral_burrIIIPDF_eq_one (hc : 0 < c) (hk : 0 < k) :
    ∫⁻ t, burrIIIPDF c k t = 1 := by
  simp_rw [burrIIIPDF_eq_ofReal]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_burrIIIPDFReal c k)
      (ae_of_all _ fun t ↦ burrIIIPDFReal_nonneg c k t),
    integral_burrIIIPDFReal hc hk, ENNReal.ofReal_one]

/-- For positive shape parameters, `burrIIIMeasure c k` is a probability measure. -/
theorem isProbabilityMeasure_burrIIIMeasure (hc : 0 < c) (hk : 0 < k) :
    IsProbabilityMeasure (burrIIIMeasure c k) := by
  constructor
  rw [burrIIIMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_burrIIIPDF_eq_one hc hk]

/-- `burrIIIMeasure c k` is a probability measure iff both shape parameters are positive. -/
@[simp]
theorem isProbabilityMeasure_burrIIIMeasure_iff :
    IsProbabilityMeasure (burrIIIMeasure c k) ↔ 0 < c ∧ 0 < k := by
  constructor
  · intro hp
    by_contra h
    rw [burrIIIMeasure_of_not_pos h] at hp
    have hone : (0 : Measure ℝ) Set.univ = 1 :=
      @IsProbabilityMeasure.measure_univ ℝ _ (0 : Measure ℝ) hp
    exact zero_ne_one hone
  · rintro ⟨hc, hk⟩
    exact isProbabilityMeasure_burrIIIMeasure hc hk

/-- Every Burr Type III measure is finite, including the zero measure at invalid parameters. -/
instance instIsFiniteMeasureBurrIIIMeasure (c k : ℝ) :
    IsFiniteMeasure (burrIIIMeasure c k) := by
  by_cases h : 0 < c ∧ 0 < k
  · have : IsProbabilityMeasure (burrIIIMeasure c k) :=
      isProbabilityMeasure_burrIIIMeasure h.1 h.2
    infer_instance
  · rw [burrIIIMeasure_of_not_pos h]
    infer_instance

private lemma measureReal_burrIIIMeasure {S : Set ℝ} (hS : MeasurableSet S) :
    (burrIIIMeasure c k).real S = ∫ y in S, burrIIIPDFReal c k y := by
  rw [burrIIIMeasure_def, funext (burrIIIPDF_eq_ofReal c k)]
  exact TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (burrIIIPDFReal_nonneg c k)) hS
    (integrable_burrIIIPDFReal c k).integrableOn.aestronglyMeasurable.aemeasurable

/-- On `(0, ∞)`, the CDF of `burrIIIMeasure c k` equals `(1 + x ^ (-c)) ^ (-k)`. -/
theorem cdf_burrIIIMeasure_of_pos (hc : 0 < c) (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    cdf (burrIIIMeasure c k) x = (1 + x ^ (-c)) ^ (-k) := by
  have : IsProbabilityMeasure (burrIIIMeasure c k) :=
    isProbabilityMeasure_burrIIIMeasure hc hk
  rw [cdf_eq_real, measureReal_burrIIIMeasure measurableSet_Iic,
    (Iic_union_Ioc_eq_Iic hx.le).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      (integrable_burrIIIPDFReal c k).integrableOn (integrable_burrIIIPDFReal c k).integrableOn]
  have hzero : ∫ y in Iic (0 : ℝ), burrIIIPDFReal c k y = 0 :=
    integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
      burrIIIPDFReal_of_nonpos hy c k)
  rw [hzero, zero_add, integral_burrIIIPDFReal_Ioc_zero hc hk hx]

/-- On `(-∞, 0]`, the CDF of `burrIIIMeasure c k` vanishes. -/
theorem cdf_burrIIIMeasure_of_nonpos (hc : 0 < c) (hk : 0 < k) {x : ℝ} (hx : x ≤ 0) :
    cdf (burrIIIMeasure c k) x = 0 := by
  have : IsProbabilityMeasure (burrIIIMeasure c k) :=
    isProbabilityMeasure_burrIIIMeasure hc hk
  rw [cdf_eq_real, measureReal_burrIIIMeasure measurableSet_Iic]
  exact integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
    burrIIIPDFReal_of_nonpos (hy.trans hx) c k)

/-- Closed-form CDF of `burrIIIMeasure c k` on all of `ℝ`. -/
theorem cdf_burrIIIMeasure_eq (hc : 0 < c) (hk : 0 < k) (x : ℝ) :
    cdf (burrIIIMeasure c k) x =
      if x ≤ 0 then 0 else (1 + x ^ (-c)) ^ (-k) := by
  split_ifs with hx
  · exact cdf_burrIIIMeasure_of_nonpos hc hk hx
  · exact cdf_burrIIIMeasure_of_pos hc hk (not_le.mp hx)

/-- On `(0, ∞)`, the survival function of `burrIIIMeasure c k` equals
`1 - (1 + x ^ (-c)) ^ (-k)`. -/
theorem survivalFun_burrIIIMeasure_of_pos (hc : 0 < c) (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    survivalFun (burrIIIMeasure c k) x = 1 - (1 + x ^ (-c)) ^ (-k) := by
  rw [survivalFun_def, cdf_burrIIIMeasure_of_pos hc hk hx]

/-- On `(-∞, 0]`, the survival function of `burrIIIMeasure c k` equals `1`. -/
theorem survivalFun_burrIIIMeasure_of_nonpos (hc : 0 < c) (hk : 0 < k) {x : ℝ} (hx : x ≤ 0) :
    survivalFun (burrIIIMeasure c k) x = 1 := by
  rw [survivalFun_def, cdf_burrIIIMeasure_of_nonpos hc hk hx, sub_zero]

/-- Closed-form survival function of `burrIIIMeasure c k` on all of `ℝ`. -/
theorem survivalFun_burrIIIMeasure_eq (hc : 0 < c) (hk : 0 < k) (x : ℝ) :
    survivalFun (burrIIIMeasure c k) x =
      if x ≤ 0 then 1 else 1 - (1 + x ^ (-c)) ^ (-k) := by
  split_ifs with hx
  · exact survivalFun_burrIIIMeasure_of_nonpos hc hk hx
  · exact survivalFun_burrIIIMeasure_of_pos hc hk (not_le.mp hx)

/-- For positive shape parameters, the CDF of `burrIIIMeasure c k` is continuous on `ℝ`. -/
theorem continuous_cdf_burrIIIMeasure (hc : 0 < c) (hk : 0 < k) :
    Continuous (cdf (burrIIIMeasure c k)) := by
  have : IsProbabilityMeasure (burrIIIMeasure c k) :=
    isProbabilityMeasure_burrIIIMeasure hc hk
  exact Measure.continuous_cdf_of_noAtoms (burrIIIMeasure c k)

/-- For positive shape parameters, the CDF of `burrIIIMeasure c k` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_cdf_burrIIIMeasure (hc : 0 < c) (hk : 0 < k) :
    StrictMonoOn (cdf (burrIIIMeasure c k)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [cdf_burrIIIMeasure_of_pos hc hk hx, cdf_burrIIIMeasure_of_pos hc hk hy]
  have hxc_pos : 0 < x ^ c := Real.rpow_pos_of_pos hx c
  have hxyc : x ^ c < y ^ c := Real.rpow_lt_rpow hx.le hxy hc
  have hyxc : y ^ (-c) < x ^ (-c) := by
    rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le]
    exact inv_strictAnti₀ hxc_pos hxyc
  have hybase_pos : 0 < 1 + y ^ (-c) := by
    have : 0 < y ^ (-c) := Real.rpow_pos_of_pos hy _
    linarith
  have hbase_lt : 1 + y ^ (-c) < 1 + x ^ (-c) := by linarith
  have hyk_pos : 0 < (1 + y ^ (-c)) ^ k := Real.rpow_pos_of_pos hybase_pos k
  have hk_lt : (1 + y ^ (-c)) ^ k < (1 + x ^ (-c)) ^ k :=
    Real.rpow_lt_rpow hybase_pos.le hbase_lt hk
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + x ^ (-c)), Real.rpow_neg hybase_pos.le]
  exact inv_strictAnti₀ hyk_pos hk_lt

/-- For positive shape parameters, the survival function of `burrIIIMeasure c k` is strictly
decreasing on `(0, ∞)`. -/
theorem strictAntiOn_survivalFun_burrIIIMeasure (hc : 0 < c) (hk : 0 < k) :
    StrictAntiOn (survivalFun (burrIIIMeasure c k)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [survivalFun_def, survivalFun_def]
  exact sub_lt_sub_left (strictMonoOn_cdf_burrIIIMeasure hc hk hx hy hxy) 1

/-! ### Real-power moments and incomplete tail moments -/

private lemma hasDerivWithinAt_rpow_neg (c : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivWithinAt (fun z : ℝ ↦ z ^ (-c)) (-c * x ^ (-c - 1)) (Ioi 0) x := by
  simpa using ((hasDerivAt_id x).rpow_const (p := -c) (Or.inl hx.ne')).hasDerivWithinAt

private lemma injOn_rpow_neg_Ioi (hc : 0 < c) :
    InjOn (fun x : ℝ ↦ x ^ (-c)) (Ioi 0) := by
  intro x hx y hy hxy
  dsimp only at hxy
  have h1 : (x ^ (-c)) ^ (-c⁻¹) = (y ^ (-c)) ^ (-c⁻¹) := by rw [hxy]
  rw [← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le] at h1
  have hexp : (-c) * (-c⁻¹) = 1 := by field_simp [hc.ne']
  simpa [hexp] using h1

private lemma image_rpow_neg_Ioi_zero (hc : 0 < c) :
    (fun x : ℝ ↦ x ^ (-c)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext w
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact Real.rpow_pos_of_pos hx _
  · intro hw
    refine ⟨w ^ (-c⁻¹), Real.rpow_pos_of_pos hw _, ?_⟩
    rw [← Real.rpow_mul hw.le]
    have hexp : (-c⁻¹) * (-c) = 1 := by field_simp [hc.ne']
    simp [hexp]

private lemma image_rpow_neg_Ioi (hc : 0 < c) {t : ℝ} (ht : 0 < t) :
    (fun x : ℝ ↦ x ^ (-c)) '' Ioi t = Ioo (0 : ℝ) (t ^ (-c)) := by
  ext w
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨x, htx, rfl⟩
    have hx : 0 < x := ht.trans htx
    refine ⟨Real.rpow_pos_of_pos hx _, ?_⟩
    rw [Real.rpow_neg hx.le, Real.rpow_neg ht.le]
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos ht c) (Real.rpow_lt_rpow ht.le htx hc)
  · rintro ⟨hw0, hwt⟩
    refine ⟨w ^ (-c⁻¹), ?_, ?_⟩
    · have htc_pos : 0 < t ^ c := Real.rpow_pos_of_pos ht c
      have hwt' : w < (t ^ c)⁻¹ := by simpa [Real.rpow_neg ht.le] using hwt
      have htc_lt : t ^ c < w⁻¹ := (lt_inv_comm₀ hw0 htc_pos).mp hwt'
      have hrpow := Real.rpow_lt_rpow htc_pos.le htc_lt (inv_pos.mpr hc)
      rw [← Real.rpow_mul ht.le, mul_inv_cancel₀ hc.ne', Real.rpow_one] at hrpow
      simpa [Real.rpow_neg hw0.le, Real.inv_rpow hw0.le] using hrpow
    · rw [← Real.rpow_mul hw0.le]
      have hexp : (-c⁻¹) * (-c) = 1 := by field_simp [hc.ne']
      simp [hexp]

private lemma abs_deriv_smul_burrIII_rpow (hc : 0 < c) (hk : 0 < k) (r : ℝ)
    {x : ℝ} (hx : 0 < x) :
    |-c * x ^ (-c - 1)| •
      (k * ((x ^ (-c)) ^ ((1 - r / c) - 1) *
        (1 + x ^ (-c)) ^ (-((1 - r / c) + (k + r / c))))) =
      burrIIIPDFReal c k x * x ^ r := by
  have habs : |-c * x ^ (-c - 1)| = c * x ^ (-c - 1) := by
    rw [show -c * x ^ (-c - 1) = -(c * x ^ (-c - 1)) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  have hexp1 : (1 - r / c) - 1 = -r / c := by ring
  have hexp2 : -((1 - r / c) + (k + r / c)) = -k - 1 := by ring
  have hxr : (x ^ (-c)) ^ (-r / c) = x ^ r := by
    rw [← Real.rpow_mul hx.le]
    have hmul : (-c) * (-r / c) = r := by field_simp [hc.ne']
    rw [hmul]
  rw [smul_eq_mul, habs, hexp1, hexp2, hxr, burrIIIPDFReal_of_pos hc hk hx]
  ring

private lemma add_div_pos_of_neg_mul_lt (hc : 0 < c) (hlo : -c * k < r) : 0 < k + r / c := by
  have heq : (c * k + r) / c = k + r / c := by field_simp [hc.ne']
  linarith [div_pos (by linarith : 0 < c * k + r) hc]

private lemma one_sub_div_pos_of_lt (hc : 0 < c) (hhi : r < c) : 0 < 1 - r / c :=
  sub_pos.mpr ((div_lt_one hc).mpr hhi)

/-- For `0 < c`, `0 < k`, and `-c * k < r < c`, the real power `x ↦ x ^ r` is integrable against
`burrIIIMeasure c k`. -/
theorem integrable_rpow_burrIIIMeasure_of_bounds (hc : 0 < c) (hk : 0 < k)
    (hlo : -c * k < r) (hhi : r < c) :
    Integrable (fun x : ℝ ↦ x ^ r) (burrIIIMeasure c k) := by
  rw [integrable_burrIIIMeasure_iff]
  have ha := add_div_pos_of_neg_mul_lt hc hlo
  have hb := one_sub_div_pos_of_lt hc hhi
  have hbeta_int :
      IntegrableOn (fun w : ℝ ↦ k * (w ^ ((1 - r / c) - 1) *
        (1 + w) ^ (-((1 - r / c) + (k + r / c))))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow hb ha).const_mul k
  have hIoi : IntegrableOn (fun x : ℝ ↦ burrIIIPDFReal c k x • x ^ r) (Ioi 0) := by
    rw [← image_rpow_neg_Ioi_zero hc,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
        (fun x hx ↦ hasDerivWithinAt_rpow_neg c hx) (injOn_rpow_neg_Ioi hc)] at hbeta_int
    refine hbeta_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    simpa only [smul_eq_mul] using abs_deriv_smul_burrIII_rpow hc hk r hx
  refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
  by_contra hy'
  simp [burrIIIPDFReal_of_nonpos (not_lt.mp hy') c k] at hy

/-- **Real-power moment formula.** For `0 < c`, `0 < k`, and `-c * k < r < c`,
`∫ x, x ^ r ∂burrIIIMeasure c k = k * beta (k + r / c) (1 - r / c)`. -/
theorem integral_rpow_burrIIIMeasure (hc : 0 < c) (hk : 0 < k)
    (hlo : -c * k < r) (hhi : r < c) :
    ∫ x : ℝ, x ^ r ∂burrIIIMeasure c k =
      k * ProbabilityTheory.beta (k + r / c) (1 - r / c) := by
  have ha := add_div_pos_of_neg_mul_lt hc hlo
  have hb := one_sub_div_pos_of_lt hc hhi
  rw [integral_burrIIIMeasure_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun x hx ↦ by
      simp [burrIIIPDFReal_of_nonpos (not_lt.mp hx) c k]]
  have hcov : ∫ w in Ioi (0 : ℝ), k * (w ^ ((1 - r / c) - 1) *
      (1 + w) ^ (-((1 - r / c) + (k + r / c)))) =
      ∫ x in Ioi (0 : ℝ), burrIIIPDFReal c k x * x ^ r := by
    conv_lhs =>
      rw [← image_rpow_neg_Ioi_zero hc,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
          (fun x hx ↦ hasDerivWithinAt_rpow_neg c hx) (injOn_rpow_neg_Ioi hc)]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
      abs_deriv_smul_burrIII_rpow hc hk r hx
  simpa only [smul_eq_mul] using hcov.symm.trans (by
    rw [integral_const_mul, TauCeti.integral_rpow_mul_one_add_rpow hb ha,
      ProbabilityTheory.beta_comm])

/-- **Upper-tail real-power moment formula.** For `0 < c`, `0 < k`, `-c * k < r < c`, and `0 < t`,
the incomplete upper-tail moment `∫ x in Ioi t, x ^ r ∂burrIIIMeasure c k` equals
`k * beta (k + r / c) (1 - r / c) *`
`(1 - regularizedIncompleteBeta (k + r / c) (1 - r / c) ((1 + t ^ (-c))⁻¹))`. -/
theorem integral_rpow_burrIIIMeasure_Ioi (hc : 0 < c) (hk : 0 < k)
    (hlo : -c * k < r) (hhi : r < c) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi t, x ^ r ∂burrIIIMeasure c k =
      k * ProbabilityTheory.beta (k + r / c) (1 - r / c) *
        (1 - TauCeti.regularizedIncompleteBeta (k + r / c) (1 - r / c) ((1 + t ^ (-c))⁻¹)) := by
  have ha := add_div_pos_of_neg_mul_lt hc hlo
  have hb := one_sub_div_pos_of_lt hc hhi
  have hrewrite : ∫ x in Ioi t, x ^ r ∂burrIIIMeasure c k =
      ∫ x in Ioi t, burrIIIPDFReal c k x * x ^ r := by
    rw [← integral_indicator measurableSet_Ioi, integral_burrIIIMeasure_eq]
    have hind : (fun y : ℝ ↦ burrIIIPDFReal c k y • (Ioi t).indicator (fun z : ℝ ↦ z ^ r) y) =
        (Ioi t).indicator (fun y : ℝ ↦ burrIIIPDFReal c k y * y ^ r) := by
      funext y
      by_cases hy : y ∈ Ioi t <;> simp [hy]
    rw [hind, integral_indicator measurableSet_Ioi]
  let g : ℝ → ℝ := fun w ↦ w ^ ((1 - r / c) - 1) * (1 + w) ^ (-((1 - r / c) + (k + r / c)))
  have hcov : ∫ w in Ioo (0 : ℝ) (t ^ (-c)), k * g w =
      ∫ x in Ioi t, burrIIIPDFReal c k x * x ^ r := by
    rw [← image_rpow_neg_Ioi hc ht,
      integral_image_eq_integral_abs_deriv_smul (s := Ioi t) measurableSet_Ioi
        (fun x hx ↦ (hasDerivWithinAt_rpow_neg c (ht.trans hx)).mono (Ioi_subset_Ioi ht.le))
        ((injOn_rpow_neg_Ioi hc).mono (Ioi_subset_Ioi ht.le))]
    exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : t < x) ↦
      abs_deriv_smul_burrIII_rpow hc hk r (ht.trans hx)
  set w₀ : ℝ := t ^ (-c)
  have hw₀ : 0 < w₀ := Real.rpow_pos_of_pos ht _
  have hint_g : IntegrableOn g (Ioi 0) :=
    TauCeti.integrableOn_rpow_mul_one_add_rpow hb ha
  have hsplit : ∫ w in Ioi (0 : ℝ), g w =
      (∫ w in Ioo (0 : ℝ) w₀, g w) + (∫ w in Ioi w₀, g w) := by
    rw [(Ioc_union_Ioi_eq_Ioi hw₀.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_g.mono_set Ioc_subset_Ioi_self) (hint_g.mono_set (Ioi_subset_Ioi hw₀.le)),
      setIntegral_congr_set Ioo_ae_eq_Ioc]
  set v₀ : ℝ := w₀ / (1 + w₀)
  have hv₀_nonneg : 0 ≤ v₀ := div_nonneg hw₀.le (by linarith)
  have hv₀_lt_one : v₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hv₀_div : v₀ / (1 - v₀) = w₀ := by
    have h1 : 1 + w₀ ≠ 0 := by linarith
    dsimp only [v₀]
    field_simp [h1]
    ring
  have hv₀_sub : 1 - v₀ = (1 + w₀)⁻¹ := by
    have h1 : 1 + w₀ ≠ 0 := by linarith
    dsimp only [v₀]
    field_simp [h1]
    ring
  have htail : ∫ w in Ioi w₀, g w =
      ProbabilityTheory.beta (1 - r / c) (k + r / c) *
        (1 - TauCeti.regularizedIncompleteBeta (1 - r / c) (k + r / c) v₀) := by
    simpa only [g, hv₀_div] using
      TauCeti.integral_Ioi_rpow_one_add_rpow_tail_eq hb ha hv₀_nonneg hv₀_lt_one
  have htotal : ∫ w in Ioi (0 : ℝ), g w =
      ProbabilityTheory.beta (1 - r / c) (k + r / c) :=
    TauCeti.integral_rpow_mul_one_add_rpow hb ha
  have hsymm : TauCeti.regularizedIncompleteBeta (1 - r / c) (k + r / c) v₀ =
      1 - TauCeti.regularizedIncompleteBeta (k + r / c) (1 - r / c) ((1 + w₀)⁻¹) := by
    rw [TauCeti.regularizedIncompleteBeta_symm hb ha v₀, hv₀_sub]
  rw [hrewrite, ← hcov, integral_const_mul]
  have hIoo : ∫ w in Ioo (0 : ℝ) w₀, g w =
      ProbabilityTheory.beta (k + r / c) (1 - r / c) *
        (1 - TauCeti.regularizedIncompleteBeta (k + r / c) (1 - r / c) ((1 + w₀)⁻¹)) := by
    rw [htotal, htail, hsymm, ProbabilityTheory.beta_comm] at hsplit
    linarith
  rw [hIoo]
  ring

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: there exist positive parameters `(c, k)` (for instance `c = 1, k = 1`)
for which `burrIIIMeasure c k` is a probability measure. -/
theorem exists_isProbabilityMeasure_burrIIIMeasure :
    ∃ c k : ℝ, IsProbabilityMeasure (burrIIIMeasure c k) :=
  ⟨1, 1, isProbabilityMeasure_burrIIIMeasure zero_lt_one zero_lt_one⟩

/-- Sharpness witness: neither first shape `c = 0` nor second shape `k = 0` yields a probability
measure. -/
theorem not_isProbabilityMeasure_burrIIIMeasure_zero :
    ¬ IsProbabilityMeasure (burrIIIMeasure 0 1) ∧
      ¬ IsProbabilityMeasure (burrIIIMeasure 1 0) := by
  simp

end ProbabilityTheory
