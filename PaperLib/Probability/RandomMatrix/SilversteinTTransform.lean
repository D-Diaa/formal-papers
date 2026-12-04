module

public import PaperLib.Probability.RandomMatrix.SilversteinComplement
public import PaperLib.Probability.SpikedSampleCovariance.GeneralizedMarchenkoPastur
public import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPastur
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.ResolventTransform

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.Basic
import TauCeti.Probability.Distributions.MarchenkoPastur.ResolventTransform

/-!
# The Silverstein T-Transform and Shifted Marchenko–Pastur Inverses

This module develops the complex and real Silverstein `T`-transform
`T(s) = -s + s² ∫ t / (1 + t s) dν(t)`, its algebraic relation to the Silverstein `z`-transform
and generalized Marchenko–Pastur resolvent transforms, its `C¹` regularity and strict
antitonicity on every pole-free interval (including `s = 0` and atomic measures `ν`), the shifted
Marchenko–Pastur law `(marchenkoPasturMeasure ψ).map (shift + scale * ·)`, the closed-form
inverse `silversteinShiftMPInv` with exact branch domains and discrepancy counterexamples, and
the uninformative-branch bijection onto `(0, τ_crit⁻¹)` linking `s_un = -Λ_τ⁻¹`.

## Main declarations

- `silversteinT`, `silversteinRealT`, `silversteinRealTDeriv`, `silversteinRealT_eq_div`,
  `silversteinRealT_eq_mul_resolventTransform`: `T`-transforms and algebraic links to
  `silversteinRealZ` and `λ s m_μ(λ)`.
- `hasDerivAt_silversteinRealT`, `contDiffOn_silversteinRealT`, `silversteinRealTDeriv_neg`,
  `silversteinRealT_strictAntiOn`: `C¹` regularity, `T'(s) < 0`, and strict antitonicity.
- `shiftedMarchenkoPasturMeasure`, `isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure`,
  `upperSupportEdge_shiftedMarchenkoPasturMeasure`,
  `resolventTransform_shiftedMarchenkoPasturMeasure_eq`: shifted MP law, edge, and resolvent.
- `silversteinShiftMPXi`, `silversteinShiftMPInv`,
  `silversteinRealT_shiftedMP_eq_marchenkoPasturStieltjes`, `silversteinShiftMPInv_left_inv`,
  `silversteinShiftMPInv_right_inv_of_branch`, `silversteinShiftMPInv_right_inv_of_neg`,
  `silversteinShiftMPInv_right_inv_counterexample`,
  `silversteinShiftMP_subcritical_deriv_pos_counterexample`: closed forms, branch inverses, and
  discrepancy counterexamples.
- `silversteinRealT_neg_inv_eq_neg_resolventTransform`, `silversteinRealT_bijOn_uninfBranch`,
  `shiftedMPLambdaTau`, `silversteinShiftMP_lambdaTau_secular`,
  `silversteinShiftMP_uninfBranch_eq_neg_inv_lambdaTau`: uninformative branch and `s_un = -Λ_τ⁻¹`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace ProbabilityTheory

section GeneralTTransform

/-- Complex Silverstein `T`-transform `T(s) = -s + s ^ 2 * ∫ t / (1 + t * s) dν(t)`. -/
noncomputable def silversteinT (ν : Measure ℝ) (s : ℂ) : ℂ :=
  -s + s ^ 2 * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν

/-- Unapplied definitional formula for `silversteinT`. -/
theorem silversteinT_def (ν : Measure ℝ) :
    silversteinT ν = fun s : ℂ ↦ -s + s ^ 2 * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν :=
  (rfl)

/-- Pointwise evaluation formula for `silversteinT`. -/
@[simp]
theorem silversteinT_apply (ν : Measure ℝ) (s : ℂ) :
    silversteinT ν s = -s + s ^ 2 * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν :=
  (rfl)

/-- At `s = 0`, `silversteinT ν 0 = 0`. -/
theorem silversteinT_zero (ν : Measure ℝ) : silversteinT ν 0 = 0 := by
  simp [silversteinT_apply]

/-- Real Silverstein `T`-transform `T(s) = -s + s ^ 2 * ∫ t / (1 + t * s) dν(t)`. -/
noncomputable def silversteinRealT (ν : Measure ℝ) (s : ℝ) : ℝ :=
  -s + s ^ 2 * ∫ t : ℝ, t / (1 + t * s) ∂ν

/-- Unapplied definitional formula for `silversteinRealT`. -/
theorem silversteinRealT_def (ν : Measure ℝ) :
    silversteinRealT ν = fun s : ℝ ↦ -s + s ^ 2 * ∫ t : ℝ, t / (1 + t * s) ∂ν :=
  (rfl)

/-- Pointwise evaluation formula for `silversteinRealT`. -/
@[simp]
theorem silversteinRealT_apply (ν : Measure ℝ) (s : ℝ) :
    silversteinRealT ν s = -s + s ^ 2 * ∫ t : ℝ, t / (1 + t * s) ∂ν :=
  (rfl)

/-- At `s = 0`, `silversteinRealT ν 0 = 0`. -/
theorem silversteinRealT_zero (ν : Measure ℝ) : silversteinRealT ν 0 = 0 := by
  simp [silversteinRealT_apply]

/-- Evaluation of `silversteinT` on a real argument agrees with `silversteinRealT`. -/
theorem silversteinT_ofReal (ν : Measure ℝ) (s : ℝ) :
    silversteinT ν (s : ℂ) = (silversteinRealT ν s : ℂ) := by
  rw [silversteinT_apply, silversteinRealT_apply]
  have hint : ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * (s : ℂ)) ∂ν =
      ((∫ t : ℝ, t / (1 + t * s) ∂ν : ℝ) : ℂ) :=
    (integral_congr_ae (ae_of_all _ fun t ↦ by push_cast; rfl)).trans (integral_ofReal (𝕜 := ℂ))
  rw [hint]; push_cast; rfl

/-- Formal derivative `T'(s) = -1 + 2 s ∫ t / (1 + t s) dν - s² ∫ (t / (1 + t s))² dν`. -/
noncomputable def silversteinRealTDeriv (ν : Measure ℝ) (s : ℝ) : ℝ :=
  -1 + 2 * s * ∫ t : ℝ, t / (1 + t * s) ∂ν - s ^ 2 * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν

/-- Unapplied definitional formula for `silversteinRealTDeriv`. -/
theorem silversteinRealTDeriv_def (ν : Measure ℝ) :
    silversteinRealTDeriv ν = fun s : ℝ ↦
      -1 + 2 * s * ∫ t : ℝ, t / (1 + t * s) ∂ν - s ^ 2 * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν :=
  (rfl)

/-- Pointwise evaluation formula for `silversteinRealTDeriv`. -/
@[simp]
theorem silversteinRealTDeriv_apply (ν : Measure ℝ) (s : ℝ) :
    silversteinRealTDeriv ν s =
      -1 + 2 * s * ∫ t : ℝ, t / (1 + t * s) ∂ν - s ^ 2 * ∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν :=
  (rfl)

/-- At `s = 0`, `silversteinRealTDeriv ν 0 = -1`. -/
theorem silversteinRealTDeriv_zero (ν : Measure ℝ) : silversteinRealTDeriv ν 0 = -1 := by
  simp [silversteinRealTDeriv_apply]

/-- Relation `T(s) = (z(s) s² - (φ - 1) s) / φ` for `φ ≠ 0` and `s ≠ 0`. -/
theorem silversteinRealT_eq_div {φ : ℝ} (hφ : φ ≠ 0) (ν : Measure ℝ) {s : ℝ} (hs : s ≠ 0) :
    silversteinRealT ν s = (silversteinRealZ φ ν s * s ^ 2 - (φ - 1) * s) / φ := by
  rw [silversteinRealT_apply, silversteinRealZ_apply]; field_simp [hφ, hs]; ring

/-- Complex relation `T(s) = (z(s) s² - (φ - 1) s) / φ` for `φ ≠ 0` and `s ≠ 0`. -/
theorem silversteinT_eq_div {φ : ℝ} (hφ : φ ≠ 0) (ν : Measure ℝ) {s : ℂ} (hs : s ≠ 0) :
    silversteinT ν s = (silversteinZTransform φ ν s * s ^ 2 - ((φ : ℂ) - 1) * s) / φ := by
  rw [silversteinT_apply, silversteinZTransform_apply]
  have hφC : (φ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hφ
  field_simp [hφC, hs]; ring

/-- Off-support generalized MP identity: for `0 < φ`, `IsCompactNonnegProbMeasure ν`, and
`x₀ ∉ (generalizedMarchenkoPasturMeasure φ ν).support ∪ {0}`, letting
`s := (resolventTransform (generalizedCompanionMPMeasure φ ν) x₀).re`, one has
`x₀ * s * (resolventTransform (generalizedMarchenkoPasturMeasure φ ν) x₀).re` equal to
`silversteinRealT ν s`. -/
theorem silversteinRealT_eq_mul_resolventTransform {φ : ℝ} (hφ : 0 < φ) {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {x₀ : ℝ}
    (hx : x₀ ∉ (generalizedMarchenkoPasturMeasure φ ν).support ∪ {0}) :
    let s : ℝ := (resolventTransform (generalizedCompanionMPMeasure φ ν) (x₀ : ℂ)).re
    x₀ * s * (resolventTransform (generalizedMarchenkoPasturMeasure φ ν) (x₀ : ℂ)).re =
      silversteinRealT ν s := by
  have hx0 : x₀ ≠ 0 := fun h ↦ hx (Or.inr h)
  have hsc := silversteinChoi_mem_compl_support_gmp hφ hν hx
  have hxC : (x₀ : ℂ) ∉
      ((↑) : ℝ → ℂ) '' ((generalizedMarchenkoPasturMeasure φ ν).support ∪ {0}) :=
    fun ⟨_, hy, hyx⟩ ↦ hx (Complex.ofReal_injective hyx ▸ hy)
  have hres := resolventTransform_generalizedCompanionMPMeasure_eq_of_notMem_support hφ hν hxC
  rw [resolventTransform_eq_ofReal_integral, resolventTransform_eq_ofReal_integral] at hres
  have hs_eq : (resolventTransform (generalizedCompanionMPMeasure φ ν) (x₀ : ℂ)).re =
      (φ - 1) / x₀ + φ * ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedMarchenkoPasturMeasure φ ν) := by
    rw [resolventTransform_eq_ofReal_integral, ofReal_re]
    exact Complex.ofReal_injective (by
      simpa only [ofReal_add, ofReal_div, ofReal_sub, ofReal_one, ofReal_mul] using hres)
  have hs_ne : ((φ - 1) / x₀ +
      φ * ∫ x : ℝ, (x - x₀)⁻¹ ∂(generalizedMarchenkoPasturMeasure φ ν)) ≠ 0 :=
    (notMem_silversteinRealSingularitySet_iff.mp hsc.1).1
  dsimp only
  rw [hs_eq, silversteinRealT_eq_div hφ.ne' ν hs_ne, hsc.2.1,
    resolventTransform_eq_ofReal_integral, ofReal_re]
  field_simp [hφ.ne', hx0]; ring

private theorem exists_ball_bound_realSilversteinKernel {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {s : ℝ} (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    ∃ r > 0, ∃ C > 0, ∀ w ∈ Metric.ball s r, ∀ t ∈ ν.support,
      1 + t * w ≠ 0 ∧ |t / (1 + t * w)| ≤ C := by
  obtain ⟨t₀, ht₀, hmin⟩ := hν.isCompact_support.exists_isMinOn hν.support_nonempty
    (by fun_prop : Continuous fun t : ℝ ↦ |1 + t * s|).continuousOn
  set c := |1 + t₀ * s|
  have hc : 0 < c := abs_pos.mpr (hs t₀ ht₀)
  set M := upperSupportEdge ν
  have hM : 0 ≤ M := hν.upperSupportEdge_nonneg
  set r := c / (2 * (M + 1))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, (2 * M + 1) / c, by positivity, fun w hw t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc 0 M := hν.support_subset_Icc_upperSupportEdge ht
  have hts_ge : c ≤ |1 + t * s| := hmin ht
  have hdiff : |(1 + t * s) - (1 + t * w)| ≤ M * r := by
    rw [show (1 + t * s) - (1 + t * w) = t * (s - w) by ring, abs_mul, abs_of_nonneg ht_Icc.1,
      abs_sub_comm]
    exact mul_le_mul ht_Icc.2 (Metric.mem_ball.mp hw).le (abs_nonneg _) hM
  have hMr : M * r < c / 2 := by
    have hM1 : M + 1 ≠ 0 := by positivity
    rw [show M * r = (M / (M + 1)) * (c / 2) by dsimp only [r]; field_simp [hM1]]
    exact mul_lt_of_lt_one_left (half_pos hc) ((div_lt_one (by positivity)).mpr (lt_add_one M))
  have htw_ge : c / 2 ≤ |1 + t * w| := by
    have htri := abs_sub_abs_le_abs_sub (1 + t * s) (1 + t * w)
    linarith [le_abs_self (|1 + t * s| - |1 + t * w|)]
  have htw_ne : 1 + t * w ≠ 0 := abs_pos.mp ((half_pos hc).trans_le htw_ge)
  refine ⟨htw_ne, ?_⟩
  rw [abs_div, abs_of_nonneg ht_Icc.1]
  calc t / |1 + t * w| ≤ M / (c / 2) := div_le_div₀ hM ht_Icc.2 (half_pos hc) htw_ge
    _ ≤ (2 * M + 1) / c := by
        rw [show M / (c / 2) = 2 * M / c by ring]
        exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- The pole-free domain `{s : ℝ | ∀ t ∈ ν.support, 1 + t * s ≠ 0}` is open for compactly
supported nonnegative probability measures `ν`. -/
theorem isOpen_silversteinRealTDomain {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν) :
    IsOpen {s : ℝ | ∀ t ∈ ν.support, 1 + t * s ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr fun s hs ↦ ?_
  obtain ⟨r, hr, _, _, hbd⟩ := exists_ball_bound_realSilversteinKernel hν hs
  exact Filter.mem_of_superset (Metric.ball_mem_nhds s hr) fun w hw t ht ↦ (hbd w hw t ht).1

private theorem measurable_realSilversteinKernel (s : ℝ) :
    Measurable (fun t : ℝ ↦ t / (1 + t * s)) :=
  measurable_id.div (measurable_const.add (measurable_id.mul measurable_const))

private theorem integrable_realSilversteinKernel {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {s : ℝ} (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    Integrable (fun t : ℝ ↦ t / (1 + t * s)) ν := by
  have := hν.isProbabilityMeasure
  obtain ⟨r, hr, C, _, hbd⟩ := exists_ball_bound_realSilversteinKernel hν hs
  refine Integrable.of_bound (measurable_realSilversteinKernel s).aestronglyMeasurable C ?_
  filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := ν))] with t ht
  simpa only [Real.norm_eq_abs] using (hbd s (Metric.mem_ball_self hr) t ht).2

private theorem integrable_sq_realSilversteinKernel {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {s : ℝ} (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    Integrable (fun t : ℝ ↦ (t / (1 + t * s)) ^ 2) ν := by
  have := hν.isProbabilityMeasure
  obtain ⟨r, hr, C, _, hbd⟩ := exists_ball_bound_realSilversteinKernel hν hs
  refine Integrable.of_bound ((measurable_realSilversteinKernel s).pow_const 2).aestronglyMeasurable
    (C ^ 2) ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hbd s (Metric.mem_ball_self hr) t ht).2 2)

/-- For a compactly supported nonnegative probability measure `ν` and `s` satisfying
`∀ t ∈ ν.support, 1 + t * s ≠ 0`, `silversteinRealT ν s = -s * ∫ (1 + t * s)⁻¹ dν(t)`. -/
theorem silversteinRealT_eq_neg_mul_integral_inv {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {s : ℝ} (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    silversteinRealT ν s = -s * ∫ t : ℝ, (1 + t * s)⁻¹ ∂ν := by
  have := hν.isProbabilityMeasure
  have hint1 : Integrable (fun t : ℝ ↦ t / (1 + t * s)) ν :=
    integrable_realSilversteinKernel hν hs
  have hae : (fun t : ℝ ↦ -s + s ^ 2 * (t / (1 + t * s))) =ᵐ[ν]
      fun t : ℝ ↦ -s * (1 + t * s)⁻¹ := by
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := ν))] with t ht
    have h1ts : 1 + t * s ≠ 0 := hs t ht
    rw [show t / (1 + t * s) = t * (1 + t * s)⁻¹ from div_eq_mul_inv _ _]
    have h1 : 1 + s * t ≠ 0 := by rwa [mul_comm]
    field_simp [h1ts, h1]; ring
  calc silversteinRealT ν s = -s + ∫ t : ℝ, s ^ 2 * (t / (1 + t * s)) ∂ν := by
        rw [silversteinRealT_apply, integral_const_mul]
    _ = ∫ t : ℝ, (-s + s ^ 2 * (t / (1 + t * s))) ∂ν := by
        rw [integral_add (integrable_const (-s)) (hint1.const_mul (s ^ 2)), integral_const,
          probReal_univ, one_smul]
    _ = ∫ t : ℝ, -s * (1 + t * s)⁻¹ ∂ν := integral_congr_ae hae
    _ = -s * ∫ t : ℝ, (1 + t * s)⁻¹ ∂ν := integral_const_mul _ _

/-- Real differentiability of `silversteinRealT ν` at any `s` with `∀ t ∈ ν.support, 1 + t * s ≠ 0`
(including `s = 0`). -/
theorem hasDerivAt_silversteinRealT {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν) {s : ℝ}
    (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    HasDerivAt (silversteinRealT ν) (silversteinRealTDeriv ν s) s := by
  have := hν.isProbabilityMeasure
  obtain ⟨r, hr, C, _, hbd⟩ := exists_ball_bound_realSilversteinKernel hν hs
  let F : ℝ → ℝ → ℝ := fun w t ↦ t / (1 + t * w)
  let F' : ℝ → ℝ → ℝ := fun w t ↦ -(t / (1 + t * w)) ^ 2
  have hI1 : HasDerivAt (fun w : ℝ ↦ ∫ t : ℝ, t / (1 + t * w) ∂ν)
      (-∫ t : ℝ, (t / (1 + t * s)) ^ 2 ∂ν) s := by
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
      (Metric.ball_mem_nhds s hr)
      (Eventually.of_forall fun w ↦ (measurable_realSilversteinKernel w).aestronglyMeasurable)
      (integrable_realSilversteinKernel hν hs)
      ((measurable_realSilversteinKernel s).pow_const 2).neg.aestronglyMeasurable
      ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht w hw ↦ by
        simpa only [F', Real.norm_eq_abs, abs_neg, abs_pow] using
          pow_le_pow_left₀ (abs_nonneg _) (hbd w hw t ht).2 2)
      (integrable_const (C ^ 2))
      ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht w hw ↦ by
        have h1tw := (hbd w hw t ht).1
        exact (((hasDerivAt_const w t).div ((hasDerivAt_const w 1).add
          ((hasDerivAt_id w).const_mul t)) h1tw)).congr_deriv <| by
            dsimp only [F']; simp only [Pi.add_apply, id_eq]; field_simp [h1tw]; ring)).2
    refine hd.congr_deriv ?_; dsimp only [F']; exact integral_neg _
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
  have hT := (hasDerivAt_id s).neg.add (hsq.mul hI1)
  refine hT.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp) |>.congr_deriv ?_
  rw [silversteinRealTDeriv_apply]; ring

/-- Continuity of `silversteinRealTDeriv ν` at any `s` with `∀ t ∈ ν.support, 1 + t * s ≠ 0`. -/
theorem continuousAt_silversteinRealTDeriv {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν)
    {s : ℝ} (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    ContinuousAt (silversteinRealTDeriv ν) s := by
  have := hν.isProbabilityMeasure
  obtain ⟨r, hr, C, _, hbd⟩ := exists_ball_bound_realSilversteinKernel hν hs
  have hI1_cont : ContinuousAt (fun w : ℝ ↦ ∫ t : ℝ, t / (1 + t * w) ∂ν) s :=
    continuousAt_of_dominated (bound := fun _ ↦ C)
      (Eventually.of_forall fun w ↦ (measurable_realSilversteinKernel w).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds s hr) fun w hw ↦
        (ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦ by
          simpa only [Real.norm_eq_abs] using (hbd w hw t ht).2)
      (integrable_const C)
      ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦
        continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (hbd s (Metric.mem_ball_self hr) t ht).1)
  have hI2_cont : ContinuousAt (fun w : ℝ ↦ ∫ t : ℝ, (t / (1 + t * w)) ^ 2 ∂ν) s :=
    continuousAt_of_dominated (bound := fun _ ↦ C ^ 2)
      (Eventually.of_forall fun w ↦
        ((measurable_realSilversteinKernel w).pow_const 2).aestronglyMeasurable)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds s hr) fun w hw ↦
        (ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hbd w hw t ht).2 2)
      (integrable_const (C ^ 2))
      ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦
        (continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
          (hbd s (Metric.mem_ball_self hr) t ht).1).pow 2)
  simpa only [← silversteinRealTDeriv_apply] using
    (show ContinuousAt (fun w : ℝ ↦ -1 + 2 * w * (∫ t : ℝ, t / (1 + t * w) ∂ν) -
        w ^ 2 * ∫ t : ℝ, (t / (1 + t * w)) ^ 2 ∂ν) s from
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul hI1_cont)).sub
        ((continuousAt_id.pow 2).mul hI2_cont))

/-- `silversteinRealT ν` is `C¹` on any `UniqueDiffOn` set `I` (such as an open interval) disjoint
from poles `{s : ℝ | ∃ t ∈ ν.support, 1 + t * s = 0}`. -/
theorem contDiffOn_silversteinRealT {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν)
    {I : Set ℝ} (hIu : UniqueDiffOn ℝ I) (hI : ∀ s ∈ I, ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    ContDiffOn ℝ 1 (silversteinRealT ν) I := by
  refine (contDiffOn_one_iff_derivWithin hIu).mpr ⟨fun s hs ↦
    (hasDerivAt_silversteinRealT hν (hI s hs)).differentiableAt.differentiableWithinAt,
    fun s hs ↦ (continuousAt_silversteinRealTDeriv hν (hI s hs)).continuousWithinAt.congr
      (fun w hw ↦ (hasDerivAt_silversteinRealT hν (hI w hw)).hasDerivWithinAt.derivWithin
        (hIu w hw))
      ((hasDerivAt_silversteinRealT hν (hI s hs)).hasDerivWithinAt.derivWithin (hIu s hs))⟩

/-- Variance-completion formula for `silversteinRealTDeriv ν s`:
`T'(s) = -(1 - s ∫ t / (1 + t s) dν)² - s² ∫ (t / (1 + t s) - ∫ u / (1 + u s) dν)² dν`. -/
theorem silversteinRealTDeriv_eq_neg_sq_sub {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν)
    {s : ℝ} (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    silversteinRealTDeriv ν s =
      -(1 - s * ∫ t : ℝ, t / (1 + t * s) ∂ν) ^ 2 -
        s ^ 2 * ∫ t : ℝ, (t / (1 + t * s) - ∫ u : ℝ, u / (1 + u * s) ∂ν) ^ 2 ∂ν := by
  have := hν.isProbabilityMeasure
  set F : ℝ → ℝ := fun t ↦ t / (1 + t * s)
  set m : ℝ := ∫ t : ℝ, F t ∂ν
  have hint1 : Integrable F ν := integrable_realSilversteinKernel hν hs
  have hint2 : Integrable (fun t : ℝ ↦ F t ^ 2) ν := integrable_sq_realSilversteinKernel hν hs
  have hvar : ∫ t : ℝ, (F t - m) ^ 2 ∂ν = (∫ t : ℝ, F t ^ 2 ∂ν) - m ^ 2 := by
    calc ∫ t : ℝ, (F t - m) ^ 2 ∂ν
        = ∫ t : ℝ, ((F t ^ 2 - 2 * m * F t) + m ^ 2) ∂ν :=
          integral_congr_ae (ae_of_all _ fun t ↦ by ring)
      _ = (∫ t : ℝ, F t ^ 2 ∂ν) - 2 * m * m + m ^ 2 := by
          rw [show (∫ t : ℝ, (F t ^ 2 - 2 * m * F t + m ^ 2) ∂ν) =
              (∫ t : ℝ, (F t ^ 2 - 2 * m * F t) ∂ν) + ∫ _ : ℝ, m ^ 2 ∂ν from
                integral_add (hint2.sub (hint1.const_mul (2 * m))) (integrable_const (m ^ 2)),
            integral_sub hint2 (hint1.const_mul (2 * m)), integral_const_mul, integral_const,
            probReal_univ, one_smul]
      _ = (∫ t : ℝ, F t ^ 2 ∂ν) - m ^ 2 := by ring
  rw [silversteinRealTDeriv_apply]
  change -1 + 2 * s * m - s ^ 2 * (∫ t : ℝ, F t ^ 2 ∂ν) =
    -(1 - s * m) ^ 2 - s ^ 2 * ∫ t : ℝ, (F t - m) ^ 2 ∂ν
  rw [hvar]; ring

/-- Strict negativity `silversteinRealTDeriv ν s < 0` at every pole-free point `s` (including
`s = 0` and atomic measures `ν`). -/
theorem silversteinRealTDeriv_neg {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν) {s : ℝ}
    (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    silversteinRealTDeriv ν s < 0 := by
  have := hν.isProbabilityMeasure
  set F : ℝ → ℝ := fun t ↦ t / (1 + t * s)
  set m : ℝ := ∫ t : ℝ, F t ∂ν
  have hint1 := integrable_realSilversteinKernel hν hs
  have hint2 := integrable_sq_realSilversteinKernel hν hs
  have hint_sq : Integrable (fun t : ℝ ↦ (F t - m) ^ 2) ν :=
    (show (fun t : ℝ ↦ (F t - m) ^ 2) = fun t : ℝ ↦ (F t ^ 2 - 2 * m * F t) + m ^ 2 from
      funext fun t ↦ by ring) ▸ (hint2.sub (hint1.const_mul (2 * m))).add (integrable_const _)
  have hvar_nn : 0 ≤ ∫ t : ℝ, (F t - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hle : silversteinRealTDeriv ν s ≤ 0 := by
    rw [silversteinRealTDeriv_eq_neg_sq_sub hν hs]; nlinarith [sq_nonneg (1 - s * m), sq_nonneg s]
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [silversteinRealTDeriv_eq_neg_sq_sub hν hs] at heq
  have h1m : 1 - s * m = 0 := by nlinarith [sq_nonneg s, hvar_nn]
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at h1m
  have hm_eq : m = s⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
  have hvar0 : ∫ t : ℝ, (F t - m) ^ 2 ∂ν = 0 := by nlinarith [sq_pos_of_ne_zero hs0]
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hvar0
  obtain ⟨t, ht1, ht2⟩ := (hae0.and
    ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono hs)).exists
  have hFt : F t = s⁻¹ := by rw [← hm_eq]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp ht1)
  have h01 : t * s = 1 + t * s := by
    calc t * s = F t * (1 + t * s) * s := by dsimp only [F]; field_simp [ht2]
      _ = s⁻¹ * (1 + t * s) * s := by rw [hFt]
      _ = 1 + t * s := by field_simp [hs0]
  linarith

/-- Strict negativity of `deriv (silversteinRealT ν) s` at every pole-free point `s`. -/
theorem silversteinRealT_deriv_neg {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν) {s : ℝ}
    (hs : ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    deriv (silversteinRealT ν) s < 0 := by
  rw [(hasDerivAt_silversteinRealT hν hs).deriv]
  exact silversteinRealTDeriv_neg hν hs

/-- Strict antitonicity of `silversteinRealT ν` on any convex set (e.g. an interval) `I`
satisfying `∀ s ∈ I, ∀ t ∈ ν.support, 1 + t * s ≠ 0`. -/
theorem silversteinRealT_strictAntiOn {ν : Measure ℝ} (hν : IsCompactNonnegProbMeasure ν)
    {I : Set ℝ} (hIc : Convex ℝ I) (hI : ∀ s ∈ I, ∀ t ∈ ν.support, 1 + t * s ≠ 0) :
    StrictAntiOn (silversteinRealT ν) I :=
  strictAntiOn_of_deriv_neg hIc
    (fun s hs ↦ (hasDerivAt_silversteinRealT hν (hI s hs)).continuousAt.continuousWithinAt)
    fun s hs ↦ silversteinRealT_deriv_neg hν (hI s (interior_subset hs))

end GeneralTTransform

section ShiftedMarchenkoPastur

/-- Shifted and scaled Marchenko–Pastur law `(marchenkoPasturMeasure ψ).map (shift + scale * ·)`. -/
noncomputable def shiftedMarchenkoPasturMeasure (ψ shift scale : ℝ) : Measure ℝ :=
  (marchenkoPasturMeasure ψ).map (fun x : ℝ ↦ shift + scale * x)

/-- Definitional formula for `shiftedMarchenkoPasturMeasure`. -/
theorem shiftedMarchenkoPasturMeasure_def (ψ shift scale : ℝ) :
    shiftedMarchenkoPasturMeasure ψ shift scale =
      (marchenkoPasturMeasure ψ).map (fun x : ℝ ↦ shift + scale * x) :=
  (rfl)

/-- Measure evaluation formula for `shiftedMarchenkoPasturMeasure`. -/
@[simp]
theorem shiftedMarchenkoPasturMeasure_apply (ψ shift scale : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    shiftedMarchenkoPasturMeasure ψ shift scale s =
      marchenkoPasturMeasure ψ ((fun x : ℝ ↦ shift + scale * x) ⁻¹' s) :=
  Measure.map_apply (by fun_prop) hs

/-- At zero scale (`scale = 0`) for `0 ≤ ψ`, `shiftedMarchenkoPasturMeasure ψ shift 0` is the
Dirac mass at `shift`. -/
@[simp]
theorem shiftedMarchenkoPasturMeasure_zero_scale {ψ : ℝ} (hψ : 0 ≤ ψ) (shift : ℝ) :
    shiftedMarchenkoPasturMeasure ψ shift 0 = Measure.dirac shift := by
  have := isProbabilityMeasure_marchenkoPasturMeasure hψ
  rw [shiftedMarchenkoPasturMeasure_def]
  simp

/-- Exact topological support of `marchenkoPasturMeasure ψ` for `0 ≤ ψ`. -/
theorem support_marchenkoPasturMeasure_eq {ψ : ℝ} (hψ : 0 ≤ ψ) :
    (marchenkoPasturMeasure ψ).support =
      if ψ ≤ 1 then Icc (marchenkoPasturLowerEdge ψ) (marchenkoPasturUpperEdge ψ)
      else insert 0 (Icc (marchenkoPasturLowerEdge ψ) (marchenkoPasturUpperEdge ψ)) := by
  let y : ℝ≥0 := ⟨ψ, hψ⟩
  rw [marchenkoPasturMeasure_eq_marchenkoPastur hψ]
  change (TauCeti.Probability.marchenkoPastur y).support = _
  rw [TauCeti.Probability.support_marchenkoPastur y, marchenkoPasturLowerEdge_def,
    marchenkoPasturUpperEdge_def]
  rfl

/-- For `0 ≤ ψ`, `upperSupportEdge (marchenkoPasturMeasure ψ) = marchenkoPasturUpperEdge ψ`. -/
theorem upperSupportEdge_marchenkoPasturMeasure {ψ : ℝ} (hψ : 0 ≤ ψ) :
    upperSupportEdge (marchenkoPasturMeasure ψ) = marchenkoPasturUpperEdge ψ := by
  have hmp := isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ
  have hmem : marchenkoPasturUpperEdge ψ ∈ (marchenkoPasturMeasure ψ).support := by
    rw [support_marchenkoPasturMeasure_eq hψ]
    have hle := marchenkoPasturLowerEdge_le_marchenkoPasturUpperEdge ψ
    split_ifs <;> [exact right_mem_Icc.mpr hle; exact mem_insert_of_mem 0 (right_mem_Icc.mpr hle)]
  rw [upperSupportEdge_def]
  exact le_antisymm
    (csSup_le hmp.support_nonempty fun x hx ↦ (support_marchenkoPasturMeasure_subset ψ hx).2)
    (le_csSup hmp.bddAbove_support hmem)

private theorem support_map_continuous_of_isCompact_mp {μ : Measure ℝ} (hμ : IsCompact μ.support)
    {f : ℝ → ℝ} (hf : Continuous f) :
    (μ.map f).support = f '' μ.support := by
  have hcl := (hμ.image hf).isClosed
  ext y; constructor
  · intro hy; by_contra hnot
    have h0 : (μ.map f) (f '' μ.support)ᶜ = 0 := by
      rw [Measure.map_apply hf.measurable hcl.isOpen_compl.measurableSet]
      exact measure_mono_null (show f ⁻¹' (f '' μ.support)ᶜ ⊆ μ.supportᶜ from
        fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩) Measure.measure_compl_support
    exact absurd h0
      (ne_of_gt ((Measure.mem_support_iff_forall y).mp hy _ (hcl.isOpen_compl.mem_nhds hnot)))
  · rintro ⟨t, ht, rfl⟩; rw [Measure.mem_support_iff_forall]; intro U hU
    obtain ⟨V, hV_sub, hV_open, hV_mem⟩ := mem_nhds_iff.mp hU
    have hpos := (Measure.mem_support_iff_forall t).mp ht _ ((hV_open.preimage hf).mem_nhds hV_mem)
    rw [← Measure.map_apply hf.measurable hV_open.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hV_sub)

/-- Topological support of `shiftedMarchenkoPasturMeasure ψ shift scale` for `0 ≤ ψ`. -/
theorem support_shiftedMarchenkoPasturMeasure {ψ : ℝ} (hψ : 0 ≤ ψ) (shift scale : ℝ) :
    (shiftedMarchenkoPasturMeasure ψ shift scale).support =
      (fun x : ℝ ↦ shift + scale * x) '' (marchenkoPasturMeasure ψ).support :=
  support_map_continuous_of_isCompact_mp
    (isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ).isCompact_support (by fun_prop)

/-- For `0 ≤ ψ`, `0 ≤ shift`, `0 ≤ scale`, `shiftedMarchenkoPasturMeasure ψ shift scale` is a
compactly supported nonnegative probability measure. -/
theorem isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure {ψ shift scale : ℝ}
    (hψ : 0 ≤ ψ) (hshift : 0 ≤ shift) (hscale : 0 ≤ scale) :
    IsCompactNonnegProbMeasure (shiftedMarchenkoPasturMeasure ψ shift scale) := by
  have hmp := isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ
  have := hmp.isProbabilityMeasure
  refine isCompactNonnegProbMeasure_iff.mpr ⟨⟨by
    rw [shiftedMarchenkoPasturMeasure_apply _ _ _ MeasurableSet.univ, preimage_univ,
      measure_univ]⟩, ?_, ?_⟩
  · rw [support_shiftedMarchenkoPasturMeasure hψ]; exact hmp.isCompact_support.image (by fun_prop)
  · rw [support_shiftedMarchenkoPasturMeasure hψ]; rintro _ ⟨x, hx, rfl⟩
    exact add_nonneg hshift (mul_nonneg hscale (hmp.support_subset_Ici hx))

/-- Upper support edge of `shiftedMarchenkoPasturMeasure ψ shift scale` for `0 ≤ ψ` and
`0 ≤ scale`. -/
theorem upperSupportEdge_shiftedMarchenkoPasturMeasure {ψ : ℝ} (hψ : 0 ≤ ψ) (shift : ℝ)
    {scale : ℝ} (hscale : 0 ≤ scale) :
    upperSupportEdge (shiftedMarchenkoPasturMeasure ψ shift scale) =
      shift + scale * marchenkoPasturUpperEdge ψ := by
  have hmp := isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ
  have hmem : marchenkoPasturUpperEdge ψ ∈ (marchenkoPasturMeasure ψ).support := by
    rw [← upperSupportEdge_marchenkoPasturMeasure hψ]; exact hmp.mem_support_upperSupportEdge
  rw [upperSupportEdge_def, support_shiftedMarchenkoPasturMeasure hψ]
  refine le_antisymm (csSup_le (hmp.support_nonempty.image _) ?_) (le_csSup
    (hmp.isCompact_support.image (by fun_prop)).bddAbove ⟨marchenkoPasturUpperEdge ψ, hmem, rfl⟩)
  rintro _ ⟨x, hx, rfl⟩
  linarith [mul_le_mul_of_nonneg_left (support_marchenkoPasturMeasure_subset ψ hx).2 hscale]

/-- Complex resolvent transform of `shiftedMarchenkoPasturMeasure ψ shift scale` for
`scale ≠ 0`. -/
theorem resolventTransform_shiftedMarchenkoPasturMeasure_of_ne_zero (ψ shift : ℝ) {scale : ℝ}
    (hscale : scale ≠ 0) (z : ℂ) :
    resolventTransform (shiftedMarchenkoPasturMeasure ψ shift scale) z =
      (scale : ℂ)⁻¹ * resolventTransform (marchenkoPasturMeasure ψ) ((z - shift) / scale) :=
  MeasureTheory.resolventTransform_map_affine shift scale hscale z

/-- Above `shift + scale * marchenkoPasturUpperEdge ψ` (`0 ≤ ψ`, `0 < scale`), the real
resolvent integral of `shiftedMarchenkoPasturMeasure ψ shift scale` equals
`scale⁻¹ * marchenkoPasturStieltjes ψ ((lam - shift) / scale)`. -/
theorem resolventTransform_shiftedMarchenkoPasturMeasure_eq {ψ shift scale lam : ℝ}
    (hψ : 0 ≤ ψ) (hscale : 0 < scale)
    (hlam : shift + scale * marchenkoPasturUpperEdge ψ < lam) :
    ∫ x : ℝ, (x - lam)⁻¹ ∂(shiftedMarchenkoPasturMeasure ψ shift scale) =
      scale⁻¹ * marchenkoPasturStieltjes ψ ((lam - shift) / scale) := by
  have hlam' : marchenkoPasturUpperEdge ψ < (lam - shift) / scale := by
    rw [lt_div_iff₀ hscale]; linarith
  have hres := resolventTransform_shiftedMarchenkoPasturMeasure_of_ne_zero ψ shift hscale.ne'
    (lam : ℂ)
  rw [resolventTransform_eq_ofReal_integral, show (((lam : ℂ) - shift) / scale) =
      (((lam - shift) / scale : ℝ) : ℂ) by push_cast; rfl,
    resolventTransform_eq_ofReal_integral, integral_sub_inv_marchenkoPasturMeasure hψ hlam'] at hres
  exact Complex.ofReal_injective (by simpa only [ofReal_mul, ofReal_inv] using hres)

end ShiftedMarchenkoPastur

section ShiftedMPInverseAndBranches

/-- Auxiliary spectral coordinate `ξ(s) = -(1 + (1 - bSq) * s) / (bSq * s)` for the shifted
Marchenko–Pastur `T`-transform. -/
noncomputable def silversteinShiftMPXi (bSq s : ℝ) : ℝ :=
  -(1 + (1 - bSq) * s) / (bSq * s)

/-- Unapplied definitional formula for `silversteinShiftMPXi`. -/
theorem silversteinShiftMPXi_def (bSq : ℝ) :
    silversteinShiftMPXi bSq = fun s : ℝ ↦ -(1 + (1 - bSq) * s) / (bSq * s) :=
  (rfl)

/-- Pointwise evaluation formula for `silversteinShiftMPXi`. -/
@[simp]
theorem silversteinShiftMPXi_apply (bSq s : ℝ) :
    silversteinShiftMPXi bSq s = -(1 + (1 - bSq) * s) / (bSq * s) :=
  (rfl)

/-- Closed-form inverse candidate
`T⁻¹(t) = -(t (1 - ψ b² t)) / (1 + (1 - ψ b²) t - ψ b² (1 - b²) t²)` for shifted MP. -/
noncomputable def silversteinShiftMPInv (ψ bSq t : ℝ) : ℝ :=
  -(t * (1 - ψ * bSq * t)) / (1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2)

/-- Unapplied definitional formula for `silversteinShiftMPInv`. -/
theorem silversteinShiftMPInv_def (ψ bSq : ℝ) :
    silversteinShiftMPInv ψ bSq = fun t : ℝ ↦
      -(t * (1 - ψ * bSq * t)) / (1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2) :=
  (rfl)

/-- Pointwise evaluation formula for `silversteinShiftMPInv`. -/
@[simp]
theorem silversteinShiftMPInv_apply (ψ bSq t : ℝ) :
    silversteinShiftMPInv ψ bSq t =
      -(t * (1 - ψ * bSq * t)) / (1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2) :=
  (rfl)

/-- Complex auxiliary spectral coordinate `ξ(s) = -(1 + (1 - bSq) * s) / (bSq * s)`. -/
noncomputable def silversteinShiftMPXiC (bSq : ℝ) (s : ℂ) : ℂ :=
  -(1 + (1 - (bSq : ℂ)) * s) / ((bSq : ℂ) * s)

/-- Unapplied definitional formula for `silversteinShiftMPXiC`. -/
theorem silversteinShiftMPXiC_def (bSq : ℝ) :
    silversteinShiftMPXiC bSq = fun s : ℂ ↦ -(1 + (1 - (bSq : ℂ)) * s) / ((bSq : ℂ) * s) :=
  (rfl)

/-- Pointwise evaluation formula for `silversteinShiftMPXiC`. -/
@[simp]
theorem silversteinShiftMPXiC_apply (bSq : ℝ) (s : ℂ) :
    silversteinShiftMPXiC bSq s = -(1 + (1 - (bSq : ℂ)) * s) / ((bSq : ℂ) * s) :=
  (rfl)

/-- Real coercion of `silversteinShiftMPXi` agrees with `silversteinShiftMPXiC`. -/
theorem silversteinShiftMPXiC_ofReal (bSq s : ℝ) :
    silversteinShiftMPXiC bSq (s : ℂ) = (silversteinShiftMPXi bSq s : ℂ) := by
  simp only [silversteinShiftMPXiC_apply, silversteinShiftMPXi_apply]
  push_cast; rfl

/-- At zero scale (`bSq = 0`) and `0 ≤ ψ`, complex `silversteinT` equals `-s / (1 + s)` whenever
`1 + s ≠ 0`. -/
theorem silversteinT_shiftedMP_zero {ψ : ℝ} (hψ : 0 ≤ ψ) {s : ℂ} (hs : 1 + s ≠ 0) :
    silversteinT (shiftedMarchenkoPasturMeasure ψ 1 0) s = -s / (1 + s) := by
  rw [shiftedMarchenkoPasturMeasure_zero_scale hψ, silversteinT_apply, integral_dirac]
  simp only [ofReal_one, one_mul]; field_simp [hs]; ring

/-- At zero scale (`bSq = 0`) and `0 ≤ ψ`, `T(s) = -s / (1 + s)` whenever `1 + s ≠ 0`. -/
theorem silversteinRealT_shiftedMP_zero {ψ : ℝ} (hψ : 0 ≤ ψ) {s : ℝ} (hs : 1 + s ≠ 0) :
    silversteinRealT (shiftedMarchenkoPasturMeasure ψ 1 0) s = -s / (1 + s) := by
  rw [shiftedMarchenkoPasturMeasure_zero_scale hψ, silversteinRealT_apply, integral_dirac]
  simp only [one_mul]; field_simp [hs]; ring

/-- Singularity-set characterization for `shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq`:
when `0 ≤ ψ` and `bSq ≠ 0`, `s` avoids `silversteinRealSingularitySet` iff `s ≠ 0` and
`silversteinShiftMPXi bSq s ∉ (marchenkoPasturMeasure ψ).support`. -/
theorem notMem_singularitySet_shiftedMP_iff {ψ bSq s : ℝ} (hψ : 0 ≤ ψ) (hb : bSq ≠ 0) :
    s ∉ silversteinRealSingularitySet (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) ↔
      s ≠ 0 ∧ silversteinShiftMPXi bSq s ∉ (marchenkoPasturMeasure ψ).support := by
  rw [mem_silversteinRealSingularitySet, not_or, support_shiftedMarchenkoPasturMeasure hψ]
  refine ⟨fun ⟨hs0, hno⟩ ↦ ⟨hs0, fun hmem ↦ hno ⟨1 - bSq + bSq * silversteinShiftMPXi bSq s,
      ⟨_, hmem, rfl⟩, ?_⟩⟩, fun ⟨hs0, hno⟩ ↦ ⟨hs0, ?_⟩⟩
  · rw [silversteinShiftMPXi_apply]; field_simp [hb, hs0]; ring
  · rintro ⟨_, ⟨x, hx, rfl⟩, heq⟩
    apply hno; convert hx using 1
    rw [silversteinShiftMPXi_apply]
    have hfac : bSq * s * (x - -(1 + (1 - bSq) * s) / (bSq * s)) =
        1 + (1 - bSq + bSq * x) * s := by field_simp [hb, hs0]; ring
    rw [heq] at hfac
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hb hs0))).symm

/-- General complex shifted-MP representation in terms of the Marchenko–Pastur resolvent
transform: valid for all `0 ≤ ψ`, `bSq ≠ 0`, `s ∈ ℂ \ {0}`, and pole-free `s`. -/
theorem silversteinT_shiftedMP_eq_resolventTransform {ψ bSq : ℝ} (hψ : 0 ≤ ψ)
    (hb : bSq ≠ 0) {s : ℂ} (hs0 : s ≠ 0)
    (hs : ∀ t ∈ (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq).support,
      1 + (t : ℂ) * s ≠ 0) :
    silversteinT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s =
      -(1 / (bSq : ℂ)) * resolventTransform (marchenkoPasturMeasure ψ)
        (silversteinShiftMPXiC bSq s) := by
  set μ := marchenkoPasturMeasure ψ
  set ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
  have hmp := isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ
  have := hmp.isProbabilityMeasure
  have hbC : (bSq : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb
  set f : ℝ → ℝ := fun x ↦ (1 - bSq) + bSq * x
  have hcont : Continuous f := by fun_prop
  have hsupp_ν : ν.support = f '' μ.support := support_shiftedMarchenkoPasturMeasure hψ _ _
  have hs_fx : ∀ x ∈ μ.support, 1 + (f x : ℂ) * s ≠ 0 := fun x hx ↦
    hs (f x) (hsupp_ν ▸ ⟨x, hx, rfl⟩)
  have hxi_not : silversteinShiftMPXiC bSq s ∉ ((↑) : ℝ → ℂ) '' μ.support := by
    rintro ⟨x, hx, hxe⟩
    apply hs_fx x hx
    have h1 : (x : ℂ) - silversteinShiftMPXiC bSq s = 0 := sub_eq_zero.mpr hxe
    have h2 : (bSq : ℂ) * s * ((x : ℂ) - silversteinShiftMPXiC bSq s) =
        1 + (f x : ℂ) * s := by
      rw [silversteinShiftMPXiC_apply]; dsimp only [f]; push_cast; field_simp [hbC, hs0]; ring
    rw [h1, mul_zero] at h2
    exact h2.symm
  have hint_mp : Integrable (fun x : ℝ ↦ ((x : ℂ) - silversteinShiftMPXiC bSq s)⁻¹) μ := by
    have hcont_inv : ContinuousOn (fun x : ℝ ↦ ((x : ℂ) - silversteinShiftMPXiC bSq s)⁻¹)
        μ.support := by
      refine ContinuousOn.inv₀ (continuous_ofReal.sub continuous_const).continuousOn ?_
      intro x hx h0
      exact hxi_not ⟨x, hx, sub_eq_zero.mp h0⟩
    obtain ⟨M, hM⟩ := hmp.isCompact_support.exists_bound_of_continuousOn hcont_inv
    refine Integrable.of_bound (by fun_prop) M ?_
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with x hx
    exact hM x hx
  have hint_f : Integrable (fun x : ℝ ↦ (f x : ℂ) / (1 + (f x : ℂ) * s)) μ := by
    have hae : (fun x : ℝ ↦ (f x : ℂ) / (1 + (f x : ℂ) * s)) =ᵐ[μ]
        fun x : ℝ ↦ s⁻¹ - ((bSq : ℂ) * s ^ 2)⁻¹ *
          ((x : ℂ) - silversteinShiftMPXiC bSq s)⁻¹ := by
      filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with x hx
      set denom : ℂ := 1 + ((1 - bSq + bSq * x : ℝ) : ℂ) * s
      have h1f : denom ≠ 0 := by
        simpa [denom, f] using hs_fx x hx
      rw [silversteinShiftMPXiC_apply]
      have hX : (x : ℂ) - -(1 + (1 - (bSq : ℂ)) * s) / ((bSq : ℂ) * s) =
          denom / ((bSq : ℂ) * s) := by
        dsimp only [denom]; push_cast; field_simp [hbC, hs0]; ring
      dsimp only [f]; rw [hX]; push_cast; field_simp [hbC, hs0, h1f]
      dsimp only [denom]; push_cast; ring
    exact ((integrable_const s⁻¹).sub (hint_mp.const_mul _)).congr hae.symm
  have hmeas_C : Measurable (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * s)) := by fun_prop
  have hmap : ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * s) ∂ν =
      ∫ x : ℝ, (f x : ℂ) / (1 + (f x : ℂ) * s) ∂μ :=
    integral_map hcont.measurable.aemeasurable hmeas_C.aestronglyMeasurable
  have hae2 : (fun x : ℝ ↦ -s + s ^ 2 * ((f x : ℂ) / (1 + (f x : ℂ) * s))) =ᵐ[μ]
      fun x : ℝ ↦ -(1 / (bSq : ℂ)) * ((x : ℂ) - silversteinShiftMPXiC bSq s)⁻¹ := by
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with x hx
    set denom : ℂ := 1 + ((1 - bSq + bSq * x : ℝ) : ℂ) * s
    have h1f : denom ≠ 0 := by
      simpa [denom, f] using hs_fx x hx
    rw [silversteinShiftMPXiC_apply]
    have hX : (x : ℂ) - -(1 + (1 - (bSq : ℂ)) * s) / ((bSq : ℂ) * s) =
        denom / ((bSq : ℂ) * s) := by
      dsimp only [denom]; push_cast; field_simp [hbC, hs0]; ring
    dsimp only [f]; rw [hX]; push_cast; field_simp [hbC, hs0, h1f]
    dsimp only [denom]; push_cast; ring
  have hres_eq : resolventTransform μ (silversteinShiftMPXiC bSq s) =
      ∫ x : ℝ, ((x : ℂ) - silversteinShiftMPXiC bSq s)⁻¹ ∂μ := by
    rw [resolventTransform_apply]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap])
  calc silversteinT ν s = -s + ∫ x : ℝ, s ^ 2 * ((f x : ℂ) / (1 + (f x : ℂ) * s)) ∂μ := by
        rw [silversteinT_apply, hmap, integral_const_mul]
    _ = ∫ x : ℝ, (-s + s ^ 2 * ((f x : ℂ) / (1 + (f x : ℂ) * s))) ∂μ := by
        rw [integral_add (integrable_const (-s)) (hint_f.const_mul (s ^ 2)), integral_const,
          probReal_univ, one_smul]
    _ = ∫ x : ℝ, -(1 / (bSq : ℂ)) * ((x : ℂ) - silversteinShiftMPXiC bSq s)⁻¹ ∂μ :=
        integral_congr_ae hae2
    _ = -(1 / (bSq : ℂ)) * resolventTransform μ (silversteinShiftMPXiC bSq s) := by
        rw [integral_const_mul, hres_eq]

/-- General shifted-MP representation in terms of the Marchenko–Pastur resolvent transform:
valid for all `0 ≤ ψ`, `bSq ≠ 0`, `s ≠ 0`, and pole-free `s`. -/
theorem silversteinRealT_shiftedMP_eq_resolventTransform {ψ bSq s : ℝ} (hψ : 0 ≤ ψ)
    (hb : bSq ≠ 0) (hs0 : s ≠ 0)
    (hs : ∀ t ∈ (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq).support, 1 + t * s ≠ 0) :
    silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s =
      -(1 / bSq) * (resolventTransform (marchenkoPasturMeasure ψ)
        (silversteinShiftMPXi bSq s : ℂ)).re := by
  set μ := marchenkoPasturMeasure ψ
  set ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
  have hmp := isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ
  have := hmp.isProbabilityMeasure
  set f : ℝ → ℝ := fun x ↦ (1 - bSq) + bSq * x
  have hcont : Continuous f := by fun_prop
  have hsupp_ν : ν.support = f '' μ.support := support_shiftedMarchenkoPasturMeasure hψ _ _
  have hs_fx : ∀ x ∈ μ.support, 1 + f x * s ≠ 0 := fun x hx ↦
    hs (f x) (hsupp_ν ▸ ⟨x, hx, rfl⟩)
  have hxi_not : silversteinShiftMPXi bSq s ∉ μ.support := by
    have hsing : s ∉ silversteinRealSingularitySet ν := fun h ↦ by
      rcases mem_silversteinRealSingularitySet.mp h with rfl | ⟨t, ht, h0⟩
      · exact hs0 rfl
      · exact hs t ht h0
    exact ((notMem_singularitySet_shiftedMP_iff hψ hb).mp hsing).2
  have hint_mp : Integrable (fun x : ℝ ↦ (x - silversteinShiftMPXi bSq s)⁻¹) μ :=
    integrable_sub_inv_of_notMem_support hxi_not
  have hint_f : Integrable (fun x : ℝ ↦ f x / (1 + f x * s)) μ := by
    have hae : (fun x : ℝ ↦ f x / (1 + f x * s)) =ᵐ[μ]
        fun x : ℝ ↦ s⁻¹ - (bSq * s ^ 2)⁻¹ * (x - silversteinShiftMPXi bSq s)⁻¹ := by
      filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with x hx
      set denom := 1 + (1 - bSq + bSq * x) * s
      have h1f : denom ≠ 0 := hs_fx x hx
      rw [silversteinShiftMPXi_apply]
      have hX : x - -(1 + (1 - bSq) * s) / (bSq * s) = denom / (bSq * s) := by
        dsimp only [denom]; field_simp [hb, hs0]; ring
      dsimp only [f]; rw [hX]; field_simp [hb, hs0, h1f]; dsimp only [denom]; ring
    exact ((integrable_const s⁻¹).sub (hint_mp.const_mul _)).congr hae.symm
  have hmap : ∫ t : ℝ, t / (1 + t * s) ∂ν = ∫ x : ℝ, f x / (1 + f x * s) ∂μ :=
    integral_map hcont.measurable.aemeasurable
      (measurable_realSilversteinKernel s).aestronglyMeasurable
  have hae2 : (fun x : ℝ ↦ -s + s ^ 2 * (f x / (1 + f x * s))) =ᵐ[μ]
      fun x : ℝ ↦ -(1 / bSq) * (x - silversteinShiftMPXi bSq s)⁻¹ := by
    filter_upwards [ae_iff.mpr (Measure.measure_compl_support (μ := μ))] with x hx
    set denom := 1 + (1 - bSq + bSq * x) * s
    have h1f : denom ≠ 0 := hs_fx x hx
    rw [silversteinShiftMPXi_apply]
    have hX : x - -(1 + (1 - bSq) * s) / (bSq * s) = denom / (bSq * s) := by
      dsimp only [denom]; field_simp [hb, hs0]; ring
    dsimp only [f]; rw [hX]; field_simp [hb, hs0, h1f]; dsimp only [denom]; ring
  calc silversteinRealT ν s = -s + ∫ x : ℝ, s ^ 2 * (f x / (1 + f x * s)) ∂μ := by
        rw [silversteinRealT_apply, hmap, integral_const_mul]
    _ = ∫ x : ℝ, (-s + s ^ 2 * (f x / (1 + f x * s))) ∂μ := by
        rw [integral_add (integrable_const (-s)) (hint_f.const_mul (s ^ 2)), integral_const,
          probReal_univ, one_smul]
    _ = ∫ x : ℝ, -(1 / bSq) * (x - silversteinShiftMPXi bSq s)⁻¹ ∂μ := integral_congr_ae hae2
    _ = -(1 / bSq) * (resolventTransform μ (silversteinShiftMPXi bSq s : ℂ)).re := by
        rw [integral_const_mul, resolventTransform_eq_ofReal_integral, ofReal_re]

/-- Closed form of `silversteinRealT` for the shifted Marchenko–Pastur law above the upper
edge `marchenkoPasturUpperEdge ψ < silversteinShiftMPXi bSq s`. -/
theorem silversteinRealT_shiftedMP_eq_marchenkoPasturStieltjes {ψ bSq s : ℝ} (hψ : 0 ≤ ψ)
    (hb : bSq ≠ 0) (hs0 : s ≠ 0)
    (hxi : marchenkoPasturUpperEdge ψ < silversteinShiftMPXi bSq s) :
    silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s =
      -(1 / bSq) * marchenkoPasturStieltjes ψ (silversteinShiftMPXi bSq s) := by
  have hxi_not : silversteinShiftMPXi bSq s ∉ (marchenkoPasturMeasure ψ).support := fun h ↦
    not_le.mpr hxi (support_marchenkoPasturMeasure_subset ψ h).2
  have hsing := (notMem_singularitySet_shiftedMP_iff hψ hb).mpr ⟨hs0, hxi_not⟩
  have hs_pole : ∀ t ∈ (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq).support, 1 + t * s ≠ 0 :=
    fun t ht h0 ↦ hsing (mem_silversteinRealSingularitySet.mpr (Or.inr ⟨t, ht, h0⟩))
  rw [silversteinRealT_shiftedMP_eq_resolventTransform hψ hb hs0 hs_pole,
    resolventTransform_eq_ofReal_integral,
    integral_sub_inv_marchenkoPasturMeasure hψ hxi, ofReal_re]

private theorem marchenkoPastur_resolvent_quad_real {ψ ξ : ℝ} (hψ : 0 ≤ ψ)
    (hxi : ξ ∉ (marchenkoPasturMeasure ψ).support) :
    let m := (resolventTransform (marchenkoPasturMeasure ψ) (ξ : ℂ)).re
    ψ * ξ * (m * m) + (ξ + ψ - 1) * m + 1 = 0 := by
  let y : ℝ≥0 := ⟨ψ, hψ⟩
  have hxiC : (ξ : ℂ) ∉ ((↑) : ℝ → ℂ) '' (TauCeti.Probability.marchenkoPastur y).support := by
    rintro ⟨x, hx, hxe⟩
    apply hxi
    rw [marchenkoPasturMeasure_eq_marchenkoPastur hψ]
    exact Complex.ofReal_injective hxe ▸ hx
  have hquad := TauCeti.Probability.resolventTransform_marchenkoPastur_quadratic_eq_zero hxiC
  change ((ψ : ℂ) * (ξ : ℂ) * _ + ((ξ : ℂ) + (ψ : ℂ) - 1) * _ + 1 = 0) at hquad
  set m := (resolventTransform (marchenkoPasturMeasure ψ) (ξ : ℂ)).re
  have hm_eq : resolventTransform (TauCeti.Probability.marchenkoPastur y) (ξ : ℂ) = (m : ℂ) := by
    have hre := resolventTransform_eq_ofReal_integral (marchenkoPasturMeasure ψ) ξ
    have hm_int : m = ∫ x : ℝ, (x - ξ)⁻¹ ∂(marchenkoPasturMeasure ψ) := by
      dsimp only [m]; rw [hre, ofReal_re]
    change resolventTransform (TauCeti.Probability.marchenkoPastur ⟨ψ, hψ⟩) (ξ : ℂ) = _
    rw [← marchenkoPasturMeasure_eq_marchenkoPastur hψ, hre, hm_int]
  rw [hm_eq] at hquad
  exact Complex.ofReal_injective (by
    simpa only [ofReal_add, ofReal_mul, ofReal_sub, ofReal_one, ofReal_zero] using hquad)

/-- Global left inverse identity on shifted Marchenko–Pastur: for `0 ≤ ψ` and any pole-free `s`,
the inverse denominator is nonzero and `silversteinShiftMPInv ψ bSq (T(s)) = s`. -/
theorem silversteinShiftMPInv_left_inv {ψ bSq s : ℝ} (hψ : 0 ≤ ψ)
    (hs : ∀ t ∈ (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq).support, 1 + t * s ≠ 0) :
    1 + (1 - ψ * bSq) * silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s -
        ψ * bSq * (1 - bSq) *
          (silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s) ^ 2 ≠ 0 ∧
      silversteinShiftMPInv ψ bSq
        (silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s) = s := by
  set t := silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s
  set D := 1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2
  rcases eq_or_ne s 0 with rfl | hs0
  · have ht0 : t = 0 := silversteinRealT_zero _
    exact ⟨by simp [D, ht0], by simp [silversteinShiftMPInv_apply, ht0]⟩
  rcases eq_or_ne bSq 0 with rfl | hb0
  · have h1s : 1 + s ≠ 0 := by
      simpa using hs 1 (by
        rw [sub_zero, shiftedMarchenkoPasturMeasure_zero_scale hψ, Measure.mem_support_iff_forall]
        exact fun U hU ↦ by rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]; exact zero_lt_one)
    have ht_eq : t = -s / (1 + s) := by
      dsimp only [t]; rw [sub_zero, silversteinRealT_shiftedMP_zero hψ h1s]
    have hD_eq : D = (1 + s)⁻¹ := by dsimp only [D]; rw [ht_eq]; field_simp [h1s]; ring
    have hD_ne : D ≠ 0 := hD_eq ▸ inv_ne_zero h1s
    refine ⟨hD_ne, ?_⟩
    rw [silversteinShiftMPInv_apply]
    change -(t * (1 - ψ * 0 * t)) / D = s
    rw [ht_eq, hD_eq]; field_simp [h1s]; ring
  have hsing : s ∉ silversteinRealSingularitySet (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) :=
    mt mem_silversteinRealSingularitySet.mp (not_or.mpr ⟨hs0, fun ⟨x, hx, h0⟩ ↦ hs x hx h0⟩)
  have hxi_not : silversteinShiftMPXi bSq s ∉ (marchenkoPasturMeasure ψ).support :=
    ((notMem_singularitySet_shiftedMP_iff hψ hb0).mp hsing).2
  have hquadR := marchenkoPastur_resolvent_quad_real hψ hxi_not
  set m := (resolventTransform (marchenkoPasturMeasure ψ) (silversteinShiftMPXi bSq s : ℂ)).re
  have ht_eq : t = -(1 / bSq) * m := silversteinRealT_shiftedMP_eq_resolventTransform hψ hb0 hs0 hs
  have hm_t : m = -bSq * t := by rw [ht_eq]; field_simp [hb0]
  have hlin : D * s + t * (1 - ψ * bSq * t) = 0 := by
    rw [hm_t, silversteinShiftMPXi_apply] at hquadR
    field_simp [hb0, hs0] at hquadR; dsimp only [D]; linear_combination hquadR
  have hD_ne : D ≠ 0 := fun hD0 ↦ by
    rw [hD0, zero_mul, zero_add] at hlin
    rcases mul_eq_zero.mp hlin with ht0 | h1t
    · dsimp only [D] at hD0; rw [ht0] at hD0; norm_num at hD0
    · have hψ0 : ψ ≠ 0 := fun h0 ↦ by simp [h0] at h1t
      have ht_val : t = (ψ * bSq)⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
      have hD_val : D = ψ⁻¹ := by dsimp only [D]; rw [ht_val]; field_simp [hψ0, hb0]; ring
      exact inv_ne_zero hψ0 (hD_val ▸ hD0)
  refine ⟨hD_ne, ?_⟩
  rw [silversteinShiftMPInv_apply]; change -(t * (1 - ψ * bSq * t)) / D = s
  rw [div_eq_iff hD_ne]; linarith

/-- Left inverse on the uninformative interval `(-1 / λ_+^ν, 0)`. -/
theorem silversteinShiftMPInv_left_inv_of_mem_Ioo {ψ bSq s : ℝ} (hψ : 0 ≤ ψ) (hb0 : 0 ≤ bSq)
    (hb1 : bSq ≤ 1)
    (hs : s ∈ Ioo (-(1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹) 0) :
    silversteinShiftMPInv ψ bSq
      (silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s) = s := by
  have hν := isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure hψ (sub_nonneg.mpr hb1) hb0
  have hup := upperSupportEdge_shiftedMarchenkoPasturMeasure hψ (1 - bSq) hb0
  have hlam_pos : 0 < 1 - bSq + bSq * marchenkoPasturUpperEdge ψ := by
    nlinarith [one_le_marchenkoPasturUpperEdge ψ]
  refine (silversteinShiftMPInv_left_inv hψ fun t ht ↦ ?_).2
  have ht_Icc := hν.support_subset_Icc_upperSupportEdge ht
  rw [hup] at ht_Icc
  have hneg : -(t * s) < 1 := calc
    -(t * s) = t * (-s) := by ring
    _ ≤ (1 - bSq + bSq * marchenkoPasturUpperEdge ψ) * (-s) :=
        mul_le_mul_of_nonneg_right ht_Icc.2 (by linarith [hs.2])
    _ < (1 - bSq + bSq * marchenkoPasturUpperEdge ψ) *
          (1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹ :=
        mul_lt_mul_of_pos_left (by linarith [hs.1]) hlam_pos
    _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
  linarith

/-- Left inverse for positive `s > 0` (`0 ≤ bSq ≤ 1`, `0 ≤ ψ`). -/
theorem silversteinShiftMPInv_left_inv_of_pos {ψ bSq s : ℝ} (hψ : 0 ≤ ψ) (hb0 : 0 ≤ bSq)
    (hb1 : bSq ≤ 1) (hs : 0 < s) :
    silversteinShiftMPInv ψ bSq
      (silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s) = s := by
  have hν := isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure hψ (sub_nonneg.mpr hb1) hb0
  exact (silversteinShiftMPInv_left_inv hψ fun t ht ↦ by
    have ht0 : 0 ≤ t := hν.support_subset_Ici ht
    nlinarith).2

/-- Right inverse at `bSq = 0` (`t ≠ -1`). -/
theorem silversteinShiftMPInv_right_inv_zero_scale {ψ : ℝ} (hψ : 0 ≤ ψ) {t : ℝ} (ht : t ≠ -1) :
    silversteinRealT (shiftedMarchenkoPasturMeasure ψ 1 0) (silversteinShiftMPInv ψ 0 t) = t := by
  have h1t : 1 + t ≠ 0 := fun h ↦ ht (by linarith)
  have hs_eq : silversteinShiftMPInv ψ 0 t = -t / (1 + t) := by
    rw [silversteinShiftMPInv_apply]; simp [div_eq_mul_inv]
  have h1s : 1 + silversteinShiftMPInv ψ 0 t ≠ 0 := by
    rw [hs_eq, show 1 + -t / (1 + t) = (1 + t)⁻¹ by field_simp [h1t]; ring]
    exact inv_ne_zero h1t
  rw [silversteinRealT_shiftedMP_zero hψ h1s, hs_eq]; field_simp [h1t]; ring

/-- **Sharp right-inverse repair on the principal positive branch**: for `0 < ψ`, `0 < bSq ≤ 1`,
and `0 ≤ t < (bSq * √ψ * (1 + √ψ))⁻¹ = τ_crit⁻¹`, `s := silversteinShiftMPInv ψ bSq t` belongs
to `(-1 / λ_+^ν, 0]` and satisfies
`silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s = t`. -/
theorem silversteinShiftMPInv_right_inv_of_branch {ψ bSq t : ℝ} (hψ : 0 < ψ) (hb0 : 0 < bSq)
    (hb1 : bSq ≤ 1) (ht0 : 0 ≤ t) (ht1 : t < (bSq * Real.sqrt ψ * (1 + Real.sqrt ψ))⁻¹) :
    silversteinShiftMPInv ψ bSq t ∈
        Ioc (-(1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹) 0 ∧
      silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq)
        (silversteinShiftMPInv ψ bSq t) = t := by
  have hlam_pos : 0 < 1 - bSq + bSq * marchenkoPasturUpperEdge ψ := by
    nlinarith [one_le_marchenkoPasturUpperEdge ψ]
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [silversteinShiftMPInv_apply, hlam_pos]
  set sqψ := Real.sqrt ψ
  have hsqψ_pos : 0 < sqψ := Real.sqrt_pos.mpr hψ
  have hsqψ_sq : sqψ ^ 2 = ψ := Real.sq_sqrt hψ.le
  set u := bSq * t
  have hu_pos : 0 < u := mul_pos hb0 ht_pos
  have hu_crit : sqψ * (1 + sqψ) * u < 1 := by
    have hcrit_pos : 0 < bSq * sqψ * (1 + sqψ) := by positivity
    rw [inv_eq_one_div, lt_div_iff₀ hcrit_pos] at ht1
    dsimp only [u]; linarith
  have h1ψu : 0 < 1 - ψ * u := by
    have hsq_lt : ψ < sqψ * (1 + sqψ) := by rw [← hsqψ_sq]; nlinarith
    linarith [mul_lt_mul_of_pos_right hsq_lt hu_pos]
  have h1ψ1u : 0 < 1 - (ψ - 1) * u := by
    rcases le_or_gt 1 ψ with h1 | h1
    · have hlt : ψ - 1 < sqψ * (1 + sqψ) := by rw [← hsqψ_sq]; nlinarith
      linarith [mul_lt_mul_of_pos_right hlt hu_pos]
    · nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h1) hu_pos]
  set D := 1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2
  have hD_pos : 0 < D := by
    have hterm : 0 ≤ (1 - bSq) * t * (1 - ψ * u) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hb1) ht_pos.le) h1ψu.le
    rw [show D = (1 - bSq) * t * (1 - ψ * u) + (1 - (ψ - 1) * u) by dsimp only [D, u]; ring]
    linarith
  set s := silversteinShiftMPInv ψ bSq t
  have hs_eq : s = -(t * (1 - ψ * u)) / D := by
    dsimp only [s, u]; rw [silversteinShiftMPInv_apply]; ring
  have hs_neg : s < 0 := by
    rw [hs_eq]; exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos ht_pos h1ψu)) hD_pos
  have hs0 : s ≠ 0 := hs_neg.ne
  set ξ := silversteinShiftMPXi bSq s
  have hξ_eq : ξ = (1 - (ψ - 1) * u) / (u * (1 - ψ * u)) := by
    dsimp only [ξ]; rw [silversteinShiftMPXi_apply, hs_eq]
    have hu1 : u * (1 - ψ * u) ≠ 0 := (mul_pos hu_pos h1ψu).ne'
    field_simp [hb0.ne', hD_pos.ne', hu1, (mul_pos ht_pos h1ψu).ne']; dsimp only [D, u]; ring
  have hξ_gt : marchenkoPasturUpperEdge ψ < ξ := by
    rw [marchenkoPasturUpperEdge_def, hξ_eq]
    have hdiff : (1 - (ψ - 1) * u) / (u * (1 - ψ * u)) - (1 + sqψ) ^ 2 =
        (1 - sqψ * (1 + sqψ) * u) ^ 2 / (u * (1 - ψ * u)) := by
      field_simp [(mul_pos hu_pos h1ψu).ne']; rw [← hsqψ_sq]; ring
    have hdiv : 0 < (1 - sqψ * (1 + sqψ) * u) ^ 2 / (u * (1 - ψ * u)) :=
      div_pos (sq_pos_of_pos (by linarith)) (mul_pos hu_pos h1ψu)
    linarith
  have hs_gt : -(1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹ < s := by
    have hbs : 0 < bSq * (-s) := mul_pos hb0 (neg_pos.mpr hs_neg)
    have hξ_pos_eq : ξ = (1 + (1 - bSq) * s) / (bSq * (-s)) := by
      dsimp only [ξ]; rw [silversteinShiftMPXi_apply]; field_simp [hb0.ne', hs0]
    rw [hξ_pos_eq, lt_div_iff₀ hbs] at hξ_gt
    have h1 : 0 < 1 + (1 - bSq + bSq * marchenkoPasturUpperEdge ψ) * s := by nlinarith
    rw [neg_lt, inv_eq_one_div, lt_div_iff₀ hlam_pos]; linarith
  refine ⟨⟨hs_gt, hs_neg.le⟩, ?_⟩
  rw [silversteinRealT_shiftedMP_eq_marchenkoPasturStieltjes hψ.le hb0.ne' hs0 hξ_gt]
  set m := marchenkoPasturStieltjes ψ ξ
  have hrad := two_mul_mul_marchenkoPasturStieltjes_add hψ hξ_gt.le
  have hquad_m := marchenkoPasturStieltjes_quad_eq hψ.le hξ_gt
  have hquad_u : ψ * ξ * (-u) ^ 2 + (ξ + ψ - 1) * (-u) + 1 = 0 := by
    rw [hξ_eq]; field_simp [(mul_pos hu_pos h1ψu).ne']; ring
  have hsq_eq : (2 * ψ * ξ * m + ξ + ψ - 1) ^ 2 = (2 * ψ * ξ * (-u) + ξ + ψ - 1) ^ 2 := by
    linear_combination 4 * ψ * ξ * (hquad_m - hquad_u)
  have hpos_m : 0 ≤ 2 * ψ * ξ * m + ξ + ψ - 1 := by rw [hrad]; exact Real.sqrt_nonneg _
  have hpos_u : 0 < 2 * ψ * ξ * (-u) + ξ + ψ - 1 := by
    have hfac : 2 * ψ * ξ * (-u) + ξ + ψ - 1 =
        (1 - sqψ * (1 + sqψ) * u) * (1 - sqψ * (sqψ - 1) * u) / (u * (1 - ψ * u)) := by
      rw [hξ_eq]; field_simp [(mul_pos hu_pos h1ψu).ne']; rw [← hsqψ_sq]; ring
    have hfac2 : 0 < 1 - sqψ * (sqψ - 1) * u := by
      rcases le_or_gt 1 sqψ with h1 | h1
      · linarith [mul_lt_mul_of_pos_right (by nlinarith : sqψ * (sqψ - 1) < sqψ * (1 + sqψ))
          hu_pos]
      · linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hsqψ_pos (sub_neg.mpr h1)) hu_pos]
    rw [hfac]; exact div_pos (mul_pos (by linarith) hfac2) (mul_pos hu_pos h1ψu)
  have hlin_eq : 2 * ψ * ξ * m + ξ + ψ - 1 = 2 * ψ * ξ * (-u) + ξ + ψ - 1 := by
    nlinarith [mul_self_eq_mul_self_iff.mp (by simpa only [sq] using hsq_eq)]
  have hξ_pos : 0 < ξ := (marchenkoPasturUpperEdge_pos ψ).trans hξ_gt
  have hm_u : m = -u := mul_left_cancel₀ (by positivity : 2 * ψ * ξ ≠ 0) (by linarith)
  change -(1 / bSq) * m = t; rw [hm_u]; dsimp only [u]; field_simp [hb0.ne']

/-- When `0 < t < (bSq * √ψ * (1 + √ψ))⁻¹`, `silversteinShiftMPInv ψ bSq t` lies in the open
uninformative interval `Ioo (-λ_+^ν⁻¹) 0`. -/
theorem silversteinShiftMPInv_mem_Ioo_of_pos {ψ bSq t : ℝ} (hψ : 0 < ψ) (hb0 : 0 < bSq)
    (hb1 : bSq ≤ 1) (ht0 : 0 < t) (ht1 : t < (bSq * Real.sqrt ψ * (1 + Real.sqrt ψ))⁻¹) :
    silversteinShiftMPInv ψ bSq t ∈ Ioo (-(1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹) 0 := by
  have hbr := silversteinShiftMPInv_right_inv_of_branch hψ hb0 hb1 ht0.le ht1
  refine ⟨hbr.1.1, lt_of_le_of_ne hbr.1.2 fun h0 ↦ ht0.ne ?_⟩
  have heq := hbr.2; rwa [h0, silversteinRealT_zero] at heq

/-- General negative-`t` right-inverse theorem: for `0 ≤ ψ`, `0 < bSq`, `t < 0`, nonzero
denominator, and `silversteinShiftMPXi bSq (silversteinShiftMPInv ψ bSq t) < 0`, one has
`s ∉ silversteinRealSingularitySet ν` and `T(s) = t`. -/
theorem silversteinShiftMPInv_right_inv_of_neg {ψ bSq t : ℝ} (hψ : 0 ≤ ψ) (hb0 : 0 < bSq)
    (ht : t < 0) (hden : 1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2 ≠ 0)
    (hxi : silversteinShiftMPXi bSq (silversteinShiftMPInv ψ bSq t) < 0) :
    silversteinShiftMPInv ψ bSq t ∉
        silversteinRealSingularitySet (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) ∧
      silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq)
        (silversteinShiftMPInv ψ bSq t) = t := by
  set s := silversteinShiftMPInv ψ bSq t
  set ξ := silversteinShiftMPXi bSq s
  have h1t : 0 < 1 - ψ * bSq * t := by nlinarith [mul_nonneg hψ hb0.le]
  have hs0 : s ≠ 0 := by
    dsimp only [s]; rw [silversteinShiftMPInv_apply]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero ht.ne h1t.ne')) hden
  have hxi_not : ξ ∉ (marchenkoPasturMeasure ψ).support := fun hmem ↦
    not_le.mpr hxi (support_marchenkoPasturMeasure_subset ψ hmem).1
  have hsing := (notMem_singularitySet_shiftedMP_iff hψ hb0.ne').mpr ⟨hs0, hxi_not⟩
  refine ⟨hsing, ?_⟩
  have hs_pole : ∀ x ∈ (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq).support, 1 + x * s ≠ 0 :=
    fun x hx h0 ↦ hsing (mem_silversteinRealSingularitySet.mpr (Or.inr ⟨x, hx, h0⟩))
  rw [silversteinRealT_shiftedMP_eq_resolventTransform hψ hb0.ne' hs0 hs_pole]
  set μ := marchenkoPasturMeasure ψ
  have := (isCompactNonnegProbMeasure_marchenkoPasturMeasure hψ).isProbabilityMeasure
  set m₁ := (resolventTransform μ (ξ : ℂ)).re
  have hm₁_int : m₁ = ∫ x : ℝ, (x - ξ)⁻¹ ∂μ := by
    dsimp only [m₁]; rw [resolventTransform_eq_ofReal_integral, ofReal_re]
  have hm₁_pos : 0 < m₁ := by
    have hMξ : 0 < marchenkoPasturUpperEdge ψ - ξ := by linarith [marchenkoPasturUpperEdge_pos ψ]
    have hle : (marchenkoPasturUpperEdge ψ - ξ)⁻¹ ≤ m₁ := by
      rw [hm₁_int]
      simpa [probReal_univ] using integral_mono_ae
        (integrable_const (marchenkoPasturUpperEdge ψ - ξ)⁻¹)
        (integrable_sub_inv_of_notMem_support hxi_not)
        ((ae_mem_Icc_marchenkoPasturMeasure ψ).mono fun x hx ↦
          inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2]))
    exact (inv_pos.mpr hMξ).trans_le hle
  have hquad1 := marchenkoPastur_resolvent_quad_real hψ hxi_not
  change ψ * ξ * (m₁ * m₁) + (ξ + ψ - 1) * m₁ + 1 = 0 at hquad1
  set m₂ := -bSq * t
  have hm₂_pos : 0 < m₂ := by dsimp only [m₂]; nlinarith
  set D := 1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2
  have hs_eq : s = -(t * (1 - ψ * bSq * t)) / D := silversteinShiftMPInv_apply _ _ _
  have hden' : D ≠ 0 := hden
  have hξ_t : ξ = (1 - (ψ - 1) * bSq * t) / (bSq * t * (1 - ψ * bSq * t)) := by
    dsimp only [ξ]; rw [silversteinShiftMPXi_apply, hs_eq]
    have h1 : bSq * (-(t * (1 - ψ * bSq * t)) / D) ≠ 0 := by
      rw [← hs_eq]; exact mul_ne_zero hb0.ne' hs0
    have h2 : bSq * t * (1 - ψ * bSq * t) ≠ 0 := mul_ne_zero (mul_ne_zero hb0.ne' ht.ne) h1t.ne'
    rw [div_eq_div_iff h1 h2]; field_simp [hden']; dsimp only [D]; ring
  have hquad2 : ψ * ξ * (m₂ * m₂) + (ξ + ψ - 1) * m₂ + 1 = 0 := by
    rw [hξ_t]; dsimp only [m₂]; field_simp [hb0.ne', ht.ne, h1t.ne']; ring
  have hm_eq : m₁ = m₂ := by
    rcases hψ.eq_or_lt with rfl | hψ_pos
    · exact mul_left_cancel₀ (by linarith : ξ - 1 ≠ 0) (by linear_combination hquad1 - hquad2)
    · by_contra hne
      have hfac : (m₁ - m₂) * (ψ * ξ * (m₁ + m₂) + (ξ + ψ - 1)) = 0 := by
        linear_combination hquad1 - hquad2
      have hlin : ψ * ξ * (m₁ + m₂) + (ξ + ψ - 1) = 0 :=
        (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
      have hprod : ψ * ξ * m₁ * m₂ = 1 := by linear_combination m₁ * hlin - hquad1
      have hpos_p : 0 < ψ * m₁ * m₂ := mul_pos (mul_pos hψ_pos hm₁_pos) hm₂_pos
      linarith [show ψ * ξ * m₁ * m₂ < 0 by nlinarith]
  change -(1 / bSq) * m₁ = t; rw [hm_eq]; dsimp only [m₂]; field_simp [hb0.ne']

/-- Negative-`t` right-inverse branch when `0 ≤ ψ`, `0 < bSq ≤ 1`, and the denominator is
strictly positive: `s > 0`, `ξ < 0`, and `T(s) = t`. -/
theorem silversteinShiftMPInv_right_inv_of_neg_of_den_pos {ψ bSq t : ℝ} (hψ : 0 ≤ ψ)
    (hb0 : 0 < bSq) (hb1 : bSq ≤ 1) (ht : t < 0)
    (hden : 0 < 1 + (1 - ψ * bSq) * t - ψ * bSq * (1 - bSq) * t ^ 2) :
    0 < silversteinShiftMPInv ψ bSq t ∧
      silversteinShiftMPXi bSq (silversteinShiftMPInv ψ bSq t) < 0 ∧
      silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq)
        (silversteinShiftMPInv ψ bSq t) = t := by
  have h1t : 0 < 1 - ψ * bSq * t := by nlinarith [mul_nonneg hψ hb0.le]
  have hs_pos : 0 < silversteinShiftMPInv ψ bSq t := by
    rw [silversteinShiftMPInv_apply]
    exact div_pos (neg_pos.mpr (mul_neg_of_neg_of_pos ht h1t)) hden
  have hxi_neg : silversteinShiftMPXi bSq (silversteinShiftMPInv ψ bSq t) < 0 := by
    rw [silversteinShiftMPXi_apply]
    have hnum : 0 < 1 + (1 - bSq) * silversteinShiftMPInv ψ bSq t := by
      nlinarith [sub_nonneg.mpr hb1]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (mul_pos hb0 hs_pos)
  exact ⟨hs_pos, hxi_neg, (silversteinShiftMPInv_right_inv_of_neg hψ hb0 ht hden.ne' hxi_neg).2⟩

/-- Negative-`t` right-inverse branch for `1 ≤ ψ` and `bSq = 1`, holding for all `t < 0`. -/
theorem silversteinShiftMPInv_right_inv_of_neg_of_one_le {ψ t : ℝ} (hψ : 1 ≤ ψ) (ht : t < 0) :
    0 < silversteinShiftMPInv ψ 1 t ∧
      silversteinRealT (shiftedMarchenkoPasturMeasure ψ 0 1) (silversteinShiftMPInv ψ 1 t) = t := by
  have hden : 0 < 1 + (1 - ψ * 1) * t - ψ * 1 * (1 - 1) * t ^ 2 := by nlinarith
  have hres := silversteinShiftMPInv_right_inv_of_neg_of_den_pos (zero_le_one.trans hψ)
    zero_lt_one le_rfl ht hden
  rw [sub_self] at hres
  exact ⟨hres.1, hres.2.2⟩

private theorem marchenkoPasturStieltjes_one_nine_div_two :
    marchenkoPasturStieltjes 1 (9 / 2) = -(1 / 3) := by
  rw [marchenkoPasturStieltjes_of_ne_zero one_ne_zero, marchenkoPasturLowerEdge_def,
    marchenkoPasturUpperEdge_def, Real.sqrt_one]
  rw [show (9 / 2 - (1 - 1 : ℝ) ^ 2) * (9 / 2 - (1 + 1 : ℝ) ^ 2) = (3 / 2 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Case-1 discrepancy counterexample**: at `ψ = 1`, `bSq = 1`, `t = 2 / 3`,
`silversteinShiftMPInv 1 1 (2 / 3)` has denominator `1 ≠ 0` and evaluates to the pole-free
negative point `-2 / 9`, yet `silversteinRealT (shiftedMarchenkoPasturMeasure 1 0 1) (-2 / 9) =
1 / 3 ≠ 2 / 3`. -/
theorem silversteinShiftMPInv_right_inv_counterexample :
    let s := silversteinShiftMPInv 1 1 (2 / 3)
    (1 + (1 - 1 * 1) * (2 / 3 : ℝ) - 1 * 1 * (1 - 1) * (2 / 3) ^ 2 = 1) ∧
      s = -(2 / 9) ∧
      s ∉ silversteinRealSingularitySet (shiftedMarchenkoPasturMeasure 1 0 1) ∧
      s < 0 ∧
      silversteinRealT (shiftedMarchenkoPasturMeasure 1 0 1) s = 1 / 3 ∧
      silversteinRealT (shiftedMarchenkoPasturMeasure 1 0 1) s ≠ 2 / 3 := by
  have hs_val : silversteinShiftMPInv 1 1 (2 / 3) = -(2 / 9) := by
    rw [silversteinShiftMPInv_apply]; norm_num
  have hxi_val : silversteinShiftMPXi 1 (-(2 / 9)) = 9 / 2 := by
    rw [silversteinShiftMPXi_apply]; norm_num
  have hxi_gt : marchenkoPasturUpperEdge 1 < silversteinShiftMPXi 1 (-(2 / 9)) := by
    rw [hxi_val, marchenkoPasturUpperEdge_def]; norm_num
  have hT_val : silversteinRealT (shiftedMarchenkoPasturMeasure 1 0 1) (-(2 / 9)) = 1 / 3 := by
    have h := silversteinRealT_shiftedMP_eq_marchenkoPasturStieltjes (ψ := 1) (bSq := 1)
      (s := -(2 / 9)) zero_le_one one_ne_zero (by norm_num) hxi_gt
    rw [sub_self] at h; rw [h, hxi_val, marchenkoPasturStieltjes_one_nine_div_two]; norm_num
  have hsing : (-(2 / 9) : ℝ) ∉
      silversteinRealSingularitySet (shiftedMarchenkoPasturMeasure 1 0 1) := by
    have hnot : (9 / 2 : ℝ) ∉ (marchenkoPasturMeasure 1).support := fun hm ↦ by
      have := (support_marchenkoPasturMeasure_subset 1 hm).2
      rw [marchenkoPasturUpperEdge_def] at this; norm_num at this
    simpa only [sub_self] using (notMem_singularitySet_shiftedMP_iff zero_le_one one_ne_zero).mpr
      ⟨by norm_num, by rwa [hxi_val]⟩
  refine ⟨by norm_num, hs_val, ?_, ?_, ?_, ?_⟩ <;> rw [hs_val]
  · exact hsing
  · norm_num
  · exact hT_val
  · rw [hT_val]; norm_num

/-- **Subcritical derivative-positivity counterexample**: at `bSq = 2 / 5`, `ψ = 1`,
`φ = 1 / 1000`, `τ = 3 / 5 < 4 / 5 = τ_crit`, `s_un := silversteinShiftMPInv 1 (2 / 5) (3 / 5)⁻¹
= -5 / 12` lies in `Ioo (-λ_+^ν⁻¹) 0` with `0 < silversteinRealZDeriv (1 / 1000) ν_ex s_un`,
yet `silversteinRealT ν_ex s_un = 5 / 6 ≠ 5 / 3 = τ⁻¹`. -/
theorem silversteinShiftMP_subcritical_deriv_pos_counterexample :
    let bSq : ℝ := 2 / 5
    let ψ : ℝ := 1
    let φ : ℝ := 1 / 1000
    let τ : ℝ := 3 / 5
    let ν_ex := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
    let s_un := silversteinShiftMPInv ψ bSq τ⁻¹
    τ < bSq * Real.sqrt ψ * (1 + Real.sqrt ψ) ∧
      s_un = -(5 / 12) ∧
      s_un ∈ Ioo (-(1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹) 0 ∧
      0 < silversteinRealZDeriv φ ν_ex s_un ∧
      silversteinRealT ν_ex s_un = 5 / 6 ∧
      silversteinRealT ν_ex s_un ≠ τ⁻¹ := by
  have hs_val : silversteinShiftMPInv 1 (2 / 5) (3 / 5 : ℝ)⁻¹ = -(5 / 12) := by
    rw [silversteinShiftMPInv_apply]; norm_num
  have hup : marchenkoPasturUpperEdge 1 = 4 := by rw [marchenkoPasturUpperEdge_def]; norm_num
  have hν_cnp := isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure
    (ψ := 1) (shift := 1 - 2 / 5) (scale := 2 / 5) zero_le_one (by norm_num) (by norm_num)
  have hν_edge :
      upperSupportEdge (shiftedMarchenkoPasturMeasure 1 (1 - 2 / 5) (2 / 5)) = 11 / 5 := by
    rw [upperSupportEdge_shiftedMarchenkoPasturMeasure zero_le_one _ (by norm_num), hup]; norm_num
  have hxi_val : silversteinShiftMPXi (2 / 5) (-(5 / 12)) = 9 / 2 := by
    rw [silversteinShiftMPXi_apply]; norm_num
  have hxi_gt : marchenkoPasturUpperEdge 1 < silversteinShiftMPXi (2 / 5) (-(5 / 12)) := by
    rw [hxi_val, hup]; norm_num
  have hT_val : silversteinRealT (shiftedMarchenkoPasturMeasure 1 (1 - 2 / 5) (2 / 5))
      (-(5 / 12)) = 5 / 6 := by
    have h := silversteinRealT_shiftedMP_eq_marchenkoPasturStieltjes (ψ := 1) (bSq := 2 / 5)
      (s := -(5 / 12)) zero_le_one (by norm_num) (by norm_num) hxi_gt
    rw [h, hxi_val, marchenkoPasturStieltjes_one_nine_div_two]; norm_num
  have hderiv_pos : 0 < silversteinRealZDeriv (1 / 1000)
      (shiftedMarchenkoPasturMeasure 1 (1 - 2 / 5) (2 / 5)) (-(5 / 12)) := by
    have := hν_cnp.isProbabilityMeasure
    set ν_ex := shiftedMarchenkoPasturMeasure 1 (1 - 2 / 5) (2 / 5)
    have hle_bd : ∀ t ∈ Icc 0 (upperSupportEdge ν_ex),
        (t / (1 + t * (-(5 / 12)))) ^ 2 ≤ (132 / 5 : ℝ) ^ 2 := fun t ht ↦ by
      rw [hν_edge] at ht
      have hdiv : t / (1 + t * (-(5 / 12))) ≤ 132 / 5 := by
        rw [div_le_iff₀ (by linarith [ht.2])]; linarith [ht.2]
      exact pow_le_pow_left₀ (div_nonneg ht.1 (by linarith [ht.2])) hdiv 2
    have hint_sq : Integrable (fun t : ℝ ↦ (t / (1 + t * (-(5 / 12)))) ^ 2) ν_ex := by
      refine hν_cnp.integrable_of_continuousOn
        (ContinuousOn.pow (continuousOn_id.div (continuousOn_const.add
          (continuousOn_id.mul continuousOn_const)) fun t ht ↦ ?_) 2)
      change 1 + t * -(5 / 12) ≠ 0; rw [hν_edge] at ht; linarith [ht.2]
    have hint_le : ∫ t : ℝ, (t / (1 + t * (-(5 / 12)))) ^ 2 ∂ν_ex ≤ (132 / 5 : ℝ) ^ 2 := by
      simpa [probReal_univ] using integral_mono_ae hint_sq (integrable_const ((132 / 5 : ℝ) ^ 2))
        (hν_cnp.ae_mem_Icc_upperSupportEdge.mono hle_bd)
    rw [silversteinRealZDeriv_apply]; nlinarith
  refine ⟨by norm_num, hs_val, ?_, ?_, ?_, ?_⟩
  · rw [hs_val, hup]; norm_num
  · rw [hs_val]; exact hderiv_pos
  · rw [hs_val]; exact hT_val
  · rw [hs_val, hT_val]; norm_num

end ShiftedMPInverseAndBranches

section UninformativeBranch

/-- General uninformative-branch identity: for `IsCompactNonnegProbMeasure ν` and
`lam ∉ ν.support ∪ {0}`, `silversteinRealT ν (-lam⁻¹) = -(resolventTransform ν lam).re`. -/
theorem silversteinRealT_neg_inv_eq_neg_resolventTransform {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {lam : ℝ} (hlam0 : lam ≠ 0) (hlam : lam ∉ ν.support) :
    silversteinRealT ν (-lam⁻¹) = -(resolventTransform ν (lam : ℂ)).re := by
  have := hν.isProbabilityMeasure
  have hs_pole : ∀ t ∈ ν.support, 1 + t * (-lam⁻¹) ≠ 0 := fun t ht h0 ↦
    hlam ((show lam = t by
      have := congrArg (· * lam) h0; field_simp [hlam0] at this; linarith) ▸ ht)
  rw [silversteinRealT_eq_neg_mul_integral_inv hν hs_pole, resolventTransform_eq_ofReal_integral,
    ofReal_re, neg_neg, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae
    ((ae_iff.mpr (Measure.measure_compl_support (μ := ν))).mono fun t ht ↦ ?_)
  dsimp only
  have hlt : t - lam ≠ 0 := sub_ne_zero.mpr fun h ↦ hlam (h ▸ ht)
  have hlt' : lam - t ≠ 0 := fun h ↦ hlt (by linarith)
  have h1 : 1 + t * (-lam⁻¹) = (lam - t) / lam := by field_simp [hlam0]; ring
  rw [h1]; field_simp [hlam0, hlt, hlt']; ring

/-- Specialization of `silversteinRealT_neg_inv_eq_neg_resolventTransform` above the upper
support edge `upperSupportEdge ν < lam`. -/
theorem silversteinRealT_neg_inv_eq_neg_resolventTransform_of_gt {ν : Measure ℝ}
    (hν : IsCompactNonnegProbMeasure ν) {lam : ℝ} (hlam : upperSupportEdge ν < lam) :
    silversteinRealT ν (-lam⁻¹) = -(resolventTransform ν (lam : ℂ)).re :=
  silversteinRealT_neg_inv_eq_neg_resolventTransform hν
    (hν.upperSupportEdge_nonneg.trans_lt hlam).ne'
    fun hm ↦ not_le.mpr hlam (hν.support_subset_Icc_upperSupportEdge hm).2

/-- Closed-form population outlier `Λ_τ = (1 - bSq) + τ + bSq * τ / (τ - bSq * ψ)` for the
shifted Marchenko–Pastur law. -/
noncomputable def shiftedMPLambdaTau (ψ bSq τ : ℝ) : ℝ :=
  (1 - bSq) + τ + bSq * τ / (τ - bSq * ψ)

/-- Unapplied definitional formula for `shiftedMPLambdaTau`. -/
theorem shiftedMPLambdaTau_def (ψ bSq : ℝ) :
    shiftedMPLambdaTau ψ bSq = fun τ : ℝ ↦ (1 - bSq) + τ + bSq * τ / (τ - bSq * ψ) :=
  (rfl)

/-- Pointwise evaluation formula for `shiftedMPLambdaTau`. -/
@[simp]
theorem shiftedMPLambdaTau_apply (ψ bSq τ : ℝ) :
    shiftedMPLambdaTau ψ bSq τ = (1 - bSq) + τ + bSq * τ / (τ - bSq * ψ) :=
  (rfl)

/-- **Uninformative-branch bijection**: for `0 < ψ` and `0 < bSq ≤ 1`, `silversteinRealT ν` is
strictly decreasing on `I_un = (-1 / λ_+^ν, 0)` and maps `I_un` bijectively onto
`(0, τ_crit⁻¹)` with inverse `silversteinShiftMPInv ψ bSq`. -/
theorem silversteinRealT_bijOn_uninfBranch {ψ bSq : ℝ} (hψ : 0 < ψ) (hb0 : 0 < bSq)
    (hb1 : bSq ≤ 1) :
    let ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
    let lamPlus := 1 - bSq + bSq * marchenkoPasturUpperEdge ψ
    let tauCrit := bSq * Real.sqrt ψ * (1 + Real.sqrt ψ)
    StrictAntiOn (silversteinRealT ν) (Ioo (-lamPlus⁻¹) 0) ∧
      silversteinRealT ν '' Ioo (-lamPlus⁻¹) 0 = Ioo 0 tauCrit⁻¹ ∧
      BijOn (silversteinRealT ν) (Ioo (-lamPlus⁻¹) 0) (Ioo 0 tauCrit⁻¹) ∧
      InvOn (silversteinShiftMPInv ψ bSq) (silversteinRealT ν)
        (Ioo (-lamPlus⁻¹) 0) (Ioo 0 tauCrit⁻¹) := by
  set ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
  set lamPlus := 1 - bSq + bSq * marchenkoPasturUpperEdge ψ
  set tauCrit := bSq * Real.sqrt ψ * (1 + Real.sqrt ψ)
  have hν := isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure
    hψ.le (sub_nonneg.mpr hb1) hb0.le
  have hup : upperSupportEdge ν = lamPlus :=
    upperSupportEdge_shiftedMarchenkoPasturMeasure hψ.le (1 - bSq) hb0.le
  have hlam_pos : 0 < lamPlus := by nlinarith [one_le_marchenkoPasturUpperEdge ψ]
  have hpole : ∀ s ∈ Ioo (-lamPlus⁻¹) 0, ∀ t ∈ ν.support, 1 + t * s ≠ 0 := fun s hs t ht ↦ by
    have ht_Icc := hν.support_subset_Icc_upperSupportEdge ht
    rw [hup] at ht_Icc
    have hneg : -(t * s) < 1 := calc
      -(t * s) = t * (-s) := by ring
      _ ≤ lamPlus * (-s) := mul_le_mul_of_nonneg_right ht_Icc.2 (by linarith [hs.2])
      _ < lamPlus * lamPlus⁻¹ := mul_lt_mul_of_pos_left (by linarith [hs.1]) hlam_pos
      _ = 1 := mul_inv_cancel₀ hlam_pos.ne'
    linarith
  have hanti : StrictAntiOn (silversteinRealT ν) (Ioo (-lamPlus⁻¹) 0) :=
    silversteinRealT_strictAntiOn hν (convex_Ioo _ _) hpole
  have him : silversteinRealT ν '' Ioo (-lamPlus⁻¹) 0 = Ioo 0 tauCrit⁻¹ := by
    ext t; constructor
    · rintro ⟨s, hs, rfl⟩
      have hξ : marchenkoPasturUpperEdge ψ < silversteinShiftMPXi bSq s := by
        rw [silversteinShiftMPXi_apply]
        have hbs : 0 < bSq * (-s) := mul_pos hb0 (neg_pos.mpr hs.2)
        have h1 : 0 < 1 + lamPlus * s := by
          have := (lt_div_iff₀ hlam_pos).mp (by rw [one_div]; linarith [hs.1] : -s < 1 / lamPlus)
          linarith
        rw [show -(1 + (1 - bSq) * s) / (bSq * s) = (1 + (1 - bSq) * s) / (bSq * (-s)) by
          field_simp [hb0.ne', hs.2.ne], lt_div_iff₀ hbs]
        dsimp only [lamPlus] at h1; linarith
      rw [silversteinRealT_shiftedMP_eq_marchenkoPasturStieltjes hψ.le hb0.ne' hs.2.ne hξ]
      set ξ := silversteinShiftMPXi bSq s
      have hm_neg : marchenkoPasturStieltjes ψ ξ < 0 := marchenkoPasturStieltjes_neg hψ.le hξ
      have hpos : 0 < -(1 / bSq) * marchenkoPasturStieltjes ψ ξ :=
        mul_pos_of_neg_of_neg (neg_neg_of_pos (one_div_pos.mpr hb0)) hm_neg
      have hψ_lt := strictAntiOn_Ici_marchenkoPasturMasterFun hψ le_rfl hξ.le hξ
      rw [marchenkoPasturMasterFun_upperEdge hψ, marchenkoPasturMasterFun_def] at hψ_lt
      have hm_bound : -marchenkoPasturStieltjes ψ ξ < (Real.sqrt ψ * (1 + Real.sqrt ψ))⁻¹ := by
        have h2 : ξ * (-marchenkoPasturStieltjes ψ ξ) < 1 + (Real.sqrt ψ)⁻¹ := by linarith
        have h3 : (1 + Real.sqrt ψ) ^ 2 * (-marchenkoPasturStieltjes ψ ξ) <
            ξ * (-marchenkoPasturStieltjes ψ ξ) := by
          rw [← marchenkoPasturUpperEdge_def ψ]
          exact mul_lt_mul_of_pos_right hξ (neg_pos.mpr hm_neg)
        have hsqψ := Real.sqrt_pos.mpr hψ
        have h1p : 0 < 1 + Real.sqrt ψ := by positivity
        have hmul := mul_lt_mul_of_pos_right (h3.trans h2) (div_pos hsqψ h1p)
        have hlhs : ((1 + Real.sqrt ψ) ^ 2 * -marchenkoPasturStieltjes ψ ξ) *
            (Real.sqrt ψ / (1 + Real.sqrt ψ)) =
            -marchenkoPasturStieltjes ψ ξ * (Real.sqrt ψ * (1 + Real.sqrt ψ)) := by
          field_simp [h1p.ne']
        have hrhs : (1 + (Real.sqrt ψ)⁻¹) * (Real.sqrt ψ / (1 + Real.sqrt ψ)) = 1 := by
          field_simp [hsqψ.ne', h1p.ne']; ring
        rw [hlhs, hrhs] at hmul
        rwa [inv_eq_one_div, lt_div_iff₀ (mul_pos hsqψ h1p)]
      refine ⟨hpos, ?_⟩
      calc -(1 / bSq) * marchenkoPasturStieltjes ψ ξ = bSq⁻¹ * (-marchenkoPasturStieltjes ψ ξ) := by
            ring
        _ < bSq⁻¹ * (Real.sqrt ψ * (1 + Real.sqrt ψ))⁻¹ :=
            mul_lt_mul_of_pos_left hm_bound (inv_pos.mpr hb0)
        _ = tauCrit⁻¹ := by dsimp only [tauCrit]; rw [← mul_inv]; ring_nf
    · intro ht
      exact ⟨silversteinShiftMPInv ψ bSq t,
        silversteinShiftMPInv_mem_Ioo_of_pos hψ hb0 hb1 ht.1 ht.2,
        (silversteinShiftMPInv_right_inv_of_branch hψ hb0 hb1 ht.1.le ht.2).2⟩
  exact ⟨hanti, him, him ▸ hanti.injOn.bijOn_image,
    ⟨fun s hs ↦ silversteinShiftMPInv_left_inv_of_mem_Ioo hψ.le hb0.le hb1 hs,
     fun t ht ↦ (silversteinShiftMPInv_right_inv_of_branch hψ hb0 hb1 ht.1.le ht.2).2⟩⟩

private theorem silversteinShiftMPInv_eq_neg_inv_shiftedMPLambdaTau {ψ bSq τ : ℝ} (hψ : 0 < ψ)
    (hb0 : 0 < bSq) (hb1 : bSq ≤ 1) (hτ : bSq * Real.sqrt ψ * (1 + Real.sqrt ψ) < τ) :
    silversteinShiftMPInv ψ bSq τ⁻¹ = -(shiftedMPLambdaTau ψ bSq τ)⁻¹ := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have htb : 0 < τ - bSq * ψ := by
    have hψ_lt : ψ < Real.sqrt ψ * (1 + Real.sqrt ψ) := by
      have := Real.sq_sqrt hψ.le; nlinarith [Real.sqrt_pos.mpr hψ]
    linarith [mul_lt_mul_of_pos_left hψ_lt hb0]
  rw [silversteinShiftMPInv_apply, shiftedMPLambdaTau_apply]
  have hden_s : 1 + (1 - ψ * bSq) * τ⁻¹ - ψ * bSq * (1 - bSq) * (τ⁻¹) ^ 2 =
      ((τ - bSq * ψ) * (1 - bSq + τ) + bSq * τ) / τ ^ 2 := by
    field_simp [hτ_pos.ne']; ring
  have hden_l : (1 - bSq) + τ + bSq * τ / (τ - bSq * ψ) =
      ((τ - bSq * ψ) * (1 - bSq + τ) + bSq * τ) / (τ - bSq * ψ) := by
    field_simp [htb.ne']
  have hnum_l : (τ - bSq * ψ) * (1 - bSq + τ) + bSq * τ ≠ 0 := by
    have h1 : 0 < 1 - bSq + τ := by linarith [sub_nonneg.mpr hb1]
    positivity
  rw [hden_s, hden_l]; field_simp [hτ_pos.ne', htb.ne', hnum_l]

/-- **Population secular equation and closed form for `Λ_τ`**: for `0 < ψ`, `0 < bSq ≤ 1`, and
`τ > τ_crit`, `Λ_τ := shiftedMPLambdaTau ψ bSq τ` exceeds `λ_+^ν` and is the unique solution of
`1 + τ * (resolventTransform ν Λ).re = 0` on `(λ_+^ν, ∞)`. -/
theorem silversteinShiftMP_lambdaTau_secular {ψ bSq τ : ℝ} (hψ : 0 < ψ) (hb0 : 0 < bSq)
    (hb1 : bSq ≤ 1) (hτ : bSq * Real.sqrt ψ * (1 + Real.sqrt ψ) < τ) :
    let ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
    let lamPlus := 1 - bSq + bSq * marchenkoPasturUpperEdge ψ
    let lamTau := shiftedMPLambdaTau ψ bSq τ
    lamPlus < lamTau ∧
      1 + τ * (resolventTransform ν (lamTau : ℂ)).re = 0 ∧
      ∀ lam : ℝ, lamPlus < lam → 1 + τ * (resolventTransform ν (lam : ℂ)).re = 0 →
        lam = lamTau := by
  set ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
  set lamPlus := 1 - bSq + bSq * marchenkoPasturUpperEdge ψ
  set tauCrit := bSq * Real.sqrt ψ * (1 + Real.sqrt ψ)
  set lamTau := shiftedMPLambdaTau ψ bSq τ
  have hν := isCompactNonnegProbMeasure_shiftedMarchenkoPasturMeasure
    hψ.le (sub_nonneg.mpr hb1) hb0.le
  have hup : upperSupportEdge ν = lamPlus :=
    upperSupportEdge_shiftedMarchenkoPasturMeasure hψ.le (1 - bSq) hb0.le
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have ht_lt : τ⁻¹ < tauCrit⁻¹ := (inv_lt_inv₀ hτ_pos (by positivity)).mpr hτ
  set sUn := silversteinShiftMPInv ψ bSq τ⁻¹
  have hsUn_mem := silversteinShiftMPInv_mem_Ioo_of_pos hψ hb0 hb1 (inv_pos.mpr hτ_pos) ht_lt
  have hsUn_eq_neg := silversteinShiftMPInv_eq_neg_inv_shiftedMPLambdaTau hψ hb0 hb1 hτ
  have hlamTau_pos : 0 < lamTau := by
    have := hsUn_mem.2; rwa [hsUn_eq_neg, neg_lt_zero, inv_pos] at this
  have hlam_pos : 0 < lamPlus := by nlinarith [one_le_marchenkoPasturUpperEdge ψ]
  have hlamTau_gt : lamPlus < lamTau := by
    have h1 := hsUn_mem.1; rw [hsUn_eq_neg, neg_lt_neg_iff] at h1
    exact (inv_lt_inv₀ hlamTau_pos hlam_pos).mp h1
  have hT_sUn : silversteinRealT ν sUn = τ⁻¹ :=
    (silversteinShiftMPInv_right_inv_of_branch hψ hb0 hb1 (inv_pos.mpr hτ_pos).le ht_lt).2
  have hsec : 1 + τ * (resolventTransform ν (lamTau : ℂ)).re = 0 := by
    have hneg := silversteinRealT_neg_inv_eq_neg_resolventTransform_of_gt hν (hup ▸ hlamTau_gt)
    rw [← hsUn_eq_neg, hT_sUn] at hneg
    rw [show (resolventTransform ν (lamTau : ℂ)).re = -τ⁻¹ by linarith]; field_simp [hτ_pos.ne']
    ring
  refine ⟨hlamTau_gt, hsec, fun lam hlam hlam_sec ↦ ?_⟩
  have hlam_pos' : 0 < lam := hlam_pos.trans hlam
  have hs_lam : -lam⁻¹ ∈ Ioo (-lamPlus⁻¹) 0 := ⟨neg_lt_neg ((inv_lt_inv₀ hlam_pos' hlam_pos).mpr
    hlam), neg_lt_zero.mpr (inv_pos.mpr hlam_pos')⟩
  have hT_lam : silversteinRealT ν (-lam⁻¹) = τ⁻¹ := by
    rw [silversteinRealT_neg_inv_eq_neg_resolventTransform_of_gt hν (hup ▸ hlam)]
    have : τ * (resolventTransform ν (lam : ℂ)).re = -1 := by linarith
    have hres : (resolventTransform ν (lam : ℂ)).re = -τ⁻¹ := by field_simp [hτ_pos.ne']; linarith
    linarith
  have hs_eq := (silversteinRealT_bijOn_uninfBranch hψ hb0 hb1).1.injOn hs_lam hsUn_mem
    (hT_lam.trans hT_sUn.symm)
  rw [hsUn_eq_neg] at hs_eq; exact inv_injective (neg_inj.mp hs_eq)

/-- **Uninformative-branch identification `s_un = -Λ_τ⁻¹`**: for `0 < ψ`, `0 < bSq ≤ 1`, and
`τ > τ_crit`, `s_un := silversteinShiftMPInv ψ bSq τ⁻¹` is the unique point in
`I_un = (-1 / λ_+^ν, 0)` satisfying `silversteinRealT ν s_un = τ⁻¹`, and equals
`-(shiftedMPLambdaTau ψ bSq τ)⁻¹`. -/
theorem silversteinShiftMP_uninfBranch_eq_neg_inv_lambdaTau {ψ bSq τ : ℝ} (hψ : 0 < ψ)
    (hb0 : 0 < bSq) (hb1 : bSq ≤ 1) (hτ : bSq * Real.sqrt ψ * (1 + Real.sqrt ψ) < τ) :
    let ν := shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq
    let lamPlus := 1 - bSq + bSq * marchenkoPasturUpperEdge ψ
    let sUn := silversteinShiftMPInv ψ bSq τ⁻¹
    sUn ∈ Ioo (-lamPlus⁻¹) 0 ∧
      silversteinRealT ν sUn = τ⁻¹ ∧
      sUn = -(shiftedMPLambdaTau ψ bSq τ)⁻¹ ∧
      ∀ s ∈ Ioo (-lamPlus⁻¹) 0, silversteinRealT ν s = τ⁻¹ → s = sUn := by
  have hτ_pos : 0 < τ := lt_trans (by positivity) hτ
  have ht_lt : τ⁻¹ < (bSq * Real.sqrt ψ * (1 + Real.sqrt ψ))⁻¹ :=
    (inv_lt_inv₀ hτ_pos (by positivity)).mpr hτ
  have hT_sUn : silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq)
      (silversteinShiftMPInv ψ bSq τ⁻¹) = τ⁻¹ :=
    (silversteinShiftMPInv_right_inv_of_branch hψ hb0 hb1 (inv_pos.mpr hτ_pos).le ht_lt).2
  refine ⟨silversteinShiftMPInv_mem_Ioo_of_pos hψ hb0 hb1 (inv_pos.mpr hτ_pos) ht_lt, hT_sUn,
    silversteinShiftMPInv_eq_neg_inv_shiftedMPLambdaTau hψ hb0 hb1 hτ,
    fun s hs hTs ↦ (silversteinRealT_bijOn_uninfBranch hψ hb0 hb1).1.injOn hs
      (silversteinShiftMPInv_mem_Ioo_of_pos hψ hb0 hb1 (inv_pos.mpr hτ_pos) ht_lt)
      (hTs.trans hT_sUn.symm)⟩

/-- Necessity of `τ > τ_crit` whenever `s ∈ (-1 / λ_+^ν, 0)` solves `T(s) = τ⁻¹` (in particular,
for any `s_un ∈ I_un` with `T(s_un) = τ⁻¹` and `z'(s_un) > 0`). -/
theorem silversteinShiftMP_tau_gt_crit_of_mem_uninfBranch {ψ bSq τ s : ℝ} (hψ : 0 < ψ)
    (hb0 : 0 < bSq) (hb1 : bSq ≤ 1)
    (hs : s ∈ Ioo (-(1 - bSq + bSq * marchenkoPasturUpperEdge ψ)⁻¹) 0)
    (hT : silversteinRealT (shiftedMarchenkoPasturMeasure ψ (1 - bSq) bSq) s = τ⁻¹) :
    bSq * Real.sqrt ψ * (1 + Real.sqrt ψ) < τ := by
  have hbij := silversteinRealT_bijOn_uninfBranch hψ hb0 hb1
  have hmem : τ⁻¹ ∈ Ioo 0 (bSq * Real.sqrt ψ * (1 + Real.sqrt ψ))⁻¹ := by
    rw [← hT, ← hbij.2.1]; exact mem_image_of_mem _ hs
  exact (inv_lt_inv₀ (inv_pos.mp hmem.1) (by positivity)).mp hmem.2

end UninformativeBranch

end ProbabilityTheory
