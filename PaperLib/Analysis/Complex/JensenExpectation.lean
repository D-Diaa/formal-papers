module

public import PaperLib.Analysis.Complex.MeromorphicityRadius
public import PaperLib.Probability.Concentration.BoundedMomentsMGF
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.ContinuousOn
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.ZeroCount

/-!
# Deterministic and Expected Jensen Zero-Count Bounds

This module proves deterministic Jensen upper bounds for `Complex.zeroCount` in terms of
logarithmic circle averages, exponential-multiplier invariance under `Complex.exp ∘ h`, and
annealed expectation bounds for random families of analytic functions on a probability space:

1. **Deterministic Jensen bounds and exponential invariance** (`namespace Complex`):
   `Complex.zeroCount_mul_log_div_le_circleAverage`,
   `Complex.zeroCount_le_circleAverage_sub_div_log`,
   `Complex.zeroCount_cexp_mul`,
   `Complex.circleAverage_log_norm_cexp_mul`.
2. **Expected zero-count bounds** (`namespace MeasureTheory`):
   `MeasureTheory.circleAverage_log_norm_eq_inv_two_pi_mul_integral`,
   `MeasureTheory.integrable_zeroCount_cexp_mul`,
   `MeasureTheory.integrable_zeroCount`,
   `MeasureTheory.integral_zeroCount_le_circleAverage_sub_div_log_cexp_mul`,
   `MeasureTheory.integral_zeroCount_le_circleAverage_sub_div_log`,
   `MeasureTheory.integral_zeroCount_le_circleAverage_log_integral_sq`,
   `MeasureTheory.integral_zeroCount_le_log_integral_sq`.
3. **Concrete Rademacher non-vacuity witness** (`namespace MeasureTheory`):
   `MeasureTheory.rademacher_jensen_expectation_witness` (using the canonical Rademacher
   probability measure `ProbabilityTheory.rademacherBoolMeasure`).

## Main declarations

* `Complex.zeroCount_mul_log_div_le_circleAverage`
* `Complex.zeroCount_le_circleAverage_sub_div_log`
* `Complex.zeroCount_cexp_mul`
* `Complex.circleAverage_log_norm_cexp_mul`
* `MeasureTheory.circleAverage_log_norm_eq_inv_two_pi_mul_integral`
* `MeasureTheory.integrable_zeroCount_cexp_mul`
* `MeasureTheory.integrable_zeroCount`
* `MeasureTheory.integral_zeroCount_le_circleAverage_sub_div_log_cexp_mul`
* `MeasureTheory.integral_zeroCount_le_circleAverage_sub_div_log`
* `MeasureTheory.integral_zeroCount_le_circleAverage_log_integral_sq`
* `MeasureTheory.integral_zeroCount_le_log_integral_sq`
* `MeasureTheory.rademacher_jensen_expectation_witness`
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace Complex

/-! ### 1. Deterministic Jensen bounds and exponential invariance -/

/-- **Deterministic Jensen zero-count bound**: for `f` analytic on `Metric.closedBall 0 R` with
`0 < r < R` and `f 0 ≠ 0`,
`(zeroCount f r : ℝ) * Real.log (R / r) ≤ Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R -
Real.log ‖f 0‖`. -/
theorem zeroCount_mul_log_div_le_circleAverage {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) (hf0 : f 0 ≠ 0) :
    (zeroCount f r : ℝ) * Real.log (R / r) ≤
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R - Real.log ‖f 0‖ := by
  classical
  have hR : 0 < R := hr.trans hrR
  rw [circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount hR hf hf0,
    integral_zeroCount_div_eq_finsum hR hf hf0]
  obtain ⟨S, hS_mem, _⟩ :=
    hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum (Metric.mem_closedBall_self hR.le) hf0
  have hsub_r :
      (∑ᶠ z ∈ Metric.ball (0 : ℂ) r, analyticOrderNatAt f z) =
        ∑ z ∈ S.filter (· ∈ Metric.ball (0 : ℂ) r), analyticOrderNatAt f z := by
    refine finsum_mem_eq_sum_of_subset _ (fun z ⟨hzr, hzf⟩ ↦ ?_) fun z hz ↦ ?_
    · simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨(hS_mem z).mpr ⟨Metric.ball_subset_ball hrR.le hzr,
        apply_eq_zero_of_analyticOrderNatAt_ne_zero hzf⟩, hzr⟩
    · exact (Finset.mem_filter.mp hz).2
  have hsub_R :
      (∑ᶠ u ∈ Metric.ball (0 : ℂ) R, (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖)) =
        ∑ u ∈ S, (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) := by
    refine finsum_mem_eq_sum_of_subset _ (fun u ⟨huR, huf⟩ ↦ ?_) fun u hu ↦ ((hS_mem u).mp hu).1
    simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at huf
    exact (hS_mem u).mpr ⟨huR, apply_eq_zero_of_analyticOrderNatAt_ne_zero huf.1⟩
  rw [zeroCount_def, hsub_r, hsub_R, Nat.cast_sum, Finset.sum_mul]
  have hle_filter :
      ∑ u ∈ S.filter (· ∈ Metric.ball (0 : ℂ) r),
        (analyticOrderNatAt f u : ℝ) * Real.log (R / r) ≤
      ∑ u ∈ S.filter (· ∈ Metric.ball (0 : ℂ) r),
        (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) := by
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have huS : u ∈ S := (Finset.mem_filter.mp hu).1
    have hur : u ∈ Metric.ball (0 : ℂ) r := (Finset.mem_filter.mp hu).2
    have hnorm_pos : 0 < ‖u‖ :=
      norm_pos_iff.mpr fun h0 ↦ hf0 (h0 ▸ ((hS_mem u).mp huS).2)
    have hnorm_lt : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hur
    have hdiv_le : R / r ≤ R / ‖u‖ :=
      div_le_div_of_nonneg_left hR.le hnorm_pos hnorm_lt.le
    have hlog_le : Real.log (R / r) ≤ Real.log (R / ‖u‖) :=
      Real.log_le_log (div_pos hR hr) hdiv_le
    exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
  have hle_S :
      ∑ u ∈ S.filter (· ∈ Metric.ball (0 : ℂ) r),
        (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) ≤
      ∑ u ∈ S, (analyticOrderNatAt f u : ℝ) * Real.log (R / ‖u‖) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ S) fun u hu _ ↦ ?_
    have huR : u ∈ Metric.ball (0 : ℂ) R := ((hS_mem u).mp hu).1
    have hnorm_pos : 0 < ‖u‖ :=
      norm_pos_iff.mpr fun h0 ↦ hf0 (h0 ▸ ((hS_mem u).mp hu).2)
    have hnorm_lt : ‖u‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using huR
    have hdiv_ge : 1 ≤ R / ‖u‖ := (one_le_div hnorm_pos).mpr hnorm_lt.le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hdiv_ge)
  exact hle_filter.trans hle_S

/-- **Divided Jensen zero-count bound**: for `f` analytic on `Metric.closedBall 0 R` with
`0 < r < R` and `f 0 ≠ 0`,
`(zeroCount f r : ℝ) ≤ (Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R - Real.log ‖f 0‖) /
Real.log (R / r)`. -/
theorem zeroCount_le_circleAverage_sub_div_log {f : ℂ → ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) (hf0 : f 0 ≠ 0) :
    (zeroCount f r : ℝ) ≤
      (Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R - Real.log ‖f 0‖) /
        Real.log (R / r) := by
  have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  exact (le_div_iff₀ hlog_pos).mpr (zeroCount_mul_log_div_le_circleAverage hr hrR hf hf0)

/-- **Exponential-multiplier invariance of `zeroCount`**: multiplying `f` by a nonvanishing
exponential factor `Complex.exp ∘ h` analytic on `Metric.ball 0 r` leaves `zeroCount · r`
unchanged. -/
theorem zeroCount_cexp_mul {f h : ℂ → ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hh : AnalyticOnNhd ℂ h (Metric.ball 0 r)) :
    zeroCount (fun z ↦ Complex.exp (h z) * f z) r = zeroCount f r := by
  rw [zeroCount_def, zeroCount_def]
  refine finsum_mem_congr rfl fun z hz ↦ ?_
  have hexp_an : AnalyticAt ℂ (fun w ↦ Complex.exp (h w)) z := (hh z hz).cexp'
  have hexp_ord : analyticOrderAt (fun w ↦ Complex.exp (h w)) z = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (Complex.exp_ne_zero (h z)))
  have hord : analyticOrderAt (fun w ↦ Complex.exp (h w) * f w) z = analyticOrderAt f z := by
    change analyticOrderAt ((fun w ↦ Complex.exp (h w)) * f) z = analyticOrderAt f z
    rw [analyticOrderAt_mul hexp_an (hf z hz), hexp_ord, zero_add]
  simp only [analyticOrderNatAt, hord]

/-- **Harmonic shift identity for Jensen's circle average**: multiplying `f` by `Complex.exp ∘ h`
preserves `Real.circleAverage (fun z ↦ Real.log ‖· z‖) 0 R - Real.log ‖· 0‖`. -/
theorem circleAverage_log_norm_cexp_mul {f h : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R))
    (hh : AnalyticOnNhd ℂ h (Metric.closedBall 0 R)) (hf0 : f 0 ≠ 0) :
    Real.circleAverage (fun z ↦ Real.log ‖Complex.exp (h z) * f z‖) 0 R -
        Real.log ‖Complex.exp (h 0) * f 0‖ =
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R - Real.log ‖f 0‖ := by
  have hg_an : AnalyticOnNhd ℂ (fun z ↦ Complex.exp (h z) * f z) (Metric.closedBall 0 R) :=
    fun z hz ↦ (hh z hz).cexp'.mul (hf z hz)
  have hg0 : Complex.exp (h 0) * f 0 ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hf0
  rw [circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount hR hg_an hg0,
    circleAverage_log_norm_sub_log_zero_eq_integral_zeroCount hR hf hf0]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hR.le] at ht
  have hsub : Metric.ball (0 : ℂ) t ⊆ Metric.closedBall (0 : ℂ) R :=
    (Metric.ball_subset_ball ht.2).trans Metric.ball_subset_closedBall
  rw [zeroCount_cexp_mul (hf.mono hsub) (hh.mono hsub)]

end Complex

namespace MeasureTheory

/-! ### 2. Integrability and expected Jensen zero-count bounds -/

/-- Circle-average identity expressing `Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R` as
`(2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖f (circleMap c R θ)‖`. -/
theorem circleAverage_log_norm_eq_inv_two_pi_mul_integral (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun z ↦ Real.log ‖f z‖) c R =
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖f (circleMap c R θ)‖ := by
  rw [Real.circleAverage_def, smul_eq_mul]

private lemma integrable_circleAverage_sub_log_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : ℝ} {g : Ω → ℂ → ℂ}
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖g ω 0‖) P)
    (hlog_int : Integrable (Function.uncurry fun ω θ ↦ Real.log ‖g ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    Integrable
      (fun ω ↦ Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R - Real.log ‖g ω 0‖) P := by
  have havg_int : Integrable (fun ω ↦ Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R) P := by
    have hprod := Integrable.integral_prod_left hlog_int
    refine (hprod.const_mul (2 * Real.pi)⁻¹).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [Function.uncurry]
    rw [circleAverage_log_norm_eq_inv_two_pi_mul_integral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact havg_int.sub hlog0_int

/-- **Integrability of the zero count (weighted)**: under joint product integrability of
`Real.log ‖Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ)‖` and integrability of
`Real.log ‖Complex.exp (h ω 0) * f ω 0‖`, `ω ↦ (Complex.zeroCount (f ω) r : ℝ)` is integrable. -/
theorem integrable_zeroCount_cexp_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f h : Ω → ℂ → ℂ}
    (hf_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) R))
    (hh_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (h ω) (Metric.closedBall (0 : ℂ) R))
    (hf0 : ∀ᵐ ω ∂P, f ω 0 ≠ 0)
    (hzc_meas : AEMeasurable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P)
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖Complex.exp (h ω 0) * f ω 0‖) P)
    (hlog_int : Integrable
      (Function.uncurry fun ω θ ↦
        Real.log ‖Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    Integrable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P := by
  let g : Ω → ℂ → ℂ := fun ω z ↦ Complex.exp (h ω z) * f ω z
  have hbd_int : Integrable
      (fun ω ↦ (Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R - Real.log ‖g ω 0‖) /
        Real.log (R / r)) P :=
    (integrable_circleAverage_sub_log_zero hlog0_int hlog_int).div_const _
  refine hbd_int.mono' hzc_meas.aestronglyMeasurable ?_
  filter_upwards [hf_an, hh_an, hf0] with ω hfan hhan h0
  have hle :
      (Complex.zeroCount (f ω) r : ℝ) ≤
        (Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R - Real.log ‖g ω 0‖) /
          Real.log (R / r) := by
    have hbd := Complex.zeroCount_le_circleAverage_sub_div_log hr hrR hfan h0
    rwa [← Complex.circleAverage_log_norm_cexp_mul (hr.trans hrR) hfan hhan h0] at hbd
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact hle

/-- **Integrability of the zero count (unweighted)**: specialization of
`MeasureTheory.integrable_zeroCount_cexp_mul` with `h = 0`. -/
theorem integrable_zeroCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : Ω → ℂ → ℂ}
    (hf_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) R))
    (hf0 : ∀ᵐ ω ∂P, f ω 0 ≠ 0)
    (hzc_meas : AEMeasurable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P)
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖f ω 0‖) P)
    (hlog_int : Integrable
      (Function.uncurry fun ω θ ↦ Real.log ‖f ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    Integrable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P := by
  refine integrable_zeroCount_cexp_mul hr hrR hf_an (h := fun _ _ ↦ 0)
    (ae_of_all P fun _ ↦ analyticOnNhd_const) hf0 hzc_meas ?_ ?_
  · simpa using hlog0_int
  · simpa using hlog_int

/-- **Expected Jensen bound in `Real.circleAverage` form (weighted)**:
`∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P ≤ (∫ ω, Real.circleAverage (fun z ↦ Real.log
‖Complex.exp (h ω z) * f ω z‖) 0 R ∂P - ∫ ω, Real.log ‖Complex.exp (h ω 0) * f ω 0‖ ∂P) /
Real.log (R / r)`. -/
theorem integral_zeroCount_le_circleAverage_sub_div_log_cexp_mul
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f h : Ω → ℂ → ℂ}
    (hf_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) R))
    (hh_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (h ω) (Metric.closedBall (0 : ℂ) R))
    (hf0 : ∀ᵐ ω ∂P, f ω 0 ≠ 0)
    (hzc_meas : AEMeasurable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P)
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖Complex.exp (h ω 0) * f ω 0‖) P)
    (hlog_int : Integrable
      (Function.uncurry fun ω θ ↦
        Real.log ‖Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    ∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P ≤
      ((∫ ω, Real.circleAverage (fun z ↦ Real.log ‖Complex.exp (h ω z) * f ω z‖) 0 R ∂P) -
        ∫ ω, Real.log ‖Complex.exp (h ω 0) * f ω 0‖ ∂P) / Real.log (R / r) := by
  let g : Ω → ℂ → ℂ := fun ω z ↦ Complex.exp (h ω z) * f ω z
  have hzc_int := integrable_zeroCount_cexp_mul hr hrR hf_an hh_an hf0 hzc_meas hlog0_int hlog_int
  have havg_int : Integrable (fun ω ↦ Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R) P := by
    have hprod := Integrable.integral_prod_left hlog_int
    refine (hprod.const_mul (2 * Real.pi)⁻¹).congr (ae_of_all P fun ω ↦ ?_)
    dsimp only [Function.uncurry, g]
    rw [circleAverage_log_norm_eq_inv_two_pi_mul_integral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
  have hsub_int : Integrable
      (fun ω ↦ (Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R - Real.log ‖g ω 0‖) /
        Real.log (R / r)) P :=
    (havg_int.sub hlog0_int).div_const _
  have hae : (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) ≤ᵐ[P]
      (fun ω ↦ (Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R - Real.log ‖g ω 0‖) /
        Real.log (R / r)) := by
    filter_upwards [hf_an, hh_an, hf0] with ω hfan hhan h0
    have hbd := Complex.zeroCount_le_circleAverage_sub_div_log hr hrR hfan h0
    rwa [← Complex.circleAverage_log_norm_cexp_mul (hr.trans hrR) hfan hhan h0] at hbd
  calc
    ∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P
        ≤ ∫ ω, (Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R - Real.log ‖g ω 0‖) /
            Real.log (R / r) ∂P := integral_mono_ae hzc_int hsub_int hae
    _ = ((∫ ω, Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R ∂P) -
          ∫ ω, Real.log ‖g ω 0‖ ∂P) / Real.log (R / r) := by
        rw [integral_div, integral_sub havg_int hlog0_int]

/-- **Expected Jensen bound in `Real.circleAverage` form (unweighted)**: specialization of
`MeasureTheory.integral_zeroCount_le_circleAverage_sub_div_log_cexp_mul` with `h = 0`. -/
theorem integral_zeroCount_le_circleAverage_sub_div_log
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : Ω → ℂ → ℂ}
    (hf_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) R))
    (hf0 : ∀ᵐ ω ∂P, f ω 0 ≠ 0)
    (hzc_meas : AEMeasurable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P)
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖f ω 0‖) P)
    (hlog_int : Integrable
      (Function.uncurry fun ω θ ↦ Real.log ‖f ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    ∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P ≤
      ((∫ ω, Real.circleAverage (fun z ↦ Real.log ‖f ω z‖) 0 R ∂P) -
        ∫ ω, Real.log ‖f ω 0‖ ∂P) / Real.log (R / r) := by
  have h := integral_zeroCount_le_circleAverage_sub_div_log_cexp_mul hr hrR hf_an
    (h := fun _ _ ↦ 0) (ae_of_all P fun _ ↦ analyticOnNhd_const) hf0 hzc_meas
    (by simpa using hlog0_int) (by simpa using hlog_int)
  simpa using h

private lemma log_norm_eq_half_log_sq (u : ℂ) :
    Real.log ‖u‖ = (2 : ℝ)⁻¹ * Real.log (‖u‖ ^ 2) := by
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    rw [Real.log_pow, Nat.cast_ofNat]
    ring

private lemma ae_theta_ae_omega_ne_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ℝ} (hR : 0 < R) {g : Ω → ℂ → ℂ}
    (hg_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (g ω) (Metric.closedBall (0 : ℂ) R))
    (hg0 : ∀ᵐ ω ∂P, g ω 0 ≠ 0)
    (hg_meas : AEStronglyMeasurable (Function.uncurry fun ω θ ↦ g ω (circleMap 0 R θ))
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 (2 * Real.pi))),
      ∀ᵐ ω ∂P, g ω (circleMap 0 R θ) ≠ 0 := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let G : Ω × ℝ → ℂ := hg_meas.mk (Function.uncurry fun ω θ ↦ g ω (circleMap 0 R θ))
  have hG_meas : Measurable G := hg_meas.stronglyMeasurable_mk.measurable
  have hG_ae : (Function.uncurry fun ω θ ↦ g ω (circleMap 0 R θ)) =ᵐ[P.prod μ] G :=
    hg_meas.ae_eq_mk
  have h_ae_ωθ : ∀ᵐ ω ∂P, ∀ᵐ θ ∂μ, G (ω, θ) ≠ 0 := by
    have hae_eq : ∀ᵐ ω ∂P, ∀ᵐ θ ∂μ, g ω (circleMap 0 R θ) = G (ω, θ) :=
      Measure.ae_ae_of_ae_prod hG_ae
    filter_upwards [hg_an, hg0, hae_eq] with ω hgan h0 hωeq
    let zeros := {z | z ∈ Metric.closedBall (0 : ℂ) R ∧ g ω z = 0}
    have hfin : zeros.Finite :=
      AnalyticOnNhd.finite_setOf_mem_and_eq_zero_of_isCompact hgan
        (convex_closedBall 0 R).isPreconnected (Metric.mem_closedBall_self hR.le) h0
        (isCompact_closedBall 0 R) subset_rfl
    have hcount_pre : (circleMap 0 R ⁻¹' zeros).Countable :=
      hfin.countable.preimage_circleMap 0 hR.ne'
    have hnull_vol : volume (circleMap 0 R ⁻¹' zeros) = 0 :=
      hcount_pre.measure_zero volume
    have hnull_μ : μ {θ | g ω (circleMap 0 R θ) = 0} = 0 := by
      refine measure_mono_null (fun θ hθ ↦ ?_)
        (le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq hnull_vol))
      refine ⟨?_, hθ⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_circleMap_zero, abs_of_pos hR]
    have hne_μ : ∀ᵐ θ ∂μ, g ω (circleMap 0 R θ) ≠ 0 := ae_iff.mpr (by simpa using hnull_μ)
    filter_upwards [hne_μ, hωeq] with θ hne heq
    rwa [← heq]
  have h_comm : ∀ᵐ θ ∂μ, ∀ᵐ ω ∂P, G (ω, θ) ≠ 0 := by
    have hset : MeasurableSet {x : Ω × ℝ | G (x.1, x.2) ≠ 0} :=
      (hG_meas (measurableSet_singleton 0)).compl
    exact (Measure.ae_ae_comm hset).mp h_ae_ωθ
  have h_swap_ae :
      ∀ᵐ (p : ℝ × Ω) ∂(μ.prod P), g p.2 (circleMap 0 R p.1) = G (p.2, p.1) := by
    have hq :=
      (Measure.measurePreserving_swap (μ := μ) (ν := P)).quasiMeasurePreserving.ae hG_ae
    simpa [Function.comp_def, Prod.swap] using hq
  have h_ae_θω : ∀ᵐ θ ∂μ, ∀ᵐ ω ∂P, g ω (circleMap 0 R θ) = G (ω, θ) :=
    Measure.ae_ae_of_ae_prod h_swap_ae
  filter_upwards [h_comm, h_ae_θω] with θ h1 h2
  filter_upwards [h1, h2] with ω hGne heq
  rwa [heq]

/-- **Annealed (expected) Jensen bound via `log E[|g|^2]` (weighted)**: for an analytic family
`f` and analytic multiplier `h` (`g ω z := Complex.exp (h ω z) * f ω z`) on a probability space
`(Ω, P)` and `0 < r < R`,
`∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P ≤ (4 * Real.pi * Real.log (R / r))⁻¹ * (∫ θ in 0..2π,
Real.log (∫ ω, ‖g ω (circleMap 0 R θ)‖ ^ 2 ∂P)) -
(∫ ω, Real.log ‖g ω 0‖ ∂P) / Real.log (R / r)`. -/
theorem integral_zeroCount_le_circleAverage_log_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f h : Ω → ℂ → ℂ}
    (hf_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) R))
    (hh_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (h ω) (Metric.closedBall (0 : ℂ) R))
    (hf0 : ∀ᵐ ω ∂P, f ω 0 ≠ 0)
    (hg_meas : AEStronglyMeasurable
      (Function.uncurry fun ω θ ↦
        Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ))
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hzc_meas : AEMeasurable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P)
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖Complex.exp (h ω 0) * f ω 0‖) P)
    (hlog_int : Integrable
      (Function.uncurry fun ω θ ↦
        Real.log ‖Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hsq_int : Integrable
      (Function.uncurry fun ω θ ↦
        ‖Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ)‖ ^ 2)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    ∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P ≤
      (4 * Real.pi * Real.log (R / r))⁻¹ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log (∫ ω,
              ‖Complex.exp (h ω (circleMap 0 R θ)) * f ω (circleMap 0 R θ)‖ ^ 2 ∂P)) -
        (∫ ω, Real.log ‖Complex.exp (h ω 0) * f ω 0‖ ∂P) / Real.log (R / r) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let g : Ω → ℂ → ℂ := fun ω z ↦ Complex.exp (h ω z) * f ω z
  have hR : 0 < R := hr.trans hrR
  have hlogRr_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hg_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (g ω) (Metric.closedBall (0 : ℂ) R) := by
    filter_upwards [hf_an, hh_an] with ω hfan hhan
    exact fun z hz ↦ (hhan z hz).cexp'.mul (hfan z hz)
  have hg0 : ∀ᵐ ω ∂P, g ω 0 ≠ 0 := by
    filter_upwards [hf0] with ω h0
    exact mul_ne_zero (Complex.exp_ne_zero _) h0
  have hbase :=
    integral_zeroCount_le_circleAverage_sub_div_log_cexp_mul hr hrR hf_an hh_an hf0 hzc_meas
      hlog0_int hlog_int
  have havg_swap :
      ∫ ω, Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R ∂P =
        (2 * Real.pi)⁻¹ *
          ∫ θ, ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P ∂μ := by
    calc
      ∫ ω, Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R ∂P
          = ∫ ω, (2 * Real.pi)⁻¹ * ∫ θ, Real.log ‖g ω (circleMap 0 R θ)‖ ∂μ ∂P := by
              refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
              dsimp only
              rw [circleAverage_log_norm_eq_inv_two_pi_mul_integral,
                intervalIntegral.integral_of_le Real.two_pi_pos.le]
      _ = (2 * Real.pi)⁻¹ * ∫ ω, ∫ θ, Real.log ‖g ω (circleMap 0 R θ)‖ ∂μ ∂P := by
            rw [integral_const_mul]
      _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P ∂μ := by
            rw [integral_integral_swap hlog_int]
  let E : ℝ → ℝ := fun θ ↦ ∫ ω, ‖g ω (circleMap 0 R θ)‖ ^ 2 ∂P
  have hE_int : Integrable E μ := Integrable.integral_prod_right hsq_int
  have hlog_right_int : Integrable (fun θ ↦ ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P) μ :=
    Integrable.integral_prod_right hlog_int
  have hae_ne := ae_theta_ae_omega_ne_zero hR hg_an hg0 hg_meas
  have hae_ptwise : ∀ᵐ θ ∂μ,
      2 * (∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P) ≤ Real.log (E θ) ∧
        Real.log (E θ) ≤ E θ - 1 := by
    filter_upwards [hae_ne, Integrable.prod_left_ae hsq_int, Integrable.prod_left_ae hlog_int]
      with θ hθ_ne hsq_θ hlog_θ
    dsimp only [Function.uncurry, g] at hsq_θ hlog_θ
    have hE_pos : 0 < E θ := by
      by_contra hnp
      have hle0 : E θ ≤ 0 := not_lt.mp hnp
      have hge0 : 0 ≤ E θ := integral_nonneg fun ω ↦ sq_nonneg _
      have h0 : E θ = 0 := le_antisymm hle0 hge0
      have hae0 : ∀ᵐ ω ∂P, ‖g ω (circleMap 0 R θ)‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hsq_θ).mp h0
      obtain ⟨ω, h1, h2⟩ := (hθ_ne.and hae0).exists
      have : g ω (circleMap 0 R θ) = 0 := by simpa using h2
      exact h1 this
    have hjensen_ω : ∀ᵐ ω ∂P,
        Real.log (‖g ω (circleMap 0 R θ)‖ ^ 2) ≤
          Real.log (E θ) + (‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ - 1) := by
      filter_upwards [hθ_ne] with ω hωne
      have hu_pos : 0 < ‖g ω (circleMap 0 R θ)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr hωne)
      have hdiv_pos : 0 < ‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ := div_pos hu_pos hE_pos
      have hstep := Real.log_le_sub_one_of_pos hdiv_pos
      rw [Real.log_div hu_pos.ne' hE_pos.ne'] at hstep
      linarith
    have hlog_sq_eq : (fun ω ↦ Real.log (‖g ω (circleMap 0 R θ)‖ ^ 2)) =
        (fun ω ↦ 2 * Real.log ‖g ω (circleMap 0 R θ)‖) := by
      ext ω
      have := log_norm_eq_half_log_sq (g ω (circleMap 0 R θ))
      linarith
    have hlog_sq_int : Integrable (fun ω ↦ Real.log (‖g ω (circleMap 0 R θ)‖ ^ 2)) P := by
      rw [hlog_sq_eq]
      exact hlog_θ.const_mul 2
    have hrhs_int : Integrable
        (fun ω ↦ Real.log (E θ) + (‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ - 1)) P :=
      (integrable_const _).add ((hsq_θ.div_const (E θ)).sub (integrable_const 1))
    have hmono := integral_mono_ae hlog_sq_int hrhs_int hjensen_ω
    have hrhs_val :
        ∫ ω, (Real.log (E θ) + (‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ - 1)) ∂P = Real.log (E θ) := by
      have hdiv_int : Integrable (fun ω ↦ ‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ) P :=
        hsq_θ.div_const (E θ)
      have hadd :
          ∫ ω, (Real.log (E θ) + (‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ - 1)) ∂P =
            (∫ _ : Ω, Real.log (E θ) ∂P) +
              ∫ ω, (‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ - 1) ∂P :=
        integral_add (integrable_const _) (hdiv_int.sub (integrable_const 1))
      have hsub :
          ∫ ω, (‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ - 1) ∂P =
            (∫ ω, ‖g ω (circleMap 0 R θ)‖ ^ 2 / E θ ∂P) - ∫ _ : Ω, (1 : ℝ) ∂P :=
        integral_sub hdiv_int (integrable_const 1)
      have hconst1 : ∫ _ : Ω, Real.log (E θ) ∂P = Real.log (E θ) := by
        simp [integral_const, smul_eq_mul, Measure.real]
      have hconst2 : ∫ _ : Ω, (1 : ℝ) ∂P = 1 := by
        simp [integral_const, smul_eq_mul, Measure.real]
      rw [hadd, hsub, hconst1, hconst2, integral_div]
      change Real.log (E θ) + (E θ / E θ - 1) = Real.log (E θ)
      rw [div_self hE_pos.ne', sub_self, add_zero]
    rw [hrhs_val, hlog_sq_eq, integral_const_mul] at hmono
    exact ⟨hmono, Real.log_le_sub_one_of_pos hE_pos⟩
  have hlogE_int : Integrable (fun θ ↦ Real.log (E θ)) μ := by
    have : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      dsimp [μ]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact measure_Ioc_lt_top
    have h_meas : AEStronglyMeasurable (fun θ ↦ Real.log (E θ)) μ :=
      (Real.measurable_log.comp_aemeasurable hE_int.aemeasurable).aestronglyMeasurable
    have hdom_int : Integrable
        (fun θ ↦ |2 * ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P| + |E θ - 1|) μ :=
      (hlog_right_int.const_mul 2).abs.add (hE_int.sub (integrable_const 1)).abs
    refine hdom_int.mono' h_meas ?_
    filter_upwards [hae_ptwise] with θ ⟨hlo, hhi⟩
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (2 * ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P), abs_nonneg (E θ - 1)]
    · linarith [le_abs_self (E θ - 1), abs_nonneg (2 * ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P)]
  have hθ_mono :
      ∫ θ, ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P ∂μ ≤
        (2 : ℝ)⁻¹ * ∫ θ, Real.log (E θ) ∂μ := by
    have hae_half :
        (fun θ ↦ ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P) ≤ᵐ[μ]
          (fun θ ↦ (2 : ℝ)⁻¹ * Real.log (E θ)) := by
      filter_upwards [hae_ptwise] with θ ⟨hlo, _⟩
      linarith
    calc
      ∫ θ, ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P ∂μ
          ≤ ∫ θ, (2 : ℝ)⁻¹ * Real.log (E θ) ∂μ :=
            integral_mono_ae hlog_right_int (hlogE_int.const_mul _) hae_half
      _ = (2 : ℝ)⁻¹ * ∫ θ, Real.log (E θ) ∂μ := integral_const_mul _ _
  have havg_bound :
      (∫ ω, Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R ∂P) / Real.log (R / r) ≤
        (4 * Real.pi * Real.log (R / r))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (E θ) := by
    rw [havg_swap, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    have hcoeff_nonneg : 0 ≤ (2 * Real.pi)⁻¹ / Real.log (R / r) :=
      div_nonneg (inv_nonneg.mpr Real.two_pi_pos.le) hlogRr_pos.le
    calc
      ((2 * Real.pi)⁻¹ * ∫ θ, ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P ∂μ) / Real.log (R / r)
          = ((2 * Real.pi)⁻¹ / Real.log (R / r)) *
              ∫ θ, ∫ ω, Real.log ‖g ω (circleMap 0 R θ)‖ ∂P ∂μ := by ring
      _ ≤ ((2 * Real.pi)⁻¹ / Real.log (R / r)) * ((2 : ℝ)⁻¹ * ∫ θ, Real.log (E θ) ∂μ) :=
            mul_le_mul_of_nonneg_left hθ_mono hcoeff_nonneg
      _ = (4 * Real.pi * Real.log (R / r))⁻¹ * ∫ θ, Real.log (E θ) ∂μ := by
            field_simp [Real.pi_ne_zero, hlogRr_pos.ne']
            ring
  calc
    ∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P
        ≤ ((∫ ω, Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R ∂P) -
            ∫ ω, Real.log ‖g ω 0‖ ∂P) / Real.log (R / r) := hbase
    _ = (∫ ω, Real.circleAverage (fun z ↦ Real.log ‖g ω z‖) 0 R ∂P) / Real.log (R / r) -
          (∫ ω, Real.log ‖g ω 0‖ ∂P) / Real.log (R / r) := sub_div _ _ _
    _ ≤ (4 * Real.pi * Real.log (R / r))⁻¹ *
            (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (E θ)) -
          (∫ ω, Real.log ‖g ω 0‖ ∂P) / Real.log (R / r) := by
        dsimp only [E, g]
        exact sub_le_sub_right havg_bound _

/-- **Annealed (expected) Jensen bound via `log E[|f|^2]` (unweighted)**: specialization of
`MeasureTheory.integral_zeroCount_le_circleAverage_log_integral_sq` with `h = 0`. -/
theorem integral_zeroCount_le_log_integral_sq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {r R : ℝ} (hr : 0 < r) (hrR : r < R) {f : Ω → ℂ → ℂ}
    (hf_an : ∀ᵐ ω ∂P, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) R))
    (hf0 : ∀ᵐ ω ∂P, f ω 0 ≠ 0)
    (hf_meas : AEStronglyMeasurable
      (Function.uncurry fun ω θ ↦ f ω (circleMap 0 R θ))
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hzc_meas : AEMeasurable (fun ω ↦ (Complex.zeroCount (f ω) r : ℝ)) P)
    (hlog0_int : Integrable (fun ω ↦ Real.log ‖f ω 0‖) P)
    (hlog_int : Integrable
      (Function.uncurry fun ω θ ↦ Real.log ‖f ω (circleMap 0 R θ)‖)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))))
    (hsq_int : Integrable
      (Function.uncurry fun ω θ ↦ ‖f ω (circleMap 0 R θ)‖ ^ 2)
      (P.prod (volume.restrict (Set.Ioc 0 (2 * Real.pi))))) :
    ∫ ω, (Complex.zeroCount (f ω) r : ℝ) ∂P ≤
      (4 * Real.pi * Real.log (R / r))⁻¹ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log (∫ ω, ‖f ω (circleMap 0 R θ)‖ ^ 2 ∂P)) -
        (∫ ω, Real.log ‖f ω 0‖ ∂P) / Real.log (R / r) := by
  have h := integral_zeroCount_le_circleAverage_log_integral_sq hr hrR hf_an
    (h := fun _ _ ↦ 0) (ae_of_all P fun _ ↦ analyticOnNhd_const) hf0 (by simpa using hf_meas)
    hzc_meas (by simpa using hlog0_int) (by simpa using hlog_int) (by simpa using hsq_int)
  simpa using h

/-! ### 3. Concrete Rademacher non-vacuity witness -/

/-- **Concrete non-vacuity witness**: for the Rademacher family
`f ω z := 1 - (if ω then (1 : ℂ) else -1) * z` on `(Bool, ProbabilityTheory.rademacherBoolMeasure)`,
all hypotheses of `MeasureTheory.integral_zeroCount_le_log_integral_sq` hold at radius `R = 2` (for
both `r = 1 / 2` and `r = 3 / 2`), with `zeroCount (f ω) (1 / 2) = 0`, positive expected zero count
`∫ ω, (zeroCount (f ω) (3 / 2) : ℝ) ∂ProbabilityTheory.rademacherBoolMeasure = 1`, and an explicit
annealed bound via `∫ ω, ‖f ω (circleMap 0 2 θ)‖ ^ 2 = 5`. -/
theorem rademacher_jensen_expectation_witness :
    let P : Measure Bool := ProbabilityTheory.rademacherBoolMeasure
    let f : Bool → ℂ → ℂ := fun ω z ↦ 1 - (if ω then (1 : ℂ) else -1) * z
    (∀ ω, Complex.zeroCount (f ω) (1 / 2) = 0) ∧
      (∀ ω, Complex.zeroCount (f ω) (3 / 2) = 1) ∧
      (∫ ω, (Complex.zeroCount (f ω) (3 / 2) : ℝ) ∂P = 1) ∧
      (∀ θ : ℝ, ∫ ω, ‖f ω (circleMap 0 2 θ)‖ ^ 2 ∂P = 5) ∧
      (∫ ω, (Complex.zeroCount (f ω) (3 / 2) : ℝ) ∂P ≤
        (4 * Real.pi * Real.log ((2 : ℝ) / (3 / 2)))⁻¹ *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            Real.log (∫ ω, ‖f ω (circleMap 0 2 θ)‖ ^ 2 ∂P)) -
          (∫ ω, Real.log ‖f ω 0‖ ∂P) / Real.log ((2 : ℝ) / (3 / 2))) := by
  have : IsProbabilityMeasure ProbabilityTheory.rademacherBoolMeasure :=
    ProbabilityTheory.isProbabilityMeasure_rademacherBoolMeasure
  let f : Bool → ℂ → ℂ := fun ω z ↦ 1 - (if ω then (1 : ℂ) else -1) * z
  have hfan : ∀ ω, AnalyticOnNhd ℂ (f ω) (Metric.closedBall (0 : ℂ) 2) := fun ω ↦
    analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
  have hf0 : ∀ ω, f ω 0 ≠ 0 := fun ω ↦ by simp [f]
  have hhalf : ∀ ω, Complex.zeroCount (f ω) (1 / 2) = 0 := fun ω ↦ by
    rw [Complex.zeroCount_def]
    refine TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz hfz ↦ ?_
    have hz12 : ‖z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hsgn : ‖(if ω then (1 : ℂ) else -1)‖ = 1 := by cases ω <;> simp
    have hmul : ‖(if ω then (1 : ℂ) else -1) * z‖ = ‖z‖ := by rw [norm_mul, hsgn, one_mul]
    have hsub_eq : (if ω then (1 : ℂ) else -1) * z = 1 := (sub_eq_zero.mp hfz).symm
    have hnorm1 : ‖z‖ = 1 := by simpa [hsub_eq] using hmul.symm
    linarith
  have hzc_eq : ∀ ω, Complex.zeroCount (f ω) (3 / 2) = 1 := fun ω ↦ by
    classical
    let u : ℂ := if ω then 1 else -1
    have hu_sq : u * u = 1 := by cases ω <;> simp [u]
    have hu_ne : u ≠ 0 := by cases ω <;> simp [u]
    have hu_ball : u ∈ Metric.ball (0 : ℂ) (3 / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      cases ω <;> norm_num [u]
    have hfu : f ω u = 0 := by cases ω <;> simp [f, u]
    have hderiv_at : HasDerivAt (f ω) (-u) u := by
      have h1 := ((hasDerivAt_id u).const_mul u).const_sub (1 : ℂ)
      simpa [f, u] using h1
    have han_u : AnalyticAt ℂ (f ω) u :=
      hfan ω u (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hu_ball))
    have hord1 : analyticOrderAt (f ω) u = 1 := by
      have hsub := han_u.analyticOrderAt_sub_eq_one_of_deriv_ne_zero
        (by rw [hderiv_at.deriv]; exact neg_ne_zero.mpr hu_ne)
      simpa [hfu] using hsub
    have hord_nat : analyticOrderNatAt (f ω) u = 1 := by
      simp [analyticOrderNatAt, hord1]
    have hne_other : ∀ z : ℂ, z ≠ u → f ω z ≠ 0 := fun z hzu hfz ↦ by
      have huz : u * z = 1 := (sub_eq_zero.mp hfz).symm
      have hz_eq : z = u := by
        calc
          z = (u * u) * z := by rw [hu_sq, one_mul]
          _ = u * (u * z) := by ring
          _ = u := by rw [huz, mul_one]
      exact hzu hz_eq
    have hsum :
        (∑ᶠ z ∈ Metric.ball (0 : ℂ) (3 / 2), analyticOrderNatAt (f ω) z) =
          ∑ z ∈ ({u} : Finset ℂ), analyticOrderNatAt (f ω) z := by
      refine finsum_mem_eq_sum_of_subset _ (fun z ⟨_, hzs⟩ ↦ ?_) fun z hz ↦ ?_
      · simp only [Finset.mem_coe, Finset.mem_singleton]
        by_contra hzu
        have hord0 : analyticOrderNatAt (f ω) z = 0 := by
          simp [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr (hne_other z hzu))]
        exact hzs hord0
      · rw [Finset.mem_coe, Finset.mem_singleton] at hz
        rwa [hz]
    rw [Complex.zeroCount_def, hsum, Finset.sum_singleton, hord_nat]
  have hint_eq1 :
      ∫ ω, (Complex.zeroCount (f ω) (3 / 2) : ℝ) ∂ProbabilityTheory.rademacherBoolMeasure = 1 := by
    rw [ProbabilityTheory.integral_rademacherBoolMeasure, hzc_eq false, hzc_eq true]
    norm_num
  have hsq_five :
      ∀ θ : ℝ, ∫ ω, ‖f ω (circleMap 0 2 θ)‖ ^ 2 ∂ProbabilityTheory.rademacherBoolMeasure = 5 := by
    intro θ
    rw [ProbabilityTheory.integral_rademacherBoolMeasure]
    let z := circleMap 0 2 θ
    have hnormz : ‖z‖ = 2 := by
      simp [z, norm_circleMap_zero]
    have hsq_z : z.re * z.re + z.im * z.im = 4 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [hnormz, Complex.normSq_apply] at h
      linarith
    have h1 : ‖f true z‖ ^ 2 = (1 - z.re) ^ 2 + (-z.im) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [f, z]; ring
    have h2 : ‖f false z‖ ^ 2 = (1 + z.re) ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [f, z]; ring
    change (1 / 2 : ℝ) * ‖f false z‖ ^ 2 + (1 / 2 : ℝ) * ‖f true z‖ ^ 2 = 5
    rw [h1, h2]
    linarith
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_Ioc_lt_top
  have hf_cont : Continuous (Function.uncurry fun ω θ ↦ f ω (circleMap 0 2 θ)) :=
    continuous_prod_of_discrete_left.mpr fun ω ↦ by
      dsimp only [Function.uncurry]
      exact continuous_const.sub (continuous_const.mul (continuous_circleMap 0 2))
  have hf_meas : AEStronglyMeasurable
      (Function.uncurry fun ω θ ↦ f ω (circleMap 0 2 θ))
      (ProbabilityTheory.rademacherBoolMeasure.prod μ) :=
    hf_cont.aestronglyMeasurable
  have hbd_norm : ∀ ω θ, 1 ≤ ‖f ω (circleMap 0 2 θ)‖ ∧ ‖f ω (circleMap 0 2 θ)‖ ≤ 3 := by
    intro ω θ
    have hsgn : ‖(if ω then (1 : ℂ) else -1)‖ = 1 := by cases ω <;> simp
    have hmul : ‖(if ω then (1 : ℂ) else -1) * circleMap 0 2 θ‖ = 2 := by
      rw [norm_mul, hsgn, one_mul, norm_circleMap_zero]
      norm_num
    refine ⟨?_, ?_⟩
    · have hrev := norm_sub_norm_le ((if ω then (1 : ℂ) else -1) * circleMap 0 2 θ) (1 : ℂ)
      rw [norm_sub_rev, hmul, norm_one] at hrev
      change 2 - 1 ≤ ‖f ω (circleMap 0 2 θ)‖ at hrev
      linarith
    · calc
        ‖f ω (circleMap 0 2 θ)‖ ≤ ‖(1 : ℂ)‖ + ‖(if ω then (1 : ℂ) else -1) * circleMap 0 2 θ‖ :=
          norm_sub_le _ _
        _ = 3 := by rw [norm_one, hmul]; norm_num
  have hzc_meas : AEMeasurable
      (fun ω ↦ (Complex.zeroCount (f ω) (3 / 2) : ℝ)) ProbabilityTheory.rademacherBoolMeasure := by
    simp [hzc_eq]
  have hlog0_int : Integrable (fun ω ↦ Real.log ‖f ω 0‖) ProbabilityTheory.rademacherBoolMeasure :=
    by simp [f]
  have hlog_int : Integrable
      (Function.uncurry fun ω θ ↦ Real.log ‖f ω (circleMap 0 2 θ)‖)
      (ProbabilityTheory.rademacherBoolMeasure.prod μ) := by
    have hlog_cont : Continuous
        (Function.uncurry fun ω θ ↦ Real.log ‖f ω (circleMap 0 2 θ)‖) :=
      Real.continuousOn_log.comp_continuous hf_cont.norm
        fun p ↦ (zero_lt_one.trans_le (hbd_norm p.1 p.2).1).ne'
    refine Integrable.of_bound hlog_cont.aestronglyMeasurable (Real.log 3)
      (ae_of_all _ fun p ↦ ?_)
    have h1 : 1 ≤ ‖f p.1 (circleMap 0 2 p.2)‖ := (hbd_norm p.1 p.2).1
    have h3 : ‖f p.1 (circleMap 0 2 p.2)‖ ≤ 3 := (hbd_norm p.1 p.2).2
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (Real.log_nonneg h1)]
    exact Real.log_le_log (zero_lt_one.trans_le h1) h3
  have hsq_int : Integrable
      (Function.uncurry fun ω θ ↦ ‖f ω (circleMap 0 2 θ)‖ ^ 2)
      (ProbabilityTheory.rademacherBoolMeasure.prod μ) := by
    refine Integrable.of_bound (hf_cont.norm.pow 2).aestronglyMeasurable 9
      (ae_of_all _ fun p ↦ ?_)
    have hle := (hbd_norm p.1 p.2).2
    have hnn : 0 ≤ ‖f p.1 (circleMap 0 2 p.2)‖ := norm_nonneg _
    dsimp only [Function.uncurry]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hbound := integral_zeroCount_le_log_integral_sq (by norm_num) (by norm_num)
    (ae_of_all _ hfan) (ae_of_all _ hf0) hf_meas hzc_meas hlog0_int hlog_int hsq_int
  exact ⟨hhalf, hzc_eq, hint_eq1, hsq_five, hbound⟩

end MeasureTheory
