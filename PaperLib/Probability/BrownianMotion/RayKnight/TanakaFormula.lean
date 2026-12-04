module

public import PaperLib.Probability.BrownianMotion.RayKnight.LocalTime
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.BrownianMotion.NormalizedIncrements

/-!
# Tanaka's Formula and Three-Increment Gaussian Occupation Bounds

This module develops the quartic-spline positive-part mollifier, smoothed occupation density, Itô
representation and `L²` convergence to the Tanaka pre-local-time, and the three-increment Gaussian
occupation-cube bound for standard one-dimensional Brownian motion.

## Main declarations

* `ProbabilityTheory.tanakaKernel`, `ProbabilityTheory.tanakaDeriv`,
  `ProbabilityTheory.tanakaSmoothOcc`, `ProbabilityTheory.tanakaPreLocalTime`: spline mollifier
  kernel, its antiderivative, smoothed occupation-time integral, and Tanaka pre-local-time.
* `ProbabilityTheory.integral_sq_tanakaSmoothOcc_sub_le`,
  `ProbabilityTheory.tendsto_integral_sq_tanakaSmoothOcc_dyadic`: `L²(P)` error estimate and dyadic
  `L²(P)` convergence of smoothed occupation integrals to `tanakaPreLocalTime`.
* `ProbabilityTheory.integral_cube_indicator_Ioc_le`: three-increment Gaussian occupation-cube
  bound `𝔼[(∫_{0 < s ≤ T} 1_{(a, b]}(W_s) ds)^3] ≤ 48 (√T)^3 (b - a)^3`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Quartic-Spline `C²` Positive-Part Mollifier -/

section TanakaSpline

private lemma hasDerivAt_of_Iic_of_Ici {f : ℝ → ℝ} {d x : ℝ}
    (h1 : HasDerivWithinAt f d (Iic x) x) (h2 : HasDerivWithinAt f d (Ici x) x) :
    HasDerivAt f d x := by
  rw [hasDerivAt_iff_tendsto, ← nhdsWithin_univ, ← Iic_union_Ici (a := x), nhdsWithin_union]
  exact (hasDerivWithinAt_iff_tendsto.mp h1).sup (hasDerivWithinAt_iff_tendsto.mp h2)

/-- Nonnegative continuous quadratic kernel supported on `[0, ε]` with unit integral:
`tanakaKernel ε z = 6 z (ε - z) / ε ^ 3` on `[0, ε]` and `0` outside `[0, ε]`. -/
def tanakaKernel (ε z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z ≤ ε then 6 * z * (ε - z) / ε ^ 3 else 0

/-- First antiderivative of `tanakaKernel ε`, interpolating smoothly from `0` on `(-∞, 0]` to `1`
on `[ε, ∞)`. -/
def tanakaDeriv (ε z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z ≤ ε then (3 * ε * z ^ 2 - 2 * z ^ 3) / ε ^ 3 else 1

/-- Second antiderivative of `tanakaKernel ε`, giving a `C²` uniform `ε`-approximation to
`max z 0`. -/
private def tanakaPosApprox (ε z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z ≤ ε then (ε * z ^ 3 - z ^ 4 / 2) / ε ^ 3 else z - ε / 2

/-- `tanakaKernel ε` is pointwise nonnegative for `0 < ε`. -/
theorem tanakaKernel_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 ≤ tanakaKernel ε z := by
  unfold tanakaKernel
  split_ifs with h0 h1
  · exact le_rfl
  · have hz : 0 < z := not_le.mp h0
    have hsub : 0 ≤ ε - z := sub_nonneg.mpr h1
    positivity
  · exact le_rfl

/-- `tanakaKernel ε z = 0` for `z ≤ 0`. -/
theorem tanakaKernel_eq_zero_of_le_zero {ε z : ℝ} (hz : z ≤ 0) : tanakaKernel ε z = 0 := by
  simp [tanakaKernel, hz]

/-- `tanakaKernel ε z = 0` for `ε ≤ z` (`0 < ε`). -/
theorem tanakaKernel_eq_zero_of_ge {ε z : ℝ} (hε : 0 < ε) (hz : ε ≤ z) :
    tanakaKernel ε z = 0 := by
  unfold tanakaKernel
  split_ifs with h0 h1
  · rfl
  · have : z = ε := le_antisymm h1 hz
    subst this; ring
  · rfl

/-- Uniform global upper bound `tanakaKernel ε z ≤ 2 / ε` for `0 < ε`. -/
theorem tanakaKernel_le_two_div {ε : ℝ} (hε : 0 < ε) (z : ℝ) : tanakaKernel ε z ≤ 2 / ε := by
  unfold tanakaKernel
  split_ifs with h0 h1
  · positivity
  · rw [div_le_div_iff₀ (pow_pos hε 3) hε]
    nlinarith [sq_nonneg (2 * z - ε), pow_pos hε 2]
  · positivity

/-- `tanakaKernel ε` is everywhere continuous on `ℝ` for `0 < ε`. -/
theorem continuous_tanakaKernel {ε : ℝ} (hε : 0 < ε) : Continuous (tanakaKernel ε) := by
  have h1 : Continuous (fun z : ℝ ↦ if z ≤ ε then 6 * z * (ε - z) / ε ^ 3 else 0) :=
    Continuous.if_le (by continuity) continuous_const continuous_id continuous_const
      fun z hz ↦ by rw [hz]; ring
  exact Continuous.if_le continuous_const h1 continuous_id continuous_const fun z hz ↦ by
    rw [hz]; simp [hε.le]

/-- `tanakaDeriv ε` takes values in `[0, 1]` for `0 < ε`. -/
theorem tanakaDeriv_mem_Icc {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    tanakaDeriv ε z ∈ Icc (0 : ℝ) 1 := by
  unfold tanakaDeriv
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · have hz : 0 < z := not_le.mp h0
    refine ⟨div_nonneg (by nlinarith) (by positivity), (div_le_one (by positivity)).mpr ?_⟩
    have hfac : ε ^ 3 - (3 * ε * z ^ 2 - 2 * z ^ 3) = (ε - z) ^ 2 * (ε + 2 * z) := by ring
    nlinarith [sq_nonneg (ε - z)]
  · exact ⟨zero_le_one, le_rfl⟩

private lemma hasDerivAt_tanakaMidDeriv (ε z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (3 * ε * u ^ 2 - 2 * u ^ 3) / ε ^ 3)
      (6 * z * (ε - z) / ε ^ 3) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ 3 * ε * u ^ 2) (3 * ε * (2 * z)) z := by
    simpa using (hasDerivAt_pow 2 z).const_mul (3 * ε)
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * u ^ 3) (2 * (3 * z ^ 2)) z := by
    simpa using (hasDerivAt_pow 3 z).const_mul 2
  have hsub : HasDerivAt (fun u : ℝ ↦ 3 * ε * u ^ 2 - 2 * u ^ 3)
      (3 * ε * (2 * z) - 2 * (3 * z ^ 2)) z := h1.sub h2
  convert hsub.div_const (ε ^ 3) using 1
  ring

private lemma hasDerivAt_tanakaDeriv {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (tanakaDeriv ε) (tanakaKernel ε z) z := by
  have hmid_eq : ∀ u ∈ Icc 0 ε, tanakaDeriv ε u = (3 * ε * u ^ 2 - 2 * u ^ 3) / ε ^ 3 := by
    intro u hu
    by_cases hu0 : u ≤ 0
    · have : u = 0 := le_antisymm hu0 hu.1
      subst this; simp [tanakaDeriv]
    · simp [tanakaDeriv, hu0, hu.2]
  rcases lt_trichotomy z 0 with hz0 | rfl | hz0
  · rw [tanakaKernel_eq_zero_of_le_zero hz0.le]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hz0) fun u hu ↦ by simp [tanakaDeriv, hu.le])
  · rw [tanakaKernel_eq_zero_of_le_zero le_rfl]
    refine hasDerivAt_of_Iic_of_Ici ?_ ?_
    · exact (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun u hu ↦ by simp [tanakaDeriv, mem_Iic.mp hu]) (by simp [tanakaDeriv])
    · have hpoly : HasDerivWithinAt (fun u : ℝ ↦ (3 * ε * u ^ 2 - 2 * u ^ 3) / ε ^ 3)
          0 (Ici 0) 0 := by
        simpa using (hasDerivAt_tanakaMidDeriv ε 0).hasDerivWithinAt
      exact hpoly.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE hε) fun u hu ↦ hmid_eq u ⟨hu.1, hu.2.le⟩)
        (hmid_eq 0 ⟨le_rfl, hε.le⟩)
  · rcases lt_trichotomy z ε with hzε | hzeq | hzε
    · have hk : tanakaKernel ε z = 6 * z * (ε - z) / ε ^ 3 := by
        simp [tanakaKernel, not_le.mpr hz0, hzε.le]
      rw [hk]
      exact (hasDerivAt_tanakaMidDeriv ε z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hz0 hzε) fun u hu ↦
          hmid_eq u ⟨hu.1.le, hu.2.le⟩)
    · subst hzeq
      rw [tanakaKernel_eq_zero_of_ge hε le_rfl]
      refine hasDerivAt_of_Iic_of_Ici ?_ ?_
      · have hpoly : HasDerivWithinAt (fun u : ℝ ↦ (3 * z * u ^ 2 - 2 * u ^ 3) / z ^ 3)
            0 (Iic z) z := by
          simpa using (hasDerivAt_tanakaMidDeriv z z).hasDerivWithinAt
        exact hpoly.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioc_mem_nhdsLE hε) fun u hu ↦ hmid_eq u ⟨hu.1.le, hu.2⟩)
          (hmid_eq z ⟨hε.le, le_rfl⟩)
      · exact (hasDerivWithinAt_const z (Ici z) (1 : ℝ)).congr
          (fun u (hu : z ≤ u) ↦ by
            rcases eq_or_lt_of_le hu with rfl | hlt
            · unfold tanakaDeriv
              rw [ite_eq_right (not_le.mpr hε), ite_eq_left le_rfl]
              field_simp [pow_ne_zero 3 hε.ne']; ring
            · unfold tanakaDeriv
              rw [ite_eq_right (not_le.mpr (hε.trans hlt)), ite_eq_right (not_le.mpr hlt)])
          (by unfold tanakaDeriv
              rw [ite_eq_right (not_le.mpr hε), ite_eq_left le_rfl]
              field_simp [pow_ne_zero 3 hε.ne']; ring)
    · rw [tanakaKernel_eq_zero_of_ge hε hzε.le]
      exact (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hzε) fun u hu ↦ by
          simp [tanakaDeriv, not_le.mpr (hε.trans hu), not_le.mpr hu])

private lemma hasDerivAt_tanakaMidPos (ε z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (ε * u ^ 3 - u ^ 4 / 2) / ε ^ 3)
      ((3 * ε * z ^ 2 - 2 * z ^ 3) / ε ^ 3) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ε * u ^ 3) (ε * (3 * z ^ 2)) z := by
    simpa using (hasDerivAt_pow 3 z).const_mul ε
  have h2 : HasDerivAt (fun u : ℝ ↦ u ^ 4 / 2) (4 * z ^ 3 / 2) z := by
    simpa using (hasDerivAt_pow 4 z).div_const 2
  have hsub : HasDerivAt (fun u : ℝ ↦ ε * u ^ 3 - u ^ 4 / 2)
      (ε * (3 * z ^ 2) - 4 * z ^ 3 / 2) z := h1.sub h2
  convert hsub.div_const (ε ^ 3) using 1
  ring

private lemma hasDerivAt_tanakaPosApprox {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (tanakaPosApprox ε) (tanakaDeriv ε z) z := by
  have hmid_eq : ∀ u ∈ Icc 0 ε, tanakaPosApprox ε u = (ε * u ^ 3 - u ^ 4 / 2) / ε ^ 3 := by
    intro u hu
    by_cases hu0 : u ≤ 0
    · have : u = 0 := le_antisymm hu0 hu.1
      subst this; simp [tanakaPosApprox]
    · simp [tanakaPosApprox, hu0, hu.2]
  rcases lt_trichotomy z 0 with hz0 | rfl | hz0
  · have hd0 : tanakaDeriv ε z = 0 := by simp [tanakaDeriv, hz0.le]
    rw [hd0]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hz0) fun u hu ↦ by simp [tanakaPosApprox, hu.le])
  · have hd0 : tanakaDeriv ε 0 = 0 := by simp [tanakaDeriv]
    rw [hd0]
    refine hasDerivAt_of_Iic_of_Ici ?_ ?_
    · exact (hasDerivWithinAt_const (0 : ℝ) (Iic 0) 0).congr
        (fun u hu ↦ by simp [tanakaPosApprox, mem_Iic.mp hu]) (by simp [tanakaPosApprox])
    · have hpoly : HasDerivWithinAt (fun u : ℝ ↦ (ε * u ^ 3 - u ^ 4 / 2) / ε ^ 3)
          0 (Ici 0) 0 := by
        simpa using (hasDerivAt_tanakaMidPos ε 0).hasDerivWithinAt
      exact hpoly.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ico_mem_nhdsGE hε) fun u hu ↦ hmid_eq u ⟨hu.1, hu.2.le⟩)
        (hmid_eq 0 ⟨le_rfl, hε.le⟩)
  · rcases lt_trichotomy z ε with hzε | hzeq | hzε
    · have hk : tanakaDeriv ε z = (3 * ε * z ^ 2 - 2 * z ^ 3) / ε ^ 3 := by
        simp [tanakaDeriv, not_le.mpr hz0, hzε.le]
      rw [hk]
      exact (hasDerivAt_tanakaMidPos ε z).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hz0 hzε) fun u hu ↦
          hmid_eq u ⟨hu.1.le, hu.2.le⟩)
    · subst hzeq
      have hd1 : tanakaDeriv z z = 1 := by
        unfold tanakaDeriv
        rw [ite_eq_right (not_le.mpr hε), ite_eq_left le_rfl]
        field_simp [pow_ne_zero 3 hε.ne']; ring
      rw [hd1]
      refine hasDerivAt_of_Iic_of_Ici ?_ ?_
      · have hpoly : HasDerivWithinAt (fun u : ℝ ↦ (z * u ^ 3 - u ^ 4 / 2) / z ^ 3)
            1 (Iic z) z := by
          have hd := (hasDerivAt_tanakaMidPos z z).hasDerivWithinAt (s := Iic z)
          have hval : (3 * z * z ^ 2 - 2 * z ^ 3) / z ^ 3 = 1 := by
            field_simp [pow_ne_zero 3 hε.ne']; ring
          rwa [hval] at hd
        exact hpoly.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Ioc_mem_nhdsLE hε) fun u hu ↦ hmid_eq u ⟨hu.1.le, hu.2⟩)
          (hmid_eq z ⟨hε.le, le_rfl⟩)
      · have hlin : HasDerivWithinAt (fun u : ℝ ↦ u - z / 2) 1 (Ici z) z :=
          ((hasDerivAt_id z).sub_const (z / 2)).hasDerivWithinAt
        exact hlin.congr
          (fun u (hu : z ≤ u) ↦ by
            rcases eq_or_lt_of_le hu with rfl | hlt
            · unfold tanakaPosApprox
              rw [ite_eq_right (not_le.mpr hε), ite_eq_left le_rfl]
              field_simp [pow_ne_zero 3 hε.ne']
            · unfold tanakaPosApprox
              rw [ite_eq_right (not_le.mpr (hε.trans hlt)), ite_eq_right (not_le.mpr hlt)])
          (by unfold tanakaPosApprox
              rw [ite_eq_right (not_le.mpr hε), ite_eq_left le_rfl]
              field_simp [pow_ne_zero 3 hε.ne'])
    · have hd1 : tanakaDeriv ε z = 1 := by
        simp [tanakaDeriv, not_le.mpr hz0, not_le.mpr hzε]
      rw [hd1]
      exact ((hasDerivAt_id z).sub_const (ε / 2)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hzε) fun u hu ↦ by
          simp [tanakaPosApprox, not_le.mpr (hε.trans hu), not_le.mpr hu])

/-- `tanakaDeriv ε` is `C¹` on `ℝ` for `0 < ε`. -/
theorem contDiff_one_tanakaDeriv {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (tanakaDeriv ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_tanakaDeriv hε z).differentiableAt, ?_⟩
  have hderiv : deriv (tanakaDeriv ε) = tanakaKernel ε :=
    funext fun z ↦ (hasDerivAt_tanakaDeriv hε z).deriv
  rw [hderiv]
  exact continuous_tanakaKernel hε

private lemma contDiff_two_tanakaPosApprox {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (tanakaPosApprox ε) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun z ↦ (hasDerivAt_tanakaPosApprox hε z).differentiableAt, by simp, ?_⟩
  have hderiv : deriv (tanakaPosApprox ε) = tanakaDeriv ε :=
    funext fun z ↦ (hasDerivAt_tanakaPosApprox hε z).deriv
  rw [hderiv]
  exact contDiff_one_tanakaDeriv hε

private lemma abs_tanakaPosApprox_sub_max_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    |tanakaPosApprox ε z - max z 0| ≤ ε := by
  unfold tanakaPosApprox
  split_ifs with h0 h1
  · rw [max_eq_right h0, sub_zero, abs_zero]; exact hε.le
  · have hz : 0 < z := not_le.mp h0
    rw [max_eq_left hz.le]
    have hnn : 0 ≤ (ε * z ^ 3 - z ^ 4 / 2) / ε ^ 3 :=
      div_nonneg (by nlinarith [pow_pos hz 3]) (by positivity)
    have hle : (ε * z ^ 3 - z ^ 4 / 2) / ε ^ 3 ≤ z := by
      rw [div_le_iff₀ (pow_pos hε 3)]
      have hsq : z ^ 2 ≤ ε ^ 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hε.le hz.le) (sub_nonneg.mpr hsq), pow_nonneg hz.le 4]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  · have hz : 0 < z := not_le.mp h0
    rw [max_eq_left hz.le, show z - ε / 2 - z = -(ε / 2) by ring, abs_neg,
      abs_of_pos (half_pos hε)]
    linarith

/-- Pointwise everywhere convergence `tanakaDeriv (2⁻¹ ^ n) z → (Ioi 0).indicator 1 z` (including
at `z = 0`). -/
theorem tendsto_tanakaDeriv_dyadic (z : ℝ) :
    Tendsto (fun n : ℕ ↦ tanakaDeriv ((2 : ℝ)⁻¹ ^ n) z) atTop
      (𝓝 ((Ioi (0 : ℝ)).indicator 1 z)) := by
  by_cases hz : z ≤ 0
  · have hnot : z ∉ Ioi (0 : ℝ) := not_lt.mpr hz
    rw [indicator_of_notMem hnot]
    have heq : (fun n : ℕ ↦ tanakaDeriv ((2 : ℝ)⁻¹ ^ n) z) = fun _ ↦ 0 :=
      funext fun n ↦ by simp [tanakaDeriv, hz]
    rw [heq]; exact tendsto_const_nhds
  · have hz_pos : 0 < z := not_le.mp hz
    rw [indicator_of_mem hz_pos, Pi.one_apply]
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hlim).2 z hz_pos] with n hn
    have hnot1 : ¬ z ≤ (2 : ℝ)⁻¹ ^ n := not_le.mpr hn
    unfold tanakaDeriv
    rw [ite_eq_right hz, ite_eq_right hnot1]

/-- Exact antiderivative identity `∫ x in a..b, tanakaKernel ε (y - x) =
tanakaDeriv ε (y - a) - tanakaDeriv ε (y - b)`. -/
theorem intervalIntegral_tanakaKernel_sub {ε : ℝ} (hε : 0 < ε) (a b y : ℝ) :
    ∫ x in a..b, tanakaKernel ε (y - x) = tanakaDeriv ε (y - a) - tanakaDeriv ε (y - b) := by
  have hcont : Continuous (fun x : ℝ ↦ tanakaKernel ε (y - x)) :=
    (continuous_tanakaKernel hε).comp (continuous_const.sub continuous_id)
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun x ↦ -tanakaDeriv ε (y - x)) (tanakaKernel ε (y - x)) x := fun x _ ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ y - x) (0 - 1) x :=
      (hasDerivAt_const x y).sub (hasDerivAt_id x)
    have hd : HasDerivAt (fun x ↦ -(tanakaDeriv ε (y - x)))
        (-(tanakaKernel ε (y - x) * (0 - 1))) x :=
      ((hasDerivAt_tanakaDeriv hε (y - x)).comp x hinner).neg
    convert hd using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

end TanakaSpline

/-! ### 2. Smoothed Occupation Density and Raw Tanaka Pre-Local-Time -/

section RawTanaka

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma brownianIntegrable_of_measurable_bdd {ℱ : Filtration ℝ≥0 mΩ} [IsFiniteMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hWp : IsStronglyPredictable ℱ W) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {C : ℝ} (hC : ∀ y, |φ y| ≤ C) :
    BrownianIntegrable ℱ P (fun s ω ↦ φ (W s ω)) := by
  have hpred : IsStronglyPredictable ℱ (fun s ω ↦ φ (W s ω)) :=
    (hφ.comp hWp.measurable).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  have hm : AEStronglyMeasurable (Function.uncurry (fun s ω ↦ φ (W s ω)))
      (((volume.restrict (Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) := by
    have hsm : StronglyMeasurable (Function.uncurry (fun s ω ↦ φ (W s ω))) :=
      hpred.mono (ℱ.predictable_le_prod)
    exact hsm.aestronglyMeasurable
  exact MemLp.of_bound hm C (.of_forall fun p ↦ by
    rw [Real.norm_eq_abs]; exact hC (W p.1 p.2))

/-- Raw Tanaka pre-local-time `2 (W_t - x)^+ - 2 (-x)^+ - 2 ∫_0^t 1_{(x, ∞)}(W_s) dW_s` on the
natural filtration of a clean Brownian motion `W`. -/
def tanakaPreLocalTime {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  2 * max (W t ω - x) 0 - 2 * max (-x) 0 -
    2 * hWf.itoIntegral (fun s ω' ↦ (Ioi x).indicator 1 (W s ω')) t ω

/-- Definitional unfolding of `tanakaPreLocalTime`. -/
theorem tanakaPreLocalTime_def {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    tanakaPreLocalTime hWf x t ω = 2 * max (W t ω - x) 0 - 2 * max (-x) 0 -
      2 * hWf.itoIntegral (fun s ω' ↦ (Ioi x).indicator 1 (W s ω')) t ω := by
  unfold tanakaPreLocalTime; rfl

/-- Smoothed occupation integral `∫_{s ∈ (0, t]} tanakaKernel ε (W_s - x) ds`. -/
def tanakaSmoothOcc (W : ℝ≥0 → Ω → ℝ) (ε x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ s in Ioc 0 t, tanakaKernel ε (W s ω - x) ∂nnvolume

/-- Definitional unfolding of `tanakaSmoothOcc`. -/
theorem tanakaSmoothOcc_def (W : ℝ≥0 → Ω → ℝ) (ε x : ℝ) (t : ℝ≥0) (ω : Ω) :
    tanakaSmoothOcc W ε x t ω = ∫ s in Ioc 0 t, tanakaKernel ε (W s ω - x) ∂nnvolume := by
  unfold tanakaSmoothOcc; rfl

/-- At `t = 0`, the smoothed occupation integral `tanakaSmoothOcc` vanishes. -/
@[simp]
theorem tanakaSmoothOcc_zero_time (W : ℝ≥0 → Ω → ℝ) (ε x : ℝ) (ω : Ω) :
    tanakaSmoothOcc W ε x 0 ω = 0 := by
  simp [tanakaSmoothOcc_def]

private lemma tanakaSmoothOcc_ae_eq_ito {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_zero : ∀ ω, W 0 ω = 0) (hWp : IsStronglyPredictable ℱ W)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) (t : ℝ≥0) :
    (fun ω ↦ tanakaSmoothOcc W ε x t ω) =ᵐ[P] fun ω ↦
      2 * tanakaPosApprox ε (W t ω - x) - 2 * tanakaPosApprox ε (-x) -
        2 * hWf.itoIntegral (fun s ω' ↦ tanakaDeriv ε (W s ω' - x)) t ω := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  let F : ℝ → ℝ := fun y ↦ 2 * tanakaPosApprox ε (y - x)
  have hF_cd : ContDiff ℝ 2 F :=
    contDiff_const.mul ((contDiff_two_tanakaPosApprox hε).comp (contDiff_id.sub contDiff_const))
  have hF_d1 : deriv F = fun y ↦ 2 * tanakaDeriv ε (y - x) := funext fun y ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ u - x) 1 y := (hasDerivAt_id y).sub_const x
    have hd : HasDerivAt F (2 * (tanakaDeriv ε (y - x) * 1)) y := by
      simpa [Function.comp, F] using
        ((hasDerivAt_tanakaPosApprox hε (y - x)).comp y hsub).const_mul 2
    simpa using hd.deriv
  have hF_d2 : deriv (deriv F) = fun y ↦ 2 * tanakaKernel ε (y - x) := funext fun y ↦ by
    rw [hF_d1]
    have hsub : HasDerivAt (fun u : ℝ ↦ u - x) 1 y := (hasDerivAt_id y).sub_const x
    have hd : HasDerivAt (fun u : ℝ ↦ 2 * tanakaDeriv ε (u - x))
        (2 * (tanakaKernel ε (y - x) * 1)) y := by
      simpa [Function.comp] using
        ((hasDerivAt_tanakaDeriv hε (y - x)).comp y hsub).const_mul 2
    simpa using hd.deriv
  have hito0 := (IsItoProcess.of_brownian hWf (.of_forall hW_cont) hWp).comp_contDiff hF_cd
  have hμ_eq : (fun t ω ↦ deriv F (W t ω) * (0 : ℝ≥0 → Ω → ℝ) t ω +
      (1 / 2) * deriv (deriv F) (W t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω ^ 2) =
      fun t ω ↦ tanakaKernel ε (W t ω - x) := by
    ext s ω; rw [hF_d2, hF_d1]; simp
  have hσ_eq : (fun t ω ↦ deriv F (W t ω) * (1 : ℝ≥0 → Ω → ℝ) t ω) =
      fun t ω ↦ 2 * tanakaDeriv ε (W t ω - x) := by
    ext s ω; rw [hF_d1]; simp
  rw [hμ_eq, hσ_eq] at hito0
  have hbi : BrownianIntegrable ℱ P (fun s ω' ↦ tanakaDeriv ε (W s ω' - x)) :=
    brownianIntegrable_of_measurable_bdd (φ := fun y ↦ tanakaDeriv ε (y - x)) hWp
      (((contDiff_one_tanakaDeriv hε).continuous.comp
        (continuous_id.sub continuous_const)).measurable)
      (C := 1) fun y ↦ by
        have hm := tanakaDeriv_mem_Icc hε (y - x)
        rw [abs_of_nonneg hm.1]; exact hm.2
  have hbi2 : BrownianIntegrable ℱ P (fun s ω' ↦ 2 * tanakaDeriv ε (W s ω' - x)) :=
    hbi.const_mul 2
  filter_upwards [hito0.eq_indist,
    hWf.localItoIntegral_eq_itoIntegral_indist (.of_forall hW_cont) hbi2,
    hWf.itoIntegral_const_mul_indist (.of_forall hW_cont) hbi 2] with ω heq hloc hmul
  have ht := heq t
  have hloc_t := hloc t
  have hmul_t := hmul t
  simp only [F, hW_zero ω, zero_sub] at ht
  change 2 * tanakaPosApprox ε (W t ω - x) =
    2 * tanakaPosApprox ε (-x) + tanakaSmoothOcc W ε x t ω +
      hWf.localItoIntegral (fun s ω' ↦ 2 * tanakaDeriv ε (W s ω' - x)) t ω at ht
  change _ = 2 * tanakaPosApprox ε (W t ω - x) - 2 * tanakaPosApprox ε (-x) -
    2 * hWf.itoIntegral (fun s ω' ↦ tanakaDeriv ε (W s ω' - x)) t ω
  linarith

/-- Quantitative `L²(P)` error bound between the smoothed occupation integral `tanakaSmoothOcc` and
the Tanaka pre-local-time `tanakaPreLocalTime`. -/
theorem integral_sq_tanakaSmoothOcc_sub_le {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_zero : ∀ ω, W 0 ω = 0) (hWp : IsStronglyPredictable ℱ W)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (tanakaSmoothOcc W ε x t ω - tanakaPreLocalTime hWf x t ω) ^ 2) P ∧
    ∫ ω, (tanakaSmoothOcc W ε x t ω - tanakaPreLocalTime hWf x t ω) ^ 2 ∂P ≤
      32 * ε ^ 2 + 8 * ∫ p, (tanakaDeriv ε (W p.1 p.2 - x) -
        (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P) := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hbi_ε : BrownianIntegrable ℱ P (fun s ω' ↦ tanakaDeriv ε (W s ω' - x)) :=
    brownianIntegrable_of_measurable_bdd (φ := fun y ↦ tanakaDeriv ε (y - x)) hWp
      (((contDiff_one_tanakaDeriv hε).continuous.comp
        (continuous_id.sub continuous_const)).measurable)
      (C := 1) fun y ↦ by
        have hm := tanakaDeriv_mem_Icc hε (y - x)
        rw [abs_of_nonneg hm.1]; exact hm.2
  have hbi_0 : BrownianIntegrable ℱ P (fun s ω' ↦ (Ioi x).indicator (1 : ℝ → ℝ) (W s ω')) :=
    brownianIntegrable_of_measurable_bdd hWp (measurable_const.indicator measurableSet_Ioi)
      (C := 1) fun y ↦ by by_cases hy : y ∈ Ioi x <;> simp [hy]
  have hbi_sub : BrownianIntegrable ℱ P
      (fun s ω' ↦ tanakaDeriv ε (W s ω' - x) - (Ioi x).indicator 1 (W s ω')) := by
    have hadd := hbi_ε.add (hbi_0.const_mul (-1))
    convert hadd using 1
    ext s ω'; ring
  let D : Ω → ℝ := fun ω ↦
    2 * (tanakaPosApprox ε (W t ω - x) - max (W t ω - x) 0) -
      2 * (tanakaPosApprox ε (-x) - max (-x) 0)
  let M : Ω → ℝ := hWf.itoIntegral
    (fun s ω' ↦ tanakaDeriv ε (W s ω' - x) - (Ioi x).indicator 1 (W s ω')) t
  have hD_bdd : ∀ ω, |D ω| ≤ 4 * ε := fun ω ↦ by
    dsimp [D]
    have h1 := abs_tanakaPosApprox_sub_max_le hε (W t ω - x)
    have h2 := abs_tanakaPosApprox_sub_max_le hε (-x)
    calc |2 * (tanakaPosApprox ε (W t ω - x) - max (W t ω - x) 0) -
            2 * (tanakaPosApprox ε (-x) - max (-x) 0)|
        ≤ |2 * (tanakaPosApprox ε (W t ω - x) - max (W t ω - x) 0)| +
            |2 * (tanakaPosApprox ε (-x) - max (-x) 0)| := abs_sub _ _
      _ = 2 * |tanakaPosApprox ε (W t ω - x) - max (W t ω - x) 0| +
            2 * |tanakaPosApprox ε (-x) - max (-x) 0| := by simp [abs_mul]
      _ ≤ 2 * ε + 2 * ε := by linarith
      _ = 4 * ε := by ring
  have hD_meas : AEStronglyMeasurable D P := by
    have hmW : Measurable (W t) := hWp.stronglyAdapted t |>.mono (ℱ.le t) |>.measurable
    have hc1 : Continuous (fun y : ℝ ↦ 2 * (tanakaPosApprox ε (y - x) - max (y - x) 0) -
        2 * (tanakaPosApprox ε (-x) - max (-x) 0)) := by
      have hcp := (contDiff_two_tanakaPosApprox hε).continuous
      continuity
    exact (hc1.measurable.comp hmW).aestronglyMeasurable
  have hD_sq_int : Integrable (fun ω ↦ (D ω) ^ 2) P :=
    Integrable.of_bound (hD_meas.pow 2) ((4 * ε) ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 2)
  have hM_lp : MemLp M 2 P :=
    hWf.memLp_itoIntegral (.of_forall hW_cont) hbi_sub t
  have hM_sq_int : Integrable (fun ω ↦ (M ω) ^ 2) P := hM_lp.integrable_sq
  have hae : (fun ω ↦ (tanakaSmoothOcc W ε x t ω - tanakaPreLocalTime hWf x t ω) ^ 2) =ᵐ[P]
      fun ω ↦ (D ω - 2 * M ω) ^ 2 := by
    filter_upwards [tanakaSmoothOcc_ae_eq_ito hWf hW_cont hW_zero hWp hε x t,
      (hWf.itoIntegral_sub_indist (.of_forall hW_cont) hbi_ε hbi_0).ae_eq_eval t] with ω hocc hsub
    have hsub' : M ω = hWf.itoIntegral (fun s ω' ↦ tanakaDeriv ε (W s ω' - x)) t ω -
        hWf.itoIntegral (fun s ω' ↦ (Ioi x).indicator 1 (W s ω')) t ω := hsub
    unfold tanakaPreLocalTime
    rw [hocc, hsub']
    dsimp [D]
    ring
  have hpoint : ∀ ω, (D ω - 2 * M ω) ^ 2 ≤ 2 * (D ω) ^ 2 + 8 * (M ω) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (D ω + 2 * M ω)]
  have hdom_int : Integrable (fun ω ↦ 2 * (D ω) ^ 2 + 8 * (M ω) ^ 2) P :=
    (hD_sq_int.const_mul 2).add (hM_sq_int.const_mul 8)
  have hsub_int : Integrable (fun ω ↦ (D ω - 2 * M ω) ^ 2) P :=
    hdom_int.mono' ((hD_meas.sub (hM_lp.aestronglyMeasurable.const_mul 2)).pow 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpoint ω)
  refine ⟨hsub_int.congr hae.symm, ?_⟩
  calc ∫ ω, (tanakaSmoothOcc W ε x t ω - tanakaPreLocalTime hWf x t ω) ^ 2 ∂P
      = ∫ ω, (D ω - 2 * M ω) ^ 2 ∂P := integral_congr_ae hae
    _ ≤ ∫ ω, (2 * (D ω) ^ 2 + 8 * (M ω) ^ 2) ∂P := integral_mono hsub_int hdom_int hpoint
    _ = 2 * (∫ ω, (D ω) ^ 2 ∂P) + 8 * (∫ ω, (M ω) ^ 2 ∂P) := by
        rw [integral_add (hD_sq_int.const_mul 2) (hM_sq_int.const_mul 8),
          integral_const_mul, integral_const_mul]
    _ ≤ 32 * ε ^ 2 + 8 * ∫ p, (tanakaDeriv ε (W p.1 p.2 - x) -
          (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P) := by
        have hD_int_le : ∫ ω, (D ω) ^ 2 ∂P ≤ 16 * ε ^ 2 := by
          calc ∫ ω, (D ω) ^ 2 ∂P
              ≤ ∫ _ : Ω, (4 * ε) ^ 2 ∂P :=
                integral_mono hD_sq_int (integrable_const _) fun ω ↦ by
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) (hD_bdd ω) 2
            _ = 16 * ε ^ 2 := by simp; ring
        have hM_iso := hWf.integral_sq_itoIntegral (.of_forall hW_cont) hbi_sub t
        dsimp [M]
        rw [hM_iso]
        linarith

/-- Dyadic `L²(P)` convergence `tanakaSmoothOcc W (2⁻¹ ^ n) x t → tanakaPreLocalTime hWf x t`. -/
theorem tendsto_integral_sq_tanakaSmoothOcc_dyadic {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_zero : ∀ ω, W 0 ω = 0) (hWp : IsStronglyPredictable ℱ W)
    (x : ℝ) (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ ∫ ω, (tanakaSmoothOcc W ((2 : ℝ)⁻¹ ^ n) x t ω -
      tanakaPreLocalTime hWf x t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  have hε_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hprod_lim : Tendsto (fun n : ℕ ↦ ∫ p, (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
      (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hsmW : StronglyMeasurable (Function.uncurry W) := hWp.mono ℱ.predictable_le_prod
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
          (Ioi x).indicator 1 (W p.1 p.2)) ^ 2) ((timeMeasure t).prod P) := by
      have hm1 : Measurable (fun y : ℝ ↦ (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (y - x) -
          (Ioi x).indicator 1 y) ^ 2) :=
        ((((contDiff_one_tanakaDeriv (hε_pos n)).continuous.comp
          (continuous_id.sub continuous_const)).measurable).sub
          (measurable_const.indicator measurableSet_Ioi)).pow_const 2
      exact (hm1.comp hsmW.measurable).aestronglyMeasurable
    have hbdd (n : ℕ) : ∀ᵐ p ∂((timeMeasure t).prod P),
        ‖(tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
          (Ioi x).indicator 1 (W p.1 p.2)) ^ 2‖ ≤ (1 : ℝ) := .of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hm := tanakaDeriv_mem_Icc (hε_pos n) (W p.1 p.2 - x)
      by_cases hy : W p.1 p.2 ∈ Ioi x
      · simp only [indicator_of_mem hy, Pi.one_apply]
        nlinarith [hm.1, hm.2]
      · simp only [indicator_of_notMem hy]
        nlinarith [hm.1, hm.2]
    have hpt : ∀ᵐ p ∂((timeMeasure t).prod P),
        Tendsto (fun n : ℕ ↦ (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
          (Ioi x).indicator 1 (W p.1 p.2)) ^ 2) atTop (𝓝 0) := .of_forall fun p ↦ by
      have hind_eq : (Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (W p.1 p.2 - x) =
          (Ioi x).indicator 1 (W p.1 p.2) := by
        by_cases hy : x < W p.1 p.2
        · have hy0 : 0 < W p.1 p.2 - x := sub_pos.mpr hy
          simp [mem_Ioi.mpr hy, mem_Ioi.mpr hy0]
        · have hy0 : ¬ 0 < W p.1 p.2 - x := fun h ↦ hy (sub_pos.mp h)
          simp [hy, hy0]
      simp_rw [← hind_eq]
      let c : ℝ := (Ioi (0 : ℝ)).indicator 1 (W p.1 p.2 - x)
      have hlim : Tendsto (fun n : ℕ ↦ (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) - c) ^ 2)
          atTop (𝓝 ((c - c) ^ 2)) :=
        ((tendsto_tanakaDeriv_dyadic (W p.1 p.2 - x)).sub tendsto_const_nhds).pow 2
      simpa [c] using hlim
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hmeas
      (integrable_const 1) hbdd hpt
  have hupper : Tendsto (fun n : ℕ ↦ 32 * ((2 : ℝ)⁻¹ ^ n) ^ 2 +
      8 * ∫ p, (tanakaDeriv ((2 : ℝ)⁻¹ ^ n) (W p.1 p.2 - x) -
        (Ioi x).indicator 1 (W p.1 p.2)) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using ((hpow.pow 2).const_mul 32).add (hprod_lim.const_mul 8)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ (integral_sq_tanakaSmoothOcc_sub_le hWf hW_cont hW_zero hWp (hε_pos n) x t).2)

end RawTanaka

/-! ### 3. Three-Increment Gaussian Occupation-Cube Estimate -/

section GaussianOccupationCube

private lemma gaussianPDFReal_zero_le_inv_sqrt {v : ℝ≥0} (hv : 0 < v) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (v : ℝ))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hsqrt_le : Real.sqrt (v : ℝ) ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hinv_le : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤ (Real.sqrt (v : ℝ))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hv_pos) hsqrt_le
  have hexp_le : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  calc (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
      ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ ≤ (Real.sqrt (v : ℝ))⁻¹ := by linarith

private lemma gaussianReal_preimage_add_Ioc_le {v : ℝ≥0} (hv : 0 < v) (w : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    gaussianReal 0 v {z : ℝ | w + z ∈ Ioc a b} ≤
      ENNReal.ofReal ((b - a) / Real.sqrt (v : ℝ)) := by
  have hset : {z : ℝ | w + z ∈ Ioc a b} = Ioc (a - w) (b - w) := by
    ext z; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hset, gaussianReal_apply_eq_integral 0 hv.ne']
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 v) (Ioc (a - w) (b - w)) volume := by
    refine Integrable.mono'
      (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (Real.sqrt v)⁻¹))
      (measurable_gaussianPDFReal 0 v).aestronglyMeasurable ?_
    exact .of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 v z)]
      exact gaussianPDFReal_zero_le_inv_sqrt hv z
  calc ∫ z in Ioc (a - w) (b - w), gaussianPDFReal 0 v z
      ≤ ∫ _ in Ioc (a - w) (b - w), (Real.sqrt (v : ℝ))⁻¹ :=
        setIntegral_mono hint_pdf (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (gaussianPDFReal_zero_le_inv_sqrt hv)
    _ = (b - a) / Real.sqrt (v : ℝ) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private lemma lintegral_mul_indicator_add_le_of_indepFun
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {f : α → ℝ≥0∞} {g : α → ℝ} {Z : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hf : Measurable f) (hg : Measurable g) (hU : Measurable U)
    (hZ : HasLaw Z (gaussianReal 0 v) P) (hind : IndepFun U Z P) {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ ω, f (U ω) * (Ioc a b).indicator 1 (g (U ω) + Z ω) ∂P ≤
      ENNReal.ofReal ((b - a) / Real.sqrt (v : ℝ)) * ∫⁻ ω, f (U ω) ∂P := by
  have hmZ : AEMeasurable Z P := hZ.aemeasurable
  have hprod : P.map (fun ω ↦ (U ω, Z ω)) = (P.map U).prod (gaussianReal 0 v) := by
    rw [← hZ.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hmZ).mp hind
  let Φ : α × ℝ → ℝ≥0∞ := fun p ↦ f p.1 * (Ioc a b).indicator 1 (g p.1 + p.2)
  have hΦ : Measurable Φ :=
    (hf.comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioc).comp
        ((hg.comp measurable_fst).add measurable_snd))
  have hlhs : ∫⁻ ω, Φ (U ω, Z ω) ∂P = ∫⁻ p, Φ p ∂((P.map U).prod (gaussianReal 0 v)) := by
    rw [← hprod, lintegral_map' hΦ.aemeasurable (hU.aemeasurable.prodMk hmZ)]
  rw [show (fun ω ↦ f (U ω) * (Ioc a b).indicator 1 (g (U ω) + Z ω)) = fun ω ↦ Φ (U ω, Z ω) from
    rfl, hlhs, lintegral_prod _ hΦ.aemeasurable]
  have hinner : ∀ u : α, ∫⁻ z, Φ (u, z) ∂(gaussianReal 0 v) ≤
      f u * ENNReal.ofReal ((b - a) / Real.sqrt (v : ℝ)) := fun u ↦ by
    dsimp [Φ]
    have hm_ind : Measurable (fun z : ℝ ↦ (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) (g u + z)) :=
      (measurable_const.indicator measurableSet_Ioc).comp (measurable_const.add measurable_id)
    rw [lintegral_const_mul _ hm_ind]
    gcongr
    have hind_eq : (fun z : ℝ ↦ (Ioc a b).indicator (1 : ℝ → ℝ≥0∞) (g u + z)) =
        {z : ℝ | g u + z ∈ Ioc a b}.indicator 1 := by
      ext z
      by_cases h : g u + z ∈ Ioc a b
      · have h' : z ∈ {z : ℝ | g u + z ∈ Ioc a b} := h
        rw [indicator_of_mem h, indicator_of_mem h']; rfl
      · have h' : z ∉ {z : ℝ | g u + z ∈ Ioc a b} := h
        rw [indicator_of_notMem h, indicator_of_notMem h']
    have hms : MeasurableSet {z : ℝ | g u + z ∈ Ioc a b} :=
      measurableSet_Ioc.preimage (measurable_const.add measurable_id)
    rw [hind_eq, lintegral_indicator_one hms]
    exact gaussianReal_preimage_add_Ioc_le hv (g u) hab
  calc ∫⁻ u, ∫⁻ z, Φ (u, z) ∂gaussianReal 0 v ∂P.map U
      ≤ ∫⁻ u, f u * ENNReal.ofReal ((b - a) / Real.sqrt (v : ℝ)) ∂P.map U :=
        lintegral_mono hinner
    _ = ENNReal.ofReal ((b - a) / Real.sqrt (v : ℝ)) * ∫⁻ u, f u ∂P.map U := by
        rw [lintegral_mul_const _ hf, mul_comm]
    _ = ENNReal.ofReal ((b - a) / Real.sqrt (v : ℝ)) * ∫⁻ ω, f (U ω) ∂P := by
        rw [lintegral_map hf hU]

private lemma lintegral_three_brownian_Ioc_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) (hW_meas : ∀ t, Measurable (W t))
    {s₀ s₁ s₂ : ℝ≥0} (hs₀ : 0 < s₀) (hs₀₁ : s₀ < s₁) (hs₁₂ : s₁ < s₂)
    {a b : ℝ} (hab : a ≤ b) :
    ∫⁻ ω, (Ioc a b).indicator 1 (W s₀ ω) * (Ioc a b).indicator 1 (W s₁ ω) *
        (Ioc a b).indicator 1 (W s₂ ω) ∂P ≤
      ENNReal.ofReal ((b - a) ^ 3) *
        ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
        ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ)) *
        ENNReal.ofReal (1 / Real.sqrt ((s₂ - s₁ : ℝ≥0) : ℝ)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let J : ℝ → ℝ≥0∞ := (Ioc a b).indicator 1
  have hJ : Measurable J := measurable_const.indicator measurableSet_Ioc
  have hind₂ : IndepFun (fun ω ↦ (W s₀ ω, W s₁ ω)) (fun ω ↦ W s₂ ω - W s₁ ω) P := by
    have hsh := (hW.indepFun_shift s₁).symm
    let p₁ : (Iic s₁ → ℝ) → ℝ × ℝ := fun γ ↦ (γ ⟨s₀, hs₀₁.le⟩, γ ⟨s₁, le_rfl⟩)
    let p₂ : (ℝ≥0 → ℝ) → ℝ := fun γ ↦ γ (s₂ - s₁)
    have hcomp := hsh.comp (by fun_prop : Measurable p₁) (measurable_pi_apply (s₂ - s₁))
    have heq₁ : p₁ ∘ (fun ω (t : Iic s₁) ↦ W t.1 ω) = fun ω ↦ (W s₀ ω, W s₁ ω) := rfl
    have heq₂ : p₂ ∘ (fun ω t ↦ W (s₁ + t) ω - W s₁ ω) = fun ω ↦ W s₂ ω - W s₁ ω := by
      ext ω; dsimp [p₂]; rw [add_tsub_cancel_of_le hs₁₂.le]
    rwa [heq₁, heq₂] at hcomp
  have hstep₂ := lintegral_mul_indicator_add_le_of_indepFun (hv := tsub_pos_of_lt hs₁₂)
    (f := fun p : ℝ × ℝ ↦ J p.1 * J p.2) (g := Prod.snd)
    ((hJ.comp measurable_fst).mul (hJ.comp measurable_snd)) measurable_snd
    ((hW_meas s₀).prodMk (hW_meas s₁)) (hW.hasLaw_sub_of_le hs₁₂.le) hind₂ hab
  have hrw₂ : (fun ω ↦ J (W s₀ ω) * J (W s₁ ω) * J (W s₂ ω)) =
      fun ω ↦ (J (W s₀ ω) * J (W s₁ ω)) * (Ioc a b).indicator 1 (W s₁ ω + (W s₂ ω - W s₁ ω)) := by
    ext ω; simp [J]
  have hind₁ : IndepFun (W s₀) (fun ω ↦ W s₁ ω - W s₀ ω) P := by
    have hsh := (hW.indepFun_shift s₀).symm
    let p₁ : (Iic s₀ → ℝ) → ℝ := fun γ ↦ γ ⟨s₀, le_rfl⟩
    let p₂ : (ℝ≥0 → ℝ) → ℝ := fun γ ↦ γ (s₁ - s₀)
    have hcomp := hsh.comp (measurable_pi_apply ⟨s₀, le_rfl⟩) (measurable_pi_apply (s₁ - s₀))
    have heq₁ : p₁ ∘ (fun ω (t : Iic s₀) ↦ W t.1 ω) = W s₀ := rfl
    have heq₂ : p₂ ∘ (fun ω t ↦ W (s₀ + t) ω - W s₀ ω) = fun ω ↦ W s₁ ω - W s₀ ω := by
      ext ω; dsimp [p₂]; rw [add_tsub_cancel_of_le hs₀₁.le]
    rwa [heq₁, heq₂] at hcomp
  have hstep₁ := lintegral_mul_indicator_add_le_of_indepFun (hv := tsub_pos_of_lt hs₀₁)
    (f := J) (g := id) hJ measurable_id (hW_meas s₀) (hW.hasLaw_sub_of_le hs₀₁.le) hind₁ hab
  have hrw₁ : (fun ω ↦ J (W s₀ ω) * J (W s₁ ω)) =
      fun ω ↦ J (W s₀ ω) * (Ioc a b).indicator 1 (W s₀ ω + (W s₁ ω - W s₀ ω)) := by
    ext ω; simp [J]
  have hstep₀ : ∫⁻ ω, J (W s₀ ω) ∂P ≤ ENNReal.ofReal ((b - a) / Real.sqrt (s₀ : ℝ)) := by
    have hlaw₀ := hW.hasLaw_eval s₀
    have heq₀ : ∫⁻ ω, J (W s₀ ω) ∂P = ∫⁻ z, J z ∂(gaussianReal 0 s₀) := by
      rw [← hlaw₀.map_eq, lintegral_map hJ (hW_meas s₀)]
    rw [heq₀]; dsimp [J]; rw [lintegral_indicator_one measurableSet_Ioc]
    have h0_eq : {z : ℝ | (0 : ℝ) + z ∈ Ioc a b} = Ioc a b := by ext z; simp
    simpa only [h0_eq] using gaussianReal_preimage_add_Ioc_le hs₀ 0 hab
  have h10 : ∫⁻ ω, J (W s₀ ω) * J (W s₁ ω) ∂P ≤
      ENNReal.ofReal ((b - a) / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ)) *
        ENNReal.ofReal ((b - a) / Real.sqrt (s₀ : ℝ)) := by
    rw [hrw₁]; refine hstep₁.trans ?_; gcongr
  have h210 : ∫⁻ ω, J (W s₀ ω) * J (W s₁ ω) * J (W s₂ ω) ∂P ≤
      ENNReal.ofReal ((b - a) / Real.sqrt ((s₂ - s₁ : ℝ≥0) : ℝ)) *
        (ENNReal.ofReal ((b - a) / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ)) *
          ENNReal.ofReal ((b - a) / Real.sqrt (s₀ : ℝ))) := by
    rw [hrw₂]; refine hstep₂.trans ?_; gcongr
  refine h210.trans_eq ?_
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma lintegral_inv_sqrt_Ioo_le (u T : ℝ≥0) :
    ∫⁻ s in Ioo u T, ENNReal.ofReal (1 / Real.sqrt ((s - u : ℝ≥0) : ℝ)) ∂nnvolume ≤
      ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) := by
  have hmap_meas : (nnvolume.restrict (Ioo u T)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Ioo (u : ℝ) (T : ℝ)) := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply NNReal.continuous_coe.measurable hs,
      Measure.restrict_apply (hs.preimage NNReal.continuous_coe.measurable),
      Measure.restrict_apply hs, nnvolume_def,
      (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply]
    congr 1; ext x; simp only [mem_image, mem_inter_iff, mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨r, ⟨hrx, hru, hrT⟩, rfl⟩; exact ⟨hrx, hru, hrT⟩
    · rintro ⟨hx, hxu, hxT⟩
      exact ⟨⟨x, (u.coe_nonneg).trans hxu.le⟩, ⟨hx, hxu, hxT⟩, rfl⟩
  have hmap : ∫⁻ s in Ioo u T, ENNReal.ofReal (1 / Real.sqrt ((s - u : ℝ≥0) : ℝ)) ∂nnvolume =
      ∫⁻ x in Ioo (u : ℝ) (T : ℝ), ENNReal.ofReal (1 / Real.sqrt (x - (u : ℝ))) ∂volume := by
    have hm : Measurable (fun x : ℝ ↦ ENNReal.ofReal (1 / Real.sqrt (x - (u : ℝ)))) :=
      (measurable_const.div ((measurable_id.sub measurable_const).sqrt)).ennreal_ofReal
    rw [← hmap_meas, lintegral_map hm NNReal.continuous_coe.measurable]
    exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [NNReal.coe_sub hs.1.le]
  rw [hmap]
  rcases le_or_gt (T : ℝ) (u : ℝ) with hTu | huT
  · rw [Ioo_eq_empty (not_lt.mpr hTu), Measure.restrict_empty, lintegral_zero_measure]
    exact zero_le
  · let a_n : ℕ → ℝ := fun n ↦ (u : ℝ) + ((T : ℝ) - u) / ((n : ℝ) + 2)
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n x ↦
      (Ico (a_n n) (T : ℝ)).indicator (fun y ↦ ENNReal.ofReal (1 / Real.sqrt (y - (u : ℝ)))) x
    have hfn_meas (n : ℕ) : Measurable (fn n) :=
      ((measurable_const.div ((measurable_id.sub measurable_const).sqrt)).ennreal_ofReal).indicator
        measurableSet_Ico
    have hfn_mono : Monotone fn := fun m n hmn x ↦ by
      dsimp [fn, a_n]
      refine indicator_le_indicator_of_subset (Ico_subset_Ico_left ?_) (fun _ ↦ zero_le) x
      gcongr
    have hsup : ∀ x ∈ Ioo (u : ℝ) (T : ℝ),
        (⨆ n, fn n x) = ENNReal.ofReal (1 / Real.sqrt (x - (u : ℝ))) := fun x hx ↦ by
      refine le_antisymm (iSup_le fun n ↦ indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le)) ?_
      have hlim : Tendsto a_n atTop (𝓝 (u : ℝ)) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((T : ℝ) - u) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa [div_eq_mul_inv] using this.const_mul ((T : ℝ) - u)
        simpa [a_n] using tendsto_const_nhds.add h0
      obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 x hx.1).exists
      refine le_iSup_of_le n ?_
      have hmem : x ∈ Ico (a_n n) (T : ℝ) := ⟨hn.le, hx.2⟩
      simp [fn, hmem]
    have hlhs : ∫⁻ x in Ioo (u : ℝ) (T : ℝ),
        ENNReal.ofReal (1 / Real.sqrt (x - (u : ℝ))) ∂volume = ⨆ n, ∫⁻ x, fn n x ∂volume := by
      rw [← lintegral_iSup hfn_meas hfn_mono, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo (u : ℝ) (T : ℝ)
      · rw [indicator_of_mem hx, ← hsup x hx]
      · rw [indicator_of_notMem hx]
        have h0 : ∀ n, fn n x = (0 : ℝ≥0∞) := fun n ↦ by
          dsimp only [fn]
          refine indicator_of_notMem (fun hm ↦ ?_) _
          rw [mem_Ico] at hm
          have hpos : 0 < ((T : ℝ) - u) / ((n : ℝ) + 2) :=
            div_pos (sub_pos.mpr huT) (by positivity)
          exact hx ⟨by dsimp [a_n] at hm; linarith [hm.1], hm.2⟩
        exact le_antisymm zero_le (iSup_le fun n ↦ (h0 n).le)
    rw [hlhs]
    refine iSup_le fun n ↦ ?_
    have han_lt : a_n n < (T : ℝ) := by
      dsimp [a_n]
      have hdiv_lt : ((T : ℝ) - u) / ((n : ℝ) + 2) < (T : ℝ) - u :=
        div_lt_self (sub_pos.mpr huT) (by linarith)
      linarith
    have hcont : ContinuousOn (fun y : ℝ ↦ 1 / Real.sqrt (y - (u : ℝ))) (Icc (a_n n) (T : ℝ)) := by
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_id.sub continuousOn_const).sqrt) fun y hy ↦ ?_
      have hpos : 0 < ((T : ℝ) - u) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr huT) (by positivity)
      exact (Real.sqrt_pos.mpr (by dsimp [a_n] at hy; linarith [hy.1])).ne'
    have hderiv : ∀ y ∈ uIcc (a_n n) (T : ℝ),
        HasDerivAt (fun y : ℝ ↦ 2 * Real.sqrt (y - (u : ℝ))) (1 / Real.sqrt (y - (u : ℝ))) y := by
      rw [uIcc_of_le han_lt.le]
      intro y hy
      have hpos : 0 < ((T : ℝ) - u) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr huT) (by positivity)
      have hy_pos : 0 < y - (u : ℝ) := by dsimp [a_n] at hy; linarith [hy.1]
      have hsub : HasDerivAt (fun z : ℝ ↦ z - (u : ℝ)) 1 y :=
        (hasDerivAt_id y).sub_const (u : ℝ)
      have hd : HasDerivAt (fun z : ℝ ↦ 2 * Real.sqrt (z - (u : ℝ)))
          (2 * (1 / (2 * Real.sqrt (y - (u : ℝ))) * 1)) y := by
        simpa [Function.comp] using ((Real.hasDerivAt_sqrt hy_pos.ne').comp y hsub).const_mul 2
      refine hd.congr_deriv ?_
      field_simp [(Real.sqrt_pos.mpr hy_pos).ne']
    have hint_on : IntegrableOn (fun y : ℝ ↦ 1 / Real.sqrt (y - (u : ℝ)))
        (Icc (a_n n) (T : ℝ)) volume := hcont.integrableOn_compact isCompact_Icc
    have hftc : ∫ y in (a_n n)..(T : ℝ), (1 / Real.sqrt (y - (u : ℝ))) =
        2 * Real.sqrt ((T : ℝ) - u) - 2 * Real.sqrt (a_n n - u) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (intervalIntegrable_iff_integrableOn_Icc_of_le han_lt.le |>.mpr hint_on)
    have hl_eq : ∫⁻ x, fn n x ∂volume =
        ENNReal.ofReal (∫ y in (a_n n)..(T : ℝ), (1 / Real.sqrt (y - (u : ℝ)))) := by
      dsimp [fn]
      rw [lintegral_indicator measurableSet_Ico, restrict_Ico_eq_restrict_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal (hint_on.mono_set Ioc_subset_Icc_self)
          (.of_forall fun _ ↦ by positivity),
        intervalIntegral.integral_of_le han_lt.le]
    rw [hl_eq, hftc]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : Real.sqrt ((T : ℝ) - u) ≤ Real.sqrt (T : ℝ) :=
      Real.sqrt_le_sqrt (sub_le_self _ u.coe_nonneg)
    have h2 : 0 ≤ Real.sqrt (a_n n - u) := Real.sqrt_nonneg _
    linarith

private lemma lintegral_cube_eq_six_ordered {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ) (T : ℝ≥0) :
    (∫⁻ s in Ioc 0 T, φ s ∂nnvolume) ^ 3 =
      6 * ∫⁻ s₀ in Ioo 0 T, φ s₀ *
        (∫⁻ s₁ in Ioo s₀ T, φ s₁ *
          (∫⁻ s₂ in Ioo s₁ T, φ s₂ ∂nnvolume) ∂nnvolume) ∂nnvolume := by
  let μ : Measure ℝ≥0 := nnvolume.restrict (Ioc 0 T)
  have hatom : NullSingletonClass μ := ⟨fun x ↦ by
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    exact measure_mono_null inter_subset_left (measure_singleton x)⟩
  have hIoo_eq (u : ℝ≥0) : nnvolume.restrict (Ioo u T) = μ.restrict (Ioi u) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, restrict_Ioo_eq_restrict_Ioc]
    congr 1; ext s; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (zero_le : 0 ≤ u).trans_lt h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hsq : ∀ (ν : Measure ℝ≥0) [SFinite ν] [NullSingletonClass ν],
      (∫⁻ s, φ s ∂ν) ^ 2 = 2 * ∫⁻ s₀, φ s₀ * (∫⁻ s₁ in Ioi s₀, φ s₁ ∂ν) ∂ν := by
    intro ν _ _
    have hprod : (∫⁻ s, φ s ∂ν) * (∫⁻ s, φ s ∂ν) =
        ∫⁻ s₀, (∫⁻ s₁, φ s₀ * φ s₁ ∂ν) ∂ν := by
      simp_rw [lintegral_const_mul _ hφ, lintegral_mul_const _ hφ]
    rw [sq, hprod]
    have hsplit : ∀ s₀, ∫⁻ s₁, φ s₀ * φ s₁ ∂ν =
        (∫⁻ s₁ in Ioi s₀, φ s₀ * φ s₁ ∂ν) + (∫⁻ s₁ in Iio s₀, φ s₀ * φ s₁ ∂ν) := fun s₀ ↦ by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio,
        ← lintegral_add_left ((hφ.const_mul _).indicator measurableSet_Ioi)]
      have h0 : ν {s₀} = 0 := measure_singleton s₀
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr h0] with s₁ hs₁
      change s₁ ≠ s₀ at hs₁
      rcases lt_or_gt_of_ne hs₁ with hlt | hgt
      · rw [indicator_of_notMem (not_lt.mpr hlt.le), indicator_of_mem hlt, zero_add]
      · rw [indicator_of_mem hgt, indicator_of_notMem (not_lt.mpr hgt.le), add_zero]
    simp_rw [hsplit]
    have hm_gt : Measurable (fun s₀ : ℝ≥0 ↦ ∫⁻ s₁ in Ioi s₀, φ s₁ ∂ν) :=
      Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ioi_subset_Ioi h)
    rw [lintegral_add_left (by
      simp_rw [lintegral_const_mul _ hφ]
      exact hφ.mul hm_gt)]
    have hswap : (∫⁻ s₀, ∫⁻ s₁ in Iio s₀, φ s₀ * φ s₁ ∂ν ∂ν) =
        ∫⁻ s₀, ∫⁻ s₁ in Ioi s₀, φ s₀ * φ s₁ ∂ν ∂ν := by
      simp_rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
      have hm_pair : Measurable
          (Function.uncurry fun s₀ s₁ : ℝ≥0 ↦ (Iio s₀).indicator (fun s ↦ φ s₀ * φ s) s₁) := by
        have hm' : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦
            if p.2 < p.1 then φ p.1 * φ p.2 else 0) :=
          Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
            ((hφ.comp measurable_fst).mul (hφ.comp measurable_snd)) measurable_const
        have heq_p : (Function.uncurry fun s₀ s₁ : ℝ≥0 ↦
            (Iio s₀).indicator (fun s ↦ φ s₀ * φ s) s₁) =
            fun p : ℝ≥0 × ℝ≥0 ↦ if p.2 < p.1 then φ p.1 * φ p.2 else 0 := funext fun p ↦ by
          dsimp [Function.uncurry]
          by_cases h : p.2 < p.1
          · rw [indicator_of_mem (show p.2 ∈ Iio p.1 from h), ite_eq_left h]
          · rw [indicator_of_notMem (show p.2 ∉ Iio p.1 from h), ite_eq_right h]
        rwa [heq_p]
      rw [lintegral_lintegral_swap hm_pair.aemeasurable]
      refine lintegral_congr fun s₁ ↦ lintegral_congr fun s₀ ↦ ?_
      by_cases h : s₁ < s₀
      · rw [indicator_of_mem (show s₀ ∈ Ioi s₁ from h),
          indicator_of_mem (show s₁ ∈ Iio s₀ from h), mul_comm]
      · rw [indicator_of_notMem (show s₀ ∉ Ioi s₁ from h),
          indicator_of_notMem (show s₁ ∉ Iio s₀ from h)]
    rw [hswap, ← two_mul]
    congr 1; refine lintegral_congr fun s₀ ↦ lintegral_const_mul _ hφ
  have hcube : (∫⁻ s, φ s ∂μ) ^ 3 =
      3 * ∫⁻ s₀, φ s₀ * (∫⁻ s in Ioi s₀, φ s ∂μ) ^ 2 ∂μ := by
    have h3 : (∫⁻ s, φ s ∂μ) ^ 3 = ∫⁻ a, ∫⁻ b, ∫⁻ c, φ a * φ b * φ c ∂μ ∂μ ∂μ := by
      simp_rw [lintegral_const_mul _ hφ, mul_assoc,
        lintegral_const_mul _ (show Measurable (fun b ↦ φ b * ∫⁻ c, φ c ∂μ) from
          hφ.mul measurable_const),
        lintegral_mul_const _ hφ]
      rw [pow_succ, sq, mul_assoc]
    rw [h3]
    let f1 : (ℝ≥0 × ℝ≥0) × ℝ≥0 → ℝ≥0∞ := fun p ↦
      if p.1.1 < p.1.2 ∧ p.1.1 < p.2 then φ p.1.1 * φ p.1.2 * φ p.2 else 0
    let f2 : (ℝ≥0 × ℝ≥0) × ℝ≥0 → ℝ≥0∞ := fun p ↦
      if p.1.2 < p.1.1 ∧ p.1.2 < p.2 then φ p.1.1 * φ p.1.2 * φ p.2 else 0
    let f3 : (ℝ≥0 × ℝ≥0) × ℝ≥0 → ℝ≥0∞ := fun p ↦
      if p.2 < p.1.1 ∧ p.2 < p.1.2 then φ p.1.1 * φ p.1.2 * φ p.2 else 0
    let f0 : (ℝ≥0 × ℝ≥0) × ℝ≥0 → ℝ≥0∞ := fun p ↦ φ p.1.1 * φ p.1.2 * φ p.2
    have hm0 : Measurable f0 :=
      ((hφ.comp (measurable_fst.comp measurable_fst)).mul
        (hφ.comp (measurable_snd.comp measurable_fst))).mul (hφ.comp measurable_snd)
    have hm1 : Measurable f1 :=
      Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst)
          (measurable_snd.comp measurable_fst)).inter
        (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd)) hm0 measurable_const
    have hm2 : Measurable f2 :=
      Measurable.ite ((measurableSet_lt (measurable_snd.comp measurable_fst)
          (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt (measurable_snd.comp measurable_fst) measurable_snd)) hm0 measurable_const
    have hm3 : Measurable f3 :=
      Measurable.ite ((measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))) hm0 measurable_const
    have hpart : ∫⁻ a, ∫⁻ b, ∫⁻ c, φ a * φ b * φ c ∂μ ∂μ ∂μ =
        (∫⁻ a, ∫⁻ b, ∫⁻ c, f1 ((a, b), c) ∂μ ∂μ ∂μ) +
        (∫⁻ a, ∫⁻ b, ∫⁻ c, f2 ((a, b), c) ∂μ ∂μ ∂μ) +
        (∫⁻ a, ∫⁻ b, ∫⁻ c, f3 ((a, b), c) ∂μ ∂μ ∂μ) := by
      have h_iter (g : (ℝ≥0 × ℝ≥0) × ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
          ∫⁻ a, ∫⁻ b, ∫⁻ c, g ((a, b), c) ∂μ ∂μ ∂μ = ∫⁻ p, g p ∂((μ.prod μ).prod μ) := by
        rw [lintegral_prod _ hg.aemeasurable,
          lintegral_prod _ (hg.lintegral_prod_right').aemeasurable]
      rw [h_iter f0 hm0, h_iter f1 hm1, h_iter f2 hm2, h_iter f3 hm3,
        ← lintegral_add_left hm1,
        ← lintegral_add_left (show Measurable (fun p ↦ f1 p + f2 p) from hm1.add hm2)]
      refine lintegral_congr_ae ?_
      have hnull1 : (μ.prod μ).prod μ {p | p.1.1 = p.1.2} = 0 := by
        have hms1 : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × ℝ≥0 | p.1.1 = p.1.2} :=
          measurableSet_eq_fun (measurable_fst.comp measurable_fst)
            (measurable_snd.comp measurable_fst)
        rw [Measure.prod_apply hms1]
        have hsec : ∀ q : ℝ≥0 × ℝ≥0,
            μ (Prod.mk q ⁻¹' {p : (ℝ≥0 × ℝ≥0) × ℝ≥0 | p.1.1 = p.1.2}) =
              if q.1 = q.2 then μ univ else 0 := fun q ↦ by
          by_cases h : q.1 = q.2 <;> simp [h]
        simp_rw [hsec]
        rw [lintegral_prod _ (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
          measurable_const measurable_const).aemeasurable]
        have hinner : ∀ a, ∫⁻ b, (if a = b then μ univ else 0) ∂μ = 0 := fun a ↦ by
          have hi : (fun b ↦ if a = b then μ univ else 0) =
              ({a} : Set ℝ≥0).indicator (fun _ ↦ μ univ) := by
            ext b; by_cases h : a = b <;> simp [h]
          rw [hi, lintegral_indicator_const (measurableSet_singleton a), measure_singleton,
            mul_zero]
        simp_rw [hinner, lintegral_zero]
      have hnull2 : (μ.prod μ).prod μ {p | p.1.1 = p.2 ∨ p.1.2 = p.2} = 0 := by
        have hms2 : MeasurableSet {p : (ℝ≥0 × ℝ≥0) × ℝ≥0 | p.1.1 = p.2 ∨ p.1.2 = p.2} :=
          (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_snd).union
            (measurableSet_eq_fun (measurable_snd.comp measurable_fst) measurable_snd)
        rw [Measure.prod_apply hms2]
        have hinner : ∀ q : ℝ≥0 × ℝ≥0,
            μ (Prod.mk q ⁻¹' {p : (ℝ≥0 × ℝ≥0) × ℝ≥0 | p.1.1 = p.2 ∨ p.1.2 = p.2}) = 0 := fun q ↦ by
          have hi : Prod.mk q ⁻¹' {p : (ℝ≥0 × ℝ≥0) × ℝ≥0 | p.1.1 = p.2 ∨ p.1.2 = p.2} =
              {q.1} ∪ {q.2} := by
            ext c
            exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
          rw [hi]
          exact measure_union_null (measure_singleton q.1) (measure_singleton q.2)
        simp_rw [hinner, lintegral_zero]
      filter_upwards [compl_mem_ae_iff.mpr hnull1, compl_mem_ae_iff.mpr hnull2] with p hp1 hp2
      change p.1.1 ≠ p.1.2 at hp1
      change ¬ (p.1.1 = p.2 ∨ p.1.2 = p.2) at hp2
      push Not at hp2
      dsimp only [f0, f1, f2, f3, Pi.add_apply]
      rcases lt_or_gt_of_ne hp1 with hab | hba <;>
        rcases lt_or_gt_of_ne hp2.1 with hac | hca <;>
        rcases lt_or_gt_of_ne hp2.2 with hbc | hcb
      · simp [hab, hac, not_lt.mpr hab.le, not_lt.mpr hac.le]
      · simp [hab, hac, not_lt.mpr hab.le, not_lt.mpr hac.le]
      · exact absurd (hab.trans hbc) (not_lt.mpr hca.le)
      · simp [hca, hcb, not_lt.mpr hca.le, not_lt.mpr hcb.le]
      · simp [hba, hbc, not_lt.mpr hba.le, not_lt.mpr hbc.le]
      · exact absurd (hba.trans hac) (not_lt.mpr hcb.le)
      · simp [hba, hbc, not_lt.mpr hba.le, not_lt.mpr hbc.le]
      · simp [hca, hcb, not_lt.mpr hca.le, not_lt.mpr hcb.le]
    have ht1 : (∫⁻ a, ∫⁻ b, ∫⁻ c, f1 ((a, b), c) ∂μ ∂μ ∂μ) =
        ∫⁻ a, φ a * (∫⁻ s in Ioi a, φ s ∂μ) ^ 2 ∂μ := by
      refine lintegral_congr fun a ↦ ?_
      have hbc : ∀ b, (∫⁻ c, f1 ((a, b), c) ∂μ) =
          if a < b then φ a * φ b * (∫⁻ c in Ioi a, φ c ∂μ) else 0 := fun b ↦ by
        dsimp only [f1]
        by_cases hab : a < b
        · rw [ite_eq_left hab]
          have hc_eq : (fun c ↦ if a < b ∧ a < c then φ a * φ b * φ c else 0) =
              (Ioi a).indicator (fun c ↦ (φ a * φ b) * φ c) := by
            ext c; by_cases hac : a < c <;> simp [hab, hac]
          rw [hc_eq, lintegral_indicator measurableSet_Ioi, lintegral_const_mul _ hφ]
        · simp [hab]
      simp_rw [hbc]
      let C_a : ℝ≥0∞ := ∫⁻ c in Ioi a, φ c ∂μ
      have hb : (fun b ↦ if a < b then φ a * φ b * C_a else 0) =
          (Ioi a).indicator (fun b ↦ φ a * (φ b * C_a)) := by
        ext b; by_cases hab : a < b <;> simp [hab, mul_assoc]
      rw [hb, lintegral_indicator measurableSet_Ioi,
        lintegral_const_mul _ (show Measurable (fun b ↦ φ b * C_a) from hφ.mul measurable_const),
        lintegral_mul_const _ hφ, sq]
    have ht2 : (∫⁻ a, ∫⁻ b, ∫⁻ c, f2 ((a, b), c) ∂μ ∂μ ∂μ) =
        ∫⁻ a, ∫⁻ b, ∫⁻ c, f1 ((a, b), c) ∂μ ∂μ ∂μ := by
      have hm_u2 : Measurable (Function.uncurry fun a b ↦ ∫⁻ c, f2 ((a, b), c) ∂μ) :=
        hm2.lintegral_prod_right'
      rw [lintegral_lintegral_swap hm_u2.aemeasurable]
      refine lintegral_congr fun b ↦ lintegral_congr fun a ↦ lintegral_congr fun c ↦ ?_
      dsimp only [f1, f2]
      by_cases h : b < a ∧ b < c <;> simp [h, mul_comm (φ a) (φ b)]
    have ht3 : (∫⁻ a, ∫⁻ b, ∫⁻ c, f3 ((a, b), c) ∂μ ∂μ ∂μ) =
        ∫⁻ a, ∫⁻ b, ∫⁻ c, f1 ((a, b), c) ∂μ ∂μ ∂μ := by
      have hswap_inner : ∀ a,
          (∫⁻ b, ∫⁻ c, f3 ((a, b), c) ∂μ ∂μ) = ∫⁻ c, ∫⁻ b, f3 ((a, b), c) ∂μ ∂μ := fun a ↦ by
        have hm_bc : Measurable (Function.uncurry fun b c ↦ f3 ((a, b), c)) :=
          hm3.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact lintegral_lintegral_swap hm_bc.aemeasurable
      simp_rw [hswap_inner]
      have hm_u3 : Measurable (Function.uncurry fun a c ↦ ∫⁻ b, f3 ((a, b), c) ∂μ) :=
        (hm3.comp ((measurable_fst.comp measurable_fst |>.prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))).lintegral_prod_right'
      rw [lintegral_lintegral_swap hm_u3.aemeasurable]
      refine lintegral_congr fun c ↦ lintegral_congr fun a ↦ lintegral_congr fun b ↦ ?_
      dsimp only [f1, f3]
      by_cases h : c < a ∧ c < b
      · simp only [h, and_self, ↓reduceIte]; ac_rfl
      · simp [h]
    rw [hpart, ht2, ht3, ht1, ← two_mul, ← add_one_mul]
    congr 1
    exact (by norm_num : (2 : ℝ≥0∞) + 1 = 3)
  have hμ_eq : μ = nnvolume.restrict (Ioo 0 T) := by
    have h0 := (hIoo_eq 0).symm
    rw [Measure.restrict_restrict measurableSet_Ioi] at h0
    have hset0 : Ioi (0 : ℝ≥0) ∩ Ioc 0 T = Ioc 0 T := by
      ext s; simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩
    rwa [hset0] at h0
  let G : ℝ≥0 → ℝ≥0∞ := fun s₀ ↦
    ∫⁻ s₁ in Ioo s₀ T, φ s₁ * (∫⁻ s₂ in Ioo s₁ T, φ s₂ ∂nnvolume) ∂nnvolume
  have hG_meas : Measurable G :=
    Antitone.measurable fun _ _ h ↦ lintegral_mono_set (Ioo_subset_Ioo_left h)
  have hinner_eq : ∀ s₀, (∫⁻ s in Ioi s₀, φ s ∂μ) ^ 2 = 2 * G s₀ := fun s₀ ↦ by
    let ν₀ : Measure ℝ≥0 := nnvolume.restrict (Ioo s₀ T)
    have hatom₀ : NullSingletonClass ν₀ := ⟨fun x ↦ by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null inter_subset_left (measure_singleton x)⟩
    change (∫⁻ s, φ s ∂(μ.restrict (Ioi s₀))) ^ 2 = 2 * G s₀
    rw [← hIoo_eq s₀, hsq ν₀]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun s₁ hs₁ ↦ ?_
    congr 1
    have hres : ν₀.restrict (Ioi s₁) = nnvolume.restrict (Ioo s₁ T) := by
      dsimp [ν₀]
      rw [Measure.restrict_restrict measurableSet_Ioi]
      congr 1; ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs₁.1.trans h1, h2⟩⟩
    change ∫⁻ s₂, φ s₂ ∂(ν₀.restrict (Ioi s₁)) = _
    rw [hres]
  rw [hcube]
  have hmul2 : ∀ s₀, φ s₀ * (2 * G s₀) = 2 * (φ s₀ * G s₀) := fun _ ↦ by ac_rfl
  simp_rw [hinner_eq, hmul2]
  rw [hμ_eq, lintegral_const_mul 2
    (show Measurable (fun s₀ ↦ φ s₀ * G s₀) from hφ.mul hG_meas), ← mul_assoc]
  congr 1
  exact (by norm_num : (3 : ℝ≥0∞) * 2 = 6)

/-- **Three-increment Gaussian occupation-cube bound**: for any clean filtered pre-Brownian motion
`W` and spatial interval `(a, b]` (`a ≤ b`) over `[0, T]`,
`𝔼[(∫_{0 < s ≤ T} 1_{(a, b]}(W_s) ds)^3] ≤ 48 (√T)^3 (b - a)^3`. -/
theorem integral_cube_indicator_Ioc_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hWf : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (W · ω))
    (hW_meas : ∀ t, Measurable (W t)) (hWp : IsStronglyPredictable ℱ W)
    {a b : ℝ} (hab : a ≤ b) (T : ℝ≥0) :
    Integrable (fun ω ↦
      (∫ s in Ioc 0 T, ((Ioc a b).indicator (1 : ℝ → ℝ) (W s ω)) ^ 2 ∂nnvolume) ^ 3) P ∧
    ∫ ω, (∫ s in Ioc 0 T, ((Ioc a b).indicator (1 : ℝ → ℝ) (W s ω)) ^ 2 ∂nnvolume) ^ 3 ∂P ≤
      48 * (Real.sqrt (T : ℝ)) ^ 3 * (b - a) ^ 3 := by
  have := (hWf.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Ioc a b).indicator 1 (W s ω)
  have hbi : BrownianIntegrable ℱ P H :=
    brownianIntegrable_of_measurable_bdd hWp (measurable_const.indicator measurableSet_Ioc)
      (C := 1) fun y ↦ by by_cases hy : y ∈ Ioc a b <;> simp [hy]
  have hQ_aem : AEStronglyMeasurable
      (fun ω ↦ ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) P :=
    (hbi.memLp T).integrable_sq.integral_prod_right.aestronglyMeasurable.congr
      (.of_forall fun _ ↦ by rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]; rfl)
  have hH_sq : ∀ s ω, (H s ω) ^ 2 = H s ω := fun s ω ↦ by
    dsimp [H]; by_cases hy : W s ω ∈ Ioc a b <;> simp [hy]
  have hnnvolume_Ioc : nnvolume (Ioc 0 T) = ENNReal.ofReal (T : ℝ) := by
    rw [nnvolume_def,
      (NNReal.isEmbedding_coe.measurableEmbedding
        (NNReal.range_coe ▸ measurableSet_Ici)).comap_apply]
    have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc 0 T = Ioc (0 : ℝ) (T : ℝ) := by
      ext x; simp only [mem_image, mem_Ioc]; constructor
      · rintro ⟨s, ⟨hs0, hsT⟩, rfl⟩; exact ⟨hs0, hsT⟩
      · rintro ⟨hx0, hxT⟩; exact ⟨⟨x, hx0.le⟩, ⟨hx0, hxT⟩, rfl⟩
    rw [himg, Real.volume_Ioc, sub_zero]
  have hQ_bdd : ∀ ω, 0 ≤ ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume ∧
      ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume ≤ (T : ℝ) := fun ω ↦ by
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    have hint : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Ioc 0 T) nnvolume := by
      have hm : Measurable (fun s ↦ (H s ω) ^ 2) :=
        (((measurable_const.indicator measurableSet_Ioc).comp (hW_cont ω).measurable).pow_const 2)
      refine Integrable.mono'
        (integrableOn_const (hs := by rw [hnnvolume_Ioc]; exact ENNReal.ofReal_ne_top) (C := 1))
        hm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hH_sq]; dsimp [H]
      by_cases hy : W s ω ∈ Ioc a b <;> simp [hy]
    calc ∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 T, (1 : ℝ) ∂nnvolume :=
          setIntegral_mono hint
            (integrableOn_const (hs := by rw [hnnvolume_Ioc]; exact ENNReal.ofReal_ne_top))
            fun s ↦ by rw [hH_sq]; dsimp [H]; by_cases hy : W s ω ∈ Ioc a b <;> simp [hy]
      _ = (T : ℝ) := by
          rw [setIntegral_const, Measure.real, hnnvolume_Ioc, ENNReal.toReal_ofReal T.coe_nonneg,
            smul_eq_mul, mul_one]
  have hQ3_int : Integrable (fun ω ↦ (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ 3) P :=
    Integrable.of_bound (hQ_aem.pow 3) ((T : ℝ) ^ 3) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (hQ_bdd ω).1 3)]
      exact pow_le_pow_left₀ (hQ_bdd ω).1 (hQ_bdd ω).2 3)
  refine ⟨hQ3_int, ?_⟩
  let J : ℝ → ℝ≥0∞ := (Ioc a b).indicator 1
  have hJ : Measurable J := measurable_const.indicator measurableSet_Ioc
  have hsmW : Measurable (Function.uncurry W) := (hWp.mono ℱ.predictable_le_prod).measurable
  have hJW_meas : Measurable (fun p : ℝ≥0 × Ω ↦ J (W p.1 p.2)) := hJ.comp hsmW
  have hQ_enn (ω : Ω) : ENNReal.ofReal ((∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ 3) =
      (∫⁻ s in Ioc 0 T, J (W s ω) ∂nnvolume) ^ 3 := by
    rw [ENNReal.ofReal_pow (hQ_bdd ω).1]
    congr 1
    have hint : IntegrableOn (fun s ↦ (H s ω) ^ 2) (Ioc 0 T) nnvolume := by
      have hm : Measurable (fun s ↦ (H s ω) ^ 2) :=
        (((measurable_const.indicator measurableSet_Ioc).comp (hW_cont ω).measurable).pow_const 2)
      refine Integrable.mono'
        (integrableOn_const (hs := by rw [hnnvolume_Ioc]; exact ENNReal.ofReal_ne_top) (C := 1))
        hm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hH_sq]; dsimp [H]
      by_cases hy : W s ω ∈ Ioc a b <;> simp [hy]
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun s ↦ ?_
    rw [hH_sq]; dsimp [H, J]
    by_cases hy : W s ω ∈ Ioc a b <;> simp [hy]
  have hlhs_enn : ENNReal.ofReal
      (∫ ω, (∫ s in Ioc 0 T, (H s ω) ^ 2 ∂nnvolume) ^ 3 ∂P) =
      ∫⁻ ω, (∫⁻ s in Ioc 0 T, J (W s ω) ∂nnvolume) ^ 3 ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hQ3_int
      (.of_forall fun ω ↦ pow_nonneg (hQ_bdd ω).1 3)]
    exact lintegral_congr hQ_enn
  suffices hbound : ∫⁻ ω, (∫⁻ s in Ioc 0 T, J (W s ω) ∂nnvolume) ^ 3 ∂P ≤
      ENNReal.ofReal (48 * (Real.sqrt (T : ℝ)) ^ 3 * (b - a) ^ 3) by
    rw [← hlhs_enn] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab; positivity)).mp hbound
  have hord : ∀ ω, (∫⁻ s in Ioc 0 T, J (W s ω) ∂nnvolume) ^ 3 =
      6 * ∫⁻ s₀ in Ioo 0 T, J (W s₀ ω) *
        (∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
          (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) ∂nnvolume := fun ω ↦
    lintegral_cube_eq_six_ordered (hJ.comp (hW_cont ω).measurable) T
  simp_rw [hord]
  have hm_inner₂ : Measurable (fun p : ℝ≥0 × Ω ↦ ∫⁻ s₂ in Ioo p.1 T, J (W s₂ p.2) ∂nnvolume) := by
    have hm : Measurable (fun q : (ℝ≥0 × Ω) × ℝ≥0 ↦
        (Ioo q.1.1 T).indicator (fun s₂ ↦ J (W s₂ q.1.2)) q.2) :=
      Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
        (hJW_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        measurable_const
    simpa [lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
  have hm_inner₁ : Measurable (fun p : ℝ≥0 × Ω ↦
      ∫⁻ s₁ in Ioo p.1 T, J (W s₁ p.2) *
        (∫⁻ s₂ in Ioo s₁ T, J (W s₂ p.2) ∂nnvolume) ∂nnvolume) := by
    have hm_prod : Measurable (fun r : ℝ≥0 × Ω ↦
        J (W r.1 r.2) * ∫⁻ s₂ in Ioo r.1 T, J (W s₂ r.2) ∂nnvolume) :=
      hJW_meas.mul hm_inner₂
    have hm : Measurable (fun q : (ℝ≥0 × Ω) × ℝ≥0 ↦
        (Ioo q.1.1 T).indicator (fun s₁ ↦
          J (W s₁ q.1.2) * ∫⁻ s₂ in Ioo s₁ T, J (W s₂ q.1.2) ∂nnvolume) q.2) :=
      Measurable.ite ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
        (hm_prod.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
        measurable_const
    simpa [lintegral_indicator measurableSet_Ioo] using hm.lintegral_prod_right'
  have hm_outer : Measurable (fun ω : Ω ↦ ∫⁻ s₀ in Ioo 0 T, J (W s₀ ω) *
      (∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
        (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) ∂nnvolume) :=
    (hJW_meas.mul hm_inner₁).lintegral_prod_left'
  have hm_swap0 : Measurable (Function.uncurry fun (ω : Ω) (s₀ : ℝ≥0) ↦
      J (W s₀ ω) * ∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
        (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) :=
    (hJW_meas.mul hm_inner₁).comp (measurable_snd.prodMk measurable_fst)
  rw [lintegral_const_mul 6 hm_outer, lintegral_lintegral_swap hm_swap0.aemeasurable]
  have hs₀_step : ∀ s₀ ∈ Ioo (0 : ℝ≥0) T,
      ∫⁻ ω, J (W s₀ ω) * (∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
        (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) ∂P ≤
      ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
        ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) * ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) := by
    intro s₀ hs₀
    have hpull₀ : ∀ ω, J (W s₀ ω) * (∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
        (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) =
        ∫⁻ s₁ in Ioo s₀ T, J (W s₀ ω) * J (W s₁ ω) *
          (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume := fun ω ↦ by
      simp_rw [mul_assoc]
      exact (lintegral_const_mul _
        ((hJ.comp (hW_cont ω).measurable).mul
          (hm_inner₂.comp (measurable_id.prodMk measurable_const)))).symm
    simp_rw [hpull₀]
    have hm_swap1 : Measurable (Function.uncurry fun (ω : Ω) (s₁ : ℝ≥0) ↦
        J (W s₀ ω) * J (W s₁ ω) * ∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) :=
      (((hJ.comp (hW_meas s₀)).comp measurable_fst).mul
        (hJW_meas.comp (measurable_snd.prodMk measurable_fst))).mul
        (hm_inner₂.comp (measurable_snd.prodMk measurable_fst))
    rw [lintegral_lintegral_swap hm_swap1.aemeasurable]
    have hm_inv (u : ℝ≥0) : Measurable
        (fun s : ℝ≥0 ↦ ENNReal.ofReal (1 / Real.sqrt ((s - u : ℝ≥0) : ℝ))) :=
      (measurable_const.div
        (((NNReal.continuous_coe.comp (continuous_id.sub continuous_const)).measurable).sqrt)
        ).ennreal_ofReal
    have hs₁_step : ∀ s₁ ∈ Ioo s₀ T,
        ∫⁻ ω, J (W s₀ ω) * J (W s₁ ω) * (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂P ≤
        (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
          ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) *
          ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ)) := by
      intro s₁ hs₁
      have hpull₁ : ∀ ω, J (W s₀ ω) * J (W s₁ ω) * (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) =
          ∫⁻ s₂ in Ioo s₁ T, J (W s₀ ω) * J (W s₁ ω) * J (W s₂ ω) ∂nnvolume := fun ω ↦
        (lintegral_const_mul _ (hJ.comp (hW_cont ω).measurable)).symm
      simp_rw [hpull₁]
      have hm_swap2 : Measurable (Function.uncurry fun (ω : Ω) (s₂ : ℝ≥0) ↦
          J (W s₀ ω) * J (W s₁ ω) * J (W s₂ ω)) :=
        ((((hJ.comp (hW_meas s₀)).mul (hJ.comp (hW_meas s₁))).comp measurable_fst)).mul
          (hJW_meas.comp (measurable_snd.prodMk measurable_fst))
      rw [lintegral_lintegral_swap hm_swap2.aemeasurable]
      calc ∫⁻ s₂ in Ioo s₁ T, (∫⁻ ω, J (W s₀ ω) * J (W s₁ ω) * J (W s₂ ω) ∂P) ∂nnvolume
          ≤ ∫⁻ s₂ in Ioo s₁ T,
              (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
                ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ))) *
                ENNReal.ofReal (1 / Real.sqrt ((s₂ - s₁ : ℝ≥0) : ℝ)) ∂nnvolume :=
            setLIntegral_mono' measurableSet_Ioo fun s₂ hs₂ ↦
              lintegral_three_brownian_Ioc_le hWf.toIsPreBrownianReal hW_meas hs₀.1 hs₁.1 hs₂.1 hab
        _ = (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
              ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ))) *
              ∫⁻ s₂ in Ioo s₁ T, ENNReal.ofReal (1 / Real.sqrt ((s₂ - s₁ : ℝ≥0) : ℝ)) ∂nnvolume :=
            lintegral_const_mul _ (hm_inv s₁)
        _ ≤ (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
              ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ))) *
              ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) := by
            gcongr; exact lintegral_inv_sqrt_Ioo_le s₁ T
        _ = _ := by ring
    calc ∫⁻ s₁ in Ioo s₀ T,
          (∫⁻ ω, J (W s₀ ω) * J (W s₁ ω) * (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂P) ∂nnvolume
        ≤ ∫⁻ s₁ in Ioo s₀ T,
            (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
              ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) *
              ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ)) ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioo hs₁_step
      _ = (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) *
            ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) *
            ∫⁻ s₁ in Ioo s₀ T, ENNReal.ofReal (1 / Real.sqrt ((s₁ - s₀ : ℝ≥0) : ℝ)) ∂nnvolume :=
          lintegral_const_mul _ (hm_inv s₀)
      _ ≤ _ := by gcongr; exact lintegral_inv_sqrt_Ioo_le s₀ T
  have hm_inv0 : Measurable (fun s₀ : ℝ≥0 ↦ ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ))) :=
    (measurable_const.div (NNReal.continuous_coe.measurable.sqrt)).ennreal_ofReal
  have h0_bound : ∫⁻ s₀ in Ioo 0 T, ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) ∂nnvolume ≤
      ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) := by
    simpa using lintegral_inv_sqrt_Ioo_le 0 T
  calc 6 * ∫⁻ s₀ in Ioo 0 T, (∫⁻ ω, J (W s₀ ω) *
          (∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
            (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) ∂P) ∂nnvolume
      ≤ 6 * ∫⁻ s₀ in Ioo 0 T,
          (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) *
            ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) *
            ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) ∂nnvolume := by
        have hmono : ∫⁻ s₀ in Ioo 0 T, (∫⁻ ω, J (W s₀ ω) *
              (∫⁻ s₁ in Ioo s₀ T, J (W s₁ ω) *
                (∫⁻ s₂ in Ioo s₁ T, J (W s₂ ω) ∂nnvolume) ∂nnvolume) ∂P) ∂nnvolume ≤
            ∫⁻ s₀ in Ioo 0 T,
              (ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) *
                ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) *
                ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) ∂nnvolume :=
          setLIntegral_mono' measurableSet_Ioo fun s₀ hs₀ ↦
            (hs₀_step s₀ hs₀).trans_eq (by ac_rfl)
        gcongr
    _ = 6 * ((ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) *
          ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) *
          ∫⁻ s₀ in Ioo 0 T, ENNReal.ofReal (1 / Real.sqrt (s₀ : ℝ)) ∂nnvolume) := by
        rw [lintegral_const_mul _ hm_inv0]
    _ ≤ 6 * ((ENNReal.ofReal ((b - a) ^ 3) * ENNReal.ofReal (2 * Real.sqrt (T : ℝ)) *
          ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) * ENNReal.ofReal (2 * Real.sqrt (T : ℝ))) := by
        gcongr
    _ = ENNReal.ofReal (48 * (Real.sqrt (T : ℝ)) ^ 3 * (b - a) ^ 3) := by
        have hba : 0 ≤ b - a := sub_nonneg.mpr hab
        rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GaussianOccupationCube

end ProbabilityTheory

end
end
