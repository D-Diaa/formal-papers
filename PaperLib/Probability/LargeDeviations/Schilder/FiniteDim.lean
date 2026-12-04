module

public import PaperLib.Probability.LargeDeviations.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.LargeDeviations.InverseContraction
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Tilted
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Finite-Dimensional Standard Gaussian Large Deviation Principle

This module establishes the small-noise large deviation principle on `EuclideanSpace ℝ (Fin d)`
as `ε → 0⁺` at speed `Real.toNNReal` for the scaled standard Gaussian laws
`(stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x)` with quadratic good rate function
`ProbabilityTheory.stdGaussianRate d x = ENNReal.ofReal (‖x‖ ^ 2 / 2)`.

## Main declarations

- `ProbabilityTheory.stdGaussianRate`, `ProbabilityTheory.stdGaussianRate_def`,
  `ProbabilityTheory.stdGaussianRate_apply`.
- `ProbabilityTheory.lowerSemicontinuous_stdGaussianRate`,
  `ProbabilityTheory.isGoodRateFunction_stdGaussianRate`.
- `ProbabilityTheory.tendsto_mul_log_gaussianBox`.
- `ProbabilityTheory.hasLDP_smul_stdGaussian`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology WithLp TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-- Quadratic rate function `x ↦ ‖x‖ ^ 2 / 2` for the small-noise standard Gaussian distribution
on `EuclideanSpace ℝ (Fin d)`. -/
def stdGaussianRate (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x‖ ^ 2 / 2)

/-- Definitional expansion of `stdGaussianRate`. -/
theorem stdGaussianRate_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianRate d x = ENNReal.ofReal (‖x‖ ^ 2 / 2) := rfl

/-- Evaluation of `stdGaussianRate`. -/
@[simp, grind =]
theorem stdGaussianRate_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    stdGaussianRate d x = ENNReal.ofReal (‖x‖ ^ 2 / 2) := rfl

/-- `stdGaussianRate d` is lower semicontinuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem lowerSemicontinuous_stdGaussianRate (d : ℕ) :
    LowerSemicontinuous (stdGaussianRate d) := by
  have hcont : Continuous (stdGaussianRate d) :=
    ENNReal.continuous_ofReal.comp ((continuous_norm.pow 2).div_const 2)
  exact hcont.lowerSemicontinuous

/-- `stdGaussianRate d` is a good rate function on `EuclideanSpace ℝ (Fin d)`. -/
theorem isGoodRateFunction_stdGaussianRate (d : ℕ) :
    IsGoodRateFunction (stdGaussianRate d) where
  lowerSemicontinuous := lowerSemicontinuous_stdGaussianRate d
  isCompact_sublevel α hα := by
    have hsub : {x : EuclideanSpace ℝ (Fin d) | stdGaussianRate d x ≤ α} =
        Metric.closedBall 0 √(2 * α.toReal) := by
      ext x
      simp only [mem_ofPred_eq, stdGaussianRate_apply, Metric.mem_closedBall, dist_zero_right]
      rw [ENNReal.ofReal_le_iff_le_toReal hα, div_le_iff₀ zero_lt_two, mul_comm α.toReal 2,
        ← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_sq (norm_nonneg x)]
    rw [hsub]
    exact isCompact_closedBall 0 √(2 * α.toReal)

/-- Logarithmic limit of a `d`-dimensional Gaussian box density factor `A * (2πε)^(-d/2) * exp(C/ε)`
as `ε → 0⁺`. -/
theorem tendsto_mul_log_gaussianBox (d : ℕ) {A : ℝ} (hA : 0 < A) (C : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
      ENNReal.log (ENNReal.ofReal (A * ((√(2 * π * ε))⁻¹) ^ d * Real.exp (C / ε))))
      (𝓝[>] 0) (𝓝 (C : EReal)) := by
  have hconst (c : ℝ) : Tendsto (fun ε : ℝ ↦ ε * Real.log c) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_id.mul_const (Real.log c)).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using Real.continuous_mul_log.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun ε : ℝ ↦ (d : ℝ) * (ε * Real.log ((√(2 * π * ε))⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    have hmul : Tendsto (fun ε : ℝ ↦
        (d : ℝ) * (-(1 / 2 : ℝ) * (ε * Real.log (2 * π) + ε * Real.log ε)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hconst (2 * π)).add hlog).const_mul (-(1 / 2 : ℝ)) |>.const_mul (d : ℝ)
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hpi : 0 < 2 * π := by positivity
    rw [Real.log_inv, Real.log_sqrt (mul_pos hpi hε).le, Real.log_mul hpi.ne' hε.ne']
    ring
  have hlim : Tendsto (fun ε : ℝ ↦
      ε * Real.log A + (d : ℝ) * (ε * Real.log ((√(2 * π * ε))⁻¹)) + C) (𝓝[>] 0) (𝓝 C) := by
    simpa using ((hconst A).add hinv).add tendsto_const_nhds
  refine ((continuous_coe_real_ereal.tendsto C).comp hlim).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hinv_pos : 0 < (√(2 * π * ε))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hprod_pos : 0 < A * ((√(2 * π * ε))⁻¹) ^ d * Real.exp (C / ε) := by positivity
  rw [Real.coe_toNNReal ε hε.le, ENNReal.log_ofReal_of_pos hprod_pos, ← EReal.coe_mul]
  refine EReal.coe_eq_coe_iff.2 ?_
  rw [Real.log_mul (mul_pos hA (pow_pos hinv_pos d)).ne' (Real.exp_pos _).ne',
    Real.log_mul hA.ne' (pow_pos hinv_pos d).ne', Real.log_pow, Real.log_exp]
  have hε_ne : ε ≠ 0 := hε.ne'
  field_simp

private lemma smul_stdGaussian_eq_map_pi (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x) =
      (Measure.pi (fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal ε))).map (toLp 2) := by
  have h1d : (gaussianReal 0 1).map (fun t : ℝ ↦ √ε * t) =
      gaussianReal 0 (Real.toNNReal ε) := by
    change (gaussianReal 0 1).map (fun t : ℝ ↦ √ε * id t) = gaussianReal 0 (Real.toNNReal ε)
    rw [(gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√ε)).map_eq]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hε.le, Real.coe_toNNReal ε hε.le]
  have hcomp : (fun x : EuclideanSpace ℝ (Fin d) ↦ √ε • x) ∘ (toLp 2 : (Fin d → ℝ) → _) =
      (toLp 2) ∘ (fun (y : Fin d → ℝ) i ↦ √ε * y i) := by
    ext y i; simp
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (fun _ ↦ (by fun_prop : Measurable (fun t : ℝ ↦ √ε * t)).aemeasurable)]
  simp_rw [h1d]

private lemma smul_stdGaussian_apply_eq_lintegral (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x)) S =
      ∫⁻ y in (toLp 2) ⁻¹' S,
        ENNReal.ofReal (((√(2 * π * ε))⁻¹) ^ d * Real.exp (-(‖toLp 2 y‖ ^ 2 / 2) / ε))
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
  have hv : Real.toNNReal ε ≠ 0 := (Real.toNNReal_pos.mpr hε).ne'
  have hfin : ∀ _ : Fin d, IsFiniteMeasure ((volume : Measure ℝ).withDensity
      (gaussianPDF 0 (Real.toNNReal ε))) := fun _ ↦ by
    rw [← gaussianReal_of_var_ne_zero 0 hv]; infer_instance
  rw [smul_stdGaussian_eq_map_pi d hε, Measure.map_apply (by fun_prop) hS]
  simp_rw [gaussianReal_of_var_ne_zero 0 hv]
  rw [TauCeti.pi_withDensity (fun _ : Fin d ↦ (volume : Measure ℝ))
      (fun _ ↦ measurable_gaussianPDF 0 (Real.toNNReal ε)),
    withDensity_apply _ ((by fun_prop : Measurable (toLp 2)) hS)]
  refine setLIntegral_congr_fun ((by fun_prop : Measurable (toLp 2)) hS) (fun y _ ↦ ?_)
  have hfac (i : Fin d) : gaussianPDF 0 (Real.toNNReal ε) (y i) =
      ENNReal.ofReal ((√(2 * π * ε))⁻¹ * Real.exp (-(y i) ^ 2 / (2 * ε))) := by
    simp [gaussianPDF, gaussianPDFReal, Real.coe_toNNReal ε hε.le]
  simp_rw [hfac]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
  congr 2
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [← Finset.sum_div, Finset.sum_neg_distrib]
  have hsum_y : (∑ i : Fin d, (toLp 2 y).ofLp i ^ 2) = ∑ x : Fin d, y x ^ 2 := rfl
  rw [hsum_y, neg_div, neg_div, div_div]

private lemma volume_pi_box (d : ℕ) {s : Fin d → Set ℝ} {w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ i, volume (s i) = ENNReal.ofReal w) :
    (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) (Set.pi Set.univ s) =
      ENNReal.ofReal (w ^ d) := by
  rw [Measure.pi_pi]
  simp_rw [hs, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hw), Finset.prod_const, Finset.card_fin]

private lemma smul_stdGaussian_ball_liminf (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {δ : ℝ} (hδ : 0 < δ) :
    -(stdGaussianRate d x : EReal) ≤
      liminf (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
        ENNReal.log (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun u ↦ √ε • u))
          (Metric.ball x δ))) (𝓝[>] 0) := by
  rw [stdGaussianRate_apply, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hz_lt : z < -(‖x‖ ^ 2 / 2) := EReal.coe_lt_coe_iff.1 (by simpa [← EReal.coe_neg] using hz)
  have hcont : ContinuousAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 / 2) x := by fun_prop
  obtain ⟨r₀, hr₀, hr₀_bd⟩ := Metric.continuousAt_iff.1 hcont (-(‖x‖ ^ 2 / 2) - z) (by linarith)
  let r : ℝ := min (δ / 2) (r₀ / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hr₀)
  let s : ℝ := r / √((d : ℝ) + 1)
  have hs : 0 < s := div_pos hr (Real.sqrt_pos.mpr (by positivity))
  let B : Set (Fin d → ℝ) := Set.pi Set.univ fun i : Fin d ↦ Set.Ioo (x i - s) (x i + s)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  have hB_norm : ∀ y ∈ B, ‖toLp 2 y - x‖ < r := fun y hy ↦ by
    have hsq : ‖toLp 2 y - x‖ ^ 2 < r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hterm (i : Fin d) : (toLp 2 y - x).ofLp i ^ 2 ≤ s ^ 2 := by
        have hyi := Set.mem_univ_pi.1 hy i
        change (y i - x.ofLp i) ^ 2 ≤ s ^ 2
        rw [sq_le_sq, abs_of_pos hs]
        exact abs_le.2 ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
      calc ∑ i : Fin d, (toLp 2 y - x).ofLp i ^ 2
          ≤ ∑ _i : Fin d, s ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (d : ℝ) * s ^ 2 := by simp
        _ < ((d : ℝ) + 1) * s ^ 2 := by nlinarith [sq_pos_of_pos hs]
        _ = r ^ 2 := by
          dsimp only [s]
          rw [div_pow, Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (by positivity)]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).1 hsq
  have hB_sub : B ⊆ (toLp 2) ⁻¹' Metric.ball x δ := fun y hy ↦
    (hB_norm y hy).trans_le ((min_le_left _ _).trans (half_le_self hδ.le))
  have hB_val : ∀ y ∈ B, ‖toLp 2 y‖ ^ 2 / 2 ≤ -z := fun y hy ↦ by
    have hlt := hr₀_bd ((hB_norm y hy).trans_le ((min_le_right _ _).trans (half_le_self hr₀.le)))
    rw [Real.dist_eq, abs_sub_lt_iff] at hlt
    linarith
  have hlim_box := tendsto_mul_log_gaussianBox d (pow_pos (by positivity : 0 < 2 * s) d) z
  refine hlim_box.liminf_eq ▸ liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
    (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
  rw [smul_stdGaussian_apply_eq_lintegral d hε Metric.isOpen_ball.measurableSet]
  refine le_trans ?_ (lintegral_mono_set hB_sub)
  have hmono : ∫⁻ _y in B, ENNReal.ofReal (((√(2 * π * ε))⁻¹) ^ d * Real.exp (z / ε))
      ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) ≤
      ∫⁻ y in B, ENNReal.ofReal (((√(2 * π * ε))⁻¹) ^ d * Real.exp (-(‖toLp 2 y‖ ^ 2 / 2) / ε))
      ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
    refine setLIntegral_mono' hB_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
    have hnonneg : 0 ≤ ((√(2 * π * ε))⁻¹) ^ d := by positivity
    have hzle : z ≤ -(‖toLp 2 y‖ ^ 2 / 2) := by linarith [hB_val y hy]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hzle hε.le)) hnonneg
  refine le_trans ?_ hmono
  rw [setLIntegral_const, volume_pi_box d (by positivity : 0 ≤ 2 * s)
    (fun i ↦ by rw [Real.volume_Ioo]; congr 1; ring), ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by ring_nf)

private lemma smul_stdGaussian_closedBall_limsup (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (⨅ (δ : ℝ) (_ : 0 < δ),
      limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
        ENNReal.log (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun u ↦ √ε • u))
          (Metric.closedBall x δ))) (𝓝[>] 0)) ≤
      -(stdGaussianRate d x : EReal) := by
  rw [stdGaussianRate_apply, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  refine EReal.le_of_forall_lt_iff_le.1 fun z hz ↦ ?_
  have hz_gt : -(‖x‖ ^ 2 / 2) < z := EReal.coe_lt_coe_iff.1 (by simpa [← EReal.coe_neg] using hz)
  have hcont : ContinuousAt (fun δ : ℝ ↦ -(max (‖x‖ - δ) 0 ^ 2 / 2)) 0 := by fun_prop
  have hlim0 : Tendsto (fun δ : ℝ ↦ -(max (‖x‖ - δ) 0 ^ 2 / 2)) (𝓝[>] 0)
      (𝓝 (-(‖x‖ ^ 2 / 2))) := by
    simpa [max_eq_left (norm_nonneg x)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδ_lt, hδ_pos⟩ := ((hlim0.eventually (Iio_mem_nhds hz_gt)).and
    (self_mem_nhdsWithin : ({δ : ℝ | 0 < δ} : Set ℝ) ∈ 𝓝[>] 0)).exists
  let m : ℝ := max (‖x‖ - δ) 0 ^ 2 / 2
  have hm_lt : ((-m : ℝ) : EReal) < (z : EReal) := EReal.coe_lt_coe_iff.2 hδ_lt
  have hlim_box := tendsto_mul_log_gaussianBox d (pow_pos (by positivity : 0 < 2 * δ) d) (-m)
  have hsup_le : limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
      ENNReal.log (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun u ↦ √ε • u))
        (Metric.closedBall x δ))) (𝓝[>] 0) ≤ ((-m : ℝ) : EReal) := by
    refine le_of_le_of_eq (limsup_le_limsup ?_) hlim_box.limsup_eq
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
      (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
    rw [smul_stdGaussian_apply_eq_lintegral d hε Metric.isClosed_closedBall.measurableSet]
    let B : Set (Fin d → ℝ) := Set.pi Set.univ fun i : Fin d ↦ Set.Icc (x i - δ) (x i + δ)
    have hpre_meas : MeasurableSet ((toLp 2) ⁻¹' Metric.closedBall x δ) :=
      (by fun_prop : Measurable (toLp 2)) Metric.isClosed_closedBall.measurableSet
    have hsub : (toLp 2) ⁻¹' Metric.closedBall x δ ⊆ B := fun y hy i _ ↦ by
      have hi : |y i - x i| ≤ δ := by
        simpa [Real.norm_eq_abs, dist_eq_norm] using
          (PiLp.norm_apply_le (toLp 2 y - x) i).trans hy
      exact abs_le.1 hi |>.imp (fun h ↦ by linarith) (fun h ↦ by linarith)
    have hm_le : ∀ y ∈ (toLp 2) ⁻¹' Metric.closedBall x δ, m ≤ ‖toLp 2 y‖ ^ 2 / 2 := fun y hy ↦ by
      have htri : ‖x‖ - δ ≤ ‖toLp 2 y‖ := by
        have h1 : ‖x‖ ≤ ‖x - toLp 2 y‖ + ‖toLp 2 y‖ := by
          simpa using norm_add_le (x - toLp 2 y) (toLp 2 y)
        have h2 : ‖x - toLp 2 y‖ ≤ δ := by simpa [dist_eq_norm, norm_sub_rev] using hy
        linarith
      have hnonneg_y : -‖toLp 2 y‖ ≤ max (‖x‖ - δ) 0 := by
        linarith [norm_nonneg (toLp 2 y), le_max_right (‖x‖ - δ) 0]
      exact div_le_div_of_nonneg_right
        (sq_le_sq' hnonneg_y (max_le htri (norm_nonneg _))) zero_le_two
    have hmono : ∫⁻ y in (toLp 2) ⁻¹' Metric.closedBall x δ,
        ENNReal.ofReal (((√(2 * π * ε))⁻¹) ^ d * Real.exp (-(‖toLp 2 y‖ ^ 2 / 2) / ε))
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) ≤
        ∫⁻ _y in (toLp 2) ⁻¹' Metric.closedBall x δ,
          ENNReal.ofReal (((√(2 * π * ε))⁻¹) ^ d * Real.exp (-m / ε))
        ∂(Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) := by
      refine setLIntegral_mono' hpre_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
      have hnonneg : 0 ≤ ((√(2 * π * ε))⁻¹) ^ d := by positivity
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hm_le y hy)) hε.le)) hnonneg
    refine hmono.trans ((lintegral_mono_set hsub).trans ?_)
    rw [setLIntegral_const, volume_pi_box d (by positivity : 0 ≤ 2 * δ)
      (fun i ↦ by rw [Real.volume_Icc]; congr 1; ring), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (by ring_nf)
  exact ((iInf₂_le (f := fun δ' (_ : 0 < δ') ↦
    limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
      ENNReal.log (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun u ↦ √ε • u))
        (Metric.closedBall x δ'))) (𝓝[>] 0)) δ hδ_pos).trans_lt (hsup_le.trans_lt hm_lt)).le

private lemma isExponentiallyTight_smul_stdGaussian (d : ℕ) :
    IsExponentiallyTight (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x)) := by
  rw [isExponentiallyTight_def]
  intro M
  by_cases hd : d = 0
  · subst hd
    refine ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, ?_⟩
    have hempty : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1)ᶜ = ∅ := by
      ext x; simp [Subsingleton.elim x (0 : EuclideanSpace ℝ (Fin 0))]
    simp only [hempty, measure_empty, ENNReal.log_zero]
    have hbot : (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) * ⊥) =ᶠ[𝓝[>] 0] fun _ ↦ ⊥ := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (Real.toNNReal_pos.2 hε))
    rw [limsup_congr hbot, limsup_const_bot]
    exact EReal.bot_lt_coe _
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    let u : ℝ := √(2 * ((M : ℝ) + 1))
    have hu : 0 < u := Real.sqrt_pos.mpr (by positivity)
    let R : ℝ := √(d : ℝ) * u
    have hR : 0 < R := mul_pos (Real.sqrt_pos.mpr (by positivity)) hu
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
    have hlim_box := tendsto_mul_log_gaussianBox 0
      (by positivity : 0 < (2 * (d : ℝ))) (-((M : ℝ) + 1))
    have hsup_le : limsup (fun ε : ℝ ↦ ((Real.toNNReal ε : ℝ) : EReal) *
        ENNReal.log (((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x))
          (Metric.closedBall 0 R)ᶜ)) (𝓝[>] 0) ≤ (-((M : ℝ) + 1) : EReal) := by
      refine le_of_le_of_eq (limsup_le_limsup ?_) hlim_box.limsup_eq
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine mul_le_mul_of_nonneg_left (ENNReal.log_monotone ?_)
        (EReal.coe_nonneg.2 (Real.toNNReal ε).2)
      let v := Real.toNNReal ε
      have hv_eq : (v : ℝ) = ε := Real.coe_toNNReal ε hε.le
      have hsub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ ⊆
          ⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | u ≤ |x i|} := by
        intro x hx
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hnot
        have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          calc ∑ i : Fin d, (x.ofLp i) ^ 2
              ≤ ∑ _i : Fin d, u ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hxi := abs_lt.1 (hnot i)
                exact sq_le_sq' (by linarith) hxi.2.le
            _ = (d : ℝ) * u ^ 2 := by simp
            _ = R ^ 2 := by
              dsimp only [R]
              rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        linarith [(sq_lt_sq₀ hR.le (norm_nonneg x)).2 hx]
      have h1d_tail : gaussianReal 0 v {y : ℝ | u ≤ |y|} ≤
          2 * ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) := by
        have hpos : gaussianReal 0 v {y : ℝ | u ≤ y} ≤
            ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) := by
          have hch := measure_ge_le_exp_cgf (μ := gaussianReal 0 v) (X := id) u (by positivity)
            (integrable_exp_mul_gaussianReal (u / ε))
          rw [cgf_gaussianReal (HasLaw.id (μ := gaussianReal 0 v)) (u / ε), zero_mul, zero_add,
            hv_eq] at hch
          rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianReal 0 v) _)]
          refine ENNReal.ofReal_le_ofReal (hch.trans_eq ?_)
          congr 1; have hε_ne : ε ≠ 0 := hε.ne'; field_simp; ring
        have hneg : gaussianReal 0 v {y : ℝ | u ≤ -y} ≤
            ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) := by
          have hsymm : (gaussianReal 0 v).map (-id) = gaussianReal 0 v := by
            simpa using (gaussianReal_neg (HasLaw.id (μ := gaussianReal 0 v))).map_eq
          have hpre : {y : ℝ | u ≤ -y} = (-id) ⁻¹' Set.Ici u := rfl
          rw [hpre, ← Measure.map_apply (by fun_prop : Measurable (-id : ℝ → ℝ))
            measurableSet_Ici, hsymm]
          exact hpos
        have hunion_sub : {y : ℝ | u ≤ |y|} ⊆ {y : ℝ | u ≤ y} ∪ {y : ℝ | u ≤ -y} := fun y hy ↦ by
          change u ≤ |y| at hy
          rcases le_abs.1 hy with h | h
          · exact Or.inl h
          · exact Or.inr (by change u ≤ -y; linarith)
        calc gaussianReal 0 v {y : ℝ | u ≤ |y|}
            ≤ gaussianReal 0 v ({y : ℝ | u ≤ y} ∪ {y : ℝ | u ≤ -y}) := measure_mono hunion_sub
          _ ≤ gaussianReal 0 v {y : ℝ | u ≤ y} + gaussianReal 0 v {y : ℝ | u ≤ -y} :=
              measure_union_le _ _
          _ ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) +
              ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) := add_le_add hpos hneg
          _ = 2 * ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) := (two_mul _).symm
      have hcoord (i : Fin d) :
          ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x))
            {x : EuclideanSpace ℝ (Fin d) | u ≤ |x i|} = gaussianReal 0 v {y : ℝ | u ≤ |y|} := by
        have h1 : (stdGaussian (EuclideanSpace ℝ (Fin d))).map
            (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) = gaussianReal 0 1 := by
          rw [← multivariateGaussian_zero_one]
          simpa using (measurePreserving_eval_multivariateGaussian
            (ι := Fin d) (μ := 0) Matrix.PosSemidef.one (i := i)).map_eq
        have h2 : (gaussianReal 0 1).map (fun t : ℝ ↦ √ε * t) = gaussianReal 0 v := by
          change (gaussianReal 0 1).map (fun t : ℝ ↦ √ε * id t) = gaussianReal 0 v
          rw [(gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) (√ε)).map_eq]
          congr 1
          · simp
          · ext; simp [v, Real.sq_sqrt hε.le, Real.coe_toNNReal ε hε.le]
        have hcomp1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ∘ (fun x ↦ √ε • x) =
            (fun t : ℝ ↦ √ε * t) ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := by
          ext x; simp
        have hmeas_set : MeasurableSet {y : ℝ | u ≤ |y|} :=
          measurableSet_le measurable_const (by fun_prop)
        have hpre_set : {x : EuclideanSpace ℝ (Fin d) | u ≤ |x i|} =
            (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' {y : ℝ | u ≤ |y|} := rfl
        rw [hpre_set, ← Measure.map_apply (by fun_prop) hmeas_set,
          Measure.map_map (by fun_prop) (by fun_prop), hcomp1,
          ← Measure.map_map (by fun_prop) (by fun_prop), h1, h2]
      calc ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x))
            (Metric.closedBall 0 R)ᶜ
          ≤ ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x))
              (⋃ i : Fin d, {x : EuclideanSpace ℝ (Fin d) | u ≤ |x i|}) := measure_mono hsub
        _ ≤ ∑ i : Fin d, ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x))
              {x : EuclideanSpace ℝ (Fin d) | u ≤ |x i|} := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _i : Fin d, 2 * ENNReal.ofReal (Real.exp (-u ^ 2 / (2 * ε))) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_; rw [hcoord i]; exact h1d_tail
        _ = ENNReal.ofReal ((2 * (d : ℝ)) * ((√(2 * π * ε))⁻¹) ^ 0 *
              Real.exp (-((M : ℝ) + 1) / ε)) := by
            have husq : -u ^ 2 / (2 * ε) = -((M : ℝ) + 1) / ε := by
              dsimp only [u]; rw [Real.sq_sqrt (by positivity)]; field_simp
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, husq, pow_zero, mul_one,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    exact hsup_le.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))

/-- **Finite-Dimensional Standard Gaussian Large Deviation Principle**: as `ε → 0⁺`, the scaled
standard Gaussian distributions `(stdGaussian (EuclideanSpace ℝ (Fin d))).map (√ε • ·)` satisfy
a full large deviation principle at speed `Real.toNNReal` with good rate function
`stdGaussianRate d x = ENNReal.ofReal (‖x‖ ^ 2 / 2)`. -/
theorem hasLDP_smul_stdGaussian (d : ℕ) :
    HasLDP (𝓝[>] (0 : ℝ)) Real.toNNReal
      (fun ε : ℝ ↦ (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ √ε • x))
      (stdGaussianRate d) := by
  have hε : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using continuous_real_toNNReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hε_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < Real.toNNReal ε :=
    eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ Real.toNNReal_pos.2 hε
  exact (hasWeakLDP_of_closedBall_bounds hε hε_pos (lowerSemicontinuous_stdGaussianRate d)
    (fun x _ hδ ↦ smul_stdGaussian_ball_liminf d x hδ)
    (fun x ↦ smul_stdGaussian_closedBall_limsup d x)).hasLDP_of_isExponentiallyTight
    hε (isExponentiallyTight_smul_stdGaussian d)

end ProbabilityTheory
