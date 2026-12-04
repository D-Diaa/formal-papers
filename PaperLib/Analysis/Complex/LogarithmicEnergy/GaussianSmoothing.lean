/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicEnergy.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock

import PaperLib.Order.Filter.LiminfLimsup
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Gaussian Smoothing of Planar Logarithmic Energy and Collision-Mass Asymptotics

Scaled circular complex Gaussian measures $\gamma_s$ on $\mathbb{C}$ and the Gaussian-smoothed
logarithmic kernel
$\mathfrak{K}_s(w) = \int_{\mathbb{C}} -\log\|w + \sqrt{2}\,s\,z\|\,\gamma(dz)$,
together with reflection symmetry, global extremality at $w = 0$, the uniform bound
$\mathfrak{K}_s(w) \le \log s^{-1} + 1/4$ for $s > 0$, and the separated upper bound
$\mathfrak{K}_s(w) \le -\log\|w\|$ for $w \neq 0$.

## Main declarations

* `PaperLib.MeasureTheory.circularGaussianMeasure`,
  `PaperLib.MeasureTheory.circularGaussianMeasure_def`,
  `PaperLib.MeasureTheory.circularGaussianMeasure_eq_gaussianPlanarMeasure`,
  `PaperLib.MeasureTheory.circularGaussianMeasure_eq_withDensity`,
  `PaperLib.MeasureTheory.circularGaussianMeasure_le_smul_volume`,
  `PaperLib.MeasureTheory.integrable_circularGaussianMeasure_iff`,
  `PaperLib.MeasureTheory.integral_circularGaussianMeasure`,
  `PaperLib.MeasureTheory.integrable_norm_pow_circularGaussianMeasure`,
  `PaperLib.MeasureTheory.integral_id_circularGaussianMeasure`,
  `PaperLib.MeasureTheory.secondMoment_circularGaussianMeasure`,
  `PaperLib.MeasureTheory.circularGaussianMeasure_map_neg`
* `PaperLib.MeasureTheory.gaussianLogKernel`, `PaperLib.MeasureTheory.gaussianLogKernel_def`,
  `PaperLib.MeasureTheory.integrable_neg_log_norm_add_gaussianPlanarMeasure`,
  `PaperLib.MeasureTheory.gaussianLogKernel_neg`,
  `PaperLib.MeasureTheory.gaussianLogKernel_le_zero`,
  `PaperLib.MeasureTheory.gaussianLogKernel_le_log_inv_add_quarter`,
  `PaperLib.MeasureTheory.gaussianLogKernel_le_neg_log_norm`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal NNReal Real MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### Part 1: Scaled circular complex Gaussian measure -/

/-- The scaled circular complex Gaussian probability measure $\gamma_s$ on $\mathbb{C}$ with
density $(\pi s^2)^{-1} \exp(-|z|^2 / s^2)$ for $s \neq 0$, defined as the pushforward of the
standard circular complex Gaussian `Complex.gaussianPlanarMeasure 1` under $z \mapsto s z$. -/
noncomputable def circularGaussianMeasure (s : ℝ) : Measure ℂ :=
  (Complex.gaussianPlanarMeasure 1).map (fun z : ℂ ↦ (s : ℂ) * z)

/-- Definitional unfolding of `PaperLib.MeasureTheory.circularGaussianMeasure`. -/
theorem circularGaussianMeasure_def (s : ℝ) :
    circularGaussianMeasure s =
      (Complex.gaussianPlanarMeasure 1).map (fun z : ℂ ↦ (s : ℂ) * z) := by rfl

/-- `PaperLib.MeasureTheory.circularGaussianMeasure s` is a probability measure on `ℂ` for all
`s : ℝ`. -/
instance instIsProbabilityMeasureCircularGaussianMeasure (s : ℝ) :
    IsProbabilityMeasure (circularGaussianMeasure s) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [circularGaussianMeasure_def]
  exact ⟨by
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma circularGaussianMeasure_eq_gaussianPlanarMeasure_aux {s : ℝ} (hs : s ≠ 0) :
    circularGaussianMeasure s = Complex.gaussianPlanarMeasure (s ^ 2)⁻¹ := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  refine Measure.ext fun E hE ↦ ?_
  rw [circularGaussianMeasure_def, Measure.map_apply (by fun_prop) hE,
    Complex.gaussianPlanarMeasure_def, Complex.gaussianPlanarMeasure_def,
    withDensity_apply _ (hE.preimage (by fun_prop)), withDensity_apply _ hE]
  have hsmul : (fun z : ℂ ↦ (s : ℂ) * z) = fun z : ℂ ↦ s • z := by
    ext z; simp [Complex.real_smul]
  have hmap : Measure.map (fun z : ℂ ↦ s • z) (volume : Measure ℂ) =
      ENNReal.ofReal (s ^ 2)⁻¹ • (volume : Measure ℂ) := by
    rw [Measure.map_addHaar_smul volume hs, Complex.finrank_real_complex, abs_inv, abs_of_pos hs2]
  have hcongr : (fun z : ℂ ↦ Complex.gaussianPlanarDensity 1 z) =
      fun z : ℂ ↦ ENNReal.ofReal (s ^ 2) *
        Complex.gaussianPlanarDensity (s ^ 2)⁻¹ (s • z) := by
    ext z
    simp only [Complex.gaussianPlanarDensity_apply, ← hsmul]
    rw [← ENNReal.ofReal_mul hs2.le]
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hs2_ne : s ^ 2 ≠ 0 := hs2.ne'
    have hpow : -(s ^ 2)⁻¹ * (s ^ 2 * ‖z‖ ^ 2) = -1 * ‖z‖ ^ 2 := by
      field_simp [hs2_ne]
    rw [hpow]
    have hcoeff : s ^ 2 * ((s ^ 2)⁻¹ / π) = 1 / π := by
      field_simp [hs2_ne]
    rw [← mul_assoc, hcoeff]
  have hmeas_dens : Measurable (Complex.gaussianPlanarDensity (s ^ 2)⁻¹) :=
    Complex.measurable_gaussianPlanarDensity (s ^ 2)⁻¹
  rw [hcongr, hsmul,
    lintegral_const_mul (ENNReal.ofReal (s ^ 2))
      (f := fun z : ℂ ↦ Complex.gaussianPlanarDensity (s ^ 2)⁻¹ (s • z))
      (hmeas_dens.comp (measurable_const_smul s))]
  have hmap_set : ∫⁻ z in (fun z : ℂ ↦ s • z) ⁻¹' E,
      Complex.gaussianPlanarDensity (s ^ 2)⁻¹ (s • z) ∂volume =
      ∫⁻ z in E, Complex.gaussianPlanarDensity (s ^ 2)⁻¹ z
        ∂Measure.map (fun z : ℂ ↦ s • z) volume :=
    (setLIntegral_map hE hmeas_dens (measurable_const_smul s)).symm
  rw [hmap_set, hmap, Measure.restrict_smul, lintegral_smul_measure]
  simp only [smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hs2.le, mul_inv_cancel₀ hs2.ne',
    ENNReal.ofReal_one, one_mul]

/-- For `s ≠ 0`, `circularGaussianMeasure s` equals `Complex.gaussianPlanarMeasure (s ^ 2)⁻¹`. -/
theorem circularGaussianMeasure_eq_gaussianPlanarMeasure {s : ℝ} (hs : s ≠ 0) :
    circularGaussianMeasure s = Complex.gaussianPlanarMeasure (s ^ 2)⁻¹ :=
  circularGaussianMeasure_eq_gaussianPlanarMeasure_aux hs

/-- Radon–Nikodym density representation of `circularGaussianMeasure s` for `s ≠ 0`. -/
theorem circularGaussianMeasure_eq_withDensity {s : ℝ} (hs : s ≠ 0) :
    circularGaussianMeasure s =
      volume.withDensity (fun z : ℂ ↦
        ENNReal.ofReal ((π * s ^ 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / s ^ 2))) := by
  rw [circularGaussianMeasure_eq_gaussianPlanarMeasure hs, Complex.gaussianPlanarMeasure_def]
  congr 1; ext z
  rw [Complex.gaussianPlanarDensity_apply]
  congr 1
  rw [div_eq_mul_inv, mul_comm (s ^ 2)⁻¹ π⁻¹, ← mul_inv, neg_div, div_eq_mul_inv,
    mul_comm (‖z‖ ^ 2) (s ^ 2)⁻¹]
  ring_nf

/-- For `s ≠ 0`, `circularGaussianMeasure s` is dominated by `(π * s ^ 2)⁻¹ • volume`. -/
theorem circularGaussianMeasure_le_smul_volume {s : ℝ} (hs : s ≠ 0) :
    circularGaussianMeasure s ≤ ENNReal.ofReal (π * s ^ 2)⁻¹ • volume := by
  refine le_ofReal_smul_volume_of_withDensity (circularGaussianMeasure_eq_withDensity hs) ?_
  refine Eventually.of_forall fun z ↦ ?_
  have hs2 : 0 < π * s ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hs)
  have hexp : Real.exp (-‖z‖ ^ 2 / s ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg s))
  calc (π * s ^ 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / s ^ 2)
      ≤ (π * s ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hs2.le)
    _ = (π * s ^ 2)⁻¹ := mul_one _

/-- Integrability with respect to `circularGaussianMeasure s` (`s ≠ 0`) in terms of `volume`. -/
theorem integrable_circularGaussianMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : ℝ} (hs : s ≠ 0) {f : ℂ → E} :
    Integrable f (circularGaussianMeasure s) ↔
      Integrable (fun z : ℂ ↦ ((π * s ^ 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / s ^ 2)) • f z) volume := by
  have hs2 : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg s)
  rw [circularGaussianMeasure_eq_gaussianPlanarMeasure hs,
    Complex.integrable_gaussianPlanarMeasure_iff hs2]
  refine iff_of_eq (congrArg (fun g ↦ Integrable g volume) ?_)
  ext z; congr 1
  rw [div_eq_mul_inv, mul_comm (s ^ 2)⁻¹ π⁻¹, ← mul_inv, neg_div, div_eq_mul_inv,
    mul_comm (‖z‖ ^ 2) (s ^ 2)⁻¹]
  ring_nf

/-- Bochner integral with respect to `circularGaussianMeasure s` (`s ≠ 0`) via `volume`. -/
theorem integral_circularGaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℝ} (hs : s ≠ 0) (f : ℂ → E) :
    (∫ z, f z ∂circularGaussianMeasure s) =
      ∫ z : ℂ, ((π * s ^ 2)⁻¹ * Real.exp (-‖z‖ ^ 2 / s ^ 2)) • f z := by
  have hs2 : 0 ≤ (s ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg s)
  rw [circularGaussianMeasure_eq_gaussianPlanarMeasure hs,
    Complex.integral_gaussianPlanarMeasure hs2]
  congr 1; ext z; congr 1
  rw [div_eq_mul_inv, mul_comm (s ^ 2)⁻¹ π⁻¹, ← mul_inv, neg_div, div_eq_mul_inv,
    mul_comm (‖z‖ ^ 2) (s ^ 2)⁻¹]
  ring_nf

/-- Every radial moment `z ↦ ‖z‖ ^ k` is integrable under `circularGaussianMeasure s`. -/
theorem integrable_norm_pow_circularGaussianMeasure (s : ℝ) (k : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ k) (circularGaussianMeasure s) := by
  rw [circularGaussianMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
  have heq : ((fun z : ℂ ↦ ‖z‖ ^ k) ∘ fun z : ℂ ↦ (s : ℂ) * z) =
      fun z : ℂ ↦ |s| ^ k * ‖z‖ ^ k := by
    ext z; simp [mul_pow]
  rw [heq]
  exact (Complex.integrable_norm_pow_gaussianPlanarMeasure zero_lt_one k).const_mul (|s| ^ k)

/-- `circularGaussianMeasure s` has mean zero for every `s : ℝ`. -/
theorem integral_id_circularGaussianMeasure (s : ℝ) :
    (∫ z : ℂ, z ∂circularGaussianMeasure s) = 0 := by
  have hint1 : Integrable (fun z : ℂ ↦ z) (Complex.gaussianPlanarMeasure 1) := by
    refine Integrable.mono' (Complex.integrable_norm_pow_gaussianPlanarMeasure zero_lt_one 1)
      (by fun_prop) (Eventually.of_forall fun z ↦ by simp)
  rw [circularGaussianMeasure_def, integral_map (by fun_prop) (by fun_prop),
    integral_const_mul]
  have hid :=
    Complex.integral_entire_gaussianPlanarMeasure_eq_zero zero_lt_one differentiable_id hint1
  dsimp only [id_eq] at hid
  rw [hid, mul_zero]

private lemma secondMoment_gaussianPlanarMeasure_one :
    secondMoment (Complex.gaussianPlanarMeasure 1) = 1 := by
  rw [secondMoment_def, Complex.integral_gaussianPlanarMeasure zero_le_one]
  have heq : (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) • ‖z‖ ^ 2) =
      fun z : ℂ ↦ (1 / π) * (‖z‖ ^ (2 : ℝ) * Real.exp (-1 * ‖z‖ ^ (2 : ℝ))) := by
    ext z; rw [smul_eq_mul, Real.rpow_two]; ring
  rw [heq, integral_const_mul,
    Complex.integral_rpow_mul_exp_neg_mul_rpow one_le_two (by norm_num) zero_lt_one,
    show ((2 : ℝ) + 2) / 2 = 1 + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    Real.one_rpow]
  field_simp [Real.pi_pos.ne']

/-- The second moment of `circularGaussianMeasure s` equals `s ^ 2`. -/
theorem secondMoment_circularGaussianMeasure (s : ℝ) :
    secondMoment (circularGaussianMeasure s) = s ^ 2 := by
  rw [secondMoment_def, circularGaussianMeasure_def, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun z : ℂ ↦ ‖(s : ℂ) * z‖ ^ 2) = fun z : ℂ ↦ s ^ 2 * ‖z‖ ^ 2 := by
    ext z; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [heq, integral_const_mul, ← secondMoment_def, secondMoment_gaussianPlanarMeasure_one,
    mul_one]

private lemma gaussianPlanarMeasure_map_neg (α : ℝ) :
    (Complex.gaussianPlanarMeasure α).map (fun z : ℂ ↦ -z) = Complex.gaussianPlanarMeasure α := by
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply measurable_neg hE, ← lintegral_indicator_one (hE.preimage measurable_neg),
    ← lintegral_indicator_one hE]
  change ∫⁻ z : ℂ, (Neg.neg ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞)) z
      ∂Complex.gaussianPlanarMeasure α =
    ∫⁻ z : ℂ, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂Complex.gaussianPlanarMeasure α
  rw [Complex.gaussianPlanarMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (Complex.measurable_gaussianPlanarDensity α)
      (measurable_const.indicator (hE.preimage measurable_neg)),
    lintegral_withDensity_eq_lintegral_mul _ (Complex.measurable_gaussianPlanarDensity α)
      (measurable_const.indicator hE)]
  have hcongr : (fun z : ℂ ↦
        (Complex.gaussianPlanarDensity α *
          (Neg.neg ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞))) z) =
      fun z : ℂ ↦ Complex.gaussianPlanarDensity α (-z) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-z) := by
    ext z
    dsimp only [Pi.mul_apply]
    rw [Complex.gaussianPlanarDensity_apply, Complex.gaussianPlanarDensity_apply, norm_neg]
    rfl
  change ∫⁻ z : ℂ,
      (Complex.gaussianPlanarDensity α *
        (Neg.neg ⁻¹' E).indicator (fun _ ↦ (1 : ℝ≥0∞))) z ∂volume =
    ∫⁻ z : ℂ,
      (Complex.gaussianPlanarDensity α * E.indicator (fun _ ↦ (1 : ℝ≥0∞))) z ∂volume
  have hmeas_neg : Measurable (fun z : ℂ ↦
      Complex.gaussianPlanarDensity α z * E.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) :=
    (Complex.measurable_gaussianPlanarDensity α).mul (measurable_const.indicator hE)
  have hmap_int :
      ∫⁻ z : ℂ, (Complex.gaussianPlanarDensity α (-z) *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (-z)) ∂volume =
      ∫⁻ z : ℂ, (Complex.gaussianPlanarDensity α z *
        E.indicator (fun _ ↦ (1 : ℝ≥0∞)) z) ∂Measure.map (fun z : ℂ ↦ -z) volume :=
    (lintegral_map hmeas_neg measurable_neg).symm
  rw [hcongr, hmap_int, (Measure.measurePreserving_neg (volume : Measure ℂ)).map_eq]
  rfl

/-- Reflection invariance of `circularGaussianMeasure s` under `z ↦ -z`. -/
theorem circularGaussianMeasure_map_neg (s : ℝ) :
    (circularGaussianMeasure s).map (fun z : ℂ ↦ -z) = circularGaussianMeasure s := by
  rw [circularGaussianMeasure_def, Measure.map_map measurable_neg (by fun_prop)]
  have hcomp : ((fun z : ℂ ↦ -z) ∘ fun z : ℂ ↦ (s : ℂ) * z) =
      (fun z : ℂ ↦ (s : ℂ) * z) ∘ (fun z : ℂ ↦ -z) := by ext z; simp [mul_neg]
  rw [hcomp, ← Measure.map_map (by fun_prop) measurable_neg, gaussianPlanarMeasure_map_neg]

/-! ### Part 2: Gaussian logarithmic kernel and convolution energy identity -/

/-- The Gaussian-smoothed logarithmic kernel
$\mathfrak{K}_s(w) = \int_{\mathbb{C}} -\log\|w + \sqrt{2}\,s\,z\|\,\gamma(dz)$. -/
noncomputable def gaussianLogKernel (s : ℝ) (w : ℂ) : ℝ :=
  ∫ z : ℂ, -Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖
    ∂(Complex.gaussianPlanarMeasure 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.gaussianLogKernel`. -/
theorem gaussianLogKernel_def (s : ℝ) (w : ℂ) :
    gaussianLogKernel s w =
      ∫ z : ℂ, -Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖
        ∂(Complex.gaussianPlanarMeasure 1) := by rfl

private lemma integrable_exp_neg_mul_norm_sub_sq_mul_neg_log_norm {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Integrable (fun u : ℂ ↦ Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖)) volume := by
  have hae0 : ∀ᵐ u : ℂ ∂volume, u ≠ 0 := Measure.ae_ne _ 0
  have hmeas : AEStronglyMeasurable
      (fun u : ℂ ↦ Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖)) volume := by
    fun_prop
  have hdom_ball : IntegrableOn
      (fun u : ℂ ↦ Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖))
      (Metric.ball (0 : ℂ) 1) volume := by
    have hlint : ∫⁻ u in Metric.ball (0 : ℂ) 1,
        ‖Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖)‖ₑ ∂volume < ⊤ := by
      calc ∫⁻ u in Metric.ball (0 : ℂ) 1,
            ‖Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖)‖ₑ ∂volume
          ≤ ∫⁻ u in Metric.ball (0 : ℂ) 1, logInvKernel (0 : ℂ) u ∂volume := by
            refine setLIntegral_mono_ae (measurable_logInvKernel_right (0 : ℂ)).aemeasurable ?_
            refine hae0.mono fun u hu0 hu ↦ ?_
            rw [Metric.mem_ball, dist_zero_right] at hu
            have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
            have hlog_nn : 0 ≤ -Real.log ‖u‖ :=
              neg_nonneg.mpr (Real.log_nonpos hu_pos.le hu.le)
            have hexp_le : Real.exp (-c * ‖u - w‖ ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
                (sq_nonneg _))
            rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le hlog_nn),
              logInvKernel_of_ne hu0.symm, dist_zero_left,
              Real.posLog_eq_log (by
                rw [abs_of_nonneg (inv_nonneg.mpr hu_pos.le)]
                exact ((one_lt_inv₀ hu_pos).mpr hu).le),
              Real.log_inv]
            exact ENNReal.ofReal_le_ofReal (by nlinarith)
        _ = ENNReal.ofReal (π / 2) := lintegral_logInvKernel_complex_ball
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ⟨hmeas.restrict, hlint⟩
  have hdom_compl : IntegrableOn
      (fun u : ℂ ↦ Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖))
      (Metric.ball (0 : ℂ) 1)ᶜ volume := by
    let g : ℂ → ℝ := fun u ↦ ((1 + 2 * ‖w‖ ^ 2) + 2 * ‖u - w‖ ^ 2) * Real.exp (-c * ‖u - w‖ ^ 2)
    have hg0 : Integrable (fun u : ℂ ↦ (c / π) * Real.exp (-c * ‖u‖ ^ 2)) volume := by
      simpa using (Complex.integrable_gaussianPlanarMeasure_iff hc.le).mp
        (Complex.integrable_norm_pow_gaussianPlanarMeasure hc 0)
    have hg2 : Integrable (fun u : ℂ ↦ ((c / π) * Real.exp (-c * ‖u‖ ^ 2)) * ‖u‖ ^ 2) volume := by
      simpa [smul_eq_mul, mul_comm] using (Complex.integrable_gaussianPlanarMeasure_iff hc.le).mp
        (Complex.integrable_norm_pow_gaussianPlanarMeasure hc 2)
    have hg0' : Integrable (fun u : ℂ ↦ Real.exp (-c * ‖u‖ ^ 2)) volume := by
      have h1 := hg0.const_mul (π / c)
      have heq : (fun u : ℂ ↦ (π / c) * ((c / π) * Real.exp (-c * ‖u‖ ^ 2))) =
          fun u : ℂ ↦ Real.exp (-c * ‖u‖ ^ 2) := by
        ext u; field_simp [hc.ne', Real.pi_pos.ne']
      rwa [heq] at h1
    have hg2' : Integrable (fun u : ℂ ↦ ‖u‖ ^ 2 * Real.exp (-c * ‖u‖ ^ 2)) volume := by
      have h1 := hg2.const_mul (π / c)
      have heq : (fun u : ℂ ↦ (π / c) * (((c / π) * Real.exp (-c * ‖u‖ ^ 2)) * ‖u‖ ^ 2)) =
          fun u : ℂ ↦ ‖u‖ ^ 2 * Real.exp (-c * ‖u‖ ^ 2) := by
        ext u; field_simp [hc.ne', Real.pi_pos.ne']
      rwa [heq] at h1
    have hg_int : Integrable g volume := by
      have hg_shift : Integrable
          (fun u : ℂ ↦ (1 + 2 * ‖w‖ ^ 2) * Real.exp (-c * ‖u‖ ^ 2) +
            2 * (‖u‖ ^ 2 * Real.exp (-c * ‖u‖ ^ 2))) volume :=
        (hg0'.const_mul _).add (hg2'.const_mul 2)
      have hcomp := hg_shift.comp_sub_right w
      have heq : (fun u : ℂ ↦ (1 + 2 * ‖w‖ ^ 2) * Real.exp (-c * ‖u - w‖ ^ 2) +
          2 * (‖u - w‖ ^ 2 * Real.exp (-c * ‖u - w‖ ^ 2))) = g := by
        ext u; dsimp only [g]; ring
      rwa [heq] at hcomp
    refine hg_int.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with u hu
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hu
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu
    have hlog_nn : 0 ≤ Real.log ‖u‖ := Real.log_nonneg hu
    have hlog_le : Real.log ‖u‖ ≤ ‖u‖ := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    have hnorm_sq : ‖u‖ ≤ (1 + 2 * ‖w‖ ^ 2) + 2 * ‖u - w‖ ^ 2 := by
      have h1 : ‖u‖ ≤ 1 + ‖u‖ ^ 2 := by nlinarith
      have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by simpa using norm_add_le (u - w) w
      have h2 : ‖u‖ ^ 2 ≤ 2 * ‖u - w‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        nlinarith [norm_nonneg u, norm_nonneg (u - w), norm_nonneg w, sq_nonneg (‖u - w‖ - ‖w‖)]
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg, abs_of_nonneg hlog_nn]
    dsimp only [g]
    nlinarith [Real.exp_pos (-c * ‖u - w‖ ^ 2)]
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : ℂ) 1)]
  exact hdom_ball.union hdom_compl

/-- For `s ≠ 0` and `w : ℂ`, `z ↦ -Real.log ‖w + (√2 * s) * z‖` is integrable with respect to
`Complex.gaussianPlanarMeasure 1`. -/
theorem integrable_neg_log_norm_add_gaussianPlanarMeasure {s : ℝ} (hs : s ≠ 0) (w : ℂ) :
    Integrable (fun z : ℂ ↦ -Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖)
      (Complex.gaussianPlanarMeasure 1) := by
  let r : ℝ := Real.sqrt 2 * s
  have hr : r ≠ 0 := mul_ne_zero (Real.sqrt_ne_zero'.mpr two_pos) hs
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  rw [Complex.integrable_gaussianPlanarMeasure_iff zero_le_one]
  let c : ℝ := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr hr2
  have hbase : Integrable (fun u : ℂ ↦ (1 / π) * (Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖)))
      volume :=
    (integrable_exp_neg_mul_norm_sub_sq_mul_neg_log_norm hc w).const_mul (1 / π)
  have hshift := hbase.comp_add_left w
  have hdil := hshift.comp_smul hr
  have heq : (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) •
      (-Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖)) =
      fun z : ℂ ↦ ((fun u : ℂ ↦ (1 / π) * (Real.exp (-c * ‖u - w‖ ^ 2) * (-Real.log ‖u‖))) ∘
        fun u : ℂ ↦ w + u) (r • z) := by
    ext z
    dsimp only [Function.comp_apply, r, c]
    have hr2_ne : (Real.sqrt 2 * s) ^ 2 ≠ 0 := hr2.ne'
    calc ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) •
          (-Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖)
        = ((1 / π) *
            Real.exp (-((Real.sqrt 2 * s) ^ 2)⁻¹ *
              ‖((Real.sqrt 2 * s : ℝ) : ℂ) * z‖ ^ 2)) *
            (-Real.log ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖) := by
          have hnorm_sq : ‖((Real.sqrt 2 * s : ℝ) : ℂ) * z‖ ^ 2 =
              (Real.sqrt 2 * s) ^ 2 * ‖z‖ ^ 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
          have harg : -1 * ‖z‖ ^ 2 =
              -((Real.sqrt 2 * s) ^ 2)⁻¹ * ‖((Real.sqrt 2 * s : ℝ) : ℂ) * z‖ ^ 2 := by
            rw [hnorm_sq]; field_simp [hr2_ne]
          rw [smul_eq_mul, harg]
      _ = (1 / π) *
            (Real.exp (-((Real.sqrt 2 * s) ^ 2)⁻¹ *
              ‖w + (Real.sqrt 2 * s) • z - w‖ ^ 2) *
            (-Real.log ‖w + (Real.sqrt 2 * s) • z‖)) := by
          rw [add_sub_cancel_left, Complex.real_smul]; ring
  rw [heq]
  exact hdil

/-- Symmetry of `PaperLib.MeasureTheory.gaussianLogKernel`:
`gaussianLogKernel s (-w) = gaussianLogKernel s w`. -/
theorem gaussianLogKernel_neg (s : ℝ) (w : ℂ) :
    gaussianLogKernel s (-w) = gaussianLogKernel s w := by
  have hmeas : Measurable (fun z : ℂ ↦ -Real.log ‖-w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖) := by
    fun_prop
  rw [gaussianLogKernel_def, gaussianLogKernel_def]
  have hmap := gaussianPlanarMeasure_map_neg (1 : ℝ)
  conv_lhs => rw [← hmap]
  rw [integral_map measurable_neg.aemeasurable hmeas.aestronglyMeasurable]
  congr 1; ext z
  have hnorm : ‖-w + ((Real.sqrt 2 * s : ℝ) : ℂ) * (-z)‖ =
      ‖w + ((Real.sqrt 2 * s : ℝ) : ℂ) * z‖ := by
    rw [← norm_neg]
    congr 1; ring
  rw [hnorm]

private lemma measurable_polarCoord_symm : Measurable Complex.polarCoord.symm := by
  have hcont : Continuous Complex.polarCoord.symm := by
    have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
      ext p; exact Complex.polarCoord_symm_apply p
    rw [heq]; fun_prop
  exact hcont.measurable

private lemma integrableOn_polarCoord_target_of_measurable {f : ℂ → ℝ} (hf_meas : Measurable f)
    (hf : Integrable f volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
      Complex.polarCoord.target volume := by
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.1 • f (Complex.polarCoord.symm p))
      (volume.restrict Complex.polarCoord.target) :=
    (continuous_fst.measurable.smul
      (hf_meas.comp measurable_polarCoord_symm)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have h_eq : Set.EqOn (fun p : ℝ × ℝ ↦ ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ)
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • ‖f (Complex.polarCoord.symm p)‖ₑ)
      Complex.polarCoord.target := by
    intro p hp
    dsimp only
    rw [eNorm_smul, Real.eNorm_eq_ofReal hp.1.le, smul_eq_mul]
  change (∫⁻ p in Complex.polarCoord.target, ‖p.1 • f (Complex.polarCoord.symm p)‖ₑ) < ⊤
  rw [setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet h_eq]
  exact (Complex.lintegral_comp_polarCoord_symm (fun z ↦ ‖f z‖ₑ)).trans_lt hf.2

private lemma circleIntegral_neg_log_norm_sub {a : ℝ} (ha : 0 < a) (w : ℂ) :
    (∫ θ in -π..π, -Real.log ‖circleMap 0 a θ - (-w)‖) =
      2 * π * (-Real.log a - Real.posLog (a⁻¹ * ‖w‖)) := by
  have hper : Function.Periodic (fun θ ↦ -Real.log ‖circleMap 0 a θ - (-w)‖) (2 * π) :=
    fun θ ↦ by simp [periodic_circleMap 0 a θ]
  rw [show (∫ θ in -π..π, -Real.log ‖circleMap 0 a θ - (-w)‖) =
      ∫ θ in 0..2 * π, -Real.log ‖circleMap 0 a θ - (-w)‖ by
    simpa [show -π + 2 * π = π by ring, zero_add] using hper.intervalIntegral_add_eq (-π) 0,
    intervalIntegral.integral_neg,
    show (∫ θ in 0..2 * π, Real.log ‖circleMap 0 a θ - (-w)‖) =
      (2 * π) * Real.circleAverage (fun z ↦ Real.log ‖z - (-w)‖) 0 a by
    rw [Real.circleAverage_def, smul_eq_mul,
      mul_inv_cancel_left₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)],
    circleAverage_log_norm_sub_const_eq_log_radius_add_posLog ha.ne', sub_neg_eq_add, zero_add]
  ring

private lemma radial_gaussianLogKernel_identity {s : ℝ} (hs : 0 < s) (w : ℂ) :
    gaussianLogKernel s w =
      ∫ r in Set.Ioi (0 : ℝ),
        (2 * r * Real.exp (-r ^ 2)) *
          (-Real.log (Real.sqrt 2 * s * r) -
            Real.posLog ((Real.sqrt 2 * s * r)⁻¹ * ‖w‖)) := by
  let a : ℝ := Real.sqrt 2 * s
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr two_pos) hs
  rw [gaussianLogKernel_def, Complex.integral_gaussianPlanarMeasure zero_le_one,
    ← Complex.integral_comp_polarCoord_symm]
  have htarget_meas : MeasurableSet Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have h_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 •
        (((1 / π) * Real.exp (-1 * ‖Complex.polarCoord.symm p‖ ^ 2)) •
          (-Real.log ‖w + (a : ℂ) * Complex.polarCoord.symm p‖)))
      (fun p : ℝ × ℝ ↦ (p.1 * ((1 / π) * Real.exp (-p.1 ^ 2))) *
        (-Real.log ‖circleMap 0 (a * p.1) p.2 - (-w)‖))
      Complex.polarCoord.target := by
    intro p hp
    dsimp only
    have hp1 : 0 < p.1 := hp.1
    rw [smul_eq_mul, smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp1]
    have hcirc : w + (a : ℂ) * Complex.polarCoord.symm p =
        circleMap 0 (a * p.1) p.2 - (-w) := by
      simp [Complex.polarCoord_symm_apply, circleMap, Complex.ofReal_mul, Complex.exp_mul_I]
      ring
    rw [hcirc]
    ring_nf
  have hint_orig : Integrable
      (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) •
        (-Real.log ‖w + (a : ℂ) * z‖)) volume :=
    (Complex.integrable_gaussianPlanarMeasure_iff zero_le_one).mp
      (integrable_neg_log_norm_add_gaussianPlanarMeasure hs.ne' w)
  have hmeas_orig : Measurable
      (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) •
        (-Real.log ‖w + (a : ℂ) * z‖)) := by fun_prop
  have hint_polar : IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.1 * ((1 / π) * Real.exp (-p.1 ^ 2))) *
        (-Real.log ‖circleMap 0 (a * p.1) p.2 - (-w)‖))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← Complex.polarCoord_target]
    exact (integrableOn_polarCoord_target_of_measurable hmeas_orig hint_orig).congr_fun h_eq
      htarget_meas
  change (∫ p in Complex.polarCoord.target,
      p.1 • (((1 / π) * Real.exp (-1 * ‖Complex.polarCoord.symm p‖ ^ 2)) •
        (-Real.log ‖w + (a : ℂ) * Complex.polarCoord.symm p‖))) = _
  rw [setIntegral_congr_fun htarget_meas h_eq, Complex.polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod _ hint_polar]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  dsimp only
  have hr_pos : 0 < r := hr
  have har_pos : 0 < a * r := mul_pos ha hr_pos
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    circleIntegral_neg_log_norm_sub har_pos w]
  dsimp only [a]
  field_simp [Real.pi_pos.ne']

private lemma radial_gaussianLogKernel_integrable {s : ℝ} (hs : 0 < s) (w : ℂ) :
    IntegrableOn (fun r : ℝ ↦
      (2 * r * Real.exp (-r ^ 2)) *
        (-Real.log (Real.sqrt 2 * s * r) -
          Real.posLog ((Real.sqrt 2 * s * r)⁻¹ * ‖w‖)))
      (Set.Ioi (0 : ℝ)) volume := by
  let a : ℝ := Real.sqrt 2 * s
  have ha : 0 < a := mul_pos (Real.sqrt_pos.mpr two_pos) hs
  have htarget_meas : MeasurableSet Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  have h_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 •
        (((1 / π) * Real.exp (-1 * ‖Complex.polarCoord.symm p‖ ^ 2)) •
          (-Real.log ‖w + (a : ℂ) * Complex.polarCoord.symm p‖)))
      (fun p : ℝ × ℝ ↦ (p.1 * ((1 / π) * Real.exp (-p.1 ^ 2))) *
        (-Real.log ‖circleMap 0 (a * p.1) p.2 - (-w)‖))
      Complex.polarCoord.target := by
    intro p hp
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    have hcirc : w + (a : ℂ) * Complex.polarCoord.symm p =
        circleMap 0 (a * p.1) p.2 - (-w) := by
      simp [Complex.polarCoord_symm_apply, circleMap, Complex.ofReal_mul, Complex.exp_mul_I]
      ring
    rw [hcirc]
    ring_nf
  have hint_orig : Integrable
      (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) •
        (-Real.log ‖w + (a : ℂ) * z‖)) volume :=
    (Complex.integrable_gaussianPlanarMeasure_iff zero_le_one).mp
      (integrable_neg_log_norm_add_gaussianPlanarMeasure hs.ne' w)
  have hmeas_orig : Measurable
      (fun z : ℂ ↦ ((1 / π) * Real.exp (-1 * ‖z‖ ^ 2)) •
        (-Real.log ‖w + (a : ℂ) * z‖)) := by fun_prop
  have hint_polar : Integrable
      (fun p : ℝ × ℝ ↦ (p.1 * ((1 / π) * Real.exp (-p.1 ^ 2))) *
        (-Real.log ‖circleMap 0 (a * p.1) p.2 - (-w)‖))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioo (-π) π))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← Complex.polarCoord_target]
    exact (integrableOn_polarCoord_target_of_measurable hmeas_orig hint_orig).congr_fun h_eq
      htarget_meas
  have h_outer : IntegrableOn
      (fun r : ℝ ↦ ∫ θ in Set.Ioo (-π) π,
        (r * ((1 / π) * Real.exp (-r ^ 2))) *
          (-Real.log ‖circleMap 0 (a * r) θ - (-w)‖))
      (Set.Ioi (0 : ℝ)) volume := hint_polar.integral_prod_left
  refine h_outer.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  dsimp only
  have hr_pos : 0 < r := hr
  have har_pos : 0 < a * r := mul_pos ha hr_pos
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    circleIntegral_neg_log_norm_sub har_pos w]
  dsimp only [a]
  field_simp [Real.pi_pos.ne']

/-- For `s > 0`, `gaussianLogKernel s` attains its global maximum at `0`. -/
theorem gaussianLogKernel_le_zero {s : ℝ} (hs : 0 < s) (w : ℂ) :
    gaussianLogKernel s w ≤ gaussianLogKernel s 0 := by
  rw [radial_gaussianLogKernel_identity hs w, radial_gaussianLogKernel_identity hs 0]
  refine setIntegral_mono_on (radial_gaussianLogKernel_integrable hs w)
    (radial_gaussianLogKernel_integrable hs 0) measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos : 0 < r := hr
  have hwt : 0 ≤ 2 * r * Real.exp (-r ^ 2) := by positivity
  simp only [norm_zero, mul_zero, Real.posLog_zero, sub_zero]
  refine mul_le_mul_of_nonneg_left ?_ hwt
  linarith [Real.posLog_nonneg (x := (Real.sqrt 2 * s * r)⁻¹ * ‖w‖)]

private lemma integrableOn_two_mul_mul_exp_neg_sq :
    IntegrableOn (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2)) (Set.Ioi (0 : ℝ)) volume := by
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2)) (2 * r * Real.exp (-r ^ 2)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).fun_neg
    convert h1.exp.neg using 1; ring
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
    (f := fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2)) (μ := (volume : Measure ℝ))
    (l := atTop) (b := fun n : ℕ ↦ (n : ℝ)) 1 0 ?_ tendsto_natCast_atTop_atTop ?_
  · intro n
    exact ((continuous_const.mul continuous_id).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)).integrableOn_Ioc
  · have heq : (fun n : ℕ ↦ ∫ r in (0 : ℝ)..(n : ℝ), ‖2 * r * Real.exp (-r ^ 2)‖) =
        fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ) ^ 2) := by
      ext n
      have hnn : Set.EqOn (fun r : ℝ ↦ ‖2 * r * Real.exp (-r ^ 2)‖)
          (fun r : ℝ ↦ 2 * r * Real.exp (-r ^ 2)) (Set.uIcc (0 : ℝ) n) := by
        intro r hr; rw [Set.uIcc_of_le (Nat.cast_nonneg n)] at hr
        have : 0 ≤ r := hr.1; exact Real.norm_of_nonneg (by positivity)
      rw [intervalIntegral.integral_congr hnn,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
          (((continuous_const.mul continuous_id).mul
            (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 n)]
      simp; ring
    rw [heq]
    have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
    simpa using tendsto_const_nhds.sub hlim

private lemma integral_two_mul_mul_exp_neg_sq :
    (∫ r in Set.Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2)) = 1 := by
  have hderiv : ∀ r : ℝ,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2)) (2 * r * Real.exp (-r ^ 2)) r := fun r ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).fun_neg
    convert h1.exp.neg using 1; ring
  refine tendsto_nhds_unique
    (intervalIntegral_tendsto_integral_Ioi 0 integrableOn_two_mul_mul_exp_neg_sq
      tendsto_natCast_atTop_atTop) ?_
  have heq : (fun n : ℕ ↦ ∫ r in (0 : ℝ)..(n : ℝ), 2 * r * Real.exp (-r ^ 2)) =
      fun n : ℕ ↦ 1 - Real.exp (-(n : ℝ) ^ 2) := by
    ext n
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp (continuous_pow 2).neg)).intervalIntegrable 0 n)]
    simp; ring
  rw [heq]
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ 2)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop))
  simpa using tendsto_const_nhds.sub hlim

/-- **Global upper bound**: for `s > 0` and any `w : ℂ`,
`gaussianLogKernel s w ≤ Real.log s⁻¹ + 1 / 4`. -/
theorem gaussianLogKernel_le_log_inv_add_quarter {s : ℝ} (hs : 0 < s) (w : ℂ) :
    gaussianLogKernel s w ≤ Real.log s⁻¹ + 1 / 4 := by
  refine (gaussianLogKernel_le_zero hs w).trans ?_
  rw [radial_gaussianLogKernel_identity hs 0]
  have hint_w := integrableOn_two_mul_mul_exp_neg_sq
  have hint_log : IntegrableOn (fun r : ℝ ↦ (2 * r * Real.exp (-r ^ 2)) * (-Real.log r))
      (Set.Ioi (0 : ℝ)) volume := by
    have h0 := radial_gaussianLogKernel_integrable hs 0
    have heq : Set.EqOn
        (fun r : ℝ ↦
          (2 * r * Real.exp (-r ^ 2)) *
            (-Real.log (Real.sqrt 2 * s * r) -
              Real.posLog ((Real.sqrt 2 * s * r)⁻¹ * ‖(0 : ℂ)‖)) +
          Real.log (Real.sqrt 2 * s) * (2 * r * Real.exp (-r ^ 2)))
        (fun r : ℝ ↦ (2 * r * Real.exp (-r ^ 2)) * (-Real.log r))
        (Set.Ioi (0 : ℝ)) := by
      intro r hr
      have hr_pos : 0 < r := hr
      have hsq2s : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr two_pos) hs
      simp only [norm_zero, mul_zero, Real.posLog_zero, sub_zero]
      rw [Real.log_mul hsq2s.ne' hr_pos.ne']
      ring
    exact (h0.add (hint_w.const_mul (Real.log (Real.sqrt 2 * s)))).congr_fun heq measurableSet_Ioi
  have hsplit : (∫ r in Set.Ioi (0 : ℝ),
      (2 * r * Real.exp (-r ^ 2)) *
        (-Real.log (Real.sqrt 2 * s * r) -
          Real.posLog ((Real.sqrt 2 * s * r)⁻¹ * ‖(0 : ℂ)‖))) =
      (-Real.log (Real.sqrt 2 * s)) * (∫ r in Set.Ioi (0 : ℝ), 2 * r * Real.exp (-r ^ 2)) +
      ∫ r in Set.Ioi (0 : ℝ), (2 * r * Real.exp (-r ^ 2)) * (-Real.log r) := by
    rw [← integral_const_mul, ← integral_add (hint_w.const_mul _) hint_log]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have hsq2s : 0 < Real.sqrt 2 * s := mul_pos (Real.sqrt_pos.mpr two_pos) hs
    simp only [norm_zero, mul_zero, Real.posLog_zero, sub_zero]
    rw [Real.log_mul hsq2s.ne' hr_pos.ne']
    ring
  rw [hsplit, integral_two_mul_mul_exp_neg_sq, mul_one]
  have hpiece1 : -Real.log (Real.sqrt 2 * s) ≤ Real.log s⁻¹ - 1 / 3 := by
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    rw [Real.log_mul hsq2.ne' hs.ne', Real.log_sqrt zero_le_two, Real.log_inv]
    have hexp2 : Real.exp (2 / 3 : ℝ) < 2 := by
      have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hcub : Real.exp (2 / 3 : ℝ) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt8 : Real.exp (2 / 3 : ℝ) ^ 3 < 2 ^ 3 := by
        rw [hcub, hsq]; nlinarith [Real.exp_pos 1]
      by_contra! hge
      have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := (Real.lt_log_iff_exp_lt two_pos).mpr hexp2
    linarith
  have hpiece2 :
      (∫ r in Set.Ioi (0 : ℝ), (2 * r * Real.exp (-r ^ 2)) * (-Real.log r)) ≤ 1 / 2 := by
    have h_union : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have h_disj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [h_union, setIntegral_union h_disj measurableSet_Ioi
      (hint_log.mono_set Set.Ioc_subset_Ioi_self)
      (hint_log.mono_set (Set.Ioi_subset_Ioi zero_le_one))]
    have h_tail : (∫ r in Set.Ioi (1 : ℝ), (2 * r * Real.exp (-r ^ 2)) * (-Real.log r)) ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioi fun r hr ↦ ?_
      have hr1 : 1 < r := hr
      have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1.le
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hlog_nn)
    have h_head :
        (∫ r in Set.Ioc (0 : ℝ) 1, (2 * r * Real.exp (-r ^ 2)) * (-Real.log r)) ≤ 1 / 2 := by
      have hcont2 : Continuous (fun r : ℝ ↦ -(r * Real.log r) * 2) :=
        Real.continuous_mul_log.neg.mul continuous_const
      have hint_2r :
          IntegrableOn (fun r : ℝ ↦ -(r * Real.log r) * 2) (Set.Ioc (0 : ℝ) 1) volume :=
        hcont2.integrableOn_Ioc
      calc (∫ r in Set.Ioc (0 : ℝ) 1, (2 * r * Real.exp (-r ^ 2)) * (-Real.log r))
          ≤ ∫ r in Set.Ioc (0 : ℝ) 1, -(r * Real.log r) * 2 := by
            refine setIntegral_mono_on (hint_log.mono_set Set.Ioc_subset_Ioi_self) hint_2r
              measurableSet_Ioc fun r hr ↦ ?_
            have hr0 : 0 < r := hr.1
            have hr1 : r ≤ 1 := hr.2
            have hlog_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le hr1)
            have hexp_le : Real.exp (-r ^ 2) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg r))
            have heq : -(r * Real.log r) * 2 = (2 * r * 1) * (-Real.log r) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hlog_nn
        _ = 1 / 2 := by
            rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one]
            have hF : ∀ r : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 - x ^ 2 * Real.log x / 2)
                (-(r * Real.log r)) r := fun r ↦ by
              by_cases hr : r = 0
              · subst hr; rw [hasDerivAt_iff_tendsto_slope_zero]
                have hslope : (fun t : ℝ ↦
                    t⁻¹ • ((0 + t) ^ 2 / 4 - (0 + t) ^ 2 * Real.log (0 + t) / 2 -
                      ((0 : ℝ) ^ 2 / 4 - (0 : ℝ) ^ 2 * Real.log 0 / 2))) =
                    fun t : ℝ ↦ t / 4 - t * Real.log t / 2 := by
                  ext t; by_cases ht : t = 0
                  · simp [ht]
                  · rw [zero_add, smul_eq_mul]; field_simp [ht]; ring
                rw [hslope]
                have hcont : Continuous fun t : ℝ ↦ t / 4 - t * Real.log t / 2 :=
                  (continuous_id.div_const 4).sub (Real.continuous_mul_log.div_const 2)
                simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                  (nhdsWithin_le_nhds (s := {0}ᶜ))
              · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by
                  simpa using hasDerivAt_pow 2 r
                convert (hpow.div_const 4).sub ((hpow.mul (Real.hasDerivAt_log hr)).div_const 2)
                  using 1
                field_simp [hr]; ring
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hF r)
              (Real.continuous_mul_log.neg.intervalIntegrable 0 1)]
            norm_num
    linarith
  linarith

/-- **Separated upper bound**: for `s > 0` and `w ≠ 0`,
`gaussianLogKernel s w ≤ -Real.log ‖w‖`. -/
theorem gaussianLogKernel_le_neg_log_norm {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : w ≠ 0) :
    gaussianLogKernel s w ≤ -Real.log ‖w‖ := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [radial_gaussianLogKernel_identity hs w]
  have hint_rhs := integrableOn_two_mul_mul_exp_neg_sq.mul_const (-Real.log ‖w‖)
  calc (∫ r in Set.Ioi (0 : ℝ),
        (2 * r * Real.exp (-r ^ 2)) *
          (-Real.log (Real.sqrt 2 * s * r) -
            Real.posLog ((Real.sqrt 2 * s * r)⁻¹ * ‖w‖)))
      ≤ ∫ r in Set.Ioi (0 : ℝ), (2 * r * Real.exp (-r ^ 2)) * (-Real.log ‖w‖) := by
        refine setIntegral_mono_on (radial_gaussianLogKernel_integrable hs w) hint_rhs
          measurableSet_Ioi fun r hr ↦ ?_
        have hr_pos : 0 < r := hr
        have har_pos : 0 < Real.sqrt 2 * s * r :=
          mul_pos (mul_pos (Real.sqrt_pos.mpr two_pos) hs) hr_pos
        have hwt : 0 ≤ 2 * r * Real.exp (-r ^ 2) := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hwt
        by_cases hle : 1 ≤ (Real.sqrt 2 * s * r)⁻¹ * ‖w‖
        · rw [Real.posLog_eq_log (by
            rwa [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr har_pos.le) hw_pos.le)]),
            Real.log_mul (inv_ne_zero har_pos.ne') hw_pos.ne', Real.log_inv]
          linarith
        · push Not at hle
          have hlt : ‖w‖ < Real.sqrt 2 * s * r := by
            have := mul_lt_mul_of_pos_left hle har_pos
            rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ har_pos.ne', one_mul] at this
          have hlog_lt : Real.log ‖w‖ < Real.log (Real.sqrt 2 * s * r) :=
            Real.log_lt_log hw_pos hlt
          linarith [Real.posLog_nonneg (x := (Real.sqrt 2 * s * r)⁻¹ * ‖w‖)]
    _ = -Real.log ‖w‖ := by
        rw [integral_mul_const, integral_two_mul_mul_exp_neg_sq, one_mul]

end PaperLib.MeasureTheory
