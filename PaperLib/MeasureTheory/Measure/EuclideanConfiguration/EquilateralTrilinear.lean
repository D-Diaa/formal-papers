/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.MeasureTheory.Measure.EuclideanConfiguration.EquilateralRadon
public import PaperLib.MeasureTheory.Geometric.RieszEnergy

import PaperLib.MeasureTheory.Geometric.RieszFourierEnergy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.Decay

/-!
# Trilinear Fourier–Riesz–Plancherel Estimates for Equilateral Configurations in $\mathbb{R}^4$

This module constructs a smooth compactly supported unit-ball mollifier on $\mathbb{R}^4$, its
rescaled probability-measure convolutions, and the trilinear equilateral configuration functional
against `PaperLib.MeasureTheory.equilConfigMeasure`, proving:

1. Exact Fourier-inversion representation of the mollified trilinear functional as the real part
   of a two-frequency integral weighted by `PaperLib.MeasureTheory.equilFourierKernel`.
2. Universal Frostman–Riesz–Plancherel high-frequency tail decay $O(M^{-7/256})$ outside
   $B(0, M) \times B(0, M)$ ($M \ge 16$) uniform in the mollification radius $r > 0$ for every
   $(4 - 1/64, 2, \infty)$-Frostman probability measure on $\mathbb{R}^4$.
3. Low-frequency box comparison on $B(0, M) \times B(0, M)$ between scales $0 < \varepsilon \le
\rho$.

## Main definitions

* `PaperLib.MeasureTheory.volUnitBall4`: Lebesgue volume of the unit ball in $\mathbb{R}^4$.
* `PaperLib.MeasureTheory.equilMollifier`, `PaperLib.MeasureTheory.equilMollifierC`: smooth radial
  unit-ball mollifier on $\mathbb{R}^4$ and its complex coercion.
* `PaperLib.MeasureTheory.mollifyMeasure`, `PaperLib.MeasureTheory.mollifyMeasureC`: rescaled
  mollification of a Borel measure on $\mathbb{R}^4$.
* `PaperLib.MeasureTheory.equilTrilinear`, `PaperLib.MeasureTheory.equilFreqIntegrand`: trilinear
  equilateral configuration functional and two-frequency Fourier integrand.

## Main results

* `PaperLib.MeasureTheory.equilTrilinear_eq_re_integral_fourier`: Fourier-inversion identity for
  `equilTrilinear (mollifyMeasure μ r)`.
* `PaperLib.MeasureTheory.high_freq_tail_norm_le`: uniform $O(M^{-7/256})$ high-frequency tail
  estimate for $(4 - 1/64, 2, \infty)$-Frostman probability measures.
* `PaperLib.MeasureTheory.low_freq_box_diff_le`: low-frequency box comparison bound.

## References

* A. Iosevich and B. Liu, *Equilateral triangles in subsets of $\mathbb{R}^d$ of large Hausdorff
  dimension*, Israel Journal of Mathematics **231** (2019), 123–142.
* P. Mattila, *Fourier Analysis and Hausdorff Dimension*, Cambridge University Press, 2015.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal RealInnerProductSpace
  Topology

namespace PaperLib.MeasureTheory

/-! ### Four-dimensional ball volumes and smooth unit-ball mollifier -/

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- Lebesgue volume of the unit ball $B(0, 1) \subset \mathbb{R}^4$. -/
@[expose] def volUnitBall4 : ℝ := volume.real (Metric.ball (0 : E4) 1)

/-- Strict positivity of `volUnitBall4`. -/
theorem volUnitBall4_pos : 0 < volUnitBall4 := by
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E4) one_pos).ne' measure_ball_lt_top.ne

/-- Volume scaling for open balls in $\mathbb{R}^4$. -/
theorem volume_ball_four (x : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r ^ 4 * volUnitBall4 := by
  have h1 := EuclideanSpace.volume_ball (Fin 4) x r
  have h0 := EuclideanSpace.volume_ball (Fin 4) (0 : E4) 1
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at h1 h0
  rw [measureReal_def, h1, ← h0, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ← measureReal_def, ← volUnitBall4]

/-- Volume scaling for closed balls in $\mathbb{R}^4$. -/
theorem volume_closedBall_four (x : E4) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ 4 * volUnitBall4 := by
  rw [measureReal_def, Measure.addHaar_closedBall_eq_addHaar_ball, ← measureReal_def,
    volume_ball_four x hr]

private def equilBump : ContDiffBump (0 : E4) where
  rIn := 4095 / 4096
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Normalized smooth radial bump function supported in $B(0, 1) \subset \mathbb{R}^4$. -/
def equilMollifier : E4 → ℝ := equilBump.normed volume

/-- Complex-valued coercion of `equilMollifier`. -/
@[expose] def equilMollifierC : E4 → ℂ := fun x ↦ (equilMollifier x : ℂ)

/-- Pointwise nonnegativity of `equilMollifier`. -/
theorem equilMollifier_nonneg (x : E4) : 0 ≤ equilMollifier x := by
  exact equilBump.nonneg_normed x

private lemma contDiff_equilMollifier : ContDiff ℝ ∞ equilMollifier := equilBump.contDiff_normed

/-- Continuity of `equilMollifier`. -/
@[fun_prop]
theorem continuous_equilMollifier : Continuous equilMollifier := by
  exact equilBump.continuous_normed

private lemma integrable_equilMollifier : Integrable equilMollifier volume :=
  equilBump.integrable_normed

private lemma integral_equilMollifier : ∫ x, equilMollifier x = 1 := equilBump.integral_normed

private lemma hasCompactSupport_equilMollifier : HasCompactSupport equilMollifier :=
  equilBump.hasCompactSupport_normed

/-- Vanishing of `equilMollifier` outside the open unit ball. -/
theorem equilMollifier_eq_zero_of_one_le_norm {x : E4} (hx : 1 ≤ ‖x‖) :
    equilMollifier x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support equilMollifier := hne
  rw [equilMollifier, equilBump.support_normed_eq, equilBump, Metric.mem_ball,
    dist_zero_right] at hmem
  linarith

/-- Sharp pointwise $L^\infty$ bound on `equilMollifier`. -/
theorem equilMollifier_le (x : E4) :
    equilMollifier x ≤ (4096 / 4095 : ℝ) ^ 4 / volUnitBall4 := by
  have h := equilBump.normed_le_div_measure_closedBall_rOut volume (4096 / 4095)
    (by simp [equilBump]) x
  have hvol : volume.real (Metric.closedBall (0 : E4) equilBump.rOut) = volUnitBall4 := by
    change volume.real (Metric.closedBall (0 : E4) 1) = volUnitBall4
    rw [volume_closedBall_four 0 zero_le_one, one_pow, one_mul]
  rwa [finrank_euclideanSpace_fin, hvol] at h

private lemma contDiff_equilMollifierC : ContDiff ℝ ∞ equilMollifierC :=
  Complex.ofRealCLM.contDiff.comp contDiff_equilMollifier

private lemma hasCompactSupport_equilMollifierC : HasCompactSupport equilMollifierC :=
  hasCompactSupport_equilMollifier.comp_left Complex.ofReal_zero

private lemma integrable_equilMollifierC : Integrable equilMollifierC volume :=
  integrable_equilMollifier.ofReal

/-- Zero-frequency normalization `𝓕 equilMollifierC 0 = 1`. -/
@[simp]
theorem fourier_equilMollifierC_zero : 𝓕 equilMollifierC 0 = 1 := by
  rw [Real.fourier_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul]
  change ∫ v, Complex.ofRealCLM (equilMollifier v) = 1
  rw [Complex.ofRealCLM.integral_comp_comm integrable_equilMollifier, integral_equilMollifier]
  rfl

private lemma norm_fourier_equilMollifierC_le_one (ξ : E4) :
    ‖𝓕 equilMollifierC ξ‖ ≤ 1 := by
  refine (Real.norm_fourier_le_integral_norm equilMollifierC ξ).trans_eq ?_
  have hcongr : (fun v : E4 ↦ ‖equilMollifierC v‖) = equilMollifier := by
    ext v
    simp [equilMollifierC, abs_of_nonneg (equilMollifier_nonneg v)]
  rw [hcongr, integral_equilMollifier]

/-- Continuity of `𝓕 equilMollifierC`. -/
@[fun_prop]
theorem continuous_fourier_equilMollifierC : Continuous (𝓕 equilMollifierC) := by
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ integrable_equilMollifierC

private lemma integrable_fourier_equilMollifierC : Integrable (𝓕 equilMollifierC) volume := by
  let s : SchwartzMap E4 ℂ :=
    hasCompactSupport_equilMollifierC.toSchwartzMap contDiff_equilMollifierC
  let g : SchwartzMap E4 ℂ := 𝓕 s
  have hcoe : (g : E4 → ℂ) = 𝓕 equilMollifierC := by
    rw [SchwartzMap.fourier_coe,
      funext (hasCompactSupport_equilMollifierC.toSchwartzMap_toFun contDiff_equilMollifierC)]
  exact hcoe ▸ g.integrable

/-! ### Mollified probability measures and convolution Fourier transform -/

/-- Convolution `r⁻¹ ^ 4 * ∫ y, equilMollifier (r⁻¹ • (x - y)) ∂μ` of a Borel measure on
$\mathbb{R}^4$ with `equilMollifier` at scale $r$. -/
@[expose] def mollifyMeasure (μ : Measure E4) (r : ℝ) (x : E4) : ℝ :=
  r⁻¹ ^ 4 * ∫ y, equilMollifier (r⁻¹ • (x - y)) ∂μ

/-- Complex-valued coercion of `mollifyMeasure`. -/
@[expose] def mollifyMeasureC (μ : Measure E4) (r : ℝ) (x : E4) : ℂ :=
  (mollifyMeasure μ r x : ℂ)

/-- Nonnegativity of `mollifyMeasure`. -/
theorem mollifyMeasure_nonneg (μ : Measure E4) {r : ℝ} (hr : 0 < r) (x : E4) :
    0 ≤ mollifyMeasure μ r x := by
  exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ equilMollifier_nonneg _)

/-- Vanishing of `mollifyMeasure μ r x` when `y ↦ equilMollifier (r⁻¹ • (x - y))` vanishes
`μ`-almost everywhere. -/
theorem mollifyMeasure_eq_zero_of_ae_zero (μ : Measure E4) (r : ℝ) {x : E4}
    (h : (fun y : E4 ↦ equilMollifier (r⁻¹ • (x - y))) =ᵐ[μ] 0) :
    mollifyMeasure μ r x = 0 := by
  rw [mollifyMeasure, show (∫ y, equilMollifier (r⁻¹ • (x - y)) ∂μ) = 0 by
    simpa using integral_congr_ae h, mul_zero]

/-- Continuity of `mollifyMeasure` for any finite Borel measure `μ`. -/
@[fun_prop]
theorem continuous_mollifyMeasure (μ : Measure E4) [IsFiniteMeasure μ] (r : ℝ) :
    Continuous (mollifyMeasure μ r) := by
  refine continuous_const.mul ?_
  refine continuous_of_dominated
    (bound := fun _ ↦ (4096 / 4095 : ℝ) ^ 4 / volUnitBall4)
    (fun x ↦ (continuous_equilMollifier.comp
      ((continuous_const.sub continuous_id).const_smul r⁻¹)).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ ?_)
    (integrable_const _)
    (Eventually.of_forall fun y ↦ continuous_equilMollifier.comp
      ((continuous_id.sub continuous_const).const_smul r⁻¹))
  rw [Real.norm_of_nonneg (equilMollifier_nonneg _)]
  exact equilMollifier_le _

private lemma map_smul_volume_four {r : ℝ} (hr : 0 < r) :
    Measure.map (r • ·) (volume : Measure E4) = ENNReal.ofReal (r⁻¹ ^ 4) • volume := by
  rw [Measure.map_addHaar_smul volume hr.ne', finrank_euclideanSpace_fin]
  congr 2
  rw [abs_inv, abs_pow, abs_of_pos hr, inv_pow]

private lemma integral_rescaled_equilMollifier {r : ℝ} (hr : 0 < r) (y : E4) :
    ∫ x : E4, r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y)) = 1 := by
  have hsub : (∫ x : E4, r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y))) =
      r⁻¹ ^ 4 * ∫ z : E4, equilMollifier (r⁻¹ • z) := by
    rw [integral_const_mul,
      integral_sub_right_eq_self (fun z : E4 ↦ equilMollifier (r⁻¹ • z)) y]
  rw [hsub]
  have hchg : ∫ u : E4, equilMollifier u =
      r⁻¹ ^ 4 * ∫ z : E4, equilMollifier (r⁻¹ • z) := by
    calc ∫ u : E4, equilMollifier u
        = ∫ u : E4, equilMollifier (r⁻¹ • (r • u)) := by
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          dsimp only
          rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      _ = ∫ z : E4, equilMollifier (r⁻¹ • z) ∂(Measure.map (r • ·) volume) :=
          (integral_map (measurable_const_smul r).aemeasurable
            (continuous_equilMollifier.comp (continuous_const_smul r⁻¹)).aestronglyMeasurable).symm
      _ = r⁻¹ ^ 4 * ∫ z : E4, equilMollifier (r⁻¹ • z) := by
          rw [map_smul_volume_four hr, integral_smul_measure,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [← hchg, integral_equilMollifier]

private lemma lintegral_rescaled_equilMollifier {r : ℝ} (hr : 0 < r) (y : E4) :
    ∫⁻ x : E4, ENNReal.ofReal (r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y))) = 1 := by
  have hint : Integrable (fun x : E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y))) volume := by
    have hc : Continuous (fun x : E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y))) :=
      continuous_const.mul
        (continuous_equilMollifier.comp ((continuous_id.sub continuous_const).const_smul r⁻¹))
    have hcs : HasCompactSupport (fun x : E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y))) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y r) fun x hx ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      rw [not_le] at hgt
      have h1 : 1 ≤ ‖r⁻¹ • (x - y)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact (one_le_inv_mul₀ hr).mpr hgt.le
      exact hx (by simp [equilMollifier_eq_zero_of_one_le_norm h1])
    exact hc.integrable_of_hasCompactSupport hcs
  have hnn : 0 ≤ᵐ[volume] fun x : E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y)) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (equilMollifier_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_rescaled_equilMollifier hr y,
    ENNReal.ofReal_one]

private lemma integrable_kernel_prod (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : E4 × E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (q.1 - q.2)))
      (volume.prod μ) := by
  have hcont : Continuous (fun q : E4 × E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (q.1 - q.2))) :=
    continuous_const.mul
      (continuous_equilMollifier.comp ((continuous_fst.sub continuous_snd).const_smul r⁻¹))
  have hnn : 0 ≤ᵐ[volume.prod μ]
      fun q : E4 × E4 ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (q.1 - q.2)) :=
    Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (equilMollifier_nonneg _)
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn]
  let g : E4 × E4 → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (q.1 - q.2)))
  have hg_meas : Measurable g := ENNReal.measurable_ofReal.comp hcont.measurable
  change ∫⁻ q, g q ∂(volume.prod μ) < ⊤
  rw [lintegral_prod_symm g hg_meas.aemeasurable]
  simp_rw [g, lintegral_rescaled_equilMollifier hr]
  simp

/-- Integrability and unit total integral of `mollifyMeasure μ r` for any probability measure `μ`
and $r > 0$. -/
theorem integrable_mollifyMeasure (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    Integrable (mollifyMeasure μ r) volume ∧ ∫ x, mollifyMeasure μ r x = 1 := by
  have hprod := integrable_kernel_prod μ hr
  have heq : mollifyMeasure μ r =
      fun x ↦ ∫ y, r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y)) ∂μ := by
    ext x
    rw [mollifyMeasure, integral_const_mul]
  rw [heq]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [← integral_prod _ hprod, integral_prod_symm _ hprod]
  simp_rw [integral_rescaled_equilMollifier hr]
  simp

private lemma fourier_mollifyMeasureC (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) (ξ : E4) :
    𝓕 (mollifyMeasureC μ r) ξ = fourierMeasure μ ξ * 𝓕 equilMollifierC (r • ξ) := by
  let kR : E4 × E4 → ℝ := fun q ↦ r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (q.1 - q.2))
  have hkR_cont : Continuous kR :=
    continuous_const.mul
      (continuous_equilMollifier.comp ((continuous_fst.sub continuous_snd).const_smul r⁻¹))
  let H : E4 × E4 → ℂ := fun q ↦ expChar ξ q.1 * (kR q : ℂ)
  have hH_cont : Continuous H :=
    ((continuous_expChar ξ).comp continuous_fst).mul (Complex.continuous_ofReal.comp hkR_cont)
  have hH_int : Integrable H (volume.prod μ) := by
    refine (integrable_kernel_prod μ hr).mono' hH_cont.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [H, kR]
    rw [norm_mul, norm_expChar, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (equilMollifier_nonneg _))]
  have hexp_eq : ∀ x w : E4,
      Complex.exp (↑(-2 * Real.pi * ⟪x, w⟫_ℝ) * Complex.I) = expChar w x := fun x w ↦ by
    rw [expChar_def, real_inner_comm w x]
    congr 1
    push_cast
    ring
  have hlhs : ∫ x, (∫ y, H (x, y) ∂μ) = 𝓕 (mollifyMeasureC μ r) ξ := by
    rw [Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hint_y : Integrable (fun y ↦ kR (x, y)) μ :=
      (integrable_const (r⁻¹ ^ 4 * ((4096 / 4095 : ℝ) ^ 4 / volUnitBall4))).mono'
        (hkR_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          dsimp only [kR]
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (equilMollifier_nonneg _))]
          exact mul_le_mul_of_nonneg_left (equilMollifier_le _) (by positivity))
    dsimp only [H]
    rw [integral_const_mul]
    change expChar ξ x * ∫ y, Complex.ofRealCLM (kR (x, y)) ∂μ = _
    rw [Complex.ofRealCLM.integral_comp_comm hint_y]
    change expChar ξ x * ↑(∫ y, r⁻¹ ^ 4 * equilMollifier (r⁻¹ • (x - y)) ∂μ) = _
    rw [integral_const_mul, smul_eq_mul, hexp_eq x ξ]
    rfl
  have hrhs_inner : ∀ y : E4, ∫ x, H (x, y) = expChar ξ y * 𝓕 equilMollifierC (r • ξ) := by
    intro y
    have hsplit : ∀ x : E4, H (x, y) = expChar ξ y *
        (r⁻¹ ^ 4 • (expChar ξ (x - y) * equilMollifierC (r⁻¹ • (x - y)))) := fun x ↦ by
      have hexp_split : expChar ξ x = expChar ξ y * expChar ξ (x - y) := by
        conv_lhs => rw [show x = y + (x - y) from (add_sub_cancel y x).symm, expChar_add_right]
      dsimp only [H, kR, equilMollifierC]
      rw [hexp_split, Complex.real_smul]
      push_cast
      ring
    simp_rw [hsplit, integral_const_mul, integral_smul]
    congr 1
    rw [integral_sub_right_eq_self
      (fun z : E4 ↦ expChar ξ z * equilMollifierC (r⁻¹ • z)) y]
    have hscale : ∫ u : E4, expChar (r • ξ) u * equilMollifierC u =
        r⁻¹ ^ 4 • ∫ z : E4, expChar ξ z * equilMollifierC (r⁻¹ • z) := by
      calc ∫ u : E4, expChar (r • ξ) u * equilMollifierC u
          = ∫ u : E4, expChar ξ (r • u) * equilMollifierC (r⁻¹ • (r • u)) := by
            refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
            dsimp only
            rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul, expChar_def, expChar_def,
              inner_smul_left, inner_smul_right]
            simp
        _ = ∫ z : E4, expChar ξ z * equilMollifierC (r⁻¹ • z) ∂(Measure.map (r • ·) volume) :=
            (integral_map (measurable_const_smul r).aemeasurable
              ((continuous_expChar ξ).mul
                (contDiff_equilMollifierC.continuous.comp
                  (continuous_const_smul r⁻¹))).measurable.aestronglyMeasurable).symm
        _ = r⁻¹ ^ 4 • ∫ z : E4, expChar ξ z * equilMollifierC (r⁻¹ • z) := by
            rw [map_smul_volume_four hr, integral_smul_measure,
              ENNReal.toReal_ofReal (by positivity)]
    rw [← hscale, Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [smul_eq_mul, hexp_eq u (r • ξ)]
  calc 𝓕 (mollifyMeasureC μ r) ξ
      = ∫ x, (∫ y, H (x, y) ∂μ) := hlhs.symm
    _ = ∫ p, H p ∂(volume.prod μ) := (integral_prod H hH_int).symm
    _ = ∫ y, (∫ x, H (x, y)) ∂μ := integral_prod_symm H hH_int
    _ = ∫ y, expChar ξ y * 𝓕 equilMollifierC (r • ξ) ∂μ := by simp_rw [hrhs_inner]
    _ = fourierMeasure μ ξ * 𝓕 equilMollifierC (r • ξ) := by
        rw [integral_mul_const, fourierMeasure_def]

private lemma norm_fourier_mollifyMeasureC_le_fourierMeasure (μ : Measure E4)
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) (ξ : E4) :
    ‖𝓕 (mollifyMeasureC μ r) ξ‖ ≤ ‖fourierMeasure μ ξ‖ := by
  rw [fourier_mollifyMeasureC μ hr ξ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_fourier_equilMollifierC_le_one _)

private lemma norm_fourier_mollifyMeasureC_le_one (μ : Measure E4)
    [IsProbabilityMeasure μ] {r : ℝ} (hr : 0 < r) (ξ : E4) :
    ‖𝓕 (mollifyMeasureC μ r) ξ‖ ≤ 1 :=
  (norm_fourier_mollifyMeasureC_le_fourierMeasure μ hr ξ).trans (norm_fourierMeasure_le_one μ ξ)

private lemma integrable_fourier_mollifyMeasureC (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    Integrable (𝓕 (mollifyMeasureC μ r)) volume := by
  have hscaled : Integrable (fun ξ : E4 ↦ 𝓕 equilMollifierC (r • ξ)) volume := by
    have hmap : Integrable (𝓕 equilMollifierC) (Measure.map (r • ·) volume) := by
      rw [map_smul_volume_four hr]
      exact integrable_fourier_equilMollifierC.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure
      continuous_fourier_equilMollifierC.measurable.aestronglyMeasurable
      (measurable_const_smul r).aemeasurable).mp hmap
  have hcont : Continuous (𝓕 (mollifyMeasureC μ r)) := by
    have heq : 𝓕 (mollifyMeasureC μ r) =
        fun ξ ↦ fourierMeasure μ ξ * 𝓕 equilMollifierC (r • ξ) :=
      funext (fourier_mollifyMeasureC μ hr)
    rw [heq]
    exact (continuous_fourierMeasure μ).mul
      (continuous_fourier_equilMollifierC.comp (continuous_const_smul r))
  refine hscaled.norm.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
  rw [fourier_mollifyMeasureC μ hr ξ, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_fourierMeasure_le_one μ ξ)

private lemma fourier_real_neg {g : E4 → ℝ} (w : E4) :
    𝓕 (fun x ↦ (g x : ℂ)) (-w) = starRingEnd ℂ (𝓕 (fun x ↦ (g x : ℂ)) w) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  simp only [smul_eq_mul, inner_neg_right, map_mul, ← Complex.exp_conj,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  congr 1
  push_cast
  ring

/-! ### Trilinear equilateral configuration functional and Fourier representation -/

/-- Trilinear configuration integral
$\int_{\mathbb{R}^4} \int g(z + u)\,g(z + v)\,g(z)\,d\nu(u, v)\,dz$ against
`equilConfigMeasure`. -/
@[expose] def equilTrilinear (g : E4 → ℝ) : ℝ :=
  ∫ z : E4, ∫ uv : E4 × E4, g (z + uv.1) * g (z + uv.2) * g z ∂equilConfigMeasure

/-- Outer-integral difference formula for `equilTrilinear` on integrable slice profiles. -/
theorem equilTrilinear_sub_eq {w g : E4 → ℝ}
    (hw : Integrable (fun z : E4 ↦ ∫ uv, w (z + uv.1) * w (z + uv.2) * w z
      ∂equilConfigMeasure) volume)
    (hg : Integrable (fun z : E4 ↦ ∫ uv, g (z + uv.1) * g (z + uv.2) * g z
      ∂equilConfigMeasure) volume) :
    equilTrilinear w - equilTrilinear g =
      ∫ z : E4, ((∫ uv, w (z + uv.1) * w (z + uv.2) * w z ∂equilConfigMeasure) -
        ∫ uv, g (z + uv.1) * g (z + uv.2) * g z ∂equilConfigMeasure) := by
  exact (integral_sub hw hg).symm

/-- Two-frequency Fourier integrand representing `equilTrilinear (mollifyMeasure μ r)`. -/
@[expose] def equilFreqIntegrand (μ : Measure E4) (r : ℝ) (p : E4 × E4) : ℂ :=
  𝓕 (mollifyMeasureC μ r) p.1 * 𝓕 (mollifyMeasureC μ r) p.2 *
    starRingEnd ℂ (𝓕 (mollifyMeasureC μ r) (p.1 + p.2)) * equilFourierKernel p.1 p.2

/-- Integrability of `equilFreqIntegrand μ r` on $\mathbb{R}^4 \times \mathbb{R}^4$. -/
theorem integrable_equilFreqIntegrand (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    Integrable (equilFreqIntegrand μ r) (volume.prod volume) := by
  have hint := integrable_fourier_mollifyMeasureC μ hr
  have hprod : Integrable
      (fun p : E4 × E4 ↦ ‖𝓕 (mollifyMeasureC μ r) p.1‖ * ‖𝓕 (mollifyMeasureC μ r) p.2‖)
      (volume.prod volume) :=
    hint.norm.mul_prod hint.norm
  have hcont_four : Continuous (𝓕 (mollifyMeasureC μ r)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (integrable_mollifyMeasure μ hr).1.ofReal
  have hcont : Continuous (equilFreqIntegrand μ r) := by
    unfold equilFreqIntegrand
    refine (((hcont_four.comp continuous_fst).mul (hcont_four.comp continuous_snd)).mul ?_).mul
      continuous_equilFourierKernel
    exact Complex.continuous_conj.comp (hcont_four.comp (continuous_fst.add continuous_snd))
  refine hprod.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
  dsimp only [equilFreqIntegrand]
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
  have h1 := norm_fourier_mollifyMeasureC_le_one μ hr (p.1 + p.2)
  have h2 := norm_equilFourierKernel_le_one p.1 p.2
  have h12 : ‖𝓕 (mollifyMeasureC μ r) (p.1 + p.2)‖ * ‖equilFourierKernel p.1 p.2‖ ≤ 1 := by
    calc ‖𝓕 (mollifyMeasureC μ r) (p.1 + p.2)‖ * ‖equilFourierKernel p.1 p.2‖
        ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [mul_assoc (_ * _)]
  exact mul_le_of_le_one_right (by positivity) h12

/-- **Trilinear Fourier-inversion identity**: for any Borel probability measure $\mu$ on
$\mathbb{R}^4$ and scale $r > 0$, `equilTrilinear (mollifyMeasure μ r)` equals the real part of
the two-frequency integral of `equilFreqIntegrand μ r`. -/
theorem equilTrilinear_eq_re_integral_fourier (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) :
    equilTrilinear (mollifyMeasure μ r) =
      (∫ p : E4 × E4, equilFreqIntegrand μ r p).re := by
  let f := mollifyMeasure μ r
  let fC := mollifyMeasureC μ r
  have hf_cont : Continuous f := continuous_mollifyMeasure μ r
  have hfC_cont : Continuous fC := Complex.continuous_ofReal.comp hf_cont
  have hf_int : Integrable f volume := (integrable_mollifyMeasure μ hr).1
  have hfC_int : Integrable fC volume := hf_int.ofReal
  have hfour_int : Integrable (𝓕 fC) volume := integrable_fourier_mollifyMeasureC μ hr
  have hfour_cont : Continuous (𝓕 fC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfC_int
  have hinv : ∀ w : E4, fC w = ∫ ξ : E4, expChar (-ξ) w * 𝓕 fC ξ := fun w ↦ by
    have h1 := congrFun (hfC_cont.fourierInv_fourier_eq hfC_int hfour_int) w
    rw [← h1, Real.fourierInv_eq']
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [smul_eq_mul, expChar_def, inner_neg_left]
    congr 2
    push_cast
    ring
  let μ₁ := (volume : Measure E4).prod equilConfigMeasure
  let μ₂ := (volume : Measure E4).prod (volume : Measure E4)
  let H : (E4 × (E4 × E4)) × (E4 × E4) → ℂ := fun q ↦
    (expChar (-q.2.1) q.1.2.1 * expChar (-q.2.2) q.1.2.2) *
      (expChar (-(q.2.1 + q.2.2)) q.1.1 * fC q.1.1) *
      (𝓕 fC q.2.1 * 𝓕 fC q.2.2)
  have hH_cont : Continuous H := by
    have hc1 : Continuous fun q : (E4 × (E4 × E4)) × (E4 × E4) ↦ expChar (-q.2.1) q.1.2.1 := by
      simp_rw [expChar_def]; fun_prop
    have hc2 : Continuous fun q : (E4 × (E4 × E4)) × (E4 × E4) ↦ expChar (-q.2.2) q.1.2.2 := by
      simp_rw [expChar_def]; fun_prop
    have hc3 : Continuous fun q : (E4 × (E4 × E4)) × (E4 × E4) ↦
        expChar (-(q.2.1 + q.2.2)) q.1.1 * fC q.1.1 := by
      refine Continuous.mul ?_ (hfC_cont.comp (continuous_fst.comp continuous_fst))
      simp_rw [expChar_def]; fun_prop
    have hc4 : Continuous fun q : (E4 × (E4 × E4)) × (E4 × E4) ↦ 𝓕 fC q.2.1 * 𝓕 fC q.2.2 :=
      (hfour_cont.comp (continuous_fst.comp continuous_snd)).mul
        (hfour_cont.comp (continuous_snd.comp continuous_snd))
    exact ((hc1.mul hc2).mul hc3).mul hc4
  have hg₁ : Integrable (fun x : E4 × (E4 × E4) ↦ ‖fC x.1‖ * (1 : ℝ)) μ₁ :=
    hfC_int.norm.mul_prod (integrable_const (1 : ℝ))
  have hg₂ : Integrable (fun y : E4 × E4 ↦ ‖𝓕 fC y.1‖ * ‖𝓕 fC y.2‖) μ₂ :=
    hfour_int.norm.mul_prod hfour_int.norm
  have hH_int : Integrable H (μ₁.prod μ₂) := by
    refine (hg₁.mul_prod hg₂).mono' hH_cont.aestronglyMeasurable (Eventually.of_forall fun q ↦ ?_)
    dsimp only [H]
    simp only [norm_mul, norm_expChar, one_mul, mul_one, le_rfl]
  have hlhs_x : ∀ x : E4 × (E4 × E4),
      ∫ y, H (x, y) ∂μ₂ = fC (x.1 + x.2.1) * fC (x.1 + x.2.2) * fC x.1 := by
    rintro ⟨z, u, v⟩
    have hrew : (fun y : E4 × E4 ↦ H ((z, (u, v)), y)) = fun y ↦
        ((expChar (-y.1) (z + u) * 𝓕 fC y.1) *
          (expChar (-y.2) (z + v) * 𝓕 fC y.2)) * fC z := by
      ext ⟨ξ₁, ξ₂⟩
      dsimp only [H]
      rw [expChar_add_right, expChar_add_right, show -(ξ₁ + ξ₂) = -ξ₁ + -ξ₂ by abel,
        expChar_add_left]
      ring
    have hi1 : Integrable (fun ξ₁ : E4 ↦ expChar (-ξ₁) (z + u) * 𝓕 fC ξ₁) volume := by
      have hc : Continuous fun ξ₁ : E4 ↦ expChar (-ξ₁) (z + u) := by
        simp_rw [expChar_def]; fun_prop
      exact hfour_int.norm.mono' (hc.mul hfour_cont).aestronglyMeasurable
        (Eventually.of_forall fun ξ₁ ↦ by simp)
    have hi2 : Integrable (fun ξ₂ : E4 ↦ expChar (-ξ₂) (z + v) * 𝓕 fC ξ₂) volume := by
      have hc : Continuous fun ξ₂ : E4 ↦ expChar (-ξ₂) (z + v) := by
        simp_rw [expChar_def]; fun_prop
      exact hfour_int.norm.mono' (hc.mul hfour_cont).aestronglyMeasurable
        (Eventually.of_forall fun ξ₂ ↦ by simp)
    rw [hrew, integral_mul_const]
    congr 1
    rw [show μ₂ = volume.prod volume from rfl, integral_prod _ (hi1.mul_prod hi2)]
    simp_rw [integral_const_mul, ← hinv (z + v), integral_mul_const, ← hinv (z + u)]
  have hrhs_y : ∀ y : E4 × E4,
      ∫ x, H (x, y) ∂μ₁ = equilFreqIntegrand μ r y := by
    rintro ⟨ξ₁, ξ₂⟩
    have hrew : (fun x : E4 × (E4 × E4) ↦ H (x, (ξ₁, ξ₂))) = fun x ↦
        ((expChar (-(ξ₁ + ξ₂)) x.1 * fC x.1) *
          (expChar (-ξ₁) x.2.1 * expChar (-ξ₂) x.2.2)) * (𝓕 fC ξ₁ * 𝓕 fC ξ₂) := by
      ext ⟨z, u, v⟩
      dsimp only [H]
      ring
    have hz_int : Integrable (fun z : E4 ↦ expChar (-(ξ₁ + ξ₂)) z * fC z) volume :=
      hfC_int.norm.mono'
        (((continuous_expChar _).mul hfC_cont).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by simp)
    have huv_int : Integrable
        (fun uv : E4 × E4 ↦ expChar (-ξ₁) uv.1 * expChar (-ξ₂) uv.2) equilConfigMeasure :=
      (integrable_const (1 : ℝ)).mono'
        ((((continuous_expChar _).comp continuous_fst).mul
          ((continuous_expChar _).comp continuous_snd)).aestronglyMeasurable)
        (Eventually.of_forall fun uv ↦ by simp)
    rw [hrew, integral_mul_const, show μ₁ = volume.prod equilConfigMeasure from rfl,
      integral_prod _ (hz_int.mul_prod huv_int)]
    have hker_neg : ∫ uv : E4 × E4, expChar (-ξ₁) uv.1 * expChar (-ξ₂) uv.2 ∂equilConfigMeasure =
        equilFourierKernel ξ₁ ξ₂ := equilFourierKernel_neg ξ₁ ξ₂
    simp_rw [integral_const_mul, hker_neg, integral_mul_const]
    have hfour_z : ∫ z : E4, expChar (-(ξ₁ + ξ₂)) z * fC z =
        starRingEnd ℂ (𝓕 fC (ξ₁ + ξ₂)) := by
      change ∫ z : E4, expChar (-(ξ₁ + ξ₂)) z * fC z =
        starRingEnd ℂ (𝓕 (fun x ↦ (f x : ℂ)) (ξ₁ + ξ₂))
      rw [← fourier_real_neg (g := f) (ξ₁ + ξ₂), Real.fourier_eq']
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      dsimp only
      rw [smul_eq_mul, expChar_def, real_inner_comm (-(ξ₁ + ξ₂)) z]
      congr 2
      push_cast
      ring
    rw [hfour_z]
    dsimp only [equilFreqIntegrand, fC]
    ring
  have hprod_uv : Integrable
      (fun x : E4 × (E4 × E4) ↦ fC (x.1 + x.2.1) * fC (x.1 + x.2.2) * fC x.1) μ₁ := by
    simpa only [hlhs_x] using hH_int.integral_prod_left
  have hreal_prod : Integrable
      (fun x : E4 × (E4 × E4) ↦ f (x.1 + x.2.1) * f (x.1 + x.2.2) * f x.1) μ₁ := by
    simpa [f, fC, mollifyMeasureC] using hprod_uv.re
  have hmain : (equilTrilinear f : ℂ) = ∫ y, equilFreqIntegrand μ r y ∂μ₂ := by
    calc (equilTrilinear f : ℂ)
        = Complex.ofRealCLM (∫ x, f (x.1 + x.2.1) * f (x.1 + x.2.2) * f x.1 ∂μ₁) :=
          congrArg Complex.ofRealCLM (integral_prod _ hreal_prod).symm
      _ = ∫ x, fC (x.1 + x.2.1) * fC (x.1 + x.2.2) * fC x.1 ∂μ₁ := by
          rw [← Complex.ofRealCLM.integral_comp_comm hreal_prod]
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simp [f, fC, mollifyMeasureC]
      _ = ∫ x, (∫ y, H (x, y) ∂μ₂) ∂μ₁ := by simp_rw [hlhs_x]
      _ = ∫ q, H q ∂(μ₁.prod μ₂) := (integral_prod H hH_int).symm
      _ = ∫ y, (∫ x, H (x, y) ∂μ₁) ∂μ₂ := integral_prod_symm H hH_int
      _ = ∫ y, equilFreqIntegrand μ r y ∂μ₂ := by simp_rw [hrhs_y]
  exact congrArg Complex.re hmain

/-! ### Frostman–Riesz–Plancherel high-frequency tail estimate -/

private lemma frostman_weighted_fourier_lintegral_le :
    ∃ (E₁ E₂ : ℝ), 0 < E₁ ∧ 0 < E₂ ∧
      ∀ (μ : Measure E4) [IsProbabilityMeasure μ],
        IsFrostmanMeasure μ (4 - 1 / 64) 2 ⊤ →
          ∀ {r : ℝ}, 0 < r →
            (∫⁻ ξ : E4,
              ENNReal.ofReal
                (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (-(1 / 8 : ℝ))) ≤
              ENNReal.ofReal E₁) ∧
            (∫⁻ ξ : E4,
              ENNReal.ofReal
                (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (-(1 / 32 : ℝ))) ≤
              ENNReal.ofReal E₂) := by
  let c₁ := rieszFourierConst 4 (4 - 1 / 8)
  let c₂ := rieszFourierConst 4 (4 - 1 / 32)
  have hc₁_pos : 0 < c₁ := rieszFourierConst_pos (by norm_num) (by norm_num)
  have hc₂_pos : 0 < c₂ := rieszFourierConst_pos (by norm_num) (by norm_num)
  let b₁ : ℝ := 2 * ((4 - 1 / 8) / (4 - 1 / 64 - (4 - 1 / 8))) + 1
  let b₂ : ℝ := 2 * ((4 - 1 / 32) / (4 - 1 / 64 - (4 - 1 / 32))) + 1
  have hb₁_pos : 0 < b₁ := by norm_num [b₁]
  have hb₂_pos : 0 < b₂ := by norm_num [b₂]
  refine ⟨b₁ / c₁, b₂ / c₂, by positivity, by positivity, fun μ _ hμ r hr ↦ ?_⟩
  have hae_ne0 : ∀ᵐ ξ : E4 ∂volume, ξ ≠ 0 := by
    rw [ae_iff]
    have hset : {ξ : E4 | ¬ ξ ≠ 0} = {(0 : E4)} := by ext ξ; simp
    rw [hset]
    exact measure_singleton (0 : E4)
  have hbound : ∀ (s b c : ℝ) (hs0 : 0 < s) (hsα : s < 4 - 1 / 64)
      (hc_eq : c = rieszFourierConst 4 s)
      (hb_eq : b = 2 * (s / (4 - 1 / 64 - s)) + 1),
      ∫⁻ ξ : E4,
        ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 4)) ≤
        ENNReal.ofReal (b / c) := by
    intro s b c hs0 hsα hc_eq hb_eq
    have hsd : s < (4 : ℝ) := by linarith
    have hc_pos : 0 < c := hc_eq ▸ rieszFourierConst_pos hs0 hsd
    have hriesz_le := hμ.rieszEnergy_le hs0.le hsα one_pos le_top
    rw [measure_univ, mul_one, one_mul, Real.one_rpow, Real.one_rpow, mul_one,
      ENNReal.ofReal_one] at hriesz_le
    have hriesz_b : rieszEnergy s μ ≤ ENNReal.ofReal b := by
      refine hriesz_le.trans ?_
      rw [hb_eq, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    rw [rieszEnergy_eq_lintegral_fourierMeasure μ hs0 hsd, ← hc_eq] at hriesz_b
    have hae_le : ∀ᵐ ξ : E4 ∂volume,
        ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 4)) ≤
          ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - 4) := by
      refine hae_ne0.mono fun ξ hξ ↦ ?_
      have hxi_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hle_sq : ‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 ≤ ‖fourierMeasure μ ξ‖ ^ 2 :=
        sq_le_sq.mpr ((abs_of_nonneg (norm_nonneg _)).trans_le
          ((norm_fourier_mollifyMeasureC_le_fourierMeasure μ hr ξ).trans
            (le_abs_self _)))
      have hen_sq : ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2) = ‖fourierMeasure μ ξ‖ₑ ^ 2 := by
        rw [sq, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ← sq]
      calc ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 4))
          ≤ ENNReal.ofReal (‖fourierMeasure μ ξ‖ ^ 2 * ‖ξ‖ ^ (s - 4)) :=
            ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right hle_sq (Real.rpow_nonneg hxi_pos.le _))
        _ = ‖fourierMeasure μ ξ‖ₑ ^ 2 * ‖ξ‖ₑ ^ (s - 4) := by
            rw [ENNReal.ofReal_mul (sq_nonneg _), hen_sq,
              ← ENNReal.ofReal_rpow_of_pos hxi_pos, ofReal_norm]
    have hlin_le : ENNReal.ofReal c *
        ∫⁻ ξ : E4, ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (s - 4)) ≤
        ENNReal.ofReal c * ENNReal.ofReal (b / c) := by
      refine (mul_le_mul_right (lintegral_mono_ae hae_le) _).trans (hriesz_b.trans_eq ?_)
      rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ b hc_pos.ne']
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hmul := mul_le_mul_right hlin_le (ENNReal.ofReal c)⁻¹
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top,
      one_mul, one_mul] at hmul
  constructor
  · convert hbound (4 - 1 / 8) b₁ c₁ (by norm_num) (by norm_num) rfl rfl using 5 with ξ
    norm_num
  · convert hbound (4 - 1 / 32) b₂ c₂ (by norm_num) (by norm_num) rfl rfl using 5 with ξ
    norm_num

private lemma rpow_one_sixteenth_le_half {y : ℝ} (hy : 8 ≤ y) :
    y ^ (1 / 16 : ℝ) ≤ y / 2 := by
  have hy_pos : 0 < y := by linarith
  have hy16 : (y ^ (1 / 16 : ℝ)) ^ 16 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy_pos.le]
    norm_num
  have h2 : (2 : ℝ) ≤ (y / 2) ^ 15 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith : (4 : ℝ) ≤ y / 2) 15)
  have hpow : (y ^ (1 / 16 : ℝ)) ^ 16 ≤ (y / 2) ^ 16 := by
    rw [hy16, pow_succ (y / 2) 15]
    nlinarith
  exact le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by positivity) hpow

private def highFreqSector (M : ℝ) : Set (E4 × E4) :=
  {p | M ≤ max ‖p.1‖ (max ‖p.2‖ ‖p.1 + p.2‖) ∧ ‖p.1‖ ≤ ‖p.2‖ ∧ ‖p.1‖ ≤ ‖p.1 + p.2‖ ∧ p.1 ≠ 0}

private lemma measurableSet_highFreqSector (M : ℝ) : MeasurableSet (highFreqSector M) := by
  have hm1 : Measurable fun p : E4 × E4 ↦ max ‖p.1‖ (max ‖p.2‖ ‖p.1 + p.2‖) := by fun_prop
  exact (measurableSet_le measurable_const hm1).inter
    ((measurableSet_le (measurable_norm.comp measurable_fst)
      (measurable_norm.comp measurable_snd)).inter
      ((measurableSet_le (measurable_norm.comp measurable_fst)
        (measurable_norm.comp (measurable_fst.add measurable_snd))).inter
        ((isClosed_singleton.preimage continuous_fst).measurableSet.compl)))

private lemma highFreqSector_geom {M : ℝ} (hM : 16 ≤ M) {p : E4 × E4}
    (hp : p ∈ highFreqSector M) :
    0 < ‖p.1‖ ∧ M / 2 ≤ ‖p.2‖ ∧ 8 ≤ ‖p.2‖ ∧
      ‖p.2‖ / 2 ≤ ‖p.1 + p.2‖ ∧ ‖p.1 + p.2‖ ≤ 2 * ‖p.2‖ := by
  rcases p with ⟨ξ₁, ξ₂⟩
  rcases hp with ⟨hmax, h12, h13, hne0⟩
  have hsum_le : ‖ξ₁ + ξ₂‖ ≤ 2 * ‖ξ₂‖ := by
    have := norm_add_le ξ₁ ξ₂
    linarith
  have hM2 : M / 2 ≤ ‖ξ₂‖ := by
    have hm : M ≤ 2 * ‖ξ₂‖ :=
      hmax.trans (max_le (h12.trans (by linarith [norm_nonneg ξ₂]))
        (max_le (by linarith [norm_nonneg ξ₂]) hsum_le))
    linarith
  have hsum_ge : ‖ξ₂‖ / 2 ≤ ‖ξ₁ + ξ₂‖ := by
    have htri : ‖ξ₂‖ ≤ ‖ξ₁ + ξ₂‖ + ‖ξ₁‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le (ξ₁ + ξ₂) ξ₁
    linarith
  exact ⟨norm_pos_iff.mpr hne0, hM2, by linarith, hsum_ge, hsum_le⟩

private lemma high_freq_reduce_to_sector (μ : Measure E4) [IsProbabilityMeasure μ]
    {r M : ℝ} (hr : 0 < r) :
    ∫⁻ p in (Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M)ᶜ,
      ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) ≤
    3 * ∫⁻ p in highFreqSector M,
      ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) := by
  let fC := mollifyMeasureC μ r
  have hfC_int : Integrable fC volume := (integrable_mollifyMeasure μ hr).1.ofReal
  have hfour_cont : Continuous (𝓕 fC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfC_int
  let F : E4 × E4 → ℝ := fun p ↦ ‖equilFreqIntegrand μ r p‖
  have hF_eq : ∀ p : E4 × E4, F p =
      ‖𝓕 fC p.1‖ * ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖ * ‖equilFourierKernel p.1 p.2‖ := fun p ↦ by
    simp only [F, equilFreqIntegrand, fC, norm_mul, RCLike.norm_conj]
  have hF_cont : Continuous F := by
    rw [funext hF_eq]
    exact (((hfour_cont.norm.comp continuous_fst).mul
      (hfour_cont.norm.comp continuous_snd)).mul
      (hfour_cont.norm.comp (continuous_fst.add continuous_snd))).mul
      continuous_equilFourierKernel.norm
  have hnorm_four_neg : ∀ w : E4, ‖𝓕 fC (-w)‖ = ‖𝓕 fC w‖ := fun w ↦ by
    change ‖𝓕 (fun x ↦ (mollifyMeasure μ r x : ℂ)) (-w)‖ = _
    rw [fourier_real_neg, RCLike.norm_conj]
    rfl
  let σ₁₂ : E4 × E4 → E4 × E4 := Prod.swap
  let τ : E4 × E4 → E4 × E4 := fun p ↦ (-(p.1 + p.2), p.2)
  have hF_swap : ∀ p, F (σ₁₂ p) = F p := fun ⟨ξ₁, ξ₂⟩ ↦ by
    rw [hF_eq, hF_eq]
    dsimp only [σ₁₂, Prod.swap]
    rw [add_comm ξ₂ ξ₁, equilFourierKernel_swap ξ₂ ξ₁]
    ring
  have hF_tau : ∀ p, F (τ p) = F p := fun ⟨ξ₁, ξ₂⟩ ↦ by
    rw [hF_eq, hF_eq]
    dsimp only [τ]
    have hsum : -(ξ₁ + ξ₂) + ξ₂ = -ξ₁ := by abel
    have hker : equilFourierKernel (-(ξ₁ + ξ₂)) ξ₂ = equilFourierKernel ξ₁ ξ₂ := by
      rw [equilFourierKernel_swap, show -(ξ₁ + ξ₂) = -ξ₂ - ξ₁ by abel,
        equilFourierKernel_third, equilFourierKernel_swap]
    rw [hsum, hnorm_four_neg (ξ₁ + ξ₂), hnorm_four_neg ξ₁, hker]
    ring
  let A_M : Set (E4 × E4) :=
    {p | M ≤ max ‖p.1‖ (max ‖p.2‖ ‖p.1 + p.2‖) ∧ ‖p.1‖ ≤ ‖p.2‖ ∧ ‖p.1‖ ≤ ‖p.1 + p.2‖}
  have hA_meas : MeasurableSet A_M := by
    have hm1 : Measurable fun p : E4 × E4 ↦ max ‖p.1‖ (max ‖p.2‖ ‖p.1 + p.2‖) := by fun_prop
    exact (measurableSet_le measurable_const hm1).inter
      ((measurableSet_le (measurable_norm.comp measurable_fst)
        (measurable_norm.comp measurable_snd)).inter
        (measurableSet_le (measurable_norm.comp measurable_fst)
          (measurable_norm.comp (measurable_fst.add measurable_snd))))
  let S_M : Set (E4 × E4) := Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M
  have hcov : S_Mᶜ ⊆ A_M ∪ σ₁₂ ⁻¹' A_M ∪ τ ⁻¹' A_M := by
    rintro ⟨ξ₁, ξ₂⟩ hp
    have hmax : M ≤ max ‖ξ₁‖ (max ‖ξ₂‖ ‖ξ₁ + ξ₂‖) := by
      by_contra hlt
      rw [not_le] at hlt
      apply hp
      exact ⟨by simpa [dist_zero_right] using lt_of_le_of_lt (le_max_left _ _) hlt,
        by simpa [dist_zero_right] using
          lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlt⟩
    rcases le_total ‖ξ₁‖ ‖ξ₂‖ with h12 | h21
    · rcases le_total ‖ξ₁‖ ‖ξ₁ + ξ₂‖ with h13 | h31
      · exact Or.inl (Or.inl ⟨hmax, h12, h13⟩)
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · dsimp only [τ]
          rw [norm_neg, show -(ξ₁ + ξ₂) + ξ₂ = -ξ₁ by abel, norm_neg]
          exact hmax.trans (max_le (le_max_of_le_right (le_max_right _ _))
            (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)))
        · dsimp only [τ]; rw [norm_neg]; exact h31.trans h12
        · dsimp only [τ]; rw [norm_neg, show -(ξ₁ + ξ₂) + ξ₂ = -ξ₁ by abel, norm_neg]; exact h31
    · rcases le_total ‖ξ₂‖ ‖ξ₁ + ξ₂‖ with h23 | h32
      · refine Or.inl (Or.inr ⟨?_, h21, ?_⟩)
        · dsimp only [σ₁₂, Prod.swap]; rw [add_comm ξ₂ ξ₁]
          exact hmax.trans (max_le (le_max_of_le_right (le_max_left _ _))
            (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _))))
        · dsimp only [σ₁₂, Prod.swap]; rwa [add_comm ξ₂ ξ₁]
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · dsimp only [τ]
          rw [norm_neg, show -(ξ₁ + ξ₂) + ξ₂ = -ξ₁ by abel, norm_neg]
          exact hmax.trans (max_le (le_max_of_le_right (le_max_right _ _))
            (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _)))
        · dsimp only [τ]; rw [norm_neg]; exact h32
        · dsimp only [τ]; rw [norm_neg, show -(ξ₁ + ξ₂) + ξ₂ = -ξ₁ by abel, norm_neg]
          exact h32.trans h21
  let G : E4 × E4 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (F p)
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hF_cont.measurable
  have hswap_eq : ∫⁻ p in σ₁₂ ⁻¹' A_M, G p ∂(volume.prod volume) =
      ∫⁻ p in A_M, G p ∂(volume.prod volume) := by
    rw [← lintegral_indicator (hA_meas.preimage measurable_swap), ← lintegral_indicator hA_meas]
    have hind : (σ₁₂ ⁻¹' A_M).indicator G = fun p ↦ A_M.indicator G (σ₁₂ p) := by
      ext p
      by_cases hp : σ₁₂ p ∈ A_M
      · simp [hp, G, hF_swap p]
      · simp [hp]
    rw [hind]
    exact Measure.measurePreserving_swap.lintegral_comp (hG_meas.indicator hA_meas)
  have htau_eq : ∫⁻ p in τ ⁻¹' A_M, G p ∂(volume.prod volume) =
      ∫⁻ p in A_M, G p ∂(volume.prod volume) := by
    have hτ_meas : Measurable τ := (measurable_fst.add measurable_snd).neg.prodMk measurable_snd
    rw [← lintegral_indicator (hA_meas.preimage hτ_meas), ← lintegral_indicator hA_meas]
    have hind : (τ ⁻¹' A_M).indicator G = fun p ↦ A_M.indicator G (τ p) := by
      ext p
      by_cases hp : τ p ∈ A_M
      · simp [hp, G, hF_tau p]
      · simp [hp]
    let H_A := A_M.indicator G
    have hHA_meas : Measurable H_A := hG_meas.indicator hA_meas
    let H_comp : E4 × E4 → ℝ≥0∞ := fun p ↦ H_A (τ p)
    have hHcomp_meas : Measurable H_comp := hHA_meas.comp hτ_meas
    rw [hind]
    change ∫⁻ p, H_comp p ∂(volume.prod volume) = ∫⁻ p, H_A p ∂(volume.prod volume)
    rw [lintegral_prod_symm H_comp hHcomp_meas.aemeasurable,
      lintegral_prod_symm H_A hHA_meas.aemeasurable]
    refine lintegral_congr fun ξ₂ ↦ ?_
    dsimp only [H_comp, τ]
    have hstep1 : (∫⁻ ξ₁ : E4, H_A (-(ξ₁ + ξ₂), ξ₂)) = ∫⁻ z : E4, H_A (-z, ξ₂) :=
      lintegral_add_right_eq_self (fun z : E4 ↦ H_A (-z, ξ₂)) ξ₂
    rw [hstep1]
    exact (Measure.measurePreserving_neg (volume : Measure E4)).lintegral_comp
      (hHA_meas.comp (measurable_id.prodMk measurable_const))
  have hA_eq_sec : ∫⁻ p in A_M, G p ∂(volume.prod volume) =
      ∫⁻ p in highFreqSector M, G p ∂(volume.prod volume) := by
    refine setLIntegral_congr (ae_iff.mpr ?_)
    have hsub : {p : E4 × E4 | ¬(p ∈ A_M ↔ p ∈ highFreqSector M)} ⊆
        {(0 : E4)} ×ˢ Set.univ := by
      rintro ⟨ξ₁, ξ₂⟩ hne
      refine ⟨by_contra fun h0 ↦ hne ?_, trivial⟩
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, h0⟩, fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, measure_singleton (0 : E4), zero_mul]
  calc ∫⁻ p in S_Mᶜ, G p ∂(volume.prod volume)
      ≤ ∫⁻ p in A_M ∪ σ₁₂ ⁻¹' A_M ∪ τ ⁻¹' A_M, G p ∂(volume.prod volume) :=
        lintegral_mono_set hcov
    _ ≤ (∫⁻ p in A_M, G p ∂(volume.prod volume) +
          ∫⁻ p in σ₁₂ ⁻¹' A_M, G p ∂(volume.prod volume)) +
        ∫⁻ p in τ ⁻¹' A_M, G p ∂(volume.prod volume) :=
        (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ = 3 * ∫⁻ p in highFreqSector M, G p ∂(volume.prod volume) := by
        rw [hswap_eq, htau_eq, hA_eq_sec]
        ring

private lemma rpow_div_two_neg_le {x y α : ℝ} (hx : 0 < x) (hxy : x / 2 ≤ y)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    y ^ (-α) ≤ 2 * x ^ (-α) := by
  calc y ^ (-α)
      ≤ (x / 2) ^ (-α) := Real.rpow_le_rpow_of_nonpos (by positivity) hxy (by linarith)
    _ = (2 : ℝ) ^ α * x ^ (-α) := by
        rw [div_eq_mul_inv, Real.mul_rpow hx.le (by norm_num), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two, neg_neg, mul_comm]
    _ ≤ 2 * x ^ (-α) := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le one_le_two hα1).trans_eq (Real.rpow_one 2))
        (Real.rpow_nonneg hx.le _)

private def fourierDecayWeight (μ : Measure E4) (r : ℝ) (w : E4) : ℝ :=
  if w = 0 then 0 else ‖𝓕 (mollifyMeasureC μ r) w‖ * ‖w‖ ^ (-(1 / 64 : ℝ))

private lemma measurable_fourierDecayWeight (μ : Measure E4) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : 0 < r) : Measurable (fourierDecayWeight μ r) := by
  have hfour_cont : Continuous (𝓕 (mollifyMeasureC μ r)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_mollifyMeasure μ hr).1.ofReal
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (hfour_cont.norm.measurable.mul (measurable_norm.pow_const _))

private lemma lintegral_sq_fourierDecayWeight_le (μ : Measure E4) {r E₂ : ℝ}
    (hE₂_bound : ∫⁻ ξ : E4,
      ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (-(1 / 32 : ℝ))) ≤
      ENNReal.ofReal E₂) :
    ∫⁻ w : E4, ENNReal.ofReal ((fourierDecayWeight μ r w) ^ 2) ≤ ENNReal.ofReal E₂ := by
  refine (lintegral_mono fun w ↦ ?_).trans hE₂_bound
  by_cases hw : w = 0
  · simp [fourierDecayWeight, hw]
  · have huw : fourierDecayWeight μ r w =
        ‖𝓕 (mollifyMeasureC μ r) w‖ * ‖w‖ ^ (-(1 / 64 : ℝ)) := by simp [fourierDecayWeight, hw]
    rw [huw, mul_pow, ← Real.rpow_natCast (‖w‖ ^ _), ← Real.rpow_mul (norm_nonneg w)]
    norm_num

private lemma high_freq_region1_bound (μ : Measure E4) [IsProbabilityMeasure μ]
    {r M C₁ E₁ E₂ : ℝ} (hr : 0 < r) (hM : 16 ≤ M) (hC₁_pos : 0 < C₁)
    (hE₁_pos : 0 < E₁) (hE₂_pos : 0 < E₂)
    (hK_L2 : ∀ ξ₁ : E4, ξ₁ ≠ 0 →
      Integrable (fun ξ₂ ↦ ‖equilFourierKernel ξ₁ ξ₂‖ ^ 2) volume ∧
        ∫ ξ₂ : E4, ‖equilFourierKernel ξ₁ ξ₂‖ ^ 2 ≤ C₁ * (‖ξ₁‖ ^ 2)⁻¹)
    (hE₁_bound : ∫⁻ ξ : E4,
      ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (-(1 / 8 : ℝ))) ≤
      ENNReal.ofReal E₁)
    (hE₂_bound : ∫⁻ ξ : E4,
      ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (-(1 / 32 : ℝ))) ≤
      ENNReal.ofReal E₂) :
    ∫⁻ p in {p | p ∈ highFreqSector M ∧ ‖p.2‖ ^ (1 / 16 : ℝ) ≤ ‖p.1‖},
      ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) ≤
    ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * (C₁ * E₁ + 16 * E₂ ^ 2)) := by
  let fC := mollifyMeasureC μ r
  have hfour_cont : Continuous (𝓕 fC) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable_mollifyMeasure μ hr).1.ofReal
  let u := fourierDecayWeight μ r
  have hu_meas : Measurable u := measurable_fourierDecayWeight μ hr
  have hu_sq_lin := lintegral_sq_fourierDecayWeight_le μ hE₂_bound
  let a₀ : E4 × E4 → ℝ := fun p ↦
    if p.1 = 0 then 0 else ‖𝓕 fC p.1‖ * ‖p.1‖ ^ (15 / 16 : ℝ) * ‖equilFourierKernel p.1 p.2‖
  have ha₀_meas : Measurable a₀ :=
    Measurable.ite (isClosed_singleton.preimage continuous_fst).measurableSet measurable_const
      (((hfour_cont.norm.measurable.comp measurable_fst).mul
        ((measurable_norm.comp measurable_fst).pow_const _)).mul
        continuous_equilFourierKernel.norm.measurable)
  let ga : E4 × E4 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((a₀ p) ^ 2)
  have hga_meas : Measurable ga := ENNReal.measurable_ofReal.comp (ha₀_meas.pow_const 2)
  have ha₀_sq_lin : ∫⁻ p, ga p ∂(volume.prod volume) ≤ ENNReal.ofReal (C₁ * E₁) := by
    rw [lintegral_prod ga hga_meas.aemeasurable]
    calc ∫⁻ ξ₁ : E4, ∫⁻ ξ₂ : E4, ga (ξ₁, ξ₂)
        ≤ ∫⁻ ξ₁ : E4, ENNReal.ofReal (C₁ * (‖𝓕 fC ξ₁‖ ^ 2 * ‖ξ₁‖ ^ (-(1 / 8 : ℝ)))) := by
          refine lintegral_mono fun ξ₁ ↦ ?_
          by_cases hξ₁ : ξ₁ = 0
          · simp [ga, a₀, hξ₁]
          · have hpos1 : 0 < ‖ξ₁‖ := norm_pos_iff.mpr hξ₁
            have hrew : ∀ ξ₂ : E4, ga (ξ₁, ξ₂) =
                ENNReal.ofReal (‖𝓕 fC ξ₁‖ ^ 2 * ‖ξ₁‖ ^ (15 / 8 : ℝ)) *
                  ENNReal.ofReal (‖equilFourierKernel ξ₁ ξ₂‖ ^ 2) := fun ξ₂ ↦ by
              dsimp only [ga, a₀]; simp only [hξ₁, ↓reduceIte]
              rw [mul_pow, mul_pow, ← Real.rpow_natCast (‖ξ₁‖ ^ _), ← Real.rpow_mul hpos1.le,
                show (15 / 16 : ℝ) * (2 : ℕ) = 15 / 8 by norm_num,
                ENNReal.ofReal_mul (by positivity)]
            simp_rw [hrew, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            obtain ⟨hKi, hKle⟩ := hK_L2 ξ₁ hξ₁
            have hKlin : ∫⁻ ξ₂ : E4, ENNReal.ofReal (‖equilFourierKernel ξ₁ ξ₂‖ ^ 2) ≤
                ENNReal.ofReal (C₁ * (‖ξ₁‖ ^ 2)⁻¹) := by
              rw [← ofReal_integral_eq_lintegral_ofReal hKi
                (Eventually.of_forall fun _ ↦ sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal hKle
            refine (mul_le_mul_right hKlin _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            have hexp : ‖ξ₁‖ ^ (15 / 8 : ℝ) * (‖ξ₁‖ ^ 2)⁻¹ = ‖ξ₁‖ ^ (-(1 / 8 : ℝ)) := by
              rw [← Real.rpow_natCast ‖ξ₁‖ 2, ← Real.rpow_neg hpos1.le, ← Real.rpow_add hpos1]
              norm_num
            linear_combination C₁ * ‖𝓕 fC ξ₁‖ ^ 2 * hexp
      _ = ENNReal.ofReal C₁ *
            ∫⁻ ξ₁ : E4, ENNReal.ofReal (‖𝓕 fC ξ₁‖ ^ 2 * ‖ξ₁‖ ^ (-(1 / 8 : ℝ))) := by
          simp_rw [ENNReal.ofReal_mul hC₁_pos.le]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal E₁ := mul_le_mul_right hE₁_bound _
      _ = ENNReal.ofReal (C₁ * E₁) := (ENNReal.ofReal_mul hC₁_pos.le).symm
  let gu : E4 × E4 → ℝ≥0∞ := fun p ↦ ENNReal.ofReal ((u p.2) ^ 2 * (u (p.1 + p.2)) ^ 2)
  have hgu_meas : Measurable gu := ENNReal.measurable_ofReal.comp
    (((hu_meas.comp measurable_snd).pow_const 2).mul
      ((hu_meas.comp (measurable_fst.add measurable_snd)).pow_const 2))
  have hu_prod_lin : ∫⁻ p, gu p ∂(volume.prod volume) ≤ ENNReal.ofReal (E₂ ^ 2) := by
    rw [lintegral_prod_symm gu hgu_meas.aemeasurable]
    calc ∫⁻ ξ₂ : E4, ∫⁻ ξ₁ : E4, gu (ξ₁, ξ₂)
        = ∫⁻ ξ₂ : E4, ENNReal.ofReal ((u ξ₂) ^ 2) *
            ∫⁻ w : E4, ENNReal.ofReal ((u w) ^ 2) := by
          refine lintegral_congr fun ξ₂ ↦ ?_
          dsimp only [gu]; simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right_eq_self (fun w : E4 ↦ ENNReal.ofReal ((u w) ^ 2)) ξ₂]
      _ ≤ ∫⁻ ξ₂ : E4, ENNReal.ofReal ((u ξ₂) ^ 2) * ENNReal.ofReal E₂ :=
          lintegral_mono fun ξ₂ ↦ mul_le_mul_right hu_sq_lin _
      _ = (∫⁻ ξ₂ : E4, ENNReal.ofReal ((u ξ₂) ^ 2)) * ENNReal.ofReal E₂ :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal E₂ * ENNReal.ofReal E₂ := mul_le_mul_left hu_sq_lin _
      _ = ENNReal.ofReal (E₂ ^ 2) := by rw [← ENNReal.ofReal_mul hE₂_pos.le, sq]
  let R₁ : Set (E4 × E4) := {p | p ∈ highFreqSector M ∧ ‖p.2‖ ^ (1 / 16 : ℝ) ≤ ‖p.1‖}
  have hR₁_meas : MeasurableSet R₁ := (measurableSet_highFreqSector M).inter
    (measurableSet_le ((measurable_norm.comp measurable_snd).pow_const _)
      (measurable_norm.comp measurable_fst))
  have hpt : ∀ p ∈ R₁, ‖equilFreqIntegrand μ r p‖ ≤ M ^ (-(7 / 256 : ℝ)) *
      ((a₀ p) ^ 2 + 16 * ((u p.2) ^ 2 * (u (p.1 + p.2)) ^ 2)) := by
    rintro p ⟨hpA, hpR⟩
    obtain ⟨hp1_pos, hM2, hp2_8, hsum_ge, hsum_le⟩ := highFreqSector_geom hM hpA
    have hp1_ne : p.1 ≠ 0 := norm_pos_iff.mp hp1_pos
    have hp2_ne : p.2 ≠ 0 := norm_pos_iff.mp (by linarith)
    have hsum_pos : 0 < ‖p.1 + p.2‖ := by linarith
    have hsum_ne : p.1 + p.2 ≠ 0 := norm_pos_iff.mp hsum_pos
    let b : ℝ := ‖p.1‖ ^ (-(15 / 16 : ℝ)) * ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖
    have hF_ab : ‖equilFreqIntegrand μ r p‖ = a₀ p * b := by
      have ha0 : a₀ p = ‖𝓕 fC p.1‖ * ‖p.1‖ ^ (15 / 16 : ℝ) * ‖equilFourierKernel p.1 p.2‖ := by
        simp [a₀, hp1_ne]
      simp only [equilFreqIntegrand, fC, norm_mul, RCLike.norm_conj, ha0, b]
      have h1 : ‖p.1‖ ^ (15 / 16 : ℝ) * ‖p.1‖ ^ (-(15 / 16 : ℝ)) = 1 := by
        rw [← Real.rpow_add hp1_pos, add_neg_cancel, Real.rpow_zero]
      linear_combination ‖𝓕 fC p.1‖ * ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖ *
        ‖equilFourierKernel p.1 p.2‖ * h1.symm
    have hb_le : b ≤ 4 * M ^ (-(7 / 256 : ℝ)) * (u p.2 * u (p.1 + p.2)) := by
      have hpow1 : ‖p.1‖ ^ (-(15 / 16 : ℝ)) ≤ ‖p.2‖ ^ (-(15 / 256 : ℝ)) :=
        (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by linarith) _) hpR
          (by norm_num)).trans_eq (by rw [← Real.rpow_mul (by linarith)]; norm_num)
      have hsplit_exp : ‖p.2‖ ^ (-(15 / 256 : ℝ)) =
          ‖p.2‖ ^ (-(7 / 256 : ℝ)) * ‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.2‖ ^ (-(1 / 64 : ℝ)) := by
        rw [← Real.rpow_add (by linarith), ← Real.rpow_add (by linarith)]; norm_num
      have hm_part := rpow_div_two_neg_le (by linarith : 0 < M) hM2
        (by norm_num : 0 ≤ (7 / 256 : ℝ)) (by norm_num)
      have hsum_part := rpow_div_two_neg_le hsum_pos (by linarith : ‖p.1 + p.2‖ / 2 ≤ ‖p.2‖)
        (by norm_num : 0 ≤ (1 / 64 : ℝ)) (by norm_num)
      have hp1_rpow_le : ‖p.1‖ ^ (-(15 / 16 : ℝ)) ≤
          4 * M ^ (-(7 / 256 : ℝ)) * ‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ)) := by
        refine hpow1.trans ?_; rw [hsplit_exp]
        have h12 := mul_le_mul_of_nonneg_right hm_part
          (Real.rpow_nonneg (by linarith : 0 ≤ ‖p.2‖) (-(1 / 64 : ℝ)))
        exact (mul_le_mul h12 hsum_part (by positivity) (by positivity)).trans_eq (by ring)
      have hu2 : u p.2 = ‖𝓕 fC p.2‖ * ‖p.2‖ ^ (-(1 / 64 : ℝ)) := by
        simp [u, fourierDecayWeight, fC, hp2_ne]
      have hus : u (p.1 + p.2) = ‖𝓕 fC (p.1 + p.2)‖ * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ)) := by
        simp [u, fourierDecayWeight, fC, hsum_ne]
      rw [hu2, hus]; dsimp only [b]
      calc ‖p.1‖ ^ (-(15 / 16 : ℝ)) * ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖
          = ‖p.1‖ ^ (-(15 / 16 : ℝ)) * (‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖) := by ring
        _ ≤ (4 * M ^ (-(7 / 256 : ℝ)) * ‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ))) *
              (‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖) :=
            mul_le_mul_of_nonneg_right hp1_rpow_le (by positivity)
        _ = 4 * M ^ (-(7 / 256 : ℝ)) * (‖𝓕 fC p.2‖ * ‖p.2‖ ^ (-(1 / 64 : ℝ)) *
              (‖𝓕 fC (p.1 + p.2)‖ * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ)))) := by ring
    have hamgm : a₀ p * b ≤ M ^ (-(7 / 256 : ℝ)) * (a₀ p) ^ 2 + M ^ (7 / 256 : ℝ) * b ^ 2 := by
      have hm_inv : M ^ (-(7 / 512 : ℝ)) * M ^ (7 / 512 : ℝ) = 1 := by
        rw [← Real.rpow_add (by linarith), neg_add_cancel, Real.rpow_zero]
      have hsq1 : (M ^ (-(7 / 512 : ℝ))) ^ 2 = M ^ (-(7 / 256 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hsq2 : (M ^ (7 / 512 : ℝ)) ^ 2 = M ^ (7 / 256 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      have hexpand : (M ^ (-(7 / 512 : ℝ)) * a₀ p - M ^ (7 / 512 : ℝ) * b) ^ 2 =
          M ^ (-(7 / 256 : ℝ)) * (a₀ p) ^ 2 - 2 * (a₀ p * b) + M ^ (7 / 256 : ℝ) * b ^ 2 := by
        linear_combination (a₀ p) ^ 2 * hsq1 + b ^ 2 * hsq2 - 2 * (a₀ p * b) * hm_inv
      have hab_nn : 0 ≤ a₀ p * b :=
        mul_nonneg (by dsimp only [a₀]; split_ifs <;> positivity) (by positivity)
      linarith [sq_nonneg (M ^ (-(7 / 512 : ℝ)) * a₀ p - M ^ (7 / 512 : ℝ) * b)]
    have hb2_le : M ^ (7 / 256 : ℝ) * b ^ 2 ≤
        M ^ (-(7 / 256 : ℝ)) * (16 * ((u p.2) ^ 2 * (u (p.1 + p.2)) ^ 2)) := by
      have hb_sq := pow_le_pow_left₀ (by positivity : 0 ≤ b) hb_le 2
      refine (mul_le_mul_of_nonneg_left hb_sq (Real.rpow_nonneg (by linarith) _)).trans_eq ?_
      have hm_prod : M ^ (7 / 256 : ℝ) * (M ^ (-(7 / 256 : ℝ))) ^ 2 = M ^ (-(7 / 256 : ℝ)) := by
        rw [← Real.rpow_natCast (M ^ _), ← Real.rpow_mul (by linarith),
          ← Real.rpow_add (by linarith)]; norm_num
      linear_combination 16 * (u p.2) ^ 2 * (u (p.1 + p.2)) ^ 2 * hm_prod
    rw [hF_ab]; linarith
  calc ∫⁻ p in R₁, ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume)
      ≤ ∫⁻ p in R₁, ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) *
          ((a₀ p) ^ 2 + 16 * ((u p.2) ^ 2 * (u (p.1 + p.2)) ^ 2))) ∂(volume.prod volume) :=
        setLIntegral_mono' hR₁_meas fun p hp ↦ ENNReal.ofReal_le_ofReal (hpt p hp)
    _ ≤ ∫⁻ p : E4 × E4, ENNReal.ofReal (M ^ (-(7 / 256 : ℝ))) *
          (ga p + ENNReal.ofReal (16 : ℝ) * gu p) ∂(volume.prod volume) := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun p ↦ ?_)
        dsimp only [ga, gu]
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _),
          ENNReal.ofReal_add (sq_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num)]
    _ = ENNReal.ofReal (M ^ (-(7 / 256 : ℝ))) * ((∫⁻ p, ga p ∂(volume.prod volume)) +
          ENNReal.ofReal (16 : ℝ) * ∫⁻ p, gu p ∂(volume.prod volume)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hga_meas,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (M ^ (-(7 / 256 : ℝ))) *
          (ENNReal.ofReal (C₁ * E₁) + ENNReal.ofReal (16 : ℝ) * ENNReal.ofReal (E₂ ^ 2)) :=
        mul_le_mul_right (add_le_add ha₀_sq_lin (mul_le_mul_right hu_prod_lin _)) _
    _ = ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * (C₁ * E₁ + 16 * E₂ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]

private lemma high_freq_region2_bound (μ : Measure E4) [IsProbabilityMeasure μ]
    {r M C₂ I₈ E₂ : ℝ} (hr : 0 < r) (hM : 16 ≤ M) (hC₂_pos : 0 < C₂) (hE₂_pos : 0 < E₂)
    (hI₈_nn : 0 ≤ I₈)
    (hI₈_le : ∫⁻ ξ : E4, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-8 : ℝ)) ≤ ENNReal.ofReal (I₈ + 1))
    (hK_C1 : ∀ ξ₁ ξ₂ : E4,
      (1 + ‖(1 / 2 : ℝ) • ξ₁ + ξ₂‖) * ‖equilFourierKernel ξ₁ ξ₂‖ ≤ C₂ * (1 + ‖ξ₁‖ ^ 2))
    (hE₂_bound : ∫⁻ ξ : E4,
      ENNReal.ofReal (‖𝓕 (mollifyMeasureC μ r) ξ‖ ^ 2 * ‖ξ‖ ^ (-(1 / 32 : ℝ))) ≤
      ENNReal.ofReal E₂) :
    ∫⁻ p in {p | p ∈ highFreqSector M ∧ ‖p.1‖ < ‖p.2‖ ^ (1 / 16 : ℝ)},
      ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) ≤
    ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * (3000 * C₂ * (I₈ + 1) * (2 * E₂))) := by
  let fC := mollifyMeasureC μ r
  let u := fourierDecayWeight μ r
  have hu_meas : Measurable u := measurable_fourierDecayWeight μ hr
  have hu_nn : ∀ w, 0 ≤ u w :=
    fun w ↦ by dsimp only [u, fourierDecayWeight]; split_ifs <;> positivity
  have hu_sq_lin := lintegral_sq_fourierDecayWeight_le μ hE₂_bound
  let R₂ : Set (E4 × E4) := {p | p ∈ highFreqSector M ∧ ‖p.1‖ < ‖p.2‖ ^ (1 / 16 : ℝ)}
  have hR₂_meas : MeasurableSet R₂ := (measurableSet_highFreqSector M).inter
    (measurableSet_lt (measurable_norm.comp measurable_fst)
      ((measurable_norm.comp measurable_snd).pow_const _))
  have hpt2 : ∀ p ∈ R₂, ‖equilFreqIntegrand μ r p‖ ≤ (3000 * C₂ * M ^ (-(7 / 256 : ℝ))) *
      (1 + ‖p.1‖) ^ (-8 : ℝ) * ((u p.2) ^ 2 + (u (p.1 + p.2)) ^ 2) := by
    rintro p ⟨hpA, hpR⟩
    obtain ⟨_, hM2, hp2_8, hsum_ge, hsum_le⟩ := highFreqSector_geom hM hpA
    have hp2_pos : 0 < ‖p.2‖ := by linarith
    have hp2_ne : p.2 ≠ 0 := norm_pos_iff.mp hp2_pos
    have hsum_pos : 0 < ‖p.1 + p.2‖ := by linarith
    have hsum_ne : p.1 + p.2 ≠ 0 := norm_pos_iff.mp hsum_pos
    have hp1_half : ‖p.1‖ ≤ ‖p.2‖ / 2 := hpR.le.trans (rpow_one_sixteenth_le_half hp2_8)
    have hw_ge : (3 / 4 : ℝ) * ‖p.2‖ ≤ 1 + ‖(1 / 2 : ℝ) • p.1 + p.2‖ := by
      have htri := norm_sub_le ((1 / 2 : ℝ) • p.1 + p.2) ((1 / 2 : ℝ) • p.1)
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
      linarith
    have h1_le_r16 : 1 ≤ ‖p.2‖ ^ (1 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h1_le_r8 : 1 ≤ ‖p.2‖ ^ (1 / 8 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hp1_sq_le : 1 + ‖p.1‖ ^ 2 ≤ 2 * ‖p.2‖ ^ (1 / 8 : ℝ) := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hpR.le 2
      rw [← Real.rpow_natCast (‖p.2‖ ^ _), ← Real.rpow_mul hp2_pos.le,
        show (1 / 16 : ℝ) * (2 : ℕ) = 1 / 8 by norm_num] at hsq
      linarith
    have hK_le : ‖equilFourierKernel p.1 p.2‖ ≤ (8 / 3 : ℝ) * C₂ * ‖p.2‖ ^ (-(7 / 8 : ℝ)) := by
      have hmul : (3 / 4 : ℝ) * ‖p.2‖ * ‖equilFourierKernel p.1 p.2‖ ≤
          2 * C₂ * ‖p.2‖ ^ (1 / 8 : ℝ) :=
        ((mul_le_mul_of_nonneg_right hw_ge (norm_nonneg _)).trans (hK_C1 p.1 p.2)).trans
          ((mul_le_mul_of_nonneg_left hp1_sq_le hC₂_pos.le).trans_eq (by ring))
      refine ((le_div_iff₀' (by positivity)).mpr hmul).trans_eq ?_
      have hrp : ‖p.2‖ ^ (1 / 8 : ℝ) / ‖p.2‖ = ‖p.2‖ ^ (-(7 / 8 : ℝ)) := by
        nth_rw 2 [← Real.rpow_one ‖p.2‖]; rw [← Real.rpow_sub hp2_pos]; norm_num
      linear_combination (8 / 3 : ℝ) * C₂ * hrp
    have hjap : ‖p.2‖ ^ (-(1 / 2 : ℝ)) ≤ 256 * (1 + ‖p.1‖) ^ (-8 : ℝ) := by
      have h1 : 1 + ‖p.1‖ ≤ 2 * ‖p.2‖ ^ (1 / 16 : ℝ) := by linarith [hpR.le]
      have ha_pos : 0 < (1 + ‖p.1‖) ^ (8 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have hb_pos : 0 < ‖p.2‖ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hp2_pos _
      have h8 : (1 + ‖p.1‖) ^ (8 : ℝ) ≤ 256 * ‖p.2‖ ^ (1 / 2 : ℝ) := by
        rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        refine (pow_le_pow_left₀ (by positivity) h1 8).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (‖p.2‖ ^ _), ← Real.rpow_mul hp2_pos.le]; norm_num
      rw [Real.rpow_neg hp2_pos.le, Real.rpow_neg (by positivity)]
      refine (inv_le_iff_one_le_mul₀ hb_pos).mpr ?_
      calc (1 : ℝ) = (1 + ‖p.1‖) ^ (8 : ℝ) * ((1 + ‖p.1‖) ^ (8 : ℝ))⁻¹ :=
            (mul_inv_cancel₀ ha_pos.ne').symm
        _ ≤ (256 * ‖p.2‖ ^ (1 / 2 : ℝ)) * ((1 + ‖p.1‖) ^ (8 : ℝ))⁻¹ :=
            mul_le_mul_of_nonneg_right h8 (inv_nonneg.mpr ha_pos.le)
        _ = 256 * ((1 + ‖p.1‖) ^ (8 : ℝ))⁻¹ * ‖p.2‖ ^ (1 / 2 : ℝ) := by ring
    have hm_part2 : ‖p.2‖ ^ (-(11 / 32 : ℝ)) ≤ 2 * M ^ (-(7 / 256 : ℝ)) :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans
        (rpow_div_two_neg_le (by linarith) hM2 (by norm_num) (by norm_num))
    have hsum_part := rpow_div_two_neg_le hsum_pos (by linarith : ‖p.1 + p.2‖ / 2 ≤ ‖p.2‖)
      (by norm_num : 0 ≤ (1 / 64 : ℝ)) (by norm_num)
    have h78_le : ‖p.2‖ ^ (-(7 / 8 : ℝ)) ≤
        1024 * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ) *
          ‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ)) := by
      have hsplit78 : ‖p.2‖ ^ (-(7 / 8 : ℝ)) =
          (‖p.2‖ ^ (-(1 / 2 : ℝ)) * ‖p.2‖ ^ (-(11 / 32 : ℝ))) *
            (‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.2‖ ^ (-(1 / 64 : ℝ))) := by
        rw [← Real.rpow_add hp2_pos, ← Real.rpow_add hp2_pos, ← Real.rpow_add hp2_pos]
        norm_num
      rw [hsplit78]
      exact (mul_le_mul (mul_le_mul hjap hm_part2 (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_left hsum_part (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    have hf1_le : ‖𝓕 fC p.1‖ ≤ 1 := norm_fourier_mollifyMeasureC_le_one μ hr p.1
    have hu2 : u p.2 = ‖𝓕 fC p.2‖ * ‖p.2‖ ^ (-(1 / 64 : ℝ)) := by
      simp [u, fourierDecayWeight, fC, hp2_ne]
    have hus : u (p.1 + p.2) = ‖𝓕 fC (p.1 + p.2)‖ * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ)) := by
      simp [u, fourierDecayWeight, fC, hsum_ne]
    have ham_u : u p.2 * u (p.1 + p.2) ≤ (u p.2) ^ 2 + (u (p.1 + p.2)) ^ 2 := by
      nlinarith [sq_nonneg (u p.2 - u (p.1 + p.2)), hu_nn p.2, hu_nn (p.1 + p.2)]
    simp only [equilFreqIntegrand, norm_mul, RCLike.norm_conj]
    have hK_78 : ‖equilFourierKernel p.1 p.2‖ ≤
        (8192 / 3 : ℝ) * C₂ * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ) *
          (‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ))) :=
      (hK_le.trans (mul_le_mul_of_nonneg_left h78_le (by positivity))).trans_eq (by ring)
    have hprod_four : ‖𝓕 fC p.1‖ * ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖ ≤
        ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖ := by
      rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) hf1_le
    calc ‖𝓕 fC p.1‖ * ‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖ * ‖equilFourierKernel p.1 p.2‖
        ≤ (‖𝓕 fC p.2‖ * ‖𝓕 fC (p.1 + p.2)‖) *
            ((8192 / 3 : ℝ) * C₂ * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ) *
              (‖p.2‖ ^ (-(1 / 64 : ℝ)) * ‖p.1 + p.2‖ ^ (-(1 / 64 : ℝ)))) :=
          mul_le_mul hprod_four hK_78 (norm_nonneg _) (by positivity)
      _ = ((8192 / 3 : ℝ) * (C₂ * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ))) *
            (u p.2 * u (p.1 + p.2)) := by rw [hu2, hus]; ring
      _ ≤ (3000 * C₂ * M ^ (-(7 / 256 : ℝ))) * (1 + ‖p.1‖) ^ (-8 : ℝ) *
            ((u p.2) ^ 2 + (u (p.1 + p.2)) ^ 2) := by
          have hpos_fac : 0 ≤ C₂ * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ) := by positivity
          have h1 : (8192 / 3 : ℝ) * (C₂ * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ)) ≤
              3000 * (C₂ * M ^ (-(7 / 256 : ℝ)) * (1 + ‖p.1‖) ^ (-8 : ℝ)) := by nlinarith
          exact (mul_le_mul h1 ham_u (mul_nonneg (hu_nn _) (hu_nn _)) (by positivity)).trans_eq
            (by ring)
  let gr : E4 × E4 → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal ((1 + ‖p.1‖) ^ (-8 : ℝ)) *
      ENNReal.ofReal ((u p.2) ^ 2 + (u (p.1 + p.2)) ^ 2)
  have hgr_meas : Measurable gr :=
    (ENNReal.measurable_ofReal.comp ((measurable_const.add
      (measurable_norm.comp measurable_fst)).pow_const _)).mul
      (ENNReal.measurable_ofReal.comp
        (((hu_meas.comp measurable_snd).pow_const 2).add
          ((hu_meas.comp (measurable_fst.add measurable_snd)).pow_const 2)))
  have hint_rhs : ∫⁻ p, gr p ∂(volume.prod volume) ≤
      ENNReal.ofReal ((I₈ + 1) * (2 * E₂)) := by
    rw [lintegral_prod gr hgr_meas.aemeasurable]
    let gu2 : E4 → ℝ≥0∞ := fun w ↦ ENNReal.ofReal ((u w) ^ 2)
    have hgu2 : Measurable gu2 := ENNReal.measurable_ofReal.comp (hu_meas.pow_const 2)
    have hinner : ∀ ξ₁ : E4,
        ∫⁻ ξ₂ : E4, ENNReal.ofReal ((u ξ₂) ^ 2 + (u (ξ₁ + ξ₂)) ^ 2) ≤
          ENNReal.ofReal (2 * E₂) := fun ξ₁ ↦ by
      simp_rw [ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      change ∫⁻ ξ₂ : E4, (gu2 ξ₂ + gu2 (ξ₁ + ξ₂)) ≤ ENNReal.ofReal (2 * E₂)
      rw [lintegral_add_left hgu2, lintegral_add_left_eq_self gu2 ξ₁]
      exact (add_le_add hu_sq_lin hu_sq_lin).trans_eq (by
        rw [← ENNReal.ofReal_add hE₂_pos.le hE₂_pos.le, two_mul])
    calc ∫⁻ ξ₁ : E4, ∫⁻ ξ₂ : E4, gr (ξ₁, ξ₂)
        = ∫⁻ ξ₁ : E4, ENNReal.ofReal ((1 + ‖ξ₁‖) ^ (-8 : ℝ)) *
            ∫⁻ ξ₂ : E4, ENNReal.ofReal ((u ξ₂) ^ 2 + (u (ξ₁ + ξ₂)) ^ 2) :=
          lintegral_congr fun ξ₁ ↦ by
            dsimp only [gr]
            exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ∫⁻ ξ₁ : E4, ENNReal.ofReal ((1 + ‖ξ₁‖) ^ (-8 : ℝ)) * ENNReal.ofReal (2 * E₂) :=
          lintegral_mono fun ξ₁ ↦ mul_le_mul_right (hinner ξ₁) _
      _ = (∫⁻ ξ₁ : E4, ENNReal.ofReal ((1 + ‖ξ₁‖) ^ (-8 : ℝ))) * ENNReal.ofReal (2 * E₂) :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (I₈ + 1) * ENNReal.ofReal (2 * E₂) := mul_le_mul_left hI₈_le _
      _ = ENNReal.ofReal ((I₈ + 1) * (2 * E₂)) := (ENNReal.ofReal_mul (by positivity)).symm
  calc ∫⁻ p in R₂, ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume)
      ≤ ∫⁻ p in R₂, ENNReal.ofReal ((3000 * C₂ * M ^ (-(7 / 256 : ℝ))) *
          (1 + ‖p.1‖) ^ (-8 : ℝ) * ((u p.2) ^ 2 + (u (p.1 + p.2)) ^ 2))
          ∂(volume.prod volume) :=
        setLIntegral_mono' hR₂_meas fun p hp ↦ ENNReal.ofReal_le_ofReal (hpt2 p hp)
    _ ≤ ∫⁻ p : E4 × E4, ENNReal.ofReal (3000 * C₂ * M ^ (-(7 / 256 : ℝ))) * gr p
          ∂(volume.prod volume) := by
        refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun p ↦ ?_)
        dsimp only [gr]
        rw [mul_assoc (3000 * C₂ * M ^ (-(7 / 256 : ℝ))),
          ENNReal.ofReal_mul (p := 3000 * C₂ * M ^ (-(7 / 256 : ℝ))) (by positivity),
          ENNReal.ofReal_mul (p := (1 + ‖p.1‖) ^ (-8 : ℝ)) (by positivity)]
    _ = ENNReal.ofReal (3000 * C₂ * M ^ (-(7 / 256 : ℝ))) *
          ∫⁻ p, gr p ∂(volume.prod volume) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (3000 * C₂ * M ^ (-(7 / 256 : ℝ))) *
          ENNReal.ofReal ((I₈ + 1) * (2 * E₂)) :=
        mul_le_mul_right hint_rhs _
    _ = ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * (3000 * C₂ * (I₈ + 1) * (2 * E₂))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- **Universal high-frequency tail estimate**: there exists $C_{\mathrm{tail}} > 0$ such that
for every $(4 - 1/64, 2, \infty)$-Frostman probability measure $\mu$ on $\mathbb{R}^4$, every
scale $r > 0$, and every cutoff $M \ge 16$, the norm of the integral of `equilFreqIntegrand μ r`
outside $B(0, M) \times B(0, M)$ is at most $C_{\mathrm{tail}} M^{-7/256}$. -/
theorem high_freq_tail_norm_le :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (μ : Measure E4) [IsProbabilityMeasure μ],
        IsFrostmanMeasure μ (4 - 1 / 64) 2 ⊤ →
          ∀ {r M : ℝ}, 0 < r → 16 ≤ M →
            ‖∫ p in (Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M)ᶜ,
              equilFreqIntegrand μ r p‖ ≤ C_tail * M ^ (-(7 / 256 : ℝ)) := by
  obtain ⟨C₁, hC₁_pos, hK_L2⟩ := exists_integral_norm_equilFourierKernel_sq_le
  obtain ⟨C₂, hC₂_pos, hK_C1⟩ := exists_one_add_mul_norm_equilFourierKernel_le
  obtain ⟨E₁, E₂, hE₁_pos, hE₂_pos, hRE⟩ := frostman_weighted_fourier_lintegral_le
  have hI8_fin : (∫⁻ ξ : E4, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-8 : ℝ))) < ⊤ :=
    finite_integral_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num)
  let I₈ : ℝ := (∫⁻ ξ : E4, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-8 : ℝ))).toReal
  have hI₈_nn : 0 ≤ I₈ := ENNReal.toReal_nonneg
  have hI₈_le : ∫⁻ ξ : E4, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-8 : ℝ)) ≤ ENNReal.ofReal (I₈ + 1) := by
    rw [← ENNReal.ofReal_toReal hI8_fin.ne]
    exact ENNReal.ofReal_le_ofReal (by dsimp [I₈]; linarith)
  let C_R1 : ℝ := C₁ * E₁ + 16 * E₂ ^ 2
  let C_R2 : ℝ := 3000 * C₂ * (I₈ + 1) * (2 * E₂)
  let C_tail : ℝ := 3 * (C_R1 + C_R2) + 1
  refine ⟨C_tail, by positivity, fun μ _ hμ r M hr hM ↦ ?_⟩
  obtain ⟨hE₁_bound, hE₂_bound⟩ := hRE μ hμ hr
  have hred := high_freq_reduce_to_sector μ hr (M := M)
  have hR₁ := high_freq_region1_bound μ hr hM hC₁_pos hE₁_pos hE₂_pos hK_L2 hE₁_bound hE₂_bound
  have hR₂ := high_freq_region2_bound μ hr hM hC₂_pos hE₂_pos hI₈_nn hI₈_le hK_C1 hE₂_bound
  have hsplit_sec : highFreqSector M ⊆
      {p | p ∈ highFreqSector M ∧ ‖p.2‖ ^ (1 / 16 : ℝ) ≤ ‖p.1‖} ∪
        {p | p ∈ highFreqSector M ∧ ‖p.1‖ < ‖p.2‖ ^ (1 / 16 : ℝ)} := fun p hp ↦ by
    rcases le_or_gt (‖p.2‖ ^ (1 / 16 : ℝ)) ‖p.1‖ with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  have hsec_le : ∫⁻ p in highFreqSector M,
      ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) ≤
      ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * (C_R1 + C_R2)) := by
    calc ∫⁻ p in highFreqSector M,
            ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume)
        ≤ ∫⁻ p in {p | p ∈ highFreqSector M ∧ ‖p.2‖ ^ (1 / 16 : ℝ) ≤ ‖p.1‖},
            ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) +
          ∫⁻ p in {p | p ∈ highFreqSector M ∧ ‖p.1‖ < ‖p.2‖ ^ (1 / 16 : ℝ)},
            ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) :=
          (lintegral_mono_set hsplit_sec).trans (lintegral_union_le _ _ _)
      _ ≤ ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * C_R1) +
            ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * C_R2) := add_le_add hR₁ hR₂
      _ = ENNReal.ofReal (M ^ (-(7 / 256 : ℝ)) * (C_R1 + C_R2)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  have htot_lin : ∫⁻ p in (Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M)ᶜ,
      ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume) ≤
      ENNReal.ofReal (C_tail * M ^ (-(7 / 256 : ℝ))) := by
    refine (hred.trans (mul_le_mul_right hsec_le 3)).trans ?_
    have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
    rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hm_nn : 0 ≤ M ^ (-(7 / 256 : ℝ)) := Real.rpow_nonneg (by linarith) _
    dsimp [C_tail]
    nlinarith
  have hΦ_int := integrable_equilFreqIntegrand μ hr
  calc ‖∫ p in (Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M)ᶜ,
          equilFreqIntegrand μ r p‖
      ≤ ∫ p in (Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M)ᶜ,
          ‖equilFreqIntegrand μ r p‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ p in (Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M)ᶜ,
          ENNReal.ofReal ‖equilFreqIntegrand μ r p‖ ∂(volume.prod volume)).toReal :=
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hΦ_int.norm.integrableOn.aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (C_tail * M ^ (-(7 / 256 : ℝ)))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_lin
    _ = C_tail * M ^ (-(7 / 256 : ℝ)) := ENNReal.toReal_ofReal (by positivity)

/-! ### Low-frequency box comparison -/

/-- **Low-frequency box comparison**: on $B(0, M) \times B(0, M)$, the difference between
`equilFreqIntegrand μ ε` and `equilFreqIntegrand μ ρ` ($0 < \varepsilon \le \rho$) is controlled
by `6 * δ_low * (volume.real (ball 0 M)) ^ 2`. -/
theorem low_freq_box_diff_le (μ : Measure E4) [IsProbabilityMeasure μ]
    {ε ρ M δ_low : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) (hM : 0 < M) (hδ_nn : 0 ≤ δ_low)
    (hδ : ∀ η : E4, ‖η‖ ≤ 2 * M * ρ → ‖𝓕 equilMollifierC η - 1‖ ≤ δ_low) :
    ‖∫ p in Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M,
        (equilFreqIntegrand μ ε p - equilFreqIntegrand μ ρ p)‖ ≤
      6 * δ_low * (volume.real (Metric.ball (0 : E4) M)) ^ 2 := by
  have hρ : 0 < ρ := hε.trans_le hερ
  let S_M : Set (E4 × E4) := Metric.ball (0 : E4) M ×ˢ Metric.ball (0 : E4) M
  have hS_meas : MeasurableSet S_M := Metric.isOpen_ball.measurableSet.prod
    Metric.isOpen_ball.measurableSet
  have hS_fin : (volume.prod volume) S_M ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_ball_lt_top.ne measure_ball_lt_top.ne
  have hfour_diff : ∀ w : E4, ‖w‖ ≤ 2 * M →
      ‖𝓕 (mollifyMeasureC μ ε) w - 𝓕 (mollifyMeasureC μ ρ) w‖ ≤ 2 * δ_low := by
    intro w hw
    rw [fourier_mollifyMeasureC μ hε w, fourier_mollifyMeasureC μ hρ w, ← mul_sub,
      show 𝓕 equilMollifierC (ε • w) - 𝓕 equilMollifierC (ρ • w) =
        (𝓕 equilMollifierC (ε • w) - 1) - (𝓕 equilMollifierC (ρ • w) - 1) by ring,
      norm_mul]
    have he1 : ‖ε • w‖ ≤ 2 * M * ρ := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [norm_nonneg w]
    have he2 : ‖ρ • w‖ ≤ 2 * M * ρ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith [norm_nonneg w]
    calc ‖fourierMeasure μ w‖ *
            ‖(𝓕 equilMollifierC (ε • w) - 1) - (𝓕 equilMollifierC (ρ • w) - 1)‖
        ≤ 1 * (‖𝓕 equilMollifierC (ε • w) - 1‖ + ‖𝓕 equilMollifierC (ρ • w) - 1‖) :=
          mul_le_mul (norm_fourierMeasure_le_one μ w) (norm_sub_le _ _) (norm_nonneg _)
            zero_le_one
      _ ≤ 1 * (δ_low + δ_low) :=
          mul_le_mul_of_nonneg_left (add_le_add (hδ _ he1) (hδ _ he2)) zero_le_one
      _ = 2 * δ_low := by ring
  have hpt : ∀ p ∈ S_M,
      ‖equilFreqIntegrand μ ε p - equilFreqIntegrand μ ρ p‖ ≤ 6 * δ_low := by
    rintro ⟨ξ₁, ξ₂⟩ ⟨h1, h2⟩
    rw [Metric.mem_ball, dist_zero_right] at h1 h2
    have hw1 : ‖ξ₁‖ ≤ 2 * M := by linarith
    have hw2 : ‖ξ₂‖ ≤ 2 * M := by linarith
    have hw3 : ‖ξ₁ + ξ₂‖ ≤ 2 * M := (norm_add_le ξ₁ ξ₂).trans (by linarith)
    let a₁ := 𝓕 (mollifyMeasureC μ ε) ξ₁
    let b₁ := 𝓕 (mollifyMeasureC μ ε) ξ₂
    let c₁ := starRingEnd ℂ (𝓕 (mollifyMeasureC μ ε) (ξ₁ + ξ₂))
    let a₂ := 𝓕 (mollifyMeasureC μ ρ) ξ₁
    let b₂ := 𝓕 (mollifyMeasureC μ ρ) ξ₂
    let c₂ := starRingEnd ℂ (𝓕 (mollifyMeasureC μ ρ) (ξ₁ + ξ₂))
    have ht1 : ‖a₁ - a₂‖ ≤ 2 * δ_low := hfour_diff ξ₁ hw1
    have ht2 : ‖b₁ - b₂‖ ≤ 2 * δ_low := hfour_diff ξ₂ hw2
    have ht3 : ‖c₁ - c₂‖ ≤ 2 * δ_low := by
      dsimp only [c₁, c₂]
      rw [← map_sub, RCLike.norm_conj]
      exact hfour_diff (ξ₁ + ξ₂) hw3
    have hb₁_le : ‖b₁‖ ≤ 1 := norm_fourier_mollifyMeasureC_le_one μ hε ξ₂
    have hc₁_le : ‖c₁‖ ≤ 1 := by
      dsimp only [c₁]; rw [RCLike.norm_conj]
      exact norm_fourier_mollifyMeasureC_le_one μ hε (ξ₁ + ξ₂)
    have ha₂_le : ‖a₂‖ ≤ 1 := norm_fourier_mollifyMeasureC_le_one μ hρ ξ₁
    have hb₂_le : ‖b₂‖ ≤ 1 := norm_fourier_mollifyMeasureC_le_one μ hρ ξ₂
    have htel : a₁ * b₁ * c₁ - a₂ * b₂ * c₂ =
        (a₁ - a₂) * b₁ * c₁ + a₂ * (b₁ - b₂) * c₁ + a₂ * b₂ * (c₁ - c₂) := by ring
    have hprod_le : ‖a₁ * b₁ * c₁ - a₂ * b₂ * c₂‖ ≤ 6 * δ_low := by
      rw [htel]
      refine ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
      simp only [norm_mul]
      have p1 : ‖a₁ - a₂‖ * ‖b₁‖ * ‖c₁‖ ≤ 2 * δ_low := by
        have p1a : ‖b₁‖ * ‖c₁‖ ≤ 1 :=
          (mul_le_mul hb₁_le hc₁_le (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
        rw [mul_assoc]
        exact (mul_le_mul ht1 p1a (by positivity) (by positivity)).trans_eq (mul_one _)
      have p2 : ‖a₂‖ * ‖b₁ - b₂‖ * ‖c₁‖ ≤ 2 * δ_low := by
        have p2a : ‖a₂‖ * ‖b₁ - b₂‖ ≤ 2 * δ_low :=
          (mul_le_mul ha₂_le ht2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul p2a hc₁_le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
      have p3 : ‖a₂‖ * ‖b₂‖ * ‖c₁ - c₂‖ ≤ 2 * δ_low := by
        have p3a : ‖a₂‖ * ‖b₂‖ ≤ 1 :=
          (mul_le_mul ha₂_le hb₂_le (norm_nonneg _) zero_le_one).trans_eq
          (one_mul 1)
        exact (mul_le_mul p3a ht3 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      linarith
    dsimp only [equilFreqIntegrand]
    rw [← sub_mul, norm_mul]
    calc ‖a₁ * b₁ * c₁ - a₂ * b₂ * c₂‖ * ‖equilFourierKernel ξ₁ ξ₂‖
        ≤ (6 * δ_low) * 1 := mul_le_mul hprod_le (norm_equilFourierKernel_le_one ξ₁ ξ₂)
          (norm_nonneg _) (by positivity)
      _ = 6 * δ_low := mul_one _
  calc ‖∫ p in S_M, (equilFreqIntegrand μ ε p - equilFreqIntegrand μ ρ p)‖
      ≤ ∫ p in S_M, ‖equilFreqIntegrand μ ε p - equilFreqIntegrand μ ρ p‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _p in S_M, (6 * δ_low) :=
        setIntegral_mono_on
          ((integrable_equilFreqIntegrand μ hε).sub
            (integrable_equilFreqIntegrand μ hρ)).norm.integrableOn
          (integrableOn_const hS_fin) hS_meas hpt
    _ = 6 * δ_low * (volume.real (Metric.ball (0 : E4) M)) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def,
          show (volume : Measure (E4 × E4)) S_M = (volume.prod volume) S_M from rfl,
          Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, sq]

end PaperLib.MeasureTheory

end
