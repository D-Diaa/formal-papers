/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Bergman

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Subharmonic $L^p$ Mean Value Inequalities for Holomorphic Functions ($0 < p < \infty$)

Establishes the sharp subharmonic circle, Euclidean disc area, and Poisson $L^p$ mean value
inequalities together with radial $L^p$ circle-mean monotonicity for holomorphic functions in the
full exponent range $0 < p < \infty$ (including the non-Banach regime $0 < p < 1$ where
$z \mapsto \|z\|^p$ fails to be convex on $\mathbb{C}$).

The circle mean inequality combines Jensen's formula for $\log \|f\|$ with convex Jensen's
inequality for $\exp$ on $(0, 2\pi]$. Polar integration yields the normalized Euclidean disc area
mean inequality in both unconditional `ℝ≥0∞` `lintegral` form and Bochner `∫` form. Composing with
disc automorphisms and changing angular variables via the principal-branch logarithm phase map
yields the Poisson subharmonic estimate on subdiscs of the unit disc and monotonicity of radial
$L^p$ circle means on $[0, 1)$.

## Main declarations

* `Complex.norm_rpow_le_circleAverage_of_analyticOnNhd`,
  `DifferentiableOn.norm_rpow_le_circleAverage`:
  subharmonic $L^p$ circle mean inequality $\|f(c)\|^p \le \frac{1}{2\pi}\int_0^{2\pi}
  \|f(c + R e^{i\theta})\|^p\,\mathrm{d}\theta$ for $0 < p < \infty$ and $R > 0$.
* `Complex.enorm_rpow_le_setLIntegral_ball_diskAreaMeasure`,
  `Complex.norm_rpow_le_setIntegral_ball_diskAreaMeasure`,
  `Complex.norm_rpow_le_setIntegral_ball_diskAreaMeasure_of_closedBall_subset`:
  subharmonic $L^p$ area mean inequality on Euclidean subdiscs $D(c, R) \subseteq \mathbb{D}$ with
  respect to `Complex.diskAreaMeasure`.
* `Complex.poisson_circleIntegral_eq_one`,
  `Complex.norm_rpow_le_poisson_circleIntegral`,
  `Complex.circleAverage_norm_rpow_mono`:
  normalization of the Poisson kernel on $\partial D(0, r)$, the Poisson subharmonic $L^p$
  estimate for $0 < p < \infty$, and radial monotonicity of `Real.circleAverage (‖f ·‖ ^ p) 0 r`
  for $0 \le r_1 \le r_2 < 1$.
* `Complex.not_convexOn_norm_rpow_half`,
  `Complex.one_lt_circleAverage_norm_one_add_half_rpow_half`,
  `Complex.circleAverage_norm_one_sub_norm_sq_lt`:
  non-convexity of $z \mapsto \|z\|^{1/2}$, strict subharmonic circle mean inequality for
  $f(z) = 1 + z / 2$ at $p = 1 / 2$, and failure of the circle mean inequality without
  holomorphicity for $z \mapsto 1 - \|z\|^2$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real ComplexConjugate Interval

namespace Complex

/-! ### Section 1: Subharmonic $L^p$ Circle Mean Inequality -/

section CircleMean

private lemma log_norm_le_circleAverage_of_analyticOnNhd {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    Real.log ‖f c‖ ≤ Real.circleAverage (fun x ↦ Real.log ‖f x‖) c R := by
  have hjensen := hf.circleAverage_log_norm hfc
  have hsum_nn :
      0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (closedBall c |R|) u : ℝ) *
        Real.log (R * ‖c - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall c |R|
    · by_cases huc : u = c
      · subst huc
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu,
          (hf u hu).analyticOrderAt_eq_zero.mpr hfc]
        simp
      · refine mul_nonneg
          (Int.cast_nonneg_iff.mpr (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u))
          (Real.log_nonneg ?_)
        have hdist : ‖c - u‖ ≤ R := by
          simpa [dist_eq_norm', abs_of_pos hR] using mem_closedBall.mp hu
        have hpos : 0 < ‖c - u‖ := norm_sub_pos_iff.mpr (Ne.symm huc)
        rw [← div_eq_mul_inv, one_le_div hpos]
        exact hdist
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  linarith

private lemma exp_mul_log_norm_eventuallyEq_codiscreteWithin {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c |R|)) (hfc : f c ≠ 0) :
    (fun z ↦ Real.exp (p * Real.log ‖f z‖)) =ᶠ[codiscreteWithin (sphere c |R|)]
      (fun z ↦ ‖f z‖ ^ p) := by
  have hc_mem : c ∈ closedBall c |R| := mem_closedBall_self (abs_nonneg R)
  have hord_c : meromorphicOrderAt f c ≠ ⊤ := by
    rw [(hf c hc_mem).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfc]
    exact WithTop.zero_ne_top
  have hord_all : ∀ u : closedBall c |R|, meromorphicOrderAt f u ≠ ⊤ :=
    (hf.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨⟨c, hc_mem⟩, (convex_closedBall c |R|).isPreconnected⟩).mp ⟨⟨c, hc_mem⟩, hord_c⟩
  have hne_cb : ∀ᶠ z in codiscreteWithin (closedBall c |R|), f z ≠ 0 := by
    filter_upwards [(MeromorphicOn.divisor f (closedBall c |R|)).eq_zero_codiscreteWithin,
      self_mem_codiscreteWithin (closedBall c |R|)] with z hdz hz hfz
    have hmem : z ∈ closedBall c |R| ∩ f ⁻¹' {0} := ⟨hz, hfz⟩
    rw [hf.meromorphicNFOn.zero_set_eq_divisor_support hord_all] at hmem
    exact hmem hdz
  filter_upwards [codiscreteWithin_mono sphere_subset_closedBall hne_cb] with z hfz
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hfz), mul_comm]

/-- Subharmonic $L^p$ circle mean inequality for analytic functions on a closed disc: for every
$0 < p < \infty$, $R > 0$, and $f : \mathbb{C} \to \mathbb{C}$ analytic on a neighbourhood of
`Metric.closedBall c R`, the $p$-th power of `‖f c‖` is bounded above by the circle average of
`z ↦ ‖f z‖ ^ p` on `Metric.sphere c R`. -/
theorem norm_rpow_le_circleAverage_of_analyticOnNhd {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ‖f c‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) c R := by
  by_cases hfc : f c = 0
  · rw [hfc, norm_zero, Real.zero_rpow hp.ne']
    exact Real.circleAverage_nonneg_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hfR : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [abs_of_pos hR]
  have hlog := log_norm_le_circleAverage_of_analyticOnNhd hR hfR hfc
  have hplog : p * Real.log ‖f c‖ ≤ Real.circleAverage (fun x ↦ p * Real.log ‖f x‖) c R := by
    have hsmul := Real.circleAverage_fun_smul (a := p) (f := fun x ↦ Real.log ‖f x‖) (c := c)
      (R := R)
    simp only [smul_eq_mul] at hsmul
    rw [hsmul]
    exact mul_le_mul_of_nonneg_left hlog hp.le
  have hcod := exp_mul_log_norm_eventuallyEq_codiscreteWithin (p := p) hfR hfc
  have hci_rpow : CircleIntegrable (fun z ↦ ‖f z‖ ^ p) c R :=
    ((hfR.continuousOn.mono sphere_subset_closedBall).norm.rpow_const
      fun _ _ ↦ Or.inr hp.le).circleIntegrable'
  have hci_exp : CircleIntegrable (fun z ↦ Real.exp (p * Real.log ‖f z‖)) c R :=
    (circleIntegrable_congr_codiscreteWithin hcod).mpr hci_rpow
  have hci_log : CircleIntegrable (fun z ↦ p * Real.log ‖f z‖) c R :=
    ((hfR.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm).smul p
  have hvol0 : volume (Ι (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
    rw [uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  have hvol_top : volume (Ι (0 : ℝ) (2 * Real.pi)) ≠ ∞ := by
    rw [uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hconv := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
    hvol0 hvol_top (Eventually.of_forall fun _ ↦ mem_univ _)
    (intervalIntegrable_iff.mp hci_log) (intervalIntegrable_iff.mp hci_exp)
  rw [← Real.circleAverage_eq_intervalAverage (f := fun z ↦ p * Real.log ‖f z‖) (c := c) (R := R),
    ← Real.circleAverage_eq_intervalAverage
      (f := fun z ↦ Real.exp (p * Real.log ‖f z‖)) (c := c) (R := R),
    Real.circleAverage_congr_codiscreteWithin hcod hR.ne'] at hconv
  calc
    ‖f c‖ ^ p = Real.exp (p * Real.log ‖f c‖) := by
      rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hfc), mul_comm]
    _ ≤ Real.exp (Real.circleAverage (fun z ↦ p * Real.log ‖f z‖) c R) :=
      Real.exp_le_exp.mpr hplog
    _ ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) c R := hconv

/-- Subharmonic $L^p$ circle mean inequality for functions complex-differentiable on an open
superset of `Metric.closedBall c R`. -/
theorem _root_.DifferentiableOn.norm_rpow_le_circleAverage {f : ℂ → ℂ} {U : Set ℂ} {c : ℂ}
    {R p : ℝ} (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hsub : closedBall c R ⊆ U)
    (hp : 0 < p) (hR : 0 < R) :
    ‖f c‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖f z‖ ^ p) c R :=
  norm_rpow_le_circleAverage_of_analyticOnNhd hp hR ((hf.analyticOnNhd hU).mono hsub)

end CircleMean

/-! ### Section 2: Subharmonic $L^p$ Area Mean Inequalities on Euclidean Subdiscs -/

section AreaMean

private lemma polarCoord_symm_add_eq_circleMap (c : ℂ) (q : ℝ × ℝ) :
    Complex.polarCoord.symm q + c = circleMap c q.1 q.2 := by
  simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I, add_comm]

private lemma polarCoord_mem_ball_zero_iff {R : ℝ} {q : ℝ × ℝ} (hq : q ∈ polarCoord.target) :
    Complex.polarCoord.symm q ∈ ball (0 : ℂ) R ↔
      q ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := by
  simp only [polarCoord_target, mem_prod, mem_Ioi, mem_Ioo] at hq
  rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hq.1]
  exact ⟨fun h ↦ ⟨⟨hq.1, h⟩, hq.2⟩, fun h ↦ h.1.2⟩

private lemma setIntegral_Ioo_neg_pi_pi_circleMap_real (g : ℂ → ℝ) (c : ℂ) (ρ : ℝ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) =
      2 * Real.pi * Real.circleAverage g c ρ := by
  have hIoo : ∫ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) =
      ∫ θ in (-Real.pi)..Real.pi, g (circleMap c ρ θ) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hper : Function.Periodic (fun θ : ℝ ↦ g (circleMap c ρ θ)) (2 * Real.pi) :=
    fun θ ↦ congrArg g (periodic_circleMap c ρ θ)
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [hIoo, hshift, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- Unconditional `ℝ≥0∞` subharmonic $L^p$ area mean inequality on any Euclidean subdisc
`Metric.ball c R ⊆ Metric.ball (0 : ℂ) 1` for $0 < p < \infty$ and $R > 0$, requiring no
integrability assumption on `f`. -/
theorem enorm_rpow_le_setLIntegral_ball_diskAreaMeasure {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hsub : ball c R ⊆ ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ‖f c‖ₑ ^ p ≤ ENNReal.ofReal (R⁻¹ ^ 2) * ∫⁻ z in ball c R, ‖f z‖ₑ ^ p ∂diskAreaMeasure := by
  let g : ℂ → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ p
  have hmeas_int : ∫⁻ z in ball c R, g z ∂diskAreaMeasure =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ z in ball c R, g z := by
    rw [diskAreaMeasure_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr hsub]
  have hshift : ∫⁻ z in ball c R, g z = ∫⁻ w in ball (0 : ℂ) R, g (w + c) := by
    rw [← lintegral_indicator isOpen_ball.measurableSet,
      ← (measurePreserving_add_right volume c).lintegral_comp_emb
        (MeasurableEquiv.addRight c).measurableEmbedding,
      ← lintegral_indicator isOpen_ball.measurableSet]
    refine lintegral_congr fun w ↦ ?_
    by_cases hw : w ∈ ball (0 : ℂ) R
    · have hwc : w + c ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
      rw [indicator_of_mem hwc, indicator_of_mem hw]
    · have hwc : w + c ∉ ball c R := by simpa [mem_ball, dist_eq_norm] using hw
      rw [indicator_of_notMem hwc, indicator_of_notMem hw]
  have hprod_sub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target :=
    Set.prod_mono Ioo_subset_Ioi_self Subset.rfl
  have hpolar : ∫⁻ w in ball (0 : ℂ) R, g (w + c) =
      ∫⁻ ρ in Ioo (0 : ℝ) R,
        ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) := by
    rw [← lintegral_indicator isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
    have hset : ∀ q ∈ polarCoord.target,
        ENNReal.ofReal q.1 • (ball (0 : ℂ) R).indicator (fun w ↦ g (w + c))
            (Complex.polarCoord.symm q) =
          (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi).indicator
            (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * g (circleMap c q.1 q.2)) q := fun q hq ↦ by
      by_cases hmem : Complex.polarCoord.symm q ∈ ball (0 : ℂ) R
      · rw [indicator_of_mem hmem, indicator_of_mem ((polarCoord_mem_ball_zero_iff hq).mp hmem),
          smul_eq_mul, polarCoord_symm_add_eq_circleMap]
      · rw [indicator_of_notMem hmem,
          indicator_of_notMem (mt (polarCoord_mem_ball_zero_iff hq).mpr hmem),
          smul_eq_mul, mul_zero]
    rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hset,
      setLIntegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_left.mpr hprod_sub, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have haemeas_prod : AEMeasurable
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 * g (circleMap c q.1 q.2))
        ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
      rw [Measure.prod_restrict]
      have hmaps : MapsTo (fun q : ℝ × ℝ ↦ circleMap c q.1 q.2)
          (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) (ball (0 : ℂ) 1) := fun q hq ↦ by
        apply hsub
        rw [mem_ball_iff_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hq.1.1]
        exact hq.1.2
      have hcont_g : ContinuousOn (fun q : ℝ × ℝ ↦ g (circleMap c q.1 q.2))
          (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) :=
        ENNReal.continuous_rpow_const.comp_continuousOn
          ((hf.continuousOn.comp (Real.circleMap.continuous (c := c)).continuousOn hmaps).eNorm)
      exact (ENNReal.continuous_ofReal.comp continuous_fst).measurable.aemeasurable.mul
        (hcont_g.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
    rw [lintegral_prod _ haemeas_prod]
    refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
    dsimp only
    have hcont_θ : Continuous (fun θ : ℝ ↦ g (circleMap c ρ θ)) := by
      have hmaps_univ : ∀ θ : ℝ, circleMap c ρ θ ∈ ball (0 : ℂ) 1 := fun θ ↦ by
        apply hsub
        rw [mem_ball_iff_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
        exact hρ.2
      exact ENNReal.continuous_rpow_const.comp
        ((hf.continuousOn.comp_continuous (continuous_circleMap c ρ) hmaps_univ).eNorm)
    exact lintegral_const_mul (ENNReal.ofReal ρ) hcont_θ.measurable
  have hslice : ∀ ρ ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal (2 * Real.pi * ρ) * (‖f c‖ₑ ^ p) ≤
        ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) := by
    intro ρ hρ
    have hρ_pos : 0 < ρ := hρ.1
    have hcb_sub : closedBall c ρ ⊆ ball (0 : ℂ) 1 := (closedBall_subset_ball hρ.2).trans hsub
    have hcirc := hf.norm_rpow_le_circleAverage isOpen_ball hcb_sub hp hρ_pos
    have hcont_θ : Continuous (fun θ : ℝ ↦ ‖f (circleMap c ρ θ)‖ ^ p) :=
      (hf.continuousOn.comp_continuous (continuous_circleMap c ρ) fun θ ↦
        hcb_sub (circleMap_mem_closedBall c hρ_pos.le θ)).norm.rpow_const fun _ ↦ Or.inr hp.le
    have hint_θ : IntegrableOn (fun θ : ℝ ↦ ‖f (circleMap c ρ θ)‖ ^ p)
        (Ioo (-Real.pi) Real.pi) volume :=
      (hcont_θ.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hg_eq : ∀ θ : ℝ, g (circleMap c ρ θ) = ENNReal.ofReal (‖f (circleMap c ρ θ)‖ ^ p) :=
      fun θ ↦ by
        dsimp only [g]
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    have hlint_eq : ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) =
        ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z ↦ ‖f z‖ ^ p) c ρ) := by
      simp_rw [hg_eq]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_θ
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        setIntegral_Ioo_neg_pi_pi_circleMap_real (fun z ↦ ‖f z‖ ^ p) c ρ]
    have hfc_eq : ‖f c‖ₑ ^ p = ENNReal.ofReal (‖f c‖ ^ p) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    rw [hlint_eq, hfc_eq,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi * ρ),
      ← ENNReal.ofReal_mul hρ_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmul := mul_le_mul_of_nonneg_left hcirc (by positivity : 0 ≤ 2 * Real.pi * ρ)
    linarith
  have hrad_int : ∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal (2 * Real.pi * ρ) =
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hint_ρ : IntegrableOn (fun ρ : ℝ ↦ 2 * Real.pi * ρ) (Ioo (0 : ℝ) R) volume :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hae_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] fun ρ : ℝ ↦ 2 * Real.pi * ρ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun ρ hρ ↦ mul_nonneg Real.two_pi_pos.le hρ.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ hae_nn,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_const_mul, integral_id]
    congr 1
    ring
  have hmono : ∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal (2 * Real.pi * ρ) * (‖f c‖ₑ ^ p) ≤
      ∫⁻ ρ in Ioo (0 : ℝ) R,
        ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, g (circleMap c ρ θ) :=
    setLIntegral_mono' measurableSet_Ioo hslice
  have hmeas_rad : Measurable (fun ρ : ℝ ↦ ENNReal.ofReal (2 * Real.pi * ρ)) := by fun_prop
  rw [lintegral_mul_const (‖f c‖ₑ ^ p) hmeas_rad, hrad_int, ← hpolar, ← hshift] at hmono
  calc
    ‖f c‖ₑ ^ p = ENNReal.ofReal (R⁻¹ ^ 2) * ENNReal.ofReal Real.pi⁻¹ *
        (ENNReal.ofReal (Real.pi * R ^ 2) * (‖f c‖ₑ ^ p)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        show R⁻¹ ^ 2 * Real.pi⁻¹ * (Real.pi * R ^ 2) = 1 by
          field_simp [hR.ne', Real.pi_pos.ne'],
        ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (R⁻¹ ^ 2) * ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ z in ball c R, g z :=
      mul_le_mul_right hmono _
    _ = ENNReal.ofReal (R⁻¹ ^ 2) * ∫⁻ z in ball c R, g z ∂diskAreaMeasure := by
      rw [hmeas_int, mul_assoc]

/-- Bochner-integral subharmonic $L^p$ area mean inequality on any Euclidean subdisc
`Metric.ball c R ⊆ Metric.ball (0 : ℂ) 1` ($0 < p < \infty$, $R > 0$) under `IntegrableOn`. -/
theorem norm_rpow_le_setIntegral_ball_diskAreaMeasure {f : ℂ → ℂ} {c : ℂ} {R p : ℝ}
    (hp : 0 < p) (hR : 0 < R) (hsub : ball c R ⊆ ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball c R) diskAreaMeasure) :
    ‖f c‖ ^ p ≤ R⁻¹ ^ 2 * ∫ z in ball c R, ‖f z‖ ^ p ∂diskAreaMeasure := by
  have hen := enorm_rpow_le_setLIntegral_ball_diskAreaMeasure hp hR hsub hf
  have hfc_eq : ‖f c‖ₑ ^ p = ENNReal.ofReal (‖f c‖ ^ p) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hlint_eq : ∫⁻ z in ball c R, ‖f z‖ₑ ^ p ∂diskAreaMeasure =
      ENNReal.ofReal (∫ z in ball c R, ‖f z‖ ^ p ∂diskAreaMeasure) := by
    have hfun : (fun z : ℂ ↦ ‖f z‖ₑ ^ p) = fun z ↦ ENNReal.ofReal (‖f z‖ ^ p) := by
      ext z
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    rw [hfun, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  have hint_nn : 0 ≤ ∫ z in ball c R, ‖f z‖ ^ p ∂diskAreaMeasure :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  rw [hfc_eq, hlint_eq, ← ENNReal.ofReal_mul (by positivity)] at hen
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hint_nn)).mp hen

/-- Subharmonic $L^p$ area mean inequality on any compactly contained Euclidean subdisc
`Metric.closedBall c R ⊆ Metric.ball (0 : ℂ) 1` ($0 < p < \infty$, $R > 0$), with automatic
integrability from continuity on the compact closed disc. -/
theorem norm_rpow_le_setIntegral_ball_diskAreaMeasure_of_closedBall_subset {f : ℂ → ℂ} {c : ℂ}
    {R p : ℝ} (hp : 0 < p) (hR : 0 < R) (hsub : closedBall c R ⊆ ball (0 : ℂ) 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ‖f c‖ ^ p ≤ R⁻¹ ^ 2 * ∫ z in ball c R, ‖f z‖ ^ p ∂diskAreaMeasure := by
  have hcont : ContinuousOn (fun z ↦ ‖f z‖ ^ p) (closedBall c R) :=
    (hf.continuousOn.mono hsub).norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hint : IntegrableOn (fun z ↦ ‖f z‖ ^ p) (ball c R) diskAreaMeasure :=
    (hcont.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  exact norm_rpow_le_setIntegral_ball_diskAreaMeasure hp hR (ball_subset_closedBall.trans hsub)
    hf hint

end AreaMean

/-! ### Section 3: Poisson Subharmonic Estimate and Monotonicity of Radial $L^p$ Circle Means -/

section PoissonAndMonotonicity

private noncomputable def discAut (a ζ : ℂ) : ℂ :=
  (a + ζ) / (1 + starRingEnd ℂ a * ζ)

private lemma one_add_conj_mul_ne_zero {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    1 + starRingEnd ℂ a * ζ ≠ 0 := by
  intro h0
  have hnorm : ‖starRingEnd ℂ a * ζ‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    calc
      ‖a‖ * ‖ζ‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hζ (norm_nonneg a)
      _ = ‖a‖ := mul_one ‖a‖
      _ < 1 := ha
  have heq : starRingEnd ℂ a * ζ = -1 := eq_neg_of_add_eq_zero_right h0
  rw [heq, norm_neg, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

private lemma norm_discAut_le_one {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ ≤ 1) :
    ‖discAut a ζ‖ ≤ 1 := by
  have hden_pos : 0 < ‖1 + starRingEnd ℂ a * ζ‖ :=
    norm_pos_iff.mpr (one_add_conj_mul_ne_zero ha hζ)
  rw [discAut, norm_div, div_le_one hden_pos, ← sq_le_sq₀ (norm_nonneg _) hden_pos.le,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  have ha2 : a.re * a.re + a.im * a.im < 1 := by
    have h := sq_lt_one_iff₀ (norm_nonneg a) |>.mpr ha
    rwa [← normSq_eq_norm_sq, normSq_apply] at h
  have hζ2 : ζ.re * ζ.re + ζ.im * ζ.im ≤ 1 := by
    have h := sq_le_one_iff₀ (norm_nonneg ζ) |>.mpr hζ
    rwa [← normSq_eq_norm_sq, normSq_apply] at h
  simp only [normSq_apply, add_re, add_im, one_re, one_im, mul_re, mul_im, conj_re, conj_im]
  nlinarith

private noncomputable def poissonPhase (a : ℂ) (θ : ℝ) : ℝ :=
  θ - 2 * (log (1 - starRingEnd ℂ a * exp ((θ : ℂ) * I))).im

private lemma one_sub_conj_mul_exp_mem_slitPlane {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    1 - starRingEnd ℂ a * exp ((θ : ℂ) * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have hle : (starRingEnd ℂ a * exp ((θ : ℂ) * I)).re ≤
      ‖starRingEnd ℂ a * exp ((θ : ℂ) * I)‖ := re_le_norm _
  rw [norm_mul, RCLike.norm_conj, norm_exp_ofReal_mul_I, mul_one] at hle
  simp only [sub_re, one_re]
  linarith

private lemma norm_one_sub_conj_mul_exp (a : ℂ) (θ : ℝ) :
    ‖1 - starRingEnd ℂ a * exp ((θ : ℂ) * I)‖ = ‖exp ((θ : ℂ) * I) - a‖ := by
  set ζ₀ : ℂ := exp ((θ : ℂ) * I)
  have hζ_norm : ‖ζ₀‖ = 1 := norm_exp_ofReal_mul_I θ
  have hζ_mul : ζ₀ * starRingEnd ℂ ζ₀ = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hζ_norm, one_pow, ofReal_one]
  calc
    ‖1 - starRingEnd ℂ a * ζ₀‖ = ‖starRingEnd ℂ (1 - starRingEnd ℂ a * ζ₀)‖ :=
      (RCLike.norm_conj _).symm
    _ = ‖ζ₀‖ * ‖starRingEnd ℂ (1 - starRingEnd ℂ a * ζ₀)‖ := by rw [hζ_norm, one_mul]
    _ = ‖ζ₀ * starRingEnd ℂ (1 - starRingEnd ℂ a * ζ₀)‖ := (norm_mul _ _).symm
    _ = ‖ζ₀ - a‖ := by
      congr 1
      simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc
        ζ₀ * (1 - a * starRingEnd ℂ ζ₀) = ζ₀ - a * (ζ₀ * starRingEnd ℂ ζ₀) := by ring
        _ = ζ₀ - a := by rw [hζ_mul, mul_one]

private lemma hasDerivAt_poissonPhase {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    HasDerivAt (poissonPhase a) ((1 - ‖a‖ ^ 2) / ‖exp ((θ : ℂ) * I) - a‖ ^ 2) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * I) I θ := by
    simpa using ofRealCLM.hasDerivAt.mul_const I
  have hexp : HasDerivAt (fun t : ℝ ↦ exp ((t : ℂ) * I)) (exp ((θ : ℂ) * I) * I) θ :=
    hlin.cexp
  have hu : HasDerivAt (fun t : ℝ ↦ 1 - starRingEnd ℂ a * exp ((t : ℂ) * I))
      (-(starRingEnd ℂ a * (exp ((θ : ℂ) * I) * I))) θ := by
    simpa using (hexp.const_mul (starRingEnd ℂ a)).const_sub (1 : ℂ)
  have hslit := one_sub_conj_mul_exp_mem_slitPlane ha θ
  have hlog := hu.clog_real hslit
  have him : HasDerivAt
      (fun t : ℝ ↦ (log (1 - starRingEnd ℂ a * exp ((t : ℂ) * I))).im)
      ((-(starRingEnd ℂ a * (exp ((θ : ℂ) * I) * I)) /
        (1 - starRingEnd ℂ a * exp ((θ : ℂ) * I))).im) θ :=
    imCLM.hasFDerivAt.comp_hasDerivAt θ hlog
  refine ((hasDerivAt_id θ).sub (him.const_mul 2)).congr_deriv ?_
  set ζ₀ : ℂ := exp ((θ : ℂ) * I)
  set z : ℂ := starRingEnd ℂ a * ζ₀
  have h1z : 1 - z ≠ 0 := slitPlane_ne_zero hslit
  have hz_norm : ‖z‖ = ‖a‖ := by
    rw [norm_mul, RCLike.norm_conj, norm_exp_ofReal_mul_I, mul_one]
  have him_eq : (-(starRingEnd ℂ a * (ζ₀ * I)) / (1 - z)).im = -(z / (1 - z)).re := by
    have hmul : -(starRingEnd ℂ a * (ζ₀ * I)) / (1 - z) = -(z / (1 - z)) * I := by
      dsimp only [z]; ring
    rw [hmul]
    simp
  have hre_add : 1 - 2 * -(z / (1 - z)).re = ((1 + z) / (1 - z)).re := by
    have hid : (1 : ℂ) + 2 * (z / (1 - z)) = (1 + z) / (1 - z) := by
      field_simp [h1z]; ring
    have hre := congrArg re hid
    simp only [add_re, one_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at hre
    linarith
  have hre_norm : ((1 + z) / (1 - z)).re = (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
    rw [div_re, normSq_eq_norm_sq, ← add_div, ← normSq_eq_norm_sq z, normSq_apply]
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im, zero_add, zero_sub]
    congr 1
    ring
  rw [him_eq, hre_add, hre_norm, hz_norm, norm_one_sub_conj_mul_exp]

private lemma discAut_circleMap_poissonPhase {a : ℂ} (ha : ‖a‖ < 1) (θ : ℝ) :
    discAut a (circleMap 0 1 (poissonPhase a θ)) = circleMap 0 1 θ := by
  set ζ₀ : ℂ := exp ((θ : ℂ) * I)
  set u : ℂ := 1 - starRingEnd ℂ a * ζ₀
  have hu_ne : u ≠ 0 := slitPlane_ne_zero (one_sub_conj_mul_exp_mem_slitPlane ha θ)
  have hL : starRingEnd ℂ (log u) - log u = -2 * ((log u).im : ℂ) * I := by
    apply Complex.ext <;> simp
    ring
  have hexp_phase : circleMap 0 1 (poissonPhase a θ) = (ζ₀ - a) / u := by
    have harg : (poissonPhase a θ : ℂ) * I = (θ : ℂ) * I + (starRingEnd ℂ (log u) - log u) := by
      rw [hL, poissonPhase]
      push_cast
      ring
    have hζ_mul : ζ₀ * starRingEnd ℂ ζ₀ = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
    have hnum : ζ₀ * starRingEnd ℂ u = ζ₀ - a := by
      dsimp only [u]
      simp only [map_sub, map_one, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      calc
        ζ₀ * (1 - a * starRingEnd ℂ ζ₀) = ζ₀ - a * (ζ₀ * starRingEnd ℂ ζ₀) := by ring
        _ = ζ₀ - a := by rw [hζ_mul, mul_one]
    simp only [circleMap, zero_add, ofReal_one, one_mul]
    rw [harg, exp_add, exp_sub, exp_conj, exp_log hu_ne, ← mul_div_assoc, hnum]
  have hnorm_a : 1 - starRingEnd ℂ a * a ≠ 0 := by
    have hcast : (1 : ℂ) - (‖a‖ : ℂ) ^ 2 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [conj_mul', hcast]
    exact ofReal_ne_zero.mpr (by nlinarith [norm_nonneg a])
  rw [hexp_phase]
  have hgoal : (a + (ζ₀ - a) / u) / (1 + starRingEnd ℂ a * ((ζ₀ - a) / u)) = ζ₀ := by
    have hnum₂ : a + (ζ₀ - a) / u = (ζ₀ * (1 - starRingEnd ℂ a * a)) / u := by
      rw [add_div' _ _ _ hu_ne]
      congr 1
      dsimp only [u]
      ring
    have hden₂ : 1 + starRingEnd ℂ a * ((ζ₀ - a) / u) = (1 - starRingEnd ℂ a * a) / u := by
      rw [mul_div_assoc', one_add_div hu_ne]
      congr 1
      dsimp only [u]
      ring
    rw [hnum₂, hden₂, div_div_div_cancel_right₀ hu_ne, div_eq_iff hnorm_a]
  simpa [discAut, circleMap, ζ₀] using hgoal

private lemma poissonPhase_add_two_pi (a : ℂ) (θ : ℝ) :
    poissonPhase a (θ + 2 * Real.pi) = poissonPhase a θ + 2 * Real.pi := by
  have hexp : exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = exp ((θ : ℂ) * I) := by
    have hper := periodic_circleMap 0 1 θ
    simpa [circleMap] using hper
  simp only [poissonPhase, hexp]
  ring

/-- Normalization of the Poisson kernel on `Metric.sphere (0 : ℂ) r`: for every $r > 0$ and
$w \in D(0, r)$, the normalized angular integral of $(r^2 - \|w\|^2) / \|r e^{i\theta} - w\|^2$
over $[0, 2\pi]$ equals $1$. -/
theorem poisson_circleIntegral_eq_one {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : w ∈ ball (0 : ℂ) r) :
    (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (r ^ 2 - ‖w‖ ^ 2) / ‖circleMap 0 r θ - w‖ ^ 2 = 1 := by
  have hw' : w ∈ ball (0 : ℂ) |r| := by rwa [abs_of_pos hr]
  have havg := TauCeti.circleAverage_poissonKernel hw'
  rw [Real.circleAverage_def, smul_eq_mul] at havg
  rw [← havg]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [poissonKernel_def, norm_circleMap_zero, abs_of_pos hr]

/-- Poisson subharmonic $L^p$ estimate on subdiscs of the open unit disc: for every
$0 < p < \infty$, $0 < r < 1$, $w \in D(0, r)$, and holomorphic $f$ on `Metric.ball (0 : ℂ) 1`,
`‖f w‖ ^ p` is bounded above by the Poisson integral of `θ ↦ ‖f (circleMap 0 r θ)‖ ^ p` on
$[0, 2\pi]$. -/
theorem norm_rpow_le_poisson_circleIntegral {f : ℂ → ℂ} {w : ℂ} {r p : ℝ}
    (hp : 0 < p) (hr0 : 0 < r) (hr1 : r < 1) (hw : w ∈ ball (0 : ℂ) r)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ‖f w‖ ^ p ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ((r ^ 2 - ‖w‖ ^ 2) / ‖circleMap 0 r θ - w‖ ^ 2) * ‖f (circleMap 0 r θ)‖ ^ p := by
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  set a : ℂ := w / (r : ℂ)
  have ha : ‖a‖ < 1 := by
    rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_lt_one hr0]
    exact mem_ball_zero_iff.mp hw
  let U₀ : Set ℂ := {ζ : ℂ | 1 + starRingEnd ℂ a * ζ ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_ne_fun (by fun_prop) continuous_const
  let g : ℂ → ℂ := fun ζ ↦ (r : ℂ) * discAut a ζ
  have hg_diff : DifferentiableOn ℂ g U₀ := by
    refine (differentiableOn_const (r : ℂ)).mul ?_
    exact ((differentiableOn_const a).add differentiableOn_id).div
      ((differentiableOn_const (1 : ℂ)).add
        ((differentiableOn_const (starRingEnd ℂ a)).mul differentiableOn_id))
      fun _ hζ ↦ hζ
  let U : Set ℂ := U₀ ∩ g ⁻¹' ball (0 : ℂ) 1
  have hU_open : IsOpen U := hg_diff.continuousOn.isOpen_inter_preimage hU₀_open isOpen_ball
  have hcb_sub : closedBall (0 : ℂ) 1 ⊆ U := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ ≤ 1 := mem_closedBall_zero_iff.mp hζ
    refine ⟨one_add_conj_mul_ne_zero ha hζ1, ?_⟩
    rw [mem_preimage, mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg hr0.le]
    calc
      r * ‖discAut a ζ‖ ≤ r * 1 := mul_le_mul_of_nonneg_left (norm_discAut_le_one ha hζ1) hr0.le
      _ = r := mul_one r
      _ < 1 := hr1
  have hh_diff : DifferentiableOn ℂ (fun ζ ↦ f (g ζ)) U :=
    hf.comp (hg_diff.mono inter_subset_left) inter_subset_right
  have hg0 : g 0 = w := by
    simp [g, discAut, a, mul_div_cancel₀ _ hr_ne]
  have hcirc := hh_diff.norm_rpow_le_circleAverage hU_open hcb_sub hp zero_lt_one
  rw [hg0, Real.circleAverage_def, smul_eq_mul] at hcirc
  let G : ℝ → ℝ := fun φ ↦ ‖f (g (circleMap 0 1 φ))‖ ^ p
  have hG_cont : Continuous G := by
    have hg_circ_cont : Continuous (fun φ : ℝ ↦ g (circleMap 0 1 φ)) :=
      hg_diff.continuousOn.comp_continuous (continuous_circleMap 0 1) fun φ ↦
        (hcb_sub (circleMap_mem_closedBall 0 zero_le_one φ)).1
    exact (hf.continuousOn.comp_continuous hg_circ_cont fun φ ↦
      (hcb_sub (circleMap_mem_closedBall 0 zero_le_one φ)).2).norm.rpow_const
      fun _ ↦ Or.inr hp.le
  have hG_per : Function.Periodic G (2 * Real.pi) :=
    fun φ ↦ congrArg (fun z ↦ ‖f (g z)‖ ^ p) (periodic_circleMap 0 1 φ)
  let Φ' : ℝ → ℝ := fun θ ↦ (1 - ‖a‖ ^ 2) / ‖exp ((θ : ℂ) * I) - a‖ ^ 2
  have hΦ'_cont : Continuous Φ' := by
    refine continuous_const.div ?_ fun θ ↦ ?_
    · fun_prop
    · apply pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
      have h1 := congrArg (‖·‖) heq
      rw [norm_exp_ofReal_mul_I] at h1
      linarith
  have hsubst := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun θ _ ↦ hasDerivAt_poissonPhase ha θ) hΦ'_cont.continuousOn hG_cont
  have hper_shift : ∫ φ in poissonPhase a 0..poissonPhase a (2 * Real.pi), G φ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ := by
    rw [show 2 * Real.pi = 0 + 2 * Real.pi by ring, poissonPhase_add_two_pi, zero_add]
    simpa [zero_add] using hG_per.intervalIntegral_add_eq (poissonPhase a 0) 0
  have hint_eq : ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((r ^ 2 - ‖w‖ ^ 2) / ‖circleMap 0 r θ - w‖ ^ 2) * ‖f (circleMap 0 r θ)‖ ^ p := by
    rw [← hper_shift, ← hsubst]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [Function.comp_apply, G, g, Φ']
    rw [discAut_circleMap_poissonPhase ha θ]
    have hrmap : (r : ℂ) * circleMap 0 1 θ = circleMap 0 r θ := by
      simp [circleMap]
    have hker : (1 - ‖a‖ ^ 2) / ‖exp ((θ : ℂ) * I) - a‖ ^ 2 =
        (r ^ 2 - ‖w‖ ^ 2) / ‖circleMap 0 r θ - w‖ ^ 2 := by
      have ha_sq : 1 - ‖a‖ ^ 2 = (r ^ 2 - ‖w‖ ^ 2) / r ^ 2 := by
        dsimp only [a]
        rw [norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_pow]
        field_simp [hr0.ne']
      have hden_sq : ‖exp ((θ : ℂ) * I) - a‖ ^ 2 = ‖circleMap 0 r θ - w‖ ^ 2 / r ^ 2 := by
        have hdiff : exp ((θ : ℂ) * I) - a = (circleMap 0 r θ - w) / (r : ℂ) := by
          dsimp only [a]
          simp only [circleMap, zero_add]
          field_simp [hr_ne]
        rw [hdiff, norm_div, norm_real, Real.norm_of_nonneg hr0.le, div_pow]
      rw [ha_sq, hden_sq, div_div_div_cancel_right₀ (pow_ne_zero 2 hr0.ne')]
    rw [hrmap, hker, mul_comm]
  exact hcirc.trans_eq (congrArg ((2 * Real.pi)⁻¹ * ·) hint_eq)

/-- Monotonicity of radial $L^p$ circle means on $[0, 1)$ for the full exponent range
$0 < p < \infty$: whenever $f$ is holomorphic on `Metric.ball (0 : ℂ) 1` and
$0 \le r_1 \le r_2 < 1$, `Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂`. -/
theorem circleAverage_norm_rpow_mono {f : ℂ → ℂ} {p r₁ r₂ : ℝ}
    (hp : 0 < p) (hr₁ : 0 ≤ r₁) (hr₁₂ : r₁ ≤ r₂) (hr₂ : r₂ < 1)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₁ ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ p) 0 r₂ := by
  rcases hr₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hr₂_pos : 0 < r₂ := lt_of_le_of_lt hr₁ hlt
  let g : ℂ → ℝ := fun z ↦ ‖f z‖ ^ p
  have hg_cont₂ : ContinuousOn g (sphere (0 : ℂ) |r₂|) := by
    have hsub₂ : sphere (0 : ℂ) |r₂| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_pos hr₂_pos]
      exact sphere_subset_closedBall.trans (closedBall_subset_ball hr₂)
    exact (hf.continuousOn.mono hsub₂).norm.rpow_const fun _ _ ↦ Or.inr hp.le
  have hg_ci₂ : CircleIntegrable g 0 r₂ := hg_cont₂.circleIntegrable'
  let u : ℂ → ℝ := TauCeti.planarPoissonIntegral g 0 r₂
  have hpoint : ∀ w ∈ sphere (0 : ℂ) |r₁|, g w ≤ u w := by
    intro w hw
    have hwn : ‖w‖ = r₁ := by simpa [mem_sphere_zero_iff_norm, abs_of_nonneg hr₁] using hw
    have hw_ball : w ∈ ball (0 : ℂ) r₂ := by rw [mem_ball_zero_iff, hwn]; exact hlt
    refine (norm_rpow_le_poisson_circleIntegral hp hr₂_pos hr₂ hw_ball hf).trans_eq ?_
    dsimp only [u, g]
    rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp [poissonKernel_def, norm_circleMap_zero, abs_of_pos hr₂_pos]
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (closedBall (0 : ℂ) |r₁|) := by
    have hsub : closedBall (0 : ℂ) |r₁| ⊆ (sphere (0 : ℂ) |r₂|)ᶜ := fun z hz hzs ↦ by
      rw [mem_closedBall_zero_iff, abs_of_nonneg hr₁] at hz
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr₂_pos] at hzs
      linarith
    exact (TauCeti.harmonicOnNhd_planarPoissonIntegral hg_ci₂).mono hsub
  have hu_avg : Real.circleAverage u 0 r₁ = u 0 := hu_harm.circleAverage_eq
  have hu0 : u 0 = Real.circleAverage g 0 r₂ := by
    dsimp only [u]
    rw [TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hzn : ‖z‖ = r₂ := by simpa [mem_sphere_zero_iff_norm, abs_of_pos hr₂_pos] using hz
    simp [poissonKernel_def, hzn, hr₂_pos.ne']
  have hg_ci₁ : CircleIntegrable g 0 r₁ := by
    have hsub₁ : sphere (0 : ℂ) |r₁| ⊆ ball (0 : ℂ) 1 := by
      rw [abs_of_nonneg hr₁]
      exact sphere_subset_closedBall.trans (closedBall_subset_ball (hlt.trans hr₂))
    exact ((hf.continuousOn.mono hsub₁).norm.rpow_const fun _ _ ↦ Or.inr hp.le).circleIntegrable'
  have hu_ci₁ : CircleIntegrable u 0 r₁ :=
    (hu_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  exact (Real.circleAverage_mono hg_ci₁ hu_ci₁ hpoint).trans_eq (hu_avg.trans hu0)

end PoissonAndMonotonicity

/-! ### Section 4: Non-Convexity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- In the sub-Banach exponent regime $p = 1 / 2 \in (0, 1)$, the function $z \mapsto \|z\|^{1/2}$
fails to be convex on $\mathbb{C}$. -/
theorem not_convexOn_norm_rpow_half :
    ¬ ConvexOn ℝ univ (fun z : ℂ ↦ ‖z‖ ^ (1 / 2 : ℝ)) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℂ)) (mem_univ (1 : ℂ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, norm_zero, norm_one, Real.one_rpow, mul_one,
    Complex.real_smul, ofReal_div, ofReal_one, ofReal_ofNat, mul_zero, zero_add] at hmid
  rw [Real.zero_rpow (by norm_num), mul_zero, zero_add,
    show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hmid
  have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hmid 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at hsq
  norm_num at hsq

/-- Strict subharmonic $L^p$ circle mean witness in the non-convex exponent regime $p = 1 / 2$:
for the non-constant entire function $f(z) = 1 + z / 2$, the circle mean of $\|f\|^{1/2}$ on
`Metric.sphere (0 : ℂ) (1 / 2)` strictly exceeds $\|f(0)\|^{1/2} = 1$. -/
theorem one_lt_circleAverage_norm_one_add_half_rpow_half :
    1 < Real.circleAverage (fun z : ℂ ↦ ‖1 + z / 2‖ ^ (1 / 2 : ℝ)) 0 (1 / 2) := by
  let f : ℂ → ℂ := fun z ↦ 1 + z / 2
  have hf_diff : Differentiable ℂ f := by fun_prop
  have hf_ana : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) |(1 / 2 : ℝ)|) :=
    (hf_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hne_zero : ∀ z ∈ closedBall (0 : ℂ) |(1 / 2 : ℝ)|, f z ≠ 0 := by
    intro z hz h0
    have hzn : ‖z‖ ≤ 1 / 2 := by simpa [mem_closedBall_zero_iff] using hz
    have hhalf : z / 2 = -1 := eq_neg_of_add_eq_zero_right h0
    have hn := congrArg (‖·‖) hhalf
    rw [norm_div, norm_ofNat, norm_neg, norm_one] at hn
    linarith
  have hlog_avg : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 (1 / 2) = 0 := by
    rw [AnalyticOnNhd.circleAverage_log_norm_of_ne_zero hf_ana hne_zero]
    simp [f]
  let φ : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * Real.log ‖f (circleMap 0 (1 / 2) θ)‖
  have hφ_cont : Continuous φ := by
    refine continuous_const.mul (Continuous.log ?_ fun θ ↦ norm_ne_zero_iff.mpr
      (hne_zero _ (by simp)))
    exact (hf_diff.continuous.comp (continuous_circleMap 0 (1 / 2))).norm
  have hφ_avg : (⨍ θ in (0 : ℝ)..(2 * Real.pi), φ θ) = 0 := by
    change (⨍ θ in (0 : ℝ)..(2 * Real.pi),
      (1 / 2 : ℝ) * Real.log ‖f (circleMap 0 (1 / 2) θ)‖) = 0
    rw [← Real.circleAverage_eq_intervalAverage (f := fun z ↦ (1 / 2 : ℝ) * Real.log ‖f z‖)]
    have hsmul := Real.circleAverage_fun_smul (a := (1 / 2 : ℝ))
      (f := fun z ↦ Real.log ‖f z‖) (c := 0) (R := 1 / 2)
    simp only [smul_eq_mul] at hsmul
    rw [hsmul, hlog_avg, mul_zero]
  let μ : Measure ℝ := volume.restrict (Ι (0 : ℝ) (2 * Real.pi))
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, uIoc_of_le Real.two_pi_pos.le, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hφ_int : Integrable φ μ :=
    (hφ_cont.continuousOn.integrableOn_compact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hexp_int : Integrable (Real.exp ∘ φ) μ :=
    ((Real.continuous_exp.comp hφ_cont).continuousOn.integrableOn_compact
      isCompact_uIcc).mono_set uIoc_subset_uIcc
  rcases strictConvexOn_exp.ae_eq_const_or_map_average_lt Real.continuous_exp.continuousOn
      isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _) hφ_int hexp_int with hae | hlt
  · exfalso
    rw [hφ_avg] at hae
    have hae_ioo : φ =ᵐ[volume.restrict (Ioo (0 : ℝ) (2 * Real.pi))] Function.const ℝ 0 := by
      have hsub : Ioo (0 : ℝ) (2 * Real.pi) ⊆ Ι (0 : ℝ) (2 * Real.pi) := by
        rw [uIoc_of_le Real.two_pi_pos.le]
        exact Ioo_subset_Ioc_self
      exact ae_restrict_of_ae_restrict_of_subset hsub hae
    have heq_on := Measure.eqOn_open_of_ae_eq hae_ioo isOpen_Ioo
      hφ_cont.continuousOn continuousOn_const
    have hpi_mem : Real.pi ∈ Ioo (0 : ℝ) (2 * Real.pi) :=
      ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
    have hφ_pi : φ Real.pi = 0 := heq_on hpi_mem
    have hval : f (circleMap 0 (1 / 2) Real.pi) = (3 / 4 : ℂ) := by
      simp only [f, circleMap, zero_add, exp_pi_mul_I]
      push_cast
      ring
    have hneg : φ Real.pi < 0 := by
      dsimp only [φ]
      rw [hval, show ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) by norm_num]
      exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))
    linarith
  · rw [hφ_avg, Real.exp_zero] at hlt
    refine hlt.trans_eq ?_
    change (⨍ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (φ θ)) =
      Real.circleAverage (fun z : ℂ ↦ ‖f z‖ ^ (1 / 2 : ℝ)) 0 (1 / 2)
    rw [Real.circleAverage_eq_intervalAverage]
    congr 1
    ext θ
    dsimp only [φ]
    have hpos : 0 < ‖f (circleMap 0 (1 / 2) θ)‖ :=
      norm_pos_iff.mpr (hne_zero _ (by simp))
    rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Hypothesis-sharpness counterexample: without complex differentiability, the smooth real-valued
function $g(z) = 1 - \|z\|^2$ violates the circle mean value inequality on `Metric.sphere 0 (1/2)`
at $p = 1$. -/
theorem circleAverage_norm_one_sub_norm_sq_lt :
    Real.circleAverage (fun z : ℂ ↦ ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ (1 : ℝ)) 0 (1 / 2) <
      ‖(((1 - ‖(0 : ℂ)‖ ^ 2 : ℝ) : ℂ))‖ ^ (1 : ℝ) := by
  have hlhs : Real.circleAverage (fun z : ℂ ↦ ‖((1 - ‖z‖ ^ 2 : ℝ) : ℂ)‖ ^ (1 : ℝ)) 0 (1 / 2) =
      3 / 4 := by
    refine Real.circleAverage_const_on_circle fun z hz ↦ ?_
    have hzn : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
    rw [hzn, Real.rpow_one, norm_real]
    norm_num
  rw [hlhs, norm_zero, Real.rpow_one, norm_real]
  norm_num

end Witnesses

end Complex
