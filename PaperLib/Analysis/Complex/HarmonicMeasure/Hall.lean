/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HarmonicMeasure.BasicExt
public import TauCeti.Analysis.PDE.GreenFunction.Planar

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Converse

/-!
# Green Potentials, Hall's Harmonic Measure Lower Bound, and Witnesses

This module establishes the Green potential comparison principle on slit unit discs, an explicit
Borel measurable right-inverse selector on compact intervals, Hall's continuum lower bound for
Perron harmonic measure on slit unit discs
`Complex.perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath` (via radial and angularly weighted
Green potentials), and concrete boundary/slit witnesses in Lean with standard axioms.

## Main declarations

* `Complex.greenPotential`, `Complex.le_perronHarmonicMeasure_of_greenPotential`: Green comparison.
* `Complex.compactIntervalRightInv`, `Complex.measurable_compactIntervalRightInv`: right inverse.
* `Complex.hallHarmonicMeasureConst`,
  `Complex.perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath`: Hall's continuum lower bound.
* `Complex.perronHarmonicMeasure_slit_disc_pos_and_lt_one`,
  `Complex.exists_hallHarmonicMeasure_witness`: boundary and slit-disc witnesses.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate ENNReal

namespace Complex

/-! ### 1. Green Potentials and Perron Harmonic Measure Comparison -/

section GreenPotential

/-- Green potential of a weight `φ : ℝ → ℝ` along a curve `p : ℝ → ℂ` over `[a, b]`:
`w ↦ ∫ t in a..b, φ t * TauCeti.planarGreenKernel (p t) w`. -/
noncomputable def greenPotential (p : ℝ → ℂ) (φ : ℝ → ℝ) (a b : ℝ) (w : ℂ) : ℝ :=
  ∫ t in a..b, φ t * TauCeti.planarGreenKernel (p t) w

/-- Definitional formula for `Complex.greenPotential`. -/
theorem greenPotential_def (p : ℝ → ℂ) (φ : ℝ → ℝ) (a b : ℝ) (w : ℂ) :
    greenPotential p φ a b w = ∫ t in a..b, φ t * TauCeti.planarGreenKernel (p t) w := (rfl)

/-- `Complex.greenPotential` with zero weight vanishes identically. -/
@[simp]
theorem greenPotential_zero_weight (p : ℝ → ℂ) (a b : ℝ) (w : ℂ) :
    greenPotential p (fun _ ↦ 0) a b w = 0 := by simp [greenPotential_def]

/-- `Complex.greenPotential` over a degenerate interval `[a, a]` vanishes. -/
@[simp]
theorem greenPotential_same (p : ℝ → ℂ) (φ : ℝ → ℝ) (a : ℝ) (w : ℂ) :
    greenPotential p φ a a w = 0 := by simp [greenPotential_def]

/-- Nonnegativity of `Complex.greenPotential` for nonnegative weights on sub-unit curves. -/
theorem greenPotential_nonneg {p : ℝ → ℂ} {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Set.Icc a b, 0 ≤ φ t) (hp : ∀ t ∈ Set.Icc a b, ‖p t‖ < 1)
    {w : ℂ} (hw : ‖w‖ < 1) (hne : ∀ t ∈ Set.Icc a b, w ≠ p t) :
    0 ≤ greenPotential p φ a b w := by
  rw [greenPotential_def]
  exact intervalIntegral.integral_nonneg hab fun t ht ↦
    mul_nonneg (hφ t ht) (TauCeti.planarGreenKernel_pos (hp t ht) hw (hne t ht)).le

private lemma measurable_planarGreenKernel :
    Measurable (Function.uncurry TauCeti.planarGreenKernel) := by
  simp only [Function.uncurry_def, TauCeti.planarGreenKernel_def,
    TauCeti.planarNewtonianKernel_def]
  fun_prop

private lemma planarGreenKernel_abs_le_of_bounds {a w : ℂ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    (h1 : r₁ ≤ ‖w - a‖) (h2 : ‖w - a‖ ≤ 3)
    (h3 : r₁ ≤ ‖1 - starRingEnd ℂ a * w‖) (h4 : ‖1 - starRingEnd ℂ a * w‖ ≤ 3) :
    |TauCeti.planarGreenKernel a w| ≤ (2 * Real.pi)⁻¹ * (Real.log 3 - Real.log r₁) := by
  rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
    TauCeti.planarNewtonianKernel_def]
  have hrew : -(2 * Real.pi)⁻¹ * Real.log ‖w - a‖ -
      -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ a * w‖ =
      (2 * Real.pi)⁻¹ * (Real.log ‖1 - starRingEnd ℂ a * w‖ - Real.log ‖w - a‖) := by ring
  rw [hrew, abs_mul, abs_of_pos (inv_pos.2 Real.two_pi_pos)]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (inv_nonneg.2 Real.two_pi_pos.le)
  · linarith [Real.log_le_log hr₁ h3, Real.log_le_log (hr₁.trans_le h1) h2]
  · linarith [Real.log_le_log hr₁ h1, Real.log_le_log (hr₁.trans_le h3) h4]

private lemma greenPotential_local_bounds {p : ℝ → ℂ} {a b : ℝ} {Γ : Set ℂ}
    (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_closed : IsClosed Γ)
    (hp_mem : ∀ t ∈ Set.Icc a b, p t ∈ Γ) {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1 \ Γ) :
    ∃ r₁ > 0, closedBall w₀ r₁ ⊆ Metric.ball (0 : ℂ) 1 \ Γ ∧
      ∀ w ∈ closedBall w₀ r₁, ∀ t ∈ Set.Icc a b,
        r₁ ≤ ‖w - p t‖ ∧ ‖w - p t‖ ≤ 3 ∧
        r₁ ≤ ‖1 - starRingEnd ℂ (p t) * w‖ ∧ ‖1 - starRingEnd ℂ (p t) * w‖ ≤ 3 := by
  obtain ⟨r₀, hr₀, hcb₀⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_ball.sdiff hΓ_closed).mem_nhds hw₀)
  set r₁ : ℝ := r₀ / 2 with hr₁_eq
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hw₀_r₀ : ‖w₀‖ + r₀ ≤ 1 := by
    by_cases h0w : w₀ = 0
    · subst h0w
      have hb := mem_ball_zero_iff.1 (hcb₀ (mem_closedBall_zero_iff.2
        (by rw [Complex.norm_of_nonneg hr₀.le]))).1
      rw [Complex.norm_of_nonneg hr₀.le] at hb; simp [hb.le]
    · let w₁ : ℂ := ((1 + r₀ / ‖w₀‖ : ℝ) : ℂ) * w₀
      have hn0 : ‖w₀‖ ≠ 0 := norm_ne_zero_iff.2 h0w
      have hsub : w₁ - w₀ = ((r₀ / ‖w₀‖ : ℝ) : ℂ) * w₀ := by
        simp only [w₁, Complex.ofReal_add, Complex.ofReal_one, add_mul, one_mul,
          add_sub_cancel_left]
      have hw₁_cb : w₁ ∈ closedBall w₀ r₀ := by
        rw [mem_closedBall, dist_eq_norm, hsub, norm_mul,
          Complex.norm_of_nonneg (div_nonneg hr₀.le (norm_nonneg _)), div_mul_cancel₀ _ hn0]
      have hw₁_norm : ‖w₁‖ = ‖w₀‖ + r₀ := by
        rw [norm_mul, Complex.norm_of_nonneg (by positivity), add_mul, one_mul,
          div_mul_cancel₀ _ hn0]
      exact hw₁_norm ▸ (mem_ball_zero_iff.1 (hcb₀ hw₁_cb).1).le
  refine ⟨r₁, hr₁, (closedBall_subset_closedBall (half_lt_self hr₀).le).trans hcb₀,
    fun w hw t ht ↦ ?_⟩
  have hw_norm : ‖w‖ ≤ 1 - r₁ := by
    have h1 := norm_sub_norm_le w w₀; rw [← dist_eq_norm] at h1
    have h2 := mem_closedBall.1 hw; linarith [hr₁_eq]
  have hw_le1 : ‖w‖ ≤ 1 := by linarith
  have hpt_lt : ‖p t‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub (hp_mem t ht))
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hlt
    have htri := dist_triangle (p t) w w₀; rw [dist_comm (p t) w, dist_eq_norm w (p t)] at htri
    have h2 := mem_closedBall.1 hw
    exact (hcb₀ (mem_closedBall.2 (by linarith [hr₁_eq]))).2 (hp_mem t ht)
  · calc ‖w - p t‖ ≤ ‖w‖ + ‖p t‖ := norm_sub_le w (p t)
      _ ≤ 3 := by linarith
  · have h1 := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (p t) * w)
    rw [norm_one, norm_mul, norm_conj] at h1
    have hmul := mul_le_mul hpt_lt.le hw_norm (norm_nonneg _) zero_le_one; linarith
  · have hmul := mul_le_mul hpt_lt.le hw_le1 (norm_nonneg _) zero_le_one
    exact (norm_sub_le _ _).trans (by simp; linarith)

private lemma greenPotential_intervalIntegrable {p : ℝ → ℂ} {φ : ℝ → ℝ} {a b Mφ : ℝ}
    (hab : a ≤ b) {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_closed : IsClosed Γ)
    (hp_mem : ∀ t ∈ Set.Icc a b, p t ∈ Γ) (hp_meas : Measurable p) (hφ_meas : Measurable φ)
    (hMφ : 0 < Mφ) (hφ_bounds : ∀ t ∈ Set.Icc a b, 0 ≤ φ t ∧ φ t ≤ Mφ)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1 \ Γ) :
    IntervalIntegrable (fun t ↦ φ t * TauCeti.planarGreenKernel (p t) w) volume a b := by
  obtain ⟨r₁, hr₁, _, hlocal⟩ := greenPotential_local_bounds hΓ_sub hΓ_closed hp_mem hw
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((hφ_meas.mul (measurable_planarGreenKernel.comp
      (hp_meas.prodMk measurable_const))).aestronglyMeasurable.restrict)
    (Mφ * ((2 * Real.pi)⁻¹ * (Real.log 3 - Real.log r₁))) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  refine ae_of_all _ fun t ht ↦ ?_
  have hb := hlocal w (mem_closedBall_self hr₁.le) t (Ioc_subset_Icc_self ht)
  have hφt := hφ_bounds t (Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφt.1]
  exact mul_le_mul hφt.2 (planarGreenKernel_abs_le_of_bounds hr₁ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
    (abs_nonneg _) hMφ.le

/-- Lower bound on `Complex.perronHarmonicMeasure` at `0` from an everywhere-bounded Green potential
of a nonnegative weight along a measurable curve in `Γ`. -/
theorem le_perronHarmonicMeasure_of_greenPotential {p : ℝ → ℂ} {φ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_compact : IsCompact Γ)
    (hp_mem : ∀ t ∈ Set.Icc a b, p t ∈ Γ) (hp_meas : Measurable p) (hφ_meas : Measurable φ)
    {Mφ : ℝ} (hMφ : 0 < Mφ) (hφ_bounds : ∀ t ∈ Set.Icc a b, 0 ≤ φ t ∧ φ t ≤ Mφ)
    {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ Γ, greenPotential p φ a b w ≤ C)
    (h0 : (0 : ℂ) ∉ Γ) :
    C⁻¹ * greenPotential p φ a b 0 ≤
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 := by
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ Γ
  have hUo : IsOpen U := isOpen_ball.sdiff hΓ_compact.isClosed
  have hUb : Bornology.IsBounded U := isBounded_ball.subset Set.sdiff_subset
  obtain ⟨z_max, hz_max, hmax⟩ := hΓ_compact.exists_isMaxOn
    ⟨p a, hp_mem a (left_mem_Icc.2 hab)⟩ continuous_norm.continuousOn
  have hR₀ : ‖z_max‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub hz_max)
  have hu_cont : ContinuousOn (greenPotential p φ a b) U := fun w₀ hw₀ ↦ by
    obtain ⟨r₁, hr₁, _, hlocal⟩ := greenPotential_local_bounds hΓ_sub hΓ_compact.isClosed hp_mem hw₀
    let K₁ : ℝ := Mφ * ((2 * Real.pi)⁻¹ * (Real.log 3 - Real.log r₁))
    have hu_eq : (fun w ↦ greenPotential p φ a b w) =
        fun w ↦ ∫ t, φ t * TauCeti.planarGreenKernel (p t) w ∂(volume.restrict (Ioc a b)) :=
      funext fun w ↦ by rw [greenPotential_def, intervalIntegral.integral_of_le hab]
    have hcont_cb : ContinuousOn (greenPotential p φ a b) (closedBall w₀ r₁) := by
      rw [show ContinuousOn (greenPotential p φ a b) (closedBall w₀ r₁) ↔
          ContinuousOn (fun w ↦ greenPotential p φ a b w) (closedBall w₀ r₁) from Iff.rfl, hu_eq]
      refine continuousOn_of_dominated (bound := fun _ ↦ K₁) (fun w _ ↦
        (hφ_meas.mul (measurable_planarGreenKernel.comp
          (hp_meas.prodMk measurable_const))).aestronglyMeasurable)
        (fun w hw ↦ (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦ ?_))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht w hw ↦ ?_))
      · have hb := hlocal w hw t (Ioc_subset_Icc_self ht)
        have hφt := hφ_bounds t (Ioc_subset_Icc_self ht)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφt.1]
        exact mul_le_mul hφt.2
          (planarGreenKernel_abs_le_of_bounds hr₁ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
          (abs_nonneg _) hMφ.le
      · have hb := hlocal w hw t (Ioc_subset_Icc_self ht)
        exact (continuousAt_const.mul (TauCeti.differentiableAt_planarGreenKernel
          (fun heq ↦ by rw [heq, norm_zero] at hb; linarith)
          (fun heq ↦ by rw [heq, norm_zero] at hb; linarith)).continuousAt).continuousWithinAt
    exact ((hcont_cb w₀ (mem_closedBall_self hr₁.le)).continuousAt
      (closedBall_mem_nhds w₀ hr₁)).continuousWithinAt
  have hu_harm : InnerProductSpace.HarmonicOnNhd (greenPotential p φ a b) U := by
    refine TauCeti.harmonicOnNhd_of_setAverage_ball_eq (μ := volume) hUo hu_cont fun w₀ hw₀ ↦ ?_
    obtain ⟨r₁, hr₁, hcbU, hlocal⟩ :=
      greenPotential_local_bounds hΓ_sub hΓ_compact.isClosed hp_mem hw₀
    refine (Filter.Eventually.frequently (Ioo_mem_nhdsGT hr₁)).mono fun r hr ↦ ?_
    let K₂ : ℝ := Mφ * ((2 * Real.pi)⁻¹ * (Real.log 3 - Real.log r₁))
    let F : ℝ → ℂ → ℝ := fun t w ↦ φ t * TauCeti.planarGreenKernel (p t) w
    have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
    have : IsFiniteMeasure (volume.restrict (ball w₀ r)) := ⟨by
      simp only [MeasurableSet.univ, Measure.restrict_apply, subset_univ, inf_of_le_right]
      exact measure_ball_lt_top⟩
    have hF_int : Integrable (Function.uncurry F)
        ((volume.restrict (Ioc a b)).prod (volume.restrict (ball w₀ r))) := by
      refine Integrable.of_bound ((hφ_meas.comp measurable_fst).mul
        (measurable_planarGreenKernel.comp ((hp_meas.comp measurable_fst).prodMk
          measurable_snd))).aestronglyMeasurable K₂ ?_
      rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_ball)]
      refine ae_of_all _ fun ⟨t, w⟩ ⟨ht, hw⟩ ↦ ?_
      have hb := hlocal w (ball_subset_closedBall (hw.trans hr.2)) t (Ioc_subset_Icc_self ht)
      have hφt := hφ_bounds t (Ioc_subset_Icc_self ht)
      dsimp [F]; rw [abs_mul, abs_of_nonneg hφt.1]
      exact mul_le_mul hφt.2 (planarGreenKernel_abs_le_of_bounds hr₁ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2)
        (abs_nonneg _) hMφ.le
    have hvol_pos : 0 < (volume (ball w₀ r)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume w₀ hr.1).ne' measure_ball_lt_top.ne
    have hswap : ∫ w in ball w₀ r, greenPotential p φ a b w =
        (volume (ball w₀ r)).toReal * greenPotential p φ a b w₀ := by
      simp only [greenPotential_def]
      rw [← MeasureTheory.intervalIntegral_integral_swap
        (by simpa [Set.uIoc_of_le hab] using hF_int)]
      have hinner : ∀ t ∈ Icc a b, (∫ w in ball w₀ r, F t w) =
          (volume (ball w₀ r)).toReal * F t w₀ := fun t ht' ↦ by
        have hh_t : InnerProductSpace.HarmonicOnNhd (TauCeti.planarGreenKernel (p t))
            (closedBall w₀ r) := fun w hw ↦ by
          have hw' := closedBall_subset_closedBall hr.2.le hw
          have hb := hlocal w hw' t ht'
          exact TauCeti.harmonicAt_planarGreenKernel (mem_ball_zero_iff.1 (hΓ_sub (hp_mem t ht')))
            (mem_ball_zero_iff.1 (hcbU hw').1)
            (sub_ne_zero.1 fun heq ↦ by rw [heq, norm_zero] at hb; linarith)
        have havg_t := hh_t.setAverage_ball_eq (μ := volume) hr.1
        rw [MeasureTheory.setAverage_eq, smul_eq_mul, MeasureTheory.measureReal_def] at havg_t
        have hint_t : ∫ w in ball w₀ r, TauCeti.planarGreenKernel (p t) w =
            (volume (ball w₀ r)).toReal * TauCeti.planarGreenKernel (p t) w₀ := by
          calc ∫ w in ball w₀ r, TauCeti.planarGreenKernel (p t) w
              = (volume (ball w₀ r)).toReal * ((volume (ball w₀ r)).toReal⁻¹ *
                  ∫ w in ball w₀ r, TauCeti.planarGreenKernel (p t) w) := by
                field_simp [hvol_pos.ne']
            _ = (volume (ball w₀ r)).toReal * TauCeti.planarGreenKernel (p t) w₀ := by rw [havg_t]
        simp only [F, integral_const_mul, hint_t]; ring
      rw [intervalIntegral.integral_congr (fun t ht ↦ hinner t (uIcc_of_le hab ▸ ht)),
        intervalIntegral.integral_const_mul]
    rw [MeasureTheory.setAverage_eq, smul_eq_mul, MeasureTheory.measureReal_def, hswap]
    field_simp [hvol_pos.ne']
  have hu_sphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1,
      Filter.Tendsto (greenPotential p φ a b) (𝓝[U] ζ) (𝓝 0) := fun ζ hζ ↦ by
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.1 hζ
    set r₁ : ℝ := (1 - ‖z_max‖) / 2 with hr₁_eq
    have hr₁ : 0 < r₁ := half_pos (sub_pos.2 hR₀)
    have hr₁_le : r₁ ≤ 1 := by linarith [norm_nonneg z_max, hr₁_eq]
    let K₃ : ℝ := Mφ * ((2 * Real.pi)⁻¹ * (Real.log 3 - Real.log r₁))
    have hlim0 : (0 : ℝ) = ∫ _ in a..b, (0 : ℝ) := by simp
    rw [show Filter.Tendsto (greenPotential p φ a b) (𝓝[U] ζ) (𝓝 0) ↔
        Filter.Tendsto (fun w ↦ ∫ t in a..b, φ t * TauCeti.planarGreenKernel (p t) w)
          (𝓝[U] ζ) (𝓝 0) from Iff.rfl, hlim0]
    have hball_nhds : ∀ᶠ w in 𝓝[U] ζ, w ∈ ball ζ r₁ :=
      nhdsWithin_le_nhds (ball_mem_nhds ζ hr₁)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ K₃)
      (Eventually.of_forall fun w ↦ (hφ_meas.mul (measurable_planarGreenKernel.comp
        (hp_meas.prodMk measurable_const))).aestronglyMeasurable)
      (hball_nhds.mono fun w hw ↦ ae_of_all _ fun t ht ↦ ?_)
      intervalIntegrable_const (ae_of_all _ fun t ht ↦ ?_)
    · have ht' := Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)
      have hφt := hφ_bounds t ht'; have hpt_le : ‖p t‖ ≤ ‖z_max‖ := hmax (hp_mem t ht')
      have hw_norm : ‖w‖ ≤ 1 + r₁ :=
        (show ‖w‖ = ‖ζ + (w - ζ)‖ by ring_nf) ▸ (norm_add_le _ _).trans
          (by rw [hζ_norm, ← dist_eq_norm]; exact add_le_add_right (mem_ball.1 hw).le 1)
      have hw_le2 : ‖w‖ ≤ 2 := by linarith
      have h1 : r₁ ≤ ‖w - p t‖ := by
        have hsub := norm_sub_norm_le w (p t); have hsub2 := norm_sub_norm_le ζ w
        rw [hζ_norm, ← dist_eq_norm, dist_comm] at hsub2; linarith [mem_ball.1 hw, hr₁_eq]
      have h2 : ‖w - p t‖ ≤ 3 := (norm_sub_le _ _).trans (by linarith)
      have h3 : r₁ ≤ ‖1 - starRingEnd ℂ (p t) * w‖ := by
        have hsub := norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (p t) * w)
        rw [norm_one, norm_mul, norm_conj] at hsub
        have hmul := mul_le_mul hpt_le hw_norm (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg z_max, hr₁_eq]
      have h4 : ‖1 - starRingEnd ℂ (p t) * w‖ ≤ 3 := by
        have hmul := mul_le_mul (hpt_le.trans hR₀.le) hw_le2 (norm_nonneg _) zero_le_one
        exact (norm_sub_le _ _).trans (by simp; linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφt.1]
      exact mul_le_mul hφt.2 (planarGreenKernel_abs_le_of_bounds hr₁ h1 h2 h3 h4)
        (abs_nonneg _) hMφ.le
    · have ht' := Ioc_subset_Icc_self (uIoc_of_le hab ▸ ht)
      have hcont_t : ContinuousAt (fun w ↦ φ t * TauCeti.planarGreenKernel (p t) w) ζ :=
        continuousAt_const.mul (TauCeti.differentiableAt_planarGreenKernel_boundary
          (mem_ball_zero_iff.1 (hΓ_sub (hp_mem t ht'))) hζ_norm).continuousAt
      have h0_t : φ t * TauCeti.planarGreenKernel (p t) ζ = 0 := by
        rw [TauCeti.planarGreenKernel_eq_zero_of_norm_eq_one hζ_norm, mul_zero]
      exact h0_t ▸ hcont_t.tendsto.mono_left nhdsWithin_le_nhds
  refine le_perronHarmonicMeasure_of_isPlanarSubharmonicOn hUb
    ((hu_harm.isPlanarSubharmonicOn hUo).const_mul_of_nonneg (inv_nonneg.2 hC_pos.le))
    (fun w hw ↦ (inv_mul_le_one₀ hC_pos).2 (hC w hw))
    (fun ζ hζ ↦ ?_) ⟨mem_ball_zero_iff.2 (by norm_num), h0⟩
  · have hneU : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
    rcases frontier_ball_sdiff_subset hΓ_compact.isClosed hζ with hζΓ | hζS
    · rw [Set.indicator_of_mem hζΓ]
      have hbu : (𝓝[U] ζ).IsBoundedUnder (· ≥ ·) (fun w ↦ C⁻¹ * greenPotential p φ a b w) :=
        ⟨0, eventually_nhdsWithin_of_forall fun w (hw : w ∈ U) ↦
          mul_nonneg (inv_nonneg.2 hC_pos.le) (greenPotential_nonneg hab
            (fun t ht ↦ (hφ_bounds t ht).1)
            (fun t ht ↦ mem_ball_zero_iff.1 (hΓ_sub (hp_mem t ht)))
            (mem_ball_zero_iff.1 hw.1) fun t ht heq ↦ hw.2 (heq ▸ hp_mem t ht))⟩
      exact Filter.limsup_le_of_le hbu.isCoboundedUnder_le
        (eventually_nhdsWithin_of_forall fun w hw ↦ (inv_mul_le_one₀ hC_pos).2 (hC w hw))
    · have hζΓ : ζ ∉ Γ := fun hmem ↦ by
        have h1 := mem_ball_zero_iff.1 (hΓ_sub hmem)
        have h2 := mem_sphere_zero_iff_norm.1 hζS; linarith
      rw [Set.indicator_of_notMem hζΓ]
      simpa using ((tendsto_const_nhds (x := C⁻¹)).mul (hu_sphere ζ hζS)).limsup_eq.le

end GreenPotential

/-! ### 2. Explicit Borel Right-Inverse Selector on Compact Intervals -/

section BorelRightInverse

/-- Canonical infimal right-inverse of a continuous function `f : ℝ → ℝ` on `[0, 1]`. -/
noncomputable def compactIntervalRightInv (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  sInf {t ∈ Set.Icc (0 : ℝ) 1 | f t = y}

/-- Definitional formula for `Complex.compactIntervalRightInv`. -/
theorem compactIntervalRightInv_def (f : ℝ → ℝ) (y : ℝ) :
    compactIntervalRightInv f y = sInf {t ∈ Set.Icc (0 : ℝ) 1 | f t = y} := (rfl)

/-- Right-inverse of a constant function on `[0, 1]` at its own value returns `0`. -/
@[simp]
theorem compactIntervalRightInv_const (c : ℝ) :
    compactIntervalRightInv (fun _ ↦ c) c = 0 := by
  rw [compactIntervalRightInv_def]
  have heq : {t ∈ Set.Icc (0 : ℝ) 1 | (fun _ : ℝ ↦ c) t = c} = Set.Icc (0 : ℝ) 1 := by ext; simp
  rw [heq]
  exact le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ (left_mem_Icc.2 zero_le_one))
    (le_csInf ⟨0, left_mem_Icc.2 zero_le_one⟩ fun _ h ↦ h.1)

private lemma compactIntervalRightInv_spec {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {y : ℝ} (hy : y ∈ f '' Set.Icc 0 1) :
    compactIntervalRightInv f y ∈ Set.Icc (0 : ℝ) 1 ∧ f (compactIntervalRightInv f y) = y := by
  obtain ⟨t₀, ht₀, rfl⟩ := hy
  exact (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
    ⟨t₀, ht₀, rfl⟩ ⟨0, fun _ h ↦ h.1.1⟩

/-- For `y ∈ f '' Icc 0 1`, `Complex.compactIntervalRightInv f y` lies in `Icc 0 1`. -/
theorem compactIntervalRightInv_mem {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {y : ℝ} (hy : y ∈ f '' Set.Icc 0 1) :
    compactIntervalRightInv f y ∈ Set.Icc (0 : ℝ) 1 :=
  (compactIntervalRightInv_spec hf hy).1

/-- For `y ∈ f '' Icc 0 1`, `f (Complex.compactIntervalRightInv f y) = y`. -/
theorem apply_compactIntervalRightInv {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {y : ℝ} (hy : y ∈ f '' Set.Icc 0 1) :
    f (compactIntervalRightInv f y) = y :=
  (compactIntervalRightInv_spec hf hy).2

/-- `Complex.compactIntervalRightInv f` is Borel measurable for any function `f` continuous on
`Set.Icc 0 1`. -/
theorem measurable_compactIntervalRightInv {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Measurable (compactIntervalRightInv f) := by
  refine measurable_of_Iic fun c ↦ ?_
  have empty_inv : ∀ y ∉ f '' Set.Icc 0 1, compactIntervalRightInv f y = 0 := fun y hy ↦ by
    have hS : {t ∈ Set.Icc (0 : ℝ) 1 | f t = y} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, hft⟩; exact hy ⟨t, ht, hft⟩
    rw [compactIntervalRightInv_def, hS, Real.sInf_empty]
  by_cases hc : c < 0
  · have hempty : compactIntervalRightInv f ⁻¹' Set.Iic c = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      by_cases hy : y ∈ f '' Set.Icc 0 1
      · exact hc.trans_le (compactIntervalRightInv_mem hf hy).1
      · simpa [empty_inv y hy] using hc
    exact hempty ▸ MeasurableSet.empty
  · push Not at hc
    have heq : compactIntervalRightInv f ⁻¹' Set.Iic c =
        (f '' Set.Icc 0 (min c 1)) ∪ (f '' Set.Icc 0 1)ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro hle
        by_cases hy : y ∈ f '' Set.Icc 0 1
        · left
          have hmem := compactIntervalRightInv_mem hf hy
          exact ⟨compactIntervalRightInv f y, ⟨hmem.1, le_min hle hmem.2⟩,
            apply_compactIntervalRightInv hf hy⟩
        · exact Or.inr hy
      · rintro (⟨t, ht, rfl⟩ | hy)
        · have hmem : t ∈ {s ∈ Set.Icc (0 : ℝ) 1 | f s = f t} :=
            ⟨⟨ht.1, ht.2.trans (min_le_right _ _)⟩, rfl⟩
          have hbdd : BddBelow {s ∈ Set.Icc (0 : ℝ) 1 | f s = f t} := ⟨0, fun _ h ↦ h.1.1⟩
          exact (csInf_le hbdd hmem).trans (ht.2.trans (min_le_left _ _))
        · simpa [empty_inv y hy] using hc
    rw [heq]
    have hK1 : IsClosed (f '' Set.Icc 0 (min c 1)) :=
      (isCompact_Icc.image_of_continuousOn
        (hf.mono (Set.Icc_subset_Icc_right (min_le_right c 1)))).isClosed
    have hK2 : IsClosed (f '' Set.Icc 0 1) := (isCompact_Icc.image_of_continuousOn hf).isClosed
    exact hK1.measurableSet.union hK2.measurableSet.compl

end BorelRightInverse

/-! ### 3. Hall's Continuum Harmonic Measure Lower Bound -/

section HallLowerBound

private noncomputable def hallRadialBound : ℝ := (2 * Real.pi)⁻¹ * (Real.log 2 + 3)

private noncomputable def hallAngularBound (d : ℝ) : ℝ :=
  let δ₀ : ℝ := min d 1 / 4
  let c₁ : ℝ := δ₀ ^ 2 / 72
  let K : ℝ := 8 / c₁
  max ((Real.pi * δ₀ ^ 2)⁻¹ * 3)
    ((4 * Real.pi)⁻¹ * ((8 * Real.pi / Real.sqrt c₁) + 2 * (2 * Real.log (1 + K) + 4 + 2 * K)))

/-- Explicit positive absolute constant appearing in Hall's continuum lower bound for curves of
Euclidean endpoint separation `d > 0` in the punctured unit disc. -/
noncomputable def hallHarmonicMeasureConst (d : ℝ) : ℝ :=
  let δ₀ : ℝ := min d 1 / 4
  min (hallRadialBound⁻¹ * ((2 * Real.pi)⁻¹ * (δ₀ ^ 2 / 2)))
    ((hallAngularBound d)⁻¹ * ((2 * Real.pi)⁻¹ * (3 * δ₀)))

/-- `Complex.hallHarmonicMeasureConst` vanishes at `0`. -/
@[simp]
theorem hallHarmonicMeasureConst_zero : hallHarmonicMeasureConst 0 = 0 := by
  simp [hallHarmonicMeasureConst]

/-- Positivity of `Complex.hallHarmonicMeasureConst d` whenever `0 < d`. -/
theorem hallHarmonicMeasureConst_pos {d : ℝ} (hd : 0 < d) :
    0 < hallHarmonicMeasureConst d := by
  have hδ : 0 < min d 1 / 4 := div_pos (lt_min hd one_pos) (by norm_num)
  have hc₁ : 0 < (min d 1 / 4) ^ 2 / 72 := by positivity
  have hrad : 0 < hallRadialBound := by
    rw [hallRadialBound]; have hl : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  have hang : 0 < hallAngularBound d := by
    rw [hallAngularBound]; exact lt_max_iff.2 (Or.inl (by positivity))
  rw [hallHarmonicMeasureConst]; exact lt_min (by positivity) (by positivity)

private lemma neg_log_abs_sub_integral_le {a b x : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : x ∈ Set.Icc 0 1) :
    -∫ t in a..b, Real.log (t - x) ≤ 3 := by
  have hval : ∫ t in a..b, Real.log (t - x) =
      (b - x) * Real.log (b - x) - (a - x) * Real.log (a - x) - (b - a) := by
    rw [intervalIntegral.integral_comp_sub_right (fun s ↦ Real.log s) x, integral_log]; ring
  have hu_le : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |u * Real.log u| ≤ 1 := fun u hu ↦ by
    by_cases hu0 : u = 0
    · simp [hu0]
    · have habs_pos : 0 < |u| := abs_pos.2 hu0
      have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.2 habs_pos)
      rw [Real.log_inv] at hlog_inv
      have hmul : |u| * (-Real.log |u|) ≤ |u| * (|u|⁻¹ - 1) :=
        mul_le_mul_of_nonneg_left hlog_inv habs_pos.le
      rw [mul_sub, mul_inv_cancel₀ habs_pos.ne', mul_one] at hmul
      have hlog_np : 0 ≤ -Real.log |u| :=
        neg_nonneg.2 (Real.log_nonpos habs_pos.le (abs_le.2 hu))
      rw [abs_mul, ← Real.log_abs u, ← abs_neg (Real.log |u|), abs_of_nonneg hlog_np]; linarith
  have h1 := abs_le.1 (hu_le (a - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have h2 := abs_le.1 (hu_le (b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  rw [hval]; linarith

private lemma neg_log_integral_ge {a b δ : ℝ} (h0a : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hδ : 0 < δ) (hδab : δ ≤ b - a) :
    δ ^ 2 / 2 ≤ ∫ r in a..b, (-Real.log r) := by
  have hnot0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; rintro ⟨h1, _⟩; linarith
  have hint : IntervalIntegrable (fun r ↦ -Real.log r) volume a b :=
    (intervalIntegral.intervalIntegrable_log hnot0).neg
  have hle_split : ∫ r in (b - δ)..b, (-Real.log r) ≤ ∫ r in a..b, (-Real.log r) := by
    refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) (le_refl b) ?_ hint
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact neg_nonneg.2 (Real.log_nonpos (h0a.trans_le hr.1.le).le (hr.2.trans hb1))
  have hsub_icc : Set.uIcc (b - δ) b ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hlin : ∫ r in (b - δ)..b, (1 - r) ≤ ∫ r in (b - δ)..b, (-Real.log r) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_const.sub continuous_id).intervalIntegrable _ _) (hint.mono_set hsub_icc)
      fun r hr ↦ by linarith [Real.log_le_sub_one_of_pos (by linarith [hr.1] : 0 < r)]
  have heval : ∫ r in (b - δ)..b, (1 - r) = δ * (1 - b) + δ ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]; ring
  have hnonneg : 0 ≤ δ * (1 - b) := mul_nonneg hδ.le (sub_nonneg.2 hb1)
  linarith

private lemma continuousOn_unit_angle_lift {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Set.Icc 0 1))
    (hγ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = (‖γ t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  let clamp01 : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_cont : Continuous clamp01 := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp01 t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp01 t = t := fun t ht ↦ by
    simp [clamp01, min_eq_right ht.2, max_eq_right ht.1]
  let g₀ : ℝ → ℂ := fun t ↦ γ (clamp01 t) / (‖γ (clamp01 t)‖ : ℂ)
  have hg₀_cont : Continuous g₀ := by
    have hγc : Continuous (fun t ↦ γ (clamp01 t)) :=
      continuousOn_iff_continuous_domRestrict.1 hγ |>.comp
        (Continuous.subtype_mk hclamp_cont hclamp_mem)
    exact hγc.div (Complex.continuous_ofReal.comp hγc.norm)
      fun t ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hγ_ne _ (hclamp_mem t)))
  have hg₀_ne : (0 : ℂ) ∉ g₀ '' Set.univ := by
    rintro ⟨t, -, ht⟩; have h1 := hγ_ne _ (hclamp_mem t)
    exact div_ne_zero h1 (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h1)) ht
  obtain ⟨L, hLc, hLeq⟩ := Complex.exists_continuousOn_eqOn_exp_comp
    (convex_univ.isSimplyConnected Set.univ_nonempty) isOpen_univ hg₀_cont.continuousOn hg₀_ne
  refine ⟨fun t ↦ (L t).im, Complex.continuous_im.comp (continuousOn_univ.1 hLc), fun t ht ↦ ?_⟩
  have hLt := hLeq (Set.mem_univ t); simp only [Function.comp_apply, g₀, hclamp_eq t ht] at hLt
  have hre : (L t).re = 0 := by
    have hnorm1 : ‖Complex.exp (L t)‖ = 1 := by
      rw [hLt, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.2 (hγ_ne t ht))]
    simpa [Complex.norm_exp] using hnorm1
  have hL_eq : L t = ((L t).im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
  rw [← hL_eq, hLt, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hγ_ne t ht)))]

private lemma abs_sin_half_ge_twelfth_abs {Δ : ℝ} (hΔ : |Δ| ≤ 3 * Real.pi / 2) :
    |Δ| / 12 ≤ |Real.sin (Δ / 2)| := by
  have hhalf : |Δ / 2| = |Δ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hu_le : |Δ / 2| ≤ 3 * Real.pi / 4 := by linarith
  have hsin_abs : |Real.sin (Δ / 2)| = Real.sin |Δ / 2| := by
    rcases le_or_gt 0 (Δ / 2) with h | h
    · have hle_pi : Δ / 2 ≤ Real.pi := by
        rw [abs_of_nonneg h] at hu_le; linarith [Real.pi_pos]
      rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h hle_pi)]
    · have hneg_mem : -(Δ / 2) ≤ Real.pi := by
        rw [abs_of_neg h] at hu_le; linarith [Real.pi_pos]
      conv_lhs => rw [show Δ / 2 = -(-(Δ / 2)) by ring, Real.sin_neg, abs_neg]
      rw [abs_of_neg h,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 h.le) hneg_mem)]
  rw [hsin_abs]
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  rcases le_or_gt |Δ / 2| (Real.pi / 2) with hle | hgt
  · have hj := Real.mul_le_sin (abs_nonneg (Δ / 2)) hle
    have h1 : |Δ| / 12 ≤ (2 / Real.pi) * |Δ / 2| := by
      rw [hhalf]
      calc |Δ| / 12 = (1 / 12) * |Δ| := by ring
        _ ≤ (1 / Real.pi) * |Δ| := mul_le_mul_of_nonneg_right
            (one_div_le_one_div_of_le Real.pi_pos (by linarith)) (abs_nonneg Δ)
        _ = (2 / Real.pi) * (|Δ| / 2) := by ring
    exact h1.trans hj
  · have hj := Real.mul_le_sin (by linarith : (0 : ℝ) ≤ Real.pi - |Δ / 2|) (by linarith)
    rw [Real.sin_pi_sub] at hj
    have h1 : Real.pi / 4 ≤ Real.pi - |Δ / 2| := by linarith
    have h2 : (1 / 2 : ℝ) ≤ (2 / Real.pi) * (Real.pi - |Δ / 2|) := by
      calc (1 / 2 : ℝ) = (2 / Real.pi) * (Real.pi / 4) := by field_simp [Real.pi_pos.ne']; ring
        _ ≤ (2 / Real.pi) * (Real.pi - |Δ / 2|) := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact (by linarith : |Δ| / 12 ≤ 1 / 2).trans (h2.trans hj)

private lemma norm_sub_sq_polar (r s Δ : ℝ) :
    ‖(s : ℂ) - (r : ℂ) * Complex.exp ((Δ : ℂ) * Complex.I)‖ ^ 2 =
      (r - s) ^ 2 + 4 * r * s * Real.sin (Δ / 2) ^ 2 := by
  have h1 : ‖(s : ℂ) - (r : ℂ) * Complex.exp ((Δ : ℂ) * Complex.I)‖ ^ 2 =
      Complex.normSq ((s : ℂ) - (r : ℂ) * Complex.exp ((Δ : ℂ) * Complex.I)) := by
    rw [Complex.normSq_eq_norm_sq]
  rw [h1, Complex.exp_mul_I]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, mul_zero, sub_zero,
    Complex.ofReal_im, zero_mul, Complex.sub_im, Complex.mul_im, Complex.add_im,
    Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.I_im, mul_one, add_zero, zero_sub]
  have hcos : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
    have h := Real.cos_two_mul (Δ / 2)
    have hsc2 := Real.sin_sq_add_cos_sq (Δ / 2)
    rw [show 2 * (Δ / 2) = Δ by ring] at h; linarith
  linear_combination r ^ 2 * Real.sin_sq_add_cos_sq Δ - 2 * r * s * hcos

private lemma angular_kernel_integrable_bound {c₁ : ℝ} (hc₁ : 0 < c₁) (B : ℝ) (hB : 0 < B) :
    let K : ℝ := 8 / c₁
    let g : ℝ → ℝ := fun x ↦
      4 * B / (B ^ 2 / 4 + c₁ * x ^ 2) +
        if |x| ≤ B then (2 / B) * (Real.log (1 + K) - 2 * Real.log (|x| / B))
        else (2 / B) * (K / (x / B) ^ 2)
    Integrable g volume ∧
      ∫ x, g x ≤ 8 * Real.pi / Real.sqrt c₁ + 2 * (2 * Real.log (1 + K) + 4 + 2 * K) := by
  intro K g
  let g₁ : ℝ → ℝ := fun x ↦ 4 * B / (B ^ 2 / 4 + c₁ * x ^ 2)
  let b₂ : ℝ → ℝ := fun u ↦ if |u| ≤ 1 then Real.log (1 + K) - 2 * Real.log |u| else K / u ^ 2
  let g₂ : ℝ → ℝ := fun x ↦ (2 / B) * b₂ (x / B)
  have hg_eq : g = g₁ + g₂ := by
    ext x
    simp only [g, g₁, g₂, b₂, Pi.add_apply, abs_div, abs_of_pos hB, div_le_one hB]
    split_ifs <;> ring
  let a₁ : ℝ := 2 * Real.sqrt c₁ / B
  have ha₁ : 0 < a₁ := by positivity
  have hg₁_eq : g₁ = fun x ↦ (16 / B) * (1 + (a₁ * x) ^ 2)⁻¹ := by
    ext x
    have hsq : (a₁ * x) ^ 2 = 4 * c₁ * x ^ 2 / B ^ 2 := by
      simp only [a₁]; rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hc₁.le]; ring
    simp only [g₁]; rw [hsq]; field_simp [hB.ne']; ring
  have hg₁_int : Integrable g₁ volume := by
    rw [hg₁_eq]; exact (integrable_inv_one_add_sq.comp_mul_left' ha₁.ne').const_mul (16 / B)
  have hg₁_val : ∫ x, g₁ x = 8 * Real.pi / Real.sqrt c₁ := by
    rw [hg₁_eq, integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ (1 + u ^ 2)⁻¹) a₁,
      integral_univ_inv_one_add_sq, smul_eq_mul, abs_inv, abs_of_pos ha₁]
    simp only [a₁]; field_simp [hc₁.ne', hB.ne', (Real.sqrt_pos.2 hc₁).ne']; ring
  have hb₂_part1 : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1)
      (fun u ↦ Real.log (1 + K) - 2 * Real.log |u|)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc, ← intervalIntegrable_iff_integrableOn_Icc_of_le
      (by norm_num : (-1 : ℝ) ≤ 1)]
    refine intervalIntegrable_const.sub (IntervalIntegrable.const_mul ?_ 2)
    exact (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).congr
      fun u _ ↦ (Real.log_abs u).symm
  have hb₂_part2 : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) (fun u ↦ K / u ^ 2)) volume := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    have hpow : IntegrableOn (fun u : ℝ ↦ K * u ^ (-2 : ℝ)) (Set.Ioi 1) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one).const_mul K
    exact hpow.congr_fun (fun u hu ↦ by
      dsimp only
      rw [Real.rpow_neg (zero_lt_one.trans hu).le, Real.rpow_two, div_eq_inv_mul, mul_comm])
      measurableSet_Ioi
  have hb₂_ind_neg : Set.indicator (Set.Iio (-1 : ℝ)) (fun u ↦ K / u ^ 2) =
      fun u ↦ Set.indicator (Set.Ioi (1 : ℝ)) (fun t ↦ K / t ^ 2) (-u) := by
    ext u
    by_cases hu : u < -1
    · simp [hu, show 1 < -u by linarith]
    · simp [hu, show ¬ (1 < -u) by linarith]
  have hb₂_part3 : Integrable (Set.indicator (Set.Iio (-1 : ℝ)) (fun u ↦ K / u ^ 2)) volume := by
    rw [hb₂_ind_neg]; exact hb₂_part2.comp_neg
  have hb₂_eq : b₂ =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun u ↦ Real.log (1 + K) - 2 * Real.log |u|) +
        Set.indicator (Set.Ioi (1 : ℝ)) (fun u ↦ K / u ^ 2) +
        Set.indicator (Set.Iio (-1 : ℝ)) (fun u ↦ K / u ^ 2) := by
    ext u; simp only [Pi.add_apply, b₂]
    split_ifs with hu
    · have hm : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.1 hu
      rw [Set.indicator_of_mem hm,
        Set.indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; exact hm.2),
        Set.indicator_of_notMem (by simp only [Set.mem_Iio, not_lt]; exact hm.1)]; ring
    · rw [Set.indicator_of_notMem (fun hm ↦ hu (abs_le.2 hm)), zero_add]
      rcases lt_trichotomy u 0 with hneg | rfl | hpos
      · have hlt : u < -1 := by rwa [abs_of_neg hneg, not_le, lt_neg] at hu
        rw [Set.indicator_of_notMem (by simp only [Set.mem_Ioi, not_lt]; linarith),
          Set.indicator_of_mem hlt, zero_add]
      · exfalso; apply hu; norm_num
      · have hgt : 1 < u := by rwa [abs_of_pos hpos, not_le] at hu
        rw [Set.indicator_of_mem hgt,
          Set.indicator_of_notMem (by simp only [Set.mem_Iio, not_lt]; linarith), add_zero]
  have hb₂_int : Integrable b₂ volume := by
    rw [hb₂_eq]; exact (hb₂_part1.add hb₂_part2).add hb₂_part3
  have hb₂_val : ∫ u, b₂ u = 2 * Real.log (1 + K) + 4 + 2 * K := by
    have h12 : Integrable (fun u ↦
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun u ↦ Real.log (1 + K) - 2 * Real.log |u|) u +
          Set.indicator (Set.Ioi (1 : ℝ)) (fun u ↦ K / u ^ 2) u) volume :=
      hb₂_part1.add hb₂_part2
    rw [hb₂_eq]; simp only [Pi.add_apply]
    rw [integral_add h12 hb₂_part3, integral_add hb₂_part1 hb₂_part2]
    have h1 : ∫ u, Set.indicator (Set.Icc (-1 : ℝ) 1)
        (fun u ↦ Real.log (1 + K) - 2 * Real.log |u|) u = 2 * Real.log (1 + K) + 4 := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hlog_int : IntervalIntegrable (fun u ↦ Real.log |u|) volume (-1) 1 :=
        (intervalIntegral.intervalIntegrable_log' (a := -1) (b := 1)).congr
          fun u _ ↦ (Real.log_abs u).symm
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hlog_int.const_mul 2),
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_congr fun u _ ↦ Real.log_abs u, integral_log]
      norm_num
    have h2 : ∫ u, Set.indicator (Set.Ioi (1 : ℝ)) (fun u ↦ K / u ^ 2) u = K := by
      rw [integral_indicator measurableSet_Ioi]
      have hpow := integral_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) zero_lt_one
      have hcongr : ∫ u in Set.Ioi (1 : ℝ), K / u ^ 2 = ∫ u in Set.Ioi (1 : ℝ), K * u ^ (-2 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          rw [Real.rpow_neg (zero_lt_one.trans hu).le, Real.rpow_two, div_eq_mul_inv]
      rw [hcongr, integral_const_mul, hpow]; norm_num
    have h3 : ∫ u, Set.indicator (Set.Iio (-1 : ℝ)) (fun u ↦ K / u ^ 2) u = K := by
      rw [hb₂_ind_neg, integral_neg_eq_self, h2]
    linarith
  have hg₂_int : Integrable g₂ volume := by
    have h_eq : g₂ = fun x ↦ (2 / B) * b₂ (B⁻¹ * x) := by ext x; simp only [g₂, div_eq_inv_mul]
    rw [h_eq]; exact (hb₂_int.comp_mul_left' (inv_ne_zero hB.ne')).const_mul (2 / B)
  have hg₂_val : ∫ x, g₂ x = 2 * (2 * Real.log (1 + K) + 4 + 2 * K) := by
    simp only [g₂]; rw [integral_const_mul, Measure.integral_comp_div b₂ B,
      smul_eq_mul, abs_of_pos hB, hb₂_val]
    field_simp [hB.ne']
  rw [hg_eq]; simp only [Pi.add_apply]
  refine ⟨hg₁_int.add hg₂_int, ?_⟩
  rw [integral_add hg₁_int hg₂_int, hg₁_val, hg₂_val]

private lemma hall_radial_case {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1)
    (hΓ_compact : IsCompact Γ) (h0 : (0 : ℂ) ∉ Γ) {γ : ℝ → ℂ} {t₁ t₂ δ₀ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hδ₀ : 0 < δ₀)
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1)) (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Γ)
    (hsep : δ₀ ≤ |‖γ t₁‖ - ‖γ t₂‖|) :
    hallRadialBound⁻¹ * ((2 * Real.pi)⁻¹ * (δ₀ ^ 2 / 2)) ≤
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 := by
  let a : ℝ := min ‖γ t₁‖ ‖γ t₂‖
  let b : ℝ := max ‖γ t₁‖ ‖γ t₂‖
  have hab : a ≤ b := min_le_max
  have hba : δ₀ ≤ b - a := by simpa [a, b, max_sub_min_eq_abs, abs_sub_comm] using hsep
  have hr_cont : ContinuousOn (fun t ↦ ‖γ t‖) (Set.Icc 0 1) := hγ_cont.norm
  have hIcc_sub : Set.Icc a b ⊆ (fun t ↦ ‖γ t‖) '' Set.Icc 0 1 := by
    have hconn : IsConnected ((fun t ↦ ‖γ t‖) '' Set.Icc 0 1) :=
      (isConnected_Icc zero_le_one).image _ hr_cont
    rcases le_total ‖γ t₁‖ ‖γ t₂‖ with h | h
    · exact hconn.isPreconnected.Icc_subset
        (by simpa [a, h] using mem_image_of_mem (fun t ↦ ‖γ t‖) ht₁)
        (by simpa [b, h] using mem_image_of_mem (fun t ↦ ‖γ t‖) ht₂)
    · exact hconn.isPreconnected.Icc_subset
        (by simpa [a, h] using mem_image_of_mem (fun t ↦ ‖γ t‖) ht₂)
        (by simpa [b, h] using mem_image_of_mem (fun t ↦ ‖γ t‖) ht₁)
  let q : ℝ → ℝ := compactIntervalRightInv (fun t ↦ ‖γ t‖)
  let p : ℝ → ℂ := fun r ↦ γ (q r)
  have hq_mem : ∀ r ∈ Set.Icc a b, q r ∈ Set.Icc (0 : ℝ) 1 := fun r hr ↦
    compactIntervalRightInv_mem hr_cont (hIcc_sub hr)
  have hq_norm : ∀ r ∈ Set.Icc a b, ‖p r‖ = r := fun r hr ↦
    apply_compactIntervalRightInv hr_cont (hIcc_sub hr)
  have hp_mem : ∀ r ∈ Set.Icc a b, p r ∈ Γ := fun r hr ↦ hγ_mem (q r) (hq_mem r hr)
  let γ_ext : ℝ → ℂ := fun t ↦ γ (max 0 (min 1 t))
  have hγ_ext_cont : Continuous γ_ext :=
    continuousOn_iff_continuous_domRestrict.1 hγ_cont |>.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩)
  have hp_eq : ∀ r ∈ Set.Icc a b, p r = γ_ext (q r) := fun r hr ↦ by
    have hm := hq_mem r hr; simp [p, γ_ext, min_eq_right hm.2, max_eq_right hm.1]
  have hp_meas : Measurable (fun r ↦ γ_ext (q r)) :=
    hγ_ext_cont.measurable.comp (measurable_compactIntervalRightInv hr_cont)
  have ha_pos : 0 < a := by
    rw [← hq_norm a (left_mem_Icc.2 hab)]
    exact norm_pos_iff.2 fun heq ↦ h0 (heq ▸ hp_mem a (left_mem_Icc.2 hab))
  have hb_lt1 : b < 1 := by
    rw [← hq_norm b (right_mem_Icc.2 hab)]
    exact mem_ball_zero_iff.1 (hΓ_sub (hp_mem b (right_mem_Icc.2 hab)))
  have hrad_pos : 0 < hallRadialBound := by
    rw [hallRadialBound]; have : 0 < Real.log 2 := Real.log_pos one_lt_two; positivity
  have hgreen_le : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ Γ,
      greenPotential (fun r ↦ γ_ext (q r)) (fun _ ↦ 1) a b w ≤ hallRadialBound := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    have h_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioc a b)),
        (1 : ℝ) * TauCeti.planarGreenKernel (γ_ext (q r)) w ≤
          (2 * Real.pi)⁻¹ * (Real.log 2 - Real.log (r - ‖w‖)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton ‖w‖))] with r hr hne_norm
      have hr_icc : r ∈ Set.Icc a b := Ioc_subset_Icc_self hr
      have hpr_eq : γ_ext (q r) = p r := (hp_eq r hr_icc).symm
      rw [hpr_eq, one_mul, TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
        TauCeti.planarNewtonianKernel_def]
      have hnum : ‖1 - starRingEnd ℂ (p r) * w‖ ≤ 2 := by
        calc ‖1 - starRingEnd ℂ (p r) * w‖
            ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ (p r) * w‖ := norm_sub_le _ _
          _ = 1 + r * ‖w‖ := by simp [hq_norm r hr_icc]
          _ ≤ 2 := by nlinarith [hr_icc.2, hb_lt1, hw_norm, norm_nonneg w, ha_pos, hr_icc.1]
      have hden_pos : 0 < ‖w - p r‖ := norm_pos_iff.2 (sub_ne_zero.2
        fun heq ↦ hw.2 (heq ▸ hp_mem r hr_icc))
      have hden_ge : |r - ‖w‖| ≤ ‖w - p r‖ := by
        have h := abs_norm_sub_norm_le w (p r); rwa [hq_norm r hr_icc, abs_sub_comm] at h
      have hnum_pos : 0 < ‖1 - starRingEnd ℂ (p r) * w‖ :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          hw_norm.le (mem_ball_zero_iff.1 (hΓ_sub (hp_mem r hr_icc)))
      have hlog1 : Real.log ‖1 - starRingEnd ℂ (p r) * w‖ ≤ Real.log 2 :=
        Real.log_le_log hnum_pos hnum
      have hlog2 : Real.log |r - ‖w‖| ≤ Real.log ‖w - p r‖ :=
        Real.log_le_log (abs_pos.2 (sub_ne_zero.2 hne_norm)) hden_ge
      rw [Real.log_abs] at hlog2
      have hrew : -(2 * Real.pi)⁻¹ * Real.log ‖w - p r‖ -
          -(2 * Real.pi)⁻¹ * Real.log ‖1 - starRingEnd ℂ (p r) * w‖ =
          (2 * Real.pi)⁻¹ * (Real.log ‖1 - starRingEnd ℂ (p r) * w‖ - Real.log ‖w - p r‖) := by
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 Real.two_pi_pos.le)
    have hint_gp := greenPotential_intervalIntegrable hab hΓ_sub hΓ_compact.isClosed
      (fun r hr ↦ hp_eq r hr ▸ hp_mem r hr) hp_meas measurable_const zero_lt_one
      (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hw
    have hlog_int : IntervalIntegrable (fun r ↦ Real.log (r - ‖w‖)) volume a b := by
      simpa only [sub_add_cancel] using (intervalIntegral.intervalIntegrable_log'
        (a := a - ‖w‖) (b := b - ‖w‖)).comp_sub_right ‖w‖
    have hle_int : greenPotential (fun r ↦ γ_ext (q r)) (fun _ ↦ 1) a b w ≤
        ∫ r in a..b, (2 * Real.pi)⁻¹ * (Real.log 2 - Real.log (r - ‖w‖)) := by
      rw [greenPotential_def, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le hab]
      refine setIntegral_mono_ae_restrict ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
        hint_gp) ?_ h_ae
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (intervalIntegrable_const.sub hlog_int).const_mul _
    refine hle_int.trans ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const hlog_int,
      intervalIntegral.integral_const, smul_eq_mul, sub_eq_add_neg]
    have hlog_neg := neg_log_abs_sub_integral_le hab ha_pos.le hb_lt1.le ⟨norm_nonneg w, hw_norm.le⟩
    have hmul_le : (b - a) * Real.log 2 ≤ Real.log 2 :=
      mul_le_of_le_one_left (Real.log_pos one_lt_two).le (by linarith [ha_pos, hb_lt1])
    rw [hallRadialBound]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 Real.two_pi_pos.le)
  have hpot_0 : (2 * Real.pi)⁻¹ * (δ₀ ^ 2 / 2) ≤
      greenPotential (fun r ↦ γ_ext (q r)) (fun _ ↦ 1) a b 0 := by
    rw [greenPotential_def]
    have heq0 : ∫ r in a..b, (1 : ℝ) * TauCeti.planarGreenKernel (γ_ext (q r)) 0 =
        ∫ r in a..b, (2 * Real.pi)⁻¹ * (-Real.log r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      have hr_icc : r ∈ Set.Icc a b := uIcc_of_le hab ▸ hr
      rw [← hp_eq r hr_icc, one_mul, TauCeti.planarGreenKernel_def,
        TauCeti.planarNewtonianKernel_def, TauCeti.planarNewtonianKernel_def]
      simp [hq_norm r hr_icc]
    rw [heq0, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (neg_log_integral_ge ha_pos hab hb_lt1.le hδ₀ hba)
      (inv_nonneg.2 Real.two_pi_pos.le)
  have hcomp := le_perronHarmonicMeasure_of_greenPotential hab hΓ_sub hΓ_compact
    (fun r hr ↦ hp_eq r hr ▸ hp_mem r hr) hp_meas measurable_const zero_lt_one
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hrad_pos hgreen_le h0
  exact (mul_le_mul_of_nonneg_left hpot_0 (inv_nonneg.2 hrad_pos.le)).trans hcomp

private lemma hall_angular_pointwise_le {r s Δ c₁ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs1 : s < 1) (hc₁ : 0 < c₁) (hΔ : Δ ≠ 0)
    (hsin : c₁ * Δ ^ 2 ≤ 4 * r * s * Real.sin (Δ / 2) ^ 2) :
    let A : ℝ := 1 - r
    let B : ℝ := 1 - s
    let K : ℝ := 8 / c₁
    let den : ℝ := (r - s) ^ 2 + 4 * r * s * Real.sin (Δ / 2) ^ 2
    A⁻¹ * Real.log (1 + (1 - r ^ 2) * (1 - s ^ 2) / den) ≤
      4 * B / (B ^ 2 / 4 + c₁ * Δ ^ 2) +
        if |Δ| ≤ B then (2 / B) * (Real.log (1 + K) - 2 * Real.log (|Δ| / B))
        else (2 / B) * (K / (Δ / B) ^ 2) := by
  intro A B K den
  have hA_pos : 0 < A := sub_pos.2 hr1
  have hB_pos : 0 < B := sub_pos.2 hs1
  have hcΔ_pos : 0 < c₁ * Δ ^ 2 := mul_pos hc₁ (sq_pos_of_ne_zero hΔ)
  have hden_c : c₁ * Δ ^ 2 ≤ den := by dsimp only [den]; linarith [sq_nonneg (r - s)]
  have hden_pos : 0 < den := hcΔ_pos.trans_le hden_c
  have hprod_nn : 0 ≤ (1 - r ^ 2) * (1 - s ^ 2) :=
    mul_nonneg (by nlinarith [hr0, hr1]) (by nlinarith [hs0, hs1])
  have hprod_le : (1 - r ^ 2) * (1 - s ^ 2) ≤ 4 * A * B := by
    have h1 : 1 - r ^ 2 = (1 + r) * A := by dsimp only [A]; ring
    have h2 : 1 - s ^ 2 = (1 + s) * B := by dsimp only [B]; ring
    have h3 : (1 + r) * A ≤ 2 * A := by nlinarith [hr1, hA_pos]
    have h4 : (1 + s) * B ≤ 2 * B := by nlinarith [hs1, hB_pos]
    rw [h1, h2]
    exact (mul_le_mul h3 h4 (mul_nonneg (by linarith) hB_pos.le) (by positivity)).trans_eq
      (by ring)
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  by_cases hA_mid : B / 2 ≤ A ∧ A ≤ 2 * B
  · have hnum_8 : (1 - r ^ 2) * (1 - s ^ 2) ≤ 8 * B ^ 2 := by
      calc (1 - r ^ 2) * (1 - s ^ 2) ≤ 4 * A * B := hprod_le
        _ ≤ 4 * (2 * B) * B := by nlinarith [hA_mid.2, hB_pos]
        _ = 8 * B ^ 2 := by ring
    have hdiv_le : 1 + (1 - r ^ 2) * (1 - s ^ 2) / den ≤ 1 + K / (Δ / B) ^ 2 := by
      have h1 := div_le_div₀ (by positivity) hnum_8 hcΔ_pos hden_c
      have hkeq : 8 * B ^ 2 / (c₁ * Δ ^ 2) = K / (Δ / B) ^ 2 := by
        dsimp only [K]; field_simp [hB_pos.ne', hΔ, hc₁.ne']
      linarith
    have hlog_m := Real.log_le_log (by positivity) hdiv_le
    have hA_inv : A⁻¹ ≤ 2 / B := by
      rw [inv_eq_one_div, div_le_div_iff₀ hA_pos hB_pos]; linarith [hA_mid.1]
    have hlog_nn : 0 ≤ Real.log (1 + (1 - r ^ 2) * (1 - s ^ 2) / den) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have hfirst_nn : 0 ≤ 4 * B / (B ^ 2 / 4 + c₁ * Δ ^ 2) := by positivity
    have hG_part : (2 / B) * Real.log (1 + K / (Δ / B) ^ 2) ≤
        if |Δ| ≤ B then (2 / B) * (Real.log (1 + K) - 2 * Real.log (|Δ| / B))
        else (2 / B) * (K / (Δ / B) ^ 2) := by
      split_ifs with hle
      · have hsq_pos : 0 < (Δ / B) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hΔ hB_pos.ne')
        have hsq_le : (Δ / B) ^ 2 ≤ 1 := by
          have habs : |Δ / B| ≤ 1 := by
            rw [abs_div, abs_of_pos hB_pos, div_le_one hB_pos]; exact hle
          rw [← sq_abs]; nlinarith [abs_nonneg (Δ / B)]
        have h2 : 1 + K / (Δ / B) ^ 2 ≤ (1 + K) / (Δ / B) ^ 2 := by
          rw [le_div_iff₀ hsq_pos, add_mul, div_mul_cancel₀ _ hsq_pos.ne', one_mul]; linarith
        have hl := Real.log_le_log (by positivity) h2
        rw [Real.log_div (by positivity) hsq_pos.ne', Real.log_pow, ← Real.log_abs (Δ / B),
          abs_div, abs_of_pos hB_pos] at hl
        have hmul2 := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / B)
        push_cast at hmul2; exact hmul2
      · have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + K / (Δ / B) ^ 2)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact ((mul_le_mul hA_inv hlog_m hlog_nn (by positivity)).trans hG_part).trans
      (le_add_of_nonneg_left hfirst_nn)
  · have hrs_ge : B / 2 ≤ |r - s| := by
      rw [show r - s = B - A by dsimp only [A, B]; ring]
      by_cases hlt : A < B / 2
      · rw [abs_of_pos (by linarith)]; linarith
      · push Not at hlt
        have hgt : 2 * B < A := by by_contra! hle; exact hA_mid ⟨hlt, hle⟩
        rw [abs_of_neg (by linarith)]; linarith
    have hden_ge : B ^ 2 / 4 + c₁ * Δ ^ 2 ≤ den := by
      have hsq : B ^ 2 / 4 ≤ (r - s) ^ 2 := by rw [← sq_abs (r - s)]; nlinarith [hrs_ge]
      dsimp only [den]; linarith
    have hlog_le : Real.log (1 + (1 - r ^ 2) * (1 - s ^ 2) / den) ≤
        4 * A * B / (B ^ 2 / 4 + c₁ * Δ ^ 2) := by
      have h1 := Real.log_le_sub_one_of_pos
        (by positivity : 0 < 1 + (1 - r ^ 2) * (1 - s ^ 2) / den)
      have h2 := div_le_div₀ (by positivity) hprod_le
        (by positivity : 0 < B ^ 2 / 4 + c₁ * Δ ^ 2) hden_ge
      linarith
    have hmul_le : A⁻¹ * Real.log (1 + (1 - r ^ 2) * (1 - s ^ 2) / den) ≤
        4 * B / (B ^ 2 / 4 + c₁ * Δ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hlog_le (inv_pos.2 hA_pos).le
      refine hm.trans_eq ?_; field_simp [hA_pos.ne']
    have hsecond_nn : 0 ≤ if |Δ| ≤ B then (2 / B) * (Real.log (1 + K) - 2 * Real.log (|Δ| / B))
        else (2 / B) * (K / (Δ / B) ^ 2) := by
      split_ifs with hle
      · have hl1 : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
        have hl2 : Real.log (|Δ| / B) ≤ 0 :=
          Real.log_nonpos (div_nonneg (abs_nonneg _) hB_pos.le) ((div_le_one hB_pos).2 hle)
        refine mul_nonneg (by positivity) (by linarith)
      · positivity
    linarith

private lemma hall_angular_case {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1)
    (hΓ_compact : IsCompact Γ) (h0 : (0 : ℂ) ∉ Γ) {γ : ℝ → ℂ} {d δ₀ : ℝ}
    (hδ₀ : δ₀ = min d 1 / 4) (hδ₀_pos : 0 < δ₀) (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Γ) (hd_norm : d ≤ ‖γ 0 - γ 1‖)
    (h_small : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |‖γ t₁‖ - ‖γ t₂‖| < δ₀) :
    (hallAngularBound d)⁻¹ * ((2 * Real.pi)⁻¹ * (3 * δ₀)) ≤
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 := by
  have hmin_pos : 0 < min d 1 / 4 := hδ₀ ▸ hδ₀_pos
  have h4δ₀ : 4 * δ₀ ≤ min d 1 := by rw [hδ₀]; linarith
  have hδ₀_le : 4 * δ₀ ≤ d := h4δ₀.trans (min_le_left _ _)
  have hδ₀_le1 : 4 * δ₀ ≤ 1 := h4δ₀.trans (min_le_right _ _)
  have hnorm_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ₀ < ‖γ t‖ := by
    have h01 : 4 * δ₀ ≤ ‖γ 0‖ + ‖γ 1‖ :=
      hδ₀_le.trans (hd_norm.trans (norm_sub_le (γ 0) (γ 1)))
    have hmax : 2 * δ₀ ≤ ‖γ 0‖ ∨ 2 * δ₀ ≤ ‖γ 1‖ := by by_contra! hboth; linarith
    intro t ht
    rcases hmax with h0ge | h1ge
    · have := (abs_lt.1 (h_small 0 (left_mem_Icc.2 zero_le_one) t ht)).2; linarith
    · have := (abs_lt.1 (h_small 1 (right_mem_Icc.2 zero_le_one) t ht)).2; linarith
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := continuousOn_unit_angle_lift hγ_cont
    fun t ht ↦ norm_pos_iff.1 (hδ₀_pos.trans (hnorm_ge t ht))
  have hθ_sep : 3 * δ₀ < |θ 0 - θ 1| := by
    have h0_mem := hθ_eq 0 (left_mem_Icc.2 zero_le_one)
    have h1_mem := hθ_eq 1 (right_mem_Icc.2 zero_le_one)
    let u0 := Complex.exp ((θ 0 : ℂ) * Complex.I)
    let u1 := Complex.exp ((θ 1 : ℂ) * Complex.I)
    have hdiff : γ 0 - γ 1 = (‖γ 0‖ : ℂ) * (u0 - u1) + ((‖γ 0‖ - ‖γ 1‖ : ℝ) : ℂ) * u1 := by
      conv_lhs => rw [h0_mem, h1_mem]
      simp only [u0, u1]; push_cast; ring
    have htri : ‖γ 0 - γ 1‖ ≤ ‖γ 0‖ * ‖u0 - u1‖ + |‖γ 0‖ - ‖γ 1‖| := by
      calc ‖γ 0 - γ 1‖ ≤ ‖(‖γ 0‖ : ℂ) * (u0 - u1)‖ + ‖((‖γ 0‖ - ‖γ 1‖ : ℝ) : ℂ) * u1‖ :=
          hdiff ▸ norm_add_le _ _
        _ = ‖γ 0‖ * ‖u0 - u1‖ + |‖γ 0‖ - ‖γ 1‖| := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_mul,
            Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hγ0_lt : ‖γ 0‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub (hγ_mem 0 (left_mem_Icc.2 zero_le_one)))
    have hs1 := h_small 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    have hu_gt : 3 * δ₀ < ‖u0 - u1‖ := by
      have h1 : 3 * δ₀ < ‖γ 0‖ * ‖u0 - u1‖ := by linarith
      have h2 : ‖γ 0‖ * ‖u0 - u1‖ ≤ 1 * ‖u0 - u1‖ :=
        mul_le_mul_of_nonneg_right hγ0_lt.le (norm_nonneg _)
      linarith
    have hu_le_θ : ‖u0 - u1‖ ≤ |θ 0 - θ 1| := by
      have hfac : u0 - u1 = Complex.exp ((((θ 0 + θ 1) / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((((θ 0 - θ 1) / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((-((θ 0 - θ 1) / 2 : ℝ) : ℂ) * Complex.I)) := by
        have ha1 : ((θ 0 : ℂ) * Complex.I) =
            (((θ 0 + θ 1) / 2 : ℝ) : ℂ) * Complex.I +
              (((θ 0 - θ 1) / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        have ha2 : ((θ 1 : ℂ) * Complex.I) =
            (((θ 0 + θ 1) / 2 : ℝ) : ℂ) * Complex.I +
              ((-((θ 0 - θ 1) / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [mul_sub, show u0 = Complex.exp ((θ 0 : ℂ) * Complex.I) from rfl,
          show u1 = Complex.exp ((θ 1 : ℂ) * Complex.I) from rfl,
          ← Complex.exp_add, ← Complex.exp_add, ← ha1, ← ha2]
      rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        Complex.exp_mul_I, Complex.exp_mul_I]
      have hsin : Complex.cos ((θ 0 - θ 1) / 2 : ℝ) +
          Complex.sin ((θ 0 - θ 1) / 2 : ℝ) * Complex.I -
          (Complex.cos (-(((θ 0 - θ 1) / 2 : ℝ) : ℂ)) +
            Complex.sin (-(((θ 0 - θ 1) / 2 : ℝ) : ℂ)) * Complex.I) =
          ((2 * Real.sin ((θ 0 - θ 1) / 2) : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.cos_neg, Complex.sin_neg]; push_cast; ring
      rw [hsin, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_pos two_pos]
      exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le).trans_eq
        (by rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), mul_div_cancel₀ _ two_pos.ne'])
    exact hu_gt.trans_le hu_le_θ
  let α₀ : ℝ := min (θ 0) (θ 1)
  let β₀ : ℝ := α₀ + 3 * δ₀
  have hαβ : α₀ ≤ β₀ := by linarith
  have hIcc_θ : Set.Icc α₀ β₀ ⊆ θ '' Set.Icc 0 1 := by
    have hconn : IsConnected (θ '' Set.Icc 0 1) :=
      (isConnected_Icc zero_le_one).image _ hθ_cont.continuousOn
    have hmax_ge : β₀ ≤ max (θ 0) (θ 1) := by
      have h1 : max (θ 0) (θ 1) - min (θ 0) (θ 1) = |θ 0 - θ 1| := by
        rw [max_sub_min_eq_abs, abs_sub_comm]
      linarith
    rcases le_total (θ 0) (θ 1) with h | h
    · exact (hconn.isPreconnected.Icc_subset
        (by simpa [α₀, h] using mem_image_of_mem θ (left_mem_Icc.2 zero_le_one))
        (by simpa [h] using mem_image_of_mem θ (right_mem_Icc.2 zero_le_one))).trans'
        (Set.Icc_subset_Icc_right hmax_ge)
    · exact (hconn.isPreconnected.Icc_subset
        (by simpa [α₀, h] using mem_image_of_mem θ (right_mem_Icc.2 zero_le_one))
        (by simpa [h] using mem_image_of_mem θ (left_mem_Icc.2 zero_le_one))).trans'
        (Set.Icc_subset_Icc_right hmax_ge)
  let q : ℝ → ℝ := compactIntervalRightInv θ
  let γ_ext : ℝ → ℂ := fun t ↦ γ (max 0 (min 1 t))
  have hγ_ext_cont : Continuous γ_ext :=
    continuousOn_iff_continuous_domRestrict.1 hγ_cont |>.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id))
        fun t ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩)
  let p : ℝ → ℂ := fun ψ ↦ γ_ext (q ψ)
  have hq_mem : ∀ ψ ∈ Set.Icc α₀ β₀, q ψ ∈ Set.Icc (0 : ℝ) 1 := fun ψ hψ ↦
    compactIntervalRightInv_mem hθ_cont.continuousOn (hIcc_θ hψ)
  have hp_eq_γ : ∀ ψ ∈ Set.Icc α₀ β₀, p ψ = γ (q ψ) := fun ψ hψ ↦ by
    have hm := hq_mem ψ hψ; simp [p, γ_ext, min_eq_right hm.2, max_eq_right hm.1]
  have hp_mem : ∀ ψ ∈ Set.Icc α₀ β₀, p ψ ∈ Γ := fun ψ hψ ↦
    hp_eq_γ ψ hψ ▸ hγ_mem (q ψ) (hq_mem ψ hψ)
  have hp_polar : ∀ ψ ∈ Set.Icc α₀ β₀,
      p ψ = (‖p ψ‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) := fun ψ hψ ↦ by
    rw [hp_eq_γ ψ hψ]
    conv_lhs => rw [hθ_eq (q ψ) (hq_mem ψ hψ),
      apply_compactIntervalRightInv hθ_cont.continuousOn (hIcc_θ hψ)]
  have hp_meas : Measurable p := hγ_ext_cont.measurable.comp
    (measurable_compactIntervalRightInv hθ_cont.continuousOn)
  let φ : ℝ → ℝ := fun ψ ↦ (1 - ‖p ψ‖)⁻¹
  have hφ_meas : Measurable φ := (measurable_const.sub hp_meas.norm).inv
  obtain ⟨z_max, hz_max, hz_max_prop⟩ := hΓ_compact.exists_isMaxOn
    ⟨γ 0, hγ_mem 0 (left_mem_Icc.2 zero_le_one)⟩ continuous_norm.continuousOn
  have hR₀ : ‖z_max‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub hz_max)
  let Mφ : ℝ := (1 - ‖z_max‖)⁻¹
  have hMφ_pos : 0 < Mφ := inv_pos.2 (sub_pos.2 hR₀)
  have hφ_bounds : ∀ ψ ∈ Set.Icc α₀ β₀, 0 ≤ φ ψ ∧ φ ψ ≤ Mφ := fun ψ hψ ↦ by
    have hpr_le : ‖p ψ‖ ≤ ‖z_max‖ := hz_max_prop (hp_mem ψ hψ)
    have h1r : 0 < 1 - ‖p ψ‖ := sub_pos.2 (hpr_le.trans_lt hR₀)
    exact ⟨(inv_pos.2 h1r).le, inv_anti₀ (sub_pos.2 hR₀) (by linarith)⟩
  let A_bnd := hallAngularBound d
  have hA_pos : 0 < A_bnd := by
    dsimp only [A_bnd]; rw [hallAngularBound]; exact lt_max_iff.2 (Or.inl (by positivity))
  have hgreen_le : ∀ w ∈ Metric.ball (0 : ℂ) 1 \ Γ, greenPotential p φ α₀ β₀ w ≤ A_bnd := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.1 hw.1
    set s : ℝ := ‖w‖
    by_cases hs_small : s ≤ δ₀ / 2
    · have hpt : ∀ ψ ∈ Set.Icc α₀ β₀,
          φ ψ * TauCeti.planarGreenKernel (p ψ) w ≤ 4 / (Real.pi * δ₀ ^ 2) := fun ψ hψ ↦ by
        have hr_gt : δ₀ < ‖p ψ‖ := by
          rw [hp_eq_γ ψ hψ]; exact hnorm_ge (q ψ) (hq_mem ψ hψ)
        have hr_lt : ‖p ψ‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub (hp_mem ψ hψ))
        have h1r_pos : 0 < 1 - ‖p ψ‖ := sub_pos.2 hr_lt
        have hdiff_ge : δ₀ / 2 ≤ ‖w - p ψ‖ := by
          have h := norm_sub_norm_le (p ψ) w; rw [norm_sub_rev] at h; linarith
        have hnum_sq : ‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 - ‖w - p ψ‖ ^ 2 =
            (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) := by
          simpa [s, mul_comm] using TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (p ψ)
        have hden_pos : 0 < ‖w - p ψ‖ := lt_of_lt_of_le (half_pos hδ₀_pos) hdiff_ge
        have hratio_le : ‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 / ‖w - p ψ‖ ^ 2 ≤
            1 + 16 * (1 - ‖p ψ‖) / δ₀ ^ 2 := by
          have htop : (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) ≤ 4 * (1 - ‖p ψ‖) := by
            have h1 : 1 - ‖p ψ‖ ^ 2 = (1 + ‖p ψ‖) * (1 - ‖p ψ‖) := by ring
            have h2 : 1 + ‖p ψ‖ ≤ 2 := by linarith
            have h3 : 1 - s ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
            have h4 : 0 ≤ 1 - s ^ 2 := by nlinarith [hw_lt, norm_nonneg w]
            have h5 : 0 ≤ (1 + ‖p ψ‖) * (1 - ‖p ψ‖) := mul_nonneg (by positivity) h1r_pos.le
            nlinarith
          have hbot : δ₀ ^ 2 / 4 ≤ ‖w - p ψ‖ ^ 2 := by nlinarith [hdiff_ge]
          rw [div_le_iff₀ (sq_pos_of_pos hden_pos)]
          have heq_sq : ‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 =
              ‖w - p ψ‖ ^ 2 + (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) := by linarith
          rw [heq_sq, add_mul, one_mul]
          refine add_le_add le_rfl ?_
          calc (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) ≤ 4 * (1 - ‖p ψ‖) := htop
            _ = (16 * (1 - ‖p ψ‖) / δ₀ ^ 2) * (δ₀ ^ 2 / 4) := by field_simp [hδ₀_pos.ne']; norm_num
            _ ≤ (16 * (1 - ‖p ψ‖) / δ₀ ^ 2) * ‖w - p ψ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hbot (by positivity)
        have h1_pos : 0 < ‖1 - starRingEnd ℂ (p ψ) * w‖ :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw_lt.le hr_lt
        have hkern_eq : TauCeti.planarGreenKernel (p ψ) w =
            (4 * Real.pi)⁻¹ *
              Real.log (‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 / ‖w - p ψ‖ ^ 2) := by
          rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
            TauCeti.planarNewtonianKernel_def,
            Real.log_div (sq_pos_of_pos h1_pos).ne' (sq_pos_of_pos hden_pos).ne',
            Real.log_pow, Real.log_pow]
          push_cast; ring
        rw [hkern_eq, show φ ψ = (1 - ‖p ψ‖)⁻¹ from rfl]
        have hlog_le : Real.log (‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 / ‖w - p ψ‖ ^ 2) ≤
            16 * (1 - ‖p ψ‖) / δ₀ ^ 2 :=
          (Real.log_le_log (div_pos (sq_pos_of_pos h1_pos) (sq_pos_of_pos hden_pos))
            hratio_le).trans ((Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith))
        have hmul1 : (1 - ‖p ψ‖)⁻¹ * ((4 * Real.pi)⁻¹ *
            Real.log (‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 / ‖w - p ψ‖ ^ 2)) ≤
            (1 - ‖p ψ‖)⁻¹ * ((4 * Real.pi)⁻¹ * (16 * (1 - ‖p ψ‖) / δ₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            (inv_pos.2 h1r_pos).le
        refine hmul1.trans_eq ?_
        field_simp [h1r_pos.ne', hδ₀_pos.ne', Real.pi_pos.ne']; norm_num
      have hint_gp := greenPotential_intervalIntegrable hαβ hΓ_sub hΓ_compact.isClosed
        hp_mem hp_meas hφ_meas hMφ_pos hφ_bounds hw
      have hconst := intervalIntegral.integral_mono_on hαβ hint_gp intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show β₀ - α₀ = 3 * δ₀ from by ring] at hconst
      have hle_max : (Real.pi * δ₀ ^ 2)⁻¹ * 3 ≤ A_bnd := by
        dsimp only [A_bnd]; rw [hallAngularBound, ← hδ₀]; exact le_max_left _ _
      calc greenPotential p φ α₀ β₀ w ≤ 3 * δ₀ * (4 / (Real.pi * δ₀ ^ 2)) := hconst
        _ = (4 * δ₀) * ((Real.pi * δ₀ ^ 2)⁻¹ * 3) := by ring
        _ ≤ 1 * ((Real.pi * δ₀ ^ 2)⁻¹ * 3) := by gcongr
        _ ≤ A_bnd := by linarith
    · push Not at hs_small
      have hs_pos : 0 < s := (half_pos hδ₀_pos).trans hs_small
      have hw_ne0 : w ≠ 0 := norm_pos_iff.1 hs_pos
      let m : ℝ := (α₀ + β₀) / 2
      have hm_eq : m = α₀ + 3 * δ₀ / 2 := by dsimp only [m, β₀]; ring
      let arg_w : ℝ := Complex.arg w
      let k : ℤ := ⌊(m + Real.pi - arg_w) / (2 * Real.pi)⌋
      let α' : ℝ := arg_w + (k : ℝ) * (2 * Real.pi)
      have hα'_mem : |m - α'| ≤ Real.pi := by
        have hk_lo : (k : ℝ) ≤ (m + Real.pi - arg_w) / (2 * Real.pi) := Int.floor_le _
        have hk_hi : (m + Real.pi - arg_w) / (2 * Real.pi) - 1 < (k : ℝ) := Int.sub_one_lt_floor _
        have h1 : α' ≤ m + Real.pi := by
          have := mul_le_mul_of_nonneg_right hk_lo Real.two_pi_pos.le
          rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at this
          linarith [show α' = arg_w + (k : ℝ) * (2 * Real.pi) from rfl]
        have h2 : m - Real.pi < α' := by
          have := mul_lt_mul_of_pos_right hk_hi Real.two_pi_pos
          rw [sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', one_mul] at this
          linarith [show α' = arg_w + (k : ℝ) * (2 * Real.pi) from rfl]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hw_polar : w = (s : ℂ) * Complex.exp ((α' : ℂ) * Complex.I) := by
        rw [show (α' : ℂ) * Complex.I =
              (arg_w : ℂ) * Complex.I + (k : ℤ) * (2 * Real.pi * Complex.I)
            by simp only [α']; push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        exact (Complex.norm_mul_exp_arg_mul_I w).symm
      set c₁ : ℝ := δ₀ ^ 2 / 72
      have hc₁_pos : 0 < c₁ := by positivity
      let B : ℝ := 1 - s
      have hB_pos : 0 < B := sub_pos.2 hw_lt
      let K : ℝ := 8 / c₁
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      let G : ℝ → ℝ := fun x ↦
        4 * B / (B ^ 2 / 4 + c₁ * x ^ 2) +
          if |x| ≤ B then (2 / B) * (Real.log (1 + K) - 2 * Real.log (|x| / B))
          else (2 / B) * (K / (x / B) ^ 2)
      obtain ⟨hG_int_raw, hG_val⟩ := angular_kernel_integrable_bound hc₁_pos B hB_pos
      have hG_int : Integrable G volume := hG_int_raw
      have h_ae : ∀ᵐ ψ ∂(volume.restrict (Set.Ioc α₀ β₀)),
          φ ψ * TauCeti.planarGreenKernel (p ψ) w ≤ (4 * Real.pi)⁻¹ * G (ψ - α') := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton α'))] with ψ hψ hψ_ne
        have hψ_icc : ψ ∈ Set.Icc α₀ β₀ := Ioc_subset_Icc_self hψ
        have hx_ne : ψ - α' ≠ 0 := sub_ne_zero.2 hψ_ne
        have hΔ_bd : |ψ - α'| ≤ 3 * Real.pi / 2 := by
          have hm1 : |ψ - m| ≤ 3 * δ₀ / 2 :=
            abs_le.2 ⟨by linarith [hψ_icc.1, hm_eq], by linarith [hψ_icc.2, hm_eq, β₀]⟩
          have htri := abs_add_le (ψ - m) (m - α')
          rw [show (ψ - m) + (m - α') = ψ - α' by ring] at htri
          linarith [Real.pi_pos, show (3 : ℝ) * δ₀ / 2 ≤ 3 / 8 by linarith, Real.two_le_pi]
        have hr_gt : δ₀ < ‖p ψ‖ := by
          rw [hp_eq_γ ψ hψ_icc]; exact hnorm_ge (q ψ) (hq_mem ψ hψ_icc)
        have hr_pos : 0 < ‖p ψ‖ := hδ₀_pos.trans hr_gt
        have hr_lt : ‖p ψ‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub (hp_mem ψ hψ_icc))
        have hsin_lb : c₁ * (ψ - α') ^ 2 ≤ 4 * ‖p ψ‖ * s * Real.sin ((ψ - α') / 2) ^ 2 := by
          have hs_bd := abs_sin_half_ge_twelfth_abs hΔ_bd
          have hsq : (ψ - α') ^ 2 / 144 ≤ Real.sin ((ψ - α') / 2) ^ 2 := by
            rw [← sq_abs (Real.sin ((ψ - α') / 2)), ← sq_abs (ψ - α')]
            nlinarith [abs_nonneg (ψ - α')]
          have h4rs : 2 * δ₀ ^ 2 ≤ 4 * ‖p ψ‖ * s := by nlinarith [hr_gt, hs_small]
          calc c₁ * (ψ - α') ^ 2 = (2 * δ₀ ^ 2) * ((ψ - α') ^ 2 / 144) := by
                simp only [c₁]; ring
            _ ≤ (4 * ‖p ψ‖ * s) * Real.sin ((ψ - α') / 2) ^ 2 :=
              mul_le_mul h4rs hsq (by positivity) (by positivity)
            _ = 4 * ‖p ψ‖ * s * Real.sin ((ψ - α') / 2) ^ 2 := by ring
        have hden_eq : ‖w - p ψ‖ ^ 2 =
            (‖p ψ‖ - s) ^ 2 + 4 * ‖p ψ‖ * s * Real.sin ((ψ - α') / 2) ^ 2 := by
          conv_lhs => rw [hw_polar, hp_polar ψ hψ_icc]
          have harg : ((ψ : ℂ) * Complex.I) =
              (α' : ℂ) * Complex.I + (((ψ - α' : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          have hfac : (s : ℂ) * Complex.exp ((α' : ℂ) * Complex.I) -
              (‖p ψ‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) =
              Complex.exp ((α' : ℂ) * Complex.I) *
                ((s : ℂ) - (‖p ψ‖ : ℂ) * Complex.exp (((ψ - α' : ℝ) : ℂ) * Complex.I)) := by
            rw [mul_sub, mul_comm (Complex.exp _) (s : ℂ),
              mul_left_comm (Complex.exp _) (‖p ψ‖ : ℂ), ← Complex.exp_add, ← harg]
          rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            norm_sub_sq_polar ‖p ψ‖ s (ψ - α')]
        have hden_pos : 0 < ‖w - p ψ‖ := norm_pos_iff.2 (sub_ne_zero.2
          fun heq ↦ hw.2 (heq ▸ hp_mem ψ hψ_icc))
        have h1_pos : 0 < ‖1 - starRingEnd ℂ (p ψ) * w‖ :=
          TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hw_lt.le hr_lt
        have hnum_sq : ‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 - ‖w - p ψ‖ ^ 2 =
            (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) := by
          simpa [s, mul_comm] using TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub w (p ψ)
        have hkern_eq : TauCeti.planarGreenKernel (p ψ) w =
            (4 * Real.pi)⁻¹ *
              Real.log (‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 / ‖w - p ψ‖ ^ 2) := by
          rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
            TauCeti.planarNewtonianKernel_def,
            Real.log_div (sq_pos_of_pos h1_pos).ne' (sq_pos_of_pos hden_pos).ne',
            Real.log_pow, Real.log_pow]
          push_cast; ring
        have hratio_eq : ‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 / ‖w - p ψ‖ ^ 2 =
            1 + (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) / ‖w - p ψ‖ ^ 2 := by
          have heq : ‖1 - starRingEnd ℂ (p ψ) * w‖ ^ 2 =
              ‖w - p ψ‖ ^ 2 + (1 - ‖p ψ‖ ^ 2) * (1 - s ^ 2) := by linarith
          rw [heq, add_div, div_self (sq_pos_of_pos hden_pos).ne']
        have hpw := hall_angular_pointwise_le hr_pos hr_lt hs_pos hw_lt hc₁_pos hx_ne hsin_lb
        rw [← hden_eq] at hpw
        rw [hkern_eq, show φ ψ = (1 - ‖p ψ‖)⁻¹ from rfl, hratio_eq,
          show φ ψ * ((4 * Real.pi)⁻¹ * Real.log _) =
            (4 * Real.pi)⁻¹ * ((1 - ‖p ψ‖)⁻¹ * Real.log _) by dsimp [φ]; ring]
        exact mul_le_mul_of_nonneg_left hpw (by positivity)
      have hint_gp := greenPotential_intervalIntegrable hαβ hΓ_sub hΓ_compact.isClosed
        hp_mem hp_meas hφ_meas hMφ_pos hφ_bounds hw
      have hG_shift_int : Integrable (fun ψ ↦ (4 * Real.pi)⁻¹ * G (ψ - α')) volume :=
        (hG_int.comp_sub_right α').const_mul _
      have hG_nonneg : ∀ ψ, 0 ≤ (4 * Real.pi)⁻¹ * G (ψ - α') := fun ψ ↦ by
        refine mul_nonneg (by positivity) (add_nonneg (by positivity) ?_)
        split_ifs with hle
        · have hl1 : 0 ≤ Real.log (1 + K) := Real.log_nonneg (by linarith)
          have hl2 : Real.log (|ψ - α'| / B) ≤ 0 :=
            Real.log_nonpos (div_nonneg (abs_nonneg _) hB_pos.le) ((div_le_one hB_pos).2 hle)
          exact mul_nonneg (by positivity) (by linarith)
        · positivity
      have hle1 : greenPotential p φ α₀ β₀ w ≤
          ∫ ψ in Set.Ioc α₀ β₀, (4 * Real.pi)⁻¹ * G (ψ - α') := by
        rw [greenPotential_def, intervalIntegral.integral_of_le hαβ]
        exact setIntegral_mono_ae_restrict
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ).1 hint_gp)
          hG_shift_int.integrableOn h_ae
      have hle2 : ∫ ψ in Set.Ioc α₀ β₀, (4 * Real.pi)⁻¹ * G (ψ - α') ≤
          ∫ ψ, (4 * Real.pi)⁻¹ * G (ψ - α') :=
        setIntegral_le_integral hG_shift_int (ae_of_all _ hG_nonneg)
      have heval : ∫ ψ, (4 * Real.pi)⁻¹ * G (ψ - α') = (4 * Real.pi)⁻¹ * ∫ x, G x := by
        rw [integral_const_mul, MeasureTheory.integral_sub_right_eq_self]
      have hle_max : (4 * Real.pi)⁻¹ *
          (8 * Real.pi / Real.sqrt c₁ + 2 * (2 * Real.log (1 + K) + 4 + 2 * K)) ≤ A_bnd := by
        dsimp only [A_bnd]; rw [hallAngularBound, ← hδ₀]; exact le_max_right _ _
      calc greenPotential p φ α₀ β₀ w ≤ (4 * Real.pi)⁻¹ * ∫ x, G x := heval ▸ hle1.trans hle2
        _ ≤ (4 * Real.pi)⁻¹ *
            (8 * Real.pi / Real.sqrt c₁ + 2 * (2 * Real.log (1 + K) + 4 + 2 * K)) :=
          mul_le_mul_of_nonneg_left hG_val (by positivity)
        _ ≤ A_bnd := hle_max
  have hpot_0 : (2 * Real.pi)⁻¹ * (3 * δ₀) ≤ greenPotential p φ α₀ β₀ 0 := by
    have hpt : ∀ ψ ∈ Set.Icc α₀ β₀, (2 * Real.pi)⁻¹ ≤ φ ψ * TauCeti.planarGreenKernel (p ψ) 0 := by
      intro ψ hψ
      have hr_pos : 0 < ‖p ψ‖ := by
        rw [hp_eq_γ ψ hψ]; exact hδ₀_pos.trans (hnorm_ge (q ψ) (hq_mem ψ hψ))
      have hr_lt : ‖p ψ‖ < 1 := mem_ball_zero_iff.1 (hΓ_sub (hp_mem ψ hψ))
      have h1r_pos : 0 < 1 - ‖p ψ‖ := sub_pos.2 hr_lt
      rw [TauCeti.planarGreenKernel_def, TauCeti.planarNewtonianKernel_def,
        TauCeti.planarNewtonianKernel_def]
      simp only [zero_sub, norm_neg, mul_zero, sub_zero, norm_one, Real.log_one, mul_zero]
      have hlog : 1 - ‖p ψ‖ ≤ -Real.log ‖p ψ‖ := by linarith [Real.log_le_sub_one_of_pos hr_pos]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 Real.two_pi_pos.le))
        (inv_pos.2 h1r_pos).le
      calc (2 * Real.pi)⁻¹
          = (1 - ‖p ψ‖)⁻¹ * ((2 * Real.pi)⁻¹ * (1 - ‖p ψ‖)) := by
            field_simp [h1r_pos.ne', Real.two_pi_pos.ne']
        _ ≤ (1 - ‖p ψ‖)⁻¹ * ((2 * Real.pi)⁻¹ * (-Real.log ‖p ψ‖)) := hmul
        _ = φ ψ * (-(2 * Real.pi)⁻¹ * Real.log ‖p ψ‖) := by dsimp [φ]; ring
    have hint_gp := greenPotential_intervalIntegrable hαβ hΓ_sub hΓ_compact.isClosed
      hp_mem hp_meas hφ_meas hMφ_pos hφ_bounds ⟨mem_ball_self one_pos, h0⟩
    have hconst := intervalIntegral.integral_mono_on hαβ intervalIntegrable_const hint_gp hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, show β₀ - α₀ = 3 * δ₀ from by ring] at hconst
    linarith [greenPotential_def p φ α₀ β₀ 0]
  have hcomp := le_perronHarmonicMeasure_of_greenPotential hαβ hΓ_sub hΓ_compact hp_mem hp_meas
    hφ_meas hMφ_pos hφ_bounds hA_pos hgreen_le h0
  exact (mul_le_mul_of_nonneg_left hpot_0 (inv_nonneg.2 hA_pos.le)).trans hcomp

/-- **Hall's Continuum Harmonic Measure Lower Bound**: if `Γ ⊆ ball 0 1` is compact and misses
`0`, and `γ : [t₀, t₁] → Γ` is a continuous curve whose endpoints satisfy `d ≤ ‖γ t₀ - γ t₁‖`
(`0 < d`), then `perronHarmonicMeasure (ball 0 1 \ Γ) Γ 0 ≥ hallHarmonicMeasureConst d`. -/
theorem perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath
    {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_compact : IsCompact Γ)
    (h0 : (0 : ℂ) ∉ Γ) {γ : ℝ → ℂ} {t₀ t₁ d : ℝ} (ht : t₀ ≤ t₁) (hd : 0 < d)
    (hγ_cont : ContinuousOn γ (Set.Icc t₀ t₁))
    (hγ_mem : ∀ t ∈ Set.Icc t₀ t₁, γ t ∈ Γ) (hdist : d ≤ ‖γ t₀ - γ t₁‖) :
    hallHarmonicMeasureConst d ≤
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 := by
  let γ₀ : ℝ → ℂ := fun s ↦ γ (t₀ + s * (t₁ - t₀))
  have hγ₀_cont : ContinuousOn γ₀ (Set.Icc 0 1) :=
    hγ_cont.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun s hs ↦ ⟨by nlinarith [hs.1, sub_nonneg.2 ht], by nlinarith [hs.2, sub_nonneg.2 ht]⟩
  have hγ₀_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ₀ s ∈ Γ := fun s hs ↦
    hγ_mem _ ⟨by nlinarith [hs.1, sub_nonneg.2 ht], by nlinarith [hs.2, sub_nonneg.2 ht]⟩
  have hγ₀_dist : d ≤ ‖γ₀ 0 - γ₀ 1‖ := by simpa [γ₀] using hdist
  set δ₀ : ℝ := min d 1 / 4
  have hδ₀_pos : 0 < δ₀ := div_pos (lt_min hd one_pos) (by norm_num)
  by_cases hex : ∃ s₁ ∈ Set.Icc (0 : ℝ) 1, ∃ s₂ ∈ Set.Icc (0 : ℝ) 1,
      δ₀ ≤ |‖γ₀ s₁‖ - ‖γ₀ s₂‖|
  · obtain ⟨s₁, hs₁, s₂, hs₂, hsep⟩ := hex
    exact (min_le_left _ _).trans
      (hall_radial_case hΓ_sub hΓ_compact h0 hs₁ hs₂ hδ₀_pos hγ₀_cont hγ₀_mem hsep)
  · push Not at hex
    exact (min_le_right _ _).trans
      (hall_angular_case hΓ_sub hΓ_compact h0 rfl hδ₀_pos hγ₀_cont hγ₀_mem hγ₀_dist hex)

/-- `Path` specialization of `Complex.perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath`. -/
theorem perronHarmonicMeasure_ball_sdiff_ge_of_path
    {Γ : Set ℂ} (hΓ_sub : Γ ⊆ Metric.ball (0 : ℂ) 1) (hΓ_compact : IsCompact Γ)
    (h0 : (0 : ℂ) ∉ Γ) {w₀ w₁ : ℂ} (γ : Path w₀ w₁) {d : ℝ} (hd : 0 < d)
    (hγ_mem : Set.range γ ⊆ Γ) (hdist : d ≤ ‖w₀ - w₁‖) :
    hallHarmonicMeasureConst d ≤
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 := by
  let γ_ext : ℝ → ℂ := fun t ↦ γ (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hcont_proj : Continuous (Set.projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  refine perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath (γ := γ_ext) hΓ_sub hΓ_compact h0
    zero_le_one hd (γ.continuous.comp hcont_proj).continuousOn
    (fun t _ ↦ hγ_mem (Set.mem_range_self _)) ?_
  simpa [γ_ext, Path.source, Path.target] using hdist

end HallLowerBound

/-! ### 4. Boundary and Slit-Disc Witnesses -/

section Witnesses

/-- On the open unit disc, the Perron harmonic measure of the full boundary circle `sphere 0 1`
equals `1` at every interior point. -/
theorem perronHarmonicMeasure_ball_sphere_eq_one {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    perronHarmonicMeasure (Metric.ball (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) z = 1 := by
  refine le_antisymm (perronHarmonicMeasure_le_one _ _ _) ?_
  refine le_perronHarmonicMeasure_of_isPlanarSubharmonicOn isBounded_ball
    (isPlanarSubharmonicOn_const isOpen_ball 1) (fun _ _ ↦ le_rfl) (fun ζ hζ ↦ ?_) hz
  have hne : (𝓝[Metric.ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
  rw [frontier_ball (0 : ℂ) one_ne_zero] at hζ
  rw [Filter.limsup_const, Set.indicator_of_mem hζ]

/-- For any open bounded domain `U ⊆ ℂ`, the Perron harmonic measure of the empty set `∅`
vanishes everywhere. -/
theorem perronHarmonicMeasure_empty_eq_zero {U : Set ℂ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (z : ℂ) :
    perronHarmonicMeasure U ∅ z = 0 := by
  refine le_antisymm ?_ (perronHarmonicMeasure_nonneg U ∅ z)
  by_cases hz : z ∈ U
  · rw [perronHarmonicMeasure_eq_sSup hz hUb]
    refine csSup_le ⟨0, zero_mem_perronHarmonicMeasureFamily hUo z⟩ fun y hy ↦ ?_
    rw [mem_perronHarmonicMeasureFamily_iff] at hy; rcases hy with ⟨u, hu, hu1, hu_fr, rfl⟩
    exact hu.le_of_bddAbove_of_limsup_le hUo hUb ⟨1, by rintro _ ⟨w, hw, rfl⟩; exact hu1 w hw⟩
      (fun ζ hζ ↦ by simpa using hu_fr ζ hζ) z hz
  · rw [perronHarmonicMeasure_eq_zero_of_notMem hz]

private lemma slitSegment_subset_ball :
    (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (1 / 2 : ℝ) (3 / 4) ⊆ Metric.ball (0 : ℂ) 1 := by
  rintro _ ⟨t, ht, rfl⟩
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  linarith [ht.2]

private lemma zero_notMem_slitSegment :
    (0 : ℂ) ∉ (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (1 / 2 : ℝ) (3 / 4) := by
  rintro ⟨t, ht, heq⟩; have ht0 := Complex.ofReal_eq_zero.1 heq; linarith [ht.1]

/-- On the unit disc slit along the closed segment `[1/2, 3/4] ⊆ ℝ`, the Perron harmonic measure
at the origin is strictly between `0` and `1`. -/
theorem perronHarmonicMeasure_slit_disc_pos_and_lt_one :
    let Γ : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (1 / 2 : ℝ) (3 / 4)
    0 < perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 ∧
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 < 1 := by
  intro Γ
  have hΓ_comp : IsCompact Γ := isCompact_Icc.image continuous_ofReal
  have hpos : 0 < perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 :=
    (hallHarmonicMeasureConst_pos (d := 1 / 4) (by norm_num)).trans_le
      (perronHarmonicMeasure_ball_sdiff_ge_of_continuousPath slitSegment_subset_ball hΓ_comp
        zero_notMem_slitSegment (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) (by norm_num)
        continuous_ofReal.continuousOn (fun t ht ↦ ⟨t, ht, rfl⟩)
        (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; norm_num))
  let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ Γ
  have hUo : IsOpen U := isOpen_ball.sdiff hΓ_comp.isClosed
  have hUb : Bornology.IsBounded U := isBounded_ball.subset Set.sdiff_subset
  let h : ℂ → ℝ := fun w ↦ (Real.log 3 - Real.log ‖w - 2‖) / Real.log 2
  have hh_harm : InnerProductSpace.HarmonicOnNhd h U := fun w hw ↦ by
    have hw2 : w - 2 ≠ 0 := sub_ne_zero.2 fun heq ↦ by
      have hb := mem_ball_zero_iff.1 hw.1; rw [heq, norm_ofNat] at hb; norm_num at hb
    have hh_log := (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm hw2
    rw [show h = fun z ↦ (Real.log 2)⁻¹ * Real.log 3 + (-(Real.log 2)⁻¹) • Real.log ‖z - 2‖ from
      funext fun z ↦ by simp only [h, smul_eq_mul]; ring]
    exact (InnerProductSpace.harmonicAt_const ((Real.log 2)⁻¹ * Real.log 3)).add hh_log.const_smul
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : ℂ) 1) := by
    refine ContinuousOn.div_const (continuousOn_const.sub
      (ContinuousOn.log (continuous_id.sub continuous_const).norm.continuousOn
        fun w hw heq ↦ ?_)) _
    have hnorm : ‖w - 2‖ = 0 := heq; rw [norm_eq_zero, sub_eq_zero] at hnorm
    have hb := mem_closedBall_zero_iff.1 hw; rw [hnorm, norm_ofNat] at hb; norm_num at hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hω_le : perronHarmonicMeasure U Γ 0 ≤ h 0 := by
    rw [perronHarmonicMeasure_eq_sSup
      (⟨mem_ball_self one_pos, zero_notMem_slitSegment⟩ : (0 : ℂ) ∈ U) hUb]
    refine csSup_le ⟨0, zero_mem_perronHarmonicMeasureFamily hUo 0⟩ fun y hy ↦ ?_
    rw [mem_perronHarmonicMeasureFamily_iff] at hy; rcases hy with ⟨u, hu, hu1, hu_fr, rfl⟩
    have hdiff_sub : IsPlanarSubharmonicOn (u - h) U := hu.sub_harmonicOnNhd hh_harm
    have hdiff_bdd : BddAbove ((u - h) '' U) := by
      obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℂ) 1 |>.bddAbove_image hh_cont.neg
      refine ⟨1 + M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have := hu1 w hw; have := hM ⟨w, ball_subset_closedBall hw.1, rfl⟩
      simp only [Pi.sub_apply, Pi.neg_apply] at *; linarith
    have hdiff_fr : ∀ ζ ∈ frontier U, Filter.limsup (u - h) (𝓝[U] ζ) ≤ 0 := fun ζ hζ ↦ by
      have hneU : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζ.1
      have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) 1 :=
        closure_ball (0 : ℂ) one_ne_zero ▸ closure_mono Set.sdiff_subset hζ.1
      have hhtend : Filter.Tendsto h (𝓝[U] ζ) (𝓝 (h ζ)) := (hh_cont ζ hζ_cb).mono_left
        (nhdsWithin_mono ζ (Set.sdiff_subset.trans ball_subset_closedBall))
      have hbu_u : (𝓝[U] ζ).IsBoundedUnder (· ≤ ·) u := ⟨1, eventually_nhdsWithin_of_forall hu1⟩
      have hle_hz : Filter.limsup u (𝓝[U] ζ) ≤ h ζ := by
        rcases frontier_ball_sdiff_subset hΓ_comp.isClosed hζ with hζΓ | hζS
        · have hle1 : Filter.limsup u (𝓝[U] ζ) ≤ 1 := by
            simpa [Set.indicator_of_mem hζΓ] using hu_fr ζ hζ
          obtain ⟨t, ht, rfl⟩ := hζΓ
          have hnorm_pos : 0 < ‖(t : ℂ) - 2‖ := by
            rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            linarith [abs_pos.2 (by linarith [ht.2] : t - 2 ≠ 0)]
          have hnorm_le : ‖(t : ℂ) - 2‖ ≤ 3 / 2 := by
            rw [← Complex.ofReal_ofNat, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
              abs_of_neg (by linarith [ht.2])]; linarith [ht.1]
          have hh_ge : 1 ≤ h (t : ℂ) := by
            dsimp [h]; rw [le_div_iff₀ hlog2, one_mul, show Real.log 2 =
              Real.log 3 - Real.log (3 / 2) by rw [Real.log_div (by norm_num) (by norm_num)]; ring]
            linarith [Real.log_le_log hnorm_pos hnorm_le]
          exact hle1.trans hh_ge
        · have hζΓ : ζ ∉ Γ := fun hmem ↦ by
            have := mem_ball_zero_iff.1 (slitSegment_subset_ball hmem)
            have := mem_sphere_zero_iff_norm.1 hζS; linarith
          have hle0 : Filter.limsup u (𝓝[U] ζ) ≤ 0 := by
            simpa [Set.indicator_of_notMem hζΓ] using hu_fr ζ hζ
          have hnorm_le3 : ‖ζ - 2‖ ≤ 3 :=
            (norm_sub_le _ _).trans (by rw [mem_sphere_zero_iff_norm.1 hζS, norm_ofNat]; norm_num)
          have hnorm_pos : 0 < ‖ζ - 2‖ := by
            have h1 := norm_sub_norm_le (2 : ℂ) ζ
            rw [norm_sub_rev, norm_ofNat, mem_sphere_zero_iff_norm.1 hζS] at h1; linarith
          exact hle0.trans
            (div_nonneg (sub_nonneg.2 (Real.log_le_log hnorm_pos hnorm_le3)) hlog2.le)
      by_cases hcb : BddBelow {a : ℝ | ∀ᶠ w in 𝓝[U] ζ, (u - h) w ≤ a}
      · obtain ⟨M, hM⟩ := hdiff_bdd
        rw [Filter.limsup_le_iff hcb
          ⟨M, eventually_nhdsWithin_of_forall fun w hw ↦ hM ⟨w, hw, rfl⟩⟩]
        intro ε hε
        have hu_ev := eventually_lt_of_limsup_lt
          (hle_hz.trans_lt (lt_add_of_pos_right (h ζ) (half_pos hε))) hbu_u
        have hh_ev : ∀ᶠ w in 𝓝[U] ζ, h ζ - ε / 2 < h w :=
          (Metric.tendsto_nhds.1 hhtend (ε / 2) (half_pos hε)).mono fun w hw ↦ by
            rw [Real.dist_eq, abs_lt] at hw; linarith
        exact (hu_ev.and hh_ev).mono fun w ⟨huw, hhw⟩ ↦ by simp only [Pi.sub_apply]; linarith
      · rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hcb]
    simpa only [Pi.sub_apply, sub_nonpos] using hdiff_sub.le_of_bddAbove_of_limsup_le hUo hUb
      hdiff_bdd hdiff_fr 0 ⟨mem_ball_self one_pos, zero_notMem_slitSegment⟩
  have hh0_lt1 : h 0 < 1 := by
    dsimp [h]; rw [zero_sub, norm_neg, norm_ofNat, div_lt_one hlog2]
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4),
      show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
  exact ⟨hpos, hω_le.trans_lt hh0_lt1⟩

/-- Existential non-vacuity witness for Hall's harmonic measure lower bound. -/
theorem exists_hallHarmonicMeasure_witness :
    ∃ (Γ : Set ℂ), Γ ⊆ Metric.ball (0 : ℂ) 1 ∧ IsCompact Γ ∧ (0 : ℂ) ∉ Γ ∧
      0 < perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 ∧
      perronHarmonicMeasure (Metric.ball (0 : ℂ) 1 \ Γ) Γ 0 < 1 :=
  ⟨_, slitSegment_subset_ball, isCompact_Icc.image continuous_ofReal, zero_notMem_slitSegment,
    perronHarmonicMeasure_slit_disc_pos_and_lt_one.1,
    perronHarmonicMeasure_slit_disc_pos_and_lt_one.2⟩

end Witnesses

end Complex
