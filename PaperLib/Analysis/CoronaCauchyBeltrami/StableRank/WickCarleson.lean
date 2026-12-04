/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickDbar
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonMeasure

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Integral.Circle.LIntegral

/-!
# Disc Carleson Measures and Littlewood–Paley Energy Bounds

This module builds the Carleson-measure and Littlewood–Paley infrastructure on the open unit disc
$B(0, 1) \subset \mathbb{C}$ needed for Wick's real stabilization theorem:

1. **Polar Carleson pullback**: lifts nonnegative measurable weights $w : \mathbb{C} \to
   \mathbb{R}_{\ge 0}^\infty$ on $B(0, 1)$ to measures `discWeightMeasure w` on
   `UnitAddCircle × ℝ` and proves `isDoublingMeasureWith_μT` and polar Fubini.
2. **Carleson $L^2$ embedding**: proves the nontangential Poisson maximal bound on `UnitAddCircle`
   and deduces the holomorphic Carleson $L^2$ embedding from
   `MeasureTheory.lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one`.
3. **Littlewood–Paley energy & Carleson bound**: derives
   $\iint_{\mathbb{D}} (1 - |z|^2)|g'(z)|^2\, dA \le \pi \int_{\mathbb{T}} |g|^2\, dm$ via
   complex Green–Stokes and promotes it to a Carleson bound for $(1 - |z|^2)|f'(z)|^2$ via
   Möbius pullbacks.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickCarleson

open Complex.WickDbar

/-! ### Part 1: Doubling measure on `UnitAddCircle` and polar Carleson pullback -/

private lemma volume_eq_μT : (volume : Measure UnitAddCircle) = μT := by
  change (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1)
  simp [AddCircle.volume_eq_smul_haarAddCircle]

/-- Normalized Haar measure `μT` on `UnitAddCircle` is globally doubling with constant `2`. -/
theorem isDoublingMeasureWith_μT : MeasureTheory.IsDoublingMeasureWith 2 μT := by
  intro x r hr
  rw [← volume_eq_μT, AddCircle.volume_closedBall, AddCircle.volume_closedBall]
  have hle : min (1 : ℝ) (2 * (2 * r)) ≤ 2 * min (1 : ℝ) (2 * r) := by
    rcases le_total (1 : ℝ) (2 * r) with h | h
    · rw [min_eq_left (by linarith), min_eq_left h]; linarith
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith)
  calc ENNReal.ofReal (min (1 : ℝ) (2 * (2 * r)))
      ≤ ENNReal.ofReal (2 * min (1 : ℝ) (2 * r)) := ENNReal.ofReal_le_ofReal hle
    _ = ((2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (min (1 : ℝ) (2 * r)) := by
        rw [ENNReal.ofReal_mul zero_le_two]; simp

private lemma μT_ball_eq (x : UnitAddCircle) (r : ℝ) :
    μT (ball x r) = ENNReal.ofReal (min 1 (2 * r)) := by
  rw [← volume_eq_μT, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall]

private lemma μT_ball_le (x : UnitAddCircle) (r : ℝ) :
    μT (ball x r) ≤ ENNReal.ofReal (2 * r) := by
  rw [μT_ball_eq x r]
  exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

/-- Polar map sending `(t, h) ∈ UnitAddCircle × (0, 1)` to `(1 - h) e^{2π i t} ∈ B(0, 1)`. -/
def upperToDisc (p : UnitAddCircle × ℝ) : ℂ :=
  ((1 - p.2 : ℝ) : ℂ) * (AddCircle.toCircle p.1 : ℂ)

@[simp]
lemma upperToDisc_apply (t : UnitAddCircle) (h : ℝ) :
    upperToDisc (t, h) = ((1 - h : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ) := rfl

lemma norm_upperToDisc {t : UnitAddCircle} {h : ℝ} (hh : h ≤ 1) :
    ‖upperToDisc (t, h)‖ = 1 - h := by
  rw [upperToDisc_apply, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr hh)]

lemma upperToDisc_mem_ball {t : UnitAddCircle} {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    upperToDisc (t, h) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_upperToDisc h1.le]; linarith

lemma continuous_upperToDisc : Continuous upperToDisc :=
  (Complex.continuous_ofReal.comp (continuous_const.sub continuous_snd)).mul
    (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst))

/-- The measure on `UnitAddCircle × ℝ` corresponding to `w(z) dA(z)` on `ball 0 1` under
`upperToDisc`. -/
def discWeightMeasure (w : ℂ → ℝ≥0∞) : Measure (UnitAddCircle × ℝ) :=
  (μT.prod (volume.restrict (Ioo (0 : ℝ) 1))).withDensity
    (fun p ↦ ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p))

/-- A nonnegative measurable weight `w : ℂ → ℝ≥0∞` is a *disc Carleson weight* with constant
`A : ℝ≥0` if its polar pullback `discWeightMeasure w` is a Carleson measure on
`UnitAddCircle × ℝ` with constant `A` relative to `μT`. -/
def IsDiscCarlesonWith (A : ℝ≥0) (w : ℂ → ℝ≥0∞) : Prop :=
  MeasureTheory.IsCarlesonMeasureWith A μT (discWeightMeasure w)

private lemma lintegral_Ioo_circle_eq (g : ℂ → ℝ≥0∞) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.circleLIntegral g 0 ρ =
      ENNReal.ofReal (2 * Real.pi * ρ) *
        ∫⁻ t : UnitAddCircle, g ((ρ : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT := by
  rw [TauCeti.circleLIntegral_eq_lintegral_Ioc g 0 ρ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  have hscale :
      (∫⁻ θ in Ioc (-Real.pi) Real.pi, g (circleMap 0 ρ θ)) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ t : UnitAddCircle, g ((ρ : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μT := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [← volume_eq_μT, ← UnitAddCircle.lintegral_preimage (-1 / 2)]
    rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    have himg : (fun x : ℝ ↦ 2 * Real.pi * x) ⁻¹' Ioc (-Real.pi) Real.pi =
        Ioc (-1 / 2) (1 / 2) := by
      ext x; simp only [mem_preimage, mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> nlinarith [Real.pi_pos]
    let φ : ℝ → ℝ≥0∞ := (Ioc (-Real.pi) Real.pi).indicator (fun θ ↦ g (circleMap 0 ρ θ))
    have hind : ∀ x : ℝ, φ (2 * Real.pi * x) =
        (Ioc (-1 / 2 : ℝ) (1 / 2)).indicator
          (fun a : ℝ ↦ g ((ρ : ℂ) * (AddCircle.toCircle (a : UnitAddCircle) : ℂ))) x := by
      intro x
      by_cases hx : x ∈ Ioc (-1 / 2 : ℝ) (1 / 2)
      · have hx' : 2 * Real.pi * x ∈ Ioc (-Real.pi) Real.pi := by
          rw [← himg] at hx; exact hx
        simp only [φ, indicator_of_mem hx', indicator_of_mem hx]
        congr 1
        simp only [circleMap, zero_add, AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp]
      · have hx' : 2 * Real.pi * x ∉ Ioc (-Real.pi) Real.pi := by
          rw [← himg] at hx; exact hx
        simp only [φ, indicator_of_notMem hx', indicator_of_notMem hx]
    rw [← lintegral_indicator measurableSet_Ioc]
    have hmul : ∫⁻ x, φ (2 * Real.pi * x) = ENNReal.ofReal |(2 * Real.pi)⁻¹| * ∫⁻ θ, φ θ := by
      have heq := MeasureTheory.lintegral_map_equiv φ
        (MeasurableEquiv.mulLeft₀ (2 * Real.pi) h2pi.ne') (μ := volume)
      have hmap : Measure.map (MeasurableEquiv.mulLeft₀ (2 * Real.pi) h2pi.ne') volume =
          ENNReal.ofReal |(2 * Real.pi)⁻¹| • volume := by
        simpa [MeasurableEquiv.coe_mulLeft₀] using Real.map_volume_mul_left h2pi.ne'
      rw [hmap, lintegral_smul_measure, smul_eq_mul] at heq
      simpa [MeasurableEquiv.coe_mulLeft₀] using heq.symm
    simp_rw [hind] at hmul
    rw [lintegral_indicator measurableSet_Ioc] at hmul
    rw [abs_of_pos (inv_pos.mpr h2pi), ENNReal.ofReal_inv_of_pos h2pi] at hmul
    change ∫⁻ θ, φ θ = _
    calc ∫⁻ θ, φ θ
        = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ, φ θ) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr h2pi).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ a : ℝ in Ioc (-1 / 2) (1 / 2),
              g ((ρ : ℂ) * (AddCircle.toCircle (a : UnitAddCircle) : ℂ)) := by
          rw [hmul]
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hρ.le, mul_comm ρ (2 * Real.pi)]

/-- Polar Fubini identity connecting integration on `ball 0 1` against `w` with integration against
`discWeightMeasure w` on `UnitAddCircle × ℝ`. -/
theorem lintegral_ball_eq_lintegral_discWeightMeasure {g w : ℂ → ℝ≥0∞}
    (hg : Measurable g) (hw : Measurable w) :
    ∫⁻ z in ball (0 : ℂ) 1, g z * w z =
      ∫⁻ p, g (upperToDisc p) ∂(discWeightMeasure w) := by
  have hdens_meas : Measurable (fun p : UnitAddCircle × ℝ ↦
      ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_const.sub continuous_snd)).measurable).mul
      (hw.comp continuous_upperToDisc.measurable)
  rw [discWeightMeasure]
  have hwd := lintegral_withDensity_eq_lintegral_mul (μT.prod (volume.restrict (Ioo (0 : ℝ) 1)))
    hdens_meas (hg.comp continuous_upperToDisc.measurable)
  change _ = ∫⁻ p, (g ∘ upperToDisc) p ∂_
  rw [hwd]
  have hprod_meas : Measurable (fun p : UnitAddCircle × ℝ ↦
      (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p)) * g (upperToDisc p)) :=
    hdens_meas.mul (hg.comp continuous_upperToDisc.measurable)
  change _ = ∫⁻ p, (fun q ↦ (ENNReal.ofReal (2 * Real.pi * (1 - q.2)) * w (upperToDisc q)) *
      g (upperToDisc q)) p ∂(μT.prod (volume.restrict (Ioo (0 : ℝ) 1)))
  rw [lintegral_prod_symm _ hprod_meas.aemeasurable]
  have hswap :
      (∫⁻ h in Ioo (0 : ℝ) 1,
        ∫⁻ t : UnitAddCircle,
          ENNReal.ofReal (2 * Real.pi * (1 - h)) * w (upperToDisc (t, h)) *
            g (upperToDisc (t, h)) ∂μT) =
      ∫⁻ ρ in Ioo (0 : ℝ) 1,
        ENNReal.ofReal (2 * Real.pi * ρ) *
          ∫⁻ t : UnitAddCircle,
            (g ((ρ : ℂ) * (AddCircle.toCircle t : ℂ)) *
              w ((ρ : ℂ) * (AddCircle.toCircle t : ℂ))) ∂μT := by
    have hinner : ∀ h : ℝ,
        (∫⁻ t : UnitAddCircle,
          ENNReal.ofReal (2 * Real.pi * (1 - h)) * w (upperToDisc (t, h)) *
            g (upperToDisc (t, h)) ∂μT) =
        ENNReal.ofReal (2 * Real.pi * (1 - h)) *
          ∫⁻ t : UnitAddCircle,
            (g (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)) *
              w (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ))) ∂μT := fun h ↦ by
      have hrewrite : (fun t : UnitAddCircle ↦
          ENNReal.ofReal (2 * Real.pi * (1 - h)) * w (upperToDisc (t, h)) *
            g (upperToDisc (t, h))) =
          fun t ↦ ENNReal.ofReal (2 * Real.pi * (1 - h)) *
            (g (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ)) *
              w (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle t : ℂ))) := by
        ext t; simp only [upperToDisc_apply]; ring
      rw [hrewrite, lintegral_const_mul]
      exact (hg.mul hw).comp (continuous_const.mul
        (continuous_subtype_val.comp AddCircle.continuous_toCircle)).measurable
    simp_rw [hinner]
    let Φ : ℝ → ℝ≥0∞ := fun ρ ↦
      ENNReal.ofReal (2 * Real.pi * ρ) *
        ∫⁻ t : UnitAddCircle,
          (g ((ρ : ℂ) * (AddCircle.toCircle t : ℂ)) *
            w ((ρ : ℂ) * (AddCircle.toCircle t : ℂ))) ∂μT
    change ∫⁻ h in Ioo (0 : ℝ) 1, Φ (1 - h) = ∫⁻ ρ in Ioo (0 : ℝ) 1, Φ ρ
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    have hsub : ∫⁻ h, (Ioo (0 : ℝ) 1).indicator Φ (1 - h) =
        ∫⁻ ρ, (Ioo (0 : ℝ) 1).indicator Φ ρ :=
      MeasureTheory.lintegral_sub_left_eq_self ((Ioo (0 : ℝ) 1).indicator Φ) (1 : ℝ)
    rw [← hsub]
    refine lintegral_congr fun h ↦ ?_
    by_cases hh : h ∈ Ioo (0 : ℝ) 1
    · have hh' : 1 - h ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hh.2], by linarith [hh.1]⟩
      rw [indicator_of_mem hh, indicator_of_mem hh']
    · have hh' : 1 - h ∉ Ioo (0 : ℝ) 1 := fun ⟨a, b⟩ ↦ hh ⟨by linarith, by linarith⟩
      rw [indicator_of_notMem hh, indicator_of_notMem hh']
  rw [hswap]
  have hball :
      ∫⁻ z in ball (0 : ℂ) 1, g z * w z =
        ∫⁻ ρ in Ioi (0 : ℝ), TauCeti.circleLIntegral
          ((ball (0 : ℂ) 1).indicator (fun z ↦ g z * w z)) 0 ρ := by
    rw [← lintegral_indicator measurableSet_ball,
      ← TauCeti.lintegral_circleLIntegral_eq_lintegral _ 0]
    exact (hg.mul hw).indicator measurableSet_ball
  rw [hball]
  have hsplit :
      ∫⁻ ρ in Ioi (0 : ℝ), TauCeti.circleLIntegral
        ((ball (0 : ℂ) 1).indicator (fun z ↦ g z * w z)) 0 ρ =
      ∫⁻ ρ in Ioo (0 : ℝ) 1, TauCeti.circleLIntegral (fun z ↦ g z * w z) 0 ρ := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ0 : 0 < ρ
    · by_cases hρ1 : ρ < 1
      · have hmemIoo : ρ ∈ Ioo (0 : ℝ) 1 := ⟨hρ0, hρ1⟩
        rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_mem hmemIoo,
          TauCeti.circleLIntegral_eq_lintegral_Ioc _ 0 ρ (-Real.pi),
          TauCeti.circleLIntegral_eq_lintegral_Ioc _ 0 ρ (-Real.pi)]
        congr 1
        refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        have hmem : circleMap 0 ρ θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
        rw [indicator_of_mem hmem]
      · have hnotIoo : ρ ∉ Ioo (0 : ℝ) 1 := fun h ↦ hρ1 h.2
        rw [indicator_of_mem (mem_Ioi.mpr hρ0), indicator_of_notMem hnotIoo,
          TauCeti.circleLIntegral_eq_lintegral_Ioc _ 0 ρ (-Real.pi)]
        have h0 : ∀ θ, (ball (0 : ℂ) 1).indicator (fun z ↦ g z * w z) (circleMap 0 ρ θ) = 0 :=
          fun θ ↦ indicator_of_notMem (by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1) _
        simp [h0]
    · have hnotIoi : ρ ∉ Ioi (0 : ℝ) := hρ0
      have hnotIoo : ρ ∉ Ioo (0 : ℝ) 1 := fun h ↦ hρ0 h.1
      rw [indicator_of_notMem hnotIoi, indicator_of_notMem hnotIoo]
  rw [hsplit]
  exact setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦
    lintegral_Ioo_circle_eq (fun z ↦ g z * w z) hρ.1

/-- Helper to verify `IsDiscCarlesonWith A w` directly from Carleson tent integrals. -/
lemma isDiscCarlesonWith_of_tent_le {A : ℝ≥0} {w : ℂ → ℝ≥0∞}
    (htent : ∀ (c : UnitAddCircle) {r : ℝ}, 0 < r →
      ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
        ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p) ∂(μT.prod volume) ≤
          (A : ℝ≥0∞) * μT (ball c r)) :
    IsDiscCarlesonWith A w := by
  refine ⟨?_, fun c r hr ↦ ?_⟩
  · rw [discWeightMeasure, withDensity_apply _ (MeasurableSet.univ.prod measurableSet_Iic)]
    have hempty : Iic (0 : ℝ) ∩ Ioo (0 : ℝ) 1 = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
      intro ⟨h1, h2, _⟩; linarith
    have hzero : (μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) (univ ×ˢ Iic (0 : ℝ)) = 0 := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Iic, hempty, measure_empty,
        mul_zero]
    rw [Measure.restrict_eq_zero.mpr hzero, lintegral_zero_measure]
  · rw [carlesonTent_def, discWeightMeasure,
      withDensity_apply _ (isOpen_ball.measurableSet.prod measurableSet_Ioo)]
    have hrest :
        (μT.prod (volume.restrict (Ioo (0 : ℝ) 1))).restrict (ball c r ×ˢ Ioo 0 r) =
          (μT.prod volume).restrict (ball c r ×ˢ Ioo 0 (min r 1)) := by
      rw [← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioo,
        Ioo_inter_Ioo, max_self, Measure.prod_restrict]
    rw [hrest]
    exact htent c hr

/-! ### Part 2: Nontangential Poisson maximal bound and Carleson $L^2$ embedding -/

private lemma poissonKernel_unit_le {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) ≤
      2 * (1 - r) / ((1 - r) ^ 2 + dist s t ^ 2) := by
  set h : ℝ := 1 - r
  have hh_pos : 0 < h := sub_pos.mpr hr1
  have hr_pos : 0 < r := by linarith
  have hnum : ‖(AddCircle.toCircle s : ℂ) - 0‖ ^ 2 -
      ‖(r : ℂ) * (AddCircle.toCircle t : ℂ) - 0‖ ^ 2 = (1 + r) * h := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr_pos.le]
    dsimp [h]; ring
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (s - t)
  set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = s - t := by
    rw [← hu]
    change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist s t := by
    rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; simp [v]
  have hsin_ge : 2 * |v| ≤ |Real.sin (Real.pi * v)| := by
    have h1 := Real.mul_le_sin (x := Real.pi * |v|) (by positivity)
      (by nlinarith [Real.pi_pos, abs_sub_round u])
    rw [show 2 / Real.pi * (Real.pi * |v|) = 2 * |v| by field_simp [Real.pi_ne_zero]] at h1
    rcases le_or_gt 0 v with hv0 | hv0
    · rw [abs_of_nonneg hv0] at h1 ⊢; exact h1.trans (le_abs_self _)
    · rw [abs_of_neg hv0] at h1 ⊢
      rw [show Real.pi * -v = -(Real.pi * v) by ring, Real.sin_neg] at h1
      linarith [neg_le_abs (Real.sin (Real.pi * v))]
  have hden_eq : ‖(AddCircle.toCircle s : ℂ) - 0 -
      ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ ^ 2 =
      h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    rw [sub_zero, sub_zero, show (AddCircle.toCircle s : ℂ) - (r : ℂ) * (AddCircle.toCircle t : ℂ) =
        (AddCircle.toCircle t : ℂ) * ((AddCircle.toCircle (s - t) : ℂ) - (r : ℂ)) by
      rw [mul_sub, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel,
        mul_comm (AddCircle.toCircle t : ℂ)], norm_mul, Circle.norm_coe, one_mul, ← hv_coe,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
    have h2 := Real.cos_two_mul' (Real.pi * v)
    rw [show 2 * (Real.pi * v) = 2 * Real.pi * v by ring] at h2
    dsimp [h]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * v),
      Real.cos_sq_add_sin_sq (Real.pi * v), h2]
  have hsq : 4 * dist s t ^ 2 ≤ Real.sin (Real.pi * v) ^ 2 := by
    rw [← hv_abs, ← sq_abs (Real.sin (Real.pi * v))]
    nlinarith [hsin_ge, abs_nonneg v]
  rw [poissonKernel_def, hnum, hden_eq]
  have hden_ge : h ^ 2 + dist s t ^ 2 ≤ h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2 := by
    have : 2 * Real.sin (Real.pi * v) ^ 2 ≤ 4 * r * Real.sin (Real.pi * v) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (Real.pi * v))]
    nlinarith
  have hden_pos : 0 < h ^ 2 + dist s t ^ 2 := by positivity
  calc (1 + r) * h / (h ^ 2 + 4 * r * Real.sin (Real.pi * v) ^ 2)
      ≤ (1 + r) * h / (h ^ 2 + dist s t ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    _ ≤ 2 * h / (h ^ 2 + dist s t ^ 2) :=
        div_le_div_of_nonneg_right (by nlinarith) hden_pos.le

private lemma poissonKernel_unit_le_four {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2)
    (t s : UnitAddCircle) :
    poissonKernel 0 ((r : ℂ) * (AddCircle.toCircle t : ℂ)) (AddCircle.toCircle s : ℂ) ≤ 4 := by
  rw [poissonKernel_def]
  have hnum : ‖(AddCircle.toCircle s : ℂ) - 0‖ ^ 2 -
      ‖(r : ℂ) * (AddCircle.toCircle t : ℂ) - 0‖ ^ 2 ≤ 1 := by
    rw [sub_zero, sub_zero, Circle.norm_coe, one_pow, norm_mul, Circle.norm_coe, mul_one,
      Complex.norm_of_nonneg hr0]
    nlinarith
  have hden : (1 / 2 : ℝ) ≤ ‖(AddCircle.toCircle s : ℂ) - 0 -
      ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ := by
    rw [sub_zero, sub_zero]
    have h1 := norm_sub_norm_le (AddCircle.toCircle s : ℂ) ((r : ℂ) * (AddCircle.toCircle t : ℂ))
    rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0] at h1
    linarith
  have hden_sq : (1 / 4 : ℝ) ≤ ‖(AddCircle.toCircle s : ℂ) - 0 -
      ((r : ℂ) * (AddCircle.toCircle t : ℂ) - 0)‖ ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma nontangentialMaximalFunction_poisson_le {f : UnitAddCircle → ℂ} (hf : Continuous f)
    {u : UnitAddCircle × ℝ → ℂ}
    (hu : ∀ y h, 0 < h → h < 1 →
      ‖u (y, h)‖ ≤ ∫ s : UnitAddCircle,
        poissonKernel 0 (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ))
          (AddCircle.toCircle s : ℂ) * ‖f s‖ ∂μT)
    (hu0 : ∀ y h, 1 ≤ h → u (y, h) = 0) (x : UnitAddCircle) :
    MeasureTheory.nontangentialMaximalFunction 1 u x ≤
      20 * TauCeti.uncenteredMaximalFunction μT f x := by
  refine MeasureTheory.nontangentialMaximalFunction_le fun p hp ↦ ?_
  rw [MeasureTheory.mem_nontangentialCone_iff, one_mul] at hp
  rcases p with ⟨y, h⟩
  dsimp only at hp
  have hh0 : 0 < h := hp.1
  rcases le_or_gt 1 h with hge | hlt
  · rw [hu0 y h hge, eNorm_zero]; exact bot_le
  set M := TauCeti.uncenteredMaximalFunction μT f x
  have havg_le : ∀ ρ : ℝ, dist x y < ρ →
      ∫⁻ s in ball y ρ, ‖f s‖ₑ ∂μT ≤ ENNReal.ofReal (2 * ρ) * M := by
    intro ρ hρ
    have hpos : 0 < ρ := (dist_nonneg).trans_lt hρ
    have hmem : x ∈ ball y ρ := by simpa [mem_ball] using hρ
    have h1 : ⨍⁻ s in ball y ρ, ‖f s‖ₑ ∂μT ≤ M :=
      TauCeti.setLAverage_le_uncenteredMaximalFunction μT f hmem
    have hfin : μT (ball y ρ) ≠ ∞ := measure_ne_top μT _
    calc ∫⁻ s in ball y ρ, ‖f s‖ₑ ∂μT
        = μT (ball y ρ) * ⨍⁻ s in ball y ρ, ‖f s‖ₑ ∂μT := by
          rw [setLAverage_eq, ENNReal.mul_div_cancel (by
            rw [μT_ball_eq y ρ]
            exact (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one (by linarith))).ne') hfin]
      _ ≤ ENNReal.ofReal (2 * ρ) * M := mul_le_mul' (μT_ball_le y ρ) h1
  -- Lift the real integral bound to `lintegral`.
  have hnorm_le : ‖u (y, h)‖ₑ ≤
      ∫⁻ s : UnitAddCircle,
        ENNReal.ofReal (poissonKernel 0 (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ))
          (AddCircle.toCircle s : ℂ)) * ‖f s‖ₑ ∂μT := by
    have hball : ((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ) ∈ ball (0 : ℂ) 1 :=
      upperToDisc_mem_ball hh0 hlt
    have hP_cont : Continuous (fun s : UnitAddCircle ↦
        poissonKernel 0 (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ))
          (AddCircle.toCircle s : ℂ)) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := upperToDisc (y, h))
        (s := sphere 0 1) fun hEq ↦ (mem_ball_zero_iff.mp hball).ne
          (mem_sphere_zero_iff_norm.mp hEq)).comp_continuous
        (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
          rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    have hP_nn : ∀ s : UnitAddCircle, 0 ≤ poissonKernel 0
        (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ)) (AddCircle.toCircle s : ℂ) := fun s ↦
      TauCeti.poissonKernel_nonneg
        (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hball).le)
    have hint : Integrable (fun s : UnitAddCircle ↦
        poissonKernel 0 (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ))
          (AddCircle.toCircle s : ℂ) * ‖f s‖) μT :=
      (hP_cont.mul hf.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hu y h hh0 hlt)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun s ↦ mul_nonneg (hP_nn s) (norm_nonneg _))]
    refine lintegral_mono fun s ↦ ?_
    rw [ENNReal.ofReal_mul (hP_nn s), ofReal_norm]
  refine hnorm_le.trans ?_
  have hdist_le_half : ∀ a b : UnitAddCircle, dist a b ≤ 1 / 2 := fun a b ↦ by
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (a - b)
    rw [dist_eq_norm, ← hw, AddCircle.norm_eq]
    simpa only [inv_one, one_mul, mul_one] using abs_sub_round w
  -- Case split on `h ≥ 1/2` vs `h < 1/2`.
  rcases le_or_gt (1 / 2 : ℝ) h with hbig | hsmall
  · have hP4 : ∀ s, ENNReal.ofReal (poissonKernel 0
        (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ)) (AddCircle.toCircle s : ℂ)) ≤ 4 :=
      fun s ↦ by
        calc ENNReal.ofReal _ ≤ ENNReal.ofReal 4 :=
              ENNReal.ofReal_le_ofReal (poissonKernel_unit_le_four (by linarith) (by linarith) y s)
          _ = 4 := by simp
    have hball_univ : ball y 1 = univ := by
      ext s; simp only [mem_ball, mem_univ, iff_true]
      exact (hdist_le_half s y).trans_lt (by norm_num)
    calc ∫⁻ s, ENNReal.ofReal (poissonKernel 0 _ _) * ‖f s‖ₑ ∂μT
        ≤ ∫⁻ s, 4 * ‖f s‖ₑ ∂μT := lintegral_mono fun s ↦ mul_le_mul_left (hP4 s) _
      _ = 4 * ∫⁻ s, ‖f s‖ₑ ∂μT := lintegral_const_mul _ hf.eNorm.measurable
      _ = 4 * ∫⁻ s in ball y 1, ‖f s‖ₑ ∂μT := by rw [hball_univ, Measure.restrict_univ]
      _ ≤ 4 * (ENNReal.ofReal (2 * 1) * M) :=
          mul_le_mul_right (havg_le 1 (by rw [dist_comm]; exact hp.2.trans hlt)) _
      _ = 8 * M := by rw [← mul_assoc]; norm_num
      _ ≤ 20 * M := mul_le_mul_left (by norm_num) M
  · -- Small height `0 < h < 1/2`: finite dyadic decomposition around `y`.
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / h)
    have h2N : 1 < (2 : ℝ) ^ N * h := by
      have hpow : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
      have hgt : 1 / h < (2 : ℝ) ^ N := hN.trans hpow
      rwa [div_lt_iff₀ hh0] at hgt
    let B : ℕ → Set UnitAddCircle := fun k ↦ ball y ((2 : ℝ) ^ k * h)
    let A : ℕ → Set UnitAddCircle := fun k ↦ B (k + 1) \ B k
    have hcov_n : ∀ n : ℕ, B n ⊆ B 0 ∪ ⋃ k ∈ Finset.range n, A k := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro s hs
        by_cases hsn : s ∈ B n
        · rcases ih hsn with h0 | hU
          · exact Or.inl h0
          · rcases mem_iUnion₂.mp hU with ⟨k, hk, hAk⟩
            exact Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
              (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hAk⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hs, hsn⟩)
    have hcov : (univ : Set UnitAddCircle) ⊆ B 0 ∪ ⋃ k ∈ Finset.range N, A k := by
      refine Subset.trans ?_ (hcov_n N)
      intro s _
      exact (hdist_le_half s y).trans_lt ((by norm_num : (1 / 2 : ℝ) < 1).trans h2N)
    let F : UnitAddCircle → ℝ≥0∞ := fun s ↦
      ENNReal.ofReal (poissonKernel 0 (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ))
        (AddCircle.toCircle s : ℂ)) * ‖f s‖ₑ
    have hbiUnion_le : ∀ S : Finset ℕ,
        ∫⁻ s in ⋃ k ∈ S, A k, F s ∂μT ≤ ∑ k ∈ S, ∫⁻ s in A k, F s ∂μT := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a S ha ih =>
        simp only [Finset.mem_cons, Set.iUnion_iUnion_eq_or_left, Finset.sum_cons]
        exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
    have hsplit : ∫⁻ s, F s ∂μT ≤
        (∫⁻ s in B 0, F s ∂μT) + ∑ k ∈ Finset.range N, ∫⁻ s in A k, F s ∂μT := by
      calc ∫⁻ s, F s ∂μT
          = ∫⁻ s in univ, F s ∂μT := by rw [Measure.restrict_univ]
        _ ≤ ∫⁻ s in B 0 ∪ ⋃ k ∈ Finset.range N, A k, F s ∂μT := lintegral_mono_set hcov
        _ ≤ (∫⁻ s in B 0, F s ∂μT) + ∫⁻ s in ⋃ k ∈ Finset.range N, A k, F s ∂μT :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ s in B 0, F s ∂μT) + ∑ k ∈ Finset.range N, ∫⁻ s in A k, F s ∂μT :=
            add_le_add_right (hbiUnion_le (Finset.range N)) _
    have hB0 : ∫⁻ s in B 0, F s ∂μT ≤ 4 * M := by
      have hP0 : ∀ s, ENNReal.ofReal (poissonKernel 0
            (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ)) (AddCircle.toCircle s : ℂ)) ≤
          ENNReal.ofReal (2 / h) := fun s ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := poissonKernel_unit_le (r := 1 - h) (by linarith) (by linarith) y s
        rw [show 1 - (1 - h) = h by ring] at h1
        refine h1.trans ?_
        have hden : h ^ 2 ≤ h ^ 2 + dist s y ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        calc 2 * h / (h ^ 2 + dist s y ^ 2) ≤ 2 * h / h ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 2 / h := by field_simp [hh0.ne']
      calc ∫⁻ s in B 0, F s ∂μT
          ≤ ∫⁻ s in B 0, ENNReal.ofReal (2 / h) * ‖f s‖ₑ ∂μT :=
            lintegral_mono fun s ↦ mul_le_mul_left (hP0 s) _
        _ = ENNReal.ofReal (2 / h) * ∫⁻ s in ball y h, ‖f s‖ₑ ∂μT := by
            simp only [B, pow_zero, one_mul]
            exact lintegral_const_mul _ hf.eNorm.measurable
        _ ≤ ENNReal.ofReal (2 / h) * (ENNReal.ofReal (2 * h) * M) :=
            mul_le_mul_right (havg_le h (by rw [dist_comm]; exact hp.2)) _
        _ = 4 * M := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            have : 2 / h * (2 * h) = 4 := by field_simp [hh0.ne']; ring
            rw [this]; norm_num
    have hAk : ∀ k : ℕ, ∫⁻ s in A k, F s ∂μT ≤ ENNReal.ofReal (8 / (2 : ℝ) ^ k) * M := by
      intro k
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      have h22k_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) := pow_pos zero_lt_two (2 * k)
      have hPA : ∀ s ∈ A k, ENNReal.ofReal (poissonKernel 0
            (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ)) (AddCircle.toCircle s : ℂ)) ≤
          ENNReal.ofReal (2 / ((2 : ℝ) ^ (2 * k) * h)) := by
        intro s hs
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := poissonKernel_unit_le (r := 1 - h) (by linarith) (by linarith) y s
        rw [show 1 - (1 - h) = h by ring] at h1
        have hge : (2 : ℝ) ^ k * h ≤ dist s y := by
          have := hs.2; simp only [B, mem_ball, not_lt] at this; exact this
        have hden : ((2 : ℝ) ^ k * h) ^ 2 ≤ h ^ 2 + dist s y ^ 2 := by
          have hsq : ((2 : ℝ) ^ k * h) ^ 2 ≤ dist s y ^ 2 := by
            nlinarith [dist_nonneg (x := s) (y := y), mul_pos h2k_pos hh0]
          linarith [sq_nonneg h]
        refine h1.trans ?_
        calc 2 * h / (h ^ 2 + dist s y ^ 2)
            ≤ 2 * h / ((2 : ℝ) ^ k * h) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = 2 / ((2 : ℝ) ^ (2 * k) * h) := by
              rw [mul_pow, ← pow_mul, mul_comm k 2]
              field_simp [hh0.ne', h22k_pos.ne']
      calc ∫⁻ s in A k, F s ∂μT
          ≤ ∫⁻ s in A k, ENNReal.ofReal (2 / ((2 : ℝ) ^ (2 * k) * h)) * ‖f s‖ₑ ∂μT :=
            setLIntegral_mono_ae (hf.eNorm.measurable.const_mul _).aemeasurable
              (.of_forall fun s hs ↦ mul_le_mul_left (hPA s hs) _)
        _ ≤ ∫⁻ s in B (k + 1), ENNReal.ofReal (2 / ((2 : ℝ) ^ (2 * k) * h)) * ‖f s‖ₑ ∂μT :=
            lintegral_mono_set sdiff_subset
        _ = ENNReal.ofReal (2 / ((2 : ℝ) ^ (2 * k) * h)) * ∫⁻ s in B (k + 1), ‖f s‖ₑ ∂μT :=
            lintegral_const_mul _ hf.eNorm.measurable
        _ ≤ ENNReal.ofReal (2 / ((2 : ℝ) ^ (2 * k) * h)) *
              (ENNReal.ofReal (2 * ((2 : ℝ) ^ (k + 1) * h)) * M) := by
            refine mul_le_mul_right (havg_le ((2 : ℝ) ^ (k + 1) * h) ?_) _
            have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
            rw [dist_comm]
            calc dist y x < h := hp.2
              _ ≤ (2 : ℝ) ^ (k + 1) * h := le_mul_of_one_le_left hh0.le hpow
        _ = ENNReal.ofReal (8 / (2 : ℝ) ^ k) * M := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [pow_succ, show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by
              rw [two_mul, pow_add]]
            field_simp [hh0.ne', h2k_pos.ne']
            ring
    have hsum_geom : (∑ k ∈ Finset.range N, (8 / (2 : ℝ) ^ k)) ≤ 16 := by
      have h1 : ∑ k ∈ Finset.range N, (8 / (2 : ℝ) ^ k) =
          8 * ∑ k ∈ Finset.range N, ((1 / 2 : ℝ) ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_div_pow, div_eq_mul_inv, one_div]
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
      have hsimp : 8 * (((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1)) = 16 * (1 - (1 / 2 : ℝ) ^ N) := by
        ring
      rw [hsimp]; linarith
    calc ∫⁻ s, F s ∂μT
        ≤ 4 * M + ∑ k ∈ Finset.range N, (ENNReal.ofReal (8 / (2 : ℝ) ^ k) * M) :=
          hsplit.trans (add_le_add hB0 (Finset.sum_le_sum fun k _ ↦ hAk k))
      _ = 4 * M + (∑ k ∈ Finset.range N, ENNReal.ofReal (8 / (2 : ℝ) ^ k)) * M := by
          rw [Finset.sum_mul]
      _ = 4 * M + ENNReal.ofReal (∑ k ∈ Finset.range N, (8 / (2 : ℝ) ^ k)) * M := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity]
      _ ≤ 4 * M + ENNReal.ofReal 16 * M :=
          add_le_add_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hsum_geom) M) _
      _ = 20 * M := by
          rw [show ENNReal.ofReal 16 = (16 : ℝ≥0∞) by norm_num, ← add_mul]; norm_num

/-- Universal numerical constant in the holomorphic Carleson $L^2$ embedding on `ball 0 1`. -/
def carlesonL2Const : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ 6 * 20 ^ 2 * ENNReal.ofReal (2 * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6

lemma carlesonL2Const_ne_top : carlesonL2Const ≠ ∞ := by
  dsimp [carlesonL2Const]; finiteness

private lemma measurable_indicator_of_continuousOn_isOpen {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {s : Set α} (hs : IsOpen s)
    {g : α → ℝ≥0∞} (hg : ContinuousOn g s) :
    Measurable (s.indicator g) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  by_cases h0 : (0 : ℝ≥0∞) ∈ U
  · have hpre : s.indicator g ⁻¹' U = (s ∩ g ⁻¹' U) ∪ sᶜ := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact (hg.isOpen_inter_preimage hs hU).measurableSet.union hs.measurableSet.compl
  · have hpre : s.indicator g ⁻¹' U = s ∩ g ⁻¹' U := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    rw [hpre]
    exact (hg.isOpen_inter_preimage hs hU).measurableSet

/-- **Holomorphic Carleson $L^2$ embedding on `ball 0 1`**: for any disc Carleson weight `w`
with constant `A` and any holomorphic `F` on `ball 0 R` (`1 < R`),
`∫⁻_{B(0,1)} ‖F z‖ₑ ^ 2 * w z ≤ A * carlesonL2Const * ∫⁻_𝕋 ‖F‖ₑ ^ 2`. -/
theorem carleson_L2_embedding {A : ℝ≥0} {w : ℂ → ℝ≥0∞} (hw_meas : Measurable w)
    (hw : IsDiscCarlesonWith A w) {R : ℝ} (hR : 1 < R) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) R)) :
    ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ ^ 2 * w z ≤
      (A : ℝ≥0∞) * carlesonL2Const *
        ∫⁻ t : UnitAddCircle, ‖F (AddCircle.toCircle t : ℂ)‖ₑ ^ 2 ∂μT := by
  have hF_cl : DiffContOnCl ℂ F (ball (0 : ℂ) 1) := by
    refine ⟨hF.mono (ball_subset_ball hR.le), ?_⟩
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hF.continuousOn.mono (closedBall_subset_ball hR)
  let f : UnitAddCircle → ℂ := fun t ↦ F (AddCircle.toCircle t : ℂ)
  have hf_cont : Continuous f :=
    (hF.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous
      (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun _ ↦ by
        rw [mem_closedBall_zero_iff, Circle.norm_coe]
  let u : UnitAddCircle × ℝ → ℂ := fun p ↦
    if 0 < p.2 ∧ p.2 < 1 then F (upperToDisc p) else 0
  have hset : ∀ᵐ p ∂(discWeightMeasure w), p.2 ∈ Ioo (0 : ℝ) 1 := by
    rw [discWeightMeasure]
    refine (withDensity_absolutelyContinuous _ _) ?_
    have hcompl : (μT.prod (volume.restrict (Ioo (0 : ℝ) 1)))
        ((univ ×ˢ Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [show ((univ : Set UnitAddCircle) ×ˢ Ioo (0 : ℝ) 1)ᶜ =
          univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ by ext ⟨_, _⟩; simp]
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo.compl,
        compl_inter_self, measure_empty, mul_zero]
    exact mem_ae_iff.mpr (measure_mono_null (fun p hp ↦ by simpa using hp) hcompl)
  have hF_ind : Measurable ((ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ ‖F z‖ₑ ^ 2)) := by
    have heq : (ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ ‖F z‖ₑ ^ 2) =
        fun z ↦ ((ball (0 : ℂ) 1).indicator (fun z : ℂ ↦ ‖F z‖ₑ) z) ^ 2 := by
      ext z; by_cases hz : z ∈ ball (0 : ℂ) 1 <;> simp [hz]
    rw [heq]
    exact (measurable_indicator_of_continuousOn_isOpen isOpen_ball
      (hF.continuousOn.mono (ball_subset_ball hR.le)).eNorm).pow_const 2
  have hlhs_eq :
      ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ ^ 2 * w z =
        ∫⁻ p, ‖u p‖ₑ ^ (2 : ℝ) ∂(discWeightMeasure w) := by
    have h1 : ∫⁻ z in ball (0 : ℂ) 1, ‖F z‖ₑ ^ 2 * w z =
        ∫⁻ z in ball (0 : ℂ) 1,
          (ball (0 : ℂ) 1).indicator (fun z ↦ ‖F z‖ₑ ^ 2) z * w z :=
      setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by rw [indicator_of_mem hz]
    rw [h1, lintegral_ball_eq_lintegral_discWeightMeasure hF_ind hw_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hset] with p hp
    rw [indicator_of_mem (upperToDisc_mem_ball hp.1 hp.2)]
    simp only [u, hp.1, hp.2, and_self, ↓reduceIte]
    norm_cast
  have hu_meas : AEMeasurable (fun p : UnitAddCircle × ℝ ↦ ‖u p‖ₑ) (discWeightMeasure w) := by
    have hcont_u : ContinuousOn (fun p : UnitAddCircle × ℝ ↦ ‖F (upperToDisc p)‖ₑ)
        (univ ×ˢ Ioo (0 : ℝ) 1) :=
      (hF.continuousOn.mono (ball_subset_ball hR.le)).eNorm.comp continuous_upperToDisc.continuousOn
        fun p hp ↦ upperToDisc_mem_ball hp.2.1 hp.2.2
    have heq : (fun p : UnitAddCircle × ℝ ↦ ‖u p‖ₑ) =
        ((univ : Set UnitAddCircle) ×ˢ Ioo (0 : ℝ) 1).indicator
          (fun p ↦ ‖F (upperToDisc p)‖ₑ) := by
      ext ⟨y, h⟩
      by_cases hh : 0 < h ∧ h < 1 <;> simp [u, hh]
    rw [heq]
    exact (measurable_indicator_of_continuousOn_isOpen (isOpen_univ.prod isOpen_Ioo)
      hcont_u).aemeasurable
  have hu_pois : ∀ y h, 0 < h → h < 1 →
      ‖u (y, h)‖ ≤ ∫ s : UnitAddCircle,
        poissonKernel 0 (((1 - h : ℝ) : ℂ) * (AddCircle.toCircle y : ℂ))
          (AddCircle.toCircle s : ℂ) * ‖f s‖ ∂μT := by
    intro y h h0 h1
    have hz : upperToDisc (y, h) ∈ ball (0 : ℂ) 1 := upperToDisc_mem_ball h0 h1
    have hrep := hF_cl.circleAverage_poissonKernel_smul hz
    have havg := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (poissonKernel 0 (upperToDisc (y, h)) • F) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at havg
    have hu_eq' : u (y, h) = ∫ s : UnitAddCircle,
        poissonKernel 0 (upperToDisc (y, h)) (AddCircle.toCircle s : ℂ) • f s ∂μT := by
      simp only [u, h0, h1, and_self, ↓reduceIte]
      rw [← hrep, ← havg]; rfl
    rw [hu_eq']
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (TauCeti.poissonKernel_nonneg
      (by simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hz).le))]
    rfl
  have hu_zero : ∀ y h, 1 ≤ h → u (y, h) = 0 := fun y h hge ↦ by
    simp [u, not_lt.mpr hge]
  have hM2 := isDoublingMeasureWith_μT.lintegral_rpow_uncenteredMaximalFunction_ennreal_le
    (g := fun t ↦ ‖f t‖ₑ) hf_cont.eNorm.measurable.aemeasurable (p := 2) (by norm_num)
  rw [TauCeti.uncenteredMaximalFunction_enorm μT f] at hM2
  rw [hlhs_eq]
  calc ∫⁻ p, ‖u p‖ₑ ^ (2 : ℝ) ∂(discWeightMeasure w)
      ≤ (A : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x, MeasureTheory.nontangentialMaximalFunction 1 u x ^ (2 : ℝ) ∂μT :=
        MeasureTheory.lintegral_rpow_le_carleson_mul_nontangentialMaximalFunction_one
          isDoublingMeasureWith_μT hw hu_meas (by norm_num)
    _ ≤ (A : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          ∫⁻ x, (20 * TauCeti.uncenteredMaximalFunction μT f x) ^ (2 : ℝ) ∂μT :=
        mul_le_mul_right (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
          (nontangentialMaximalFunction_poisson_le hf_cont hu_pois hu_zero x) (by norm_num)) _
    _ = (A : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          (20 ^ (2 : ℝ) * ∫⁻ x, TauCeti.uncenteredMaximalFunction μT f x ^ (2 : ℝ) ∂μT) := by
        have hmul : (fun x ↦ (20 * TauCeti.uncenteredMaximalFunction μT f x) ^ (2 : ℝ)) =
            fun x ↦ 20 ^ (2 : ℝ) * TauCeti.uncenteredMaximalFunction μT f x ^ (2 : ℝ) := by
          ext x; exact ENNReal.mul_rpow_of_nonneg 20 _ (by norm_num)
        rw [hmul, lintegral_const_mul _
          ((TauCeti.measurable_uncenteredMaximalFunction μT f).pow_const 2)]
    _ ≤ (A : ℝ≥0∞) * (2 : ℝ≥0∞) ^ 6 *
          (20 ^ (2 : ℝ) * (ENNReal.ofReal (2 * 2 ^ (2 : ℝ) / (2 - 1)) * (2 : ℝ≥0∞) ^ 6 *
            ∫⁻ t, ‖f t‖ₑ ^ (2 : ℝ) ∂μT)) :=
        mul_le_mul_right (mul_le_mul_right hM2 _) _
    _ = (A : ℝ≥0∞) * carlesonL2Const * ∫⁻ t, ‖f t‖ₑ ^ 2 ∂μT := by
        have hpow : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ (2 : ℕ) := fun x ↦ ENNReal.rpow_two x
        simp_rw [hpow]
        dsimp [carlesonL2Const]
        ring

/-! ### Part 3: Green–Stokes Littlewood–Paley energy and Möbius Carleson bound -/

private lemma exists_global_c1_ext {R : ℝ} (hR : 1 < R) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ 1 H (ball (0 : ℂ) R)) :
    ∃ Hc : ℂ → ℂ, ContDiff ℝ 1 Hc ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Hc z = H z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv Hc z 1 =
        TauCeti.conjWirtingerDeriv H z 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.wirtingerDeriv Hc z 1 =
        TauCeti.wirtingerDeriv H z 1) := by
  set r₁ : ℝ := (1 + R) / 2
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  let bump : ContDiffBump (0 : ℝ) := ⟨1, r₁ ^ 2, zero_lt_one, by nlinarith⟩
  let χ : ℂ → ℝ := fun z ↦ bump (‖z‖ ^ 2)
  have hsq_c1 : ContDiff ℝ 1 (fun z : ℂ ↦ ‖z‖ ^ 2) := by
    have hsq_eq : (fun z : ℂ ↦ ‖z‖ ^ 2) = fun z ↦
        Complex.reCLM z * Complex.reCLM z + Complex.imCLM z * Complex.imCLM z :=
      funext fun z ↦ by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
    rw [hsq_eq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hχ_c1 : ContDiff ℝ 1 χ := (bump.contDiff (n := 1)).comp hsq_c1
  let Hc : ℂ → ℂ := fun z ↦ (χ z : ℂ) * H z
  have hHc_eq : ∀ z ∈ closedBall (0 : ℂ) 1, Hc z = H z := fun z hz ↦ by
    have hz1 : ‖z‖ ^ 2 ∈ closedBall (0 : ℝ) 1 := by
      rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)]
      have h := mem_closedBall_zero_iff.mp hz
      nlinarith [norm_nonneg z]
    simp [Hc, χ, bump.one_of_mem_closedBall hz1]
  have hHc_c1 : ContDiff ℝ 1 Hc := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · exact (Complex.ofRealCLM.contDiff.comp hχ_c1).contDiffAt.mul
        ((hH z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    · have hnot : ‖z‖ ^ 2 ∉ tsupport (bump : ℝ → ℝ) := fun hmem ↦ by
        rw [bump.tsupport_eq, mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)] at hmem
        have hlt : ‖z‖ < R := by nlinarith [norm_nonneg z]
        exact hz (mem_ball_zero_iff.mpr hlt)
      have hopen : IsOpen ((fun w : ℂ ↦ ‖w‖ ^ 2) ⁻¹' (tsupport (bump : ℝ → ℝ))ᶜ) :=
        (isClosed_tsupport (bump : ℝ → ℝ)).isOpen_compl.preimage hsq_c1.continuous
      have h0 : Hc =ᶠ[𝓝 z] 0 := by
        filter_upwards [hopen.mem_nhds hnot] with w hw
        simp [Hc, χ, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  refine ⟨Hc, hHc_c1, hHc_eq, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hev : Hc =ᶠ[𝓝 z] H :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        hHc_eq w (ball_subset_closedBall hw)
    rw [TauCeti.conjWirtingerDeriv_apply, TauCeti.conjWirtingerDeriv_apply, hev.fderiv_eq]
  · have hev : Hc =ᶠ[𝓝 z] H :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        hHc_eq w (ball_subset_closedBall hw)
    rw [TauCeti.wirtingerDeriv_apply, TauCeti.wirtingerDeriv_apply, hev.fderiv_eq]

/-- Complex Green–Stokes on `ball 0 1` for a `C¹` function on `ball 0 R` (`1 < R`). -/
theorem green_ball_conjWirtinger {R : ℝ} (hR : 1 < R) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ 1 H (ball (0 : ℂ) R)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ * H (circleMap 0 1 θ)) =
      (2 * Complex.I) * ∫ z in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv H z 1 := by
  obtain ⟨Hc, hHc, hHc_eq, hHc_dbar, _⟩ := exists_global_c1_ext hR hH
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi)
  have hclosed : circleMap 0 1 0 = circleMap 0 1 (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 1) 0).symm
  have hgreen := (PaperLib.Green.green_ac_complex Real.two_pi_pos hac hclosed hHc).2.2
  simp only [smul_eq_mul] at hgreen
  have hbd : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ * Hc (circleMap 0 1 θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap 0 1) θ * H (circleMap 0 1 θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hHc_eq _ (by rw [mem_closedBall_zero_iff, norm_circleMap_zero]; norm_num)]
  have harea : (∫ z : ℂ, (TauCeti.Green.windingWeight (circleMap 0 1) 0 (2 * Real.pi) z : ℂ) *
        TauCeti.conjWirtingerDeriv Hc z 1) =
      ∫ z in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv H z 1 := by
    have hfun : (fun z : ℂ ↦
          (TauCeti.Green.windingWeight (circleMap 0 1) 0 (2 * Real.pi) z : ℂ) *
            TauCeti.conjWirtingerDeriv Hc z 1) =
        (ball (0 : ℂ) 1).indicator (fun z ↦ TauCeti.conjWirtingerDeriv H z 1) := by
      funext z
      rw [TauCeti.Green.Examples.windingWeight_circleMap zero_lt_one]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz, hHc_dbar z hz]
      · simp [hz]
    rw [hfun, integral_indicator measurableSet_ball]
  rw [hbd, harea] at hgreen
  exact hgreen

/-- Conjugate-complex Green–Stokes on `ball 0 1` for a `C¹` function on `ball 0 R` (`1 < R`). -/
theorem green_ball_wirtinger {R : ℝ} (hR : 1 < R) {H : ℂ → ℂ}
    (hH : ContDiffOn ℝ 1 H (ball (0 : ℂ) R)) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap 0 1) θ) * H (circleMap 0 1 θ)) =
      -(2 * Complex.I) * ∫ z in ball (0 : ℂ) 1, TauCeti.wirtingerDeriv H z 1 := by
  obtain ⟨Hc, hHc, hHc_eq, _, hHc_dz⟩ := exists_global_c1_ext hR hH
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi)
  have hclosed : circleMap 0 1 0 = circleMap 0 1 (2 * Real.pi) := by
    simpa using ((periodic_circleMap 0 1) 0).symm
  have hgreen := (PaperLib.Green.green_ac_conj Real.two_pi_pos hac hclosed hHc).2.2
  simp only [smul_eq_mul] at hgreen
  have hbd : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (deriv (circleMap 0 1) θ) * Hc (circleMap 0 1 θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), conj (deriv (circleMap 0 1) θ) * H (circleMap 0 1 θ) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [hHc_eq _ (by rw [mem_closedBall_zero_iff, norm_circleMap_zero]; norm_num)]
  have harea : (∫ z : ℂ, (TauCeti.Green.windingWeight (circleMap 0 1) 0 (2 * Real.pi) z : ℂ) *
        TauCeti.wirtingerDeriv Hc z 1) =
      ∫ z in ball (0 : ℂ) 1, TauCeti.wirtingerDeriv H z 1 := by
    have hfun : (fun z : ℂ ↦
          (TauCeti.Green.windingWeight (circleMap 0 1) 0 (2 * Real.pi) z : ℂ) *
            TauCeti.wirtingerDeriv Hc z 1) =
        (ball (0 : ℂ) 1).indicator (fun z ↦ TauCeti.wirtingerDeriv H z 1) := by
      funext z
      rw [TauCeti.Green.Examples.windingWeight_circleMap zero_lt_one]
      by_cases hz : z ∈ ball (0 : ℂ) 1
      · simp [hz, hHc_dz z hz]
      · simp [hz]
    rw [hfun, integral_indicator measurableSet_ball]
  rw [hbd, harea] at hgreen
  exact hgreen

/-- Holomorphic `∂_z` Wirtinger derivative evaluated at `1`. -/
lemma wirtingerDeriv_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.wirtingerDeriv g z 1 = deriv g z := by
  have hf := (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : fderiv ℝ g z 1 = deriv g z := by
    rw [hf]; change (1 : ℂ) * deriv g z = deriv g z; exact one_mul _
  have hI : fderiv ℝ g z (Complex.I * 1) = Complex.I * deriv g z := by
    rw [hf]; change (Complex.I * 1) * deriv g z = Complex.I * deriv g z; rw [mul_one]
  rw [TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, h1, hI, ← mul_assoc, Complex.I_mul_I]
  ring

/-- Antiholomorphic `∂_{\bar z}` Wirtinger derivative of `conj ∘ g` evaluated at `1`. -/
lemma conjWirtingerDeriv_conj_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ conj (g w)) z 1 = conj (deriv g z) := by
  have hf : fderiv ℝ (fun w ↦ conj (g w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ) :=
    (Complex.conjCLE.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  have h1 : fderiv ℝ (fun w ↦ conj (g w)) z 1 = conj (deriv g z) := by
    rw [hf]; change conj ((1 : ℂ) * deriv g z) = conj (deriv g z); rw [one_mul]
  have hI : fderiv ℝ (fun w ↦ conj (g w)) z (Complex.I * 1) = -Complex.I * conj (deriv g z) := by
    rw [hf]; change conj ((Complex.I * 1) * deriv g z) = -Complex.I * conj (deriv g z)
    rw [mul_one, map_mul, Complex.conj_I]
  rw [TauCeti.conjWirtingerDeriv_apply]
  simp only [smul_eq_mul, h1, hI]
  calc (2 : ℂ)⁻¹ * (conj (deriv g z) + Complex.I * (-Complex.I * conj (deriv g z)))
      = (2 : ℂ)⁻¹ * (conj (deriv g z) - (Complex.I * Complex.I) * conj (deriv g z)) := by ring
    _ = conj (deriv g z) := by rw [Complex.I_mul_I]; ring

/-- Antiholomorphic `∂_z` Wirtinger derivative of `conj ∘ g` vanishes. -/
lemma wirtingerDeriv_conj_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ conj (g w)) z 1 = 0 := by
  have hf : fderiv ℝ (fun w ↦ conj (g w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ) :=
    (Complex.conjCLE.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)).fderiv
  have h1 : fderiv ℝ (fun w ↦ conj (g w)) z 1 = conj (deriv g z) := by
    rw [hf]; change conj ((1 : ℂ) * deriv g z) = conj (deriv g z); rw [one_mul]
  have hI : fderiv ℝ (fun w ↦ conj (g w)) z (Complex.I * 1) = -Complex.I * conj (deriv g z) := by
    rw [hf]; change conj ((Complex.I * 1) * deriv g z) = -Complex.I * conj (deriv g z)
    rw [mul_one, map_mul, Complex.conj_I]
  rw [TauCeti.wirtingerDeriv_apply]
  simp only [smul_eq_mul, h1, hI]
  calc (2 : ℂ)⁻¹ * (conj (deriv g z) - Complex.I * (-Complex.I * conj (deriv g z)))
      = (2 : ℂ)⁻¹ * (conj (deriv g z) + (Complex.I * Complex.I) * conj (deriv g z)) := by ring
    _ = 0 := by rw [Complex.I_mul_I]; ring

/-- Product rule for `∂_{\bar z}` evaluated at `1`. -/
lemma conjWirtingerDeriv_mul_one {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ u w * v w) z 1 =
      TauCeti.conjWirtingerDeriv u z 1 * v z + u z * TauCeti.conjWirtingerDeriv v z 1 := by
  have h := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_fun_mul hu hv)
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  rw [h]; ring

/-- Product rule for `∂_z` evaluated at `1`. -/
lemma wirtingerDeriv_mul_one {u v : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) :
    TauCeti.wirtingerDeriv (fun w ↦ u w * v w) z 1 =
      TauCeti.wirtingerDeriv u z 1 * v z + u z * TauCeti.wirtingerDeriv v z 1 := by
  have h := TauCeti.wirtingerDeriv_smul_apply hu hv (1 : ℂ)
  simp only [smul_eq_mul] at h
  rw [h, add_comm]

/-- **Exact Littlewood–Paley Green–Stokes identity on the unit disc**: for any holomorphic `g` on
`ball 0 R` (`1 < R`), the sum of the Littlewood–Paley energy and the area `L²` norm equals
`π * ∫ t, ‖g (toCircle t)‖ ^ 2 ∂μT`. -/
theorem integral_one_sub_norm_sq_mul_deriv_sq_add_norm_sq_eq {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    (∫ z in ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2) +
      (∫ z in ball (0 : ℂ) 1, ‖g z‖ ^ 2) =
      Real.pi * ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT := by
  have hg_c1 : ContDiffOn ℝ 1 g (ball (0 : ℂ) R) :=
    ((hg.contDiffOn isOpen_ball).of_le le_top).restrict_scalars ℝ
  have hgd_holo : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) R) := hg.deriv isOpen_ball
  have hgd_c1 : ContDiffOn ℝ 1 (deriv g) (ball (0 : ℂ) R) :=
    ((hgd_holo.contDiffOn isOpen_ball).of_le le_top).restrict_scalars ℝ
  have hcg_c1 : ContDiffOn ℝ 1 (fun z ↦ conj (g z)) (ball (0 : ℂ) R) :=
    Complex.conjCLE.contDiff.comp_contDiffOn hg_c1
  have h1z_c1 : ContDiffOn ℝ 1 (fun z : ℂ ↦ 1 - z * conj z) (ball (0 : ℂ) R) :=
    contDiffOn_const.sub (contDiffOn_id.mul Complex.conjCLE.contDiff.contDiffOn)
  -- Field 1: `H₁(z) = (1 - z * conj z) * deriv g z * conj (g z)`, vanishing on `sphere 0 1`.
  let H₁ : ℂ → ℂ := fun z ↦ (1 - z * conj z) * deriv g z * conj (g z)
  have hH₁_c1 : ContDiffOn ℝ 1 H₁ (ball (0 : ℂ) R) := (h1z_c1.mul hgd_c1).mul hcg_c1
  have hgreen₁ := green_ball_conjWirtinger hR hH₁_c1
  have hbd₁ : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 1) θ * H₁ (circleMap 0 1 θ)) = 0 := by
    have h0 : ∀ θ : ℝ, deriv (circleMap 0 1) θ * H₁ (circleMap 0 1 θ) = 0 := fun θ ↦ by
      have hn : circleMap 0 1 θ * conj (circleMap 0 1 θ) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_zero]; norm_num
      simp [H₁, hn]
    rw [intervalIntegral.integral_congr fun θ _ ↦ h0 θ, intervalIntegral.integral_zero]
  rw [hbd₁] at hgreen₁
  have h2I_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hint₁_eq : (∫ z in ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv H₁ z 1) = 0 :=
    (mul_eq_zero.mp hgreen₁.symm).resolve_left h2I_ne
  have hdbar₁ : ∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv H₁ z 1 =
      (((1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 : ℝ) : ℂ) - z * deriv g z * conj (g z) := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz
    have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hzR)
    have hgdz : DifferentiableAt ℂ (deriv g) z :=
      hgd_holo.differentiableAt (isOpen_ball.mem_nhds hzR)
    have h1z_d : DifferentiableAt ℝ (fun w : ℂ ↦ 1 - w * conj w) z :=
      ((h1z_c1 z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt one_ne_zero
    have hcg_d : DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
      ((hcg_c1 z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt one_ne_zero
    have hd1z : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ 1 - w * conj w) z 1 = -z := by
      have hsub := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1)
        (TauCeti.conjWirtingerDeriv_sub (differentiableAt_const (x := z) (1 : ℂ))
          (differentiableAt_id.mul Complex.conjCLE.differentiableAt))
      have hc0 : TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z 1 = 0 := by simp
      change TauCeti.conjWirtingerDeriv ((fun _ : ℂ ↦ (1 : ℂ)) - id * ⇑Complex.conjCLE) z 1 = -z
      rw [hsub]
      change TauCeti.conjWirtingerDeriv (fun _ : ℂ ↦ (1 : ℂ)) z 1 -
          TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ w * conj w) z 1 = -z
      rw [hc0, zero_sub, conjWirtingerDeriv_mul_one (u := fun w ↦ w) (v := fun w ↦ conj w)
        differentiableAt_id Complex.conjCLE.differentiableAt]
      have hid0 : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ w) z 1 = 0 := by simp
      have hcj1 : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ conj w) z 1 = 1 := by
        simpa using conjWirtingerDeriv_conj_holo (differentiableAt_id (x := z))
      rw [hid0, hcj1]; ring
    have hgd0 : TauCeti.conjWirtingerDeriv (deriv g) z 1 = 0 := by
      simp [hgdz.conjWirtingerDeriv_eq_zero]
    have hmul1 := conjWirtingerDeriv_mul_one (u := fun w ↦ (1 - w * conj w) * deriv g w)
      (v := fun w ↦ conj (g w)) (h1z_d.mul (hgdz.restrictScalars ℝ)) hcg_d
    have hmul2 := conjWirtingerDeriv_mul_one (u := fun w ↦ 1 - w * conj w)
      (v := deriv g) h1z_d (hgdz.restrictScalars ℝ)
    change TauCeti.conjWirtingerDeriv (fun w ↦ ((1 - w * conj w) * deriv g w) * conj (g w)) z 1 = _
    rw [hmul1, hmul2, hd1z, hgd0, conjWirtingerDeriv_conj_holo hgz]
    have hzz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hgg : deriv g z * conj (deriv g z) = ((‖deriv g z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hzz, mul_assoc, hgg]; push_cast; ring
  -- Field 2: `H₂(z) = z * g z * conj (g z)`.
  let H₂ : ℂ → ℂ := fun z ↦ z * g z * conj (g z)
  have hH₂_c1 : ContDiffOn ℝ 1 H₂ (ball (0 : ℂ) R) := (contDiffOn_id.mul hg_c1).mul hcg_c1
  have hgreen₂ := green_ball_wirtinger hR hH₂_c1
  have hbd₂ : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        conj (deriv (circleMap 0 1) θ) * H₂ (circleMap 0 1 θ)) =
      -(2 * Real.pi * Complex.I) *
        ((∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT : ℝ) : ℂ) := by
    have hpt : ∀ θ : ℝ, conj (deriv (circleMap 0 1) θ) * H₂ (circleMap 0 1 θ) =
        (-Complex.I) * ((‖g (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ) := fun θ ↦ by
      rw [deriv_circleMap, map_mul, Complex.conj_I]
      have h1 : conj (circleMap 0 1 θ) * circleMap 0 1 θ = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_circleMap_zero]; norm_num
      have h2 : g (circleMap 0 1 θ) * conj (g (circleMap 0 1 θ)) =
          ((‖g (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      dsimp only [H₂]
      calc conj (circleMap 0 1 θ) * -Complex.I *
            (circleMap 0 1 θ * g (circleMap 0 1 θ) * conj (g (circleMap 0 1 θ)))
          = (-Complex.I) * (conj (circleMap 0 1 θ) * circleMap 0 1 θ) *
              (g (circleMap 0 1 θ) * conj (g (circleMap 0 1 θ))) := by ring
        _ = (-Complex.I) * ((‖g (circleMap 0 1 θ)‖ ^ 2 : ℝ) : ℂ) := by rw [h1, h2, mul_one]
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have havg := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun z ↦ ‖g z‖ ^ 2) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at havg
    rw [havg, Real.circleAverage_def, smul_eq_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    push_cast; field_simp [h2pi]
  rw [hbd₂] at hgreen₂
  have hint₂_eq : (∫ z in ball (0 : ℂ) 1, TauCeti.wirtingerDeriv H₂ z 1) =
      ((Real.pi * ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT : ℝ) : ℂ) := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr h2I_ne)
    rw [← hgreen₂]; push_cast; ring
  have hdz₂ : ∀ z ∈ ball (0 : ℂ) 1, TauCeti.wirtingerDeriv H₂ z 1 =
      ((‖g z‖ ^ 2 : ℝ) : ℂ) + z * deriv g z * conj (g z) := by
    intro z hz
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz
    have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hzR)
    have hcg_d : DifferentiableAt ℝ (fun w ↦ conj (g w)) z :=
      ((hcg_c1 z hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt one_ne_zero
    have hmul1 := wirtingerDeriv_mul_one (u := fun w ↦ w * g w) (v := fun w ↦ conj (g w))
      (differentiableAt_id.mul (hgz.restrictScalars ℝ)) hcg_d
    have hmul2 := wirtingerDeriv_mul_one (u := fun w ↦ w) (v := g)
      differentiableAt_id (hgz.restrictScalars ℝ)
    have hid1 : TauCeti.wirtingerDeriv (fun w : ℂ ↦ w) z 1 = 1 := by
      have h := wirtingerDeriv_holo (g := fun w : ℂ ↦ w) (differentiableAt_id (x := z))
      simp only [deriv_id''] at h; exact h
    change TauCeti.wirtingerDeriv (fun w ↦ (w * g w) * conj (g w)) z 1 = _
    rw [hmul1, hmul2, hid1, wirtingerDeriv_holo hgz, wirtingerDeriv_conj_holo hgz]
    have hgg : g z * conj (g z) = ((‖g z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_zero, add_zero, one_mul, add_mul, hgg]
  -- Combine both Green identities and take real parts.
  set RHS : ℝ := Real.pi * ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
  have hint_c1 : IntegrableOn (fun z : ℂ ↦ (((1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 : ℝ) : ℂ) -
      z * deriv g z * conj (g z)) (ball (0 : ℂ) 1) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set
      ball_subset_closedBall
    refine (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
        ((hgd_holo.continuousOn.mono hsub).norm.pow 2))).sub ?_
    exact (continuousOn_id.mul (hgd_holo.continuousOn.mono hsub)).mul
      (Complex.continuous_conj.comp_continuousOn (hg.continuousOn.mono hsub))
  have hint_c2 : IntegrableOn (fun z : ℂ ↦ ((‖g z‖ ^ 2 : ℝ) : ℂ) +
      z * deriv g z * conj (g z)) (ball (0 : ℂ) 1) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_).mono_set
      ball_subset_closedBall
    refine (Complex.continuous_ofReal.comp_continuousOn
      ((hg.continuousOn.mono hsub).norm.pow 2)).add ?_
    exact (continuousOn_id.mul (hgd_holo.continuousOn.mono hsub)).mul
      (Complex.continuous_conj.comp_continuousOn (hg.continuousOn.mono hsub))
  have h1 : (∫ z in ball (0 : ℂ) 1, (((1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 : ℝ) : ℂ) -
      z * deriv g z * conj (g z)) = 0 := by
    rw [← setIntegral_congr_fun measurableSet_ball hdbar₁]; exact hint₁_eq
  have h2 : (∫ z in ball (0 : ℂ) 1, ((‖g z‖ ^ 2 : ℝ) : ℂ) +
      z * deriv g z * conj (g z)) = (RHS : ℂ) := by
    rw [← setIntegral_congr_fun measurableSet_ball hdz₂]; exact hint₂_eq
  have hint_t1 : IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2) (ball (0 : ℂ) 1) :=
    (((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
      ((hgd_holo.continuousOn.mono hsub).norm.pow 2)).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hint_t2 : IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ 2) (ball (0 : ℂ) 1) :=
    (((hg.continuousOn.mono hsub).norm.pow 2).integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have hsum : ∫ z in ball (0 : ℂ) 1, ((1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 + ‖g z‖ ^ 2) = RHS := by
    apply Complex.ofReal_injective
    have hof := Complex.ofRealCLM.integral_comp_comm (hint_t1.add hint_t2)
    simp only [Pi.add_apply, Complex.ofRealCLM_apply] at hof
    rw [← hof]
    calc (∫ z in ball (0 : ℂ) 1, (((1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 + ‖g z‖ ^ 2 : ℝ) : ℂ))
        = ∫ z in ball (0 : ℂ) 1, ((((1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 : ℝ) : ℂ) -
            z * deriv g z * conj (g z)) +
            (((‖g z‖ ^ 2 : ℝ) : ℂ) + z * deriv g z * conj (g z)) :=
          setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by push_cast; ring
      _ = (RHS : ℂ) := by rw [integral_add hint_c1 hint_c2, h1, h2, zero_add]
  rw [← integral_add hint_t1 hint_t2]; exact hsum

/-- **Littlewood–Paley energy inequality on the unit disc**: for any holomorphic `g` on
`ball 0 R` (`1 < R`),
`∫ z in ball 0 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 ≤ π * ∫ t, ‖g (toCircle t)‖ ^ 2 ∂μT`. -/
theorem integral_one_sub_norm_sq_mul_deriv_sq_le {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    ∫ z in ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 ≤
      Real.pi * ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT := by
  have hreal := integral_one_sub_norm_sq_mul_deriv_sq_add_norm_sq_eq hR hg
  have hnn : 0 ≤ ∫ z in ball (0 : ℂ) 1, ‖g z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
  linarith

/-- **Area $L^2$ bound from boundary $L^2$ norm**: for any holomorphic `g` on `ball 0 R`
(`1 < R`), `∫ z in ball 0 1, ‖g z‖ ^ 2 ≤ π * ∫ t, ‖g (toCircle t)‖ ^ 2 ∂μT`. -/
theorem integral_norm_sq_le {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) R)) :
    ∫ z in ball (0 : ℂ) 1, ‖g z‖ ^ 2 ≤
      Real.pi * ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT := by
  have hreal := integral_one_sub_norm_sq_mul_deriv_sq_add_norm_sq_eq hR hg
  have hnn : 0 ≤ ∫ z in ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ^ 2 :=
    setIntegral_nonneg measurableSet_ball fun z hz ↦
      mul_nonneg (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) (sq_nonneg _)
  linarith

private lemma norm_toCircle_sub_le (t c : UnitAddCircle) :
    ‖(AddCircle.toCircle t : ℂ) - (AddCircle.toCircle c : ℂ)‖ ≤ 2 * Real.pi * dist t c := by
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (t - c)
  set v : ℝ := u - round u
  have hv_coe : (v : UnitAddCircle) = t - c := by
    rw [← hu]
    change ((u - (round u : ℝ) : ℝ) : UnitAddCircle) = (u : UnitAddCircle)
    rw [QuotientAddGroup.mk_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
      rw [show (round u : ℝ) = round u • (1 : ℝ) by simp, QuotientAddGroup.mk_zsmul,
        AddCircle.coe_period, smul_zero], sub_zero]
  have hv_abs : |v| = dist t c := by
    rw [dist_eq_norm, ← hu, AddCircle.norm_eq]; dsimp only [v]; simp
  have hfac : (AddCircle.toCircle t : ℂ) - (AddCircle.toCircle c : ℂ) =
      (AddCircle.toCircle c : ℂ) * ((AddCircle.toCircle (v : UnitAddCircle) : ℂ) - 1) := by
    rw [hv_coe, mul_sub, mul_one, ← Circle.coe_mul, ← AddCircle.toCircle_add, add_sub_cancel]
  rw [hfac, norm_mul, Circle.norm_coe, one_mul, AddCircle.toCircle_apply_mk, div_one,
    Circle.coe_exp, ← hv_abs]
  set θ : ℝ := Real.pi * v
  have hs : 2 * I * (Real.sin θ : ℂ) = cexp ((θ : ℂ) * I) - cexp (-((θ : ℂ) * I)) := by
    rw [Complex.ofReal_sin, Complex.sin, neg_mul]; ring_nf; rw [Complex.I_sq]; ring
  have h1 : cexp (((2 * Real.pi * v : ℝ) : ℂ) * I) - 1 =
      cexp ((θ : ℂ) * I) * (2 * I * (Real.sin θ : ℂ)) := by
    rw [hs, mul_sub (cexp _), ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero]
    congr 2; simp only [θ]; push_cast; ring
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin : |Real.sin θ| ≤ |θ| := Real.abs_sin_le_abs (x := θ)
  rw [show |θ| = Real.pi * |v| by simp only [θ, abs_mul, abs_of_pos Real.pi_pos]] at hsin
  linarith

private lemma norm_one_sub_conj_mul_eq (a w : ℂ) : ‖1 - conj a * w‖ = ‖1 - conj w * a‖ := by
  rw [← Complex.norm_conj, map_sub, map_one, map_mul, Complex.conj_conj, mul_comm]

/-- **Littlewood–Paley Carleson bound**: for any holomorphic `f` on `ball 0 R` (`1 < R`) with
`‖f z‖ ≤ M` on `closedBall 0 1` (`0 ≤ M`), the weight `(1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2` is a
disc Carleson weight with constant `50 * π * M ^ 2`. -/
theorem isDiscCarlesonWith_one_sub_sq_mul_deriv_sq {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hfb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ M) :
    IsDiscCarlesonWith ⟨50 * Real.pi * M ^ 2, by positivity⟩
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2))) := by
  let w : ℂ → ℝ≥0∞ :=
    (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2))
  have hw_meas : Measurable w :=
    measurable_indicator_of_continuousOn_isOpen isOpen_ball
      (ENNReal.continuous_ofReal.comp_continuousOn
        ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (((hf.deriv isOpen_ball).continuousOn.mono (ball_subset_ball hR.le)).norm.pow 2)))
  let C : ℝ≥0 := ⟨50 * Real.pi * M ^ 2, by positivity⟩
  have hcoe50 : (C : ℝ≥0∞) = ENNReal.ofReal (50 * Real.pi * M ^ 2) :=
    (ENNReal.ofReal_eq_coe_nnreal C.2).symm
  change IsDiscCarlesonWith C w
  refine isDiscCarlesonWith_of_tent_le fun c r hr ↦ ?_
  have hdens_meas : Measurable (fun p : UnitAddCircle × ℝ ↦
      ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p)) :=
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_const.sub continuous_snd)).measurable).mul
      (hw_meas.comp continuous_upperToDisc.measurable)
  have hrest : (μT.prod volume).restrict (ball c r ×ˢ Ioo 0 (min r 1)) ≤
      μT.prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
    rw [← Measure.prod_restrict]
    exact Measure.prod_mono Measure.restrict_le_self
      (Measure.restrict_mono (Ioo_subset_Ioo_right (min_le_right r 1)) le_rfl)
  -- Case 1: `1 / 2 ≤ r`, so `μT (ball c r) = 1`; use global Littlewood–Paley.
  rcases le_or_gt (1 / 2 : ℝ) r with hbig | hsmall
  · have hμ1 : μT (ball c r) = 1 := by
      rw [μT_ball_eq c r, min_eq_left (by linarith)]; simp
    rw [hμ1, mul_one, hcoe50]
    have hle_all :
        ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
          ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p) ∂(μT.prod volume) ≤
        ∫⁻ z in ball (0 : ℂ) 1, w z := by
      have h1 := lintegral_ball_eq_lintegral_discWeightMeasure (g := fun _ ↦ 1) measurable_const
        hw_meas
      simp only [one_mul] at h1
      rw [h1, discWeightMeasure, lintegral_one, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
      exact lintegral_mono' hrest le_rfl
    have hglob : ∫⁻ z in ball (0 : ℂ) 1, w z ≤ ENNReal.ofReal (Real.pi * M ^ 2) := by
      have hint : IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2) (ball (0 : ℂ) 1) :=
        (((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (((hf.deriv isOpen_ball).continuousOn.mono (closedBall_subset_ball hR)).norm.pow
            2)).integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hnn : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)),
          0 ≤ (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2 :=
        ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦
          mul_nonneg (by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]) (sq_nonneg _)
      have heq : ∫⁻ z in ball (0 : ℂ) 1, w z =
          ENNReal.ofReal (∫ z in ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
        exact setLIntegral_congr_fun measurableSet_ball fun z hz ↦ by simp [w, hz]
      rw [heq]
      refine ENNReal.ofReal_le_ofReal ((integral_one_sub_norm_sq_mul_deriv_sq_le hR hf).trans ?_)
      have hcontT : Continuous fun t : UnitAddCircle ↦ ‖f (AddCircle.toCircle t : ℂ)‖ ^ 2 :=
        ((hf.continuousOn.mono (closedBall_subset_ball hR)).comp_continuous
          (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦
            mem_closedBall_zero_iff.mpr (Circle.norm_coe (AddCircle.toCircle t)).le).norm.pow 2
      have hbd_T : ∫ t : UnitAddCircle, ‖f (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT ≤ M ^ 2 := by
        calc ∫ t : UnitAddCircle, ‖f (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT
            ≤ ∫ _ : UnitAddCircle, M ^ 2 ∂μT := by
              refine integral_mono (hcontT.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun t ↦ ?_
              have hle := hfb (AddCircle.toCircle t : ℂ)
                (mem_closedBall_zero_iff.mpr (Circle.norm_coe (AddCircle.toCircle t)).le)
              nlinarith [norm_nonneg (f (AddCircle.toCircle t : ℂ))]
          _ = M ^ 2 := by simp
      exact mul_le_mul_of_nonneg_left hbd_T Real.pi_pos.le
    exact (hle_all.trans hglob).trans
      (ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos, sq_nonneg M]))
  · -- Case 2: `0 < r < 1 / 2`; apply Möbius pullback at `a = (1 - r) * toCircle c`.
    have hμ2r : μT (ball c r) = ENNReal.ofReal (2 * r) := by
      rw [μT_ball_eq c r, min_eq_right (by linarith)]
    rw [hμ2r, hcoe50]
    let a : ℂ := ((1 - r : ℝ) : ℂ) * (AddCircle.toCircle c : ℂ)
    have ha_norm : ‖a‖ = 1 - r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have ha_pos : 0 < ‖a‖ := by linarith
    have ha_lt : ‖a‖ < 1 := by linarith
    have hna_lt : ‖-a‖ < 1 := by simpa using ha_lt
    let φ : ℂ → ℂ := fun z ↦ (z - (-a)) / (1 - conj (-a) * z)
    let ψ : ℂ → ℂ := fun z ↦ (z - a) / (1 - conj a * z)
    have hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hna_lt
    have hψ_maps : MapsTo ψ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
      TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
    have hφ_left : LeftInvOn ψ φ (ball (0 : ℂ) 1) := by
      simpa [φ, ψ] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt
    have hφ_right : LeftInvOn φ ψ (ball (0 : ℂ) 1) :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_lt
    have hφ_img : φ '' ball (0 : ℂ) 1 = ball (0 : ℂ) 1 :=
      Subset.antisymm hφ_maps.image_subset fun z hz ↦ ⟨ψ z, hψ_maps hz, hφ_right hz⟩
    have hφ_inj : InjOn φ (ball (0 : ℂ) 1) := hφ_left.injOn
    have hφ_diff_ball : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ φ w := fun w hw ↦
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hna_lt).differentiableAt
        (isOpen_ball.mem_nhds hw)
    have hdiff_big : DifferentiableOn ℂ φ (ball (0 : ℂ) (‖a‖⁻¹)) := by
      intro w hw
      have hden : 1 - conj (-a) * w ≠ 0 := by
        intro h0
        have h1 : ‖conj (-a) * w‖ = 1 := by rw [← eq_of_sub_eq_zero h0, norm_one]
        rw [norm_mul, Complex.norm_conj, norm_neg] at h1
        have hlt : ‖a‖ * ‖w‖ < ‖a‖ * ‖a‖⁻¹ :=
          mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hw) ha_pos
        rw [mul_inv_cancel₀ ha_pos.ne'] at hlt; linarith
      exact (TauCeti.hasDerivAt_unitDiscMoebiusFormula (-a) w
        hden).differentiableAt.differentiableWithinAt
    have hφ_cl_maps : MapsTo φ (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
      intro w hw
      have hden := TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hw) hna_lt
      have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub (-a) w
      rw [← norm_one_sub_conj_mul_eq (-a) w, norm_sub_rev (-a) w] at hsq
      have hle : ‖w - (-a)‖ ^ 2 ≤ ‖1 - conj (-a) * w‖ ^ 2 := by
        have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
        have h1 : 0 ≤ (1 - ‖-a‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
          mul_nonneg (by nlinarith [norm_nonneg (-a)]) (by nlinarith [norm_nonneg w])
        linarith
      rw [mem_closedBall_zero_iff]
      change ‖(w - (-a)) / (1 - conj (-a) * w)‖ ≤ 1
      rw [norm_div, div_le_one hden]
      nlinarith [norm_nonneg (w - (-a)), hden]
    -- Find `R' > 1` with `R' < ‖a‖⁻¹` and `φ '' ball 0 R' ⊆ ball 0 R`.
    have hopen_pre : IsOpen (φ ⁻¹' ball (0 : ℂ) R ∩ ball (0 : ℂ) (‖a‖⁻¹)) := by
      simpa [inter_comm] using hdiff_big.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
    have hcl_sub : closedBall (0 : ℂ) 1 ⊆ φ ⁻¹' ball (0 : ℂ) R ∩ ball (0 : ℂ) (‖a‖⁻¹) :=
      fun w hw ↦ ⟨(closedBall_subset_ball hR) (hφ_cl_maps hw),
        closedBall_subset_ball ((one_lt_inv₀ ha_pos).mpr ha_lt) hw⟩
    obtain ⟨ε, hε, hthick⟩ :=
      (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen_pre hcl_sub
    set R' : ℝ := 1 + ε / 2
    have hR' : 1 < R' := by dsimp [R']; linarith
    have hR'_sub : ball (0 : ℂ) R' ⊆ φ ⁻¹' ball (0 : ℂ) R ∩ ball (0 : ℂ) (‖a‖⁻¹) := by
      intro w hw
      apply hthick
      rw [Metric.mem_thickening_iff]
      by_cases hw1 : ‖w‖ ≤ 1
      · exact ⟨w, mem_closedBall_zero_iff.mpr hw1, by simpa using hε⟩
      · push Not at hw1
        let w0 : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
        have hw0_mem : w0 ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ (by linarith)]
        refine ⟨w0, hw0_mem, ?_⟩
        rw [dist_eq_norm, show w - w0 = (((1 - ‖w‖⁻¹ : ℝ) : ℂ)) * w by
          simp only [w0]; push_cast; ring, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by
            have : ‖w‖⁻¹ < 1 := (inv_lt_one₀ (by linarith)).mpr hw1; linarith),
          sub_mul, one_mul, inv_mul_cancel₀ (by linarith)]
        have hwR' : ‖w‖ < R' := mem_ball_zero_iff.mp hw
        dsimp [R'] at hwR'; linarith
    let g : ℂ → ℂ := f ∘ φ
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R') :=
      hf.comp (hdiff_big.mono fun _ hw ↦ (hR'_sub hw).2) fun _ hw ↦ (hR'_sub hw).1
    have hg_LP : ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖deriv g w‖ ^ 2 ≤ Real.pi * M ^ 2 := by
      refine (integral_one_sub_norm_sq_mul_deriv_sq_le hR' hg_diff).trans ?_
      have hcontT : Continuous fun t : UnitAddCircle ↦ ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 :=
        ((hg_diff.continuousOn.mono (closedBall_subset_ball hR')).comp_continuous
          (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦
            mem_closedBall_zero_iff.mpr (Circle.norm_coe (AddCircle.toCircle t)).le).norm.pow 2
      have hbd_T : ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT ≤ M ^ 2 := by
        calc ∫ t : UnitAddCircle, ‖g (AddCircle.toCircle t : ℂ)‖ ^ 2 ∂μT
            ≤ ∫ _ : UnitAddCircle, M ^ 2 ∂μT := by
              refine integral_mono (hcontT.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)) (integrable_const _) fun t ↦ ?_
              have hle := hfb (φ (AddCircle.toCircle t : ℂ))
                (hφ_cl_maps (mem_closedBall_zero_iff.mpr
                  (Circle.norm_coe (AddCircle.toCircle t)).le))
              dsimp only [g, Function.comp_apply]
              nlinarith [norm_nonneg (f (φ (AddCircle.toCircle t : ℂ)))]
          _ = M ^ 2 := by simp
      exact mul_le_mul_of_nonneg_left hbd_T Real.pi_pos.le
    -- Pointwise change-of-variables identity `z = φ w`.
    let K : ℂ → ℝ := fun z ↦ (1 - ‖a‖ ^ 2) / ‖1 - conj a * z‖ ^ 2
    have hpt_chg : ∀ w ∈ ball (0 : ℂ) 1,
        ‖deriv φ w‖ ^ 2 • (K (φ w) * ((1 - ‖φ w‖ ^ 2) * ‖deriv f (φ w)‖ ^ 2)) =
          (1 - ‖w‖ ^ 2) * ‖deriv g w‖ ^ 2 := by
      intro w hw
      have hφw : φ w ∈ ball (0 : ℂ) 1 := hφ_maps hw
      have hψφ : ψ (φ w) = w := hφ_left hw
      have hden_pos : 0 < ‖1 - conj a * φ w‖ :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp hφw).le ha_lt
      have h1w : 1 - ‖w‖ ^ 2 = K (φ w) * (1 - ‖φ w‖ ^ 2) := by
        have hw_eq : ‖w‖ = ‖φ w - a‖ / ‖1 - conj a * φ w‖ := by
          nth_rw 1 [← hψφ]; exact norm_div (φ w - a) (1 - conj a * φ w)
        have hsq := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub a (φ w)
        rw [← norm_one_sub_conj_mul_eq a (φ w), norm_sub_rev a (φ w)] at hsq
        have hd2 : ‖1 - conj a * φ w‖ ^ 2 ≠ 0 := (sq_pos_of_pos hden_pos).ne'
        dsimp only [K]
        rw [hw_eq, div_pow, div_mul_eq_mul_div, eq_div_iff hd2, sub_mul, one_mul,
          div_mul_cancel₀ _ hd2]
        linarith
      have hdg : deriv g w = deriv f (φ w) * deriv φ w :=
        deriv_comp w (hf.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hR.le hφw)))
          (hφ_diff_ball w hw)
      rw [smul_eq_mul, hdg, norm_mul, mul_pow, h1w]; ring
    have hchg :
        ∫ z in ball (0 : ℂ) 1, K z * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2) =
          ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖deriv g w‖ ^ 2 := by
      nth_rw 1 [← hφ_img]
      rw [TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
        hφ_diff_ball measurableSet_ball hφ_inj]
      exact setIntegral_congr_fun measurableSet_ball hpt_chg
    -- Lower bound `K (upperToDisc p) ≥ 1 / (100 * r)` on the Carleson tent `ball c r ×ˢ Ioo 0 r`.
    have hK_low : ∀ p ∈ ball c r ×ˢ Ioo (0 : ℝ) (min r 1),
        (1 : ℝ) / (100 * r) ≤ K (upperToDisc p) := by
      rintro ⟨t, h⟩ ⟨ht, hh0, hh1⟩
      have hhr : h < r := hh1.trans_le (min_le_left r 1)
      have hnum : r ≤ 1 - ‖a‖ ^ 2 := by rw [ha_norm]; nlinarith
      have hden_le : ‖1 - conj a * upperToDisc (t, h)‖ ≤ 10 * r := by
        have hcc : conj (AddCircle.toCircle c : ℂ) * (AddCircle.toCircle c : ℂ) = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
        have hrewrite : 1 - conj a * upperToDisc (t, h) =
            (r : ℂ) + ((1 - r : ℝ) : ℂ) * (h : ℂ) + ((1 - r : ℝ) : ℂ) * (((1 - h : ℝ) : ℂ) *
              (conj (AddCircle.toCircle c : ℂ) *
                ((AddCircle.toCircle c : ℂ) - (AddCircle.toCircle t : ℂ)))) := by
          simp only [a, upperToDisc_apply, map_mul, Complex.conj_ofReal]
          have h1 : ((1 - r : ℝ) : ℂ) * ((1 - h : ℝ) : ℂ) *
              (conj (AddCircle.toCircle c : ℂ) * (AddCircle.toCircle c : ℂ)) =
              ((1 - r : ℝ) : ℂ) * ((1 - h : ℝ) : ℂ) := by rw [hcc, mul_one]
          push_cast at h1 ⊢; linear_combination -h1
        rw [hrewrite]
        have hnorm1 : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
        have hnorm2 : ‖((1 - r : ℝ) : ℂ) * (h : ℂ)‖ ≤ r := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hh0.le]; nlinarith
        have hnorm3 : ‖((1 - r : ℝ) : ℂ) * (((1 - h : ℝ) : ℂ) *
            (conj (AddCircle.toCircle c : ℂ) *
              ((AddCircle.toCircle c : ℂ) - (AddCircle.toCircle t : ℂ))))‖ ≤ 8 * r := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Complex.norm_conj, Circle.norm_coe, one_mul,
            Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
          have hsub : ‖(AddCircle.toCircle c : ℂ) - (AddCircle.toCircle t : ℂ)‖ ≤
              2 * Real.pi * r := by
            rw [norm_sub_rev]
            exact (norm_toCircle_sub_le t c).trans
              (mul_le_mul_of_nonneg_left (mem_ball.mp ht).le Real.two_pi_pos.le)
          have hpi : 2 * Real.pi * r ≤ 8 * r := by nlinarith [Real.pi_lt_four]
          have h1 : (1 - h) * ‖(AddCircle.toCircle c : ℂ) - (AddCircle.toCircle t : ℂ)‖ ≤
              8 * r := by
            nlinarith [norm_nonneg ((AddCircle.toCircle c : ℂ) - (AddCircle.toCircle t : ℂ))]
          nlinarith [norm_nonneg ((AddCircle.toCircle c : ℂ) - (AddCircle.toCircle t : ℂ))]
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        linarith
      have hden_pos : 0 < ‖1 - conj a * upperToDisc (t, h)‖ :=
        TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
          (mem_ball_zero_iff.mp (upperToDisc_mem_ball hh0 (by linarith))).le ha_lt
      dsimp only [K]
      calc (1 : ℝ) / (100 * r) = r / (10 * r) ^ 2 := by field_simp [hr.ne']; ring
        _ ≤ (1 - ‖a‖ ^ 2) / (10 * r) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (1 - ‖a‖ ^ 2) / ‖1 - conj a * upperToDisc (t, h)‖ ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hden_pos)
              (by nlinarith [hden_pos])
    -- Integrate `K * w` over `ball 0 1` via polar Fubini.
    let Kw : ℂ → ℝ≥0∞ := (ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal (K z))
    have hKw_meas : Measurable Kw := by
      refine measurable_indicator_of_continuousOn_isOpen isOpen_ball
        (ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.div
          ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).norm.pow 2)
          fun z hz ↦ (sq_pos_of_pos (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
            (mem_ball_zero_iff.mp hz).le ha_lt)).ne'))
    have hK_int : ∫⁻ z in ball (0 : ℂ) 1, Kw z * w z ≤ ENNReal.ofReal (Real.pi * M ^ 2) := by
      have hint_g : IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) * ‖deriv g w‖ ^ 2) (ball (0 : ℂ) 1) :=
        (((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).mul
          (((hg_diff.deriv isOpen_ball).continuousOn.mono
            (closedBall_subset_ball hR')).norm.pow 2)).integrableOn_compact
          (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
      have hint_K : IntegrableOn (fun z : ℂ ↦ K z * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2))
          (ball (0 : ℂ) 1) := by
        rw [← hφ_img, TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
          hφ_diff_ball measurableSet_ball hφ_inj]
        exact hint_g.congr_fun (fun w hw ↦ (hpt_chg w hw).symm) measurableSet_ball
      have hnn_K : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)),
          0 ≤ K z * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2) :=
        ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ by
          have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          exact mul_nonneg (div_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _))
            (mul_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _))
      have heq_lint : ∫⁻ z in ball (0 : ℂ) 1, Kw z * w z =
          ENNReal.ofReal (∫ z in ball (0 : ℂ) 1, K z * ((1 - ‖z‖ ^ 2) * ‖deriv f z‖ ^ 2)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_K hnn_K]
        refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
        simp only [Kw, w, indicator_of_mem hz]
        rw [ENNReal.ofReal_mul (div_nonneg (by nlinarith [norm_nonneg a]) (sq_nonneg _))]
      rw [heq_lint, hchg]
      exact ENNReal.ofReal_le_ofReal hg_LP
    have htent_mul :
        ENNReal.ofReal (1 / (100 * r)) *
          ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
            ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p) ∂(μT.prod volume) ≤
        ENNReal.ofReal (Real.pi * M ^ 2) := by
      rw [← lintegral_const_mul _ hdens_meas]
      calc ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
              ENNReal.ofReal (1 / (100 * r)) *
                (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p)) ∂(μT.prod volume)
          ≤ ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
              Kw (upperToDisc p) *
                (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p))
                ∂(μT.prod volume) := by
            refine setLIntegral_mono_ae ((hKw_meas.comp continuous_upperToDisc.measurable).mul
              hdens_meas).aemeasurable (.of_forall fun p hp ↦ ?_)
            have hmem : upperToDisc p ∈ ball (0 : ℂ) 1 :=
              upperToDisc_mem_ball hp.2.1 (hp.2.2.trans_le (min_le_right r 1))
            refine mul_le_mul_left ?_ _
            simpa only [Kw, indicator_of_mem hmem] using ENNReal.ofReal_le_ofReal (hK_low p hp)
        _ ≤ ∫⁻ p, Kw (upperToDisc p) ∂(discWeightMeasure w) := by
            rw [discWeightMeasure, lintegral_withDensity_eq_lintegral_mul
              (f := fun p ↦ ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p))
              (g := fun p ↦ Kw (upperToDisc p)) _ hdens_meas
              (hKw_meas.comp continuous_upperToDisc.measurable)]
            exact (lintegral_mono' hrest le_rfl).trans_eq (lintegral_congr fun _ ↦ mul_comm _ _)
        _ = ∫⁻ z in ball (0 : ℂ) 1, Kw z * w z :=
            (lintegral_ball_eq_lintegral_discWeightMeasure hKw_meas hw_meas).symm
        _ ≤ ENNReal.ofReal (Real.pi * M ^ 2) := hK_int
    have h100r_pos : 0 < 100 * r := by positivity
    have hpm : 0 ≤ Real.pi * M ^ 2 := by positivity
    calc ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
            ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p) ∂(μT.prod volume)
        = ENNReal.ofReal (100 * r) * (ENNReal.ofReal (1 / (100 * r)) *
            ∫⁻ p in ball c r ×ˢ Ioo 0 (min r 1),
              ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p) ∂(μT.prod volume)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul h100r_pos.le,
            mul_one_div_cancel h100r_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (100 * r) * ENNReal.ofReal (Real.pi * M ^ 2) :=
          mul_le_mul_right htent_mul _
      _ = ENNReal.ofReal (100 * r * (Real.pi * M ^ 2)) :=
          (ENNReal.ofReal_mul h100r_pos.le).symm
      _ ≤ ENNReal.ofReal (50 * Real.pi * M ^ 2 * (2 * r)) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = ENNReal.ofReal (50 * Real.pi * M ^ 2) * ENNReal.ofReal (2 * r) :=
          ENNReal.ofReal_mul (by positivity)

end Complex.WickCarleson
