module

public import PaperLib.Probability.RandomMatrixUniversality.AiryFormDensity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Stochastic Airy Quadratic Form and Explicit Gårding Inequality

Constructs the stochastic Airy quadratic form `airyForm B hB` on `AiryFormSpace` for any
admissible continuous noise path `B : ℝ → ℝ` with sublinear unit-interval oscillation
`|B y - B x| ≤ C (1 + x)^{1/4}` (`IsAdmissibleNoise B C`), establishes integration-by-parts
representations for compactly supported functions and positive ramp perturbations
`B ↦ B + δ min(·, 1)`, and proves the explicit Gårding inequality with coercivity constant `1 / 2`
and shift `1 + 4 C^2 + 64 C^4`.

## Main definitions

* `ProbabilityTheory.IsAdmissibleNoise`: continuous noise paths on `[0, ∞)` with
  `(1 + x)^{1/4}` unit-interval oscillation control.
* `ProbabilityTheory.airyNoiseSmooth`, `ProbabilityTheory.airyNoiseDeriv`,
  `ProbabilityTheory.airyNoiseOsc`: smoothed moving average `∫_x^{x+1} B`, its derivative
  `B(x + 1) - B(x)`, and its oscillation `B(x) - ∫_x^{x+1} B`.
* `ProbabilityTheory.airyForm`: bounded symmetric bilinear form `Q_B` on `AiryFormSpace`.
* `ProbabilityTheory.airyGardingShift`: explicit Gårding shift `1 + 4 C^2 + 64 C^4`.

## Main results

* `ProbabilityTheory.airyForm_compactSupport_eq`: simplified integration-by-parts representation
  for compactly supported functions.
* `ProbabilityTheory.airyForm_add_min_one`: exact rank-one-integral shift under
  `B ↦ B + δ min(·, 1)`.
* `ProbabilityTheory.airyForm_garding`: explicit Gårding inequality for `airyForm B hB`.

## References

* J. A. Ramírez, B. Rider, and B. Virág, *Beta ensembles, stochastic Airy spectrum, and a
  diffusion*, J. Amer. Math. Soc. 24 (2011), 919--944.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Admissible noise paths and smoothing decomposition -/

/-- A continuous path `B : ℝ → ℝ` on `[0, ∞)` with unit-interval oscillation bounded by
`C (1 + x)^{1/4}`. -/
structure IsAdmissibleNoise (B : ℝ → ℝ) (C : ℝ) : Prop where
  /-- Continuity of `B` on `[0, ∞)`. -/
  continuousOn : ContinuousOn B (Ici 0)
  /-- Nonnegativity of the oscillation constant. -/
  nonneg : 0 ≤ C
  /-- Unit-interval oscillation bound `|B y - B x| ≤ C (1 + x)^{1/4}` for `0 ≤ x ≤ y ≤ x + 1`. -/
  osc_le : ∀ x : ℝ, 0 ≤ x → ∀ y ∈ Icc x (x + 1), |B y - B x| ≤ C * (1 + x) ^ ((1 : ℝ) / 4)

/-- Increasing the constant preserves `IsAdmissibleNoise`. -/
theorem IsAdmissibleNoise.mono {B : ℝ → ℝ} {C₁ C₂ : ℝ} (hB : IsAdmissibleNoise B C₁)
    (hC : C₁ ≤ C₂) : IsAdmissibleNoise B C₂ :=
  ⟨hB.continuousOn, hB.nonneg.trans hC, fun x hx y hy ↦
    (hB.osc_le x hx y hy).trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

/-- The zero path is admissible with constant `0`. -/
theorem isAdmissibleNoise_zero : IsAdmissibleNoise (fun _ : ℝ ↦ (0 : ℝ)) 0 :=
  ⟨continuousOn_const, le_rfl, fun _ _ _ _ ↦ by simp⟩

/-- Sum of two admissible noise paths is admissible with the sum of their constants. -/
theorem IsAdmissibleNoise.add {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ} (h₁ : IsAdmissibleNoise B₁ C₁)
    (h₂ : IsAdmissibleNoise B₂ C₂) : IsAdmissibleNoise (fun x ↦ B₁ x + B₂ x) (C₁ + C₂) :=
  ⟨h₁.continuousOn.add h₂.continuousOn, add_nonneg h₁.nonneg h₂.nonneg, fun x hx y hy ↦ by
    have htri : |(B₁ y + B₂ y) - (B₁ x + B₂ x)| ≤ |B₁ y - B₁ x| + |B₂ y - B₂ x| := by
      rw [show (B₁ y + B₂ y) - (B₁ x + B₂ x) = (B₁ y - B₁ x) + (B₂ y - B₂ x) by ring]
      exact abs_add_le _ _
    calc |(B₁ y + B₂ y) - (B₁ x + B₂ x)|
        ≤ C₁ * (1 + x) ^ ((1 : ℝ) / 4) + C₂ * (1 + x) ^ ((1 : ℝ) / 4) :=
          htri.trans (add_le_add (h₁.osc_le x hx y hy) (h₂.osc_le x hx y hy))
      _ = (C₁ + C₂) * (1 + x) ^ ((1 : ℝ) / 4) := by ring⟩

/-- The ramp perturbation `x ↦ δ * min x 1` (`δ ≥ 0`) is admissible with constant `δ`. -/
theorem isAdmissibleNoise_min_one {δ : ℝ} (hδ : 0 ≤ δ) :
    IsAdmissibleNoise (fun x : ℝ ↦ δ * min x 1) δ := by
  refine ⟨(continuous_const.mul (continuous_id.min continuous_const)).continuousOn, hδ, ?_⟩
  intro x hx y hy
  have h1 : (1 : ℝ) ≤ (1 + x) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hmin : |min y 1 - min x 1| ≤ 1 := by
    have hle : min x 1 ≤ min y 1 := min_le_min_right 1 hy.1
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have hlo : 0 ≤ min x 1 := le_min hx zero_le_one
    have hhi : min y 1 ≤ 1 := min_le_right y 1
    linarith
  rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
  calc δ * |min y 1 - min x 1| ≤ δ * 1 := mul_le_mul_of_nonneg_left hmin hδ
    _ ≤ δ * (1 + x) ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 hδ

/-- Unit-interval moving average `B̃(x) = ∫_x^{x+1} B(t) dt`. -/
def airyNoiseSmooth (B : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in x..(x + 1), B t

/-- Definitional unfolding of `ProbabilityTheory.airyNoiseSmooth`. -/
theorem airyNoiseSmooth_def (B : ℝ → ℝ) (x : ℝ) :
    airyNoiseSmooth B x = ∫ t in x..(x + 1), B t := by rfl

/-- Derivative `B̃'(x) = B(x + 1) - B(x)` of `airyNoiseSmooth B`. -/
def airyNoiseDeriv (B : ℝ → ℝ) (x : ℝ) : ℝ := B (x + 1) - B x

/-- Definitional unfolding of `ProbabilityTheory.airyNoiseDeriv`. -/
theorem airyNoiseDeriv_def (B : ℝ → ℝ) (x : ℝ) :
    airyNoiseDeriv B x = B (x + 1) - B x := by rfl

/-- Oscillation part `B̄(x) = B(x) - B̃(x)` of a noise path `B`. -/
def airyNoiseOsc (B : ℝ → ℝ) (x : ℝ) : ℝ := B x - airyNoiseSmooth B x

/-- Definitional unfolding of `ProbabilityTheory.airyNoiseOsc`. -/
theorem airyNoiseOsc_def (B : ℝ → ℝ) (x : ℝ) :
    airyNoiseOsc B x = B x - airyNoiseSmooth B x := by rfl

@[simp]
theorem airyNoiseSmooth_zero (x : ℝ) : airyNoiseSmooth (fun _ ↦ 0) x = 0 := by
  simp [airyNoiseSmooth_def]

@[simp]
theorem airyNoiseDeriv_zero (x : ℝ) : airyNoiseDeriv (fun _ ↦ 0) x = 0 := by
  simp [airyNoiseDeriv_def]

@[simp]
theorem airyNoiseOsc_zero (x : ℝ) : airyNoiseOsc (fun _ ↦ 0) x = 0 := by
  simp [airyNoiseOsc_def]

/-- `airyNoiseSmooth B` is continuous on `[0, ∞)` whenever `B` is. -/
theorem continuousOn_airyNoiseSmooth {B : ℝ → ℝ} (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (airyNoiseSmooth B) (Ici 0) := by
  intro x hx
  have hprim : ContinuousOn (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, B t) (Ici 0) := by
    intro y hy
    have hy0 : 0 ≤ y := hy
    have hcont_cc : ContinuousOn (fun z : ℝ ↦ ∫ t in (0 : ℝ)..z, B t) (Icc 0 (y + 1)) := by
      have h1 := intervalIntegral.continuousOn_primitive_interval'
        (μ := volume) (f := B) (a := (0 : ℝ)) (b₁ := (0 : ℝ)) (b₂ := y + 1)
        ((hB.mono (fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; exact ht.1)).intervalIntegrable)
        (left_mem_uIcc)
      simpa [uIcc_of_le (by linarith : (0 : ℝ) ≤ y + 1)] using h1
    have hnhds : Icc (0 : ℝ) (y + 1) ∈ 𝓝[Ici (0 : ℝ)] y := by
      rw [mem_nhdsWithin]
      exact ⟨Iio (y + 1), isOpen_Iio, show y < y + 1 by linarith,
        fun z ⟨hz1, hz2⟩ ↦ ⟨hz2, hz1.le⟩⟩
    exact (hcont_cc y ⟨hy0, by linarith⟩).mono_of_mem_nhdsWithin hnhds
  have heq : EqOn (airyNoiseSmooth B)
      (fun y ↦ (∫ t in (0 : ℝ)..(y + 1), B t) - ∫ t in (0 : ℝ)..y, B t) (Ici 0) := by
    intro y hy
    have hy0 : 0 ≤ y := hy
    rw [airyNoiseSmooth_def]
    have h1 : IntervalIntegrable B volume 0 (y + 1) :=
      (hB.mono (fun t ht ↦ by rw [uIcc_of_le (by linarith)] at ht; exact ht.1)).intervalIntegrable
    have h2 : IntervalIntegrable B volume 0 y :=
      (hB.mono (fun t ht ↦ by rw [uIcc_of_le hy0] at ht; exact ht.1)).intervalIntegrable
    exact (intervalIntegral.integral_interval_sub_left h1 h2).symm
  have hcomp : ContinuousOn (fun y : ℝ ↦ (∫ t in (0 : ℝ)..(y + 1), B t) -
      ∫ t in (0 : ℝ)..y, B t) (Ici 0) :=
    (hprim.comp (continuous_id.add continuous_const).continuousOn
      (fun y hy ↦ by simp only [mem_Ici, Pi.add_apply, id_eq] at hy ⊢; linarith)).sub hprim
  exact (hcomp.congr heq) x hx

/-- `airyNoiseDeriv B` is continuous on `[0, ∞)` whenever `B` is. -/
theorem continuousOn_airyNoiseDeriv {B : ℝ → ℝ} (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (airyNoiseDeriv B) (Ici 0) :=
  (hB.comp (continuous_id.add continuous_const).continuousOn
    (fun x hx ↦ by simp only [mem_Ici, Pi.add_apply, id_eq] at hx ⊢; linarith)).sub hB

/-- `airyNoiseOsc B` is continuous on `[0, ∞)` whenever `B` is. -/
theorem continuousOn_airyNoiseOsc {B : ℝ → ℝ} (hB : ContinuousOn B (Ici 0)) :
    ContinuousOn (airyNoiseOsc B) (Ici 0) :=
  hB.sub (continuousOn_airyNoiseSmooth hB)

/-- Fundamental theorem of calculus for `airyNoiseSmooth B`:
`airyNoiseSmooth B b - airyNoiseSmooth B a = ∫ x in a..b, airyNoiseDeriv B x`. -/
theorem airyNoiseSmooth_sub {B : ℝ → ℝ} (hB : ContinuousOn B (Ici 0)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    airyNoiseSmooth B b - airyNoiseSmooth B a = ∫ x in a..b, airyNoiseDeriv B x := by
  have hint_ab : IntervalIntegrable B volume a b :=
    (hB.mono (fun t ht ↦ by rw [uIcc_of_le hab] at ht; exact ha.trans ht.1)).intervalIntegrable
  have hint_a1b1 : IntervalIntegrable B volume (a + 1) (b + 1) :=
    (hB.mono (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact (by linarith [ht.1] : (0 : ℝ) ≤ t))).intervalIntegrable
  have hint_aa1 : IntervalIntegrable B volume a (a + 1) :=
    (hB.mono (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact (by linarith [ht.1] : (0 : ℝ) ≤ t))).intervalIntegrable
  have hint_bb1 : IntervalIntegrable B volume b (b + 1) :=
    (hB.mono (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact (by linarith [ht.1] : (0 : ℝ) ≤ t))).intervalIntegrable
  have hshift : ∫ x in a..b, B (x + 1) = ∫ t in (a + 1)..(b + 1), B t :=
    intervalIntegral.integral_comp_add_right B 1
  have h1 : (∫ t in a..(a + 1), B t) + ∫ t in (a + 1)..(b + 1), B t =
      (∫ t in a..b, B t) + ∫ t in b..(b + 1), B t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_aa1 hint_a1b1,
      intervalIntegral.integral_add_adjacent_intervals hint_ab hint_bb1]
  have hcomp_int : IntervalIntegrable (fun x ↦ B (x + 1)) volume a b := by
    have hcomp_cont : ContinuousOn (fun x ↦ B (x + 1)) (Ici 0) :=
      hB.comp (continuous_id.add continuous_const).continuousOn
        (fun t ht ↦ by simp only [mem_Ici] at ht ⊢; linarith)
    refine (hcomp_cont.mono fun t ht ↦ ?_).intervalIntegrable
    rw [uIcc_of_le hab] at ht; exact ha.trans ht.1
  simp_rw [airyNoiseDeriv_def]
  rw [intervalIntegral.integral_sub hcomp_int hint_ab, hshift,
    airyNoiseSmooth_def, airyNoiseSmooth_def]
  linarith

/-- Pointwise oscillation bound `|airyNoiseDeriv B x| ≤ C (1 + x)^{1/4}`. -/
theorem abs_airyNoiseDeriv_le {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    {x : ℝ} (hx : 0 ≤ x) :
    |airyNoiseDeriv B x| ≤ C * (1 + x) ^ ((1 : ℝ) / 4) :=
  hB.osc_le x hx (x + 1) ⟨by linarith, le_rfl⟩

/-- Pointwise oscillation bound `|airyNoiseOsc B x| ≤ C (1 + x)^{1/4}`. -/
theorem abs_airyNoiseOsc_le {B : ℝ → ℝ} {C : ℝ} (hB : IsAdmissibleNoise B C)
    {x : ℝ} (hx : 0 ≤ x) :
    |airyNoiseOsc B x| ≤ C * (1 + x) ^ ((1 : ℝ) / 4) := by
  have hint : IntervalIntegrable B volume x (x + 1) :=
    (hB.continuousOn.mono (fun t ht ↦ by
      rw [uIcc_of_le (by linarith)] at ht
      exact (by linarith [ht.1] : (0 : ℝ) ≤ t))).intervalIntegrable
  have heq : airyNoiseOsc B x = ∫ t in x..(x + 1), (B x - B t) := by
    rw [airyNoiseOsc_def, airyNoiseSmooth_def,
      intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [heq, intervalIntegral.integral_of_le (by linarith)]
  calc |∫ t in Ioc x (x + 1), (B x - B t)|
      ≤ ∫ t in Ioc x (x + 1), |B x - B t| := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc x (x + 1), (C * (1 + x) ^ ((1 : ℝ) / 4)) := by
        have hint_abs : IntegrableOn (fun t ↦ |B x - B t|) (Ioc x (x + 1)) volume :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
            (intervalIntegrable_const.sub hint)).norm.congr
              (Eventually.of_forall fun _ ↦ Real.norm_eq_abs _)
        refine setIntegral_mono_on hint_abs
          (integrableOn_const (μ := volume) (hs := by simp [Real.volume_Ioc]))
          measurableSet_Ioc fun t ht ↦ ?_
        rw [abs_sub_comm]
        exact hB.osc_le x hx t ⟨ht.1.le, ht.2⟩
    _ = C * (1 + x) ^ ((1 : ℝ) / 4) := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc]
        norm_num

/-- Auxiliary inequality: `(1 + x)^{1/4} ≤ √(1 + x)` for `x ≥ 0`. -/
private lemma rpow_quarter_le_sqrt {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (1 + x) := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

/-- Auxiliary inequality: `√(1 + x) ≤ 1 + x` for `x ≥ 0`. -/
private lemma sqrt_le_self_of_one_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt (1 + x) ≤ 1 + x := by
  have h1 : (1 : ℝ) ≤ 1 + x := by linarith
  have hsq : Real.sqrt (1 + x) ^ 2 ≤ (1 + x) ^ 2 := by
    rw [Real.sq_sqrt (by linarith)]; nlinarith
  nlinarith [Real.sqrt_nonneg (1 + x)]

/-! ### The stochastic Airy bilinear form `airyForm` -/

private lemma aestronglyMeasurable_airyPot (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    AEStronglyMeasurable (fun x ↦ (x + 2 * airyNoiseDeriv B x) / (1 + x)) airyMeasure :=
  aestronglyMeasurable_airyMeasure_of_continuousOn
    (((continuous_id.continuousOn.add
      (continuousOn_const.mul (continuousOn_airyNoiseDeriv hB.continuousOn))).div
        (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun x : ℝ ↦ 1 + x) (Ici 0))
        (fun x hx ↦ by simp only [mem_Ici] at hx; linarith)).mono Ioi_subset_Ici_self)

private lemma ae_abs_airyPot_le (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    ∀ᵐ x ∂airyMeasure, |(x + 2 * airyNoiseDeriv B x) / (1 + x)| ≤ 1 + 2 * C := by
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have h1x : 0 < 1 + x := by linarith
  rw [abs_div, abs_of_pos h1x, div_le_iff₀ h1x]
  have hderiv := abs_airyNoiseDeriv_le hB hx.le
  have hq : (1 + x) ^ ((1 : ℝ) / 4) ≤ 1 + x :=
    (rpow_quarter_le_sqrt hx.le).trans (sqrt_le_self_of_one_le hx.le)
  calc |x + 2 * airyNoiseDeriv B x|
      ≤ |x| + |2 * airyNoiseDeriv B x| := abs_add_le _ _
    _ = x + 2 * |airyNoiseDeriv B x| := by
        rw [abs_of_pos hx, abs_mul, abs_of_pos two_pos]
    _ ≤ (1 + x) + 2 * (C * (1 + x)) := by
        have hC := hB.nonneg
        nlinarith [mul_le_mul_of_nonneg_left hq hC]
    _ = (1 + 2 * C) * (1 + x) := by ring

private lemma aestronglyMeasurable_airyOsc (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    AEStronglyMeasurable (fun x ↦ 2 * airyNoiseOsc B x / Real.sqrt (1 + x)) airyMeasure :=
  aestronglyMeasurable_airyMeasure_of_continuousOn
    (((continuousOn_const.mul (continuousOn_airyNoiseOsc hB.continuousOn)).div
      (Continuous.continuousOn (by fun_prop) : ContinuousOn (fun x : ℝ ↦ Real.sqrt (1 + x)) (Ici 0))
      (fun x hx ↦ (Real.sqrt_pos.mpr (by simp only [mem_Ici] at hx; linarith)).ne')).mono
        Ioi_subset_Ici_self)

private lemma ae_abs_airyOsc_le (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    ∀ᵐ x ∂airyMeasure, |2 * airyNoiseOsc B x / Real.sqrt (1 + x)| ≤ 2 * C := by
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have hsq : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr (by linarith)
  rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq, abs_mul, abs_of_pos two_pos]
  calc 2 * |airyNoiseOsc B x|
      ≤ 2 * (C * (1 + x) ^ ((1 : ℝ) / 4)) := by linarith [abs_airyNoiseOsc_le hB hx.le]
    _ ≤ 2 * (C * Real.sqrt (1 + x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (rpow_quarter_le_sqrt hx.le) hB.nonneg) (by norm_num)
    _ = 2 * C * Real.sqrt (1 + x) := by ring

/-- The bounded symmetric bilinear form of the stochastic Airy operator `H_1 = -d²/dx² + x + 2 B'`
on `AiryFormSpace`, defined via the integration-by-parts decomposition `B = B̃ + B̄`:
`Q_B(u, v) = ∫_0^∞ (u' v' + (x + 2 B̃') u v - 2 B̄ (u' v + u v')) dx`. -/
def airyForm (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) :
    AiryFormSpace →L[ℝ] AiryFormSpace →L[ℝ] ℝ :=
  let Mpot : AiryL2 →L[ℝ] AiryL2 :=
    mulBoundedL2 _ (by linarith [hB.nonneg])
      (aestronglyMeasurable_airyPot B hB) (ae_abs_airyPot_le B hB)
  let Mosc : AiryL2 →L[ℝ] AiryL2 :=
    mulBoundedL2 _ (by linarith [hB.nonneg])
      (aestronglyMeasurable_airyOsc B hB) (ae_abs_airyOsc_le B hB)
  (innerSL ℝ).bilinearComp airyDerivCLM airyDerivCLM +
    (innerSL ℝ).bilinearComp (Mpot.comp airyWeightCLM) airyWeightCLM -
    (innerSL ℝ).bilinearComp (Mosc.comp airyDerivCLM) airyWeightCLM -
    (innerSL ℝ).bilinearComp airyWeightCLM (Mosc.comp airyDerivCLM)

/-- Integrability of the `airyForm` integrand on `airyMeasure`. -/
theorem integrable_airyForm_integrand (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    Integrable (fun x ↦ airyDeriv u x * airyDeriv v x +
      (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
      2 * airyNoiseOsc B x *
        (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) airyMeasure := by
  let Mpot : AiryL2 →L[ℝ] AiryL2 :=
    mulBoundedL2 _ (by linarith [hB.nonneg])
      (aestronglyMeasurable_airyPot B hB) (ae_abs_airyPot_le B hB)
  let Mosc : AiryL2 →L[ℝ] AiryL2 :=
    mulBoundedL2 _ (by linarith [hB.nonneg])
      (aestronglyMeasurable_airyOsc B hB) (ae_abs_airyOsc_le B hB)
  have hsum : Integrable (fun x ↦
      ⟪airyDeriv u x, airyDeriv v x⟫_ℝ +
      ⟪Mpot (airyWeight u) x, airyWeight v x⟫_ℝ -
      ⟪Mosc (airyDeriv u) x, airyWeight v x⟫_ℝ -
      ⟪airyWeight u x, Mosc (airyDeriv v) x⟫_ℝ) airyMeasure :=
    (((L2.integrable_inner (airyDeriv u) (airyDeriv v)).add
      (L2.integrable_inner (Mpot (airyWeight u)) (airyWeight v))).sub
      (L2.integrable_inner (Mosc (airyDeriv u)) (airyWeight v))).sub
      (L2.integrable_inner (airyWeight u) (Mosc (airyDeriv v)))
  refine hsum.congr ?_
  filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u, airyWeight_ae_eq v,
    mulBoundedL2_ae_eq _ _ _ _ (airyWeight u),
    mulBoundedL2_ae_eq _ _ _ _ (airyDeriv u),
    mulBoundedL2_ae_eq _ _ _ _ (airyDeriv v)]
    with x (hx : 0 < x) hwu hwv hmp hmo1 hmo2
  simp only [RCLike.inner_apply, conj_trivial]
  dsimp only [Mpot, Mosc]
  rw [hmp, hmo1, hmo2, hwu, hwv]
  have h1x : (1 + x) ≠ 0 := by linarith
  have hsq : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsq2 : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  field_simp [h1x, hsq]
  rw [hsq2]
  ring

/-- Integral representation of `airyForm B hB u v`. -/
theorem airyForm_apply_eq_integral (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    (u v : AiryFormSpace) :
    airyForm B hB u v =
      ∫ x, (airyDeriv u x * airyDeriv v x +
        (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B x *
          (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) ∂airyMeasure := by
  unfold airyForm
  simp only [sub_apply, add_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, airyDerivCLM_apply, airyWeightCLM_apply,
    L2.inner_def]
  have h123 : Integrable (fun a ↦
      ⟪airyDeriv u a, airyDeriv v a⟫_ℝ +
      ⟪mulBoundedL2 _ (by linarith [hB.nonneg])
        (aestronglyMeasurable_airyPot B hB) (ae_abs_airyPot_le B hB) (airyWeight u) a,
        airyWeight v a⟫_ℝ -
      ⟪mulBoundedL2 _ (by linarith [hB.nonneg])
        (aestronglyMeasurable_airyOsc B hB) (ae_abs_airyOsc_le B hB) (airyDeriv u) a,
        airyWeight v a⟫_ℝ) airyMeasure :=
    ((L2.integrable_inner _ _).add (L2.integrable_inner _ _)).sub (L2.integrable_inner _ _)
  rw [← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _),
    ← integral_sub ((L2.integrable_inner _ _).add (L2.integrable_inner _ _))
      (L2.integrable_inner _ _),
    ← integral_sub h123 (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u, airyWeight_ae_eq v,
    mulBoundedL2_ae_eq _ _ _ _ (airyWeight u),
    mulBoundedL2_ae_eq _ _ _ _ (airyDeriv u),
    mulBoundedL2_ae_eq _ _ _ _ (airyDeriv v)]
    with x (hx : 0 < x) hwu hwv hmp hmo1 hmo2
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hmp, hmo1, hmo2, hwu, hwv]
  have h1x : (1 + x) ≠ 0 := by linarith
  have hsq : Real.sqrt (1 + x) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsq2 : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt (by linarith)
  field_simp [h1x, hsq]
  rw [hsq2]
  ring

/-- Symmetry of `airyForm B hB`. -/
theorem airyForm_symm (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) (u v : AiryFormSpace) :
    airyForm B hB u v = airyForm B hB v u := by
  rw [airyForm_apply_eq_integral, airyForm_apply_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

/-- `airyForm B hB` depends only on `B` on `[0, ∞)`, not on the oscillation bound `C`. -/
theorem airyForm_congr_on {B₁ B₂ : ℝ → ℝ} {C₁ C₂ : ℝ} (h₁ : IsAdmissibleNoise B₁ C₁)
    (h₂ : IsAdmissibleNoise B₂ C₂) (heq : ∀ x ≥ 0, B₁ x = B₂ x) (u v : AiryFormSpace) :
    airyForm B₁ h₁ u v = airyForm B₂ h₂ u v := by
  rw [airyForm_apply_eq_integral, airyForm_apply_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have hd : airyNoiseDeriv B₁ x = airyNoiseDeriv B₂ x := by
    rw [airyNoiseDeriv_def, airyNoiseDeriv_def, heq (x + 1) (by linarith), heq x hx.le]
  have hs : airyNoiseSmooth B₁ x = airyNoiseSmooth B₂ x := by
    rw [airyNoiseSmooth_def, airyNoiseSmooth_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by linarith)] at ht
    exact heq t (by linarith [ht.1])
  have ho : airyNoiseOsc B₁ x = airyNoiseOsc B₂ x := by
    rw [airyNoiseOsc_def, airyNoiseOsc_def, heq x hx.le, hs]
  rw [hd, ho]

/-- `airyForm B hB` is independent of the choice of admissibility constant `C`. -/
theorem airyForm_congr_C (B : ℝ → ℝ) {C₁ C₂ : ℝ} (h₁ : IsAdmissibleNoise B C₁)
    (h₂ : IsAdmissibleNoise B C₂) (u v : AiryFormSpace) :
    airyForm B h₁ u v = airyForm B h₂ u v :=
  airyForm_congr_on h₁ h₂ (fun _ _ ↦ rfl) u v

/-- Compactly supported integration-by-parts formula: if `airyEval u` and `airyEval v` vanish on
`[L, ∞)` and `airyDeriv u`, `airyDeriv v` vanish a.e. on `(L, ∞)`, then
`airyForm B hB u v = ∫_0^L (u' v' + x u v - 2 B (u' v + u v'))`. -/
theorem airyForm_compactSupport_eq (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C)
    {L : ℝ} (hL : 0 ≤ L) (u v : AiryFormSpace)
    (hu : ∀ x ≥ L, airyEval u x = 0) (hv : ∀ x ≥ L, airyEval v x = 0)
    (hu' : (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioi L)] 0)
    (hv' : (airyDeriv v : ℝ → ℝ) =ᵐ[volume.restrict (Ioi L)] 0) :
    airyForm B hB u v = ∫ x in Ioc (0 : ℝ) L,
      (airyDeriv u x * airyDeriv v x + x * airyEval u x * airyEval v x -
        2 * B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) := by
  rw [airyForm_apply_eq_integral]
  set f : ℝ → ℝ := fun x ↦ airyDeriv u x * airyDeriv v x +
    (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
    2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)
  have hf_int : Integrable f airyMeasure := integrable_airyForm_integrand B hB u v
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) L ∪ Ioi L := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x L).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left (lt_of_le_of_lt hL)⟩
  have hdisj : Disjoint (Ioc (0 : ℝ) L) (Ioi L) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt.mpr h1.2 h2
  have hf_out : ∫ x in Ioi L, f x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hu', hv', ae_restrict_mem measurableSet_Ioi] with x h1 h2 (hx : L < x)
    dsimp only [f]
    rw [h1, h2, Pi.zero_apply, hu x hx.le, hv x hx.le]; simp
  rw [congrArg (fun μ ↦ ∫ x, f x ∂μ) airyMeasure_def, hunion,
    setIntegral_union hdisj measurableSet_Ioi
      (hf_int.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_left)))
      (hf_int.mono_measure (restrict_le_airyMeasure (by rw [hunion]; exact subset_union_right))),
    hf_out, add_zero]
  -- Apply Fubini integration by parts on `(0, L]` to `2 * airyNoiseDeriv B * u * v`.
  have hftc : ∀ t ∈ Ioc (0 : ℝ) L,
      airyNoiseSmooth B L - airyNoiseSmooth B t = ∫ x in Ioc t L, airyNoiseDeriv B x := by
    intro t ht
    rw [← intervalIntegral.integral_of_le ht.2]
    exact airyNoiseSmooth_sub hB.continuousOn ht.1.le ht.2
  have hibp := integral_mul_airyEval_mul_eq u v hL
    (((continuousOn_airyNoiseDeriv hB.continuousOn).mono
      (fun x (hx : x ∈ Icc (0 : ℝ) L) ↦ hx.1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    hftc
  rw [hu L le_rfl, hv L le_rfl, mul_zero, mul_zero, zero_sub] at hibp
  -- Combine `∫_0^L f` with `hibp`.
  have hsubL : Ioc (0 : ℝ) L ⊆ Ioi (0 : ℝ) := fun x hx ↦ hx.1
  have hpart1 : IntegrableOn (fun x ↦ airyDeriv u x * airyDeriv v x +
      x * airyEval u x * airyEval v x -
      2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x))
      (Ioc (0 : ℝ) L) volume := by
    have h2 : IntegrableOn (fun x ↦ 2 * airyNoiseDeriv B x * airyEval u x * airyEval v x)
        (Ioc (0 : ℝ) L) volume := by
      have hbd : IntegrableOn (fun x ↦ airyEval u x * airyEval v x) (Ioc (0 : ℝ) L) volume :=
        (((continuousOn_airyEval u).mul (continuousOn_airyEval v)).mono
          (fun x (hx : x ∈ Icc (0 : ℝ) L) ↦ hx.1)).integrableOn_Icc.mono_set
            Ioc_subset_Icc_self
      have hcont : ContinuousOn (fun x ↦ 2 * airyNoiseDeriv B x) (Icc 0 L) :=
        continuousOn_const.mul ((continuousOn_airyNoiseDeriv hB.continuousOn).mono
          (fun x hx ↦ hx.1))
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      refine (hbd.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
        (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact hM x (Ioc_subset_Icc_self hx))).congr (Eventually.of_forall fun x ↦ by ring)
    exact ((hf_int.mono_measure (restrict_le_airyMeasure hsubL)).sub h2).congr
      (Eventually.of_forall fun x ↦ by dsimp only [f, Pi.sub_apply]; ring)
  have hpart2 : IntegrableOn (fun x ↦ 2 * airyNoiseDeriv B x * airyEval u x * airyEval v x)
      (Ioc (0 : ℝ) L) volume := by
    have hbd : IntegrableOn (fun x ↦ airyEval u x * airyEval v x) (Ioc (0 : ℝ) L) volume :=
      (((continuousOn_airyEval u).mul (continuousOn_airyEval v)).mono
        (fun x (hx : x ∈ Icc (0 : ℝ) L) ↦ hx.1)).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
    have hcont : ContinuousOn (fun x ↦ 2 * airyNoiseDeriv B x) (Icc 0 L) :=
      continuousOn_const.mul ((continuousOn_airyNoiseDeriv hB.continuousOn).mono (fun x hx ↦ hx.1))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine (hbd.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hM x (Ioc_subset_Icc_self hx))).congr (Eventually.of_forall fun x ↦ by ring)
  have hpart3 : IntegrableOn (fun x ↦ 2 * airyNoiseSmooth B x *
      (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) (Ioc (0 : ℝ) L) volume := by
    have hcont : ContinuousOn (fun x ↦ 2 * airyNoiseSmooth B x) (Icc 0 L) :=
      continuousOn_const.mul ((continuousOn_airyNoiseSmooth hB.continuousOn).mono (fun x hx ↦ hx.1))
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    have hprod_int : IntegrableOn (fun x ↦ airyDeriv u x * airyEval v x +
        airyEval u x * airyDeriv v x) (Ioc (0 : ℝ) L) volume := by
      have hu1 := integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl (b := L)
      have hv1 := integrableOn_Ioc_of_airyL2 (airyDeriv v) le_rfl (b := L)
      obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_airyEval u).mono (fun x hx ↦ hx.1))
      obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((continuousOn_airyEval v).mono (fun x hx ↦ hx.1))
      refine (hu1.mul_bdd ((continuousOn_airyEval v).aestronglyMeasurable measurableSet_Ici
        |>.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ Ioc 0 L) ↦ hx.1.le) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact hMv x (Ioc_subset_Icc_self hx))).add ?_
      exact (hv1.bdd_mul ((continuousOn_airyEval u).aestronglyMeasurable measurableSet_Ici
        |>.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ Ioc 0 L) ↦ hx.1.le) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact hMu x (Ioc_subset_Icc_self hx)))
    exact hprod_int.bdd_mul (hcont.aestronglyMeasurable measurableSet_Icc |>.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hM x (Ioc_subset_Icc_self hx))
  have hf_split : ∫ x in Ioc (0 : ℝ) L, f x =
      (∫ x in Ioc (0 : ℝ) L, (airyDeriv u x * airyDeriv v x + x * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x))) +
      2 * ∫ x in Ioc (0 : ℝ) L, airyNoiseDeriv B x * (airyEval u x * airyEval v x) := by
    have hpart2' : IntegrableOn (fun x ↦ 2 * (airyNoiseDeriv B x * (airyEval u x * airyEval v x)))
        (Ioc (0 : ℝ) L) volume :=
      hpart2.congr (Eventually.of_forall fun _ ↦ by ring)
    rw [← integral_const_mul, ← integral_add hpart1 hpart2']
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    dsimp only [f]; ring
  rw [hf_split, hibp, mul_neg, ← integral_const_mul]
  have heq_sub := integral_sub hpart1 hpart3
  have hcomm : ∫ x in Ioc (0 : ℝ) L, 2 * (airyNoiseSmooth B x *
      (airyEval u x * airyDeriv v x + airyDeriv u x * airyEval v x)) =
      ∫ x in Ioc (0 : ℝ) L, 2 * airyNoiseSmooth B x *
        (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [hcomm, ← sub_eq_add_neg, ← heq_sub]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
  rw [airyNoiseOsc_def]; ring

/-- Adding a positive ramp `δ * min(·, 1)` to `B` shifts `airyForm` by
`+ 2 δ ∫_0^1 u(x) v(x) dx`. -/
theorem airyForm_add_min_one (B : ℝ → ℝ) {C δ : ℝ} (hB : IsAdmissibleNoise B C) (hδ : 0 ≤ δ)
    (u v : AiryFormSpace) :
    airyForm (fun x ↦ B x + δ * min x 1) (hB.add (isAdmissibleNoise_min_one hδ)) u v =
      airyForm B hB u v + 2 * δ * ∫ x in Ioc (0 : ℝ) 1, airyEval u x * airyEval v x := by
  set B' : ℝ → ℝ := fun x ↦ B x + δ * min x 1
  set r : ℝ → ℝ := fun x ↦ δ * min x 1
  have hr_deriv (x : ℝ) (hx : 0 ≤ x) :
      airyNoiseDeriv r x = if x ≤ 1 then δ * (1 - x) else 0 := by
    rw [airyNoiseDeriv_def]
    dsimp only [r]
    rw [min_eq_right (by linarith : (1 : ℝ) ≤ x + 1)]
    split_ifs with h1
    · rw [min_eq_left h1]; ring
    · rw [min_eq_right (not_le.mp h1).le]; ring
  have hr_osc (x : ℝ) (hx : 0 ≤ x) :
      airyNoiseOsc r x = if x ≤ 1 then δ * ((x ^ 2 - 1) / 2) else 0 := by
    rw [airyNoiseOsc_def, airyNoiseSmooth_def]
    dsimp only [r]
    rw [intervalIntegral.integral_const_mul]
    split_ifs with h1
    · rw [min_eq_left h1]
      have hsplit : ∫ t in x..(x + 1), min t (1 : ℝ) =
          (∫ t in x..(1 : ℝ), min t (1 : ℝ)) + ∫ t in (1 : ℝ)..(x + 1), min t (1 : ℝ) :=
        (intervalIntegral.integral_add_adjacent_intervals
          ((continuous_id.min continuous_const).intervalIntegrable _ _)
          ((continuous_id.min continuous_const).intervalIntegrable _ _)).symm
      have hi1 : ∫ t in x..(1 : ℝ), min t (1 : ℝ) = (1 - x ^ 2) / 2 := by
        rw [intervalIntegral.integral_congr (g := fun t : ℝ ↦ t) fun t ht ↦ by
          rw [uIcc_of_le h1] at ht; exact min_eq_left ht.2]
        rw [integral_id]; ring
      have hi2 : ∫ t in (1 : ℝ)..(x + 1), min t (1 : ℝ) = x := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht; exact min_eq_right ht.1]
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [hsplit, hi1, hi2]; ring
    · have hgt : 1 < x := not_le.mp h1
      rw [min_eq_right hgt.le, intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht; exact min_eq_right (by linarith [ht.1])]
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  -- Difference of forms is supported on `(0, 1]`!
  have hdiff : airyForm B' (hB.add (isAdmissibleNoise_min_one hδ)) u v - airyForm B hB u v =
      2 * δ * ∫ x in Ioc (0 : ℝ) 1,
        ((1 - x) * (airyEval u x * airyEval v x) -
          ((x ^ 2 - 1) / 2) * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) := by
    rw [airyForm_apply_eq_integral, airyForm_apply_eq_integral]
    -- Use linearity of `airyNoiseDeriv` and `airyNoiseOsc`.
    have hadd_d (x : ℝ) : airyNoiseDeriv B' x = airyNoiseDeriv B x + airyNoiseDeriv r x := by
      simp only [airyNoiseDeriv_def, B', r]; ring
    have hadd_o (x : ℝ) (hx : 0 ≤ x) : airyNoiseOsc B' x = airyNoiseOsc B x + airyNoiseOsc r x := by
      simp only [airyNoiseOsc_def, airyNoiseSmooth_def, B', r]
      have h1 : IntervalIntegrable B volume x (x + 1) :=
        (hB.continuousOn.mono fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht
          exact (by linarith [ht.1] : (0 : ℝ) ≤ t)).intervalIntegrable
      have h2 : IntervalIntegrable (fun t ↦ δ * min t 1) volume x (x + 1) :=
        (continuous_const.mul (continuous_id.min continuous_const)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add h1 h2]; ring
    -- Subtract the two integrable integrands.
    have hint_B := integrable_airyForm_integrand B hB u v
    have hint_B' := integrable_airyForm_integrand B' (hB.add (isAdmissibleNoise_min_one hδ)) u v
    rw [← integral_sub hint_B' hint_B]
    have hcongr : ∫ x, ((airyDeriv u x * airyDeriv v x +
        (x + 2 * airyNoiseDeriv B' x) * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B' x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) -
        (airyDeriv u x * airyDeriv v x +
        (x + 2 * airyNoiseDeriv B x) * airyEval u x * airyEval v x -
        2 * airyNoiseOsc B x * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)))
        ∂airyMeasure =
        ∫ x, Set.indicator (Ioc (0 : ℝ) 1) (fun x ↦ 2 * δ *
          ((1 - x) * (airyEval u x * airyEval v x) -
            ((x ^ 2 - 1) / 2) * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x))) x
          ∂airyMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
      rw [hadd_d x, hadd_o x hx.le, hr_deriv x hx.le, hr_osc x hx.le]
      by_cases h1 : x ≤ 1
      · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx, h1⟩),
          ite_eq_left h1, ite_eq_left h1]; ring
      · rw [Set.indicator_of_notMem (show x ∉ Ioc (0 : ℝ) 1 from fun h ↦ h1 h.2),
          ite_eq_right h1, ite_eq_right h1]; ring
    rw [hcongr, integral_indicator measurableSet_Ioc]
    have hmeas_eq : airyMeasure.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioc (0 : ℝ) 1) := by
      rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ hx.1)]
    rw [hmeas_eq, integral_const_mul]
  -- Apply `integral_mul_airyEval_mul_eq` with `ψ(x) = (x^2 - 1) / 2`, `ψ'(x) = x`, `ψ(1) = 0`.
  have hibp := integral_mul_airyEval_mul_eq u v zero_le_one
    (ψ := fun x : ℝ ↦ (x ^ 2 - 1) / 2) (ψ' := fun x : ℝ ↦ x)
    (continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (fun t ht ↦ by
      rw [← intervalIntegral.integral_of_le ht.2, integral_id]; ring)
  simp only [one_pow, sub_self, zero_div, zero_mul, zero_sub] at hibp
  have hi1 : IntegrableOn (fun x ↦ (1 - x) * (airyEval u x * airyEval v x))
      (Ioc (0 : ℝ) 1) volume :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (((continuousOn_airyEval u).mul (continuousOn_airyEval v)).mono
        (fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ hx.1)))
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hi2 : IntegrableOn (fun x ↦ ((x ^ 2 - 1) / 2) *
      (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) (Ioc (0 : ℝ) 1) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun x : ℝ ↦ (x ^ 2 - 1) / 2) (Continuous.continuousOn (by fun_prop))
    obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_airyEval u).mono (fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ hx.1))
    obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_airyEval v).mono (fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ hx.1))
    have hu1 := integrableOn_Ioc_of_airyL2 (airyDeriv u) le_rfl (b := 1)
    have hv1 := integrableOn_Ioc_of_airyL2 (airyDeriv v) le_rfl (b := 1)
    have hprod := (hu1.mul_bdd ((continuousOn_airyEval v).aestronglyMeasurable measurableSet_Ici
      |>.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ hx.1.le) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hMv x (Ioc_subset_Icc_self hx))).add
      (hv1.bdd_mul ((continuousOn_airyEval u).aestronglyMeasurable measurableSet_Ici
        |>.mono_measure (Measure.restrict_mono (fun x (hx : x ∈ Ioc (0 : ℝ) 1) ↦ hx.1.le) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hMu x (Ioc_subset_Icc_self hx)))
    exact hprod.bdd_mul (Continuous.aestronglyMeasurable (by fun_prop))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hM x (Ioc_subset_Icc_self hx))
  have hi3 : IntegrableOn (fun x ↦ x * (airyEval u x * airyEval v x)) (Ioc (0 : ℝ) 1) volume :=
    ((continuous_id.continuousOn).mul
      (((continuousOn_airyEval u).mul (continuousOn_airyEval v)).mono
        (fun x (hx : x ∈ Icc (0 : ℝ) 1) ↦ hx.1)))
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hibp' : -∫ x in Ioc (0 : ℝ) 1, ((x ^ 2 - 1) / 2) *
      (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x) =
      ∫ x in Ioc (0 : ℝ) 1, x * (airyEval u x * airyEval v x) := by
    rw [hibp]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hsum_eq : ∫ x in Ioc (0 : ℝ) 1, ((1 - x) * (airyEval u x * airyEval v x) +
      x * (airyEval u x * airyEval v x)) = ∫ x in Ioc (0 : ℝ) 1, airyEval u x * airyEval v x :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hsub_i := integral_sub hi1 hi2
  have hadd_i := integral_add hi1 hi3
  have hint_eq : ∫ x in Ioc (0 : ℝ) 1,
      ((1 - x) * (airyEval u x * airyEval v x) -
        ((x ^ 2 - 1) / 2) * (airyDeriv u x * airyEval v x + airyEval u x * airyDeriv v x)) =
      ∫ x in Ioc (0 : ℝ) 1, airyEval u x * airyEval v x := by
    linarith
  rw [hint_eq] at hdiff
  dsimp only [B'] at hdiff
  linarith

/-! ### Explicit Gårding inequality -/

/-- Explicit Gårding shift constant `β(C) = 1 + 4 C^2 + 64 C^4`. -/
def airyGardingShift (C : ℝ) : ℝ := 1 + 4 * C ^ 2 + 64 * C ^ 4

/-- Definitional unfolding of `ProbabilityTheory.airyGardingShift`. -/
theorem airyGardingShift_def (C : ℝ) : airyGardingShift C = 1 + 4 * C ^ 2 + 64 * C ^ 4 := by rfl

/-- **Explicit Gårding inequality** for `airyForm B hB`:
`(1 / 2) * ‖u‖ ^ 2 ≤ airyForm B hB u u + airyGardingShift C * ‖airyFormInclusion u‖ ^ 2`. -/
theorem airyForm_garding (B : ℝ → ℝ) {C : ℝ} (hB : IsAdmissibleNoise B C) (u : AiryFormSpace) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      airyForm B hB u u + airyGardingShift C * ‖airyFormInclusion u‖ ^ 2 := by
  rw [airyFormSpace_norm_sq_eq, airyForm_apply_eq_integral, airyGardingShift_def]
  have hd_sq : ‖airyDeriv u‖ ^ 2 = ∫ x, (airyDeriv u x) ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [sq])
  have hw_sq : ‖airyWeight u‖ ^ 2 = ∫ x, (1 + x) * (airyEval u x) ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u] with x (hx : 0 < x) hw
    rw [RCLike.inner_apply, conj_trivial, hw, ← sq, mul_pow, Real.sq_sqrt (by linarith)]
  have hj_sq : ‖airyFormInclusion u‖ ^ 2 = ∫ x, (airyEval u x) ^ 2 ∂airyMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [airyFormInclusion_ae_eq u] with x hj
    rw [RCLike.inner_apply, conj_trivial, hj, sq]
  have hint_d : Integrable (fun x ↦ (airyDeriv u x) ^ 2) airyMeasure :=
    (Lp.memLp (airyDeriv u)).integrable_sq
  have hint_w : Integrable (fun x ↦ (1 + x) * (airyEval u x) ^ 2) airyMeasure := by
    refine (Lp.memLp (airyWeight u)).integrable_sq.congr ?_
    filter_upwards [ae_pos_airyMeasure, airyWeight_ae_eq u] with x (hx : 0 < x) hw
    rw [hw, mul_pow, Real.sq_sqrt (by linarith)]
  have hint_j : Integrable (fun x ↦ (airyEval u x) ^ 2) airyMeasure := by
    refine (Lp.memLp (airyFormInclusion u)).integrable_sq.congr ?_
    filter_upwards [airyFormInclusion_ae_eq u] with x hj
    rw [hj]
  have hint_q := integrable_airyForm_integrand B hB u u
  rw [hd_sq, hw_sq, hj_sq, ← integral_add hint_d hint_w, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hint_q (hint_j.const_mul _)]
  refine integral_mono_ae ((hint_d.add hint_w).const_mul _)
    (hint_q.add (hint_j.const_mul _)) ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  have h1x : 0 < 1 + x := by linarith
  have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1x.le
  have hq : (1 + x) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (1 + x) := rpow_quarter_le_sqrt hx.le
  have hq2 : ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (1 + x) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1x.le]; norm_num
  have hd_bd : |airyNoiseDeriv B x| ≤ C * Real.sqrt (1 + x) :=
    (abs_airyNoiseDeriv_le hB hx.le).trans (mul_le_mul_of_nonneg_left hq hB.nonneg)
  have hd_est : 2 * |airyNoiseDeriv B x| ≤ (1 / 4 : ℝ) * (1 + x) + 4 * C ^ 2 := by
    have h0 := sq_nonneg ((1 / 2 : ℝ) * Real.sqrt (1 + x) - 2 * C)
    nlinarith [hsq, hd_bd]
  have ho_bd : |airyNoiseOsc B x| ≤ C * (1 + x) ^ ((1 : ℝ) / 4) := abs_airyNoiseOsc_le hB hx.le
  have ho_sq : airyNoiseOsc B x ^ 2 ≤ C ^ 2 * Real.sqrt (1 + x) := by
    rw [← sq_abs]
    have hnonneg : 0 ≤ C * (1 + x) ^ ((1 : ℝ) / 4) := mul_nonneg hB.nonneg (by positivity)
    calc |airyNoiseOsc B x| ^ 2 ≤ (C * (1 + x) ^ ((1 : ℝ) / 4)) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (airyNoiseOsc B x)]) ho_bd
      _ = C ^ 2 * ((1 + x) ^ ((1 : ℝ) / 4)) ^ 2 := mul_pow _ _ _
      _ = C ^ 2 * Real.sqrt (1 + x) := by rw [hq2]
  have ho_est : 4 * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| ≤
      (1 / 2 : ℝ) * (airyDeriv u x) ^ 2 +
        ((1 / 4 : ℝ) * (1 + x) + 64 * C ^ 4) * (airyEval u x) ^ 2 := by
    have h0 := sq_nonneg ((1 / Real.sqrt 2) * |airyDeriv u x| -
      2 * Real.sqrt 2 * |airyNoiseOsc B x| * |airyEval u x|)
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hcs1 : 4 * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| ≤
        (1 / 2 : ℝ) * (airyDeriv u x) ^ 2 + 8 * airyNoiseOsc B x ^ 2 * (airyEval u x) ^ 2 := by
      have h1 : (1 / Real.sqrt 2 * |airyDeriv u x|) ^ 2 = (1 / 2 : ℝ) * (airyDeriv u x) ^ 2 := by
        rw [mul_pow, one_div, inv_pow, hs2, sq_abs]; ring
      have h2 : (2 * Real.sqrt 2 * |airyNoiseOsc B x| * |airyEval u x|) ^ 2 =
          8 * airyNoiseOsc B x ^ 2 * (airyEval u x) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, hs2, sq_abs, sq_abs]; ring
      have h3 : 2 * (1 / Real.sqrt 2 * |airyDeriv u x|) *
          (2 * Real.sqrt 2 * |airyNoiseOsc B x| * |airyEval u x|) =
          4 * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| := by
        field_simp [hs2pos.ne']; ring
      nlinarith [h0, h1, h2, h3]
    have hcs2 : 8 * C ^ 2 * Real.sqrt (1 + x) ≤ (1 / 4 : ℝ) * (1 + x) + 64 * C ^ 4 := by
      have h4 := sq_nonneg ((1 / 2 : ℝ) * Real.sqrt (1 + x) - 8 * C ^ 2)
      nlinarith [hsq]
    nlinarith [sq_nonneg (airyEval u x), ho_sq, hcs1, hcs2]
  have habs_d : -(2 * |airyNoiseDeriv B x|) * (airyEval u x) ^ 2 ≤
      2 * airyNoiseDeriv B x * airyEval u x * airyEval u x := by
    have hle : -|airyNoiseDeriv B x| ≤ airyNoiseDeriv B x := neg_abs_le _
    nlinarith [sq_nonneg (airyEval u x)]
  have habs_o : -(4 * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x|) ≤
      -(2 * airyNoiseOsc B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) := by
    have hle : 2 * airyNoiseOsc B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)
        ≤ 4 * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| := by
      calc 2 * airyNoiseOsc B x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)
          = 4 * (airyNoiseOsc B x * airyDeriv u x * airyEval u x) := by ring
        _ ≤ 4 * |airyNoiseOsc B x * airyDeriv u x * airyEval u x| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
        _ = 4 * |airyNoiseOsc B x| * |airyDeriv u x| * |airyEval u x| := by
            rw [abs_mul, abs_mul]; ring
    linarith
  nlinarith [sq_nonneg (airyEval u x), hd_est, ho_est, habs_d, habs_o]

end ProbabilityTheory
