/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickReduce
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickWolff

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Carleson Sum Closure, $C^2$ Quintic Cutoff, and Bounded $\bar\partial$-Solutions

This module provides auxiliary analytic primitives for the Wolff exponential reduction:
1. Additivity of `IsDiscCarlesonWith`.
2. An explicit $C^2$ quintic Hermite cutoff `quinticStep` with quantitative derivative bounds.
3. Wirtinger derivative formulas for conjugates and squared moduli of holomorphic functions.
4. Qualitative interior boundedness of Wolff $\bar\partial$-solutions via the Cauchy transform.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickCutoff

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickReduce

/-! ### Part 1: Carleson sum closure and explicit $C^2$ quintic cutoff -/

/-- Additivity of `IsDiscCarlesonWith`. -/
lemma isDiscCarlesonWith_add {A₁ A₂ : ℝ≥0} {w₁ w₂ : ℂ → ℝ≥0∞}
    (hw₁ : IsDiscCarlesonWith A₁ w₁) (hw₂ : IsDiscCarlesonWith A₂ w₂)
    (hm₁ : Measurable w₁) (hm₂ : Measurable w₂) :
    IsDiscCarlesonWith (A₁ + A₂) (fun z ↦ w₁ z + w₂ z) := by
  have hm_dens : ∀ w : ℂ → ℝ≥0∞, Measurable w →
      Measurable (fun p : UnitAddCircle × ℝ ↦
        ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w (upperToDisc p)) := fun w hw ↦
    (ENNReal.continuous_ofReal.measurable.comp
      (continuous_const.mul (continuous_const.sub continuous_snd)).measurable).mul
      (hw.comp continuous_upperToDisc.measurable)
  have h1 := hm_dens w₁ hm₁
  have h2 := hm_dens w₂ hm₂
  have hadd_pt : ∀ p : UnitAddCircle × ℝ,
      ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * (w₁ (upperToDisc p) + w₂ (upperToDisc p)) =
        ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p) +
          ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p) :=
    fun p ↦ mul_add _ _ _
  refine ⟨?_, fun x r hr ↦ ?_⟩
  · have hmeas0 : MeasurableSet ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Iic
    calc discWeightMeasure (fun z ↦ w₁ z + w₂ z) ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ))
        = ∫⁻ p in (univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ),
            (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p) +
              ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p))
            ∂(μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
          (MeasureTheory.withDensity_apply _ hmeas0).trans (lintegral_congr hadd_pt)
      _ = discWeightMeasure w₁ ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) +
            discWeightMeasure w₂ ((univ : Set UnitAddCircle) ×ˢ Iic (0 : ℝ)) := by
          rw [lintegral_add_left h1]
          exact congrArg₂ (· + ·) (MeasureTheory.withDensity_apply _ hmeas0).symm
            (MeasureTheory.withDensity_apply _ hmeas0).symm
      _ = 0 := by rw [hw₁.1, hw₂.1, add_zero]
  · have hmeas : MeasurableSet (MeasureTheory.carlesonTent x r) :=
      MeasureTheory.measurableSet_carlesonTent x r
    calc discWeightMeasure (fun z ↦ w₁ z + w₂ z) (MeasureTheory.carlesonTent x r)
        = ∫⁻ p in MeasureTheory.carlesonTent x r,
            (ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₁ (upperToDisc p) +
              ENNReal.ofReal (2 * Real.pi * (1 - p.2)) * w₂ (upperToDisc p))
            ∂(μT.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
          (MeasureTheory.withDensity_apply _ hmeas).trans (lintegral_congr hadd_pt)
      _ = discWeightMeasure w₁ (MeasureTheory.carlesonTent x r) +
            discWeightMeasure w₂ (MeasureTheory.carlesonTent x r) := by
          rw [lintegral_add_left h1]
          exact congrArg₂ (· + ·) (MeasureTheory.withDensity_apply _ hmeas).symm
            (MeasureTheory.withDensity_apply _ hmeas).symm
      _ ≤ (A₁ : ℝ≥0∞) * μT (ball x r) + (A₂ : ℝ≥0∞) * μT (ball x r) :=
          add_le_add (hw₁.2 x hr) (hw₂.2 x hr)
      _ = (((A₁ + A₂ : ℝ≥0) : ℝ≥0∞)) * μT (ball x r) := by
          rw [ENNReal.coe_add, add_mul]

/-- Explicit $C^2$ quintic Hermite step function equal to `1` on `(-∞, 0]` and `0` on `[1, ∞)`. -/
def quinticStep (s : ℝ) : ℝ :=
  if s ≤ 0 then 1 else if s < 1 then 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 else 0

/-- First derivative of `quinticStep`. -/
def quinticStepDeriv (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then -30 * s ^ 2 * (1 - s) ^ 2 else 0

/-- Second derivative of `quinticStep`. -/
def quinticStepDeriv2 (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then -60 * s * (1 - s) * (1 - 2 * s) else 0

@[simp]
lemma quinticStep_of_nonpos {s : ℝ} (hs : s ≤ 0) : quinticStep s = 1 := by
  simp [quinticStep, hs]

@[simp]
lemma quinticStep_of_one_le {s : ℝ} (hs : 1 ≤ s) : quinticStep s = 0 := by
  have h1 : ¬ s ≤ 0 := by linarith
  have h2 : ¬ s < 1 := by linarith
  simp [quinticStep, h1, h2]

@[simp]
lemma quinticStepDeriv_of_nonpos {s : ℝ} (hs : s ≤ 0) : quinticStepDeriv s = 0 := by
  have h : ¬ (0 < s ∧ s < 1) := fun h ↦ by linarith [h.1]
  simp [quinticStepDeriv, h]

@[simp]
lemma quinticStepDeriv_of_one_le {s : ℝ} (hs : 1 ≤ s) : quinticStepDeriv s = 0 := by
  have h : ¬ (0 < s ∧ s < 1) := fun h ↦ by linarith [h.2]
  simp [quinticStepDeriv, h]

lemma quinticStep_mem_Icc (s : ℝ) : 0 ≤ quinticStep s ∧ quinticStep s ≤ 1 := by
  dsimp only [quinticStep]
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1
    have h1ms : 0 ≤ 1 - s := by linarith
    have hs0 : 0 ≤ s := h1.le
    have hlow : 0 ≤ 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 := by
      have : 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 =
          (1 - s) ^ 3 * (1 + 3 * s + 6 * s ^ 2) := by ring
      rw [this]; positivity
    have hup : 1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5 ≤ 1 := by
      have : 1 - (1 - 10 * s ^ 3 + 15 * s ^ 4 - 6 * s ^ 5) =
          s ^ 3 * (10 - 15 * s + 6 * s ^ 2) := by ring
      have hq : 0 ≤ 10 - 15 * s + 6 * s ^ 2 := by nlinarith
      linarith [mul_nonneg (pow_nonneg hs0 3) hq]
    exact ⟨hlow, hup⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma abs_quinticStepDeriv_le (s : ℝ) : |quinticStepDeriv s| ≤ 2 := by
  dsimp only [quinticStepDeriv]
  split_ifs with h
  · have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hnn : 0 ≤ s * (1 - s) := mul_nonneg h.1.le (by linarith [h.2])
    have hsq : (s * (1 - s)) ^ 2 ≤ 1 / 16 := by nlinarith
    rw [show -30 * s ^ 2 * (1 - s) ^ 2 = -(30 * (s * (1 - s)) ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
    linarith
  · norm_num

lemma abs_quinticStepDeriv2_le (s : ℝ) : |quinticStepDeriv2 s| ≤ 15 := by
  dsimp only [quinticStepDeriv2]
  split_ifs with h
  · have hprod : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
    have hnn : 0 ≤ s * (1 - s) := mul_nonneg h.1.le (by linarith [h.2])
    have h2 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [show -60 * s * (1 - s) * (1 - 2 * s) = (-60) * (s * (1 - s)) * (1 - 2 * s) by ring,
      abs_mul, abs_mul, abs_of_neg (by norm_num : (-60 : ℝ) < 0), abs_of_nonneg hnn]
    nlinarith
  · norm_num

private lemma hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {d a : ℝ}
    (hl : HasDerivWithinAt f d (Iic a) a) (hr : HasDerivWithinAt f d (Ici a) a) :
    HasDerivAt f d a := by
  have hu := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu

lemma hasDerivAt_quinticStep (s : ℝ) :
    HasDerivAt quinticStep (quinticStepDeriv s) s := by
  let p : ℝ → ℝ := fun x ↦ 1 - 10 * x ^ 3 + 15 * x ^ 4 - 6 * x ^ 5
  have hp_deriv : ∀ x : ℝ, HasDerivAt p (-30 * x ^ 2 * (1 - x) ^ 2) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 10 * t ^ 3 + 15 * t ^ 4 - 6 * t ^ 5)
        (0 - 10 * (3 * x ^ 2) + 15 * (4 * x ^ 3) - 6 * (5 * x ^ 4)) x := by
      have hx3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hx4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
        simpa using hasDerivAt_pow 4 x
      have hx5 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ 4) x := by
        simpa using hasDerivAt_pow 5 x
      exact (((hasDerivAt_const x (1 : ℝ)).sub (hx3.const_mul 10)).add
        (hx4.const_mul 15)).sub (hx5.const_mul 6)
    convert h1 using 1; ring
  rcases lt_trichotomy s 0 with hlt0 | rfl | hgt0
  · have hev : quinticStep =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt0] with x hx
      exact quinticStep_of_nonpos (le_of_lt hx)
    rw [quinticStepDeriv_of_nonpos hlt0.le]
    exact (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [quinticStepDeriv_of_nonpos le_rfl]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hev : quinticStep =ᶠ[𝓝[Iic 0] 0] fun _ ↦ (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact quinticStep_of_nonpos hx
      exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (quinticStep_of_nonpos le_rfl)
    · have hev : quinticStep =ᶠ[𝓝[Ici 0] 0] p := by
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with x ⟨hx0, hx1⟩
        have hx1' : x < 1 := mem_Iio.mp hx1
        by_cases h0 : x = 0
        · subst h0; simp [quinticStep, p]
        · have hgt : ¬ x ≤ 0 := not_le.mpr (lt_of_le_of_ne hx0 (Ne.symm h0))
          simp [quinticStep, hgt, hx1', p]
      have h0 : HasDerivAt p 0 0 := by simpa using hp_deriv 0
      exact h0.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [quinticStep, p])
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · have hev : quinticStep =ᶠ[𝓝 s] p := by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
        have hgt : ¬ x ≤ 0 := not_le.mpr hx.1
        simp [quinticStep, hgt, hx.2, p]
      have hmem : 0 < s ∧ s < 1 := ⟨hgt0, hlt1⟩
      simp only [quinticStepDeriv, hmem, and_self, ↓reduceIte]
      exact (hp_deriv s).congr_of_eventuallyEq hev
    · rw [quinticStepDeriv_of_one_le le_rfl]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hev : quinticStep =ᶠ[𝓝[Iic 1] 1] p := by
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with x ⟨hx1, hx0⟩
          have hx0' : 0 < x := mem_Ioi.mp hx0
          by_cases h1 : x = 1
          · subst h1; simp [quinticStep, p]; norm_num
          · have hlt : x < 1 := lt_of_le_of_ne hx1 h1
            have hgt : ¬ x ≤ 0 := not_le.mpr hx0'
            simp [quinticStep, hgt, hlt, p]
        have h1 : HasDerivAt p 0 1 := by simpa using hp_deriv 1
        exact h1.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [quinticStep, p]; norm_num)
      · have hev : quinticStep =ᶠ[𝓝[Ici 1] 1] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact quinticStep_of_one_le hx
        exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (quinticStep_of_one_le le_rfl)
    · have hev : quinticStep =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        exact quinticStep_of_one_le hx.le
      rw [quinticStepDeriv_of_one_le hgt1.le]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_quinticStepDeriv (s : ℝ) :
    HasDerivAt quinticStepDeriv (quinticStepDeriv2 s) s := by
  let q : ℝ → ℝ := fun x ↦ -30 * x ^ 2 * (1 - x) ^ 2
  have hq_deriv : ∀ x : ℝ, HasDerivAt q (-60 * x * (1 - x) * (1 - 2 * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-30 : ℝ) * t ^ 2) ((-30) * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-30 : ℝ)
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      have h : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - x) * (-1)) x := by
      have h : HasDerivAt (fun t : ℝ ↦ (1 - t) * (1 - t)) ((-1) * (1 - x) + (1 - x) * (-1)) x :=
        hsub.mul hsub
      convert h using 1
      · funext t; ring
      · ring
    convert h1.mul h2 using 1; ring
  rcases lt_trichotomy s 0 with hlt0 | rfl | hgt0
  · have hev : quinticStepDeriv =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt0] with x hx
      exact quinticStepDeriv_of_nonpos hx.le
    have h0 : quinticStepDeriv2 s = 0 := by
      have : ¬ (0 < s ∧ s < 1) := fun h ↦ by linarith [h.1]
      simp [quinticStepDeriv2, this]
    rw [h0]
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : quinticStepDeriv2 0 = 0 := by simp [quinticStepDeriv2]
    rw [h0]
    refine hasDerivAt_of_Iic_Ici ?_ ?_
    · have hev : quinticStepDeriv =ᶠ[𝓝[Iic 0] 0] fun _ ↦ (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact quinticStepDeriv_of_nonpos hx
      exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
        (quinticStepDeriv_of_nonpos le_rfl)
    · have hev : quinticStepDeriv =ᶠ[𝓝[Ici 0] 0] q := by
        filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))] with x ⟨hx0, hx1⟩
        have hx1' : x < 1 := mem_Iio.mp hx1
        by_cases hx : x = 0
        · subst hx; simp [quinticStepDeriv, q]
        · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
          simp [quinticStepDeriv, hpos, hx1', q]
      have hq0 : HasDerivAt q 0 0 := by simpa using hq_deriv 0
      exact hq0.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [quinticStepDeriv, q])
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · have hev : quinticStepDeriv =ᶠ[𝓝 s] q := by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
        simp [quinticStepDeriv, hx.1, hx.2, q]
      have hmem : 0 < s ∧ s < 1 := ⟨hgt0, hlt1⟩
      simp only [quinticStepDeriv2, hmem, and_self, ↓reduceIte]
      exact (hq_deriv s).congr_of_eventuallyEq hev
    · have h0 : quinticStepDeriv2 1 = 0 := by simp [quinticStepDeriv2]
      rw [h0]
      refine hasDerivAt_of_Iic_Ici ?_ ?_
      · have hev : quinticStepDeriv =ᶠ[𝓝[Iic 1] 1] q := by
          filter_upwards [inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))] with x ⟨hx1, hx0⟩
          have hx0' : 0 < x := mem_Ioi.mp hx0
          by_cases hx : x = 1
          · subst hx; simp [quinticStepDeriv, q]
          · have hlt : x < 1 := lt_of_le_of_ne hx1 hx
            simp [quinticStepDeriv, hx0', hlt, q]
        have hq1 : HasDerivAt q 0 1 := by simpa using hq_deriv 1
        exact hq1.hasDerivWithinAt.congr_of_eventuallyEq hev (by simp [quinticStepDeriv, q])
      · have hev : quinticStepDeriv =ᶠ[𝓝[Ici 1] 1] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with x hx
          exact quinticStepDeriv_of_one_le hx
        exact (hasDerivAt_const (1 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hev
          (quinticStepDeriv_of_one_le le_rfl)
    · have hev : quinticStepDeriv =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        exact quinticStepDeriv_of_one_le hx.le
      have h0 : quinticStepDeriv2 s = 0 := by
        have : ¬ (0 < s ∧ s < 1) := fun h ↦ by linarith [h.2]
        simp [quinticStepDeriv2, this]
      rw [h0]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev

private lemma continuous_quinticStepDeriv2 : Continuous quinticStepDeriv2 := by
  let r : ℝ → ℝ := fun x ↦ -60 * x * (1 - x) * (1 - 2 * x)
  have hr : Continuous r := by fun_prop
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hlt0 | rfl | hgt0
  · exact (continuousAt_const (y := (0 : ℝ))).congr (by
      filter_upwards [Iio_mem_nhds hlt0] with x hx
      have hx' : x < 0 := mem_Iio.mp hx
      have : ¬ (0 < x ∧ x < 1) := fun h ↦ by linarith [h.1]
      simp [quinticStepDeriv2, this])
  · rw [ContinuousAt, show quinticStepDeriv2 0 = 0 by simp [quinticStepDeriv2], Metric.tendsto_nhds]
    intro ε hε
    have hr0 : Tendsto r (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h0 : r 0 = 0 := by norm_num [r]
      simpa [h0] using hr.continuousAt (x := 0) |>.tendsto
    have hev := (Metric.tendsto_nhds.mp hr0) ε hε
    filter_upwards [hev, Iio_mem_nhds zero_lt_one] with x hxr hx1
    have hx1' : x < 1 := mem_Iio.mp hx1
    by_cases h0 : 0 < x
    · have : quinticStepDeriv2 x = r x := by simp [quinticStepDeriv2, h0, hx1', r]
      rw [this]; exact hxr
    · simp [quinticStepDeriv2, h0, hε]
  · rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
    · exact hr.continuousAt.congr (by
        filter_upwards [Ioo_mem_nhds hgt0 hlt1] with x hx
        simp [quinticStepDeriv2, hx.1, hx.2, r])
    · rw [ContinuousAt, show quinticStepDeriv2 1 = 0 by simp [quinticStepDeriv2],
        Metric.tendsto_nhds]
      intro ε hε
      have hr1 : Tendsto r (𝓝 (1 : ℝ)) (𝓝 0) := by
        have h1 : r 1 = 0 := by norm_num [r]
        simpa [h1] using hr.continuousAt (x := 1) |>.tendsto
      have hev := (Metric.tendsto_nhds.mp hr1) ε hε
      filter_upwards [hev, Ioi_mem_nhds zero_lt_one] with x hxr hx0
      have hx0' : 0 < x := mem_Ioi.mp hx0
      by_cases h1 : x < 1
      · have : quinticStepDeriv2 x = r x := by simp [quinticStepDeriv2, hx0', h1, r]
        rw [this]; exact hxr
      · simp [quinticStepDeriv2, h1, hε]
    · exact (continuousAt_const (y := (0 : ℝ))).congr (by
        filter_upwards [Ioi_mem_nhds hgt1] with x hx
        have hx' : 1 < x := mem_Ioi.mp hx
        have : ¬ (0 < x ∧ x < 1) := fun h ↦ by linarith [h.2]
        simp [quinticStepDeriv2, this])

lemma contDiff_quinticStepDeriv : ContDiff ℝ 1 quinticStepDeriv := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_quinticStepDeriv s).differentiableAt, ?_⟩
  have heq : deriv quinticStepDeriv = quinticStepDeriv2 :=
    funext fun s ↦ (hasDerivAt_quinticStepDeriv s).deriv
  rw [heq]
  exact continuous_quinticStepDeriv2

lemma contDiff_quinticStep : ContDiff ℝ 2 quinticStep := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_quinticStep s).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
  have heq : deriv quinticStep = quinticStepDeriv :=
    funext fun s ↦ (hasDerivAt_quinticStep s).deriv
  rw [heq]
  exact contDiff_quinticStepDeriv

/-! ### Part 2: Wirtinger formulas and qualitative boundedness of $\bar\partial$-solutions -/

private lemma fderiv_holo_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) (v : ℂ) :
    fderiv ℝ g z v = v * deriv g z := by
  let L : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv g z)).restrictScalars ℝ
  have h1 : HasFDerivAt g L z := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [h1.fderiv]
  change ((1 : ℂ →L[ℂ] ℂ) v) • deriv g z = v * deriv g z
  simp [smul_eq_mul]

private lemma fderiv_conj_holo_apply {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) (v : ℂ) :
    fderiv ℝ (fun w ↦ conj (g w)) z v = conj (v * deriv g z) := by
  have h2 : HasFDerivAt (fun w ↦ conj (g w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g z)) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z
      (hg.restrictScalars ℝ).hasFDerivAt
  rw [h2.fderiv]
  change conj (fderiv ℝ g z v) = conj (v * deriv g z)
  rw [fderiv_holo_apply hg]

lemma wirtingerDeriv_conj_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.wirtingerDeriv (fun w ↦ conj (g w)) z 1 = 0 := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_conj_holo_apply hg, fderiv_conj_holo_apply hg]
  simp only [smul_eq_mul, one_mul, mul_one, map_mul, Complex.conj_I]
  linear_combination (conj (deriv g z) / 2) * Complex.I_sq

lemma conjWirtingerDeriv_conj_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ conj (g w)) z 1 = conj (deriv g z) := by
  rw [TauCeti.conjWirtingerDeriv_apply, fderiv_conj_holo_apply hg, fderiv_conj_holo_apply hg]
  simp only [smul_eq_mul, one_mul, mul_one, map_mul, Complex.conj_I]
  linear_combination -(conj (deriv g z) / 2) * Complex.I_sq

lemma wirtingerDeriv_holo {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    TauCeti.wirtingerDeriv g z 1 = deriv g z := by
  rw [TauCeti.wirtingerDeriv_apply, fderiv_holo_apply hg, fderiv_holo_apply hg]
  simp only [smul_eq_mul, one_mul, mul_one]
  linear_combination -(deriv g z / 2) * Complex.I_sq

private lemma fderiv_normSq_holo {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) (v : ℂ) :
    fderiv ℝ (fun w : ℂ ↦ ‖f w‖ ^ 2) z v = (2 * (f z * conj (deriv f z * v)).re) := by
  let L₁ : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ
  have hL₁ : ∀ w : ℂ, L₁ w = w * deriv f z := fun w ↦ by
    change ((1 : ℂ →L[ℂ] ℂ) w) • deriv f z = w * deriv f z
    simp [smul_eq_mul]
  have hf1 : HasFDerivAt f L₁ z := hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hf2 : HasFDerivAt (fun w ↦ conj (f w))
      (Complex.conjCLE.toContinuousLinearMap.comp L₁) z :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp z hf1
  have h1 : HasFDerivAt (fun w : ℂ ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ))
      (f z • (Complex.conjCLE.toContinuousLinearMap.comp L₁) + conj (f z) • L₁) z := by
    refine (hf1.mul hf2).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    change ((‖f w‖ ^ 2 : ℝ) : ℂ) = f w * conj (f w)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : HasFDerivAt (fun w : ℂ ↦ ‖f w‖ ^ 2)
      (Complex.reCLM.comp
        (f z • (Complex.conjCLE.toContinuousLinearMap.comp L₁) + conj (f z) • L₁)) z := by
    refine (Complex.reCLM.hasFDerivAt.comp z h1).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    exact (Complex.ofReal_re (‖f w‖ ^ 2)).symm
  rw [hre.fderiv]
  change (f z * conj (L₁ v) + conj (f z) * L₁ v).re = 2 * (f z * conj (deriv f z * v)).re
  rw [Complex.add_re, hL₁ v]
  have hc1 : (f z * conj (v * deriv f z)).re = (f z * conj (deriv f z * v)).re := by
    rw [mul_comm v (deriv f z)]
  have hc2 : (conj (f z) * (v * deriv f z)).re = (f z * conj (deriv f z * v)).re := by
    rw [← Complex.conj_re (conj (f z) * (v * deriv f z)), map_mul, Complex.conj_conj,
      mul_comm v (deriv f z)]
  linarith

lemma wirtingerDeriv_comp_normSq {ψ : ℝ → ℝ} {d : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hψ : HasDerivAt ψ d (‖f z‖ ^ 2)) (hf : DifferentiableAt ℂ f z) :
    TauCeti.wirtingerDeriv (fun w ↦ (ψ (‖f w‖ ^ 2) : ℂ)) z 1 =
      (d : ℂ) * deriv f z * conj (f z) := by
  have hnsq_d : DifferentiableAt ℝ (fun w : ℂ ↦ ‖f w‖ ^ 2) z := by
    have h1 : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
    have heq : (fun w : ℂ ↦ ‖f w‖ ^ 2) = fun w ↦ (f w * conj (f w)).re := funext fun w ↦ by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [heq]
    exact Complex.reCLM.differentiableAt.comp z
      (h1.mul (Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z h1))
  have hcomp :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hψ.hasFDerivAt.comp z hnsq_d.hasFDerivAt)
  have hcomp' : HasFDerivAt (fun w ↦ (ψ (‖f w‖ ^ 2) : ℂ)) _ z := hcomp
  rw [TauCeti.wirtingerDeriv_apply, hcomp'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, Complex.ofRealCLM_apply, mul_one]
  have h1 := fderiv_normSq_holo hf 1
  have hI := fderiv_normSq_holo hf Complex.I
  rw [h1, hI]
  have hre1 : (f z * conj (deriv f z * 1)).re = (deriv f z * conj (f z)).re := by
    rw [mul_one, ← Complex.conj_re (f z * conj (deriv f z)), map_mul, Complex.conj_conj, mul_comm]
  have hreI : (f z * conj (deriv f z * Complex.I)).re = -(deriv f z * conj (f z)).im := by
    rw [map_mul, Complex.conj_I, ← Complex.conj_re (f z * (conj (deriv f z) * -Complex.I)),
      map_mul, map_mul, Complex.conj_conj, map_neg, Complex.conj_I, neg_neg]
    have : conj (f z) * (deriv f z * Complex.I) = (deriv f z * conj (f z)) * Complex.I := by ring
    rw [this, Complex.mul_I_re]
  rw [hre1, hreI]
  apply Complex.ext <;> simp <;> ring

lemma conjWirtingerDeriv_comp_normSq {ψ : ℝ → ℝ} {d : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hψ : HasDerivAt ψ d (‖f z‖ ^ 2)) (hf : DifferentiableAt ℂ f z) :
    TauCeti.conjWirtingerDeriv (fun w ↦ (ψ (‖f w‖ ^ 2) : ℂ)) z 1 =
      (d : ℂ) * f z * conj (deriv f z) := by
  rw [TauCeti.conjWirtingerDeriv_ofReal_comp_apply, wirtingerDeriv_comp_normSq hψ hf]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Lipschitz bound for `cexp` on `closedBall 0 B`. -/
lemma norm_cexp_sub_le {B : ℝ} {w₁ w₂ : ℂ} (h1 : ‖w₁‖ ≤ B) (h2 : ‖w₂‖ ≤ B) :
    ‖cexp w₁ - cexp w₂‖ ≤ Real.exp B * ‖w₁ - w₂‖ := by
  have hconv : Convex ℝ (closedBall (0 : ℂ) B) := convex_closedBall 0 B
  have hbd : ∀ w ∈ closedBall (0 : ℂ) B, ‖deriv cexp w‖ ≤ Real.exp B := fun w hw ↦ by
    rw [Complex.deriv_exp, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm w).trans (mem_closedBall_zero_iff.mp hw))
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le
    (fun w _ ↦ Complex.differentiable_exp.differentiableAt)
    hbd (mem_closedBall_zero_iff.mpr h2) (mem_closedBall_zero_iff.mpr h1)
  simpa [norm_sub_rev] using hlip

/-- Qualitative interior boundedness enhancement of `WickDbar.exists_dbar_solution_of_poly_bound`:
the `C¹` solution `b` is automatically qualitatively bounded on `ball 0 1`. -/
lemma exists_dbar_solution_of_poly_bound_bdd {R M : ℝ} (hR : 1 < R) (hM : 0 ≤ M) {μ : ℂ → ℂ}
    (hμ : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R))
    (hsym : ∀ z ∈ ball (0 : ℂ) 1, conj (μ (conj z)) = μ z)
    (hpoly : ∀ (s : Finset ℕ) (c : ℕ → ℂ),
      ‖∫ z in ball (0 : ℂ) 1, μ z * evalPoly s c z‖ ≤
        Real.pi * M * ∫ t : UnitAddCircle, ‖evalPoly s c (AddCircle.toCircle t : ℂ)‖ ∂μT) :
    ∃ (b : ℂ → ℂ) (φ : Lp ℂ 2 μT) (B_qual : ℝ),
      0 ≤ B_qual ∧
      ContDiffOn ℝ 1 b (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv b z 1 = μ z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, conj (b (conj z)) = b z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ B_qual) ∧
      (∀ᵐ t ∂μT, ‖φ t‖ ≤ M) ∧
      Tendsto (fun r : ℝ ↦
        eLpNorm (fun t : UnitAddCircle ↦
          b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨b, φ, hb_c1, hb_dbar, hb_sym, hφ_bd, hb_rad⟩ :=
    exists_dbar_solution_of_poly_bound hR hM hμ hsym hpoly
  -- Build smooth compactly supported cutoff `μc` agreeing with `μ` on `closedBall 0 1`.
  set r₁ : ℝ := (1 + R) / 2
  have hr₁_gt : 1 < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < R := by dsimp [r₁]; linarith
  let bump : ContDiffBump (0 : ℂ) := ⟨1, r₁, zero_lt_one, hr₁_gt⟩
  let μc : ℂ → ℂ := fun z ↦ (bump z : ℂ) * μ z
  have hμc_supp : HasCompactSupport μc :=
    (bump.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hμc_eq : ∀ z ∈ closedBall (0 : ℂ) 1, μc z = μ z := fun z hz ↦ by
    simp [μc, bump.one_of_mem_closedBall hz]
  have hμc_c1 : ContDiff ℝ 1 μc := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball (0 : ℂ) R
    · exact (Complex.ofRealCLM.contDiff.comp (bump.contDiff (n := 1))).contDiffAt.mul
        ((hμ z hz).contDiffAt (isOpen_ball.mem_nhds hz))
    · have hnot : z ∉ tsupport (bump : ℂ → ℝ) := fun hmem ↦ by
        have hcb : z ∈ closedBall (0 : ℂ) r₁ := by rw [bump.tsupport_eq] at hmem; exact hmem
        exact hz (mem_ball.mpr ((mem_closedBall.mp hcb).trans_lt hr₁_lt))
      have h0 : μc =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (bump : ℂ → ℝ)).isOpen_compl.mem_nhds hnot] with w hw
        simp [μc, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  let b₀ : ℂ → ℂ := TauCeti.cauchyTransform μc
  have hb₀_c1 : ContDiff ℝ 1 b₀ := hμc_supp.contDiff_cauchyTransform hμc_c1
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hb₀_c1.continuous.continuousOn
  have hM₀_nn : 0 ≤ max M₀ 0 := le_max_right _ _
  let M₀' : ℝ := max M₀ 0
  have hb₀_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖b₀ z‖ ≤ M₀' := fun z hz ↦
    (hM₀ z hz).trans (le_max_left _ _)
  let u : ℂ → ℂ := fun z ↦ b z - b₀ z
  have hu_holo : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := by
    intro z hz
    have hbd : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hb0d : DifferentiableAt ℝ b₀ z := hb₀_c1.differentiable one_ne_zero z
    have h0 : TauCeti.conjWirtingerDeriv u z 1 = 0 := by
      have hsub := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) (TauCeti.conjWirtingerDeriv_sub hbd hb0d)
      simp only [FunLike.coe_sub, Pi.sub_apply] at hsub
      change TauCeti.conjWirtingerDeriv (b - b₀) z 1 = 0
      rw [hsub, hb_dbar z hz, hμc_supp.conjWirtingerDeriv_cauchyTransform hμc_c1 z,
        hμc_eq z (ball_subset_closedBall hz), sub_self]
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero
      (hbd.sub hb0d)).mpr h0).differentiableWithinAt
  have hb₀_rad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        b₀ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - b₀ (AddCircle.toCircle t : ℂ)) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    tendsto_eLpNorm_continuousOn_closedBall hb₀_c1.continuous.continuousOn
  have hu_rad : Tendsto (fun r : ℝ ↦
      eLpNorm (fun t : UnitAddCircle ↦
        u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (φ t - b₀ (AddCircle.toCircle t : ℂ))) 2 μT)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hsum : Tendsto (fun r : ℝ ↦
        eLpNorm (fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) 2 μT +
        eLpNorm (fun t : UnitAddCircle ↦
          b₀ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - b₀ (AddCircle.toCircle t : ℂ)) 2 μT)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa using hb_rad.add hb₀_rad
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ≥0∞))
      tendsto_const_nhds hsum (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with r hr
    have hr_abs : |r| < 1 := abs_lt.mpr hr
    have heq : (fun t : UnitAddCircle ↦
          u ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (φ t - b₀ (AddCircle.toCircle t : ℂ))) =
        (fun t : UnitAddCircle ↦ b ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - φ t) -
        (fun t : UnitAddCircle ↦
          b₀ ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - b₀ (AddCircle.toCircle t : ℂ)) := by
      funext t; dsimp only [u, Pi.sub_apply]; ring
    rw [heq]
    exact eLpNorm_sub_le one_le_two
  have hψ_meas : AEStronglyMeasurable
      (fun t : UnitAddCircle ↦ φ t - b₀ (AddCircle.toCircle t : ℂ)) μT :=
    (Lp.aestronglyMeasurable φ).sub
      (hb₀_c1.continuous.comp
        (continuous_subtype_val.comp AddCircle.continuous_toCircle)).aestronglyMeasurable
  have hψ_bd : ∀ᵐ t ∂μT, ‖φ t - b₀ (AddCircle.toCircle t : ℂ)‖ ≤ M + M₀' := by
    filter_upwards [hφ_bd] with t ht
    have hmem : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]
    exact (norm_sub_le _ _).trans (add_le_add ht (hb₀_bd _ hmem))
  have hu_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖u z‖ ≤ M + M₀' :=
    norm_le_of_holomorphic_tendsto_eLpNorm hu_holo hψ_meas hψ_bd hu_rad
  refine ⟨b, φ, M + 2 * M₀', by linarith, hb_c1, hb_dbar, hb_sym, fun z hz ↦ ?_, hφ_bd, hb_rad⟩
  have h1 : b z = u z + b₀ z := by simp [u]
  rw [h1]
  exact (norm_add_le _ _).trans (by linarith [hu_bd z hz, hb₀_bd z (ball_subset_closedBall hz)])


end Complex.WickCutoff
