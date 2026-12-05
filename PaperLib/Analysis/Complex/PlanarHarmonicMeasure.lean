/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Planar Harmonic Measure on the Unit Disk, Half-Circle Cayley Formulas, and Sub-Poisson Comparison

This module defines harmonic measure on `Metric.ball (0 : ℂ) 1` via the planar Poisson integral of
boundary indicators on `Metric.sphere (0 : ℂ) 1`, proves the Cayley argument formulas and closer
subarc characterization for opposite open half-circles separated by `±τ` (`‖τ‖ = 1`), and proves
concentric and radial sub-Poisson and super-Poisson comparison principles.

## Main declarations

* `Complex.unitDiskHarmonicMeasure`, `Complex.unitDiskHarmonicMeasure_le_of_dist_ge`.
* `Complex.upperHalfCircle`, `Complex.lowerHalfCircle`, `Complex.IsOppositeHalfCirclePair`,
  `Complex.isOppositeHalfCirclePair_iff_partition`.
* `Complex.unitDiskHarmonicMeasure_upperHalfCircle`,
  `Complex.unitDiskHarmonicMeasure_lowerHalfCircle`,
  `Complex.infDist_upperHalfCircle_lt_lowerHalfCircle_iff`,
  `Complex.infDist_lowerHalfCircle_lt_upperHalfCircle_iff`,
  `Complex.unitDiskHarmonicMeasure_eq_min_of_infDist_lt`,
  `Complex.unitDiskHarmonicMeasure_zero_upperHalfCircle`,
  `Complex.one_half_lt_unitDiskHarmonicMeasure_I_div_two_upperHalfCircle`.
* `Complex.le_planarPoissonIntegral_of_nonneg_harmonicAt_pos`,
  `Complex.le_unitDiskHarmonicMeasure_of_nonneg_harmonicAt_pos_radial`,
  `Complex.unitDiskHarmonicMeasure_le_of_le_one_harmonicAt_lt_one_radial`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Complex

/-! ### Part 1: Unit-Disk Harmonic Measure and Symmetry Invariances -/

/-- Harmonic measure of `E ⊆ ℂ` on `ball (0 : ℂ) 1` via the Poisson integral of `E.indicator 1`. -/
noncomputable def unitDiskHarmonicMeasure (z : ℂ) (E : Set ℂ) : ℝ :=
  TauCeti.planarPoissonIntegral (E.indicator 1) 0 1 z

theorem unitDiskHarmonicMeasure_def (z : ℂ) (E : Set ℂ) :
    unitDiskHarmonicMeasure z E = TauCeti.planarPoissonIntegral (E.indicator 1) 0 1 z := by rfl

/-- Harmonic measure of the empty set is identically zero. -/
@[simp] theorem unitDiskHarmonicMeasure_empty (z : ℂ) : unitDiskHarmonicMeasure z ∅ = 0 := by
  rw [unitDiskHarmonicMeasure_def, Set.indicator_empty]; exact TauCeti.planarPoissonIntegral_zero ..

/-- Harmonic measure of `Set.univ` equals `1` on `Metric.ball 0 1`. -/
@[simp] theorem unitDiskHarmonicMeasure_univ {z : ℂ} (hz : z ∈ ball 0 1) :
    unitDiskHarmonicMeasure z univ = 1 := by
  rw [unitDiskHarmonicMeasure_def, Set.indicator_univ]
  exact TauCeti.planarPoissonIntegral_const (by simpa using hz) 1

/-- Harmonic measure depends on `E` only through its trace on `Metric.sphere 0 1`. -/
theorem unitDiskHarmonicMeasure_congr_sphere {E₁ E₂ : Set ℂ} (z : ℂ)
    (h : E₁ ∩ sphere 0 1 = E₂ ∩ sphere 0 1) :
    unitDiskHarmonicMeasure z E₁ = unitDiskHarmonicMeasure z E₂ := by
  rw [unitDiskHarmonicMeasure_def, unitDiskHarmonicMeasure_def]
  refine TauCeti.planarPoissonIntegral_congr_sphere fun ζ hζ ↦ ?_
  have hζ₁ : ζ ∈ sphere (0 : ℂ) 1 := by simpa using hζ
  have hiff : ζ ∈ E₁ ↔ ζ ∈ E₂ := ⟨fun h1 ↦ ((Set.ext_iff.mp h ζ).mp ⟨h1, hζ₁⟩).1,
    fun h2 ↦ ((Set.ext_iff.mp h ζ).mpr ⟨h2, hζ₁⟩).1⟩
  by_cases hE₁ : ζ ∈ E₁
  · rw [indicator_of_mem hE₁, indicator_of_mem (hiff.mp hE₁)]
  · rw [indicator_of_notMem hE₁, indicator_of_notMem (mt hiff.mpr hE₁)]

@[simp] theorem unitDiskHarmonicMeasure_inter_sphere (z : ℂ) (E : Set ℂ) :
    unitDiskHarmonicMeasure z (E ∩ sphere 0 1) = unitDiskHarmonicMeasure z E :=
  unitDiskHarmonicMeasure_congr_sphere z ((inter_assoc E _ _).trans (by simp))

/-- Harmonic measure of the full unit circle equals `1` on `Metric.ball 0 1`. -/
@[simp] theorem unitDiskHarmonicMeasure_sphere {z : ℂ} (hz : z ∈ ball 0 1) :
    unitDiskHarmonicMeasure z (sphere 0 1) = 1 := by
  rw [unitDiskHarmonicMeasure_congr_sphere z (by simp : sphere (0 : ℂ) 1 ∩ sphere 0 1 =
    univ ∩ sphere 0 1), unitDiskHarmonicMeasure_univ hz]

/-- Harmonic measure is nonnegative on `Metric.ball 0 1` for every set `E : Set ℂ`. -/
theorem unitDiskHarmonicMeasure_nonneg {z : ℂ} (hz : z ∈ ball 0 1) (E : Set ℂ) :
    0 ≤ unitDiskHarmonicMeasure z E :=
  TauCeti.planarPoissonIntegral_nonneg (by simpa using hz) fun ζ _ ↦
    indicator_nonneg (fun _ _ ↦ zero_le_one) ζ

/-- Harmonic measure of a circle-integrable set is at most `1` on `Metric.ball 0 1`. -/
theorem unitDiskHarmonicMeasure_le_one {E : Set ℂ} {z : ℂ}
    (hE : CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1) (hz : z ∈ ball 0 1) :
    unitDiskHarmonicMeasure z E ≤ 1 := by
  rw [← unitDiskHarmonicMeasure_univ hz, unitDiskHarmonicMeasure_def, unitDiskHarmonicMeasure_def,
    Set.indicator_univ]
  exact TauCeti.planarPoissonIntegral_mono hE (circleIntegrable_const 1 0 1) (by simpa using hz)
    fun ζ _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) ζ

/-- Monotonicity of unit-disk harmonic measure for circle-integrable sets on `Metric.ball 0 1`. -/
theorem unitDiskHarmonicMeasure_mono {E₁ E₂ : Set ℂ} {z : ℂ}
    (hE₁ : CircleIntegrable (E₁.indicator (1 : ℂ → ℝ)) 0 1)
    (hE₂ : CircleIntegrable (E₂.indicator (1 : ℂ → ℝ)) 0 1)
    (hz : z ∈ ball 0 1) (hsub : E₁ ⊆ E₂) :
    unitDiskHarmonicMeasure z E₁ ≤ unitDiskHarmonicMeasure z E₂ :=
  TauCeti.planarPoissonIntegral_mono hE₁ hE₂ (by simpa using hz) fun ζ _ ↦
    indicator_le_indicator_of_subset hsub (fun _ ↦ zero_le_one) ζ

/-- Complementarity `ω(z, Eᶜ, 𝔻) = 1 - ω(z, E, 𝔻)` on `ball 0 1` for circle-integrable `E`. -/
theorem unitDiskHarmonicMeasure_compl {E : Set ℂ} {z : ℂ}
    (hE : CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1) (hz : z ∈ ball 0 1) :
    unitDiskHarmonicMeasure z Eᶜ = 1 - unitDiskHarmonicMeasure z E := by
  have hEc : CircleIntegrable (Eᶜ.indicator (1 : ℂ → ℝ)) 0 1 :=
    Set.indicator_compl E (1 : ℂ → ℝ) ▸ (circleIntegrable_const 1 0 1).sub hE
  have hnot_sph : z ∉ sphere (0 : ℂ) |(1 : ℝ)| :=
    Set.disjoint_right.mp sphere_disjoint_ball (by simpa using hz)
  have hsum : unitDiskHarmonicMeasure z E + unitDiskHarmonicMeasure z Eᶜ = 1 := by
    rw [unitDiskHarmonicMeasure_def, unitDiskHarmonicMeasure_def,
      ← TauCeti.planarPoissonIntegral_add hE hEc hnot_sph]
    exact (by ext ζ; simp [Set.indicator_compl] : E.indicator (1 : ℂ → ℝ) + Eᶜ.indicator 1 =
      fun _ ↦ 1) ▸ TauCeti.planarPoissonIntegral_const (by simpa using hz) 1
  linarith

/-- For circle-integrable `E`, `z ↦ unitDiskHarmonicMeasure z E` is harmonic on `ball 0 1`. -/
theorem harmonicOnNhd_unitDiskHarmonicMeasure {E : Set ℂ}
    (hE : CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1) :
    HarmonicOnNhd (fun z ↦ unitDiskHarmonicMeasure z E) (ball 0 1) :=
  (TauCeti.harmonicOnNhd_planarPoissonIntegral hE).mono fun _ hz hzs ↦
    Set.disjoint_right.mp sphere_disjoint_ball (by simpa using hz) hzs

/-- Rotation invariance of unit-disk harmonic measure under multiplication by `τ` with `‖τ‖ = 1`. -/
theorem unitDiskHarmonicMeasure_mul_left {τ : ℂ} (hτ : ‖τ‖ = 1) (z : ℂ) (E : Set ℂ) :
    unitDiskHarmonicMeasure (τ * z) ((τ * ·) '' E) = unitDiskHarmonicMeasure z E := by
  have hτ0 : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  obtain ⟨η, hη⟩ := (norm_eq_one_iff τ).mp hτ
  rw [unitDiskHarmonicMeasure_def, unitDiskHarmonicMeasure_def,
    TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def]
  conv_lhs => rw [Real.circleAverage_eq_integral_add η]
  rw [Real.circleAverage_def]; congr 1; refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap 0 1 (θ + η) = τ * circleMap 0 1 θ := by
    rw [← hη]; simp only [circleMap_zero, ofReal_one, one_mul, ofReal_add, add_mul, exp_add]; ring
  rw [hmap]
  change poissonKernel 0 (τ * z) (τ * circleMap 0 1 θ) *
      ((τ * ·) '' E).indicator 1 (τ * circleMap 0 1 θ) =
    poissonKernel 0 z (circleMap 0 1 θ) * E.indicator 1 (circleMap 0 1 θ)
  congr 1
  · simp only [poissonKernel_def, sub_zero, ← mul_sub, norm_mul, hτ, one_mul]
  · by_cases hζ : circleMap 0 1 θ ∈ E
    · have hmem : τ * circleMap 0 1 θ ∈ (τ * ·) '' E := ⟨_, hζ, rfl⟩
      rw [indicator_of_mem hmem, indicator_of_mem hζ, Pi.one_apply, Pi.one_apply]
    · have hnot : τ * circleMap 0 1 θ ∉ (τ * ·) '' E := fun ⟨_, hw, htw⟩ ↦
        hζ (mul_left_cancel₀ hτ0 htw ▸ hw)
      rw [indicator_of_notMem hnot, indicator_of_notMem hζ]

/-- Conjugation invariance of unit-disk harmonic measure under complex conjugation. -/
theorem unitDiskHarmonicMeasure_conj (z : ℂ) (E : Set ℂ) :
    unitDiskHarmonicMeasure (conj z) (conj '' E) = unitDiskHarmonicMeasure z E := by
  rw [unitDiskHarmonicMeasure_def, unitDiskHarmonicMeasure_def,
    TauCeti.planarPoissonIntegral_def, TauCeti.planarPoissonIntegral_def,
    ← Real.circleAverage_zero_one_congr_inv]
  refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
  have hζ_norm : ‖ζ‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hζ
  rw [show ζ⁻¹ = conj ζ by rw [inv_def, normSq_eq_norm_sq, hζ_norm, one_pow, inv_one, ofReal_one,
    mul_one]]
  change poissonKernel 0 (conj z) (conj ζ) * (conj '' E).indicator 1 (conj ζ) =
    poissonKernel 0 z ζ * E.indicator 1 ζ
  congr 1
  · simp only [poissonKernel_def, sub_zero, ← map_sub, norm_conj]
  · by_cases hζE : ζ ∈ E
    · have hmem : conj ζ ∈ conj '' E := ⟨ζ, hζE, rfl⟩
      rw [indicator_of_mem hmem, indicator_of_mem hζE, Pi.one_apply, Pi.one_apply]
    · have hnot : conj ζ ∉ conj '' E := fun ⟨_, hw, hcw⟩ ↦
        hζE ((starRingEnd ℂ).injective hcw ▸ hw)
      rw [indicator_of_notMem hnot, indicator_of_notMem hζE]

/-! ### Part 2: Far-Field Poisson Decay -/

/-- **Far-field Poisson decay**: if `E` is circle-integrable and `∀ ζ ∈ E ∩ sphere 0 1, δ ≤ ‖ζ - z‖`
for `z ∈ ball 0 1` and `0 < δ`, then `unitDiskHarmonicMeasure z E ≤ (1 - ‖z‖ ^ 2) / δ ^ 2`. -/
theorem unitDiskHarmonicMeasure_le_of_dist_ge {E : Set ℂ} {z : ℂ} {δ : ℝ}
    (hE : CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1) (hz : z ∈ ball 0 1) (hδ : 0 < δ)
    (hdist : ∀ ζ ∈ E ∩ sphere 0 1, δ ≤ ‖ζ - z‖) :
    unitDiskHarmonicMeasure z E ≤ (1 - ‖z‖ ^ 2) / δ ^ 2 := by
  have hK : ContinuousOn (poissonKernel 0 z) (sphere 0 |(1 : ℝ)|) :=
    TauCeti.continuousOn_poissonKernel
      (Set.disjoint_right.mp sphere_disjoint_ball (by simpa using hz))
  have hnonneg : 0 ≤ (1 - ‖z‖ ^ 2) / δ ^ 2 :=
    div_nonneg (by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]) (sq_nonneg δ)
  rw [unitDiskHarmonicMeasure_def, TauCeti.planarPoissonIntegral_def]
  refine Real.circleAverage_mono_on_of_le_circle (hE.continuousOn_smul hK) fun ζ hζ ↦ ?_
  change poissonKernel 0 z ζ * E.indicator 1 ζ ≤ (1 - ‖z‖ ^ 2) / δ ^ 2
  have hζ1 : ζ ∈ sphere (0 : ℂ) 1 := by simpa using hζ
  by_cases hζE : ζ ∈ E
  · rw [indicator_of_mem hζE, Pi.one_apply, mul_one]
    simpa using TauCeti.poissonKernel_le_of_le_dist hδ (ball_subset_closedBall (by simpa using hz))
      hζ (by rw [dist_comm, dist_eq_norm]; exact hdist ζ ⟨hζE, hζ1⟩)
  · simp [indicator_of_notMem hζE, hnonneg]

/-! ### Part 3: Opposite Open Half-Circles Separated by `±τ` -/

/-- The open half-circle of `sphere 0 1` on the positive imaginary side of `±τ`. -/
def upperHalfCircle (τ : ℂ) : Set ℂ := {ζ ∈ sphere (0 : ℂ) 1 | 0 < (ζ / τ).im}

theorem upperHalfCircle_def (τ : ℂ) :
    upperHalfCircle τ = {ζ ∈ sphere (0 : ℂ) 1 | 0 < (ζ / τ).im} := by rfl

@[simp, grind =] theorem mem_upperHalfCircle_iff {τ ζ : ℂ} :
    ζ ∈ upperHalfCircle τ ↔ ζ ∈ sphere (0 : ℂ) 1 ∧ 0 < (ζ / τ).im := by rfl

/-- The open half-circle of `sphere 0 1` on the negative imaginary side of `±τ`. -/
def lowerHalfCircle (τ : ℂ) : Set ℂ := {ζ ∈ sphere (0 : ℂ) 1 | (ζ / τ).im < 0}

theorem lowerHalfCircle_def (τ : ℂ) :
    lowerHalfCircle τ = {ζ ∈ sphere (0 : ℂ) 1 | (ζ / τ).im < 0} := by rfl

@[simp, grind =] theorem mem_lowerHalfCircle_iff {τ ζ : ℂ} :
    ζ ∈ lowerHalfCircle τ ↔ ζ ∈ sphere (0 : ℂ) 1 ∧ (ζ / τ).im < 0 := by rfl

/-- Predicate asserting that `(E₁, E₂)` is `(upperHalfCircle τ, lowerHalfCircle τ)` in either
order. -/
def IsOppositeHalfCirclePair (τ : ℂ) (E₁ E₂ : Set ℂ) : Prop :=
  (E₁ = upperHalfCircle τ ∧ E₂ = lowerHalfCircle τ) ∨
    (E₁ = lowerHalfCircle τ ∧ E₂ = upperHalfCircle τ)

/-- Definitional unfolding of `IsOppositeHalfCirclePair`. -/
theorem isOppositeHalfCirclePair_def (τ : ℂ) (E₁ E₂ : Set ℂ) :
    IsOppositeHalfCirclePair τ E₁ E₂ ↔
      (E₁ = upperHalfCircle τ ∧ E₂ = lowerHalfCircle τ) ∨
        (E₁ = lowerHalfCircle τ ∧ E₂ = upperHalfCircle τ) := by rfl

/-- Symmetry of `IsOppositeHalfCirclePair`. -/
theorem IsOppositeHalfCirclePair.symm {τ : ℂ} {E₁ E₂ : Set ℂ}
    (h : IsOppositeHalfCirclePair τ E₁ E₂) : IsOppositeHalfCirclePair τ E₂ E₁ :=
  h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)

/-- Commutativity of `IsOppositeHalfCirclePair` in the two open half-circle arguments. -/
theorem isOppositeHalfCirclePair_comm {τ : ℂ} {E₁ E₂ : Set ℂ} :
    IsOppositeHalfCirclePair τ E₁ E₂ ↔ IsOppositeHalfCirclePair τ E₂ E₁ :=
  ⟨IsOppositeHalfCirclePair.symm, IsOppositeHalfCirclePair.symm⟩

/-- `upperHalfCircle τ` is contained in the unit circle `sphere 0 1`. -/
theorem upperHalfCircle_subset_sphere (τ : ℂ) : upperHalfCircle τ ⊆ sphere 0 1 := fun _ h ↦ h.1

/-- `lowerHalfCircle τ` is contained in the unit circle `sphere 0 1`. -/
theorem lowerHalfCircle_subset_sphere (τ : ℂ) : lowerHalfCircle τ ⊆ sphere 0 1 := fun _ h ↦ h.1

/-- `upperHalfCircle τ` and `lowerHalfCircle τ` are disjoint for every `τ : ℂ`. -/
theorem disjoint_upperHalfCircle_lowerHalfCircle (τ : ℂ) :
    Disjoint (upperHalfCircle τ) (lowerHalfCircle τ) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2

@[simp] theorem upperHalfCircle_neg (τ : ℂ) : upperHalfCircle (-τ) = lowerHalfCircle τ := by
  ext ζ; simp [div_neg]

@[simp] theorem lowerHalfCircle_neg (τ : ℂ) : lowerHalfCircle (-τ) = upperHalfCircle τ := by
  ext ζ; simp [div_neg]

/-- Rotating `upperHalfCircle 1` by `τ` with `‖τ‖ = 1` yields `upperHalfCircle τ`. -/
theorem image_mul_upperHalfCircle_one {τ : ℂ} (hτ : ‖τ‖ = 1) :
    (τ * ·) '' upperHalfCircle 1 = upperHalfCircle τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  ext ζ; exact ⟨fun ⟨w, ⟨hws, hwim⟩, h⟩ ↦ h ▸ ⟨by simp [mem_sphere_zero_iff_norm.mp hws, hτ],
      by simpa [mul_div_cancel_left₀ w hτ0] using hwim⟩,
    fun ⟨hζs, hζim⟩ ↦ ⟨ζ / τ, ⟨by simp [mem_sphere_zero_iff_norm.mp hζs, hτ],
      by simpa using hζim⟩, mul_div_cancel₀ ζ hτ0⟩⟩

/-- Rotating `lowerHalfCircle 1` by `τ` with `‖τ‖ = 1` yields `lowerHalfCircle τ`. -/
theorem image_mul_lowerHalfCircle_one {τ : ℂ} (hτ : ‖τ‖ = 1) :
    (τ * ·) '' lowerHalfCircle 1 = lowerHalfCircle τ := by
  have h1 : ((-1 : ℂ) * ·) '' upperHalfCircle 1 = lowerHalfCircle 1 := by
    simpa using image_mul_upperHalfCircle_one (τ := -1) (by simp)
  rw [← h1, image_image]
  simpa [mul_neg] using image_mul_upperHalfCircle_one (τ := -τ) (by simpa using hτ)

@[simp] theorem image_conj_upperHalfCircle_one :
    conj '' upperHalfCircle 1 = lowerHalfCircle 1 := by
  ext ζ; exact ⟨fun ⟨_, ⟨hws, hwim⟩, h⟩ ↦ h ▸ ⟨by simpa using mem_sphere_zero_iff_norm.mp hws,
      by simpa using hwim⟩,
    fun ⟨hζs, hζim⟩ ↦ ⟨conj ζ, ⟨by simpa using mem_sphere_zero_iff_norm.mp hζs,
      by simpa using hζim⟩, conj_conj ζ⟩⟩

@[simp] theorem image_conj_lowerHalfCircle_one :
    conj '' lowerHalfCircle 1 = upperHalfCircle 1 := by
  rw [← image_conj_upperHalfCircle_one, image_image]; simp

private lemma image_exp_Ioo_upperHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) :
    (fun θ : ℝ ↦ τ * exp (θ * I)) '' Ioo 0 Real.pi = upperHalfCircle τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  ext ζ; constructor
  · rintro ⟨θ, hθ, rfl⟩; refine ⟨by simp [hτ], ?_⟩; rw [mul_div_cancel_left₀ _ hτ0]
    exact (by simp : (exp (θ * I)).im = Real.sin θ) ▸ Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  · rintro ⟨hζs, hζim⟩
    let w := ζ / τ
    have hw_norm : ‖w‖ = 1 := by simp [w, mem_sphere_zero_iff_norm.mp hζs, hτ]
    refine ⟨w.arg, ⟨(arg_nonneg_iff.mpr hζim.le).lt_of_ne' fun h0 ↦
        hζim.ne' (arg_eq_zero_iff.mp h0).2,
      (arg_le_pi w).lt_of_ne fun hpi ↦ hζim.ne' (arg_eq_pi_iff.mp hpi).2⟩, ?_⟩
    dsimp only
    exact (by simpa [hw_norm] using norm_mul_exp_arg_mul_I w : exp (w.arg * I) = w).symm ▸
      mul_div_cancel₀ ζ hτ0

/-- For `‖τ‖ = 1`, `upperHalfCircle τ` is connected. -/
theorem isConnected_upperHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) : IsConnected (upperHalfCircle τ) :=
  image_exp_Ioo_upperHalfCircle hτ ▸ (isConnected_Ioo Real.pi_pos).image _ (by fun_prop)

/-- For `‖τ‖ = 1`, `lowerHalfCircle τ` is connected. -/
theorem isConnected_lowerHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) : IsConnected (lowerHalfCircle τ) :=
  upperHalfCircle_neg τ ▸ isConnected_upperHalfCircle (by simpa using hτ)

/-- For `‖τ‖ = 1`, `upperHalfCircle τ` is nonempty. -/
theorem upperHalfCircle_nonempty {τ : ℂ} (hτ : ‖τ‖ = 1) : (upperHalfCircle τ).Nonempty :=
  (isConnected_upperHalfCircle hτ).nonempty

/-- For `‖τ‖ = 1`, `lowerHalfCircle τ` is nonempty. -/
theorem lowerHalfCircle_nonempty {τ : ℂ} (hτ : ‖τ‖ = 1) : (lowerHalfCircle τ).Nonempty :=
  (isConnected_lowerHalfCircle hτ).nonempty

/-- For `‖τ‖ = 1`, `upperHalfCircle τ ∪ lowerHalfCircle τ = Metric.sphere 0 1 \ {τ, -τ}`. -/
theorem upperHalfCircle_union_lowerHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) :
    upperHalfCircle τ ∪ lowerHalfCircle τ = sphere (0 : ℂ) 1 \ {τ, -τ} := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  ext ζ
  constructor
  · rintro (⟨hζs, h⟩ | ⟨hζs, h⟩) <;> refine ⟨hζs, ?_⟩ <;> rintro (rfl | rfl) <;>
      simp [neg_div, div_self hτ0] at h
  · rintro ⟨hζs, hne⟩
    rcases lt_trichotomy (ζ / τ).im 0 with hlt | heq | hgt
    · exact Or.inr ⟨hζs, hlt⟩
    · exfalso
      set w := ζ / τ
      have hw_norm : ‖w‖ = 1 := by simp [w, mem_sphere_zero_iff_norm.mp hζs, hτ]
      have hre_sq : w.re ^ 2 = 1 := by
        have hnsq : w.re * w.re + w.im * w.im = 1 := by
          simpa [Complex.normSq_apply, normSq_eq_norm_sq, hw_norm] using normSq_eq_norm_sq w
        nlinarith [heq]
      rcases sq_eq_one_iff.mp hre_sq with hre1 | hren1
      · have hw1 : w = 1 := Complex.ext hre1 (by simpa using heq)
        exact hne (Or.inl (by simpa [w, div_mul_cancel₀ ζ hτ0] using congr_arg (· * τ) hw1))
      · have hwn1 : w = -1 := Complex.ext hren1 (by simpa using heq)
        exact hne (Or.inr (by simpa [w, div_mul_cancel₀ ζ hτ0] using congr_arg (· * τ) hwn1))
    · exact Or.inl ⟨hζs, hgt⟩

/-- **Connected partition characterization of opposite half-circles** (`‖τ‖ = 1`). -/
theorem isOppositeHalfCirclePair_iff_partition {τ : ℂ} (hτ : ‖τ‖ = 1) {E₁ E₂ : Set ℂ} :
    IsOppositeHalfCirclePair τ E₁ E₂ ↔ IsConnected E₁ ∧ IsConnected E₂ ∧ Disjoint E₁ E₂ ∧
      E₁ ∪ E₂ = sphere (0 : ℂ) 1 \ {τ, -τ} := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨isConnected_upperHalfCircle hτ, isConnected_lowerHalfCircle hτ,
        disjoint_upperHalfCircle_lowerHalfCircle τ, upperHalfCircle_union_lowerHalfCircle hτ⟩
    · exact ⟨isConnected_lowerHalfCircle hτ, isConnected_upperHalfCircle hτ,
        (disjoint_upperHalfCircle_lowerHalfCircle τ).symm,
        (union_comm _ _).trans (upperHalfCircle_union_lowerHalfCircle hτ)⟩
  · rintro ⟨h1, h2, _, hunion⟩
    have hUL : E₁ ∪ E₂ = upperHalfCircle τ ∪ lowerHalfCircle τ :=
      hunion.trans (upperHalfCircle_union_lowerHalfCircle hτ).symm
    let Upos : Set ℂ := {ζ : ℂ | 0 < (ζ / τ).im}
    let Uneg : Set ℂ := {ζ : ℂ | (ζ / τ).im < 0}
    have hUpos : IsOpen Upos :=
      isOpen_lt continuous_const (continuous_im.comp (continuous_id.div_const τ))
    have hUneg : IsOpen Uneg :=
      isOpen_lt (continuous_im.comp (continuous_id.div_const τ)) continuous_const
    have hsep : ∀ {S : Set ℂ}, IsConnected S → S ⊆ upperHalfCircle τ ∪ lowerHalfCircle τ →
        S ⊆ upperHalfCircle τ ∨ S ⊆ lowerHalfCircle τ := fun {S} hS hSsub ↦ by
      by_contra hnot; rw [not_or, Set.not_subset, Set.not_subset] at hnot
      obtain ⟨⟨x, hxS, hxU⟩, ⟨y, hyS, hyL⟩⟩ := hnot
      obtain ⟨z, -, hzpos, hzneg⟩ := hS.2 Upos Uneg hUpos hUneg
        (fun z hz ↦ (hSsub hz).imp (fun h ↦ h.2) (fun h ↦ h.2))
        ⟨y, hyS, ((hSsub hyS).resolve_right hyL).2⟩ ⟨x, hxS, ((hSsub hxS).resolve_left hxU).2⟩
      exact lt_asymm (show 0 < (z / τ).im from hzpos) (show (z / τ).im < 0 from hzneg)
    have hdisj := Set.disjoint_left.mp (disjoint_upperHalfCircle_lowerHalfCircle τ)
    rcases hsep h1 (subset_union_left.trans_eq hUL) with hE₁U | hE₁L <;>
      rcases hsep h2 (subset_union_right.trans_eq hUL) with hE₂U | hE₂L
    · obtain ⟨w, hwL⟩ := lowerHalfCircle_nonempty hτ
      exact False.elim (hdisj ((union_subset hE₁U hE₂U) (hUL.symm ▸ Or.inr hwL)) hwL)
    · exact Or.inl ⟨hE₁U.antisymm fun w hw ↦
          (hUL.symm ▸ Or.inl hw : w ∈ E₁ ∪ E₂).resolve_right fun hw2 ↦ hdisj hw (hE₂L hw2),
        hE₂L.antisymm fun w hw ↦
          (hUL.symm ▸ Or.inr hw : w ∈ E₁ ∪ E₂).resolve_left fun hw1 ↦ hdisj (hE₁U hw1) hw⟩
    · exact Or.inr ⟨hE₁L.antisymm fun w hw ↦
          (hUL.symm ▸ Or.inr hw : w ∈ E₁ ∪ E₂).resolve_right fun hw2 ↦ hdisj (hE₂U hw2) hw,
        hE₂U.antisymm fun w hw ↦
          (hUL.symm ▸ Or.inl hw : w ∈ E₁ ∪ E₂).resolve_left fun hw1 ↦ hdisj hw (hE₁L hw1)⟩
    · obtain ⟨w, hwU⟩ := upperHalfCircle_nonempty hτ
      exact False.elim (hdisj hwU ((union_subset hE₁L hE₂L) (hUL.symm ▸ Or.inl hwU)))

private lemma circleIntegrable_indicator_of_measurableSet {E : Set ℂ} (hE : MeasurableSet E) :
    CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1 := by
  rw [circleIntegrable_def]; refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (((measurable_const.indicator hE).comp (measurable_circleMap 0 1)).aestronglyMeasurable)
    (Eventually.of_forall fun θ ↦ by by_cases h : circleMap 0 1 θ ∈ E <;> simp [h])

/-- The indicator of `upperHalfCircle τ` is circle-integrable on the unit circle for all `τ : ℂ`. -/
@[simp, fun_prop] theorem circleIntegrable_indicator_upperHalfCircle (τ : ℂ) :
    CircleIntegrable ((upperHalfCircle τ).indicator (1 : ℂ → ℝ)) 0 1 :=
  circleIntegrable_indicator_of_measurableSet <| isClosed_sphere.measurableSet.inter
    (isOpen_lt continuous_const (continuous_im.comp (continuous_id.div_const τ))).measurableSet

/-- The indicator of `lowerHalfCircle τ` is circle-integrable on the unit circle for all `τ : ℂ`. -/
@[simp, fun_prop] theorem circleIntegrable_indicator_lowerHalfCircle (τ : ℂ) :
    CircleIntegrable ((lowerHalfCircle τ).indicator (1 : ℂ → ℝ)) 0 1 :=
  upperHalfCircle_neg τ ▸ circleIntegrable_indicator_upperHalfCircle (-τ)

/-! ### Radial Dominated Convergence Helper for Poisson Averages -/
private lemma poissonKernel_circleMap_le_of_mem_Ioo {z : ℂ} (hz : z ∈ ball 0 1) {r : ℝ}
    (hr : r ∈ Ioo ((‖z‖ + 1) / 2) 1) (θ : ℝ) :
    ‖poissonKernel 0 z (circleMap 0 r θ)‖ ≤ 1 / ((1 - ‖z‖) / 2) ^ 2 := by
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hr_pos : 0 < r := by linarith [norm_nonneg z, hr.1]
  have hK_nonneg : 0 ≤ poissonKernel 0 z (circleMap 0 r θ) := TauCeti.poissonKernel_nonneg
    (by simp only [sub_zero, norm_circleMap_zero, abs_of_pos hr_pos]; linarith [hr.1])
  have hdist : (1 - ‖z‖) / 2 ≤ dist z (circleMap 0 r θ) := by
    have htri := norm_sub_norm_le (circleMap 0 r θ) z
    rw [norm_circleMap_zero, abs_of_pos hr_pos, ← dist_eq_norm, dist_comm] at htri; linarith [hr.1]
  have hKle := TauCeti.poissonKernel_le_of_le_dist (by linarith : 0 < (1 - ‖z‖) / 2)
    (by simp [abs_of_pos hr_pos]; linarith [hr.1]) (circleMap_mem_sphere' 0 r θ) hdist
  rw [Real.norm_of_nonneg hK_nonneg]
  refine hKle.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
  simp only [sub_zero]; nlinarith [norm_nonneg z, hr.2, hr_pos]

private lemma tendsto_poissonKernel_radial_mul {z : ℂ} (hz : z ∈ ball 0 1) {f : ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} {C : ℝ}
    (hf_meas : ∀ r ∈ Ioo ((‖z‖ + 1) / 2) 1,
      AEStronglyMeasurable (f r) (volume.restrict (uIoc 0 (2 * Real.pi))))
    (hf_bound : ∀ r ∈ Ioo ((‖z‖ + 1) / 2) 1, ∀ θ, ‖f r θ‖ ≤ C)
    (hf_lim : ∀ᵐ θ : ℝ ∂volume, θ ∈ Ioc 0 (2 * Real.pi) →
      Tendsto (fun r ↦ f r θ) (𝓝[<] 1) (𝓝 (g θ))) :
    Tendsto (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi,
      poissonKernel 0 z (circleMap 0 r θ) * f r θ) (𝓝[<] 1)
      (𝓝 ((2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi,
        poissonKernel 0 z (circleMap 0 1 θ) * g θ)) := by
  let B : ℝ := 1 / ((1 - ‖z‖) / 2) ^ 2
  have hlt1 : (‖z‖ + 1) / 2 < 1 := by linarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  refine Tendsto.const_mul (2 * Real.pi)⁻¹ <|
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B * C)
      ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [Ioo_mem_nhdsLT hlt1] with r hr
    have hr_pos : 0 < r := by linarith [norm_nonneg z, hr.1]
    exact ((TauCeti.continuousOn_poissonKernel (s := sphere 0 |r|)
      (by rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos]; linarith [hr.1])).comp_continuous
      (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)).aestronglyMeasurable.mul
      (hf_meas r hr)
  · filter_upwards [Ioo_mem_nhdsLT hlt1] with r hr
    exact Eventually.of_forall fun θ _ ↦ (norm_mul _ _).trans_le <|
      mul_le_mul (poissonKernel_circleMap_le_of_mem_Ioo hz hr θ) (hf_bound r hr θ)
        (norm_nonneg _) (by positivity)
  · filter_upwards [hf_lim] with θ hθ hθ_uIoc
    have hK_cont : ContinuousAt (poissonKernel 0 z) (circleMap 0 1 θ) :=
      (TauCeti.continuousOn_poissonKernel (s := {z}ᶜ)
        (Set.notMem_compl_iff.mpr rfl)).continuousAt
        (isOpen_compl_singleton.mem_nhds (circleMap_ne_mem_ball hz θ))
    exact ((hK_cont.tendsto.comp
      ((by fun_prop : Continuous fun r : ℝ ↦ circleMap 0 r θ).tendsto 1)).mono_left
      nhdsWithin_le_nhds).mul (hθ (uIoc_of_le Real.two_pi_pos.le ▸ hθ_uIoc))

/-! ### Part 4: Closed-Form Cayley Argument Formulas on `Metric.ball 0 1` -/

private noncomputable def cayleyUpper (w : ℂ) : ℂ := I * ((1 + w) / (1 - w))

private lemma cayleyUpper_re_im (w : ℂ) : (cayleyUpper w).re = -2 * w.im / ‖1 - w‖ ^ 2 ∧
    (cayleyUpper w).im = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  simp only [cayleyUpper, mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub, zero_add,
    div_re, div_im, add_re, add_im, sub_re, sub_im, one_re, one_im, normSq_eq_norm_sq]
  have hnorm : w.re * w.re + w.im * w.im = ‖w‖ ^ 2 := by
    simpa [Complex.normSq_apply] using normSq_eq_norm_sq w
  exact ⟨by rw [← sub_div, ← neg_div]; congr 1; ring, by rw [← add_div]; congr 1; linarith⟩

private lemma cayleyUpper_im_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 < (cayleyUpper w).im := by
  have h1w : 1 - w ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hw
  rw [(cayleyUpper_re_im w).2]; exact div_pos
    (by nlinarith [mem_ball_zero_iff.mp hw, norm_nonneg w]) (sq_pos_of_pos (norm_pos_iff.mpr h1w))

private lemma harmonicOnNhd_cayleyUpper_arg_div_pi :
    HarmonicOnNhd (fun w : ℂ ↦ (cayleyUpper w).arg / Real.pi) (ball 0 1) := by
  have h1w : ∀ w ∈ ball (0 : ℂ) 1, 1 - w ≠ 0 := fun w hw h0 ↦ by
    simp [(sub_eq_zero.mp h0).symm] at hw
  have h_an : AnalyticOnNhd ℂ cayleyUpper (ball 0 1) := fun w hw ↦ analyticAt_const.mul
    ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) (h1w w hw))
  have h_log : AnalyticOnNhd ℂ (fun w ↦ log (cayleyUpper w)) (ball 0 1) :=
    AnalyticOnNhd.clog h_an fun _ hw ↦ mem_slitPlane_iff.mpr (Or.inr (cayleyUpper_im_pos hw).ne')
  have h_im : HarmonicOnNhd (fun w ↦ (cayleyUpper w).arg) (ball 0 1) := fun w hw ↦ by
    simpa only [log_im] using (h_log w hw).harmonicAt_im
  simpa only [div_eq_inv_mul, Pi.smul_def, smul_eq_mul] using h_im.const_smul (c := Real.pi⁻¹)

private lemma tendsto_cayleyUpper_arg_div_pi_radial {θ : ℝ}
    (h1 : circleMap 0 1 θ ≠ 1) (hn1 : circleMap 0 1 θ ≠ -1) :
    Tendsto (fun r : ℝ ↦ (cayleyUpper (circleMap 0 r θ)).arg / Real.pi) (𝓝[<] 1)
      (𝓝 ((upperHalfCircle 1).indicator (1 : ℂ → ℝ) (circleMap 0 1 θ))) := by
  let ζ := circleMap 0 1 θ
  have h1ζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr h1.symm
  have hcont_u : ContinuousAt cayleyUpper ζ := continuousAt_const.mul
    ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1ζ)
  have hcont_r : Continuous (fun r : ℝ ↦ circleMap 0 r θ) := by fun_prop
  have hlim_u : Tendsto (fun r : ℝ ↦ cayleyUpper (circleMap 0 r θ)) (𝓝[<] 1)
      (𝓝 (cayleyUpper ζ)) := (hcont_u.tendsto.comp (hcont_r.tendsto 1)).mono_left nhdsWithin_le_nhds
  have huζ_im : (cayleyUpper ζ).im = 0 := by simp [(cayleyUpper_re_im ζ).2, ζ]
  have huζ_re : (cayleyUpper ζ).re = -2 * ζ.im / ‖1 - ζ‖ ^ 2 := (cayleyUpper_re_im ζ).1
  have h1ζ_pos : 0 < ‖1 - ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1ζ)
  have hmem_punc : ζ ∈ sphere (0 : ℂ) 1 \ {1, -1} := ⟨by simp [ζ], fun h ↦ h.elim h1 hn1⟩
  rcases (upperHalfCircle_union_lowerHalfCircle norm_one).symm ▸ hmem_punc with hup | hlow
  · rw [indicator_of_mem hup, Pi.one_apply]
    have hpos : 0 < ζ.im := by simpa using hup.2
    have hre_neg : (cayleyUpper ζ).re < 0 := huζ_re ▸ div_neg_of_neg_of_pos (by linarith) h1ζ_pos
    have hev_im : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ (cayleyUpper (circleMap 0 r θ)).im := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (cayleyUpper_im_pos (by simp [abs_of_pos hr.1, hr.2])).le
    have hlim_arg := (tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hre_neg huζ_im).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim_u, hev_im⟩)
    simpa [div_self Real.pi_ne_zero] using hlim_arg.div_const Real.pi
  · rw [indicator_of_notMem
      (Set.disjoint_right.mp (disjoint_upperHalfCircle_lowerHalfCircle 1) hlow)]
    have hneg : ζ.im < 0 := by simpa using hlow.2
    have hre_pos : 0 < (cayleyUpper ζ).re := huζ_re ▸ div_pos (by linarith) h1ζ_pos
    have harg0 : (cayleyUpper ζ).arg = 0 := arg_eq_zero_iff.mpr ⟨hre_pos.le, huζ_im⟩
    have hc := (continuousAt_arg (mem_slitPlane_iff.mpr (Or.inl hre_pos))).tendsto.comp hlim_u
    rw [harg0] at hc; simpa using hc.div_const Real.pi

private lemma unitDiskHarmonicMeasure_upperHalfCircle_one {z : ℂ} (hz : z ∈ ball 0 1) :
    unitDiskHarmonicMeasure z (upperHalfCircle 1) = (cayleyUpper z).arg / Real.pi := by
  let v : ℂ → ℝ := fun w ↦ (cayleyUpper w).arg / Real.pi
  have hc_set : (circleMap 0 1 ⁻¹' ({1, -1} : Set ℂ)).Countable :=
    ((Set.countable_singleton (-1 : ℂ)).insert 1).preimage_circleMap 0 one_ne_zero
  have hae : ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 θ ∉ ({1, -1} : Set ℂ) := by
    rw [ae_iff, show {θ : ℝ | ¬circleMap 0 1 θ ∉ ({1, -1} : Set ℂ)} =
      circleMap 0 1 ⁻¹' ({1, -1} : Set ℂ) from Set.ext fun _ ↦ Classical.not_not]
    exact hc_set.measure_zero volume
  have hlim := tendsto_poissonKernel_radial_mul hz (f := fun r θ ↦ v (circleMap 0 r θ))
    (g := fun θ ↦ (upperHalfCircle 1).indicator 1 (circleMap 0 1 θ)) (C := 1)
    (fun r hr ↦ by
      have hr_pos : 0 < r := by linarith [norm_nonneg z, hr.1]
      exact (harmonicOnNhd_cayleyUpper_arg_div_pi.continuousOn.comp_continuous
        (continuous_circleMap 0 r) fun θ ↦ by simp [abs_of_pos hr_pos, hr.2]).aestronglyMeasurable)
    (fun r _ θ ↦ by
      dsimp only [v]; rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      exact (div_le_one Real.pi_pos).mpr (abs_arg_le_pi _))
    (hae.mono fun _ hθ _ ↦
      tendsto_cayleyUpper_arg_div_pi_radial (fun h ↦ hθ (Or.inl h)) (fun h ↦ hθ (Or.inr h)))
  have hlim_avg : Tendsto (fun r : ℝ ↦ Real.circleAverage (poissonKernel 0 z • v) 0 r) (𝓝[<] 1)
      (𝓝 (unitDiskHarmonicMeasure z (upperHalfCircle 1))) := by
    simpa only [unitDiskHarmonicMeasure_def, TauCeti.planarPoissonIntegral_def,
      Real.circleAverage_def, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using hlim
  have hev_eq : (fun r : ℝ ↦ Real.circleAverage (poissonKernel 0 z • v) 0 r) =ᶠ[𝓝[<] 1]
      fun _ ↦ v z := eventually_of_mem (Ioo_mem_nhdsLT (mem_ball_zero_iff.mp hz)) fun _ hr ↦
    (harmonicOnNhd_cayleyUpper_arg_div_pi.mono
      (closedBall_subset_ball hr.2)).circleAverage_poissonKernel_smul (mem_ball_zero_iff.mpr hr.1)
  exact tendsto_nhds_unique hlim_avg (tendsto_const_nhds.congr' hev_eq.symm)

/-- **Cayley argument formula for the upper open half-circle** on `Metric.ball 0 1`. -/
theorem unitDiskHarmonicMeasure_upperHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) {z : ℂ}
    (hz : z ∈ ball 0 1) :
    unitDiskHarmonicMeasure z (upperHalfCircle τ) = (I * ((τ + z) / (τ - z))).arg / Real.pi := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hzτ : z / τ ∈ ball (0 : ℂ) 1 := by simpa [norm_div, hτ] using mem_ball_zero_iff.mp hz
  rw [← image_mul_upperHalfCircle_one hτ, ← mul_div_cancel₀ z hτ0]
  conv_lhs => rw [unitDiskHarmonicMeasure_mul_left hτ (z / τ) (upperHalfCircle 1)]
  rw [unitDiskHarmonicMeasure_upperHalfCircle_one hzτ]
  have hfrac : (1 + z / τ) / (1 - z / τ) = (τ + z) / (τ - z) := by field_simp [hτ0]
  simp only [cayleyUpper, mul_div_cancel₀ z hτ0, hfrac]

/-- **Cayley argument formula for the lower open half-circle** on `Metric.ball 0 1`. -/
theorem unitDiskHarmonicMeasure_lowerHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) {z : ℂ}
    (hz : z ∈ ball 0 1) : unitDiskHarmonicMeasure z (lowerHalfCircle τ) =
      1 - (I * ((τ + z) / (τ - z))).arg / Real.pi := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  let w := z / τ
  have hw : w ∈ ball (0 : ℂ) 1 := by simpa [w, norm_div, hτ] using mem_ball_zero_iff.mp hz
  have hwc : conj w ∈ ball (0 : ℂ) 1 := by simpa using mem_ball_zero_iff.mp hw
  rw [← image_mul_lowerHalfCircle_one hτ, show z = τ * w from (mul_div_cancel₀ z hτ0).symm]
  conv_lhs => rw [unitDiskHarmonicMeasure_mul_left hτ w (lowerHalfCircle 1)]
  rw [← image_conj_upperHalfCircle_one, ← conj_conj w]
  conv_lhs => rw [unitDiskHarmonicMeasure_conj (conj w) (upperHalfCircle 1)]
  rw [conj_conj, unitDiskHarmonicMeasure_upperHalfCircle_one hwc]
  have hu_conj : cayleyUpper (conj w) = -conj (cayleyUpper w) := by simp [cayleyUpper]
  have him_pos : 0 < (cayleyUpper w).im := cayleyUpper_im_pos hw
  have hne_pi : (cayleyUpper w).arg ≠ Real.pi := fun hpi ↦ him_pos.ne' (arg_eq_pi_iff.mp hpi).2
  have harg_eq : (cayleyUpper (conj w)).arg = Real.pi - (cayleyUpper w).arg := by
    rw [hu_conj, arg_neg_eq_arg_add_pi_of_im_neg (by simpa using him_pos),
      arg_conj, ite_eq_right hne_pi]; ring
  have hfrac : (1 + w) / (1 - w) = (τ + τ * w) / (τ - τ * w) := by field_simp [hτ0]
  rw [harg_eq, sub_div, div_self Real.pi_ne_zero]; simp only [cayleyUpper, hfrac]

/-! ### Part 5: Metric Closer-Subarc Characterization -/

private lemma infDist_upper_lt_lower_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    infDist w (upperHalfCircle 1) < infDist w (lowerHalfCircle 1) := by
  have hw0 : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let ζ₀ : ℂ := ((‖w‖⁻¹ : ℝ) : ℂ) * w
  have hζ₀_mem : ζ₀ ∈ upperHalfCircle 1 :=
    ⟨by simp [ζ₀, hwnorm_pos.ne'], by simp only [ζ₀, div_one, im_ofReal_mul]; positivity⟩
  have hdist_ζ₀ : dist w ζ₀ = |‖w‖ - 1| := by
    have hsub : w - ζ₀ = (((‖w‖ - 1) / ‖w‖ : ℝ) : ℂ) * w := by
      dsimp [ζ₀]; push_cast; field_simp [hwnorm_pos.ne']
    rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos hwnorm_pos, div_mul_cancel₀ _ hwnorm_pos.ne']
  let c : ℝ := Real.sqrt (‖w‖ ^ 2 + 1 - 2 * |w.re|)
  have hsq_sum : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    simpa [sq, Complex.normSq_apply] using normSq_eq_norm_sq w
  have hc_sq_pos : 0 < ‖w‖ ^ 2 + 1 - 2 * |w.re| := by
    nlinarith [sq_abs w.re, sq_pos_of_pos hw, sq_nonneg (|w.re| - 1)]
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc_sq_pos
  have hre_lt_norm : |w.re| < ‖w‖ := by
    rw [← abs_of_pos hwnorm_pos, ← sq_lt_sq]; nlinarith [sq_pos_of_pos hw]
  have hlt_c : |‖w‖ - 1| < c := by
    rw [← abs_of_pos hc_pos, ← sq_lt_sq, Real.sq_sqrt hc_sq_pos.le]; nlinarith
  have hc_le_inf : c ≤ infDist w (lowerHalfCircle 1) := by
    refine (le_infDist (lowerHalfCircle_nonempty norm_one)).mpr fun ζ hζ ↦ ?_
    have hζ_norm : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ.1
    have hζ_im : ζ.im < 0 := by simpa using hζ.2
    have hζ_re_le : |ζ.re| ≤ 1 := by simpa [hζ_norm] using abs_re_le_norm ζ
    have hprod_re : w.re * ζ.re ≤ |w.re| := (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul_of_nonneg_left hζ_re_le (abs_nonneg _)).trans_eq (mul_one _)))
    have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      simpa [sq, Complex.normSq_apply, hζ_norm] using normSq_eq_norm_sq ζ
    have hexp : dist w ζ ^ 2 = (w.re - ζ.re) ^ 2 + (w.im - ζ.im) ^ 2 := by
      rw [dist_eq_norm, ← normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
    exact Real.sqrt_le_iff.mpr ⟨dist_nonneg, by nlinarith [mul_neg_of_pos_of_neg hw hζ_im]⟩
  exact (infDist_le_dist_of_mem hζ₀_mem).trans_lt ((hdist_ζ₀ ▸ hlt_c).trans_le hc_le_inf)

private lemma infDist_upperHalfCircle_one_lt_iff {w : ℂ} :
    infDist w (upperHalfCircle 1) < infDist w (lowerHalfCircle 1) ↔ 0 < w.im := by
  have hconj_iso : Isometry (conj : ℂ → ℂ) :=
    Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, ← map_sub]
  have hconj_L : infDist w (lowerHalfCircle 1) = infDist (conj w) (upperHalfCircle 1) := by
    rw [← image_conj_upperHalfCircle_one, ← conj_conj w, infDist_image hconj_iso, conj_conj]
  refine ⟨fun hlt ↦ ?_, infDist_upper_lt_lower_of_im_pos⟩
  rcases lt_trichotomy 0 w.im with hpos | him0 | hneg
  · exact hpos
  · rw [hconj_L, (Complex.ext rfl (by simp [him0.symm]) : conj w = w)] at hlt
    exact False.elim (lt_irrefl _ hlt)
  · have hrev := infDist_upper_lt_lower_of_im_pos (w := conj w) (by simpa using hneg)
    rw [← image_conj_upperHalfCircle_one, infDist_image hconj_iso, ← hconj_L] at hrev
    exact False.elim (lt_asymm hlt hrev)

/-- Closer-subarc criterion for `upperHalfCircle τ` (`‖τ‖ = 1`). -/
theorem infDist_upperHalfCircle_lt_lowerHalfCircle_iff {τ : ℂ} (hτ : ‖τ‖ = 1) {z : ℂ} :
    infDist z (upperHalfCircle τ) < infDist z (lowerHalfCircle τ) ↔ 0 < (z / τ).im := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hiso : Isometry (τ * ·) :=
    Isometry.of_dist_eq fun a b ↦ by simp [dist_eq_norm, ← mul_sub, hτ]
  rw [← image_mul_upperHalfCircle_one hτ, ← image_mul_lowerHalfCircle_one hτ,
    ← mul_div_cancel₀ z hτ0, infDist_image hiso, infDist_image hiso, mul_div_cancel₀ z hτ0]
  exact infDist_upperHalfCircle_one_lt_iff

/-- Closer-subarc criterion for `lowerHalfCircle τ` (`‖τ‖ = 1`). -/
theorem infDist_lowerHalfCircle_lt_upperHalfCircle_iff {τ : ℂ} (hτ : ‖τ‖ = 1) {z : ℂ} :
    infDist z (lowerHalfCircle τ) < infDist z (upperHalfCircle τ) ↔ (z / τ).im < 0 := by
  simpa [upperHalfCircle_neg, lowerHalfCircle_neg, div_neg] using
    infDist_upperHalfCircle_lt_lowerHalfCircle_iff (τ := -τ) (by simpa using hτ) (z := z)

/-- **Farther half-circle minimum formula** for an opposite open half-circle pair `(E₁, E₂)`. -/
theorem unitDiskHarmonicMeasure_eq_min_of_infDist_lt {τ : ℂ} {E₁ E₂ : Set ℂ}
    (hpair : IsOppositeHalfCirclePair τ E₁ E₂) (hτ : ‖τ‖ = 1) {z : ℂ} (hz : z ∈ ball 0 1)
    (hdist : infDist z E₁ < infDist z E₂) :
    unitDiskHarmonicMeasure z E₂ = min ((I * ((τ + z) / (τ - z))).arg / Real.pi)
      (1 - (I * ((τ + z) / (τ - z))).arg / Real.pi) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  let w := z / τ
  have hw : w ∈ ball (0 : ℂ) 1 := by simpa [w, norm_div, hτ] using mem_ball_zero_iff.mp hz
  have h1w : 1 - w ≠ 0 := fun h0 ↦ by simp [(sub_eq_zero.mp h0).symm] at hw
  have h1w_pos : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1w)
  have hu_eq : I * ((τ + z) / (τ - z)) = cayleyUpper w := by
    dsimp [cayleyUpper, w]; congr 1; field_simp [hτ0]
  have hhalf : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp [Real.pi_ne_zero]
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have him_pos : 0 < w.im := (infDist_upperHalfCircle_lt_lowerHalfCircle_iff hτ).mp hdist
    rw [unitDiskHarmonicMeasure_lowerHalfCircle hτ hz, hu_eq]
    have hre_neg : (cayleyUpper w).re < 0 :=
      (cayleyUpper_re_im w).1 ▸ div_neg_of_neg_of_pos (by linarith) h1w_pos
    have him_u_pos : 0 < (cayleyUpper w).im := cayleyUpper_im_pos hw
    have harg_gt : Real.pi / 2 < (cayleyUpper w).arg := by
      by_contra hle; rcases arg_le_pi_div_two_iff.mp (not_lt.mp hle) with hre | him <;> linarith
    have hlt := (div_lt_div_iff_of_pos_right Real.pi_pos).mpr harg_gt
    exact (min_eq_right (by linarith)).symm
  · have him_neg : w.im < 0 := (infDist_lowerHalfCircle_lt_upperHalfCircle_iff hτ).mp hdist
    rw [unitDiskHarmonicMeasure_upperHalfCircle hτ hz, hu_eq]
    have hre_pos : 0 < (cayleyUpper w).re :=
      (cayleyUpper_re_im w).1 ▸ div_pos (by linarith) h1w_pos
    have hle := (div_le_div_iff_of_pos_right Real.pi_pos).mpr
      (arg_le_pi_div_two_iff.mpr (Or.inl hre_pos.le))
    exact (min_eq_left (by linarith)).symm

/-! ### Part 6: Sub-Poisson & Super-Poisson Barrier Comparison Principles -/
private noncomputable def poissonDiskExt (g : ℂ → ℝ) (r : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ < r then TauCeti.planarPoissonIntegral g 0 r w else g w

private lemma harmonicOnNhd_and_continuousOn_poissonDiskExt {g : ℂ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (closedBall 0 r)) : HarmonicOnNhd (poissonDiskExt g r) (ball 0 r) ∧
      ContinuousOn (poissonDiskExt g r) (closedBall 0 r) := by
  have habs : |r| = r := abs_of_pos hr
  have hgs : ContinuousOn g (sphere (0 : ℂ) |r|) := habs.symm ▸ hg.mono sphere_subset_closedBall
  have hH : HarmonicOnNhd (poissonDiskExt g r) (ball 0 r) := fun z hz ↦
    (harmonicAt_congr_nhds <| eventually_of_mem (isOpen_ball.mem_nhds hz) fun _ hw ↦
      ite_eq_left (mem_ball_zero_iff.mp hw)).2 <|
      TauCeti.harmonicOnNhd_planarPoissonIntegral hgs.circleIntegrable' z
        (habs.symm ▸ Set.disjoint_right.mp sphere_disjoint_ball hz)
  refine ⟨hH, fun z hz ↦ ?_⟩
  by_cases hlt : ‖z‖ < r
  · exact (hH.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hlt))).continuousWithinAt
  · rw [← inter_union_sdiff (closedBall 0 r) (ball 0 r), continuousWithinAt_union]
    refine ⟨?_, ((hg z hz).mono sdiff_subset).congr
      (fun _ hw ↦ ite_eq_right (mt mem_ball_zero_iff.mpr hw.2)) (ite_eq_right hlt)⟩
    rw [ContinuousWithinAt, poissonDiskExt, ite_eq_right hlt]
    exact ((TauCeti.tendsto_planarPoissonIntegral hgs <| by
      rw [habs, mem_sphere_zero_iff_norm]
      exact (mem_closedBall_zero_iff.mp hz).antisymm (not_lt.mp hlt)).mono_left <|
      nhdsWithin_mono _ (habs.symm ▸ inter_subset_right)).congr' <|
      eventually_of_mem self_mem_nhdsWithin fun _ hw ↦
        (ite_eq_left (mem_ball_zero_iff.mp hw.2)).symm

/-- **Concentric sub-Poisson comparison on positivity support** on `Metric.ball 0 1`. -/
theorem le_planarPoissonIntegral_of_nonneg_harmonicAt_pos {v : ℂ → ℝ}
    (hv_cont : ContinuousOn v (ball 0 1)) (hv_nonneg : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ v w)
    (hv_harm : ∀ w ∈ ball (0 : ℂ) 1, 0 < v w → HarmonicAt v w) {z : ℂ} {r : ℝ}
    (hr : r ∈ Ioo ‖z‖ 1) : v z ≤ TauCeti.planarPoissonIntegral v 0 r z := by
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hr.1
  have habs : |r| = r := abs_of_pos hr_pos
  have hv_cb : ContinuousOn v (closedBall 0 r) := hv_cont.mono (closedBall_subset_ball hr.2)
  obtain ⟨hH_harm, hH_cont⟩ := harmonicOnNhd_and_continuousOn_poissonDiskExt hr_pos hv_cb
  let d : ℂ → ℝ := fun w ↦ v w - poissonDiskExt v r w
  have hd_cont : ContinuousOn d (closedBall 0 r) := hv_cb.sub hH_cont
  have hz_cb : z ∈ closedBall (0 : ℂ) r := mem_closedBall_zero_iff.mpr hr.1.le
  suffices hle : d z ≤ 0 by
    have hHz : poissonDiskExt v r z = TauCeti.planarPoissonIntegral v 0 r z := ite_eq_left hr.1
    linarith [show d z = v z - poissonDiskExt v r z from rfl]
  by_contra! hdz_pos
  obtain ⟨w₁, hw₁_cb, hw₁_max⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨z, hz_cb⟩ hd_cont
  let M : ℝ := d w₁
  have hM_pos : 0 < M := hdz_pos.trans_le (hw₁_max hz_cb)
  have hK_comp : IsCompact (closedBall (0 : ℂ) r ∩ d ⁻¹' {M}) :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      (hd_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
      inter_subset_left
  obtain ⟨w₀, ⟨hw₀_cb, hw₀_d⟩, hw₀_max⟩ :=
    hK_comp.exists_isMaxOn ⟨w₁, hw₁_cb, rfl⟩ continuous_norm.continuousOn
  have hw₀_d_eq : d w₀ = M := hw₀_d
  have hw₀_lt : ‖w₀‖ < r := (mem_closedBall_zero_iff.mp hw₀_cb).lt_of_ne fun hnorm_eq ↦ by
    have hHw₀ : poissonDiskExt v r w₀ = v w₀ := ite_eq_right (by linarith)
    exact hM_pos.ne' (hw₀_d_eq.symm.trans (by simp [d, hHw₀]))
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr hw₀_lt
  have hH_nonneg : 0 ≤ poissonDiskExt v r w₀ := by
    rw [poissonDiskExt, ite_eq_left hw₀_lt]
    refine TauCeti.planarPoissonIntegral_nonneg (by simpa [habs] using hw₀_ball) fun ζ hζ ↦ ?_
    exact hv_nonneg ζ (mem_ball_zero_iff.mpr
      ((by simpa [habs] using mem_sphere_zero_iff_norm.mp hζ : ‖ζ‖ = r).trans_lt hr.2))
  have hvw₀_pos : 0 < v w₀ := by linarith [show v w₀ - poissonDiskExt v r w₀ = M from hw₀_d_eq]
  have hd_harm_w₀ : HarmonicAt d w₀ :=
    (hv_harm w₀ (ball_subset_ball hr.2.le hw₀_ball) hvw₀_pos).sub (hH_harm w₀ hw₀_ball)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff_ball.mp
    (hd_harm_w₀.eventually.and (isOpen_ball.mem_nhds hw₀_ball))
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hcb_sub : closedBall w₀ |ε| ⊆ ball w₀ δ := by
    rw [abs_of_pos hε_pos]; exact closedBall_subset_ball (half_lt_self hδ_pos)
  have hd_harm_cb : HarmonicOnNhd d (closedBall w₀ |ε|) := fun y hy ↦ (hδ_sub y (hcb_sub hy)).1
  have h_mvp : Real.circleAverage d w₀ ε = M :=
    (InnerProductSpace.HarmonicOnNhd.circleAverage_eq hd_harm_cb).trans hw₀_d_eq
  have hd_ci : CircleIntegrable d w₀ ε :=
    (hd_harm_cb.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
  have h_zero_avg : Real.circleAverage (fun y ↦ M - d y) w₀ ε = 0 := by
    rw [Real.circleAverage_fun_sub (circleIntegrable_const M w₀ ε) hd_ci,
      Real.circleAverage_const, h_mvp, sub_self]
  have h_zero_int : ∫ θ in 0..2 * Real.pi, (M - d (circleMap w₀ ε θ)) = 0 := by
    rw [Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at h_zero_avg
    exact h_zero_avg.resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  let y₁ : ℂ := if w₀ = 0 then (ε : ℂ) else (((1 + ε / ‖w₀‖ : ℝ) : ℂ) * w₀)
  have hy₁_sph : y₁ ∈ sphere w₀ |ε| := by
    rw [mem_sphere_iff_norm, abs_of_pos hε_pos]
    by_cases hw₀0 : w₀ = 0
    · simp [y₁, hw₀0, abs_of_pos hε_pos]
    · have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀0
      have hsub : y₁ - w₀ = ((ε / ‖w₀‖ : ℝ) : ℂ) * w₀ := by
        simp only [y₁, ite_eq_right hw₀0]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_of_pos hε_pos, abs_of_pos hnorm_pos, div_mul_cancel₀ _ hnorm_pos.ne']
  have hy₁_norm : ‖y₁‖ = ‖w₀‖ + ε := by
    by_cases hw₀0 : w₀ = 0
    · simp [y₁, hw₀0, abs_of_pos hε_pos]
    · have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀0
      simp only [y₁, ite_eq_right hw₀0, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 + ε / ‖w₀‖)]; field_simp [hnorm_pos.ne']
  have hy₁_cb : y₁ ∈ closedBall (0 : ℂ) r :=
    ball_subset_closedBall ((hδ_sub y₁ (hcb_sub (sphere_subset_closedBall hy₁_sph))).2)
  have hdy₁_eq : d y₁ = M := by
    refine le_antisymm (hw₁_max hy₁_cb) ?_
    by_contra! hlt_M
    obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := (image_circleMap_Ioc w₀ ε).symm ▸ hy₁_sph
    have hθ_cb : ∀ θ, circleMap w₀ ε θ ∈ closedBall (0 : ℂ) r := fun θ ↦ ball_subset_closedBall
      (hδ_sub _ (hcb_sub (sphere_subset_closedBall (circleMap_mem_sphere' w₀ ε θ)))).2
    have hφ_cont : Continuous (fun θ : ℝ ↦ M - d (circleMap w₀ ε θ)) :=
      continuous_const.sub (hd_cont.comp_continuous (continuous_circleMap w₀ ε) hθ_cb)
    exact (intervalIntegral.integral_pos Real.two_pi_pos hφ_cont.continuousOn
      (fun θ _ ↦ by linarith [show d (circleMap w₀ ε θ) ≤ M from hw₁_max (hθ_cb θ)])
      ⟨θ₁, Ioc_subset_Icc_self hθ₁_mem, by rw [hθ₁_eq]; linarith⟩).ne' h_zero_int
  have hy₁_le : ‖y₁‖ ≤ ‖w₀‖ := hw₀_max ⟨hy₁_cb, hdy₁_eq⟩; linarith

/-- **Radial sub-Poisson comparison** against `unitDiskHarmonicMeasure` on `ball 0 1`. -/
theorem le_unitDiskHarmonicMeasure_of_nonneg_harmonicAt_pos_radial {v : ℂ → ℝ} {M : ℝ}
    {E : Set ℂ} (hv_cont : ContinuousOn v (ball 0 1))
    (hv_bound : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ v w ∧ v w ≤ M)
    (hv_harm : ∀ w ∈ ball (0 : ℂ) 1, 0 < v w → HarmonicAt v w)
    (hE : CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1) {z : ℂ} (hz : z ∈ ball 0 1)
    (hrad : ∀ᵐ θ : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[<] (1 : ℝ),
      v (circleMap 0 r θ) ≤ E.indicator 1 (circleMap 0 1 θ) + ε) :
    v z ≤ unitDiskHarmonicMeasure z E := by
  have hznorm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let g : ℝ → ℝ := fun θ ↦ E.indicator 1 (circleMap 0 1 θ)
  let posErr : ℝ → ℝ → ℝ := fun r θ ↦ max (v (circleMap 0 r θ) - g θ) 0
  let f : ℝ → ℝ → ℝ := fun r θ ↦ g θ + posErr r θ
  let B : ℝ := 1 / ((1 - ‖z‖) / 2) ^ 2
  have hg_ii : IntervalIntegrable g volume 0 (2 * Real.pi) := hE
  have hg_meas : AEStronglyMeasurable g (volume.restrict (uIoc 0 (2 * Real.pi))) :=
    uIoc_of_le Real.two_pi_pos.le ▸ hg_ii.1.aestronglyMeasurable
  have hf_meas : ∀ r ∈ Ioo ((‖z‖ + 1) / 2) 1,
      AEStronglyMeasurable (f r) (volume.restrict (uIoc 0 (2 * Real.pi))) := fun r hr ↦ by
    have hr_pos : 0 < r := by linarith [norm_nonneg z, hr.1]
    have hv_r_cont : Continuous (fun θ : ℝ ↦ v (circleMap 0 r θ)) :=
      hv_cont.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by simp [abs_of_pos hr_pos, hr.2]
    exact hg_meas.add ((hv_r_cont.aestronglyMeasurable.sub hg_meas).sup aestronglyMeasurable_const)
  have hf_bound : ∀ r ∈ Ioo ((‖z‖ + 1) / 2) 1, ∀ θ, ‖f r θ‖ ≤ 1 + max M 0 := fun r hr θ ↦ by
    have hr_pos : 0 < r := by linarith [norm_nonneg z, hr.1]
    have hg0 : 0 ≤ g θ := indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hgle : g θ ≤ 1 := indicator_le_self' (fun _ _ ↦ zero_le_one) _
    have hp0 : 0 ≤ posErr r θ := le_max_right _ _
    have hv_mem : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by simp [abs_of_pos hr_pos, hr.2]
    have hple : posErr r θ ≤ max M 0 := max_le_max (by linarith [(hv_bound _ hv_mem).2]) le_rfl
    rw [Real.norm_of_nonneg (add_nonneg hg0 hp0)]; linarith
  have hlim := tendsto_poissonKernel_radial_mul hz (C := 1 + max M 0) hf_meas hf_bound (by
    filter_upwards [hrad] with θ hθ_rad _
    have hp_lim : Tendsto (fun r : ℝ ↦ posErr r θ) (𝓝[<] 1) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hθ_rad (ε / 2) (half_pos hε)] with r hr_le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      linarith [show posErr r θ ≤ ε / 2 from max_le (by linarith) (half_pos hε).le]
    simpa [f] using tendsto_const_nhds.add hp_lim)
  have havg_lim : Tendsto (fun r : ℝ ↦ (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi,
      poissonKernel 0 z (circleMap 0 r θ) * f r θ) (𝓝[<] 1) (𝓝 (unitDiskHarmonicMeasure z E)) := by
    simpa only [unitDiskHarmonicMeasure_def, TauCeti.planarPoissonIntegral_def,
      Real.circleAverage_def, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, g] using hlim
  refine ge_of_tendsto havg_lim ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [norm_nonneg z] : (‖z‖ + 1) / 2 < 1)] with r hr
  have hr_z : r ∈ Ioo ‖z‖ 1 := ⟨by linarith [hr.1], hr.2⟩
  have hr_pos : 0 < r := by linarith [norm_nonneg z, hr.1]
  have hK_cont_sph : ContinuousOn (poissonKernel 0 z) (sphere 0 |r|) :=
    TauCeti.continuousOn_poissonKernel
      (Set.disjoint_right.mp sphere_disjoint_ball (by simp [abs_of_pos hr_pos, hr_z.1]))
  have hv_sph : ContinuousOn v (sphere 0 |r|) :=
    hv_cont.mono (by rw [abs_of_pos hr_pos]; exact sphere_subset_ball hr.2)
  have hv_ci : CircleIntegrable (poissonKernel 0 z • v) 0 r :=
    hv_sph.circleIntegrable'.continuousOn_smul hK_cont_sph
  have hF_ii : IntervalIntegrable (fun θ ↦ poissonKernel 0 z (circleMap 0 r θ) * f r θ)
      volume 0 (2 * Real.pi) := by
    have hK_cont : Continuous (fun θ : ℝ ↦ poissonKernel 0 z (circleMap 0 r θ)) :=
      hK_cont_sph.comp_continuous (continuous_circleMap 0 r) (circleMap_mem_sphere' 0 r)
    refine (intervalIntegrable_const (c := B * (1 + max M 0))).mono_fun'
      (hK_cont.aestronglyMeasurable.mul (hf_meas r hr)) (Eventually.of_forall fun θ ↦ ?_)
    dsimp only; rw [norm_mul]
    exact mul_le_mul (poissonKernel_circleMap_le_of_mem_Ioo hz hr θ) (hf_bound r hr θ)
      (norm_nonneg _) (by positivity)
  refine (le_planarPoissonIntegral_of_nonneg_harmonicAt_pos hv_cont (fun w hw ↦ (hv_bound w hw).1)
    hv_harm hr_z).trans ?_
  rw [TauCeti.planarPoissonIntegral_def, Real.circleAverage_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le hv_ci hF_ii fun θ _ ↦ ?_)
    (inv_nonneg.mpr Real.two_pi_pos.le)
  exact mul_le_mul_of_nonneg_left
    (by dsimp [f, posErr]; linarith [le_max_left (v (circleMap 0 r θ) - g θ) 0])
    (TauCeti.poissonKernel_nonneg (by simp [abs_of_pos hr_pos, hr_z.1.le]))

/-- **Radial super-Poisson comparison** against `unitDiskHarmonicMeasure` on `ball 0 1`. -/
theorem unitDiskHarmonicMeasure_le_of_le_one_harmonicAt_lt_one_radial {v : ℂ → ℝ} {E : Set ℂ}
    (hv_cont : ContinuousOn v (ball 0 1)) (hv_bound : ∀ w ∈ ball (0 : ℂ) 1, 0 ≤ v w ∧ v w ≤ 1)
    (hv_harm : ∀ w ∈ ball (0 : ℂ) 1, v w < 1 → HarmonicAt v w)
    (hE : CircleIntegrable (E.indicator (1 : ℂ → ℝ)) 0 1) {z : ℂ} (hz : z ∈ ball 0 1)
    (hrad : ∀ᵐ θ : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝[<] (1 : ℝ),
      E.indicator 1 (circleMap 0 1 θ) - ε ≤ v (circleMap 0 r θ)) :
    unitDiskHarmonicMeasure z E ≤ v z := by
  have hEc : CircleIntegrable (Eᶜ.indicator (1 : ℂ → ℝ)) 0 1 :=
    Set.indicator_compl E (1 : ℂ → ℝ) ▸ (circleIntegrable_const 1 0 1).sub hE
  have hsub : 1 - v z ≤ unitDiskHarmonicMeasure z Eᶜ := by
    refine le_unitDiskHarmonicMeasure_of_nonneg_harmonicAt_pos_radial (M := 1)
      (continuousOn_const.sub hv_cont)
      (fun w hw ↦ ⟨sub_nonneg.mpr (hv_bound w hw).2, sub_le_self 1 (hv_bound w hw).1⟩)
      (fun w hw hpos ↦ (harmonicAt_const 1).sub (hv_harm w hw (sub_pos.mp hpos))) hEc hz ?_
    filter_upwards [hrad] with θ hθ ε hε; filter_upwards [hθ ε hε] with r hr
    have hcomp : Eᶜ.indicator (1 : ℂ → ℝ) (circleMap 0 1 θ) =
        1 - E.indicator 1 (circleMap 0 1 θ) := by simp [Set.indicator_compl]
    dsimp only [Pi.sub_apply]; linarith
  rw [unitDiskHarmonicMeasure_compl hE hz] at hsub; linarith

/-! ### Part 7: Explicit Interior Evaluations and Nontrivial Witnesses -/

/-- At `0`, any open half-circle `upperHalfCircle τ` (`‖τ‖ = 1`) has harmonic measure `1 / 2`. -/
@[simp] theorem unitDiskHarmonicMeasure_zero_upperHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) :
    unitDiskHarmonicMeasure 0 (upperHalfCircle τ) = 1 / 2 := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  rw [unitDiskHarmonicMeasure_upperHalfCircle hτ (mem_ball_self zero_lt_one), add_zero, sub_zero,
    div_self hτ0, mul_one, arg_I]; field_simp [Real.pi_ne_zero]

/-- At `0`, any open half-circle `lowerHalfCircle τ` (`‖τ‖ = 1`) has harmonic measure `1 / 2`. -/
@[simp] theorem unitDiskHarmonicMeasure_zero_lowerHalfCircle {τ : ℂ} (hτ : ‖τ‖ = 1) :
    unitDiskHarmonicMeasure 0 (lowerHalfCircle τ) = 1 / 2 := by
  rw [unitDiskHarmonicMeasure_lowerHalfCircle hτ (mem_ball_self zero_lt_one)]
  have h := unitDiskHarmonicMeasure_zero_upperHalfCircle hτ
  rw [unitDiskHarmonicMeasure_upperHalfCircle hτ (mem_ball_self zero_lt_one)] at h; linarith

/-- Strict interior witness: `1 / 2 < unitDiskHarmonicMeasure (I / 2) (upperHalfCircle 1)`. -/
theorem one_half_lt_unitDiskHarmonicMeasure_I_div_two_upperHalfCircle :
    1 / 2 < unitDiskHarmonicMeasure (I / 2) (upperHalfCircle 1) := by
  have hz : I / 2 ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_div, norm_I]; norm_num
  rw [unitDiskHarmonicMeasure_upperHalfCircle norm_one hz]
  have hne : (1 : ℂ) - I / 2 ≠ 0 := fun h0 ↦ by have := congr_arg re h0; norm_num at this
  have hw_eq : I * ((1 + I / 2) / (1 - I / 2)) = (-4 / 5 : ℂ) + (3 / 5 : ℂ) * I := by
    rw [← mul_div_assoc, div_eq_iff hne]; ring_nf; simp [I_sq]; ring
  rw [hw_eq]
  have harg_gt : Real.pi / 2 < ((-4 / 5 : ℂ) + (3 / 5 : ℂ) * I).arg := by
    by_contra hle; rcases arg_le_pi_div_two_iff.mp (not_lt.mp hle) with hre | him
    · norm_num at hre
    · norm_num at him
  have hdiv_gt := (div_lt_div_iff_of_pos_right Real.pi_pos).mpr harg_gt
  have hhalf : Real.pi / 2 / Real.pi = 1 / 2 := by field_simp [Real.pi_ne_zero]
  linarith

end Complex
