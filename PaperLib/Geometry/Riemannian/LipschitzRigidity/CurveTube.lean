/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Curve-Tube Slicing, Thin-Tube Asymptotics, and Inverse Lipschitz Bounds

Standard Lean axioms formalization of Euclidean tubular volume comparison around connected curves
(`MeasureTheory.euclideanUnitBallVolume`, straight-segment tube formula, hyperplane-slicing lower
bound), polygonal inclusion-exclusion thin-tube upper bounds for Lipschitz and `C^2` curves, and
the sharp `L ^ (n - 1)` inverse Lipschitz bound for volume-non-shrinking `L`-Lipschitz
homeomorphisms between closed connected boundaryless smooth Riemannian `n`-manifolds.

## Main declarations
* `MeasureTheory.euclideanUnitBallVolume`, `MeasureTheory.euclideanUnitBallVolume_def`,
  `MeasureTheory.euclideanUnitBallVolume_zero`, `MeasureTheory.euclideanUnitBallVolume_one`,
  `MeasureTheory.euclideanUnitBallVolume_two`, `MeasureTheory.euclideanUnitBallVolume_pos`,
  `MeasureTheory.euclideanUnitBallVolume_eq_pi_rpow_div_Gamma`,
  `MeasureTheory.volume_ball_eq_ofReal_euclideanUnitBallVolume_mul_pow`,
  `MeasureTheory.volume_toReal_ball_eq_euclideanUnitBallVolume_mul_pow`.
* `MeasureTheory.volume_thickening_segment_image_Icc`,
  `MeasureTheory.volume_toReal_thickening_segment_image_Icc`,
  `MeasureTheory.volume_toReal_thickening_segment_euclideanSpace`,
  `MeasureTheory.volume_thickening_segment_le_of_continuousOn`,
  `MeasureTheory.volume_toReal_thickening_segment_le_of_continuousOn`.
* `MeasureTheory.volume_toReal_thickening_image_Icc_le_of_lipschitzOnWith`,
  `MeasureTheory.eventually_volume_toReal_thickening_le_of_lipschitzOnWith`,
  `MeasureTheory.limsup_volume_toReal_thickening_div_le_of_lipschitzOnWith`,
  `MeasureTheory.eventually_volume_toReal_thickening_le_of_contDiffOn`,
  `MeasureTheory.limsup_volume_toReal_thickening_div_le_of_contDiffOn_const_speed`.
* `TauCeti.Manifold.lipschitzWith_symm_of_riemannianVolume_le`,
  `TauCeti.Manifold.lipschitzWith_symm_of_finrank_eq_of_riemannianVolume_le`,
  `TauCeti.Manifold.isometry_of_lipschitzWith_one_of_riemannianVolume_le`.

## Formalization Notes
None.
-/

public section
noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Module Set _root_.TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace _root_.MeasureTheory

/-! ### 1. Euclidean Unit-Ball Volume Constant `ω_k` -/

section UnitBallVolume
/-- The real Lebesgue volume `ω_k` of the open unit ball in `EuclideanSpace ℝ (Fin k)`. -/
@[expose] def euclideanUnitBallVolume (k : ℕ) : ℝ :=
  (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal

/-- Definitional unfolding of `MeasureTheory.euclideanUnitBallVolume`. -/
theorem euclideanUnitBallVolume_def (k : ℕ) :
    euclideanUnitBallVolume k = (volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)).toReal := rfl

/-- Gamma-function formula `ω_k = π^(k / 2) / Γ(k / 2 + 1)` for `euclideanUnitBallVolume`. -/
theorem euclideanUnitBallVolume_eq_pi_rpow_div_Gamma (k : ℕ) :
    euclideanUnitBallVolume k = Real.pi ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2 + 1) := by
  rw [euclideanUnitBallVolume_def, ← Measure.real_def, volume_real_unitBall,
    finrank_euclideanSpace_fin]

@[simp, grind =] theorem euclideanUnitBallVolume_zero : euclideanUnitBallVolume 0 = 1 := by
  simp [euclideanUnitBallVolume_eq_pi_rpow_div_Gamma]

@[simp, grind =] theorem euclideanUnitBallVolume_one : euclideanUnitBallVolume 1 = 2 := by
  rw [euclideanUnitBallVolume_eq_pi_rpow_div_Gamma, Nat.cast_one,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

@[simp, grind =] theorem euclideanUnitBallVolume_two : euclideanUnitBallVolume 2 = Real.pi := by
  rw [euclideanUnitBallVolume_eq_pi_rpow_div_Gamma, Nat.cast_ofNat,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
    show (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; simp

/-- In every dimension `k : ℕ`, `euclideanUnitBallVolume k` is strictly positive. -/
theorem euclideanUnitBallVolume_pos (k : ℕ) : 0 < euclideanUnitBallVolume k := by
  rw [euclideanUnitBallVolume_eq_pi_rpow_div_Gamma]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- Extended volume of an open ball of radius `r > 0` in a `k`-dimensional inner product space. -/
theorem volume_ball_eq_ofReal_euclideanUnitBallVolume_mul_pow
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} (hk : finrank ℝ V = k) (x : V) {r : ℝ}
    (hr : 0 < r) : volume (ball x r) = ENNReal.ofReal (euclideanUnitBallVolume k * r ^ k) := by
  subst hk; rcases subsingleton_or_nontrivial V with hV | hV
  · rw [finrank_zero_of_subsingleton, euclideanUnitBallVolume_zero, pow_zero, mul_one,
      ENNReal.ofReal_one]
    exact volume_eq_one_of_subsingleton (nonempty_ball.mpr hr)
  · rw [Measure.addHaar_ball_of_pos volume x hr, ← MeasureTheory.ofReal_measureReal
      measure_ball_lt_top.ne, volume_real_unitBall,
      ← euclideanUnitBallVolume_eq_pi_rpow_div_Gamma, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      mul_comm]

/-- Real volume of an open ball of radius `r > 0` in a `k`-dimensional inner product space. -/
theorem volume_toReal_ball_eq_euclideanUnitBallVolume_mul_pow
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {k : ℕ} (hk : finrank ℝ V = k) (x : V) {r : ℝ}
    (hr : 0 < r) : (volume (ball x r)).toReal = euclideanUnitBallVolume k * r ^ k := by
  rw [volume_ball_eq_ofReal_euclideanUnitBallVolume_mul_pow hk x hr,
    ENNReal.toReal_ofReal (mul_nonneg (euclideanUnitBallVolume_pos k).le (pow_nonneg hr.le k))]
end UnitBallVolume

/-! ### 2. Euclidean Straight-Segment Tube Volume and Connected-Curve Slicing Lower Bound -/

section SegmentSections
private theorem preimage_add_neg_thickening {V : Type*} [NormedAddCommGroup V]
    (v₁ : V) (r : ℝ) (S : Set V) :
    thickening r ((· + v₁) '' S) = (· + (-v₁)) ⁻¹' thickening r S := by
  ext x; simp only [mem_preimage, mem_thickening_iff, mem_image, exists_exists_and_eq_and]
  exact exists_congr fun z ↦ and_congr_right fun _ ↦ by
    rw [dist_eq_norm, dist_eq_norm, show x - (z + v₁) = x + -v₁ - z by abel]

private theorem segment_image_eq_smul_Icc {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) : (fun t : ℝ ↦ (1 - t) • v₁ + t • v₂) '' Icc (0 : ℝ) 1 =
      (· + v₁) '' ((fun s : ℝ ↦ s • (‖v₂ - v₁‖⁻¹ • (v₂ - v₁))) '' Icc 0 ‖v₂ - v₁‖) := by
  set d := ‖v₂ - v₁‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  ext x; simp only [mem_image, mem_Icc]; refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(t * d) • (d⁻¹ • (v₂ - v₁)), ⟨t * d, ⟨by positivity, ?_⟩, rfl⟩, ?_⟩
    · simpa using mul_le_mul_of_nonneg_right ht1 hd.le
    · rw [smul_smul, mul_inv_cancel_right₀ hd.ne', sub_smul, one_smul, smul_sub]; abel
  · rintro ⟨_, ⟨s, ⟨hs0, hsd⟩, rfl⟩, rfl⟩
    refine ⟨s / d, ⟨div_nonneg hs0 hd.le, (div_le_one hd).mpr hsd⟩, ?_⟩
    rw [smul_smul, div_eq_mul_inv, sub_smul, one_smul, smul_sub]; abel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
private theorem dist_add_smul_lt_iff {u : V} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r)
    (y : (ℝ ∙ u)ᗮ) (s a : ℝ) :
    dist ((y : V) + s • u) (a • u) < r ↔ ‖y‖ ^ 2 + (s - a) ^ 2 < r ^ 2 := by
  rw [dist_eq_norm, show (y : V) + s • u - a • u = (y : V) + (s - a) • u by rw [sub_smul]; abel,
    ← norm_add_smul_sq u hu y (s - a)]
  exact ⟨fun h ↦ sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr]),
    lt_of_pow_lt_pow_left₀ 2 hr.le⟩

private theorem section_ray_thickening_neg {u : V} (hu : ‖u‖ = 1) {d r s : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hs : s < 0) :
    {y : (ℝ ∙ u)ᗮ | (y : V) + s • u ∈ thickening r ((· • u) '' Icc 0 d)} =
      {y : (ℝ ∙ u)ᗮ | (y : V) + s • u ∈ ball (0 : V) r} := by
  ext y; simp only [mem_ofPred_eq, mem_thickening_iff, mem_image, mem_Icc,
    exists_exists_and_eq_and, mem_ball, ← zero_smul ℝ u, dist_add_smul_lt_iff hu hr, sub_zero]
  exact ⟨fun ⟨a, ⟨ha0, _⟩, h⟩ ↦ by nlinarith, fun h ↦ ⟨0, ⟨le_rfl, hd.le⟩, by simpa using h⟩⟩

private theorem section_ray_thickening_mid {u : V} (hu : ‖u‖ = 1) {d r s : ℝ}
    (hr : 0 < r) (hs : s ∈ Icc 0 d) :
    {y : (ℝ ∙ u)ᗮ | (y : V) + s • u ∈ thickening r ((· • u) '' Icc 0 d)} =
      ball (0 : (ℝ ∙ u)ᗮ) r := by
  ext y; simp only [mem_ofPred_eq, mem_thickening_iff, mem_image, exists_exists_and_eq_and,
    mem_ball, dist_zero_right, dist_add_smul_lt_iff hu hr]
  refine ⟨fun ⟨a, _, h⟩ ↦
    lt_of_pow_lt_pow_left₀ 2 hr.le (by nlinarith [sq_nonneg (s - a)]), fun hy ↦ ⟨s, hs, ?_⟩⟩
  have : ‖y‖ ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hr])
  linarith

private theorem section_ray_thickening_pos {u : V} (hu : ‖u‖ = 1) {d r s : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hs : d < s) :
    {y : (ℝ ∙ u)ᗮ | (y : V) + s • u ∈ thickening r ((· • u) '' Icc 0 d)} =
      {y : (ℝ ∙ u)ᗮ | (y : V) + (s - d) • u ∈ ball (0 : V) r} := by
  ext y; simp only [mem_ofPred_eq, mem_thickening_iff, mem_image, mem_Icc,
    exists_exists_and_eq_and, mem_ball, ← zero_smul ℝ u, dist_add_smul_lt_iff hu hr, sub_zero]
  exact ⟨fun ⟨a, ⟨_, had⟩, h⟩ ↦ by nlinarith, fun h ↦ ⟨d, ⟨hd.le, le_rfl⟩, h⟩⟩
end SegmentSections
section SegmentTubeSlicing
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- **Exact tube volume around a Euclidean straight segment** (`ℝ≥0∞` form). -/
theorem volume_thickening_segment_image_Icc {n : ℕ} (hdim : finrank ℝ V = n) (hn : 1 ≤ n)
    (v₁ v₂ : V) {r : ℝ} (hr : 0 < r) :
    volume (thickening r ((fun t : ℝ ↦ (1 - t) • v₁ + t • v₂) '' Icc 0 1)) =
      ENNReal.ofReal (‖v₂ - v₁‖ * euclideanUnitBallVolume (n - 1) * r ^ (n - 1) +
        euclideanUnitBallVolume n * r ^ n) := by
  rcases eq_or_ne v₁ v₂ with rfl | hne
  · have himg : (fun t : ℝ ↦ (1 - t) • v₁ + t • v₁) '' Icc (0 : ℝ) 1 = {v₁} := Set.ext fun x ↦ by
      simp only [mem_image, mem_Icc, mem_singleton_iff]
      exact ⟨by rintro ⟨t, -, rfl⟩; rw [← add_smul]; simp,
        fun hx ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hx]⟩⟩
    rw [himg, thickening_singleton, sub_self, norm_zero, zero_mul, zero_mul, zero_add,
      volume_ball_eq_ofReal_euclideanUnitBallVolume_mul_pow hdim v₁ hr]
  · set d := ‖v₂ - v₁‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    set u := d⁻¹ • (v₂ - v₁); have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hne.symm)
    have hdim_orth : finrank ℝ (ℝ ∙ u)ᗮ = n - 1 := by
      have h1 := (ℝ ∙ u).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton (by intro h; simp [h] at hu), hdim] at h1; omega
    set T := thickening r ((· • u) '' Icc 0 d)
    rw [segment_image_eq_smul_Icc hne, preimage_add_neg_thickening, measure_preimage_add_right]
    set φ : ℝ → ℝ≥0∞ := fun s ↦ volume {y : (ℝ ∙ u)ᗮ | (y : V) + s • u ∈ T}
    set ψ : ℝ → ℝ≥0∞ := fun s ↦ volume {y : (ℝ ∙ u)ᗮ | (y : V) + s • u ∈ ball (0 : V) r}
    have hdisj1 : Disjoint (Icc (0 : ℝ) d) (Ioi d) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1.2 hx2
    have hdisj2 : Disjoint (Iio (0 : ℝ)) (Ici 0) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_le_of_gt hx1 hx2
    have hsplit_T : ∫⁻ s : ℝ, φ s =
        (∫⁻ s in Iio 0, φ s) + ((∫⁻ s in Icc 0 d, φ s) + (∫⁻ s in Ioi d, φ s)) := by
      rw [← lintegral_union measurableSet_Ioi hdisj1, Icc_union_Ioi_eq_Ici hd.le,
        ← lintegral_union measurableSet_Ici hdisj2, Iio_union_Ici, Measure.restrict_univ]
    have hneg : ∫⁻ s in Iio 0, φ s = ∫⁻ s in Iio 0, ψ s :=
      setLIntegral_congr_fun measurableSet_Iio fun s hs ↦
        congrArg volume (section_ray_thickening_neg hu hd hr hs)
    have hmid : ∫⁻ s in Icc 0 d, φ s =
        ENNReal.ofReal (d * euclideanUnitBallVolume (n - 1) * r ^ (n - 1)) := by
      rw [setLIntegral_congr_fun measurableSet_Icc fun s hs ↦
          congrArg volume (section_ray_thickening_mid hu hr hs),
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
        volume_ball_eq_ofReal_euclideanUnitBallVolume_mul_pow hdim_orth 0 hr,
        ← ENNReal.ofReal_mul (mul_nonneg (euclideanUnitBallVolume_pos _).le (pow_nonneg hr.le _))]
      ring_nf
    have hpos : ∫⁻ s in Ioi d, φ s = ∫⁻ s in Ici 0, ψ s := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦
          congrArg volume (section_ray_thickening_pos hu hd hr hs)]
      have hcomp := (measurePreserving_sub_right (volume : Measure ℝ) d)
        |>.setLIntegral_comp_preimage_emb (Homeomorph.subRight d).measurableEmbedding ψ (Ioi 0)
      rw [← (Set.ext fun s ↦ sub_pos : (fun s : ℝ ↦ s - d) ⁻¹' Ioi (0 : ℝ) = Ioi d), hcomp,
        restrict_Ioi_eq_restrict_Ici]
    have hcaps : (∫⁻ s in Iio 0, ψ s) + (∫⁻ s in Ici 0, ψ s) = volume (ball (0 : V) r) := by
      rw [← lintegral_union measurableSet_Ici hdisj2, Iio_union_Ici, Measure.restrict_univ,
        volume_eq_lintegral_volume_hyperplaneSection u hu
          isOpen_ball.measurableSet.nullMeasurableSet]
    rw [volume_eq_lintegral_volume_hyperplaneSection u hu
        isOpen_thickening.measurableSet.nullMeasurableSet,
      hsplit_T, hneg, hmid, hpos, add_left_comm, hcaps,
      volume_ball_eq_ofReal_euclideanUnitBallVolume_mul_pow hdim 0 hr, ← ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg hd.le (euclideanUnitBallVolume_pos _).le) (pow_nonneg hr.le _))
        (mul_nonneg (euclideanUnitBallVolume_pos _).le (pow_nonneg hr.le _))]

/-- **Exact tube volume around a Euclidean straight segment** (real-valued `.toReal` form). -/
theorem volume_toReal_thickening_segment_image_Icc {n : ℕ} (hdim : finrank ℝ V = n)
    (hn : 1 ≤ n) (v₁ v₂ : V) {r : ℝ} (hr : 0 < r) :
    (volume (thickening r ((fun t : ℝ ↦ (1 - t) • v₁ + t • v₂) '' Icc 0 1))).toReal =
      ‖v₂ - v₁‖ * euclideanUnitBallVolume (n - 1) * r ^ (n - 1) +
        euclideanUnitBallVolume n * r ^ n := by
  have h1 := mul_nonneg (mul_nonneg (norm_nonneg (v₂ - v₁))
    (euclideanUnitBallVolume_pos (n - 1)).le) (pow_nonneg hr.le (n - 1))
  rw [volume_thickening_segment_image_Icc hdim hn v₁ v₂ hr, ENNReal.toReal_ofReal
    (add_nonneg h1 (mul_nonneg (euclideanUnitBallVolume_pos n).le (pow_nonneg hr.le n)))]

/-- Exact straight-segment tube volume on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`). -/
theorem volume_toReal_thickening_segment_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    (v₁ v₂ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (volume (thickening r ((fun t : ℝ ↦ (1 - t) • v₁ + t • v₂) '' Icc 0 1))).toReal =
      ‖v₂ - v₁‖ * euclideanUnitBallVolume (n - 1) * r ^ (n - 1) +
        euclideanUnitBallVolume n * r ^ n :=
  volume_toReal_thickening_segment_image_Icc (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) hn
    v₁ v₂ hr

/-- **Connected-curve tube volume lower bound** (`ℝ≥0∞` form): any continuous curve `c : ℝ → V` on
`[0, 1]` from `v₁` to `v₂` has `r`-thickening volume at least that of the straight segment. -/
theorem volume_thickening_segment_le_of_continuousOn {v₁ v₂ : V} {c : ℝ → V}
    (hc : ContinuousOn c (Icc 0 1)) (hc0 : c 0 = v₁) (hc1 : c 1 = v₂) {r : ℝ} (hr : 0 < r) :
    volume (thickening r ((fun t : ℝ ↦ (1 - t) • v₁ + t • v₂) '' Icc 0 1)) ≤
      volume (thickening r (c '' Icc 0 1)) := by
  rcases eq_or_ne v₁ v₂ with rfl | hne
  · refine measure_mono (thickening_subset_of_subset r ?_)
    rintro x ⟨t, -, rfl⟩
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp only; rw [hc0, ← add_smul]; simp⟩
  · set d := ‖v₂ - v₁‖; have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    set u := d⁻¹ • (v₂ - v₁); have hu : ‖u‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hne.symm)
    set c₀ : ℝ → V := fun t ↦ c t - v₁
    rw [segment_image_eq_smul_Icc hne, show c '' Icc 0 1 = (· + v₁) '' (c₀ '' Icc 0 1) by
        ext x; simp [c₀, image_image], preimage_add_neg_thickening, preimage_add_neg_thickening,
      measure_preimage_add_right, measure_preimage_add_right,
      volume_eq_lintegral_volume_hyperplaneSection u hu
        isOpen_thickening.measurableSet.nullMeasurableSet,
      volume_eq_lintegral_volume_hyperplaneSection u hu
        isOpen_thickening.measurableSet.nullMeasurableSet]
    refine lintegral_mono fun s ↦ ?_
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · rw [section_ray_thickening_neg hu hd hr hs_neg]
      exact measure_mono fun y hy ↦ mem_thickening_iff.mpr
        ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [c₀, hc0]⟩, by simpa using hy⟩
    · rw [section_ray_thickening_mid hu hr ⟨le_rfl, hd.le⟩]
      exact measure_mono fun y hy ↦ mem_thickening_iff.mpr
        ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [c₀, hc0]⟩,
          by simpa [dist_zero_right, Submodule.norm_coe] using hy⟩
    · rcases le_or_gt s d with hsd | hsd
      · rw [section_ray_thickening_mid hu hr ⟨hs_pos.le, hsd⟩]
        have hg_cont : ContinuousOn (fun t : ℝ ↦ ⟪u, c₀ t⟫_ℝ) (Icc 0 1) :=
          continuousOn_const.inner (hc.sub continuousOn_const)
        have hg1 : ⟪u, c₀ 1⟫_ℝ = d := by
          rw [show c₀ 1 = d • u by simp [c₀, hc1, u, smul_smul, hd.ne'],
            real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        obtain ⟨t_s, ht_s, hts_eq⟩ : s ∈ (fun t : ℝ ↦ ⟪u, c₀ t⟫_ℝ) '' Icc 0 1 :=
          intermediate_value_Icc zero_le_one hg_cont (by simp [c₀, hc0, hg1, hs_pos.le, hsd])
        dsimp only at hts_eq; set w_s : (ℝ ∙ u)ᗮ := ((orthogonalLineEquiv u hu).symm (c₀ t_s)).1
        have hw_eq : (w_s : V) + s • u = c₀ t_s := by
          have h := (orthogonalLineEquiv u hu).apply_symm_apply (c₀ t_s)
          rwa [← Prod.eta (p := (orthogonalLineEquiv u hu).symm (c₀ t_s)),
            orthogonalLineEquiv_apply, orthogonalLineEquiv_symm_snd, hts_eq] at h
        rw [Measure.addHaar_ball_center volume (0 : (ℝ ∙ u)ᗮ) r,
          ← Measure.addHaar_ball_center volume w_s r]
        refine measure_mono fun y hy ↦ mem_thickening_iff.mpr ⟨c₀ t_s, ⟨t_s, ht_s, rfl⟩, ?_⟩
        rw [← hw_eq, dist_eq_norm, add_sub_add_right_eq_sub, ← Submodule.coe_sub,
          Submodule.norm_coe, ← dist_eq_norm]; exact mem_ball.mp hy
      · rw [section_ray_thickening_pos hu hd hr hsd]
        refine measure_mono fun y hy ↦ mem_thickening_iff.mpr ⟨d • u,
          ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [c₀, hc1, u, smul_smul, hd.ne']⟩, ?_⟩
        rw [dist_eq_norm, show (y : V) + s • u - d • u = (y : V) + (s - d) • u by
          rw [sub_smul]; abel]; exact mem_ball_zero_iff.mp hy

/-- **Connected-curve tube volume lower bound** (real-valued `.toReal` form). -/
theorem volume_toReal_thickening_segment_le_of_continuousOn {v₁ v₂ : V} {c : ℝ → V}
    (hc : ContinuousOn c (Icc 0 1)) (hc0 : c 0 = v₁) (hc1 : c 1 = v₂) {r : ℝ} (hr : 0 < r) :
    (volume (thickening r ((fun t : ℝ ↦ (1 - t) • v₁ + t • v₂) '' Icc 0 1))).toReal ≤
      (volume (thickening r (c '' Icc 0 1))).toReal := ENNReal.toReal_mono
    (isCompact_Icc.image_of_continuousOn hc).isBounded.thickening.measure_lt_top.ne
    (volume_thickening_segment_le_of_continuousOn hc hc0 hc1 hr)
end SegmentTubeSlicing

/-! ### 3. Thin-Tube Volume Upper Bounds for Lipschitz and `C^2` Curves -/

section ThinTubeHelpers
private theorem lipschitzOnWith_of_contDiffOn_norm_derivWithin_le
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞} (hk : 1 ≤ k)
    {K : ℝ} (hK : 0 ≤ K) {α : ℝ → V} (hα : ContDiffOn ℝ k α (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin α (Icc 0 1) t‖ ≤ K) :
    LipschitzOnWith ⟨K, hK⟩ α (Icc 0 1) :=
  (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_derivWithin_le
    (hα.differentiableOn (zero_lt_one.trans_le hk).ne') fun t ht ↦ hderiv t ht
end ThinTubeHelpers
section ThinTubeAsymptotics
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
private theorem volume_toReal_biUnion_thickening_polygonal_le {n : ℕ}
    (hdim : finrank ℝ V = n) (hn : 1 ≤ n) (p : ℕ → V) {r : ℝ} (hr : 0 < r) : ∀ {m : ℕ}, 1 ≤ m →
      (volume (⋃ k ∈ Finset.range m,
        thickening r ((fun t : ℝ ↦ (1 - t) • p k + t • p (k + 1)) '' Icc 0 1))).toReal ≤
        (∑ k ∈ Finset.range m, ‖p (k + 1) - p k‖) *
          euclideanUnitBallVolume (n - 1) * r ^ (n - 1) + euclideanUnitBallVolume n * r ^ n := by
  set A := fun k : ℕ ↦
    thickening r ((fun t : ℝ ↦ (1 - t) • p k + t • p (k + 1)) '' Icc (0 : ℝ) 1)
  have hA_bdd : ∀ k, Bornology.IsBounded (A k) := fun k ↦
    (isCompact_Icc.image (by fun_prop)).isBounded.thickening
  intro m hm; induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.mem_singleton, iUnion_iUnion_eq_left, Finset.sum_singleton]
    exact (volume_toReal_thickening_segment_image_Icc hdim hn (p 0) (p 1) hr).le
  | succ m hm ih =>
    set U := ⋃ k ∈ Finset.range m, A k
    have hU_bdd : Bornology.IsBounded U :=
      (Bornology.isBounded_biUnion (Finset.finite_toSet (Finset.range m))).mpr fun k _ ↦ hA_bdd k
    have hinc_exc : (volume (U ∪ A m)).toReal + (volume (U ∩ A m)).toReal =
        (volume U).toReal + (volume (A m)).toReal := by
      rw [← ENNReal.toReal_add (hU_bdd.union (hA_bdd m)).measure_lt_top.ne
          (hU_bdd.subset inter_subset_left).measure_lt_top.ne,
        measure_union_add_inter U isOpen_thickening.measurableSet,
        ENNReal.toReal_add hU_bdd.measure_lt_top.ne (hA_bdd m).measure_lt_top.ne]
    have hball_sub : ball (p m) r ⊆ U ∩ A m := fun z hz ↦
      ⟨mem_biUnion (Finset.mem_range.mpr (Nat.sub_lt hm zero_lt_one)) (mem_thickening_iff.mpr
        ⟨p m, ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [Nat.sub_add_cancel hm]; simp⟩, mem_ball.mp hz⟩),
        mem_thickening_iff.mpr ⟨p m, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, mem_ball.mp hz⟩⟩
    have hball_le : euclideanUnitBallVolume n * r ^ n ≤ (volume (U ∩ A m)).toReal := by
      rw [← volume_toReal_ball_eq_euclideanUnitBallVolume_mul_pow hdim (p m) hr]
      exact ENNReal.toReal_mono (hU_bdd.subset inter_subset_left).measure_lt_top.ne
        (measure_mono hball_sub)
    have hAm_eq := volume_toReal_thickening_segment_image_Icc hdim hn (p m) (p (m + 1)) hr
    rw [show (⋃ k ∈ Finset.range (m + 1), A k) = U ∪ A m by ext z; simp [U, Finset.range_add_one,
      or_comm], Finset.sum_range_succ]; linarith

/-- **Exact non-asymptotic tube volume upper bound for Lipschitz curves**: for `1 ≤ n`,
`LipschitzOnWith K α (Icc 0 1)`, and `ρ > 0`, `(volume (thickening ρ (α '' Icc 0 1))).toReal ≤ K *
ω_{n-1} * ρ^(n-1) + ω_n * ρ^n`. -/
theorem volume_toReal_thickening_image_Icc_le_of_lipschitzOnWith {n : ℕ}
    (hdim : finrank ℝ V = n) (hn : 1 ≤ n) {K : ℝ≥0} {α : ℝ → V}
    (hα : LipschitzOnWith K α (Icc 0 1)) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (thickening ρ (α '' Icc 0 1))).toReal ≤
      (K : ℝ) * euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1) +
        euclideanUnitBallVolume n * ρ ^ n := by
  have hstep : ∀ m : ℕ, 1 ≤ m → (volume (thickening ρ (α '' Icc 0 1))).toReal ≤
      (K : ℝ) * euclideanUnitBallVolume (n - 1) * (ρ + (K : ℝ) / m) ^ (n - 1) +
        euclideanUnitBallVolume n * (ρ + (K : ℝ) / m) ^ n := by
    intro m hm; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; set r_m := ρ + (K : ℝ) / m
    have hrm_pos : 0 < r_m := add_pos_of_pos_of_nonneg hρ (div_nonneg K.coe_nonneg hm_pos.le)
    set p : ℕ → V := fun k ↦ α ((k : ℝ) / m)
    set U_m := ⋃ k ∈ Finset.range m,
      thickening r_m ((fun t : ℝ ↦ (1 - t) • p k + t • p (k + 1)) '' Icc 0 1)
    have hsub : thickening ρ (α '' Icc 0 1) ⊆ U_m := by
      intro z hz; obtain ⟨_, ⟨t, ht, rfl⟩, hzt⟩ := mem_thickening_iff.mp hz
      rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · set k := ⌊t * m⌋₊
        have hk_lt : k < m := (Nat.floor_lt (mul_nonneg ht.1 hm_pos.le)).mpr
          (by simpa using mul_lt_mul_of_pos_right ht1 hm_pos)
        have hk_le : (k : ℝ) / m ≤ t :=
          (div_le_iff₀ hm_pos).mpr (Nat.floor_le (mul_nonneg ht.1 hm_pos.le))
        have htk : |t - (k : ℝ) / m| ≤ 1 / m := by
          rw [abs_of_nonneg (sub_nonneg.mpr hk_le), sub_le_iff_le_add', ← add_div]
          exact (le_div_iff₀ hm_pos).mpr (Nat.lt_floor_add_one (t * m)).le
        have hkm_mem : (k : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk_lt.le)⟩
        have hz_pk : dist z (p k) < r_m := (dist_triangle z (α t) (p k)).trans_lt <|
          add_lt_add_of_lt_of_le hzt <| (hα.dist_le_mul t ht _ hkm_mem).trans
            (by rw [Real.dist_eq, ← mul_one_div (K : ℝ)]; exact mul_le_mul_of_nonneg_left htk K.2)
        exact mem_biUnion (Finset.mem_range.mpr hk_lt)
          (mem_thickening_iff.mpr ⟨p k, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, hz_pk⟩)
      · refine mem_biUnion (Finset.mem_range.mpr (Nat.sub_lt hm zero_lt_one)) ?_
        refine mem_thickening_iff.mpr ⟨p m, ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
        · rw [Nat.sub_add_cancel hm]; simp
        · simp only [p, div_self hm_pos.ne']
          exact hzt.trans_le (le_add_of_nonneg_right (div_nonneg K.2 hm_pos.le))
    have hUm_bdd : Bornology.IsBounded U_m :=
      (Bornology.isBounded_biUnion (Finset.finite_toSet (Finset.range m))).mpr fun k _ ↦
        (isCompact_Icc.image (by fun_prop)).isBounded.thickening
    have hsum_le : ∑ k ∈ Finset.range m, ‖p (k + 1) - p k‖ ≤ K := by
      calc ∑ k ∈ Finset.range m, ‖p (k + 1) - p k‖
          ≤ ∑ _k ∈ Finset.range m, (K : ℝ) * (1 / m) := Finset.sum_le_sum fun k hk ↦ by
            have hk' : k < m := Finset.mem_range.mp hk; rw [← dist_eq_norm]
            refine (hα.dist_le_mul _ ⟨by positivity, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk')⟩
              _ ⟨by positivity, (div_le_one hm_pos).mpr (Nat.cast_le.mpr hk'.le)⟩).trans_eq ?_
            rw [Real.dist_eq]; push_cast
            rw [add_div, add_sub_cancel_left, abs_of_pos (one_div_pos.mpr hm_pos)]
        _ = K := by simp; field_simp
    refine (ENNReal.toReal_mono hUm_bdd.measure_lt_top.ne (measure_mono hsub)).trans
      ((volume_toReal_biUnion_thickening_polygonal_le hdim hn p hrm_pos hm).trans ?_)
    have := (euclideanUnitBallVolume_pos (n - 1)).le; gcongr
  have htend_rm : Tendsto (fun m : ℕ ↦ ρ + (K : ℝ) / m) atTop (𝓝 ρ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := ρ)).add
      ((tendsto_const_nhds (x := (K : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  exact ge_of_tendsto (((htend_rm.pow (n - 1)).const_mul _).add ((htend_rm.pow n).const_mul _))
    ((eventually_ge_atTop 1).mono hstep)

/-- **Thin-tube volume asymptotic upper bound for Lipschitz curves** (`𝓝[>] 0` filter form). -/
theorem eventually_volume_toReal_thickening_le_of_lipschitzOnWith {n : ℕ}
    (hdim : finrank ℝ V = n) (hn : 1 ≤ n) {K : ℝ≥0} {α : ℝ → V}
    (hα : LipschitzOnWith K α (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (volume (thickening ρ (α '' Icc 0 1))).toReal ≤
      ((K : ℝ) + ε) * euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1) := by
  have hωn : 0 < euclideanUnitBallVolume n := euclideanUnitBallVolume_pos n
  have hωn1 : 0 < euclideanUnitBallVolume (n - 1) := euclideanUnitBallVolume_pos (n - 1)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos hε hωn1) hωn)] with ρ ⟨hρ0, hρδ⟩
  have hle := volume_toReal_thickening_image_Icc_le_of_lipschitzOnWith hdim hn hα hρ0
  have hpow : ρ ^ n = ρ * ρ ^ (n - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  have hmul : euclideanUnitBallVolume n * ρ ≤ ε * euclideanUnitBallVolume (n - 1) := by
    linarith [(lt_div_iff₀ hωn).mp hρδ]
  rw [hpow] at hle; nlinarith [pow_pos hρ0 (n - 1)]

/-- **Thin-tube `limsup` bound for Lipschitz curves**, bundled with `IsBoundedUnder` and
`IsCoboundedUnder` witnesses on `𝓝[>] (0 : ℝ)`. -/
theorem limsup_volume_toReal_thickening_div_le_of_lipschitzOnWith {n : ℕ}
    (hdim : finrank ℝ V = n) (hn : 1 ≤ n) {K : ℝ≥0} {α : ℝ → V}
    (hα : LipschitzOnWith K α (Icc 0 1)) : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun ρ : ℝ ↦
      (volume (thickening ρ (α '' Icc 0 1))).toReal /
        (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))) ∧
    IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun ρ : ℝ ↦
      (volume (thickening ρ (α '' Icc 0 1))).toReal /
        (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))) ∧
    limsup (fun ρ : ℝ ↦ (volume (thickening ρ (α '' Icc 0 1))).toReal /
      (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))) (𝓝[>] (0 : ℝ)) ≤ K := by
  set F : ℝ → ℝ := fun ρ ↦ (volume (thickening ρ (α '' Icc 0 1))).toReal /
    (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))
  have hωn1 : 0 < euclideanUnitBallVolume (n - 1) := euclideanUnitBallVolume_pos (n - 1)
  have hev_le : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), F ρ ≤ (K : ℝ) + ε := fun hε ↦ by
    filter_upwards [self_mem_nhdsWithin,
      eventually_volume_toReal_thickening_le_of_lipschitzOnWith hdim hn hα hε] with ρ hρ0 hle
    exact (div_le_iff₀ (mul_pos hωn1 (pow_pos hρ0 _))).mpr (by linarith)
  have hpos_ev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 ≤ F ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    exact div_nonneg ENNReal.toReal_nonneg (mul_pos hωn1 (pow_pos hρ _)).le
  have hcobdd : IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) F :=
    IsCoboundedUnder.of_frequently_ge hpos_ev.frequently
  exact ⟨⟨(K : ℝ) + 1, eventually_map.mpr (hev_le one_pos)⟩, hcobdd,
    le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hcobdd (hev_le hε)⟩

/-- **Thin-tube volume asymptotic upper bound for `C^k` (`k ≥ 1`, e.g. `C^2`) curves** of speed
bounded by `K` on `[0, 1]`. -/
theorem eventually_volume_toReal_thickening_le_of_contDiffOn {n : ℕ} (hdim : finrank ℝ V = n)
    (hn : 1 ≤ n) {k : WithTop ℕ∞} (hk : 1 ≤ k) {K : ℝ} (hK : 0 ≤ K) {α : ℝ → V}
    (hα : ContDiffOn ℝ k α (Icc 0 1))
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin α (Icc 0 1) t‖ ≤ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (volume (thickening ρ (α '' Icc 0 1))).toReal ≤
      (K + ε) * euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1) :=
  eventually_volume_toReal_thickening_le_of_lipschitzOnWith hdim hn
    (lipschitzOnWith_of_contDiffOn_norm_derivWithin_le hk hK hα hderiv) hε

/-- **Thin-tube `limsup` bound for `C^2` constant-speed curves** (`‖derivWithin α _ t‖ = Λ`). -/
theorem limsup_volume_toReal_thickening_div_le_of_contDiffOn_const_speed {n : ℕ}
    (hdim : finrank ℝ V = n) (hn : 1 ≤ n) {Λ : ℝ} {α : ℝ → V} (hα : ContDiffOn ℝ 2 α (Icc 0 1))
    (hspeed : ∀ t ∈ Icc (0 : ℝ) 1, ‖derivWithin α (Icc 0 1) t‖ = Λ) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ρ : ℝ ↦ (volume (thickening ρ (α '' Icc 0 1))).toReal /
        (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))) ∧
    IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun ρ : ℝ ↦ (volume (thickening ρ (α '' Icc 0 1))).toReal /
        (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))) ∧
    limsup (fun ρ : ℝ ↦ (volume (thickening ρ (α '' Icc 0 1))).toReal /
      (euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1))) (𝓝[>] (0 : ℝ)) ≤ Λ :=
  limsup_volume_toReal_thickening_div_le_of_lipschitzOnWith hdim hn
    (lipschitzOnWith_of_contDiffOn_norm_derivWithin_le (by norm_num)
      (hspeed 0 ⟨le_rfl, zero_le_one⟩ ▸ norm_nonneg _) hα fun t ht ↦ (hspeed t ht).le)
end ThinTubeAsymptotics

/-! ### 4. Inverse Lipschitz Bound for Volume-Non-Shrinking Lipschitz Homeomorphisms -/

end _root_.MeasureTheory

open Bundle Filter Function Manifold MeasureTheory Metric Module Set _root_.TauCeti
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

section EuclideanTubeRatioLimit
private theorem subsingleton_of_finrank_zero_of_connected {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T1Space M] [ChartedSpace H M]
    [ConnectedSpace M] (hdim : finrank ℝ E = 0) : Subsingleton M := by
  have : Subsingleton E := finrank_zero_iff.mp hdim
  have : Subsingleton H := I.injective.subsingleton; obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  have hsrc : (chartAt H x₀).source = {x₀} := Set.ext fun x ↦
    ⟨fun hx ↦ (chartAt H x₀).injOn hx (mem_chart_source H x₀) (Subsingleton.elim _ _),
      by rintro ⟨⟩; exact mem_chart_source H x₀⟩
  have hclopen : IsClopen ({x₀} : Set M) := ⟨isClosed_singleton, hsrc ▸ (chartAt H x₀).open_source⟩
  have huniv : ({x₀} : Set M) = univ := hclopen.eq_univ ⟨x₀, mem_singleton x₀⟩
  exact ⟨fun a b ↦ (mem_singleton_iff.mp (huniv ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (huniv ▸ mem_univ b)).symm⟩

private theorem norm_sub_le_of_thickening_volume_ineq {n : ℕ} (hn : 1 ≤ n)
    {c_E α_E : ℝ → EuclideanSpace ℝ (Fin n)} (hc_E : ContinuousOn c_E (Icc 0 1)) {K_α : ℝ≥0}
    (hα_lip : LipschitzOnWith K_α α_E (Icc 0 1)) {c L r_max : ℝ} (hc : 1 < c) (hL : 0 < L)
    (hr_max : 0 < r_max) (hineq : ∀ r ∈ Ioo (0 : ℝ) r_max,
      ENNReal.ofReal c⁻¹ * volume (thickening r (c_E '' Icc 0 1)) ≤
        ENNReal.ofReal c * volume (thickening (c ^ 2 * L * r) (α_E '' Icc 0 1))) :
    ‖c_E 1 - c_E 0‖ ≤ c ^ 2 * ((K_α : ℝ) * (c ^ 2 * L) ^ (n - 1)) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hωn1 : 0 < _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) :=
    _root_.MeasureTheory.euclideanUnitBallVolume_pos (n - 1)
  have hr_step : ∀ r ∈ Ioo (0 : ℝ) r_max,
      c⁻¹ * (‖c_E 1 - c_E 0‖ * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1)) ≤
        c * ((K_α : ℝ) * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) *
            (c ^ 2 * L) ^ (n - 1) +
          _root_.MeasureTheory.euclideanUnitBallVolume n * (c ^ 2 * L) ^ n * r) := by
    intro r ⟨hr_pos, hr_lt⟩; set ρ := c ^ 2 * L * r; have hρ_pos : 0 < ρ := by positivity
    set W_x := thickening r (c_E '' Icc 0 1); set T_y := thickening ρ (α_E '' Icc 0 1)
    have hTy_fin : volume T_y ≠ ⊤ := (isCompact_Icc.image_of_continuousOn
      hα_lip.continuousOn).isBounded.thickening.measure_lt_top.ne
    have hchain_real : c⁻¹ * (volume W_x).toReal ≤ c * (volume T_y).toReal := by
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hc0.le),
        ENNReal.toReal_ofReal hc0.le] using ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTy_fin) (hineq r ⟨hr_pos, hr_lt⟩)
    have hWx_seg :
        ‖c_E 1 - c_E 0‖ * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) * r ^ (n - 1) ≤
          (volume W_x).toReal := by
      linarith [_root_.MeasureTheory.volume_toReal_thickening_segment_euclideanSpace
          hn (c_E 0) (c_E 1) hr_pos,
        _root_.MeasureTheory.volume_toReal_thickening_segment_le_of_continuousOn
          hc_E rfl rfl hr_pos,
        mul_nonneg (_root_.MeasureTheory.euclideanUnitBallVolume_pos n).le
          (pow_nonneg hr_pos.le n)]
    have hcomb :
        c⁻¹ * (‖c_E 1 - c_E 0‖ * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) *
            r ^ (n - 1)) ≤
        c * ((K_α : ℝ) * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) * ρ ^ (n - 1) +
          _root_.MeasureTheory.euclideanUnitBallVolume n * ρ ^ n) :=
      (mul_le_mul_of_nonneg_left hWx_seg (by positivity)).trans (hchain_real.trans
        (mul_le_mul_of_nonneg_left
          (_root_.MeasureTheory.volume_toReal_thickening_image_Icc_le_of_lipschitzOnWith
            (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)) hn hα_lip hρ_pos) hc0.le))
    have hρ_pown : ρ ^ n = (c ^ 2 * L) ^ n * r * r ^ (n - 1) := by
      rw [mul_pow (c ^ 2 * L) r n, show r ^ n = r * r ^ (n - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']]; ring
    rw [mul_pow (c ^ 2 * L) r (n - 1), hρ_pown] at hcomb
    exact le_of_mul_le_mul_right (by linarith : _ ≤ _ * r ^ (n - 1)) (pow_pos hr_pos (n - 1))
  have htend_r : Tendsto (fun r : ℝ ↦
      c * ((K_α : ℝ) * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) *
          (c ^ 2 * L) ^ (n - 1) +
        _root_.MeasureTheory.euclideanUnitBallVolume n * (c ^ 2 * L) ^ n * r)) (𝓝[>] 0)
      (𝓝 (c * ((K_α : ℝ) * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) *
        (c ^ 2 * L) ^ (n - 1)))) := by
    have h := (((tendsto_id (x := 𝓝 (0 : ℝ))).const_mul
      (_root_.MeasureTheory.euclideanUnitBallVolume n * (c ^ 2 * L) ^ n)).const_add
      ((K_α : ℝ) * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1) *
        (c ^ 2 * L) ^ (n - 1))).const_mul c
    simpa only [id_eq, mul_zero, add_zero] using h.mono_left nhdsWithin_le_nhds
  have hmul := mul_le_mul_of_nonneg_left
    (ge_of_tendsto htend_r (Eventually.mono (Ioo_mem_nhdsGT hr_max) hr_step)) hc0.le
  rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul, ← mul_assoc, ← sq] at hmul
  exact le_of_mul_le_mul_right
    (by linarith : _ ≤ _ * _root_.MeasureTheory.euclideanUnitBallVolume (n - 1)) hωn1
end EuclideanTubeRatioLimit

section ManifoldNormalHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
include I in
private theorem dist_le_mul_of_locally_lipschitz {X : Type*} [MetricSpace X] {g : M → X}
    (hg : Continuous g) {K : ℝ} (hloc : ∀ y : M, ∃ r > 0, ∀ y₁ ∈ ball y r, ∀ y₂ ∈ ball y r,
      dist (g y₁) (g y₂) ≤ K * dist y₁ y₂) (p q : M) : dist (g p) (g q) ≤ K * dist p q := by
  have hexp_univ : expDomain I M p = univ := expDomain_eq_univ_of_compactSpace (I := I) p
  obtain ⟨v, hvq, hvn⟩ := exists_riemannianExp_eq_and_norm_eq_dist hexp_univ q
  have hJ_univ : geodesicInterval I M p v = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  set σ : ℝ → M := maximalGeodesic I M p v
  have hσ_exp : ∀ t : ℝ, σ t = riemannianExp I M p (t • v) :=
    fun t ↦ (riemannianExp_smul p v t).symm
  have hσ_cont : Continuous σ :=
    continuousOn_univ.mp (hJ_univ ▸ lipschitzOnWith_maximalGeodesic.continuousOn)
  have hσ_dist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ s) (σ t) = |s - t| * dist p q := fun s hs t ht ↦ by
    rw [hσ_exp s, hσ_exp t, dist_riemannianExp_smul_riemannianExp_smul (hvq ▸ hvn).le hs ht, hvn]
  set S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | dist (g (σ 0)) (g (σ t)) ≤ K * (t * dist p q)}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_le
    (continuous_const.dist (hg.comp hσ_cont))
    (continuous_const.mul (continuous_id.mul continuous_const)))
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hsSup_mem : sSup S ∈ S := hS_closed.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hS_bdd
  have hsSup_eq : sSup S = 1 := hsSup_mem.1.2.eq_or_lt.resolve_right fun hlt ↦ by
    obtain ⟨r, hr, hlip_r⟩ := hloc (σ (sSup S))
    obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp
      ((hσ_cont.tendsto (sSup S)).eventually (ball_mem_nhds _ hr))
    set t₁ := min 1 (sSup S + ε / 2); have ht₁_gt : sSup S < t₁ := lt_min hlt (by linarith)
    have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) 1 := ⟨hsSup_mem.1.1.trans ht₁_gt.le, min_le_left _ _⟩
    have hstep := hlip_r (σ (sSup S)) (mem_ball_self hr) (σ t₁) <| hε_ball <| by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]; linarith [min_le_right 1 (sSup S + ε / 2)]
    rw [hσ_dist (sSup S) hsSup_mem.1 t₁ ht₁_Icc, abs_of_nonpos (sub_nonpos.mpr ht₁_gt.le),
      neg_sub] at hstep
    exact (le_csSup hS_bdd ⟨ht₁_Icc, by
      linarith [dist_triangle (g (σ 0)) (g (σ (sSup S))) (g (σ t₁)), hsSup_mem.2,
        show K * (sSup S * dist p q) + K * ((t₁ - sSup S) * dist p q) = K * (t₁ * dist p q)
          by ring]⟩).not_gt ht₁_gt
  have hgoal := (hsSup_eq ▸ hsSup_mem).2
  rwa [show σ 0 = p from maximalGeodesic_zero p v, hσ_exp 1, one_smul, hvq, one_mul] at hgoal
variable [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
private theorem exists_normalChart_bounds {n : ℕ} (hdim : finrank ℝ E = n) (p : M) {c : ℝ}
    (hc : 1 < c) : ∃ r₀ > 0, ∃ ψ : EuclideanSpace ℝ (Fin n) → M, ∃ φ : M → EuclideanSpace ℝ (Fin n),
      (∀ q ∈ ball p r₀, ψ (φ q) = q ∧ ‖φ q‖ = dist p q) ∧ ContinuousOn φ (ball p r₀) ∧
      (∀ u ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀,
        ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₀, dist (ψ u) (ψ v) ≤ c * dist u v) ∧
      (∀ q₁ ∈ ball p r₀, ∀ q₂ ∈ ball p r₀, dist (φ q₁) (φ q₂) ≤ c * dist q₁ q₂) ∧
      (∀ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W → W ⊆ ball 0 r₀ → IsOpen (ψ '' W) ∧
        ENNReal.ofReal c⁻¹ * volume W ≤ riemannianVolume I M (ψ '' W) ∧
        riemannianVolume I M (ψ '' W) ≤ ENNReal.ofReal c * volume W) := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  obtain ⟨R, hR, hnR, hexp, hlog⟩ := exists_isNormalDomain_ball_norm_mfderiv_bounds (I := I) p hc
  have hdim_tp : finrank ℝ (TangentSpace I p) = n := (finrank_tangentSpace (I := I) p).trans hdim
  let A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] TangentSpace I p :=
    ((stdOrthonormalBasis ℝ (TangentSpace I p)).reindex (finCongr hdim_tp)).repr.symm
  let logp := riemannianLog I M p (ball 0 R); let bE := EuclideanSpace.basisFun (Fin n) ℝ
  have hball_R : riemannianExp I M p '' ball 0 R = ball p R := by
    rw [hnR.image_riemannianExp_ball Subset.rfl]
    ext q; rw [mem_eball, mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hR]
  have hmapR : MapsTo A.toContinuousLinearEquiv (ball 0 R) (ball 0 R) := fun z hz ↦ by
    rw [mem_ball_zero_iff]; change ‖A z‖ < R; rw [A.norm_map]; exact mem_ball_zero_iff.mp hz
  obtain ⟨Ψ, hΨ_src, hΨ_coe⟩ :=
    hnR.exists_partialDiffeomorph_riemannianExp_comp A.toContinuousLinearEquiv isOpen_ball hmapR
  have hJ_cont : ContinuousOn (riemannianJacobian (I := I) bE.toBasis
      (riemannianExp I M p ∘ A)) (ball 0 R) := by
    have hcJ := continuousOn_riemannianJacobian (I := I) bE.toBasis
      (Ψ.contMDiffOn_toFun.of_le (by simp)) Ψ.open_source
    rwa [hΨ_src, hΨ_coe,
      show (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) → TangentSpace I p) = ⇑A from rfl]
      at hcJ
  have hJ0 : riemannianJacobian (I := I) bE.toBasis (riemannianExp I M p ∘ A) 0 = 1 := by
    have hmd0 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
        (A.toContinuousLinearEquiv 0) :=
      (contMDiffAt_riemannianExp (by simp)).mdifferentiableAt (by simp)
    change riemannianJacobian (I := I) bE.toBasis
      (riemannianExp I M p ∘ A.toContinuousLinearEquiv) 0 = 1
    rw [riemannianJacobian_comp_continuousLinearEquiv A.toContinuousLinearEquiv bE.toBasis hmd0,
      map_zero, riemannianJacobian_eq_sqrt_det_gram]
    have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0
        ((bE.toBasis.map A.toContinuousLinearEquiv.toLinearEquiv) i)) = 1 := Matrix.ext fun i j ↦ by
      simp only [mfderiv_riemannianExp_apply_zero]
      rw [riemannianExp_zero]
      simpa [Matrix.one_apply, A.inner_map_map] using orthonormal_iff_ite.mp bE.orthonormal i j
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ √M.det) hgram).trans (by simp)
  obtain ⟨δJ, hδJ, hδJ_mem⟩ := Metric.eventually_nhds_iff_ball.mp <|
    (hJ_cont.continuousAt (ball_mem_nhds 0 hR)).eventually <| hJ0.symm ▸
      Ioo_mem_nhds (inv_lt_one_of_one_lt₀ hc) hc
  let r₀ := min (R / 4) δJ; have hr₀ : 0 < r₀ := lt_min (by positivity) hδJ
  have hr₀_R4 : r₀ ≤ R / 4 := min_le_left _ _
  have hsubR : ball (0 : TangentSpace I p) r₀ ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hnr₀ : IsNormalDomain I M p (ball 0 r₀) := hnR.ball hsubR hr₀
  refine ⟨r₀, hr₀, riemannianExp I M p ∘ A, A.symm ∘ logp, fun q hq ↦ ?_,
    A.symm.continuous.comp_continuousOn
      (hnR.continuousOn_riemannianLog.mono (hball_R ▸ ball_subset_ball (by linarith))),
    fun u hu v hv ↦ ?_, fun q₁ hq₁ q₂ hq₂ ↦ ?_, fun W hW hWsub ↦ ?_⟩
  · have hqR : q ∈ riemannianExp I M p '' ball 0 R := hball_R ▸ ball_subset_ball (by linarith) hq
    have hed := hnR.edist_eq_enorm_riemannianLog_of_mem_ball Subset.rfl hqR
    rw [edist_dist, ← ofReal_norm, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (norm_nonneg _)] at hed
    simp only [comp_apply, A.apply_symm_apply, A.symm.norm_map]
    exact ⟨riemannianExp_riemannianLog hqR, hed.symm⟩
  · have haR : A u ∈ ball (0 : TangentSpace I p) R :=
      hsubR (by simpa [mem_ball_zero_iff, A.norm_map] using mem_ball_zero_iff.mp hu)
    have hbR : A v ∈ ball (0 : TangentSpace I p) R :=
      hsubR (by simpa [mem_ball_zero_iff, A.norm_map] using mem_ball_zero_iff.mp hv)
    have hseg := (convex_ball (0 : TangentSpace I p) R).segment_subset haR hbR
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top <|
      IsRiemannianManifold.edist_le_of_norm_mfderiv_le (I := I) (f := riemannianExp I M p)
        (fun z hz ↦ (contMDiffAt_riemannianExp (hnR.subset_expDomain (hseg hz))).of_le (by simp))
        (fun z hz ↦ (hexp z (hseg hz) (A v - A u)).2)
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (mul_nonneg hc0.le (norm_nonneg _)), ← map_sub, A.norm_map,
      norm_sub_rev, ← dist_eq_norm] at hreal; exact hreal
  · obtain ⟨γ, hγ_geo, hγ0, hγ1, hlen, hsub_len⟩ :=
      exists_isGeodesicCurveOn_Icc_pathELength_eq_edist
        (expDomain_eq_univ_of_compactSpace (I := I) q₁) q₂
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) := hγ_geo.contMDiffOn.of_le (by norm_num)
    have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ riemannianExp I M p '' ball 0 R := fun s hs ↦ by
      rw [hball_R, mem_ball']
      have hed : edist (γ 0) (γ s) ≤ edist q₁ q₂ :=
        (hsub_len 0 ⟨le_rfl, zero_le_one⟩ s hs hs.1).symm.trans_le
          ((pathELength_mono le_rfl hs.2).trans_eq hlen)
      rw [hγ0, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hed
      linarith [dist_triangle p q₁ (γ s), dist_triangle q₁ p q₂, dist_comm q₁ p,
        mem_ball'.mp hq₁, mem_ball'.mp hq₂]
    let Cnn : ℝ≥0 := ⟨c, hc0.le⟩
    have hdisp := enorm_sub_le_mul_pathELength (I := I) (f := logp)
      zero_le_one (hγ_c1.mdifferentiableOn one_ne_zero)
      ((hnR.contMDiffOn_riemannianLog.of_le (by simp)).comp hγ_c1 hγ_mem)
      (fun s hs ↦ hnR.mdifferentiableAt_riemannianLog (hγ_mem s hs)) (C := Cnn) (fun s hs ↦ by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
          show (Cnn : ℝ) = c from rfl, ← ENNReal.ofReal_mul hc0.le]
        exact ENNReal.ofReal_le_ofReal (hlog (γ s) (hγ_mem s hs) _).2)
    rw [hγ0, hγ1, hlen, edist_dist, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      show (Cnn : ℝ) = c from rfl, ← ENNReal.ofReal_mul hc0.le,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0.le dist_nonneg)] at hdisp
    simpa only [comp_apply, dist_eq_norm, ← map_sub, A.symm.norm_map, norm_sub_rev] using hdisp
  · have hmapA : MapsTo A.toContinuousLinearEquiv W (ball 0 r₀) := fun z hz ↦ by
      rw [mem_ball_zero_iff]; change ‖A z‖ < r₀
      rw [A.norm_map]; exact mem_ball_zero_iff.mp (hWsub hz)
    obtain ⟨Φ, hΦ_src, hΦ_coe⟩ :=
      hnr₀.exists_partialDiffeomorph_riemannianExp_comp A.toContinuousLinearEquiv hW hmapA
    let Φ₁ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (EuclideanSpace ℝ (Fin n)) M 1 :=
      { Φ with contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le (by simp)
               contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le (by simp) }
    have hΦ_tgt : Φ.target = (riemannianExp I M p ∘ A) '' W := by
      rw [← Φ.toPartialEquiv.image_source_eq_target, hΦ_src,
        show (Φ.toPartialEquiv : EuclideanSpace ℝ (Fin n) → M) = ⇑Φ from rfl, hΦ_coe]; rfl
    have hcov := Φ₁.setLIntegral_riemannianVolume_eq one_ne_zero bE.toBasis
      (fun _ ↦ (1 : ℝ≥0∞))
    simp only [lintegral_one, mul_one, Measure.restrict_apply_univ, Φ₁] at hcov
    rw [hΦ_tgt, hΦ_src, hΦ_coe, bE.addHaar_eq_volume,
      show (A.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin n) → TangentSpace I p) = ⇑A from rfl]
      at hcov
    have hjac : ∀ z ∈ W, c⁻¹ < riemannianJacobian (I := I) bE.toBasis (riemannianExp I M p ∘ A) z ∧
        riemannianJacobian (I := I) bE.toBasis (riemannianExp I M p ∘ A) z < c :=
      fun z hz ↦ hδJ_mem z (ball_subset_ball (min_le_right _ _) (hWsub hz))
    refine ⟨hΦ_tgt ▸ Φ.open_target, ?_, ?_⟩
    · rw [hcov, ← setLIntegral_const (μ := volume) W (ENNReal.ofReal c⁻¹)]
      exact setLIntegral_mono' hW.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal (hjac z hz).1.le
    · rw [hcov, ← setLIntegral_const (μ := volume) W (ENNReal.ofReal c)]
      exact setLIntegral_mono' hW.measurableSet fun z hz ↦ ENNReal.ofReal_le_ofReal (hjac z hz).2.le
end ManifoldNormalHelpers
section InverseLipschitz
variable {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I : ModelWithCorners ℝ E_M H_M} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H_M M] [IsManifold I ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E_M (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E_M (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {J : ModelWithCorners ℝ E_N H_N} [J.Boundaryless]
  {N : Type*} [MetricSpace N] [ChartedSpace H_N N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E_N (fun y : N ↦ TangentSpace J y)]
  [IsContinuousRiemannianBundle E_N (fun y : N ↦ TangentSpace J y)] [IsRiemannianManifold J N]
private theorem exists_ball_dist_symm_le_of_riemannianVolume_le {n : ℕ} (hn : 1 ≤ n)
    (hdimM : finrank ℝ E_M = n) (hdimN : finrank ℝ E_N = n)
    {L : ℝ≥0} (hL : 1 ≤ L) (f : M ≃ₜ N) (hf : LipschitzWith L f) (hvol : ∀ U : Set M, IsOpen U →
      riemannianVolume I M U ≤ riemannianVolume J N (f '' U)) {c : ℝ} (hc : 1 < c) (y : N) :
    ∃ r₂ > 0, ∀ y₁ ∈ ball y r₂, ∀ y₂ ∈ ball y r₂,
      dist (f.symm y₁) (f.symm y₂) ≤ c ^ (2 * n + 2) * (L : ℝ) ^ (n - 1) * dist y₁ y₂ := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hL_pos : (0 : ℝ) < L := zero_lt_one.trans_le (by exact_mod_cast hL); let x := f.symm y
  obtain ⟨rx, hrx, ψ_x, φ_x, hinv_x, hcont_x, hψ_lip_x, _, hvol_x⟩ :=
    exists_normalChart_bounds (I := I) hdimM x hc
  obtain ⟨ry, hry, ψ_y, φ_y, hinv_y, _, _, hφ_lip_y, hvol_y⟩ :=
    exists_normalChart_bounds (I := J) hdimN y hc
  obtain ⟨δy, hδy, hδy_sub⟩ := isOpen_iff.mp (f.isOpenMap _ isOpen_ball) y
    ⟨x, mem_ball_self (half_pos hrx), f.apply_symm_apply y⟩
  let r₂ := min (δy / 4) (ry / 8); have hr₂ : 0 < r₂ := lt_min (by positivity) (by positivity)
  refine ⟨r₂, hr₂, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have h3r₂_sub : ball y (3 * r₂) ⊆ f '' ball x (rx / 2) :=
    (ball_subset_ball (by linarith [min_le_left (δy / 4) (ry / 8)])).trans hδy_sub
  have hx_of_3r₂ : ∀ z ∈ ball y (3 * r₂), f.symm z ∈ ball x (rx / 2) := fun z hz ↦ by
    obtain ⟨w, hw, rfl⟩ := h3r₂_sub hz; simpa using hw
  obtain ⟨w₁₂, hw₁₂_eq, hw₁₂_norm⟩ :=
    exists_riemannianExp_eq_and_norm_eq_dist (expDomain_eq_univ_of_compactSpace (I := J) y₁) y₂
  let γ : ℝ → N := fun t ↦ riemannianExp J N y₁ (t • w₁₂)
  have hγ_dist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ s) (γ t) = |s - t| * dist y₁ y₂ := fun s hs t ht ↦ by
    rw [dist_riemannianExp_smul_riemannianExp_smul (hw₁₂_eq ▸ hw₁₂_norm).le hs ht, hw₁₂_norm]
  have hγ0 : γ 0 = y₁ := by simp [γ]
  have hγ1 : γ 1 = y₂ := by simp [γ, hw₁₂_eq]
  have hγ_lip : LipschitzOnWith (Real.toNNReal (dist y₁ y₂)) γ (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [hγ_dist s hs t ht, Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
  have hγ_3r₂ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball y (3 * r₂) := fun t ht ↦ mem_ball.mpr (by
    have htri := dist_triangle (γ t) (γ 0) y
    rw [hγ_dist t ht 0 ⟨le_rfl, zero_le_one⟩, hγ0, sub_zero, abs_of_nonneg ht.1] at htri
    nlinarith [dist_triangle y₁ y y₂, mem_ball.mp hy₁, mem_ball'.mp hy₂, ht.2,
      dist_nonneg (x := y₁) (y := y₂)])
  let c_M : ℝ → M := fun t ↦ f.symm (γ t)
  let c_E : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φ_x (c_M t)
  have hc_E_cont : ContinuousOn c_E (Icc 0 1) :=
    hcont_x.comp (f.symm.continuous.comp_continuousOn hγ_lip.continuousOn) fun t ht ↦
      ball_subset_ball (by linarith) (hx_of_3r₂ (γ t) (hγ_3r₂ t ht))
  have hdist_x₁₂ : dist (f.symm y₁) (f.symm y₂) ≤ c * ‖c_E 1 - c_E 0‖ := by
    have hx₁ : f.symm y₁ ∈ ball x rx := ball_subset_ball (by linarith)
      (hx_of_3r₂ y₁ (ball_subset_ball (by linarith) hy₁))
    have hx₂ : f.symm y₂ ∈ ball x rx := ball_subset_ball (by linarith)
      (hx_of_3r₂ y₂ (ball_subset_ball (by linarith) hy₂))
    have hb := hψ_lip_x (φ_x (f.symm y₁))
      (mem_ball_zero_iff.mpr ((hinv_x _ hx₁).2.trans_lt (mem_ball'.mp hx₁))) (φ_x (f.symm y₂))
      (mem_ball_zero_iff.mpr ((hinv_x _ hx₂).2.trans_lt (mem_ball'.mp hx₂)))
    rw [(hinv_x _ hx₁).1, (hinv_x _ hx₂).1, dist_eq_norm, norm_sub_rev] at hb
    simpa only [c_E, c_M, hγ0, hγ1] using hb
  let α_E : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ φ_y (γ t)
  let K_α : ℝ≥0 := ⟨c * dist y₁ y₂, mul_nonneg hc0.le dist_nonneg⟩
  have h3r₂_ry : 3 * r₂ ≤ ry := by linarith [min_le_right (δy / 4) (ry / 8)]
  have hα_lip : LipschitzOnWith K_α α_E (Icc 0 1) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      have hb := hφ_lip_y (γ s) (ball_subset_ball h3r₂_ry (hγ_3r₂ s hs))
        (γ t) (ball_subset_ball h3r₂_ry (hγ_3r₂ t ht))
      rw [hγ_dist s hs t ht] at hb; rw [Real.dist_eq]
      exact hb.trans_eq (by change _ = (c * dist y₁ y₂) * |s - t|; ring)
  have hv_bound := norm_sub_le_of_thickening_volume_ineq hn hc_E_cont hα_lip hc hL_pos
    (r_max := min (rx / 2) (ry / (2 * c ^ 2 * (L : ℝ))))
    (lt_min (half_pos hrx) (by positivity)) fun r ⟨hr_pos, hr_lt⟩ ↦ by
      let W_x := thickening r (c_E '' Icc 0 1)
      have hWx_sub : W_x ⊆ ball 0 rx := by
        intro u hu; obtain ⟨_, ⟨t, ht, rfl⟩, hut⟩ := mem_thickening_iff.mp hu
        have hct_rx := hx_of_3r₂ (γ t) (hγ_3r₂ t ht)
        have hct_norm : ‖c_E t‖ < rx / 2 :=
          (hinv_x (c_M t) (ball_subset_ball (by linarith) hct_rx)).2.trans_lt (mem_ball'.mp hct_rx)
        rw [mem_ball_zero_iff]
        linarith [dist_eq_norm u (c_E t) ▸ norm_le_norm_sub_add u (c_E t),
          hr_lt.trans_le (min_le_left _ _)]
      obtain ⟨hUM_open, hWx_low, -⟩ := hvol_x W_x isOpen_thickening hWx_sub
      let W_y := thickening (c ^ 2 * (L : ℝ) * r) (α_E '' Icc 0 1) ∩ ball 0 ry
      have hfUM_sub : f '' (ψ_x '' W_x) ⊆ ψ_y '' W_y := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; obtain ⟨_, ⟨t, ht, rfl⟩, hut⟩ := mem_thickening_iff.mp hu
        have hct_rx : c_M t ∈ ball x rx :=
          ball_subset_ball (by linarith) (hx_of_3r₂ (γ t) (hγ_3r₂ t ht))
        have hAct_rx : c_E t ∈ ball 0 rx :=
          mem_ball_zero_iff.mpr ((hinv_x (c_M t) hct_rx).2.trans_lt (mem_ball'.mp hct_rx))
        have hdist_M : dist (ψ_x u) (c_M t) < c * r := by
          have hb := hψ_lip_x u (hWx_sub hu) (c_E t) hAct_rx
          rw [(hinv_x (c_M t) hct_rx).1] at hb; exact hb.trans_lt (mul_lt_mul_of_pos_left hut hc0)
        let q := f (ψ_x u)
        have hq_γt : dist q (γ t) < (L : ℝ) * (c * r) :=
          (show dist q (γ t) ≤ (L : ℝ) * dist (ψ_x u) (c_M t) by
            simpa only [c_M, f.apply_symm_apply] using hf.dist_le_mul (ψ_x u) (c_M t)).trans_lt
            (mul_lt_mul_of_pos_left hdist_M hL_pos)
        have hLcr_lt : (L : ℝ) * (c * r) < ry / 2 := by
          have h1 := (lt_div_iff₀ (by positivity : 0 < 2 * c ^ 2 * (L : ℝ))).mp
            (hr_lt.trans_le (min_le_right _ _))
          nlinarith [le_mul_of_one_le_left (by positivity : 0 ≤ (L : ℝ) * (c * r)) hc.le]
        have hq_ry : q ∈ ball y ry := mem_ball.mpr (by
          linarith [dist_triangle q (γ t) y, hq_γt, hLcr_lt, mem_ball.mp (hγ_3r₂ t ht),
            min_le_right (δy / 4) (ry / 8)])
        have hdist_φ : dist (φ_y q) (α_E t) < c ^ 2 * (L : ℝ) * r :=
          ((hφ_lip_y q hq_ry (γ t) (ball_subset_ball h3r₂_ry (hγ_3r₂ t ht))).trans_lt
            (mul_lt_mul_of_pos_left hq_γt hc0)).trans_eq (by ring)
        exact ⟨φ_y q, ⟨mem_thickening_iff.mpr ⟨α_E t, ⟨t, ht, rfl⟩, hdist_φ⟩,
          mem_ball_zero_iff.mpr ((hinv_y q hq_ry).2.trans_lt (mem_ball'.mp hq_ry))⟩,
          (hinv_y q hq_ry).1⟩
      obtain ⟨-, -, hWy_up⟩ := hvol_y W_y (isOpen_thickening.inter isOpen_ball) inter_subset_right
      exact hWx_low.trans ((hvol _ hUM_open).trans ((measure_mono hfUM_sub).trans
        (hWy_up.trans (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le))))
  have hexp_pow : c * (c ^ 2 * ((K_α : ℝ) * (c ^ 2 * (L : ℝ)) ^ (n - 1))) =
      c ^ (2 * n + 2) * (L : ℝ) ^ (n - 1) * dist y₁ y₂ := by
    change c * (c ^ 2 * ((c * dist y₁ y₂) * (c ^ 2 * (L : ℝ)) ^ (n - 1))) = _
    rw [mul_pow (c ^ 2) (L : ℝ) (n - 1), ← pow_mul, show c * (c ^ 2 * ((c * dist y₁ y₂) *
      (c ^ (2 * (n - 1)) * (L : ℝ) ^ (n - 1)))) = (c ^ 1 * (c ^ 2 * (c ^ 1 * c ^ (2 * (n - 1))))) *
      (L : ℝ) ^ (n - 1) * dist y₁ y₂ by ring, ← pow_add, ← pow_add, ← pow_add,
      show 1 + (2 + (1 + 2 * (n - 1))) = 2 * n + 2 by omega]
  exact hdist_x₁₂.trans ((mul_le_mul_of_nonneg_left hv_bound hc0.le).trans_eq hexp_pow)
variable [ConnectedSpace N]
/-- **Inverse Lipschitz bound for a volume-non-shrinking Lipschitz homeomorphism**: if `(M, g_M)`
and `(N, g_N)` are connected compact boundaryless smooth Riemannian manifolds of dimension `n ≥ 0`
and `f : M ≃ₜ N` is `L`-Lipschitz (`1 ≤ L`) and non-shrinking on open sets, then `f.symm` is `L ^
(n - 1)`-Lipschitz. -/
theorem lipschitzWith_symm_of_riemannianVolume_le {n : ℕ} (hdimM : finrank ℝ E_M = n)
    (hdimN : finrank ℝ E_N = n) {L : ℝ≥0} (hL : 1 ≤ L) (f : M ≃ₜ N) (hf : LipschitzWith L f)
    (hvol : ∀ U : Set M, IsOpen U → riemannianVolume I M U ≤ riemannianVolume J N (f '' U)) :
    LipschitzWith (L ^ (n - 1)) f.symm := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have : Subsingleton N := subsingleton_of_finrank_zero_of_connected (I := J) hdimN
    exact LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Subsingleton.elim p q]
  · refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
    have htend_c : Tendsto (fun c : ℝ ↦ c ^ (2 * n + 2) * (L : ℝ) ^ (n - 1) * dist p q)
        (𝓝[>] (1 : ℝ)) (𝓝 (((L ^ (n - 1) : ℝ≥0) : ℝ) * dist p q)) := by
      have h := (((tendsto_id (x := 𝓝 (1 : ℝ))).pow (2 * n + 2)).mul_const
        ((L : ℝ) ^ (n - 1))).mul_const (dist p q)
      simpa only [id_eq, one_pow, one_mul, NNReal.coe_pow] using h.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend_c (Eventually.mono self_mem_nhdsWithin fun c (hc : 1 < c) ↦
      dist_le_mul_of_locally_lipschitz (I := J) f.symm.continuous
        (exists_ball_dist_symm_le_of_riemannianVolume_le hn_pos hdimM hdimN hL f hf hvol hc) p q)

/-- Dimension-equality form of `lipschitzWith_symm_of_riemannianVolume_le`. -/
theorem lipschitzWith_symm_of_finrank_eq_of_riemannianVolume_le
    (hdim : finrank ℝ E_M = finrank ℝ E_N) {L : ℝ≥0} (hL : 1 ≤ L) (f : M ≃ₜ N)
    (hf : LipschitzWith L f)
    (hvol : ∀ U : Set M, IsOpen U → riemannianVolume I M U ≤ riemannianVolume J N (f '' U)) :
    LipschitzWith (L ^ (finrank ℝ E_M - 1)) f.symm :=
  lipschitzWith_symm_of_riemannianVolume_le rfl hdim.symm hL f hf hvol

/-- **Metric-isometry rigidity of `1`-Lipschitz volume-non-shrinking homeomorphisms** between
connected compact boundaryless smooth Riemannian manifolds of equal dimension. -/
theorem isometry_of_lipschitzWith_one_of_riemannianVolume_le (hdim : finrank ℝ E_M = finrank ℝ E_N)
    (f : M ≃ₜ N) (hf : LipschitzWith 1 f)
    (hvol : ∀ U : Set M, IsOpen U → riemannianVolume I M U ≤ riemannianVolume J N (f '' U)) :
    Isometry f := by
  have hsymm : LipschitzWith 1 f.symm := by
    simpa only [one_pow] using
      lipschitzWith_symm_of_finrank_eq_of_riemannianVolume_le hdim le_rfl f hf hvol
  exact Isometry.of_dist_eq fun x y ↦ le_antisymm (by simpa using hf.dist_le_mul x y)
    (by simpa using hsymm.dist_le_mul (f x) (f y))
end InverseLipschitz
end TauCeti.Manifold
