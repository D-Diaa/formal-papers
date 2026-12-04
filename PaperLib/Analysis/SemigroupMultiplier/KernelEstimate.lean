/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SemigroupMultiplier.WeightedKernelEstimate

/-!
# Exterior-Ball L¹ Kernel Estimates for Spectral Multipliers

This file proves the `L¹` exterior-ball decay estimates (Proposition 2.8, part 1, and `(2.15)`)
for the maximal heat-multiplier kernels `M_t(x, y)` and `M̃_{t, R}(x, y)` from the weighted `L²`
estimate in `WeightedKernelEstimate.lean`.

## Main results

* `MeasureTheory.setLIntegral_compl_ball_poly_decay_le`: polynomial-decay exterior-ball integral
  on a polynomial doubling metric measure space.
* `MeasureTheory.exists_setLIntegral_iSup_enorm_weighted_compl_ball_le`,
  `MeasureTheory.exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le`,
  `MeasureTheory.exists_setIntegral_iSup_heatMultiplierKernel_compl_ball_le`,
  `MeasureTheory.exists_setLIntegral_iSup_enorm_tildeMultiplierKernel_compl_ball_le`,
  `MeasureTheory.exists_setIntegral_iSup_tildeMultiplierKernel_compl_ball_le`: `L¹` exterior-ball
  decay estimates for `M_t` and `M̃_{t, R}` (`\label{prop:sm-main1}`, `\label{est_Mtilde}`).
-/

public section

noncomputable section

open scoped ENNReal NNReal Real InnerProductSpace ComplexConjugate FourierTransform ContDiff
open MeasureTheory Metric Set Filter Topology Real TemperedDistribution TauCeti
open PaperLib.Spectral PaperLib.MeasureTheory

namespace MeasureTheory

/-- Dyadic-annulus polynomial-decay integral outside a ball on a polynomial doubling space. -/
theorem setLIntegral_compl_ball_poly_decay_le {Y : Type*} [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {μ : Measure Y} {d C_d δ R r : ℝ}
    (hD : IsPolyDoublingMeasure μ d C_d) (hδ : 0 < δ) (hR : 0 < R) (hr : 0 ≤ r) (y : Y) :
    ∫⁻ x in (ball y r)ᶜ,
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ ≤
      ENNReal.ofReal (((C_d * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-2 * δ)) + 1) *
          (2 : ℝ) ^ (2 * δ)) * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
        μ (ball y (1 / Real.sqrt R)) := by
  have hd : 0 < d := hD.dim_pos
  have hCd : 0 < C_d := hD.const_pos
  have hsrR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hinvR : 0 < 1 / Real.sqrt R := by positivity
  set s : ℝ := max r (1 / Real.sqrt R)
  have hs_pos : 0 < s := lt_of_lt_of_le hinvR (le_max_right _ _)
  have hs_ge_r : r ≤ s := le_max_left _ _
  have hs_ge_inv : 1 / Real.sqrt R ≤ s := le_max_right _ _
  have hsR_ge_one : 1 ≤ s * Real.sqrt R := by
    calc (1 : ℝ) = (1 / Real.sqrt R) * Real.sqrt R := by field_simp [hsrR.ne']
      _ ≤ s * Real.sqrt R := mul_le_mul_of_nonneg_right hs_ge_inv hsrR.le
  have hsR_ge_half : (1 + r * Real.sqrt R) / 2 ≤ s * Real.sqrt R := by
    have h1 : r * Real.sqrt R ≤ s * Real.sqrt R :=
      mul_le_mul_of_nonneg_right hs_ge_r hsrR.le
    linarith
  have hsR_rpow : (s * Real.sqrt R) ^ (-2 * δ) ≤
      (2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ) := by
    have hpos1 : 0 < (1 + r * Real.sqrt R) / 2 := by positivity
    calc (s * Real.sqrt R) ^ (-2 * δ)
        ≤ ((1 + r * Real.sqrt R) / 2) ^ (-2 * δ) :=
          Real.rpow_le_rpow_of_nonpos hpos1 hsR_ge_half (by linarith)
      _ = (1 + r * Real.sqrt R) ^ (-2 * δ) / (2 : ℝ) ^ (-2 * δ) :=
          Real.div_rpow (by positivity) two_pos.le _
      _ = (2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ) := by
          rw [show (-2 * δ : ℝ) = -(2 * δ) by ring, Real.rpow_neg two_pos.le, div_inv_eq_mul,
            mul_comm]
  have hcover : (ball y s)ᶜ ⊆
      ⋃ k : ℕ, ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s) := by
    intro x hx
    simp only [mem_compl_iff, mem_ball, not_lt] at hx
    have hratio : 1 ≤ dist x y / s := (one_le_div hs_pos).mpr hx
    obtain ⟨k, hlo, hhi⟩ := exists_two_pow_le_lt_of_one_le hratio
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · simp only [mem_ball]; exact (div_lt_iff₀ hs_pos).mp hhi
    · simp only [mem_ball, not_lt]; exact (le_div_iff₀ hs_pos).mp hlo
  have houter : ∫⁻ x in (ball y s)ᶜ,
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ ≤
      ENNReal.ofReal (C_d * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-2 * δ)) *
          (s * Real.sqrt R) ^ (-2 * δ)) * μ (ball y (1 / Real.sqrt R)) := by
    have hann : ∀ k : ℕ, ∫⁻ x in ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s),
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ ≤
        ENNReal.ofReal (C_d * (2 : ℝ) ^ d * (s * Real.sqrt R) ^ (-2 * δ) *
          ((2 : ℝ) ^ (-2 * δ)) ^ k) * μ (ball y (1 / Real.sqrt R)) := fun k ↦ by
      have hbound : ∀ x ∈ ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s),
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ≤
            ENNReal.ofReal (((2 : ℝ) ^ k * (s * Real.sqrt R)) ^ (-(d + 2 * δ))) := fun x hx ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        have hd_ge : (2 : ℝ) ^ k * s ≤ dist x y := by simpa [mem_ball] using hx.2
        have h1 : (2 : ℝ) ^ k * (s * Real.sqrt R) ≤ 1 + Real.sqrt R * dist x y := by
          have : (2 : ℝ) ^ k * (s * Real.sqrt R) ≤ Real.sqrt R * dist x y := by
            calc (2 : ℝ) ^ k * (s * Real.sqrt R) = Real.sqrt R * ((2 : ℝ) ^ k * s) := by ring
              _ ≤ Real.sqrt R * dist x y := mul_le_mul_of_nonneg_left hd_ge hsrR.le
          linarith
        exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      have hvol : μ (ball y ((2 : ℝ) ^ (k + 1) * s)) ≤
          ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1) * (s * Real.sqrt R)) ^ d) *
            μ (ball y (1 / Real.sqrt R)) := by
        have hrad : (2 : ℝ) ^ (k + 1) * s =
            ((2 : ℝ) ^ (k + 1) * (s * Real.sqrt R)) * (1 / Real.sqrt R) := by
          field_simp [hsrR.ne']
        have hge1 : 1 ≤ (2 : ℝ) ^ (k + 1) * (s * Real.sqrt R) := by
          have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
          nlinarith
        rw [hrad]
        exact hD.measure_ball_mul_le y hinvR hge1
      calc ∫⁻ x in ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s),
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ
          ≤ ∫⁻ _ in ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s),
            ENNReal.ofReal (((2 : ℝ) ^ k * (s * Real.sqrt R)) ^ (-(d + 2 * δ))) ∂μ :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hbound
        _ = ENNReal.ofReal (((2 : ℝ) ^ k * (s * Real.sqrt R)) ^ (-(d + 2 * δ))) *
              μ (ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s)) :=
            setLIntegral_const _ _
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * (s * Real.sqrt R)) ^ (-(d + 2 * δ))) *
              μ (ball y ((2 : ℝ) ^ (k + 1) * s)) := by
            gcongr; exact sdiff_subset
        _ ≤ ENNReal.ofReal (((2 : ℝ) ^ k * (s * Real.sqrt R)) ^ (-(d + 2 * δ))) *
              (ENNReal.ofReal (C_d * ((2 : ℝ) ^ (k + 1) * (s * Real.sqrt R)) ^ d) *
                μ (ball y (1 / Real.sqrt R))) := by gcongr
        _ = ENNReal.ofReal (C_d * (2 : ℝ) ^ d * (s * Real.sqrt R) ^ (-2 * δ) *
              ((2 : ℝ) ^ (-2 * δ)) ^ k) * μ (ball y (1 / Real.sqrt R)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [Real.mul_rpow (x := (2 : ℝ) ^ k) (y := s * Real.sqrt R) (by positivity)
                (by positivity),
              Real.mul_rpow (x := (2 : ℝ) ^ (k + 1)) (y := s * Real.sqrt R) (by positivity)
                (by positivity),
              pow_succ, Real.mul_rpow (x := (2 : ℝ) ^ k) (y := 2) (by positivity) two_pos.le,
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * δ)) k,
              ← Real.rpow_mul two_pos.le]
            have h1 : (2 : ℝ) ^ ((k : ℝ) * -(d + 2 * δ)) * (2 : ℝ) ^ ((k : ℝ) * d) =
                (2 : ℝ) ^ (-2 * δ * (k : ℝ)) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            have h2 : (s * Real.sqrt R) ^ (-(d + 2 * δ)) * (s * Real.sqrt R) ^ d =
                (s * Real.sqrt R) ^ (-2 * δ) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
            calc ((2 : ℝ) ^ ((k : ℝ) * -(d + 2 * δ)) * (s * Real.sqrt R) ^ (-(d + 2 * δ))) *
                  (C_d * (((2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ d) * (s * Real.sqrt R) ^ d))
                = C_d * (2 : ℝ) ^ d * ((s * Real.sqrt R) ^ (-(d + 2 * δ)) * (s * Real.sqrt R) ^ d) *
                    ((2 : ℝ) ^ ((k : ℝ) * -(d + 2 * δ)) * (2 : ℝ) ^ ((k : ℝ) * d)) := by ring
              _ = C_d * (2 : ℝ) ^ d * (s * Real.sqrt R) ^ (-2 * δ) *
                    (2 : ℝ) ^ (-2 * δ * (k : ℝ)) := by rw [h1, h2]
    have hq_lt : (2 : ℝ) ^ (-2 * δ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hgeom : Summable fun k : ℕ ↦ ((2 : ℝ) ^ (-2 * δ)) ^ k :=
      summable_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hq_lt
    calc ∫⁻ x in (ball y s)ᶜ,
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ
        ≤ ∫⁻ x in ⋃ k : ℕ, ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s),
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ :=
          lintegral_mono_set hcover
      _ ≤ ∑' k : ℕ, ∫⁻ x in ball y ((2 : ℝ) ^ (k + 1) * s) \ ball y ((2 : ℝ) ^ k * s),
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_d * (2 : ℝ) ^ d * (s * Real.sqrt R) ^ (-2 * δ) *
            ((2 : ℝ) ^ (-2 * δ)) ^ k) * μ (ball y (1 / Real.sqrt R)) :=
          tsum_le_tsum hann
      _ = (∑' k : ℕ, ENNReal.ofReal (C_d * (2 : ℝ) ^ d * (s * Real.sqrt R) ^ (-2 * δ) *
            ((2 : ℝ) ^ (-2 * δ)) ^ k)) * μ (ball y (1 / Real.sqrt R)) :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' k : ℕ, C_d * (2 : ℝ) ^ d * (s * Real.sqrt R) ^ (-2 * δ) *
            ((2 : ℝ) ^ (-2 * δ)) ^ k) * μ (ball y (1 / Real.sqrt R)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) (hgeom.mul_left _)]
      _ = ENNReal.ofReal (C_d * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-2 * δ)) *
            (s * Real.sqrt R) ^ (-2 * δ)) * μ (ball y (1 / Real.sqrt R)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_nonneg two_pos.le _) hq_lt]
          congr 2; ring
  have hinner : ∫⁻ x in ball y s \ ball y r,
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
        μ (ball y (1 / Real.sqrt R)) := by
    by_cases hle : r < 1 / Real.sqrt R
    · have hs_eq : s = 1 / Real.sqrt R := max_eq_right hle.le
      have h1r : 1 + r * Real.sqrt R ≤ 2 := by
        have : r * Real.sqrt R < 1 := (lt_div_iff₀ hsrR).mp (by simpa [one_div] using hle)
        linarith
      have h2d : 1 ≤ (2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ) := by
        have hpow : (2 : ℝ) ^ (-2 * δ) ≤ (1 + r * Real.sqrt R) ^ (-2 * δ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h1r (by linarith)
        calc (1 : ℝ) = (2 : ℝ) ^ (2 * δ) * (2 : ℝ) ^ (-2 * δ) := by
              rw [← Real.rpow_add two_pos]; simp
          _ ≤ (2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
      calc ∫⁻ x in ball y s \ ball y r,
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ
          ≤ ∫⁻ _ in ball y s \ ball y r, (1 : ℝ≥0∞) ∂μ :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x _ ↦ by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [dist_nonneg (x := x) (y := y)])
                  (by linarith))
        _ = 1 * μ (ball y s \ ball y r) := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
              μ (ball y (1 / Real.sqrt R)) := by
            rw [hs_eq]
            exact mul_le_mul' (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h2d)
              (measure_mono sdiff_subset)
    · have hs_eq : s = r := max_eq_left (not_lt.mp hle)
      rw [hs_eq, Set.sdiff_self, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  have hsub : (ball y r)ᶜ ⊆ (ball y s)ᶜ ∪ (ball y s \ ball y r) := fun x hx ↦ by
    by_cases hxs : x ∈ ball y s
    · exact Or.inr ⟨hxs, hx⟩
    · exact Or.inl hxs
  have hden : 0 < 1 - (2 : ℝ) ^ (-2 * δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  calc ∫⁻ x in (ball y r)ᶜ,
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ
      ≤ ∫⁻ x in (ball y s)ᶜ ∪ (ball y s \ ball y r),
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ :=
        lintegral_mono_set hsub
    _ ≤ ∫⁻ x in (ball y s)ᶜ,
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ +
        ∫⁻ x in ball y s \ ball y r,
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) ∂μ :=
        lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (C_d * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-2 * δ)) *
          ((2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ))) *
          μ (ball y (1 / Real.sqrt R)) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * δ) * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
          μ (ball y (1 / Real.sqrt R)) := by
        gcongr
        exact houter.trans (by gcongr)
    _ = ENNReal.ofReal (((C_d * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-2 * δ)) + 1) *
          (2 : ℝ) ^ (2 * δ)) * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
          μ (ball y (1 / Real.sqrt R)) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2; ring


section ExteriorL1

/-- Exterior-ball `L¹` maximal kernel estimate for a general smooth weight `w`:
for `β > d / 2` and `0 < δ < β - d / 2`,
`∫_{B(y, r)ᶜ} sup_{t > 0} |M_{t, w}(x, y)| dμ(x) ≤ C (1 + r √R)^{-δ} ‖m(R ·)‖_{W^{q, β}}`. -/
theorem exists_setLIntegral_iSup_enorm_weighted_compl_ball_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β δ : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hδ : 0 < δ) (hδβ : δ < β - d / 2) :
    ∃ C_1 > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
        ∫⁻ x in (ball y r)ᶜ, (⨆ t : Ioi (0 : ℝ),
            ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw.continuous m) t.1 x y‖ₑ) ∂μ ≤
          ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
            besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) := by
  have hd : 0 < d := hD.dim_pos
  have hCd : 0 < C_d := hD.const_pos
  set κ : ℝ := d + 2 * δ
  set ε : ℝ := β - d / 2 - δ
  have hκ : 0 ≤ κ := by positivity
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hκe : κ / 2 + ε = β := by dsimp [κ, ε]; ring
  obtain ⟨C_L, hCL, hL2⟩ := exists_lintegral_sq_iSup_enorm_weighted_mul_weight_le
    hD hUG hK hCK hP hw hκ hε
  set C_vol : ℝ := (C_d * (2 : ℝ) ^ d / (1 - (2 : ℝ) ^ (-2 * δ)) + 1) * (2 : ℝ) ^ (2 * δ)
  have hden : 0 < 1 - (2 : ℝ) ^ (-2 * δ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hCvol : 0 < C_vol := by positivity
  refine ⟨Real.sqrt (C_L * C_vol), Real.sqrt_pos.mpr (mul_pos hCL hCvol),
    fun {R} hR m hm y {r} hr ↦ ?_⟩
  by_cases hzero : μ (ball y (1 / Real.sqrt R)) = 0
  · have hμ0 : μ univ = 0 := hD.measure_univ_eq_zero_of_ball_eq_zero y (by positivity) hzero
    have hae0 : (fun x : Y ↦ ⨆ t : Ioi (0 : ℝ),
        ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw.continuous m) t.1 x y‖ₑ) =ᵐ[
        μ.restrict (ball y r)ᶜ] fun _ ↦ 0 :=
      ae_iff.mpr <| le_antisymm
        ((Measure.restrict_apply_le _ _).trans_eq (measure_mono_null (subset_univ _) hμ0)) bot_le
    rw [lintegral_congr_ae hae0, lintegral_zero]
    exact bot_le
  by_cases htop : μ (ball y (1 / Real.sqrt R)) = ⊤
  · simp [scaledHeatKernel_eq_zero_of_measure_ball_eq_top hD hUG hK hR _ _ _ y htop]
  have hV_pos : 0 < (μ (ball y (1 / Real.sqrt R))).toReal := ENNReal.toReal_pos hzero htop
  set a : Y → ℝ≥0∞ := fun x ↦ ⨆ t : Ioi (0 : ℝ),
    ‖scaledHeatKernel E P R (weightedMultiplierSymbol R w hw.continuous m) t.1 x y‖ₑ
  have ha_meas : Measurable a :=
    measurable_iSup_enorm_scaledHeatKernel_left hD hUG hK hR
      (weightedMultiplierSymbol R w hw.continuous m) y
  have hrew : ∫⁻ x in (ball y r)ᶜ, a x ∂μ =
      ∫⁻ x in (ball y r)ᶜ, (a x * ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (κ / 2))) *
        ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(κ / 2))) ∂μ :=
    setLIntegral_congr_fun measurableSet_ball.compl fun x _ ↦ by
      rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by positivity)]
      simp
  have hsq : (∫⁻ x in (ball y r)ᶜ, a x ∂μ) ^ 2 ≤
      (ENNReal.ofReal (Real.sqrt (C_L * C_vol) * (1 + r * Real.sqrt R) ^ (-δ)) *
        besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))) ^ 2 := by
    rw [hrew]
    refine (setLIntegral_mul_sq_le (ha_meas.mul (by fun_prop)).aemeasurable
      (by fun_prop)).trans ?_
    have h1 : ∫⁻ x in (ball y r)ᶜ,
          (a x * ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (κ / 2))) ^ 2 ∂μ ≤
        ENNReal.ofReal (C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
          (besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))) ^ 2 := by
      have heq : (fun x : Y ↦ (a x * ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (κ / 2))) ^ 2) =
          fun x : Y ↦ a x ^ 2 * ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ κ) :=
        funext fun x ↦ by
          rw [mul_pow, ← ENNReal.ofReal_pow (by positivity),
            ← Real.rpow_natCast ((1 + Real.sqrt R * dist x y) ^ _) 2,
            ← Real.rpow_mul (by positivity)]
          congr 3; push_cast; ring
      rw [heq]
      exact (setLIntegral_le_lintegral _ _).trans (by simpa [a, hκe] using hL2 hR m hm y)
    have h2 : ∫⁻ x in (ball y r)ᶜ,
          ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(κ / 2))) ^ 2 ∂μ ≤
        ENNReal.ofReal (C_vol * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
          μ (ball y (1 / Real.sqrt R)) := by
      have heq : (fun x : Y ↦ ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(κ / 2))) ^ 2) =
          fun x : Y ↦ ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(d + 2 * δ))) :=
        funext fun x ↦ by
          rw [← ENNReal.ofReal_pow (by positivity),
            ← Real.rpow_natCast ((1 + Real.sqrt R * dist x y) ^ _) 2,
            ← Real.rpow_mul (by positivity)]
          congr 2; dsimp [κ]; ring
      rw [heq]
      exact setLIntegral_compl_ball_poly_decay_le hD hδ hR hr y
    calc (∫⁻ x in (ball y r)ᶜ,
            (a x * ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (κ / 2))) ^ 2 ∂μ) *
          (∫⁻ x in (ball y r)ᶜ,
            ENNReal.ofReal ((1 + Real.sqrt R * dist x y) ^ (-(κ / 2))) ^ 2 ∂μ)
        ≤ (ENNReal.ofReal (C_L * (μ (ball y (1 / Real.sqrt R))).toReal⁻¹) *
            (besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))) ^ 2) *
          (ENNReal.ofReal (C_vol * (1 + r * Real.sqrt R) ^ (-2 * δ)) *
            μ (ball y (1 / Real.sqrt R))) := mul_le_mul' h1 h2
      _ = (ENNReal.ofReal (Real.sqrt (C_L * C_vol) * (1 + r * Real.sqrt R) ^ (-δ)) *
            besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))) ^ 2 := by
          set V : ℝ := (μ (ball y (1 / Real.sqrt R))).toReal
          have hμV : μ (ball y (1 / Real.sqrt R)) = ENNReal.ofReal V :=
            (ENNReal.ofReal_toReal htop).symm
          rw [hμV]
          rw [show ENNReal.ofReal (C_L * V⁻¹) *
                besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) ^ 2 *
                (ENNReal.ofReal (C_vol * (1 + r * Real.sqrt R) ^ (-2 * δ)) * ENNReal.ofReal V) =
              (ENNReal.ofReal (C_L * V⁻¹) * ENNReal.ofReal V *
                ENNReal.ofReal (C_vol * (1 + r * Real.sqrt R) ^ (-2 * δ))) *
                besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) ^ 2 by ring]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            mul_pow, ← ENNReal.ofReal_pow (by positivity)]
          congr 2
          rw [mul_pow, Real.sq_sqrt (by positivity),
            ← Real.rpow_natCast ((1 + r * Real.sqrt R) ^ _) 2, ← Real.rpow_mul (by positivity)]
          have hcancel : C_L * V⁻¹ * V = C_L := by
            rw [mul_assoc, inv_mul_cancel₀ hV_pos.ne', mul_one]
          rw [hcancel]
          have hexp : -δ * (2 : ℕ) = -2 * δ := by push_cast; ring
          rw [hexp]; ring
  by_contra hlt
  push Not at hlt
  have hlt2 : (ENNReal.ofReal (Real.sqrt (C_L * C_vol) * (1 + r * Real.sqrt R) ^ (-δ)) *
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))) ^ (2 : ℝ) <
      (∫⁻ x in (ball y r)ᶜ, a x ∂μ) ^ (2 : ℝ) :=
    ENNReal.rpow_lt_rpow hlt (by norm_num)
  simp only [ENNReal.rpow_two] at hlt2
  exact not_lt.mpr hsq hlt2

/-- Exterior-ball `L¹` maximal kernel estimate for `M_t(x, y)` (`lintegral` form). -/
theorem exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β δ : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hδ : 0 < δ) (hδβ : δ < β - d / 2) :
    ∃ C_1 > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
        ∫⁻ x in (ball y r)ᶜ, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ) ∂μ ≤
          ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
            besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) := by
  obtain ⟨C_1, hC1, hbound⟩ := exists_setLIntegral_iSup_enorm_weighted_compl_ball_le
    hD hUG hK hCK hP (w := fun _ ↦ 1) contDiff_const hδ hδβ
  refine ⟨C_1, hC1, fun {R} hR m hm y {r} hr ↦ ?_⟩
  have hsym : weightedMultiplierSymbol R (fun _ ↦ 1) continuous_const m =
      multiplierDampSymbol R 1 m := by
    ext lam; simp [weightedMultiplierSymbol_apply, multiplierDampSymbol_apply]
  simpa only [heatMultiplierKernel_eq_scaledHeatKernel, ← hsym] using hbound hR m hm y hr

/-- Exterior-ball `L¹` maximal kernel estimate for `M_t(x, y)` (Bochner `integral` form). -/
theorem exists_setIntegral_iSup_heatMultiplierKernel_compl_ball_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β δ : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hδ : 0 < δ) (hδβ : δ < β - d / 2) :
    ∃ C_1 > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) < ⊤ → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
        ∫ x in (ball y r)ᶜ,
            (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ∂μ ≤
          C_1 * (1 + r * Real.sqrt R) ^ (-δ) *
            (besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))).toReal := by
  obtain ⟨C_1, hC1, hlint⟩ := exists_setLIntegral_iSup_enorm_heatMultiplierKernel_compl_ball_le
    hD hUG hK hCK hP hδ hδβ
  refine ⟨C_1, hC1, fun {R} hR m hm hfin y {r} hr ↦ ?_⟩
  have hbd := hlint hR m hm y hr
  have hRHS_ne : ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hmeas_sup : Measurable fun x : Y ↦
      ⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ :=
    measurable_iSup_enorm_scaledHeatKernel_left hD hUG hK hR (multiplierDampSymbol R 1 m) y
  have hfg : ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal
        (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal ∂μ ≤
      ∫⁻ x in (ball y r)ᶜ, (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ) ∂μ :=
    lintegral_mono fun x ↦ ENNReal.ofReal_toReal_le
  have hint : IntegrableOn (fun x : Y ↦
      (⨆ t : Ioi (0 : ℝ), ‖heatMultiplierKernel E P R m t.1 x y‖ₑ).toReal) (ball y r)ᶜ μ := by
    refine ⟨hmeas_sup.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact (hfg.trans hbd).trans_lt hRHS_ne.lt_top
  have hle := ENNReal.toReal_mono hRHS_ne (hfg.trans hbd)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

/-- Exterior-ball `L¹` maximal kernel estimate for the auxiliary damped kernel `M̃_{t, R}(x, y)`
(`lintegral` form). -/
theorem exists_setLIntegral_iSup_enorm_tildeMultiplierKernel_compl_ball_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β δ : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hδ : 0 < δ) (hδβ : δ < β - d / 2) :
    ∃ C_1 > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
        ∫⁻ x in (ball y r)ᶜ, (⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ) ∂μ ≤
          ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
            besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) := by
  obtain ⟨C_1, hC1, hbound⟩ := exists_setLIntegral_iSup_enorm_weighted_compl_ball_le
    hD hUG hK hCK hP (w := Real.exp) Real.contDiff_exp hδ hδβ
  refine ⟨C_1, hC1, fun {R} hR m hm y {r} hr ↦ ?_⟩
  have hsym : weightedMultiplierSymbol R Real.exp Real.continuous_exp m =
      multiplierDampSymbol R 2 m := by
    ext lam
    simp only [weightedMultiplierSymbol_apply, multiplierDampSymbol_apply]
    split_ifs
    · rw [← Real.exp_add]; congr 3; ring
    · rfl
  simpa only [tildeMultiplierKernel_eq_scaledHeatKernel, ← hsym] using hbound hR m hm y hr

/-- Exterior-ball `L¹` maximal kernel estimate for the auxiliary damped kernel `M̃_{t, R}(x, y)`
(Bochner `integral` form). -/
theorem exists_setIntegral_iSup_tildeMultiplierKernel_compl_ball_le
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [TopologicalSpace.SeparableSpace Y] {μ : Measure Y}
    {E : ProjValMeasure ℝ (Lp ℂ 2 μ)} {P : ℝ → Y → Y → ℝ} {d C_d C c C_P β δ : ℝ} {q : ℝ≥0∞}
    (hD : IsPolyDoublingMeasure μ d C_d) (hUG : HasUpperGaussianBound μ P C c)
    (hK : IsSemigroupKernel E P) (hCK : HasChapmanKolmogorov μ P)
    (hP : HasScalePlancherelBound E μ P q C_P) (hδ : 0 < δ) (hδβ : δ < β - d / 2) :
    ∃ C_1 > 0, ∀ {R : ℝ}, 0 < R → ∀ (m : BoundedBorelFunction ℝ),
      (∀ lam : ℝ, lam ∉ Icc (R / 2) (2 * R) → m lam = 0) →
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) < ⊤ → ∀ (y : Y) {r : ℝ}, 0 ≤ r →
        ∫ x in (ball y r)ᶜ,
            (⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ).toReal ∂μ ≤
          C_1 * (1 + r * Real.sqrt R) ^ (-δ) *
            (besselPotentialNorm q β (fun u : ℝ ↦ m (R * u))).toReal := by
  obtain ⟨C_1, hC1, hlint⟩ := exists_setLIntegral_iSup_enorm_tildeMultiplierKernel_compl_ball_le
    hD hUG hK hCK hP hδ hδβ
  refine ⟨C_1, hC1, fun {R} hR m hm hfin y {r} hr ↦ ?_⟩
  have hbd := hlint hR m hm y hr
  have hRHS_ne : ENNReal.ofReal (C_1 * (1 + r * Real.sqrt R) ^ (-δ)) *
      besselPotentialNorm q β (fun u : ℝ ↦ m (R * u)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have hmeas_sup : Measurable fun x : Y ↦
      ⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ :=
    measurable_iSup_enorm_scaledHeatKernel_left hD hUG hK hR (multiplierDampSymbol R 2 m) y
  have hfg : ∫⁻ x in (ball y r)ᶜ, ENNReal.ofReal
        (⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ).toReal ∂μ ≤
      ∫⁻ x in (ball y r)ᶜ, (⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ) ∂μ :=
    lintegral_mono fun x ↦ ENNReal.ofReal_toReal_le
  have hint : IntegrableOn (fun x : Y ↦
      (⨆ t : Ioi (0 : ℝ), ‖tildeMultiplierKernel E P R m t.1 x y‖ₑ).toReal) (ball y r)ᶜ μ := by
    refine ⟨hmeas_sup.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact (hfg.trans hbd).trans_lt hRHS_ne.lt_top
  have hle := ENNReal.toReal_mono hRHS_ne (hfg.trans hbd)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
  exact hle

end ExteriorL1

end MeasureTheory

end
