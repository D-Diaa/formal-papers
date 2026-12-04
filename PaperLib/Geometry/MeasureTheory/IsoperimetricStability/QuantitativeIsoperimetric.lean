/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Statement

import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.BrenierEstimate
import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.Truncation
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.BoundedVariation.RegularLevel
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-! # Figalli–Maggi–Pratelli Quantitative Isoperimetric Inequality
Unconditional proof under standard Lean axioms of the Figalli–Maggi–Pratelli sharp quantitative
Euclidean isoperimetric inequality in every dimension `n ≥ 2` with explicit dimensional constant
`PaperLib.Geometry.MeasureTheory.fmpIsoperimetricConst n =`
`181 * n ^ 7 / (2 - 2 ^ ((n - 1) / n)) ^ (3 / 2)`.

## Main declarations
* `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP`: unconditional proof of
  `PaperLib.Geometry.MeasureTheory.QuantitativeIsoperimetricFMP n` for all `2 ≤ n`.
* `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_toReal`,
  `PaperLib.Geometry.MeasureTheory.quantitativeIsoperimetricFMP_sq_toReal`,
  `PaperLib.Geometry.MeasureTheory.NullMeasurableSet.mul_one_add_sq_div_le_perimeter_toReal`:
  real-valued and squared convenience corollaries for sets of finite perimeter.
-/

public section

noncomputable section

open Bornology Filter _root_.MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff Convolution Pointwise symmDiff

namespace PaperLib.Geometry.MeasureTheory

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Dimensional gap bounds and concentric-ball asymmetry transfer -/

private lemma two_sub_two_rpow_lt_one {n : ℕ} (hn : 2 ≤ n) :
    2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) < 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hexp : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) :=
    div_pos (by have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn; linarith) hn0
  have h1 : (1 : ℝ) < (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
    simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  linarith

private lemma two_sub_two_rpow_lt_half {n : ℕ} (hn : 3 ≤ n) :
    2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)) < 1 / 2 := by
  have hn3 : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hexp : (2 : ℝ) / 3 ≤ ((n : ℝ) - 1) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  have h23 : (3 / 2 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    refine lt_of_pow_lt_pow_left₀ 3 (Real.rpow_nonneg zero_le_two _) ?_
    have hpow : ((2 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = 4 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two]; norm_num
    linarith [hpow, show (3 / 2 : ℝ) ^ (3 : ℕ) = 27 / 8 by norm_num]
  linarith [Real.rpow_le_rpow_of_exponent_le one_le_two hexp]

private lemma fraenkelAsymmetry_le_add_of_symmDiff {n : ℕ} (hn : 1 ≤ n)
    {U G : Set (Euc n)} (hUm : NullMeasurableSet U volume) (hGm : NullMeasurableSet G volume)
    (hU0 : 0 < volume U) (hUfin : volume U ≠ ⊤)
    (hG0 : 0 < volume G) (hGfin : volume G ≠ ⊤) :
    volume.real U * fraenkelAsymmetry volume U ≤
      volume.real G * fraenkelAsymmetry volume G + 2 * volume.real (U ∆ G) := by
  have : Nontrivial (Euc n) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn)
  have hUpos : 0 < volume.real U := ENNReal.toReal_pos hU0.ne' hUfin
  have hGpos : 0 < volume.real G := ENNReal.toReal_pos hG0.ne' hGfin
  have hUG_fin : volume (U ∆ G) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hUfin, hGfin⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le U G))
  set rU := symmetrizedRadius volume U
  set rG := symmetrizedRadius volume G
  have hball_U : ∀ x : Euc n, volume (Metric.ball x rU) = volume U := fun x ↦ by
    rw [show Metric.ball x rU = x +ᵥ Metric.ball (0 : Euc n) rU by simp, measure_vadd,
      addHaar_ball_symmetrizedRadius volume hUfin]
  have hball_G : ∀ x : Euc n, volume (Metric.ball x rG) = volume G := fun x ↦ by
    rw [show Metric.ball x rG = x +ᵥ Metric.ball (0 : Euc n) rG by simp, measure_vadd,
      addHaar_ball_symmetrizedRadius volume hGfin]
  have hball_sd : ∀ x : Euc n,
      volume.real (Metric.ball x rU ∆ Metric.ball x rG) ≤ volume.real (U ∆ G) := fun x ↦ by
    have hdiff : volume.real (Metric.ball x rU ∆ Metric.ball x rG) =
        |volume.real U - volume.real G| := by
      rcases le_total rU rG with hle | hle
      · have hsub : Metric.ball x rU ⊆ Metric.ball x rG := ball_subset_ball hle
        rw [symmDiff_of_le hsub,
          measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
          measureReal_def, measureReal_def, hball_G, hball_U, ← measureReal_def, ← measureReal_def,
          abs_sub_comm, abs_of_nonneg]
        exact sub_nonneg.2 (ENNReal.toReal_mono hGfin (by
          rw [← hball_U x, ← hball_G x]; exact measure_mono hsub))
      · have hsub : Metric.ball x rG ⊆ Metric.ball x rU := ball_subset_ball hle
        rw [symmDiff_of_ge hsub,
          measureReal_sdiff hsub measurableSet_ball measure_ball_lt_top.ne,
          measureReal_def, measureReal_def, hball_U, hball_G, ← measureReal_def, ← measureReal_def,
          abs_of_nonneg]
        exact sub_nonneg.2 (ENNReal.toReal_mono hUfin (by
          rw [← hball_U x, ← hball_G x]; exact measure_mono hsub))
    rw [hdiff]
    exact abs_measureReal_sub_le_measureReal_symmDiff' hUm hGm hUfin hGfin
  suffices h :
      (volume.real U * fraenkelAsymmetry volume U - 2 * volume.real (U ∆ G)) / volume.real G ≤
        fraenkelAsymmetry volume G by
    rw [div_le_iff₀ hGpos] at h; linarith
  rw [le_fraenkelAsymmetry_iff hG0.ne' hGfin]
  intro x
  rw [div_le_div_iff_of_pos_right hGpos, sub_le_iff_le_add]
  have htri : U ∆ Metric.ball x rU ⊆
      (G ∆ Metric.ball x rG) ∪ ((U ∆ G) ∪ (Metric.ball x rU ∆ Metric.ball x rG)) := by
    intro z hz
    simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢
    tauto
  have hGb_fin : volume (G ∆ Metric.ball x rG) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hGfin, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le G _))
  have hbb_fin : volume (Metric.ball x rU ∆ Metric.ball x rG) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩)
      ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
  have hunion_fin : volume ((U ∆ G) ∪ (Metric.ball x rU ∆ Metric.ball x rG)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hUG_fin, hbb_fin⟩) (measure_union_le _ _)
  have hU_le : volume.real U * fraenkelAsymmetry volume U ≤ volume.real (U ∆ Metric.ball x rU) := by
    have h1 := fraenkelAsymmetry_le_div hU0.ne' hUfin x
    rwa [le_div_iff₀ hUpos, mul_comm] at h1
  calc volume.real U * fraenkelAsymmetry volume U
      ≤ volume.real (U ∆ Metric.ball x rU) := hU_le
    _ ≤ volume.real ((G ∆ Metric.ball x rG) ∪ ((U ∆ G) ∪ (Metric.ball x rU ∆ Metric.ball x rG))) :=
        measureReal_mono htri
          (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hGb_fin, hunion_fin⟩)
            (measure_union_le _ _))
    _ ≤ volume.real (G ∆ Metric.ball x rG) +
          volume.real ((U ∆ G) ∪ (Metric.ball x rU ∆ Metric.ball x rG)) :=
        measureReal_union_le _ _
    _ ≤ volume.real (G ∆ Metric.ball x rG) +
          (volume.real (U ∆ G) + volume.real (Metric.ball x rU ∆ Metric.ball x rG)) :=
        add_le_add le_rfl (measureReal_union_le _ _)
    _ ≤ volume.real (G ∆ Metric.ball x rG) + 2 * volume.real (U ∆ G) := by
        linarith [hball_sd x]

/-! ### 2. Smooth-open approximation on bounded unit-ball-volume sets -/

private lemma fraenkelAsymmetry_le_of_bounded_unit_ball {n : ℕ} (hn : 2 ≤ n)
    {U : Set (Euc n)} (hU_meas : NullMeasurableSet U volume)
    (hU_vol : volume U = volume (Metric.ball (0 : Euc n) 1))
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hU_sub : U ⊆ Metric.closedBall 0 R₀)
    (hU_perim : perimeter volume ⊤ U < ⊤) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
    let δ_U : ℝ := (perimeter volume ⊤ U).toReal / ((n : ℝ) * ωₙ) - 1
    let γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
    0 ≤ δ_U ∧
      fraenkelAsymmetry volume U ≤
        2 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_U) +
          ((2 * (n : ℝ) ^ 2 * ((R₀ + 1) + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
            (Real.sqrt 2 + 1) * (n : ℝ) +
            2 * (Real.sqrt n + 1) * ((R₀ + 1) + 1) * (n : ℝ)) * δ_U) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hE_nontriv : Nontrivial (Euc n) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn1)
  dsimp only
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set δ_U : ℝ := (perimeter volume ⊤ U).toReal / ((n : ℝ) * ωₙ) - 1
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hU_pos : 0 < volume U := hU_vol ▸ Metric.measure_ball_pos volume 0 zero_lt_one
  have hU_lt : volume U < ⊤ := hU_vol.trans_lt measure_ball_lt_top
  have hU_real : volume.real U = ωₙ := by simp only [ωₙ, measureReal_def, hU_vol]
  have hδ_nonneg : 0 ≤ δ_U := by
    have hiso := hU_meas.mul_volume_real_rpow_mul_le_perimeter_toReal hU_lt.ne hU_pos.ne'
      hU_perim.ne
    rw [finrank_euclideanSpace_fin, hU_real] at hiso
    have hprod : ωₙ ^ (n : ℝ)⁻¹ * ωₙ ^ (1 - (n : ℝ)⁻¹) = ωₙ := by
      rw [← Real.rpow_add hω_pos, add_sub_cancel, Real.rpow_one]
    rw [mul_assoc, hprod] at hiso
    exact sub_nonneg.2 ((one_le_div (mul_pos hn_pos hω_pos)).2 hiso)
  refine ⟨hδ_nonneg, ?_⟩
  set R : ℝ := R₀ + 1
  have hR : 0 ≤ R := by linarith
  set C_lin : ℝ :=
    (2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
      (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)
  let B_fn : ℝ → ℝ := fun d ↦
    2 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt d) + C_lin * d)
  let χ : Euc n → ℝ := U.indicator (1 : Euc n → ℝ)
  have hχ_int : Integrable χ volume :=
    (integrable_indicator_iff₀ hU_meas).2 (integrableOn_const hU_lt.ne)
  let φ : ℕ → ContDiffBump (0 : Euc n) := fun k ↦
    ⟨1 / (4 * ((k : ℝ) + 2)), 1 / (4 * ((k : ℝ) + 1)), by positivity, by gcongr; linarith⟩
  have hφ_lim : Tendsto (fun k : ℕ ↦ (φ k).rOut) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun k : ℕ ↦ (4 : ℝ)⁻¹ * (1 / ((k : ℝ) + 1))) atTop (𝓝 ((4 : ℝ)⁻¹ * 0)) :=
      h1.const_mul (4 : ℝ)⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun k ↦ ?_
    dsimp [φ]; field_simp
  have hconv_L1 := tendsto_lintegral_enorm_normed_convolution_sub hφ_lim hχ_int
  have happrox : ∀ k : ℕ, ∃ G : Set (Euc n), IsOpen G ∧ G ⊆ Metric.closedBall 0 (R₀ + 1 / 4) ∧
      volume (G ∆ U) ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) ∧
      perimeter volume ⊤ G ≤
        perimeter volume ⊤ U / ENNReal.ofReal (1 - 2 / ((k : ℝ) + 5)) := by
    intro k
    set δk : ℝ := 1 / ((k : ℝ) + 5)
    have hδk_pos : 0 < δk := by positivity
    have hδk_lt : δk < 1 / 4 := by
      dsimp only [δk]; rw [one_div_lt_one_div (by positivity) (by norm_num)]; linarith
    have herr : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / ((k : ℝ) + 1)) * δk) := by positivity
    obtain ⟨m, hm⟩ := (hconv_L1.eventually (gt_mem_nhds herr)).exists
    let u := (φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] χ
    have hu_cd : ContDiff ℝ ∞ u :=
      (φ m).hasCompactSupport_normed.contDiff_convolution_left _ (φ m).contDiff_normed
        hχ_int.locallyIntegrable
    have hu_zero : ∀ x, x ∉ Metric.closedBall (0 : Euc n) (R₀ + 1 / 4) → u x = 0 := by
      intro x hx
      rw [mem_closedBall_zero_iff, not_le] at hx
      change ∫ y, (φ m).normed volume y * χ (x - y) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Metric.closedBall (0 : Euc n) (φ m).rOut
      · have hy_le : ‖y‖ ≤ 1 / 4 := (mem_closedBall_zero_iff.1 hy).trans (by
          dsimp [φ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
        have hxy : R₀ < ‖x - y‖ := by
          have := norm_sub_norm_le x y; linarith
        have hxU : x - y ∉ U := fun hmem ↦
          not_lt_of_ge (mem_closedBall_zero_iff.1 (hU_sub hmem)) hxy
        simp [χ, hxU]
      · have hzero : (φ m).normed volume y = 0 := Function.notMem_support.1 (by
          rw [(φ m).support_normed_eq (μ := volume)]
          exact fun h ↦ hy (ball_subset_closedBall h))
        simp [hzero]
    have hu_supp : HasCompactSupport u :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R₀ + 1 / 4))
        fun x hx ↦ by_contra fun hnot ↦ hx (hu_zero x hnot)
    obtain ⟨t, ht, _, _, _, hP⟩ := hu_cd.exists_mem_Ioo_isCompact_closure_perimeter_le
      (μ := volume) (Ω := ⊤) hu_supp hδk_pos.le (by linarith : δk < 1 - δk)
    refine ⟨{x | t < u x}, isOpen_lt continuous_const hu_cd.continuous, fun x hx ↦ ?_, ?_, ?_⟩
    · by_contra hnot
      have hx0 := hu_zero x hnot
      have htx : δk < u x := ht.1.trans hx
      linarith
    · refine (volume.measure_symmDiff_setOf_lt_indicator_le hu_cd.continuous.aestronglyMeasurable
        hU_meas hδk_pos ht.1.le ht.2.le).trans ?_
      refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hδk_pos).ne' ENNReal.ofReal_ne_top).2 ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      simpa only [χ, Pi.sub_apply] using hm.le
    · have hvar : totalVariationOn volume ⊤ u ≤ perimeter volume ⊤ U := by
        rw [perimeter_def]
        exact (φ m).totalVariationOn_normed_convolution_le
          (hχ_int.locallyIntegrable.locallyIntegrableOn _) (fun _ _ ↦ subset_univ _)
      have hwidth : (1 - δk) - δk = 1 - 2 / ((k : ℝ) + 5) := by dsimp [δk]; ring
      rw [hwidth] at hP
      exact hP.trans (ENNReal.div_le_div_right hvar _)
  choose G hG_open hG_sub hG_sd hG_perim using happrox
  have hG_vol_tendsto : Tendsto (fun k : ℕ ↦ volume.real (G k)) atTop (𝓝 ωₙ) := by
    have hsd_real : Tendsto (fun k : ℕ ↦ volume.real (G k ∆ U)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) _ _)
        (fun _ ↦ measureReal_nonneg) fun k ↦ by
          have h0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
          simpa only [measureReal_def, ENNReal.toReal_ofReal h0]
            using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hG_sd k)
    refine tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) hsd_real)
    rw [Real.dist_eq, ← hU_real]
    have hGk_fin : volume (G k) ≠ ⊤ :=
      ((measure_mono (hG_sub k)).trans_lt (isCompact_closedBall 0 (R₀ + 1 / 4)).measure_lt_top).ne
    exact abs_measureReal_sub_le_measureReal_symmDiff' (hG_open k).measurableSet.nullMeasurableSet
      hU_meas hGk_fin hU_lt.ne
  let ρ : ℕ → ℝ := fun k ↦ (ωₙ / volume.real (G k)) ^ (n : ℝ)⁻¹
  have hρ_lim : Tendsto ρ atTop (𝓝 1) := by
    have hdiv : Tendsto (fun k : ℕ ↦ ωₙ / volume.real (G k)) atTop (𝓝 (ωₙ / ωₙ)) :=
      tendsto_const_nhds.div hG_vol_tendsto hω_pos.ne'
    rw [div_self hω_pos.ne'] at hdiv
    have hpow : Tendsto (fun k : ℕ ↦ (ωₙ / volume.real (G k)) ^ (n : ℝ)⁻¹) atTop
        (𝓝 ((1 : ℝ) ^ (n : ℝ)⁻¹)) :=
      ((Real.continuous_rpow_const (by positivity : 0 ≤ (n : ℝ)⁻¹)).tendsto 1).comp hdiv
    rwa [Real.one_rpow] at hpow
  let δ_ub : ℕ → ℝ := fun k ↦
    (ρ k ^ (n - 1) / (1 - 2 / ((k : ℝ) + 5))) * (1 + δ_U) - 1
  have hδ_ub_lim : Tendsto δ_ub atTop (𝓝 δ_U) := by
    have h2 : Tendsto (fun k : ℕ ↦ 1 - 2 / ((k : ℝ) + 5)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 5)) atTop (𝓝 0) := by
        have h1' : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hcomp := h1'.comp (tendsto_add_atTop_nat 4)
        refine hcomp.congr fun k ↦ ?_
        change (1 : ℝ) / (((k + 4 : ℕ) : ℝ) + 1) = (1 : ℝ) / ((k : ℝ) + 5)
        push_cast; ring
      have h2' := (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_mul 2)
      rw [mul_zero, sub_zero] at h2'
      refine h2'.congr fun k ↦ ?_
      ring
    have hnum : Tendsto (fun k : ℕ ↦ ρ k ^ (n - 1)) atTop (𝓝 1) := by
      have hnum' := hρ_lim.pow (n - 1)
      rwa [one_pow] at hnum'
    have hq := (hnum.div h2 one_ne_zero).mul_const (1 + δ_U)
    have hq' := hq.sub_const 1
    rw [div_one, one_mul, add_sub_cancel_left] at hq'
    exact hq'
  let rhs : ℕ → ℝ := fun k ↦
    (volume.real (G k) / ωₙ) * B_fn (max (δ_ub k) 0) + 2 * (1 / ((k : ℝ) + 1)) / ωₙ
  have hB_cont : Continuous B_fn :=
    ((continuous_const.mul Real.continuous_sqrt).add
      (continuous_const.mul continuous_id)).const_mul 2
  have hrhs_lim : Tendsto rhs atTop (𝓝 (B_fn δ_U)) := by
    have hmax : Tendsto (fun k ↦ B_fn (max (δ_ub k) 0)) atTop (𝓝 (B_fn δ_U)) := by
      have hmax0 : Tendsto (fun k ↦ max (δ_ub k) 0) atTop (𝓝 (max δ_U 0)) :=
        hδ_ub_lim.max tendsto_const_nhds
      rw [max_eq_left hδ_nonneg] at hmax0
      exact (hB_cont.tendsto δ_U).comp hmax0
    have hfirst := (hG_vol_tendsto.div_const ωₙ).mul hmax
    have hsecond : Tendsto (fun k : ℕ ↦ 2 * (1 / ((k : ℝ) + 1)) / ωₙ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (h1.const_mul 2).div_const ωₙ
      rwa [mul_zero, zero_div] at h2
    have hsum := hfirst.add hsecond
    rw [div_self hω_pos.ne', one_mul, add_zero] at hsum
    exact hsum
  refine ge_of_tendsto hrhs_lim ?_
  have hrad_lt : R₀ + 1 / 4 < R := by dsimp [R]; linarith
  have hρ_rad : Tendsto (fun k ↦ ρ k * (R₀ + 1 / 4)) atTop (𝓝 (R₀ + 1 / 4)) := by
    simpa only [one_mul] using hρ_lim.mul_const (R₀ + 1 / 4)
  filter_upwards [hG_vol_tendsto.eventually (lt_mem_nhds hω_pos),
    hρ_rad.eventually (gt_mem_nhds hrad_lt)] with k hGk_pos hrad_k
  have hGk_lt : volume (G k) < ⊤ :=
    (measure_mono (hG_sub k)).trans_lt (isCompact_closedBall 0 (R₀ + 1 / 4)).measure_lt_top
  have hGk_pos' : 0 < volume (G k) := by
    by_contra h0
    have h0' : volume (G k) = 0 := le_antisymm (not_lt.1 h0) zero_le
    rw [measureReal_def, h0', ENNReal.toReal_zero] at hGk_pos
    exact hGk_pos.false
  have hρ_pos : 0 < ρ k := Real.rpow_pos_of_pos (div_pos hω_pos hGk_pos) _
  let F := ρ k • G k
  have hF_open : IsOpen F := (hG_open k).smul₀ hρ_pos.ne'
  have hF_vol : volume F = volume (Metric.ball (0 : Euc n) 1) := by
    have hreal : (ρ k) ^ n = ωₙ / volume.real (G k) := by
      rw [← Real.rpow_natCast (ρ k) n]
      dsimp only [ρ]
      rw [← Real.rpow_mul (div_pos hω_pos hGk_pos).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [Measure.addHaar_smul volume (ρ k) (G k), finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hρ_pos n), hreal, ← ENNReal.ofReal_toReal hGk_lt.ne, ← measureReal_def,
      ← ENNReal.ofReal_mul (div_pos hω_pos hGk_pos).le, div_mul_cancel₀ _ hGk_pos.ne',
      show ENNReal.ofReal ωₙ = volume (Metric.ball (0 : Euc n) 1) by
        dsimp only [ωₙ]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
  have hF_sub : F ⊆ Metric.ball 0 R := by
    rintro y ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hG_sub k hx))
      hρ_pos.le).trans_lt hrad_k
  have hden_pos : 0 < 1 - 2 / ((k : ℝ) + 5) := by
    have : 2 / ((k : ℝ) + 5) ≤ 2 / 5 := by gcongr; linarith
    linarith
  have hF_perim_le : perimeter volume ⊤ F ≤
      ENNReal.ofReal (ρ k ^ (n - 1) / (1 - 2 / ((k : ℝ) + 5))) * perimeter volume ⊤ U := by
    have hsm := perimeter_smul (μ := volume) (V := ⊤) (Ω := ⊤) (s := G k) hρ_pos.ne'
      (mapsTo_univ _ _) (mapsTo_univ _ _)
    rw [finrank_euclideanSpace_fin, abs_of_pos hρ_pos] at hsm
    rw [hsm]
    refine (mul_le_mul_right (hG_perim k) _).trans_eq ?_
    rw [div_eq_mul_inv (perimeter volume ⊤ U), div_eq_mul_inv (ρ k ^ (n - 1)),
      ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _), ENNReal.ofReal_inv_of_pos hden_pos]
    ring
  have hF_perim_lt : perimeter volume ⊤ F < ⊤ :=
    hF_perim_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_perim)
  have hF_est := fraenkelAsymmetry_le_of_isOpen_subset_ball hn hF_open hF_vol hR hF_sub hF_perim_lt
  have hδF_le : (perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1 ≤ δ_ub k := by
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU_perim.ne)
      hF_perim_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
    have hPU_eq : (perimeter volume ⊤ U).toReal = (n : ℝ) * ωₙ * (1 + δ_U) := by
      dsimp only [δ_U]; field_simp [hn_pos.ne', hω_pos.ne']; ring
    rw [hPU_eq] at hreal
    dsimp only [δ_ub]
    rw [sub_le_sub_iff_right, div_le_iff₀ (mul_pos hn_pos hω_pos)]
    linarith
  have hBF_le : B_fn ((perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1) ≤
      B_fn (max (δ_ub k) 0) := by
    have hle : (perimeter volume ⊤ F).toReal / ((n : ℝ) * ωₙ) - 1 ≤ max (δ_ub k) 0 :=
      hδF_le.trans (le_max_left _ 0)
    dsimp only [B_fn]
    gcongr
  have hα_FG : fraenkelAsymmetry volume (G k) = fraenkelAsymmetry volume F := by
    dsimp only [F]; exact (fraenkelAsymmetry_smul volume hρ_pos.ne' (G k)).symm
  have htr := fraenkelAsymmetry_le_add_of_symmDiff hn1 hU_meas
    (hG_open k).measurableSet.nullMeasurableSet hU_pos hU_lt.ne hGk_pos' hGk_lt.ne
  have hsd_le : volume.real (U ∆ G k) ≤ 1 / ((k : ℝ) + 1) := by
    rw [symmDiff_comm, measureReal_def]
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 / ((k : ℝ) + 1))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hG_sd k)
  rw [hU_real, hα_FG] at htr
  have hαU_le : fraenkelAsymmetry volume U ≤
      (volume.real (G k) / ωₙ) * fraenkelAsymmetry volume F + 2 * (1 / ((k : ℝ) + 1)) / ωₙ := by
    refine le_of_mul_le_mul_left ?_ hω_pos
    calc ωₙ * fraenkelAsymmetry volume U
        ≤ volume.real (G k) * fraenkelAsymmetry volume F + 2 * volume.real (U ∆ G k) := htr
      _ ≤ volume.real (G k) * fraenkelAsymmetry volume F + 2 * (1 / ((k : ℝ) + 1)) := by
          gcongr
      _ = ωₙ * ((volume.real (G k) / ωₙ) * fraenkelAsymmetry volume F +
            2 * (1 / ((k : ℝ) + 1)) / ωₙ) := by
          field_simp [hω_pos.ne']
  exact hαU_le.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hF_est.2.trans hBF_le) (div_nonneg hGk_pos.le hω_pos.le)) le_rfl)

/-! ### 3. Pure real-algebraic verification of the dimensional constant `γ_n` -/

private lemma fmp_case2_ht_le_δ {n : ℕ} (hn : 2 ≤ n) (hn5 : n < 5)
    {δ t : ℝ} (hδ0 : 0 ≤ δ) (ht_pow : t ≤ 2 * (n : ℝ) *
      (2 * δ / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) ^ ((n : ℝ) / ((n : ℝ) - 1)))
    (hδ_num_γ : δ < 4 * (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2) /
      (181 * (n : ℝ) ^ 7)) :
    t ≤ 3 / 4 * δ := by
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hγ_lt1 : γ < 1 := two_sub_two_rpow_lt_one hn
  have hinv_γ : 1 / γ ≤ (n : ℝ) := one_div_two_sub_two_rpow_le_natCast hn
  have hγ_32_lt1 : γ ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt1 (by norm_num)
  have hδ_num : δ < 4 / (181 * (n : ℝ) ^ 7) :=
    hδ_num_γ.trans (div_lt_div_of_pos_right (by linarith only [hγ_32_lt1]) (by positivity))
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · have hγ_ge : (1 / 2 : ℝ) ≤ γ := by
      have h := inv_natCast_le_two_sub_two_rpow (n := 2) (by decide)
      dsimp only [γ]; push_cast at h ⊢; norm_num at h ⊢; exact h
    push_cast at ht_pow hδ_num
    rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num, Real.rpow_two] at ht_pow
    have hδ_lt2 : δ < 1 / 5792 := hδ_num.trans_eq (by norm_num)
    have h1 : t ≤ (16 * δ / γ ^ 2) * δ := ht_pow.trans_eq (by ring_nf)
    have h2 : 16 * δ / γ ^ 2 ≤ 3 / 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hγ_pos)]
      calc 16 * δ ≤ 16 * (1 / 5792) := by gcongr
        _ ≤ 3 / 4 * (1 / 2 : ℝ) ^ 2 := by norm_num
        _ ≤ 3 / 4 * γ ^ 2 := by gcongr
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hδ0)
  · have hexp : ((3 : ℝ) / ((3 : ℝ) - 1)) = 1 + 1 / 2 := by norm_num
    push_cast at ht_pow hδ_num_γ
    rw [hexp, Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow] at ht_pow
    have hinv3 : 1 / γ ≤ 3 := by simpa using hinv_γ
    have hγ_32_le : γ ^ ((3 : ℝ) / 2) ≤ γ :=
      (Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt1.le
        (by norm_num : (1 : ℝ) ≤ 3 / 2)).trans_eq (Real.rpow_one γ)
    have hδγ : δ < 4 * γ / 395847 := by
      refine hδ_num_γ.trans_le ?_
      calc 4 * γ ^ ((3 : ℝ) / 2) / (181 * (3 : ℝ) ^ 7)
          ≤ 4 * γ / (181 * (3 : ℝ) ^ 7) := by gcongr
        _ = 4 * γ / 395847 := by norm_num
    have hsub : 2 * δ / γ < 1 / 40000 := by
      calc 2 * δ / γ < 2 * (4 * γ / 395847) / γ := by gcongr
        _ = 8 / 395847 := by field_simp [hγ_pos.ne']; norm_num
        _ < 1 / 40000 := by norm_num
    have hsq : Real.sqrt (2 * δ / γ) < 1 / 200 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hsub.trans_eq (by norm_num)
    have h1 : 12 / γ * Real.sqrt (2 * δ / γ) ≤ 3 / 4 :=
      calc 12 / γ * Real.sqrt (2 * δ / γ) = 12 * (1 / γ) * Real.sqrt (2 * δ / γ) := by ring
        _ ≤ 12 * 3 * (1 / 200) := by gcongr
        _ ≤ 3 / 4 := by norm_num
    have h2 : t ≤ (12 / γ * Real.sqrt (2 * δ / γ)) * δ := ht_pow.trans_eq (by ring)
    exact h2.trans (mul_le_mul_of_nonneg_right h1 hδ0)
  · have hexp : ((4 : ℝ) / ((4 : ℝ) - 1)) = 1 + 1 / 3 := by norm_num
    push_cast at ht_pow hδ_num_γ
    rw [hexp, Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),
      Real.rpow_one] at ht_pow
    have hγ_half4 : γ < 1 / 2 := two_sub_two_rpow_lt_half (by decide)
    have hγ_gt310 : (3 / 10 : ℝ) < γ := by
      have hpow4 : (2 : ℝ) ^ (((4 : ℝ) - 1) / (4 : ℝ)) < 17 / 10 := by
        refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        norm_num
      dsimp only [γ]; push_cast; linarith only [hpow4]
    have hrtγ : Real.sqrt γ < 3 / 4 := by
      rw [Real.sqrt_lt' (by norm_num)]
      exact hγ_half4.trans (by norm_num)
    have hγ32_rew : γ ^ ((3 : ℝ) / 2) = γ * Real.sqrt γ := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hγ_pos, Real.rpow_one,
        Real.sqrt_eq_rpow]
    rw [hγ32_rew] at hδ_num_γ
    have hδ_296 : δ < 4 * (γ * Real.sqrt γ) / 2965504 :=
      hδ_num_γ.trans_eq (by norm_num)
    have hsub : 2 * δ / γ < 1 / 78 ^ 3 := by
      have h1 : δ < 4 * (γ * (3 / 4)) / 2965504 :=
        hδ_296.trans (div_lt_div_of_pos_right (by gcongr) (by positivity))
      have h2 : δ / γ < 3 / 2965504 := by
        rw [div_lt_iff₀ hγ_pos]
        calc δ < 3 * γ / 2965504 := by linarith only [h1]
          _ = (3 / 2965504) * γ := by ring
      calc 2 * δ / γ = 2 * (δ / γ) := by ring
        _ < 2 * (3 / 2965504) := by gcongr
        _ < 1 / 78 ^ 3 := by norm_num
    have hcb : (2 * δ / γ) ^ ((1 : ℝ) / 3) < 1 / 78 := by
      have h1 : (2 * δ / γ) ^ ((1 : ℝ) / 3) < (1 / 78 ^ 3 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_lt_rpow (by positivity) hsub (by norm_num)
      refine h1.trans_eq ?_
      rw [show (1 / 78 ^ 3 : ℝ) = (1 / 78 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h1 : 16 / γ * (2 * δ / γ) ^ ((1 : ℝ) / 3) ≤ 3 / 4 :=
      calc 16 / γ * (2 * δ / γ) ^ ((1 : ℝ) / 3)
          ≤ 16 / (3 / 10) * (1 / 78) := by gcongr
        _ ≤ 3 / 4 := by norm_num
    have h2 : t ≤ (16 / γ * (2 * δ / γ) ^ ((1 : ℝ) / 3)) * δ := ht_pow.trans_eq (by ring)
    exact h2.trans (mul_le_mul_of_nonneg_right h1 hδ0)

private lemma fmp_case2_lt5_bound {n : ℕ} (hn : 2 ≤ n) (hn5 : n < 5)
    {δ α t : ℝ} (hδ0 : 0 ≤ δ) (hα0 : 0 ≤ α)
    (ht_pow : t ≤ 2 * (n : ℝ) * (2 * δ / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) ^
      ((n : ℝ) / ((n : ℝ) - 1)))
    (hδ_num_γ : δ < 4 * (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2) /
      (181 * (n : ℝ) ^ 7))
    (hδU_nonneg : 0 ≤ (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1)
    (hδU_le : (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1 ≤ 2 * t + δ + 2 * t * δ)
    (hα_le :
      let γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
      let R : ℝ := 4 * Real.sqrt (2 * (n : ℝ)) / γ + 1
      let δ_U : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
      α ≤ 4 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_U) +
        ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
          (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_U)) :
    α ^ 2 ≤ fmpIsoperimetricConst n * δ := by
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  set R : ℝ := 4 * Real.sqrt (2 * (n : ℝ)) / γ + 1
  set δ_U : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hγ_lt1 : γ < 1 := two_sub_two_rpow_lt_one hn
  have hinv_γ : 1 / γ ≤ (n : ℝ) := one_div_two_sub_two_rpow_le_natCast hn
  have hfmp_eq : fmpIsoperimetricConst n = 181 * (n : ℝ) ^ 7 / γ ^ ((3 : ℝ) / 2) :=
    fmpIsoperimetricConst_def n
  have hγ_32_lt1 : γ ^ ((3 : ℝ) / 2) < 1 := Real.rpow_lt_one hγ_pos.le hγ_lt1 (by norm_num)
  have hδ_num : δ < 4 / (181 * (n : ℝ) ^ 7) :=
    hδ_num_γ.trans (div_lt_div_of_pos_right (by linarith only [hγ_32_lt1]) (by positivity))
  have hR_le : R ≤ 7 * Real.sqrt n / γ := by
    have hrt2 : Real.sqrt (2 * (n : ℝ)) ≤ 3 / 2 * Real.sqrt n := by
      rw [Real.sqrt_mul zero_le_two]
      have h2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg n)
    have h1_le : 1 ≤ Real.sqrt n / γ := by
      rw [one_le_div hγ_pos]
      exact hγ_lt1.le.trans (Real.le_sqrt_of_sq_le (by linarith only [hn2]))
    calc R = 4 * Real.sqrt (2 * (n : ℝ)) / γ + 1 := rfl
      _ ≤ 4 * (3 / 2 * Real.sqrt n) / γ + Real.sqrt n / γ := by gcongr
      _ = 7 * Real.sqrt n / γ := by ring
  have hn_52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * Real.sqrt n := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hn_32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hrt_n : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith only [hn2])
  have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have h1_le_rtγ : 1 ≤ Real.sqrt n / γ := by
    rw [one_le_div hγ_pos]; exact hγ_lt1.le.trans hrt_n
  have hR1 : R + 1 ≤ 8 * Real.sqrt n / γ :=
    calc R + 1 ≤ 7 * Real.sqrt n / γ + Real.sqrt n / γ := add_le_add hR_le h1_le_rtγ
      _ = 8 * Real.sqrt n / γ := by ring
  have hR2 : R + 2 ≤ 9 * Real.sqrt n / γ :=
    calc R + 2 = (R + 1) + 1 := by ring
      _ ≤ 8 * Real.sqrt n / γ + Real.sqrt n / γ := add_le_add hR1 h1_le_rtγ
      _ = 9 * Real.sqrt n / γ := by ring
  have hClin_le : (2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
      (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ) ≤
      35 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
    have hA : 2 * (n : ℝ) ^ 2 * (R + 2) / γ ≤ 18 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      rw [hn_52]
      calc 2 * (n : ℝ) ^ 2 * (R + 2) / γ
          ≤ 2 * (n : ℝ) ^ 2 * (9 * Real.sqrt n / γ) / γ := by gcongr
        _ = 18 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by ring_nf
    have hB : 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) / γ ≤
        1.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      rw [hn_32, hn_52]
      have h1 : 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt n) ≤ 1.5 * ((n : ℝ) ^ 2 * Real.sqrt n) :=
        calc 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt n)
            ≤ 2 * (3 / 2) * ((n : ℝ) * Real.sqrt n) := by gcongr
          _ = 3 * ((n : ℝ) * Real.sqrt n) := by ring
          _ = (1.5 * 2) * ((n : ℝ) * Real.sqrt n) := by ring
          _ ≤ (1.5 * (n : ℝ)) * ((n : ℝ) * Real.sqrt n) := by gcongr
          _ = 1.5 * ((n : ℝ) ^ 2 * Real.sqrt n) := by ring
      calc 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt n) / γ
          ≤ 1.5 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ := div_le_div_of_nonneg_right h1 hγ_pos.le
        _ ≤ 1.5 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv (b := γ ^ 2)]
            gcongr; nlinarith only [hγ_pos, hγ_lt1]
    have hC : (Real.sqrt 2 + 1) * (n : ℝ) ≤ 1.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      rw [hn_52]
      have h1 : (Real.sqrt 2 + 1) * (n : ℝ) ≤ 1.5 * ((n : ℝ) ^ 2 * Real.sqrt n) :=
        calc (Real.sqrt 2 + 1) * (n : ℝ)
            ≤ (3 / 2 + 1) * (n : ℝ) := by gcongr
          _ ≤ (1.5 * 2) * (n : ℝ) * 1 := by linarith only [hn_pos]
          _ ≤ (1.5 * (n : ℝ)) * (n : ℝ) * Real.sqrt n := by gcongr
          _ = 1.5 * ((n : ℝ) ^ 2 * Real.sqrt n) := by ring
      refine h1.trans ((le_div_iff₀ (sq_pos_of_pos hγ_pos)).2 ?_)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ_pos.le hγ_lt1.le)
    have hD : 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ) ≤
        14 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      have h1 : Real.sqrt n + 1 ≤ 2 * Real.sqrt n := by linarith only [hrt_n]
      have h2 : 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ) ≤
          2 * (2 * Real.sqrt n) * (8 * Real.sqrt n / γ) * (n : ℝ) := by gcongr
      have h3 : 2 * (2 * Real.sqrt n) * (8 * Real.sqrt n / γ) * (n : ℝ) =
          32 * (n : ℝ) ^ 2 / γ := by
        have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
        calc 2 * (2 * Real.sqrt n) * (8 * Real.sqrt n / γ) * (n : ℝ)
            = 32 * (Real.sqrt n * Real.sqrt n) * (n : ℝ) / γ := by ring
          _ = 32 * (n : ℝ) ^ 2 / γ := by rw [this]; ring
      have h32 : 32 * (n : ℝ) ^ 2 / γ ≤ 14 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
        rw [hn_52]
        have hγ_rt : γ ≤ 14 / 32 * Real.sqrt n := by
          rcases eq_or_lt_of_le hn with rfl | hn3
          · have hsqrt2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
              rw [Real.lt_sqrt (by norm_num)]; norm_num
            have hγ_2 : γ < 3 / 5 := by
              have h1 : (2 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = Real.sqrt 2 := by
                rw [Real.sqrt_eq_rpow]; norm_num
              dsimp only [γ]; push_cast; rw [h1]; linarith only [hsqrt2]
            linarith only [hγ_2, hsqrt2]
          · have hγ_half : γ < 1 / 2 := two_sub_two_rpow_lt_half hn3
            have hn3' : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn3
            have hrt3 : 3 / 2 ≤ Real.sqrt n :=
              Real.le_sqrt_of_sq_le (by norm_num; linarith only [hn3'])
            linarith only [hγ_half, hrt3]
        calc 32 * (n : ℝ) ^ 2 / γ
            = (32 * γ) * (n : ℝ) ^ 2 / γ ^ 2 := by field_simp [hγ_pos.ne']
          _ ≤ (32 * (14 / 32 * Real.sqrt n)) * (n : ℝ) ^ 2 / γ ^ 2 := by gcongr
          _ = 14 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by ring
      exact h2.trans (h3.trans_le h32)
    rw [add_div]
    linarith only [hA, hB, hC, hD, show (18 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 +
        1.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 +
        1.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 +
        14 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 =
        35 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 by ring]
  have hcsqrt_le : 4 * (n : ℝ) / γ + 2 * (n : ℝ) ≤ 26 / 5 * (n : ℝ) / γ := by
    have hγ_35 : γ < 3 / 5 := by
      rcases eq_or_lt_of_le hn with rfl | hn3
      · have hsqrt2 : (7 : ℝ) / 5 < Real.sqrt 2 := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num
        have h1 : (2 : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) = Real.sqrt 2 := by
          rw [Real.sqrt_eq_rpow]; norm_num
        dsimp only [γ]; push_cast; rw [h1]; linarith only [hsqrt2]
      · exact (two_sub_two_rpow_lt_half hn3).trans (by norm_num)
    have h2_le : 2 * (n : ℝ) ≤ 6 / 5 * (n : ℝ) / γ :=
      calc 2 * (n : ℝ) = (2 * γ) * (n : ℝ) / γ := by field_simp [hγ_pos.ne']
        _ ≤ (2 * (3 / 5)) * (n : ℝ) / γ := by gcongr
        _ = 6 / 5 * (n : ℝ) / γ := by ring
    linarith only [h2_le, show 4 * (n : ℝ) / γ + 6 / 5 * (n : ℝ) / γ = 26 / 5 * (n : ℝ) / γ by ring]
  have ht_le_δ : t ≤ 3 / 4 * δ := fmp_case2_ht_le_δ hn hn5 hδ0 ht_pow hδ_num_γ
  have hδ_lt_third : δ < 1 / 3 :=
    calc δ < 4 / (181 * (n : ℝ) ^ 7) := hδ_num
      _ ≤ 4 / (181 * (2 : ℝ) ^ 7) := by gcongr
      _ < 1 / 3 := by norm_num
  have hδU_3δ : δ_U ≤ 3 * δ :=
    calc δ_U ≤ 2 * t + δ + 2 * t * δ := hδU_le
      _ ≤ 2 * (3 / 4 * δ) + δ + 2 * (3 / 4 * δ) * (1 / 3) := by gcongr
      _ = 3 * δ := by ring
  have hδU_lt : δ_U < 12 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7) := by
    calc δ_U ≤ 3 * δ := hδU_3δ
      _ < 3 * (4 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7)) := by gcongr
      _ = 12 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7) := by ring
  have h_sqrt_δU : Real.sqrt δ_U ≤ 13 / 50 * γ ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((7 : ℝ) / 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h_g_sq : (γ ^ ((3 : ℝ) / 4)) ^ (2 : ℕ) = γ ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]; norm_num
    have h_n_sq : ((n : ℝ) ^ ((7 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    calc δ_U ≤ 12 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7) := hδU_lt.le
      _ ≤ (169 / 2500) * γ ^ ((3 : ℝ) / 2) / (n : ℝ) ^ 7 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc 12 * γ ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 7
              = 12 * (γ ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 7) := by ring
            _ ≤ (169 / 2500 * 181) * (γ ^ ((3 : ℝ) / 2) * (n : ℝ) ^ 7) :=
                mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 169 / 2500 * γ ^ ((3 : ℝ) / 2) * (181 * (n : ℝ) ^ 7) := by ring
      _ = (13 / 50 * γ ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((7 : ℝ) / 2)) ^ 2 := by
          rw [div_pow, mul_pow, h_g_sq, h_n_sq]; norm_num
  have hclin_err : (35 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) * Real.sqrt δ_U ≤
      14 / 5 * (n : ℝ) / γ := by
    have h_exp_n : (n : ℝ) ^ ((5 : ℝ) / 2) / (n : ℝ) ^ ((7 : ℝ) / 2) = (n : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]
      norm_num [Real.rpow_neg_one]
    have h_exp_γ : γ ^ ((3 : ℝ) / 4) / γ ^ 2 = γ ^ (-(5 : ℝ) / 4) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast γ 2, ← Real.rpow_neg hγ_pos.le,
        ← Real.rpow_add hγ_pos]
      norm_num
    have h_γ_14 : γ ^ (-(1 : ℝ) / 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : γ⁻¹ ≤ n := by simpa only [one_div] using hinv_γ
      have h2 := Real.rpow_le_rpow (inv_nonneg.2 hγ_pos.le) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le] at h2
      simpa only [neg_div] using h2
    have h_γ_54 : γ ^ (-(5 : ℝ) / 4) = γ ^ (-(1 : ℝ) / 4) / γ := by
      rw [div_eq_mul_inv (γ ^ (-(1 : ℝ) / 4)) γ, ← Real.rpow_neg_one γ, ← Real.rpow_add hγ_pos]
      congr 1; norm_num
    have hn_74 : (13 / 4 : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 4) := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hn_pos.le]
      norm_num
      have : (2 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hn2 7
      linarith only [this]
    have h_n14 : (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 4) ≤ 4 / 13 * (n : ℝ) := by
      have h_eq : (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 4) = (n : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
        calc (n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 4)
            = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_neg_one]
          _ = (n : ℝ) ^ (1 + -((7 : ℝ) / 4)) := by
              rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          _ = (n : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ := by
              rw [Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]
      rw [h_eq]
      have hinv : ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ 4 / 13 :=
        (inv_anti₀ (by norm_num) hn_74).trans_eq (by norm_num)
      calc (n : ℝ) * ((n : ℝ) ^ ((7 : ℝ) / 4))⁻¹ ≤ (n : ℝ) * (4 / 13) := by gcongr
        _ = 4 / 13 * (n : ℝ) := by ring
    calc (35 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) * Real.sqrt δ_U
        ≤ (35 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) *
            (13 / 50 * γ ^ ((3 : ℝ) / 4) / (n : ℝ) ^ ((7 : ℝ) / 2)) := by gcongr
      _ = (35 * (13 / 50)) * ((n : ℝ) ^ ((5 : ℝ) / 2) / (n : ℝ) ^ ((7 : ℝ) / 2)) *
            (γ ^ ((3 : ℝ) / 4) / γ ^ 2) := by ring
      _ = (91 / 10) * (n : ℝ)⁻¹ * (γ ^ (-(1 : ℝ) / 4) / γ) := by
          rw [h_exp_n, h_exp_γ, h_γ_54]; ring
      _ ≤ (91 / 10) * (n : ℝ)⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 4) / γ) := by gcongr
      _ = (91 / 10) * ((n : ℝ)⁻¹ * (n : ℝ) ^ ((1 : ℝ) / 4)) / γ := by ring
      _ ≤ (91 / 10) * (4 / 13 * (n : ℝ)) / γ := by gcongr
      _ = 14 / 5 * (n : ℝ) / γ := by ring
  have hα_8 : α ≤ 32 * (n : ℝ) / γ * Real.sqrt δ_U := by
    have h1 : (4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_U +
        ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
          (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_U =
        ((4 * (n : ℝ) / γ + 2 * (n : ℝ)) +
          ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
            (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) *
            Real.sqrt δ_U) * Real.sqrt δ_U := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hδU_nonneg]
      ring
    dsimp only at hα_le
    rw [h1] at hα_le
    have h2 : (4 * (n : ℝ) / γ + 2 * (n : ℝ)) +
        ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
          (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) *
          Real.sqrt δ_U ≤ 8 * (n : ℝ) / γ := by
      calc _ ≤ 26 / 5 * (n : ℝ) / γ + (35 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) * Real.sqrt δ_U :=
            add_le_add hcsqrt_le (mul_le_mul_of_nonneg_right hClin_le (Real.sqrt_nonneg _))
        _ ≤ 26 / 5 * (n : ℝ) / γ + 14 / 5 * (n : ℝ) / γ := add_le_add le_rfl hclin_err
        _ = 8 * (n : ℝ) / γ := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg δ_U)
    exact hα_le.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring))
  have hα_sq : α ^ 2 ≤ 3072 * (n : ℝ) ^ 2 / γ ^ 2 * δ := by
    have h1 : α ^ 2 ≤ (32 * (n : ℝ) / γ * Real.sqrt δ_U) ^ 2 :=
      pow_le_pow_left₀ hα0 hα_8 2
    rw [mul_pow, Real.sq_sqrt hδU_nonneg] at h1
    calc α ^ 2 ≤ (32 * (n : ℝ) / γ) ^ 2 * δ_U := h1
      _ ≤ (32 * (n : ℝ) / γ) ^ 2 * (3 * δ) := by gcongr
      _ = 3072 * (n : ℝ) ^ 2 / γ ^ 2 * δ := by ring_nf
  have hinvγ_12 : γ ^ (-(1 : ℝ) / 2) ≤ Real.sqrt n := by
    have h1 : γ⁻¹ ≤ n := by simpa only [one_div] using hinv_γ
    have h2 := Real.rpow_le_rpow (inv_nonneg.2 hγ_pos.le) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le, ← Real.sqrt_eq_rpow] at h2
    simpa only [neg_div] using h2
  have hcoef_le : 3072 * (n : ℝ) ^ 2 / γ ^ 2 ≤ fmpIsoperimetricConst n := by
    rw [hfmp_eq, le_div_iff₀ (Real.rpow_pos_of_pos hγ_pos _)]
    have hγ_split : γ ^ ((3 : ℝ) / 2) / γ ^ 2 = γ ^ (-(1 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast γ 2, ← Real.rpow_neg hγ_pos.le,
        ← Real.rpow_add hγ_pos]
      norm_num
    have hpow_cmp : 3072 * (n : ℝ) ^ 2 * Real.sqrt n ≤ 181 * (n : ℝ) ^ 7 := by
      have hrt2 : (3072 : ℝ) ^ 2 ≤ (181 * (n : ℝ) ^ 4) ^ 2 * (n : ℝ) := by
        have hn4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 :=
          (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 4).trans_eq' (by norm_num)
        calc (3072 : ℝ) ^ 2 ≤ (181 * 16) ^ 2 * 2 := by norm_num
          _ ≤ (181 * (n : ℝ) ^ 4) ^ 2 * (n : ℝ) := by gcongr
      have hrt : 3072 ≤ 181 * (n : ℝ) ^ 4 * Real.sqrt n := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt hn_pos.le]; exact hrt2
      calc 3072 * (n : ℝ) ^ 2 * Real.sqrt n
          ≤ (181 * (n : ℝ) ^ 4 * Real.sqrt n) * (n : ℝ) ^ 2 * Real.sqrt n := by gcongr
        _ = 181 * (n : ℝ) ^ 6 * (Real.sqrt n * Real.sqrt n) := by ring
        _ = 181 * (n : ℝ) ^ 7 := by rw [Real.mul_self_sqrt hn_pos.le]; ring
    calc 3072 * (n : ℝ) ^ 2 / γ ^ 2 * γ ^ ((3 : ℝ) / 2)
        = 3072 * (n : ℝ) ^ 2 * (γ ^ ((3 : ℝ) / 2) / γ ^ 2) := by ring
      _ = 3072 * (n : ℝ) ^ 2 * γ ^ (-(1 : ℝ) / 2) := by rw [hγ_split]
      _ ≤ 3072 * (n : ℝ) ^ 2 * Real.sqrt n := by gcongr
      _ ≤ 181 * (n : ℝ) ^ 7 := hpow_cmp
  exact hα_sq.trans (mul_le_mul_of_nonneg_right hcoef_le hδ0)

private lemma fmp_case2_ge5_bound {n : ℕ} (hn5 : 5 ≤ n)
    {δ α t : ℝ} (hδ0 : 0 ≤ δ) (hα0 : 0 ≤ α) (ht_half : t < 1 / 2)
    (ht_lin : t ≤ 4 * (n : ℝ) * δ / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))))
    (hδ_num_γ : δ < 4 * (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ ((3 : ℝ) / 2) /
      (181 * (n : ℝ) ^ 7))
    (hδU_nonneg : 0 ≤ (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1)
    (hδU_le : (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1 ≤ 2 * t + δ + 2 * t * δ)
    (hα_le :
      let γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
      let R : ℝ := 4 * Real.sqrt (2 * (n : ℝ)) / γ + 1
      let δ_U : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
      α ≤ 4 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_U) +
        ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
          (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_U)) :
    α ^ 2 ≤ fmpIsoperimetricConst n * δ := by
  have hn : 2 ≤ n := by omega
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  set R : ℝ := 4 * Real.sqrt (2 * (n : ℝ)) / γ + 1
  set δ_U : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn5' : (5 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn5
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have hγ_lt1 : γ < 1 := two_sub_two_rpow_lt_one hn
  have hγ_half : γ < 1 / 2 := two_sub_two_rpow_lt_half (by omega)
  have hinv_γ : 1 / γ ≤ (n : ℝ) := one_div_two_sub_two_rpow_le_natCast hn
  have hfmp_eq : fmpIsoperimetricConst n = 181 * (n : ℝ) ^ 7 / γ ^ ((3 : ℝ) / 2) :=
    fmpIsoperimetricConst_def n
  have hinvγ_32 : γ ^ (-(3 : ℝ) / 2) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : γ⁻¹ ≤ n := by simpa only [one_div] using hinv_γ
    have h2 := Real.rpow_le_rpow (inv_nonneg.2 hγ_pos.le) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le] at h2
    simpa only [neg_div] using h2
  have hn_52 : (n : ℝ) ^ ((5 : ℝ) / 2) = (n : ℝ) ^ 2 * Real.sqrt n := by
    rw [show ((5 : ℝ) / 2) = 2 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_two,
      Real.sqrt_eq_rpow]
  have hn_32 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hn_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hrt5 : 2 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith only [hn5'])
  have hClin_20 : (2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
      (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ) ≤
      20 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
    have hrt2' : Real.sqrt (2 * (n : ℝ)) ≤ 3 / 2 * Real.sqrt n := by
      rw [Real.sqrt_mul zero_le_two]
      exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg n)
    have hA : 2 * (n : ℝ) ^ 2 * (R + 2) / γ ≤ 13.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      have h3_le : 3 ≤ 0.75 * Real.sqrt n / γ := by
        rw [le_div_iff₀ hγ_pos]
        calc 3 * γ ≤ 3 * (1 / 2) := by gcongr
          _ = 0.75 * 2 := by norm_num
          _ ≤ 0.75 * Real.sqrt n := by gcongr
      have hR2' : R + 2 ≤ 6.75 * Real.sqrt n / γ :=
        calc R + 2 = 4 * Real.sqrt (2 * (n : ℝ)) / γ + 3 := by dsimp only [R]; ring
          _ ≤ 4 * (3 / 2 * Real.sqrt n) / γ + 0.75 * Real.sqrt n / γ := by gcongr
          _ = 6.75 * Real.sqrt n / γ := by ring
      rw [hn_52]
      calc 2 * (n : ℝ) ^ 2 * (R + 2) / γ
          ≤ 2 * (n : ℝ) ^ 2 * (6.75 * Real.sqrt n / γ) / γ := by gcongr
        _ = 13.5 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by ring_nf
    have hB : 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2) / γ ≤
        0.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      rw [hn_32, hn_52]
      have h1 : 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt n) ≤
          (3 / 5) * ((n : ℝ) ^ 2 * Real.sqrt n) :=
        calc 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt n)
            ≤ 2 * (3 / 2) * ((n : ℝ) * Real.sqrt n) := by gcongr
          _ = (3 / 5) * (5 * ((n : ℝ) * Real.sqrt n)) := by ring
          _ ≤ (3 / 5) * ((n : ℝ) * ((n : ℝ) * Real.sqrt n)) := by gcongr
          _ = (3 / 5) * ((n : ℝ) ^ 2 * Real.sqrt n) := by ring
      calc 2 * Real.sqrt 2 * ((n : ℝ) * Real.sqrt n) / γ
          ≤ (3 / 5) * ((n : ℝ) ^ 2 * Real.sqrt n) / γ := div_le_div_of_nonneg_right h1 hγ_pos.le
        _ = ((3 / 5) * γ) * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by field_simp [hγ_pos.ne']
        _ ≤ ((3 / 5) * (1 / 2)) * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by gcongr
        _ ≤ 0.5 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by gcongr; norm_num
    have hC : (Real.sqrt 2 + 1) * (n : ℝ) ≤ 0.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      rw [hn_52]
      have h1 : (Real.sqrt 2 + 1) * (n : ℝ) ≤ 0.5 * ((n : ℝ) ^ 2 * Real.sqrt n) :=
        calc (Real.sqrt 2 + 1) * (n : ℝ) ≤ (3 / 2 + 1) * (n : ℝ) := by gcongr
          _ = (0.5 * 5) * (n : ℝ) * 1 := by ring
          _ ≤ (0.5 * (n : ℝ)) * (n : ℝ) * Real.sqrt n := by
              gcongr; linarith only [hrt5]
          _ = 0.5 * ((n : ℝ) ^ 2 * Real.sqrt n) := by ring
      refine h1.trans ((le_div_iff₀ (sq_pos_of_pos hγ_pos)).2 ?_)
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hγ_pos.le hγ_lt1.le)
    have hD : 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ) ≤
        5.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 := by
      have h1 : Real.sqrt n + 1 ≤ 3 / 2 * Real.sqrt n := by linarith only [hrt5]
      have h2_le : 2 ≤ 0.5 * Real.sqrt n / γ := by
        rw [le_div_iff₀ hγ_pos]
        calc 2 * γ ≤ 2 * (1 / 2) := by gcongr
          _ = 0.5 * 2 := by norm_num
          _ ≤ 0.5 * Real.sqrt n := by gcongr
      have hR1' : R + 1 ≤ 6.5 * Real.sqrt n / γ :=
        calc R + 1 = 4 * Real.sqrt (2 * (n : ℝ)) / γ + 2 := by dsimp only [R]; ring
          _ ≤ 4 * (3 / 2 * Real.sqrt n) / γ + 0.5 * Real.sqrt n / γ := by gcongr
          _ = 6.5 * Real.sqrt n / γ := by ring
      have h2 : 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ) ≤
          2 * (3 / 2 * Real.sqrt n) * (6.5 * Real.sqrt n / γ) * (n : ℝ) := by gcongr
      have h3 : 2 * (3 / 2 * Real.sqrt n) * (6.5 * Real.sqrt n / γ) * (n : ℝ) =
          19.5 * (n : ℝ) ^ 2 / γ := by
        have : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
        calc 2 * (3 / 2 * Real.sqrt n) * (6.5 * Real.sqrt n / γ) * (n : ℝ)
            = 19.5 * (Real.sqrt n * Real.sqrt n) * (n : ℝ) / γ := by ring
          _ = 19.5 * (n : ℝ) ^ 2 / γ := by rw [this]; ring
      rw [hn_52]
      have h4 : 19.5 * (n : ℝ) ^ 2 / γ ≤ 5.5 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 :=
        calc 19.5 * (n : ℝ) ^ 2 / γ
            = (19.5 * γ) * (n : ℝ) ^ 2 / γ ^ 2 := by field_simp [hγ_pos.ne']
          _ ≤ (19.5 * (1 / 2)) * (n : ℝ) ^ 2 / γ ^ 2 := by gcongr
          _ = 9.75 * (n : ℝ) ^ 2 * 1 / γ ^ 2 := by ring
          _ ≤ (5.5 * 2) * (n : ℝ) ^ 2 * 1 / γ ^ 2 := by gcongr; norm_num
          _ ≤ 5.5 * (n : ℝ) ^ 2 * Real.sqrt n / γ ^ 2 := by
              have : 5.5 * 2 * (n : ℝ) ^ 2 * 1 = 5.5 * (n : ℝ) ^ 2 * 2 := by ring
              rw [this]; gcongr
          _ = 5.5 * ((n : ℝ) ^ 2 * Real.sqrt n) / γ ^ 2 := by ring
      exact h2.trans (h3.trans_le h4)
    rw [add_div]
    linarith only [hA, hB, hC, hD, show (13.5 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 +
        0.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 +
        0.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 +
        5.5 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 =
        20 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2 by ring]
  have hc_sqrt5 : 4 * (n : ℝ) / γ + 2 * (n : ℝ) ≤ 5 * (n : ℝ) / γ := by
    have h2_le : 2 * (n : ℝ) ≤ (n : ℝ) / γ :=
      calc 2 * (n : ℝ) = (2 * γ) * (n : ℝ) / γ := by field_simp [hγ_pos.ne']
        _ ≤ (2 * (1 / 2)) * (n : ℝ) / γ := by gcongr
        _ = (n : ℝ) / γ := by ring
    linarith only [h2_le, show 4 * (n : ℝ) / γ + (n : ℝ) / γ = 5 * (n : ℝ) / γ by ring]
  have hδU_85 : δ_U ≤ 8.5 * (n : ℝ) * δ / γ := by
    have ht_half' : 2 * t ≤ 1 := by linarith only [ht_half]
    have h2δ : 2 * δ ≤ 0.5 * (n : ℝ) * δ / γ :=
      calc 2 * δ = (2 * γ) * δ / γ := by field_simp [hγ_pos.ne']
        _ ≤ (2 * (1 / 2)) * δ / γ := by gcongr
        _ = 1 * δ / γ := by ring
        _ ≤ (0.5 * (n : ℝ)) * δ / γ := by gcongr; linarith only [hn5']
        _ = 0.5 * (n : ℝ) * δ / γ := by ring
    calc δ_U ≤ 2 * t + δ + 2 * t * δ := hδU_le
      _ ≤ 2 * t + δ + 1 * δ := by gcongr
      _ = 2 * t + 2 * δ := by ring
      _ ≤ 8 * (n : ℝ) * δ / γ + 0.5 * (n : ℝ) * δ / γ :=
          add_le_add (by linarith only [ht_lin,
            show 2 * (4 * (n : ℝ) * δ / γ) = 8 * (n : ℝ) * δ / γ by ring]) h2δ
      _ = 8.5 * (n : ℝ) * δ / γ := by ring
  have hδU_lt : δ_U < 1 / 5 * γ ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 6 := by
    have h1 : 8.5 * (n : ℝ) * δ / γ <
        8.5 * (n : ℝ) * (4 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7)) / γ := by gcongr
    have h2 : 8.5 * (n : ℝ) * (4 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7)) / γ =
        (34 / 181) * γ ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 6 := by
      have hγ_sub : γ ^ ((3 : ℝ) / 2) / γ = γ ^ ((1 : ℝ) / 2) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one γ, ← Real.rpow_add hγ_pos]; norm_num
      calc _ = (34 / 181) * (γ ^ ((3 : ℝ) / 2) / γ) / (n : ℝ) ^ 6 := by
            field_simp [hn_pos.ne', hγ_pos.ne']; ring
        _ = _ := by rw [hγ_sub]
    have h3 : (34 / 181 : ℝ) * γ ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 6 <
        1 / 5 * γ ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 6 :=
      div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by norm_num) (Real.rpow_pos_of_pos hγ_pos _)) (by positivity)
    exact hδU_85.trans_lt (h1.trans_eq h2 |>.trans h3)
  have h_sqrt_δU : Real.sqrt δ_U ≤ 1 / 2 * γ ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 3 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h_g_sq : (γ ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = γ ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]; norm_num
    calc δ_U ≤ 1 / 5 * γ ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 6 := hδU_lt.le
      _ ≤ 1 / 4 * γ ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 6 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hγ_pos.le _))
            (by positivity)
      _ = (1 / 2 * γ ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 3) ^ 2 := by
          rw [div_pow, mul_pow, h_g_sq]; ring
  have hclin_err : (20 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) * Real.sqrt δ_U ≤
      10 / 3 * (n : ℝ) / γ := by
    have h_exp_n : (n : ℝ) ^ ((5 : ℝ) / 2) / (n : ℝ) ^ 3 = (n : ℝ) ^ (-(1 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_neg hn_pos.le,
        ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have h_exp_γ : γ ^ ((1 : ℝ) / 4) / γ ^ 2 = γ ^ (-(3 : ℝ) / 4) / γ := by
      rw [div_eq_mul_inv (γ ^ ((1 : ℝ) / 4)) (γ ^ 2), div_eq_mul_inv (γ ^ (-(3 : ℝ) / 4)) γ,
        ← Real.rpow_neg_one γ, ← Real.rpow_natCast γ 2, ← Real.rpow_neg hγ_pos.le,
        ← Real.rpow_add hγ_pos, ← Real.rpow_add hγ_pos]
      congr 1; norm_num
    have h_γ_34 : γ ^ (-(3 : ℝ) / 4) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
      have h1 : γ⁻¹ ≤ n := by simpa only [one_div] using hinv_γ
      have h2 := Real.rpow_le_rpow (inv_nonneg.2 hγ_pos.le) h1 (by norm_num : (0 : ℝ) ≤ 3 / 4)
      rw [Real.inv_rpow hγ_pos.le, ← Real.rpow_neg hγ_pos.le] at h2
      simpa only [neg_div] using h2
    have h_n14 : (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 4) = (n : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hn_pos]; congr 1; norm_num
    have h_n_third : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ (n : ℝ) / 3 := by
      refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 4, ← Real.rpow_mul hn_pos.le]
      norm_num
      have h3 : (125 : ℝ) ≤ (n : ℝ) ^ 3 :=
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hn5' 3).trans_eq' (by norm_num)
      calc (n : ℝ) = 1 * (n : ℝ) := by ring
        _ ≤ 125 / 81 * (n : ℝ) := by gcongr; norm_num
        _ ≤ (n : ℝ) ^ 3 / 81 * (n : ℝ) := by gcongr
        _ = (n : ℝ) ^ 4 / 81 := by ring
        _ = ((n : ℝ) / 3) ^ 4 := by ring
    calc (20 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) * Real.sqrt δ_U
        ≤ (20 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) *
            (1 / 2 * γ ^ ((1 : ℝ) / 4) / (n : ℝ) ^ 3) := by gcongr
      _ = 10 * ((n : ℝ) ^ ((5 : ℝ) / 2) / (n : ℝ) ^ 3) * (γ ^ ((1 : ℝ) / 4) / γ ^ 2) := by ring
      _ = 10 * (n : ℝ) ^ (-(1 : ℝ) / 2) * γ ^ (-(3 : ℝ) / 4) / γ := by
          rw [h_exp_n, h_exp_γ]; ring
      _ ≤ 10 * (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 4) / γ := by gcongr
      _ = 10 * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 4)) / γ := by ring
      _ = 10 * (n : ℝ) ^ ((1 : ℝ) / 4) / γ := by rw [h_n14]
      _ ≤ 10 * ((n : ℝ) / 3) / γ := by gcongr
      _ = 10 / 3 * (n : ℝ) / γ := by ring
  have hα_253 : α ≤ 100 / 3 * (n : ℝ) / γ * Real.sqrt δ_U := by
    have h1 : (4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_U +
        ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
          (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_U =
        ((4 * (n : ℝ) / γ + 2 * (n : ℝ)) +
          ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
            (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) *
            Real.sqrt δ_U) * Real.sqrt δ_U := by
      conv_lhs => rhs; rw [← Real.mul_self_sqrt hδU_nonneg]
      ring
    dsimp only at hα_le
    rw [h1] at hα_le
    have h2 : (4 * (n : ℝ) / γ + 2 * (n : ℝ)) +
        ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
          (Real.sqrt 2 + 1) * (n : ℝ) + 2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) *
          Real.sqrt δ_U ≤ 25 / 3 * (n : ℝ) / γ := by
      calc _ ≤ 5 * (n : ℝ) / γ + (20 * (n : ℝ) ^ ((5 : ℝ) / 2) / γ ^ 2) * Real.sqrt δ_U :=
            add_le_add hc_sqrt5 (mul_le_mul_of_nonneg_right hClin_20 (Real.sqrt_nonneg _))
        _ ≤ 5 * (n : ℝ) / γ + 10 / 3 * (n : ℝ) / γ := add_le_add le_rfl hclin_err
        _ = 25 / 3 * (n : ℝ) / γ := by ring
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg δ_U)
    exact hα_le.trans ((mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq (by ring))
  have hα_sq : α ^ 2 ≤ 85000 / 9 * (n : ℝ) ^ 3 / γ ^ 3 * δ := by
    have h1 : α ^ 2 ≤ (100 / 3 * (n : ℝ) / γ * Real.sqrt δ_U) ^ 2 :=
      pow_le_pow_left₀ hα0 hα_253 2
    rw [mul_pow, Real.sq_sqrt hδU_nonneg] at h1
    calc α ^ 2 ≤ (100 / 3 * (n : ℝ) / γ) ^ 2 * δ_U := h1
      _ ≤ (100 / 3 * (n : ℝ) / γ) ^ 2 * (8.5 * (n : ℝ) * δ / γ) := by gcongr
      _ = 85000 / 9 * (n : ℝ) ^ 3 / γ ^ 3 * δ := by ring_nf
  have hcoef_le : 85000 / 9 * (n : ℝ) ^ 3 / γ ^ 3 ≤ fmpIsoperimetricConst n := by
    rw [hfmp_eq, le_div_iff₀ (Real.rpow_pos_of_pos hγ_pos _)]
    have hγ_split : γ ^ ((3 : ℝ) / 2) / γ ^ 3 = γ ^ (-(3 : ℝ) / 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_natCast γ 3, ← Real.rpow_neg hγ_pos.le,
        ← Real.rpow_add hγ_pos]; congr 1; norm_num
    have hpow_cmp : 85000 / 9 * (n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2) ≤ 181 * (n : ℝ) ^ 7 := by
      have h9445 : (9445 : ℝ) ≤ 181 * (n : ℝ) ^ ((5 : ℝ) / 2) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul hn_pos.le]
        norm_num
        have h55 : (5 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn5' 5
        linarith only [h55]
      have hn_92 : (n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((5 : ℝ) / 2) =
          (n : ℝ) ^ 7 := by
        rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos,
          ← Real.rpow_natCast (n : ℝ) 7]
        congr 1; norm_num
      calc 85000 / 9 * (n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2)
          ≤ 9445 * ((n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
            rw [mul_assoc (85000 / 9 : ℝ)]; gcongr; norm_num
        _ ≤ (181 * (n : ℝ) ^ ((5 : ℝ) / 2)) * ((n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
            gcongr
        _ = 181 * (n : ℝ) ^ 7 := by rw [← hn_92]; ring
    calc 85000 / 9 * (n : ℝ) ^ 3 / γ ^ 3 * γ ^ ((3 : ℝ) / 2)
        = 85000 / 9 * (n : ℝ) ^ 3 * (γ ^ ((3 : ℝ) / 2) / γ ^ 3) := by ring
      _ = 85000 / 9 * (n : ℝ) ^ 3 * γ ^ (-(3 : ℝ) / 2) := by rw [hγ_split]
      _ ≤ 85000 / 9 * (n : ℝ) ^ 3 * (n : ℝ) ^ ((3 : ℝ) / 2) := by gcongr
      _ ≤ 181 * (n : ℝ) ^ 7 := hpow_cmp
  exact hα_sq.trans (mul_le_mul_of_nonneg_right hcoef_le hδ0)

private lemma fmp_case2_algebraic_bound {n : ℕ} (hn : 2 ≤ n)
    {δ α t : ℝ} (hδ0 : 0 ≤ δ) (hδ_lt : δ < 4 / fmpIsoperimetricConst n)
    (hα0 : 0 ≤ α) (hα2 : α < 2) (ht0 : 0 ≤ t) (ht_le_α : t ≤ α / 4)
    (ht_pow : t ≤ 2 * (n : ℝ) * (2 * δ / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ)))) ^
      ((n : ℝ) / ((n : ℝ) - 1)))
    (ht_lin : t ≤ 4 * (n : ℝ) * δ / (2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))))
    (hα_bound :
      let γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
      let R : ℝ := 4 * Real.sqrt (2 * (n : ℝ)) / γ + 1
      let δ_U : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
      0 ≤ δ_U ∧
        α ≤ 4 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_U) +
          ((2 * (n : ℝ) ^ 2 * (R + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
            (Real.sqrt 2 + 1) * (n : ℝ) +
            2 * (Real.sqrt n + 1) * (R + 1) * (n : ℝ)) * δ_U)) :
    α ^ 2 / fmpIsoperimetricConst n ≤ δ := by
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  set δ_U : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
  have ht_half : t < 1 / 2 := by linarith only [ht_le_α, hα2]
  have h1mt_pos : 0 < 1 - t := by linarith only [ht_half]
  have hσ_le : (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) ≤ 1 + 2 * t := by
    have hexp_ge : -1 ≤ -(((n : ℝ) - 1) / (n : ℝ)) := by
      rw [neg_le_neg_iff]; exact (div_le_one hn_pos).2 (by linarith only)
    have h1 : (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) ≤ (1 - t) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h1mt_pos (by linarith only [ht0]) hexp_ge
    rw [Real.rpow_neg_one] at h1
    refine h1.trans ?_
    rw [← one_div, div_le_iff₀ h1mt_pos]
    nlinarith only [ht0, ht_half]
  have hδU_le : δ_U ≤ 2 * t + δ + 2 * t * δ := by
    dsimp only [δ_U]; nlinarith only [hσ_le, hδ0]
  have hfmp_eq : fmpIsoperimetricConst n = 181 * (n : ℝ) ^ 7 / γ ^ ((3 : ℝ) / 2) :=
    fmpIsoperimetricConst_def n
  have hfmp_pos : 0 < fmpIsoperimetricConst n := fmpIsoperimetricConst_pos hn
  have hδ_num_γ : δ < 4 * γ ^ ((3 : ℝ) / 2) / (181 * (n : ℝ) ^ 7) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 : δ * fmpIsoperimetricConst n < 4 := (lt_div_iff₀ hfmp_pos).1 hδ_lt
    rw [hfmp_eq] at h1
    calc δ * (181 * (n : ℝ) ^ 7) =
          (δ * (181 * (n : ℝ) ^ 7 / γ ^ ((3 : ℝ) / 2))) * γ ^ ((3 : ℝ) / 2) := by
            field_simp [Real.rpow_pos_of_pos hγ_pos _ |>.ne']
      _ < 4 * γ ^ ((3 : ℝ) / 2) := by gcongr
  rw [div_le_iff₀ hfmp_pos]
  rcases Nat.lt_or_ge n 5 with hn5 | hn5
  · exact (fmp_case2_lt5_bound hn hn5 hδ0 hα0 ht_pow hδ_num_γ hα_bound.1 hδU_le
      hα_bound.2).trans_eq (mul_comm _ _)
  · exact (fmp_case2_ge5_bound hn5 hδ0 hα0 ht_half ht_lin hδ_num_γ hα_bound.1 hδU_le
      hα_bound.2).trans_eq (mul_comm _ _)

/-! ### 4. Main theorem and convenience corollaries -/

private lemma quantitativeIsoperimetricFMP_unit_ball {n : ℕ} (hn : 2 ≤ n)
    {s : Set (Euc n)} (hs : NullMeasurableSet s volume)
    (hvol : volume s = volume (Metric.ball (0 : Euc n) 1))
    (hP : perimeter volume ⊤ s < ⊤) :
    let ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
    let δ : ℝ := (perimeter volume ⊤ s).toReal / ((n : ℝ) * ωₙ) - 1
    fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n ≤ δ := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
  have hE_nontriv : Nontrivial (Euc n) :=
    Module.finrank_pos_iff.1 (by rw [finrank_euclideanSpace_fin]; exact hn1)
  dsimp only
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  set δ : ℝ := (perimeter volume ⊤ s).toReal / ((n : ℝ) * ωₙ) - 1
  set γ : ℝ := 2 - (2 : ℝ) ^ (((n : ℝ) - 1) / (n : ℝ))
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hs_pos : 0 < volume s := hvol ▸ Metric.measure_ball_pos volume 0 zero_lt_one
  have hs_lt : volume s < ⊤ := hvol.trans_lt measure_ball_lt_top
  have hs_real : volume.real s = ωₙ := by simp only [ωₙ, measureReal_def, hvol]
  have hδ0 : 0 ≤ δ := by
    have hiso := hs.mul_volume_real_rpow_mul_le_perimeter_toReal hs_lt.ne hs_pos.ne' hP.ne
    rw [finrank_euclideanSpace_fin, hs_real] at hiso
    have hprod : ωₙ ^ (n : ℝ)⁻¹ * ωₙ ^ (1 - (n : ℝ)⁻¹) = ωₙ := by
      rw [← Real.rpow_add hω_pos, add_sub_cancel, Real.rpow_one]
    rw [mul_assoc, hprod] at hiso
    exact sub_nonneg.2 ((one_le_div (mul_pos hn_pos hω_pos)).2 hiso)
  have hα0 : 0 ≤ fraenkelAsymmetry volume s := fraenkelAsymmetry_nonneg volume s
  have hα2 : fraenkelAsymmetry volume s < 2 := fraenkelAsymmetry_lt_two volume hs hs_pos hs_lt.ne
  by_cases hbig : 4 / fmpIsoperimetricConst n ≤ δ
  · have hsq : fraenkelAsymmetry volume s ^ 2 ≤ 4 := by nlinarith
    exact (div_le_div_of_nonneg_right hsq (fmpIsoperimetricConst_pos hn).le).trans hbig
  · push Not at hbig
    have hγ_pos : 0 < γ := two_sub_two_rpow_pos hn
    have h2δ_le_γ : 2 * δ ≤ γ := by
      have hfmp_gt : 181 * (n : ℝ) ^ 7 < fmpIsoperimetricConst n := by
        rw [fmpIsoperimetricConst_def, lt_div_iff₀ (Real.rpow_pos_of_pos hγ_pos _)]
        have hlt1 : γ ^ ((3 : ℝ) / 2) < 1 :=
          Real.rpow_lt_one hγ_pos.le (two_sub_two_rpow_lt_one hn) (by norm_num)
        nlinarith [show (0 : ℝ) < 181 * (n : ℝ) ^ 7 by positivity]
      have hinv : 1 / γ ≤ (n : ℝ) := one_div_two_sub_two_rpow_le_natCast hn
      have h8 : 8 / (181 * (n : ℝ) ^ 7) ≤ γ := by
        have h1 : (n : ℝ)⁻¹ ≤ γ := inv_natCast_le_two_sub_two_rpow hn
        have h2 : 8 / (181 * (n : ℝ) ^ 7) ≤ (n : ℝ)⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hn_pos]
          have : (2 : ℝ) ^ 6 ≤ (n : ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hn2 6
          nlinarith
        exact h2.trans h1
      have hδ_lt : 2 * δ < 8 / (181 * (n : ℝ) ^ 7) := by
        have h1 := hbig.trans (div_lt_div_of_pos_left (by norm_num) (by positivity) hfmp_gt)
        calc 2 * δ < 2 * (4 / (181 * (n : ℝ) ^ 7)) := by linarith
          _ = 8 / (181 * (n : ℝ) ^ 7) := by ring
      exact hδ_lt.le.trans h8
    obtain ⟨m, hs₀⟩ := exists_cube_truncation hn hs hvol hP h2δ_le_γ
    dsimp only at hs₀
    rcases hs₀ with ⟨hs₀_sub, hs₀_meas, _, hs₀_norm, hs₀_perim, hs₀_pow, hs₀_lin⟩
    let s₀ : Set (Euc n) := s ∩ {x : Euc n | ∀ i : Fin n, |x i - m i| ≤ 4 / γ}
    set t : ℝ := volume.real (s \ s₀) / ωₙ
    have ht0 : 0 ≤ t := div_nonneg measureReal_nonneg hω_pos.le
    by_cases hcase : fraenkelAsymmetry volume s / 4 < t
    · have hα_lt : fraenkelAsymmetry volume s < 4 * t := by linarith
      have ht_le : t ≤ 4 * (n : ℝ) * δ / γ := by
        rw [div_le_iff₀ hω_pos]
        exact hs₀_lin.trans_eq (by ring)
      have hα_sq : fraenkelAsymmetry volume s ^ 2 ≤ 32 * (n : ℝ) * δ / γ := by
        have h1 : fraenkelAsymmetry volume s ^ 2 ≤ 2 * fraenkelAsymmetry volume s := by nlinarith
        have h2 : 2 * fraenkelAsymmetry volume s ≤ 32 * (n : ℝ) * δ / γ := by
          calc 2 * fraenkelAsymmetry volume s ≤ 2 * (4 * t) := by linarith
            _ ≤ 2 * (4 * (4 * (n : ℝ) * δ / γ)) := by gcongr
            _ = 32 * (n : ℝ) * δ / γ := by ring
        exact h1.trans h2
      have h32_le : 32 * (n : ℝ) / γ ≤ fmpIsoperimetricConst n := by
        have hinv : 1 / γ ≤ (n : ℝ) := one_div_two_sub_two_rpow_le_natCast hn
        have hfmp_gt : 181 * (n : ℝ) ^ 7 ≤ fmpIsoperimetricConst n := by
          rw [fmpIsoperimetricConst_def, le_div_iff₀ (Real.rpow_pos_of_pos hγ_pos _)]
          have hlt1 : γ ^ ((3 : ℝ) / 2) ≤ 1 :=
            (Real.rpow_lt_one hγ_pos.le (two_sub_two_rpow_lt_one hn) (by norm_num)).le
          nlinarith [show (0 : ℝ) < 181 * (n : ℝ) ^ 7 by positivity]
        calc 32 * (n : ℝ) / γ = 32 * (n : ℝ) * (1 / γ) := by ring
          _ ≤ 32 * (n : ℝ) * (n : ℝ) := by gcongr
          _ ≤ 181 * (n : ℝ) ^ 7 := by
              have : (2 : ℝ) ^ 5 ≤ (n : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hn2 5
              nlinarith [sq_nonneg (n : ℝ)]
          _ ≤ fmpIsoperimetricConst n := hfmp_gt
      rw [div_le_iff₀ (fmpIsoperimetricConst_pos hn)]
      exact hα_sq.trans ((by ring : 32 * (n : ℝ) * δ / γ = (32 * (n : ℝ) / γ) * δ) ▸
        (mul_le_mul_of_nonneg_right h32_le hδ0).trans_eq (mul_comm _ _))
    · push Not at hcase
      have ht_half : t < 1 / 2 := by linarith
      have hs₀_real : volume.real s₀ = ωₙ * (1 - t) := by
        have hs₀_lt : volume s₀ < ⊤ := (measure_mono hs₀_sub).trans_lt hs_lt
        have hdiff := measure_sdiff hs₀_sub hs₀_meas hs₀_lt.ne
        have hreal_diff : volume.real (s \ s₀) = volume.real s - volume.real s₀ := by
          change (volume (s \ s₀)).toReal = (volume s).toReal - (volume s₀).toReal
          rw [hdiff, ENNReal.toReal_sub_of_le (measure_mono hs₀_sub) hs_lt.ne]
        rw [hs_real] at hreal_diff
        have htw : volume.real (s \ s₀) = ωₙ * t := by
          dsimp only [t]; field_simp [hω_pos.ne']
        linarith
      have hs₀_real_pos : 0 < volume.real s₀ := by
        rw [hs₀_real]; exact mul_pos hω_pos (by linarith)
      have hs₀_pos : 0 < volume s₀ := by
        by_contra h0
        have h0' : volume s₀ = 0 := le_antisymm (not_lt.1 h0) zero_le
        rw [measureReal_def, h0', ENNReal.toReal_zero] at hs₀_real_pos
        exact hs₀_real_pos.false
      have hα_s₀ : fraenkelAsymmetry volume s ≤ 2 * fraenkelAsymmetry volume s₀ := by
        have hdiv : volume.real (s \ s₀) / volume.real s ≤ fraenkelAsymmetry volume s / 4 := by
          rwa [hs_real]
        linarith [fraenkelAsymmetry_le_of_subset volume hs₀_sub hs₀_meas hs₀_pos hs_lt.ne hdiv]
      set T : ℝ := 4 / γ
      let B₀ : Set (Euc n) := Metric.closedBall m (Real.sqrt n * T)
      let s₀' : Set (Euc n) := toMeasurable volume s₀ ∩ B₀
      have hs₀'_meas : MeasurableSet s₀' :=
        (measurableSet_toMeasurable volume s₀).inter measurableSet_closedBall
      have hs₀'_ae : s₀' =ᵐ[volume] s₀ :=
        hs₀_meas.toMeasurable_ae_eq.mono fun x hx ↦
          ⟨fun ⟨h1, _⟩ ↦ hx.1 h1,
            fun hx0 ↦ ⟨hx.2 hx0, mem_closedBall_iff_norm.2 (hs₀_norm x hx0)⟩⟩
      have hs₀'_vol : volume s₀' = volume s₀ := measure_congr hs₀'_ae
      have hs₀'_real : volume.real s₀' = volume.real s₀ := by simp only [measureReal_def, hs₀'_vol]
      have hs₀'_perim : perimeter volume ⊤ s₀' = perimeter volume ⊤ s₀ :=
        perimeter_congr_ae (by simpa using hs₀'_ae)
      have hs₀'_α : fraenkelAsymmetry volume s₀' = fraenkelAsymmetry volume s₀ :=
        fraenkelAsymmetry_congr_ae hs₀'_ae
      set σ : ℝ := (ωₙ / volume.real s₀) ^ (n : ℝ)⁻¹
      have hσ_pos : 0 < σ := Real.rpow_pos_of_pos (div_pos hω_pos hs₀_real_pos) _
      let s₁ : Set (Euc n) := (-m) +ᵥ s₀'
      let U : Set (Euc n) := σ • s₁
      have hs₁_meas : MeasurableSet s₁ := hs₀'_meas.const_vadd (-m)
      have hU_meas : NullMeasurableSet U volume := (hs₁_meas.const_smul₀ σ).nullMeasurableSet
      have hs₁_vol : volume s₁ = volume s₀ := by rw [measure_vadd, hs₀'_vol]
      have hs₀_lt : volume s₀ < ⊤ := (measure_mono hs₀_sub).trans_lt hs_lt
      have hU_vol : volume U = volume (Metric.ball (0 : Euc n) 1) := by
        have hpow : σ ^ n = ωₙ / volume.real s₀ := by
          rw [← Real.rpow_natCast σ n]
          dsimp only [σ]
          rw [← Real.rpow_mul (div_pos hω_pos hs₀_real_pos).le, inv_mul_cancel₀ hn_pos.ne',
            Real.rpow_one]
        rw [Measure.addHaar_smul volume σ s₁, finrank_euclideanSpace_fin,
          abs_of_pos (pow_pos hσ_pos n), hpow, hs₁_vol, ← ENNReal.ofReal_toReal hs₀_lt.ne,
          ← measureReal_def, ← ENNReal.ofReal_mul (div_pos hω_pos hs₀_real_pos).le,
          div_mul_cancel₀ _ hs₀_real_pos.ne',
          show ENNReal.ofReal ωₙ = volume (Metric.ball (0 : Euc n) 1) by
            dsimp only [ωₙ]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
      have hU_α : fraenkelAsymmetry volume U = fraenkelAsymmetry volume s₀ := by
        dsimp only [U, s₁]
        rw [fraenkelAsymmetry_smul volume hσ_pos.ne', fraenkelAsymmetry_translate, hs₀'_α]
      have hσ_le_rt2 : σ ≤ Real.sqrt 2 := by
        have hratio : ωₙ / volume.real s₀ ≤ 2 := by
          rw [hs₀_real, div_le_iff₀ (mul_pos hω_pos (by linarith))]; nlinarith
        have h1 : σ ≤ (2 : ℝ) ^ (n : ℝ)⁻¹ :=
          Real.rpow_le_rpow (div_pos hω_pos hs₀_real_pos).le hratio (by positivity)
        have h2 : (2 : ℝ) ^ (n : ℝ)⁻¹ ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (by rw [one_div]; exact inv_anti₀ (by norm_num) hn2)
        rw [← Real.sqrt_eq_rpow] at h2
        exact h1.trans h2
      set R₀ : ℝ := 4 * Real.sqrt (2 * (n : ℝ)) / γ
      have hR₀ : 0 ≤ R₀ := by positivity
      have hU_sub : U ⊆ Metric.closedBall 0 R₀ := by
        rintro y ⟨x, ⟨z, hz, rfl⟩, rfl⟩
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hσ_pos]
        dsimp only; rw [vadd_eq_add, neg_add_eq_sub]
        have hz_norm : ‖z - m‖ ≤ Real.sqrt n * T := mem_closedBall_iff_norm.1 hz.2
        calc σ * ‖z - m‖ ≤ Real.sqrt 2 * (Real.sqrt n * T) :=
              mul_le_mul hσ_le_rt2 hz_norm (norm_nonneg _) (Real.sqrt_nonneg 2)
          _ = R₀ := by
              dsimp only [R₀, T]; rw [← mul_assoc, ← Real.sqrt_mul zero_le_two]; ring
      have hU_perim_eq : perimeter volume ⊤ U =
          ENNReal.ofReal (σ ^ (n - 1)) * perimeter volume ⊤ s₀ := by
        have hsm := perimeter_smul (μ := volume) (V := ⊤) (Ω := ⊤) (s := s₁) hσ_pos.ne'
          (mapsTo_univ _ _) (mapsTo_univ _ _)
        rw [finrank_euclideanSpace_fin, abs_of_pos hσ_pos] at hsm
        have htr : perimeter volume ⊤ s₁ = perimeter volume ⊤ s₀' := by
          have h1 := perimeter_preimage_add_right (μ := volume) (V := ⊤) (Ω := ⊤)
            (s := s₀') (h := m) (mapsTo_univ _ _) (mapsTo_univ _ _)
          have hpre : (· + m) ⁻¹' s₀' = s₁ := by
            ext x; simp [s₁, mem_vadd_set_iff_neg_vadd_mem, add_comm]
          rwa [hpre] at h1
        rw [hsm, htr, hs₀'_perim]
      have hU_perim_lt : perimeter volume ⊤ U < ⊤ := by
        rw [hU_perim_eq]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hs₀_perim.trans_lt hP)
      have hU_est := fraenkelAsymmetry_le_of_bounded_unit_ball hn hU_meas hU_vol hR₀ hU_sub
        hU_perim_lt
      dsimp only at hU_est
      set δ_U : ℝ := (perimeter volume ⊤ U).toReal / ((n : ℝ) * ωₙ) - 1
      set δ_rhs : ℝ := (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) * (1 + δ) - 1
      have hσ_rpow : σ ^ (n - 1) = (1 - t) ^ (-(((n : ℝ) - 1) / (n : ℝ))) := by
        have h1mt_pos : 0 < 1 - t := by linarith
        have hrat : ωₙ / volume.real s₀ = (1 - t)⁻¹ := by
          rw [hs₀_real]; field_simp [hω_pos.ne', h1mt_pos.ne']
        rw [← Real.rpow_natCast σ (n - 1)]
        dsimp only [σ]
        rw [hrat, ← Real.rpow_neg_one, ← Real.rpow_mul h1mt_pos.le,
          ← Real.rpow_mul h1mt_pos.le, Nat.cast_pred hn1]
        congr 1; ring
      have hδU_le_rhs : δ_U ≤ δ_rhs := by
        have hreal : (perimeter volume ⊤ U).toReal ≤
            σ ^ (n - 1) * (perimeter volume ⊤ s).toReal := by
          have hle : perimeter volume ⊤ U ≤
              ENNReal.ofReal (σ ^ (n - 1)) * perimeter volume ⊤ s := by
            rw [hU_perim_eq]; gcongr
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP.ne) hle
          rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hσ_pos.le _)] at h1
        have hPs_eq : (perimeter volume ⊤ s).toReal = (n : ℝ) * ωₙ * (1 + δ) := by
          dsimp only [δ]; field_simp [hn_pos.ne', hω_pos.ne']; ring
        rw [hPs_eq, hσ_rpow] at hreal
        dsimp only [δ_U, δ_rhs]
        rw [sub_le_sub_iff_right, div_le_iff₀ (mul_pos hn_pos hω_pos)]
        linarith
      have hα_rhs : fraenkelAsymmetry volume s ≤
          4 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_rhs) +
            ((2 * (n : ℝ) ^ 2 * ((R₀ + 1) + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
              (Real.sqrt 2 + 1) * (n : ℝ) +
              2 * (Real.sqrt n + 1) * ((R₀ + 1) + 1) * (n : ℝ)) * δ_rhs) := by
        have h1 : fraenkelAsymmetry volume s ≤ 2 * fraenkelAsymmetry volume U := by
          rwa [hU_α]
        have h2 : fraenkelAsymmetry volume U ≤
            2 * (((4 * (n : ℝ) / γ + 2 * (n : ℝ)) * Real.sqrt δ_rhs) +
              ((2 * (n : ℝ) ^ 2 * ((R₀ + 1) + 2) + 2 * Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 2)) / γ +
                (Real.sqrt 2 + 1) * (n : ℝ) +
                2 * (Real.sqrt n + 1) * ((R₀ + 1) + 1) * (n : ℝ)) * δ_rhs) := by
          refine hU_est.2.trans ?_
          gcongr
        linarith
      refine fmp_case2_algebraic_bound hn hδ0 hbig hα0 hα2 ht0 hcase ?_ ?_
        ⟨hU_est.1.trans hδU_le_rhs, hα_rhs⟩
      · rw [div_le_iff₀ hω_pos]
        exact hs₀_pow.trans_eq (by ring)
      · rw [div_le_iff₀ hω_pos]
        exact hs₀_lin.trans_eq (by ring)

/-- **Figalli–Maggi–Pratelli quantitative isoperimetric inequality** in every dimension `n ≥ 2`:
every null-measurable set `s ⊆ EuclideanSpace ℝ (Fin n)` of finite volume satisfies
`n ω_n^(1/n) |s|^((n-1)/n) (1 + α(s)^2 / γ_n) ≤ P(s)`, unconditionally under standard Lean axioms.
-/
theorem quantitativeIsoperimetricFMP {n : ℕ} (hn : 2 ≤ n) :
    QuantitativeIsoperimetricFMP n := by
  rw [quantitativeIsoperimetricFMP_iff]
  intro s hs hfin
  rcases eq_or_ne (volume s) 0 with hs0 | hs0
  · have hexp : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
      have hn2 : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
      exact div_pos (by linarith) (by linarith)
    rw [show volume.real s = 0 by simp [measureReal_def, hs0], Real.zero_rpow hexp.ne',
      mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact zero_le
  rcases eq_or_ne (perimeter volume ⊤ s) ⊤ with hP | hP
  · rw [hP]; exact le_top
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  set ωₙ : ℝ := volume.real (Metric.ball (0 : Euc n) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Euc n) zero_lt_one).ne' measure_ball_lt_top.ne
  have hs_pos : 0 < volume.real s := ENNReal.toReal_pos hs0 hfin
  set r_sc : ℝ := (ωₙ / volume.real s) ^ (n : ℝ)⁻¹
  have hr_pos : 0 < r_sc := Real.rpow_pos_of_pos (div_pos hω_pos hs_pos) _
  let s_m : Set (Euc n) := toMeasurable volume s
  have hs_ae : s_m =ᵐ[volume] s := hs.toMeasurable_ae_eq
  have hsm_meas : MeasurableSet s_m := measurableSet_toMeasurable volume s
  have hsm_vol : volume s_m = volume s := measure_toMeasurable s
  have hsm_real : volume.real s_m = volume.real s := by simp only [measureReal_def, hsm_vol]
  have hsm_α : fraenkelAsymmetry volume s_m = fraenkelAsymmetry volume s :=
    fraenkelAsymmetry_congr_ae hs_ae
  have hsm_P : perimeter volume ⊤ s_m = perimeter volume ⊤ s :=
    perimeter_congr_ae (by simpa using hs_ae)
  let s' : Set (Euc n) := r_sc • s_m
  have hs'_meas : NullMeasurableSet s' volume := (hsm_meas.const_smul₀ r_sc).nullMeasurableSet
  have hs'_vol : volume s' = volume (Metric.ball (0 : Euc n) 1) := by
    have hpow : r_sc ^ n = ωₙ / volume.real s := by
      rw [← Real.rpow_natCast r_sc n]
      dsimp only [r_sc]
      rw [← Real.rpow_mul (div_pos hω_pos hs_pos).le, inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [Measure.addHaar_smul volume r_sc s_m, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos hr_pos n), hpow, hsm_vol, ← ENNReal.ofReal_toReal hfin,
      ← measureReal_def, ← ENNReal.ofReal_mul (div_pos hω_pos hs_pos).le,
      div_mul_cancel₀ _ hs_pos.ne',
      show ENNReal.ofReal ωₙ = volume (Metric.ball (0 : Euc n) 1) by
        dsimp only [ωₙ]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]]
  have hs'_α : fraenkelAsymmetry volume s' = fraenkelAsymmetry volume s := by
    dsimp only [s']; rw [fraenkelAsymmetry_smul volume hr_pos.ne', hsm_α]
  have hs'_P : perimeter volume ⊤ s' = ENNReal.ofReal (r_sc ^ (n - 1)) * perimeter volume ⊤ s := by
    have hsm := perimeter_smul (μ := volume) (V := ⊤) (Ω := ⊤) (s := s_m) hr_pos.ne'
      (mapsTo_univ _ _) (mapsTo_univ _ _)
    rw [finrank_euclideanSpace_fin, abs_of_pos hr_pos, hsm_P] at hsm
    exact hsm
  have hs'_P_lt : perimeter volume ⊤ s' < ⊤ := by
    rw [hs'_P]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hP.lt_top
  have hunit := quantitativeIsoperimetricFMP_unit_ball hn hs'_meas hs'_vol hs'_P_lt
  dsimp only at hunit
  rw [hs'_α] at hunit
  have hunit' : (n : ℝ) * ωₙ * (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s').toReal := by
    have h1 : 1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n ≤
        (perimeter volume ⊤ s').toReal / ((n : ℝ) * ωₙ) := by linarith only [hunit]
    exact (le_div_iff₀' (mul_pos hn_pos hω_pos)).1 h1
  have hscale : (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
      r_sc ^ (n - 1) = (n : ℝ) * ωₙ := by
    have hr_rpow : r_sc ^ (n - 1) = (ωₙ / volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [← Real.rpow_natCast r_sc (n - 1)]
      dsimp only [r_sc]
      rw [← Real.rpow_mul (div_pos hω_pos hs_pos).le, Nat.cast_pred hn1]
      congr 1; ring
    have hprod_s : (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (ωₙ / volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) = ωₙ ^ (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [← Real.mul_rpow hs_pos.le (div_pos hω_pos hs_pos).le, mul_div_cancel₀ _ hs_pos.ne']
    have hprod_ω : ωₙ ^ (n : ℝ)⁻¹ * ωₙ ^ (((n : ℝ) - 1) / (n : ℝ)) = ωₙ := by
      rw [← Real.rpow_add hω_pos]
      have : (n : ℝ)⁻¹ + ((n : ℝ) - 1) / (n : ℝ) = 1 := by field_simp [hn_pos.ne']; ring
      rw [this, Real.rpow_one]
    rw [hr_rpow, mul_assoc ((n : ℝ) * ωₙ ^ (n : ℝ)⁻¹), hprod_s, mul_assoc, hprod_ω]
  have hs'_P_real : (perimeter volume ⊤ s').toReal =
      r_sc ^ (n - 1) * (perimeter volume ⊤ s).toReal := by
    rw [hs'_P, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr_pos.le _)]
  rw [hs'_P_real, ← hscale, mul_assoc _ (r_sc ^ (n - 1)), mul_comm (r_sc ^ (n - 1)),
    ← mul_assoc, mul_comm (r_sc ^ (n - 1))] at hunit'
  have hreal_ineq : (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹ * (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
      (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal :=
    le_of_mul_le_mul_right hunit' (pow_pos hr_pos (n - 1))
  exact (ENNReal.ofReal_le_iff_le_toReal hP).2 hreal_ineq

/-- Real-valued form of the Figalli–Maggi–Pratelli quantitative isoperimetric inequality in
dimension `n ≥ 2` for sets of finite perimeter. -/
theorem quantitativeIsoperimetricFMP_toReal {n : ℕ} (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    (hP : perimeter volume ⊤ s ≠ ⊤) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal :=
  (quantitativeIsoperimetricFMP hn).mul_one_add_sq_div_le_perimeter_toReal hs hfin hP

/-- Squared real-valued form of the Figalli–Maggi–Pratelli quantitative isoperimetric inequality in
dimension `n ≥ 2` for sets of finite perimeter. -/
theorem quantitativeIsoperimetricFMP_sq_toReal {n : ℕ} (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    (hP : perimeter volume ⊤ s ≠ ⊤) :
    ((n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
          (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ))) ^ 2 *
        (1 + 2 * fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal ^ 2 :=
  (quantitativeIsoperimetricFMP hn).sq_mul_one_add_two_div_le_perimeter_toReal_sq hn hs hfin hP

end PaperLib.Geometry.MeasureTheory

namespace PaperLib.Geometry.MeasureTheory.NullMeasurableSet

open _root_.MeasureTheory TauCeti
open scoped ENNReal

/-- Dot-notation real-valued form of the Figalli–Maggi–Pratelli quantitative isoperimetric
inequality in dimension `n ≥ 2` for sets of finite perimeter. -/
theorem mul_one_add_sq_div_le_perimeter_toReal {n : ℕ} (hn : 2 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : NullMeasurableSet s volume) (hfin : volume s ≠ ⊤)
    (hP : perimeter volume ⊤ s ≠ ⊤) :
    (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ ((n : ℝ)⁻¹) *
        (volume.real s) ^ (((n : ℝ) - 1) / (n : ℝ)) *
        (1 + fraenkelAsymmetry volume s ^ 2 / fmpIsoperimetricConst n) ≤
      (perimeter volume ⊤ s).toReal :=
  quantitativeIsoperimetricFMP_toReal hn hs hfin hP

end PaperLib.Geometry.MeasureTheory.NullMeasurableSet

