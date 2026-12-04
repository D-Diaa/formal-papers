/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelHemisphere
import TauCeti.MeasureTheory.Integral.Gehring

/-!
# Gehring `B_{2+ε}` Reverse Hölder Upgrade for Smooth Star Domains

This file applies `TauCeti.exists_setLAverage_rpow_add_le` in the coordinate hemisphere charts of
`CostabelHemisphere` to upgrade the `B₂` reverse Hölder inequalities of `CostabelReverseHolder` to
uniform `B_{2 + ε₀}` reverse Hölder inequalities:

* `MeasureTheory.exists_hemiBdryMap_poissonKernel_gehring`: local `B_{2 + ε₀}` inequality in chart
  coordinates for `D.poissonKernel x` when `x` stays uniformly separated from the chart ball.
* `MeasureTheory.exists_hemiBdryMap_poissonKernel_zero_gehring`: all-scales `B_{2 + ε₀}` inequality
  in chart coordinates for `D.poissonKernel 0`.
* `MeasureTheory.exists_poissonKernel_reverseHolder_gehring`: boundary-ball `B_{2 + ε₀}` reverse
  Hölder inequality for `D.poissonKernel x` on `D.surfaceMeasure` balls `ball Q₀ r`.
-/

namespace MeasureTheory

public section

open Metric Set Real Filter
open scoped Topology ENNReal NNReal InnerProductSpace
open InnerProductSpace

/-! ## Section 4: Unified Chart `B₂` Transfer and Gehring `B_{2+ε}` Upgrades -/

private lemma volume_euclid2_ball (y : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball y r) =
      ENNReal.ofReal (r ^ 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [Measure.addHaar_ball volume y hr.le, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (sq_nonneg r), Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- Exact universal `B₂` constant in hemisphere chart coordinates derived from a boundary `B₂`
constant `C_B2`. -/
private noncomputable def chartB2Const (rMin rMax M C_B2 : ℝ) : ℝ :=
  let L_hi : ℝ := 8 * M + 8 * rMax
  let c : ℝ := rMin / (8 * L_hi)
  let N : ℕ := (2 * (Nat.ceil (4 / c) + 1) + 1) ^ 2
  let J_lo : ℝ := rMin ^ 3 / rMax
  let J_hi : ℝ := 3 * rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  let c_lo : ℝ := surfaceLowerConst rMin rMax M
  let ω₂ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  16 * (N : ℝ) * C_B2 * J_hi ^ 2 * ω₂ / (J_lo * c_lo * (rMin / 8) ^ 2)

private lemma chartB2Const_pos {rMin rMax M C_B2 : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) (hCB2 : 0 < C_B2) :
    0 < chartB2Const rMin rMax M C_B2 := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  have hω₂ : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hclo : 0 < surfaceLowerConst rMin rMax M := surfaceLowerConst_pos hrMin hrMax hM
  have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hN : (0 : ℝ) < ((2 * (Nat.ceil (4 / (rMin / (8 * (8 * M + 8 * rMax)))) + 1) + 1) ^ 2 : ℕ) :=
    by positivity
  dsimp only [chartB2Const]
  positivity

/-- Transfer a local boundary `B₂` reverse Hölder inequality to the pullback
`g u = ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u))` on a chart ball `ball y ρ`. -/
private lemma laverage_hemiBdryMap_sq_le_of_local_b2
    (D : SmoothStarDomain) (idx : Fin 3 × Bool) {x : Euclid3} (hx : x ∈ D.openSet)
    {C_B2 : ℝ} (hCB2 : 0 < C_B2)
    {y : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ball y (2 * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20))
    (hb2 : ∀ y_i ∈ ball y ρ,
      ∫ Q in ball (D.hemiBdryMap idx y_i) ((D.rMin / 8) * ρ),
          (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
        C_B2 * (D.surfaceMeasure.real (ball (D.hemiBdryMap idx y_i) ((D.rMin / 8) * ρ)))⁻¹ *
          (D.harmonicMeasure x (ball (D.hemiBdryMap idx y_i) ((D.rMin / 8) * ρ))).toReal ^ 2) :
    ⨍⁻ u in ball y ρ,
        ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u)) ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (chartB2Const D.rMin D.rMax D.M C_B2) *
        (⨍⁻ u in ball y (2 * ρ),
          ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u)) ∂volume) ^ (2 : ℝ) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u))
  set L_hi : ℝ := 8 * D.M + 8 * D.rMax
  have hLhi_pos : 0 < L_hi := by positivity [D.hM_nonneg, D.rMax_pos]
  set c : ℝ := D.rMin / (8 * L_hi)
  have hc_pos : 0 < c := div_pos D.hrMin_pos (by positivity)
  set N : ℕ := (2 * (Nat.ceil (4 / c) + 1) + 1) ^ 2
  set J_lo : ℝ := D.rMin ^ 3 / D.rMax
  have hJlo_pos : 0 < J_lo := div_pos (pow_pos D.hrMin_pos 3) D.rMax_pos
  set J_hi : ℝ := 3 * D.rMax ^ 3 * Real.sqrt (D.rMin ^ 2 + D.M ^ 2) / D.rMin ^ 2
  have hJhi_pos : 0 < J_hi := by
    have hs : 0 < Real.sqrt (D.rMin ^ 2 + D.M ^ 2) :=
      Real.sqrt_pos.mpr (by positivity [D.hrMin_pos])
    positivity [D.rMax_pos, D.hrMin_pos]
  set c_lo : ℝ := surfaceLowerConst D.rMin D.rMax D.M
  have hclo_pos : 0 < c_lo := surfaceLowerConst_pos D.hrMin_pos D.rMax_pos D.hM_nonneg
  set ω₂ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hω₂_pos : 0 < ω₂ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set r' : ℝ := (D.rMin / 8) * ρ
  have hr'_pos : 0 < r' := by positivity [D.hrMin_pos]
  have hρ_lt1 : ρ < 1 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    have hp : y + ρ • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
      hsub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ.le, he₀, mul_one]; linarith)
    have hm : y - ρ • e₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
      hsub (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hρ.le, he₀, mul_one]; linarith)
    have h1 : ‖y + ρ • e₀‖ < 17 / 20 := by simpa [mem_ball_zero_iff] using hp
    have h2 : ‖y - ρ • e₀‖ < 17 / 20 := by simpa [mem_ball_zero_iff] using hm
    have hdiff : (2 * ρ) • e₀ = (y + ρ • e₀) - (y - ρ • e₀) := by module
    have h3 : 2 * ρ ≤ ‖y + ρ • e₀‖ + ‖y - ρ • e₀‖ := by
      have := norm_sub_le (y + ρ • e₀) (y - ρ • e₀)
      rw [← hdiff, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one] at this
      exact this
    linarith
  have hsub9_2 : ball y (2 * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    hsub.trans (ball_subset_ball (by norm_num))
  have hsub9_1 : ball y ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    (ball_subset_ball (by linarith)).trans hsub9_2
  obtain ⟨centers, hcen_mem, hcen_cov⟩ := exists_euclid2_ball_grid_cover hc_pos y hρ
  -- Cover `D.hemiBdryMap idx '' ball y ρ` by `N` boundary balls of radius `r'`
  have him_cov : D.hemiBdryMap idx '' ball y ρ ⊆
      ⋃ i : Fin N, ball (D.hemiBdryMap idx (centers i)) r' := by
    rintro Q ⟨u, hu, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcen_cov hu)
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [mem_ball, dist_eq_norm]
    have hdist := D.hemiBdryMap_dist_upper idx (hsub9_1 hu) (hsub9_1 (hcen_mem i))
    have hu_d : ‖u - centers i‖ < c * ρ := by simpa [mem_ball, dist_eq_norm] using hi
    have hcr : L_hi * (c * ρ) = r' := by
      dsimp only [L_hi, c, r']
      have hne : D.M + D.rMax ≠ 0 := by positivity [D.hM_nonneg, D.rMax_pos]
      field_simp [hne]
    nlinarith
  -- Step 1: Pull `∫⁻_{ball y ρ} g^2` up to `D.surfaceMeasure`
  let f2 : Euclid3 → ℝ≥0∞ :=
    (frontier D.openSet).indicator fun Q ↦ ENNReal.ofReal ((D.poissonKernel x Q) ^ 2)
  have hf2_meas : Measurable f2 :=
    measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
      (ENNReal.continuous_ofReal.comp_continuousOn ((D.poissonKernel_continuousOn hx).pow 2))
  have hstep1 : ENNReal.ofReal J_lo * ∫⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume ≤
      ∫⁻ Q in D.hemiBdryMap idx '' ball y ρ, f2 Q ∂D.surfaceMeasure := by
    rw [D.lintegral_surfaceMeasure_hemiBdryMap idx measurableSet_ball hsub9_1 hf2_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun u hu ↦ ?_)
    have hu9 : u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) := hsub9_1 hu
    have hu1 : ‖u‖ ≤ 1 := by
      have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu9
      linarith
    have hfr := D.hemiBdryMap_mem_frontier idx hu1
    have hknn : 0 ≤ D.poissonKernel x (D.hemiBdryMap idx u) := D.poissonKernel_nonneg hx hfr
    have hg2 : g u ^ (2 : ℝ) = ENNReal.ofReal ((D.poissonKernel x (D.hemiBdryMap idx u)) ^ 2) := by
      dsimp only [g]
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow hknn 2]
    dsimp only [f2]
    rw [hg2, indicator_of_mem hfr, mul_comm]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (D.hemiJacobian_ge idx hu9)) zero_le
  -- Step 2: Subadditivity over the `N` covering balls + local `B₂` on each ball
  have hstep2 : ∫⁻ Q in D.hemiBdryMap idx '' ball y ρ, f2 Q ∂D.surfaceMeasure ≤
      ENNReal.ofReal ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) *
        (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2 := by
    have hsubadd : ∫⁻ Q in D.hemiBdryMap idx '' ball y ρ, f2 Q ∂D.surfaceMeasure ≤
        ∑ i : Fin N, ∫⁻ Q in ball (D.hemiBdryMap idx (centers i)) r', f2 Q ∂D.surfaceMeasure :=
      ((lintegral_mono_set him_cov).trans (lintegral_iUnion_le _ _)).trans_eq (tsum_fintype _)
    have hterm : ∀ i : Fin N,
        ∫⁻ Q in ball (D.hemiBdryMap idx (centers i)) r', f2 Q ∂D.surfaceMeasure ≤
          ENNReal.ofReal (C_B2 * (c_lo * r' ^ 2)⁻¹) *
            (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2 := fun i ↦ by
      set Q_i := D.hemiBdryMap idx (centers i)
      have hQi_fr : Q_i ∈ frontier D.openSet := by
        have h1 : ‖centers i‖ ≤ 1 := by
          have : ‖centers i‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hsub9_1 (hcen_mem i)
          linarith
        exact D.hemiBdryMap_mem_frontier idx h1
      have hlint_eq : ∫⁻ Q in ball Q_i r', f2 Q ∂D.surfaceMeasure =
          ENNReal.ofReal (∫ Q in ball Q_i r', (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure) := by
        have hint : IntegrableOn (fun Q ↦ (D.poissonKernel x Q) ^ 2) (ball Q_i r')
            D.surfaceMeasure :=
          (D.integrable_surfaceMeasure_of_continuousOn
            ((D.poissonKernel_continuousOn hx).pow 2)).integrableOn
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun Q ↦ sq_nonneg _)]
        refine setLIntegral_congr_fun_ae measurableSet_ball ?_
        filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with Q hQfr _
        simp [f2, indicator_of_mem hQfr]
      have hσ_ge : c_lo * r' ^ 2 ≤ D.surfaceMeasure.real (ball Q_i r') := by
        have hr'_le : r' ≤ 2 * D.rMax := by
          have : D.rMin ≤ D.rMax := D.hrMin_le_rMax
          dsimp only [r']; nlinarith [D.hrMin_pos]
        exact D.surfaceMeasure_real_ball_ge hQi_fr hr'_pos hr'_le
      have hinv_le : (D.surfaceMeasure.real (ball Q_i r'))⁻¹ ≤ (c_lo * r' ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) hσ_ge
      have hhm_le : D.harmonicMeasure x (ball Q_i r') ≤
          D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ)) := by
        have hsub_fr := D.frontier_inter_ball_subset_hemiBdryMap idx hρ hsub (hcen_mem i) le_rfl
        have hdiff_zero : D.harmonicMeasure x (ball Q_i r' \ frontier D.openSet) = 0 :=
          measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier x)
        calc D.harmonicMeasure x (ball Q_i r')
            ≤ D.harmonicMeasure x (frontier D.openSet ∩ ball Q_i r') +
                D.harmonicMeasure x (ball Q_i r' \ frontier D.openSet) := by
              refine (measure_mono fun Q hQ ↦ ?_).trans (measure_union_le _ _)
              by_cases hfr : Q ∈ frontier D.openSet
              · exact Or.inl ⟨hfr, hQ⟩
              · exact Or.inr ⟨hQ, hfr⟩
          _ = D.harmonicMeasure x (frontier D.openSet ∩ ball Q_i r') := by rw [hdiff_zero, add_zero]
          _ ≤ D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ)) := measure_mono hsub_fr
      have : IsProbabilityMeasure (D.harmonicMeasure x) := D.isProbabilityMeasure_harmonicMeasure hx
      have hhm_toReal : (D.harmonicMeasure x (ball Q_i r')).toReal ≤
          (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) hhm_le
      have hreal_bound : ∫ Q in ball Q_i r', (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure ≤
          C_B2 * (c_lo * r' ^ 2)⁻¹ *
            (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))).toReal ^ 2 := by
        calc ∫ Q in ball Q_i r', (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure
            ≤ C_B2 * (D.surfaceMeasure.real (ball Q_i r'))⁻¹ *
                (D.harmonicMeasure x (ball Q_i r')).toReal ^ 2 := hb2 (centers i) (hcen_mem i)
          _ ≤ C_B2 * (c_lo * r' ^ 2)⁻¹ *
                (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))).toReal ^ 2 := by
              gcongr
      rw [hlint_eq]
      calc ENNReal.ofReal (∫ Q in ball Q_i r', (D.poissonKernel x Q) ^ 2 ∂D.surfaceMeasure)
          ≤ ENNReal.ofReal (C_B2 * (c_lo * r' ^ 2)⁻¹ *
              (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))).toReal ^ 2) :=
            ENNReal.ofReal_le_ofReal hreal_bound
        _ = ENNReal.ofReal (C_B2 * (c_lo * r' ^ 2)⁻¹) *
              ENNReal.ofReal
                ((D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))).toReal ^ 2) :=
            ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (C_B2 * (c_lo * r' ^ 2)⁻¹) *
              (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2 := by
            rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc ∫⁻ Q in D.hemiBdryMap idx '' ball y ρ, f2 Q ∂D.surfaceMeasure
        ≤ ∑ i : Fin N, ∫⁻ Q in ball (D.hemiBdryMap idx (centers i)) r', f2 Q ∂D.surfaceMeasure :=
          hsubadd
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (C_B2 * (c_lo * r' ^ 2)⁻¹) *
            (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (N : ℝ≥0∞) * (ENNReal.ofReal (C_B2 * (c_lo * r' ^ 2)⁻¹) *
            (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2) := by
          simp
      _ = ENNReal.ofReal ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) *
            (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2 := by
          rw [← ENNReal.ofReal_natCast N, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
            mul_assoc (N : ℝ)]
  -- Step 3: Pull harmonic measure on `ball y (2 * ρ)` back to `∫⁻_{ball y (2 * ρ)} g`
  have hstep3 : D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ)) ≤
      ENNReal.ofReal J_hi * ∫⁻ u in ball y (2 * ρ), g u ∂volume := by
    rw [D.harmonicMeasure_hemiBdryMap_eq idx hx measurableSet_ball hsub9_2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun u hu ↦ ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (D.hemiJacobian_le idx (hsub9_2 hu)))
      zero_le
  -- Step 4: Combine and convert `∫⁻` to `⨍⁻` using exact 2D ball volumes
  have hvol1 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball y ρ) =
      ENNReal.ofReal (ρ ^ 2 * ω₂) := volume_euclid2_ball y hρ
  have hvol2 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball y (2 * ρ)) =
      ENNReal.ofReal (4 * ρ ^ 2 * ω₂) := by
    rw [volume_euclid2_ball y (by positivity)]; congr 1; ring
  have havg1 : ⨍⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume =
      ENNReal.ofReal (ρ ^ 2 * ω₂)⁻¹ * ∫⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume := by
    rw [laverage_eq, Measure.restrict_apply_univ, hvol1,
      ENNReal.ofReal_inv_of_pos (by positivity), div_eq_mul_inv, mul_comm]
  have havg2 : ∫⁻ u in ball y (2 * ρ), g u ∂volume =
      ENNReal.ofReal (4 * ρ ^ 2 * ω₂) * ⨍⁻ u in ball y (2 * ρ), g u ∂volume := by
    rw [← hvol2, measure_mul_setLAverage _ measure_ball_lt_top.ne]
  have hint_bound : ∫⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume ≤
      ENNReal.ofReal (J_lo⁻¹ * ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) * J_hi ^ 2 *
          (4 * ρ ^ 2 * ω₂) ^ 2) *
        (⨍⁻ u in ball y (2 * ρ), g u ∂volume) ^ (2 : ℝ) := by
    have h1 : ENNReal.ofReal J_lo * ∫⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume ≤
        ENNReal.ofReal ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) *
          (ENNReal.ofReal J_hi *
            (ENNReal.ofReal (4 * ρ ^ 2 * ω₂) * ⨍⁻ u in ball y (2 * ρ), g u ∂volume)) ^ 2 := by
      calc ENNReal.ofReal J_lo * ∫⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume
          ≤ ∫⁻ Q in D.hemiBdryMap idx '' ball y ρ, f2 Q ∂D.surfaceMeasure := hstep1
        _ ≤ ENNReal.ofReal ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) *
              (D.harmonicMeasure x (D.hemiBdryMap idx '' ball y (2 * ρ))) ^ 2 := hstep2
        _ ≤ ENNReal.ofReal ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) *
              (ENNReal.ofReal J_hi * ∫⁻ u in ball y (2 * ρ), g u ∂volume) ^ 2 := by
            gcongr
        _ = ENNReal.ofReal ((N : ℝ) * C_B2 * (c_lo * r' ^ 2)⁻¹) *
              (ENNReal.ofReal J_hi *
                (ENNReal.ofReal (4 * ρ ^ 2 * ω₂) * ⨍⁻ u in ball y (2 * ρ), g u ∂volume)) ^ 2 := by
            rw [havg2]
    have hmul_inv := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal J_lo⁻¹)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hJlo_pos.le),
      inv_mul_cancel₀ hJlo_pos.ne', ENNReal.ofReal_one, one_mul] at hmul_inv
    refine hmul_inv.trans_eq ?_
    rw [mul_pow (ENNReal.ofReal J_hi), mul_pow (ENNReal.ofReal (4 * ρ ^ 2 * ω₂)),
      ← ENNReal.rpow_two (⨍⁻ u in ball y (2 * ρ), g u ∂volume),
      ← ENNReal.ofReal_pow hJhi_pos.le 2, ← ENNReal.ofReal_pow (by positivity) 2]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  rw [havg1]
  refine (mul_le_mul_of_nonneg_left hint_bound zero_le).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  dsimp only [chartB2Const, J_lo, J_hi, c_lo, ω₂, N, c, L_hi, r']
  have h1 : D.rMin ≠ 0 := D.hrMin_pos.ne'
  have h2 : D.rMax ≠ 0 := D.rMax_pos.ne'
  have h3 : surfaceLowerConst D.rMin D.rMax D.M ≠ 0 := hclo_pos.ne'
  have h4 : volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ 0 := hω₂_pos.ne'
  have h5 : ρ ≠ 0 := hρ.ne'
  field_simp [h1, h2, h3, h4, h5]
  ring

/-- **Local Gehring `B_{2 + ε₀}` upgrade** in hemisphere chart coordinates for `D.poissonKernel x`,
with exponent gain `ε₀ > 0` and constant `C_geh > 0` depending only on `(rMin, rMax, M)`. -/
theorem exists_hemiBdryMap_poissonKernel_gehring {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ ε₀ > (0 : ℝ), ∃ C_geh > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ (idx : Fin 3 × Bool) {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ},
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) →
      D.harnackScaleFactor * R ≤ 1 →
      ∀ {x : Euclid3}, x ∈ D.openSet →
      x ∉ closedBall (D.hemiBdryMap idx x₀)
        ((8 * M + 8 * rMax + D.harnackScaleFactor * rMin) * R) →
        ⨍⁻ u in ball x₀ (R / 4),
            ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u)) ^ (2 + ε₀) ∂volume ≤
          ENNReal.ofReal C_geh *
            (⨍⁻ u in ball x₀ R,
              ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u)) ∂volume) ^ (2 + ε₀) := by
  obtain ⟨C_B2, hCB2, hloc⟩ := exists_poissonKernel_reverseHolder_two hrMin hrMinMax hM
  set b_real : ℝ := chartB2Const rMin rMax M C_B2
  have hb_pos : 0 < b_real := chartB2Const_pos hrMin hrMinMax hM hCB2
  let b : ℝ≥0 := ⟨b_real, hb_pos.le⟩
  obtain ⟨ε₀, hε₀, hgeh_all⟩ :=
    TauCeti.exists_setLAverage_rpow_add_le (E := EuclideanSpace ℝ (Fin 2)) (μ := volume)
      (q := 2) (by norm_num) b
  obtain ⟨C₀, hC₀⟩ := hgeh_all ε₀ hε₀ le_rfl
  set C_geh : ℝ := ((C₀ : ℝ) + 1) * b_real ^ ((2 + ε₀) / 2)
  have hCgeh_pos : 0 < C_geh := mul_pos (by positivity) (Real.rpow_pos_of_pos hb_pos _)
  refine ⟨ε₀, hε₀, C_geh, hCgeh_pos,
    fun D hDmin hDmax hDM idx {x₀} {R} hR hR_sub hκR {x} hx hx_out ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u))
  have hsub9 : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    hR_sub.trans (ball_subset_ball (by norm_num))
  have hg_cont : ContinuousOn g (ball x₀ R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine (D.poissonKernel_continuousOn hx).comp ((D.continuousOn_hemiBdryMap idx).mono hsub9)
      fun u hu ↦ ?_
    have hu1 : ‖u‖ ≤ 1 := by
      have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hsub9 hu
      linarith
    exact D.hemiBdryMap_mem_frontier idx hu1
  have hg_ae : AEMeasurable g (volume.restrict (ball x₀ (R / 2))) :=
    (hg_cont.mono (ball_subset_ball (by linarith))).aemeasurable measurableSet_ball
  have hb2_ball : ∀ y ρ, 0 < ρ → ball y (2 * ρ) ⊆ ball x₀ R →
      ⨍⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume ≤
        (b : ℝ≥0∞) * (⨍⁻ u in ball y (2 * ρ), g u ∂volume) ^ (2 : ℝ) := by
    intro y ρ hρ hy_sub
    have hρ_le : ρ ≤ R / 2 := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      have h2ρ_le : ∀ t, 0 < t → t < 2 * ρ → t < R := fun t ht hlt ↦ by
        have hp : y + t • e₀ ∈ ball x₀ R :=
          hy_sub (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le, he₀, mul_one]; exact hlt)
        have hm : y - t • e₀ ∈ ball x₀ R :=
          hy_sub (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg ht.le, he₀, mul_one]; exact hlt)
        have h1 : ‖y + t • e₀ - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hp
        have h2 : ‖y - t • e₀ - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hm
        have hdiff : (2 * t) • e₀ = (y + t • e₀ - x₀) - (y - t • e₀ - x₀) := by module
        have h3 : 2 * t ≤ ‖y + t • e₀ - x₀‖ + ‖y - t • e₀ - x₀‖ := by
          have := norm_sub_le (y + t • e₀ - x₀) (y - t • e₀ - x₀)
          rw [← hdiff, norm_smul, Real.norm_of_nonneg (by linarith), he₀, mul_one] at this
          exact this
        linarith
      by_contra! hgt
      have hmid : (R + 2 * ρ) / 2 < 2 * ρ := by linarith
      have := h2ρ_le ((R + 2 * ρ) / 2) (by linarith) hmid
      linarith
    have hb_eq : ENNReal.ofReal (chartB2Const D.rMin D.rMax D.M C_B2) = (b : ℝ≥0∞) := by
      rw [hDmin, hDmax, hDM]
      exact ENNReal.ofReal_eq_coe_nnreal hb_pos.le
    rw [← hb_eq]
    refine laverage_hemiBdryMap_sq_le_of_local_b2 D idx hx hCB2 hρ (hy_sub.trans hR_sub)
      fun y_i hyi ↦ ?_
    have hyi_R : y_i ∈ ball x₀ R := hy_sub (ball_subset_ball (by linarith) hyi)
    have hyi_9 : y_i ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) := hsub9 hyi_R
    have hx0_9 : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) := hsub9 (mem_ball_self hR)
    have hQi_fr : D.hemiBdryMap idx y_i ∈ frontier D.openSet := by
      have h1 : ‖y_i‖ ≤ 1 := by
        have : ‖y_i‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hyi_9
        linarith
      exact D.hemiBdryMap_mem_frontier idx h1
    set r' : ℝ := (D.rMin / 8) * ρ
    have hr'_pos : 0 < r' := by positivity [D.hrMin_pos]
    have hsmall : 8 * D.harnackScaleFactor * r' ≤ rMin / 2 := by
      have h1 : 8 * D.harnackScaleFactor * r' = D.harnackScaleFactor * rMin * ρ := by
        dsimp only [r']; rw [hDmin]; ring
      rw [h1]
      have hκ_pos : 0 < D.harnackScaleFactor := by
        rw [D.harnackScaleFactor_def]; positivity [D.hM_nonneg, D.rMax_pos, D.hrMin_pos]
      calc D.harnackScaleFactor * rMin * ρ
          ≤ D.harnackScaleFactor * rMin * (R / 2) :=
            mul_le_mul_of_nonneg_left hρ_le (by positivity)
        _ = (D.harnackScaleFactor * R) * (rMin / 2) := by ring
        _ ≤ 1 * (rMin / 2) := mul_le_mul_of_nonneg_right hκR (by positivity)
        _ = rMin / 2 := one_mul _
    have hx_not_i : x ∉ closedBall (D.hemiBdryMap idx y_i) (8 * D.harnackScaleFactor * r') := by
      rw [mem_closedBall, dist_eq_norm, not_le]
      have hx_far : (8 * M + 8 * rMax + D.harnackScaleFactor * rMin) * R <
          ‖x - D.hemiBdryMap idx x₀‖ := by
        simpa [mem_closedBall, dist_eq_norm, not_le] using hx_out
      have hdist_i : ‖D.hemiBdryMap idx y_i - D.hemiBdryMap idx x₀‖ < (8 * M + 8 * rMax) * R := by
        have h1 := D.hemiBdryMap_dist_upper idx hyi_9 hx0_9
        rw [hDM, hDmax] at h1
        have h2 : ‖y_i - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hyi_R
        have h3 : 0 < 8 * M + 8 * rMax := by positivity [hrMin.trans_le hrMinMax]
        nlinarith
      have htri : ‖x - D.hemiBdryMap idx x₀‖ ≤
          ‖x - D.hemiBdryMap idx y_i‖ + ‖D.hemiBdryMap idx y_i - D.hemiBdryMap idx x₀‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (x - D.hemiBdryMap idx y_i) (D.hemiBdryMap idx y_i - D.hemiBdryMap idx x₀)
      have hrad : 8 * D.harnackScaleFactor * r' ≤ D.harnackScaleFactor * rMin * R := by
        have h1 : 8 * D.harnackScaleFactor * r' = D.harnackScaleFactor * rMin * ρ := by
          dsimp only [r']; rw [hDmin]; ring
        rw [h1]
        have hκ_pos : 0 < D.harnackScaleFactor := by
          rw [D.harnackScaleFactor_def]; positivity [D.hM_nonneg, D.rMax_pos, D.hrMin_pos]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact hloc D hDmin hDmax hDM hQi_fr hr'_pos hsmall hx hx_not_i
  have hgeh := hC₀ (g := g) (h := fun _ ↦ 0) (x₀ := x₀) (R := R / 2)
    hg_ae aemeasurable_const fun y ρ hρ hsub_half ↦ by
      have h1 := hb2_ball y ρ hρ (hsub_half.trans (ball_subset_ball (by linarith)))
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using h1
  have hzero_avg : ⨍⁻ _ in ball x₀ (R / 2), (0 : ℝ≥0∞) ^ (2 + ε₀) ∂volume = 0 := by
    simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < 2 + ε₀)]
  rw [hzero_avg, add_zero, show R / 2 / 2 = R / 4 by ring] at hgeh
  have hb2_top : ⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume ≤
      (b : ℝ≥0∞) * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 : ℝ) := by
    have h1 := hb2_ball x₀ (R / 2) (by positivity) (by rw [show 2 * (R / 2) = R by ring])
    rwa [show 2 * (R / 2) = R by ring] at h1
  have hpow_le : (⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume) ^ ((2 + ε₀) / 2) ≤
      ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀) := by
    calc (⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume) ^ ((2 + ε₀) / 2)
        ≤ ((b : ℝ≥0∞) * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 : ℝ)) ^ ((2 + ε₀) / 2) :=
          ENNReal.rpow_le_rpow hb2_top (by positivity)
      _ = (b : ℝ≥0∞) ^ ((2 + ε₀) / 2) *
            ((⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 : ℝ)) ^ ((2 + ε₀) / 2) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) *
            (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀) := by
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * ((2 + ε₀) / 2) = 2 + ε₀ by ring,
            show (b : ℝ≥0∞) = ENNReal.ofReal b_real from
              (ENNReal.ofReal_eq_coe_nnreal hb_pos.le).symm,
            ENNReal.ofReal_rpow_of_pos hb_pos]
  calc ⨍⁻ u in ball x₀ (R / 4), g u ^ (2 + ε₀) ∂volume
      ≤ (C₀ : ℝ≥0∞) * (⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume) ^ ((2 + ε₀) / 2) := hgeh
    _ ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) *
          (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀)) :=
        mul_le_mul_of_nonneg_left hpow_le zero_le
    _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * (ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) *
          (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀)) := by
        gcongr
        exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal C_geh * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **All-scales Gehring `B_{2 + ε₀}` upgrade** in hemisphere chart coordinates for
`D.poissonKernel 0` on every ball `ball x₀ R ⊆ ball 0 (17 / 20)`. -/
theorem exists_hemiBdryMap_poissonKernel_zero_gehring {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ ε₀ > (0 : ℝ), ∃ C_geh > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ (idx : Fin 3 × Bool) {x₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ},
      0 < R → ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) →
        ⨍⁻ u in ball x₀ (R / 4),
            ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx u)) ^ (2 + ε₀) ∂volume ≤
          ENNReal.ofReal C_geh *
            (⨍⁻ u in ball x₀ R,
              ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx u)) ∂volume) ^ (2 + ε₀) := by
  obtain ⟨C_B2, hCB2, hloc0⟩ := exists_poissonKernel_zero_reverseHolder_two hrMin hrMinMax hM
  set b_real : ℝ := chartB2Const rMin rMax M C_B2
  have hb_pos : 0 < b_real := chartB2Const_pos hrMin hrMinMax hM hCB2
  let b : ℝ≥0 := ⟨b_real, hb_pos.le⟩
  obtain ⟨ε₀, hε₀, hgeh_all⟩ :=
    TauCeti.exists_setLAverage_rpow_add_le (E := EuclideanSpace ℝ (Fin 2)) (μ := volume)
      (q := 2) (by norm_num) b
  obtain ⟨C₀, hC₀⟩ := hgeh_all ε₀ hε₀ le_rfl
  set C_geh : ℝ := ((C₀ : ℝ) + 1) * b_real ^ ((2 + ε₀) / 2)
  have hCgeh_pos : 0 < C_geh := mul_pos (by positivity) (Real.rpow_pos_of_pos hb_pos _)
  refine ⟨ε₀, hε₀, C_geh, hCgeh_pos, fun D hDmin hDmax hDM idx {x₀} {R} hR hR_sub ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx u))
  have hsub9 : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    hR_sub.trans (ball_subset_ball (by norm_num))
  have hg_cont : ContinuousOn g (ball x₀ R) := by
    refine ENNReal.continuous_ofReal.comp_continuousOn ?_
    refine (D.poissonKernel_continuousOn D.zero_mem_openSet).comp
      ((D.continuousOn_hemiBdryMap idx).mono hsub9) fun u hu ↦ ?_
    have hu1 : ‖u‖ ≤ 1 := by
      have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hsub9 hu
      linarith
    exact D.hemiBdryMap_mem_frontier idx hu1
  have hg_ae : AEMeasurable g (volume.restrict (ball x₀ (R / 2))) :=
    (hg_cont.mono (ball_subset_ball (by linarith))).aemeasurable measurableSet_ball
  have hb2_ball : ∀ y ρ, 0 < ρ → ball y (2 * ρ) ⊆ ball x₀ R →
      ⨍⁻ u in ball y ρ, g u ^ (2 : ℝ) ∂volume ≤
        (b : ℝ≥0∞) * (⨍⁻ u in ball y (2 * ρ), g u ∂volume) ^ (2 : ℝ) := by
    intro y ρ hρ hy_sub
    have hb_eq : ENNReal.ofReal (chartB2Const D.rMin D.rMax D.M C_B2) = (b : ℝ≥0∞) := by
      rw [hDmin, hDmax, hDM]
      exact ENNReal.ofReal_eq_coe_nnreal hb_pos.le
    rw [← hb_eq]
    refine laverage_hemiBdryMap_sq_le_of_local_b2 D idx D.zero_mem_openSet hCB2 hρ
      (hy_sub.trans hR_sub) fun y_i hyi ↦ ?_
    have hyi_9 : y_i ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
      hsub9 (hy_sub (ball_subset_ball (by linarith) hyi))
    have hQi_fr : D.hemiBdryMap idx y_i ∈ frontier D.openSet := by
      have h1 : ‖y_i‖ ≤ 1 := by
        have : ‖y_i‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hyi_9
        linarith
      exact D.hemiBdryMap_mem_frontier idx h1
    exact hloc0 D hDmin hDmax hDM hQi_fr (by positivity [D.hrMin_pos])
  have hgeh := hC₀ (g := g) (h := fun _ ↦ 0) (x₀ := x₀) (R := R / 2)
    hg_ae aemeasurable_const fun y ρ hρ hsub_half ↦ by
      have h1 := hb2_ball y ρ hρ (hsub_half.trans (ball_subset_ball (by linarith)))
      simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using h1
  have hzero_avg : ⨍⁻ _ in ball x₀ (R / 2), (0 : ℝ≥0∞) ^ (2 + ε₀) ∂volume = 0 := by
    simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < 2 + ε₀)]
  rw [hzero_avg, add_zero, show R / 2 / 2 = R / 4 by ring] at hgeh
  have hb2_top : ⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume ≤
      (b : ℝ≥0∞) * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 : ℝ) := by
    have h1 := hb2_ball x₀ (R / 2) (by positivity) (by rw [show 2 * (R / 2) = R by ring])
    rwa [show 2 * (R / 2) = R by ring] at h1
  have hpow_le : (⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume) ^ ((2 + ε₀) / 2) ≤
      ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀) := by
    calc (⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume) ^ ((2 + ε₀) / 2)
        ≤ ((b : ℝ≥0∞) * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 : ℝ)) ^ ((2 + ε₀) / 2) :=
          ENNReal.rpow_le_rpow hb2_top (by positivity)
      _ = (b : ℝ≥0∞) ^ ((2 + ε₀) / 2) *
            ((⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 : ℝ)) ^ ((2 + ε₀) / 2) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) *
            (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀) := by
          rw [← ENNReal.rpow_mul, show (2 : ℝ) * ((2 + ε₀) / 2) = 2 + ε₀ by ring,
            show (b : ℝ≥0∞) = ENNReal.ofReal b_real from
              (ENNReal.ofReal_eq_coe_nnreal hb_pos.le).symm,
            ENNReal.ofReal_rpow_of_pos hb_pos]
  calc ⨍⁻ u in ball x₀ (R / 4), g u ^ (2 + ε₀) ∂volume
      ≤ (C₀ : ℝ≥0∞) * (⨍⁻ u in ball x₀ (R / 2), g u ^ (2 : ℝ) ∂volume) ^ ((2 + ε₀) / 2) := hgeh
    _ ≤ (C₀ : ℝ≥0∞) * (ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) *
          (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀)) :=
        mul_le_mul_of_nonneg_left hpow_le zero_le
    _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * (ENNReal.ofReal (b_real ^ ((2 + ε₀) / 2)) *
          (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀)) := by
        gcongr
        exact ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    _ = ENNReal.ofReal C_geh * (⨍⁻ u in ball x₀ R, g u ∂volume) ^ (2 + ε₀) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **Boundary-ball `B_{2 + ε₀}` reverse Hölder inequality** for `D.poissonKernel x` on
`D.surfaceMeasure` balls `ball Q₀ r` whenever `r ≤ r_max` and `x ∉ closedBall Q₀ (C_sep * r)`. -/
theorem exists_poissonKernel_reverseHolder_gehring {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ ε₀ > (0 : ℝ), ∃ C_sep > 0, ∃ r_max > 0, ∃ C_rh > 0,
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r → r ≤ r_max →
      ∀ {x : Euclid3}, x ∈ D.openSet → x ∉ closedBall Q₀ (C_sep * r) →
        D.surfaceMeasure (ball Q₀ r) ^ (1 + ε₀) *
            ∫⁻ Q in ball Q₀ r,
              ENNReal.ofReal (D.poissonKernel x Q) ^ (2 + ε₀) ∂D.surfaceMeasure ≤
          ENNReal.ofReal C_rh *
            (D.harmonicMeasure x (ball Q₀ (C_sep * r / 2))) ^ (2 + ε₀) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨ε₀, hε₀, C_geh, hCgeh, hgeh⟩ :=
    exists_hemiBdryMap_poissonKernel_gehring hrMin hrMinMax hM
  set κ : ℝ := 4 * (1 + (2 * M + 2 * rMax) / rMin)
  have hκ_pos : 0 < κ := by positivity
  set L_hi : ℝ := 8 * M + 8 * rMax
  have hLhi_pos : 0 < L_hi := by positivity
  set C_sep : ℝ := max (128 * L_hi / rMin) ((L_hi + κ * rMin) * 64 / rMin)
  have hCsep_pos : 0 < C_sep := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  set r_max : ℝ := min (rMin / 3840) (rMin / (64 * κ))
  have hrmax_pos : 0 < r_max := lt_min (by positivity) (by positivity)
  set J_lo : ℝ := rMin ^ 3 / rMax
  have hJlo_pos : 0 < J_lo := div_pos (pow_pos hrMin 3) hrMax
  set J_hi : ℝ := 3 * rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hJhi_pos : 0 < J_hi := by
    have hs : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set C_up : ℝ := surfaceUpperConst rMin rMax M
  have hCup_pos : 0 < C_up := surfaceUpperConst_pos hrMin hrMax
  set ω₂ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hω₂_pos : 0 < ω₂ :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  set c₁ : ℝ := C_up * rMin ^ 2 / (4096 * ω₂)
  have hc₁_pos : 0 < c₁ := by positivity
  set C_rh : ℝ := c₁ ^ (1 + ε₀) * (1 / 16) * J_hi * C_geh * J_lo⁻¹ ^ (2 + ε₀)
  have hCrh_pos : 0 < C_rh :=
    mul_pos (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hc₁_pos _) (by norm_num)) hJhi_pos)
      hCgeh) (Real.rpow_pos_of_pos (inv_pos.mpr hJlo_pos) _)
  refine ⟨ε₀, hε₀, C_sep, hCsep_pos, r_max, hrmax_pos, C_rh, hCrh_pos,
    fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr hrm {x} hx hx_out ↦ ?_⟩
  have hκ_eq : D.harnackScaleFactor = κ := by
    rw [D.harnackScaleFactor_def, hDmin, hDmax, hDM]
  have hQ_range : Q₀ ∈ range D.bdryMap := by rwa [D.range_bdryMap]
  obtain ⟨θ₀, hθ₀⟩ := hQ_range
  obtain ⟨idx, x₀, hx₀_mem, hx₀_eq⟩ := exists_hemiChart_mem_closedBall θ₀
  have hQ₀_eq : D.hemiBdryMap idx x₀ = Q₀ := by
    rw [← hθ₀, SmoothStarDomain.hemiBdryMap_def, SmoothStarDomain.bdryMap_apply, hx₀_eq]
  set R : ℝ := 64 * r / rMin
  have hR_pos : 0 < R := by positivity
  have hR_le_60 : R ≤ 1 / 60 := by
    have h1 : r ≤ rMin / 3840 := hrm.trans (min_le_left _ _)
    dsimp only [R]; rw [div_le_iff₀ hrMin]; linarith
  have hR_sub : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) := fun u hu ↦ by
    rw [mem_ball_zero_iff]
    have h1 : ‖u - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hu
    have h2 : ‖x₀‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hx₀_mem
    have htri : ‖u‖ ≤ ‖u - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (u - x₀) x₀
    linarith
  have hsub9 : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    hR_sub.trans (ball_subset_ball (by norm_num))
  have hsub9_4 : ball x₀ (R / 4) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    (ball_subset_ball (by linarith)).trans hsub9
  have hκR : D.harnackScaleFactor * R ≤ 1 := by
    rw [hκ_eq]
    have h1 : r ≤ rMin / (64 * κ) := hrm.trans (min_le_right _ _)
    have h2 : r * (64 * κ) ≤ rMin := (le_div_iff₀ (by positivity)).mp h1
    dsimp only [R]
    rw [show κ * (64 * r / rMin) = r * (64 * κ) / rMin by ring, div_le_one hrMin]
    exact h2
  have hx_out_R : x ∉ closedBall (D.hemiBdryMap idx x₀)
      ((8 * M + 8 * rMax + D.harnackScaleFactor * rMin) * R) := by
    rw [hQ₀_eq, hκ_eq]
    intro hmem
    refine hx_out (closedBall_subset_closedBall ?_ hmem)
    have h1 : (L_hi + κ * rMin) * 64 / rMin ≤ C_sep := le_max_right _ _
    have h2 : (8 * M + 8 * rMax + κ * rMin) * R = ((L_hi + κ * rMin) * 64 / rMin) * r := by
      dsimp only [L_hi, R]; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 hr.le
  have hfr_sub : frontier D.openSet ∩ ball Q₀ r ⊆ D.hemiBdryMap idx '' ball x₀ (R / 4) := by
    have h1 := D.frontier_inter_ball_subset_hemiBdryMap idx (y := x₀) (y_i := x₀) (ρ := R / 8)
      (r' := r) (by positivity)
      (by rw [show 2 * (R / 8) = R / 4 by ring]
          exact (ball_subset_ball (by linarith)).trans hR_sub)
      (mem_ball_self (by positivity))
      (by rw [hDmin]; dsimp only [R]; field_simp [hrMin.ne']; linarith)
    rwa [hQ₀_eq, show 2 * (R / 8) = R / 4 by ring] at h1
  have him_sub : D.hemiBdryMap idx '' ball x₀ R ⊆ ball Q₀ (C_sep * r / 2) := by
    rintro Q ⟨u, hu, rfl⟩
    rw [mem_ball, dist_eq_norm, ← hQ₀_eq]
    have h1 := D.hemiBdryMap_dist_upper idx (hsub9 hu) (hsub9 (mem_ball_self hR_pos))
    rw [hDM, hDmax] at h1
    have h2 : ‖u - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hu
    have h3 : L_hi * R ≤ C_sep * r / 2 := by
      have hc : 128 * L_hi / rMin ≤ C_sep := le_max_left _ _
      have h4 : L_hi * R = (128 * L_hi / rMin) * r / 2 := by dsimp only [L_hi, R]; ring
      rw [h4]
      nlinarith
    have h4 : (8 * M + 8 * rMax) * ‖u - x₀‖ < L_hi * R := by
      dsimp only [L_hi]; exact mul_lt_mul_of_pos_left h2 hLhi_pos
    linarith
  -- Step 1: Bound `∫⁻_{ball Q₀ r} k_x^{2+ε₀}` via chart average on `ball x₀ (R / 4)`
  let fp : Euclid3 → ℝ≥0∞ :=
    (frontier D.openSet).indicator fun Q ↦ ENNReal.ofReal (D.poissonKernel x Q) ^ (2 + ε₀)
  have hfp_meas : Measurable fp :=
    measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
      ((ENNReal.continuous_rpow_const (y := 2 + ε₀)).comp_continuousOn
        (ENNReal.continuous_ofReal.comp_continuousOn (D.poissonKernel_continuousOn hx)))
  let g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun u ↦ ENNReal.ofReal (D.poissonKernel x (D.hemiBdryMap idx u))
  have hV_pos : 0 < R ^ 2 * ω₂ := by positivity
  set V : ℝ := R ^ 2 * ω₂
  have hvol_R4 : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball x₀ (R / 4)) =
      ENNReal.ofReal ((1 / 16) * V) := by
    rw [volume_euclid2_ball x₀ (by positivity)]; congr 1; dsimp only [V]; ring
  have hvol_R : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (ball x₀ R) = ENNReal.ofReal V :=
    volume_euclid2_ball x₀ hR_pos
  have hlint_p : ∫⁻ Q in ball Q₀ r,
      ENNReal.ofReal (D.poissonKernel x Q) ^ (2 + ε₀) ∂D.surfaceMeasure ≤
      ENNReal.ofReal (J_hi * ((1 / 16) * V)) *
        ⨍⁻ u in ball x₀ (R / 4), g u ^ (2 + ε₀) ∂volume := by
    have heq_fr : ∫⁻ Q in ball Q₀ r,
        ENNReal.ofReal (D.poissonKernel x Q) ^ (2 + ε₀) ∂D.surfaceMeasure =
        ∫⁻ Q in frontier D.openSet ∩ ball Q₀ r, fp Q ∂D.surfaceMeasure := by
      have hsub_ae : (D.surfaceMeasure.restrict (ball Q₀ r)) =
          (D.surfaceMeasure.restrict (frontier D.openSet ∩ ball Q₀ r)) := by
        rw [← Measure.restrict_restrict isClosed_frontier.measurableSet]
        exact (Measure.restrict_eq_self_of_ae_mem
          (ae_restrict_of_ae (ae_iff.mpr D.surfaceMeasure_compl_frontier))).symm
      rw [hsub_ae]
      refine setLIntegral_congr_fun (isClosed_frontier.measurableSet.inter measurableSet_ball)
        fun Q hQ ↦ ?_
      simp [fp, indicator_of_mem hQ.1]
    rw [heq_fr]
    calc ∫⁻ Q in frontier D.openSet ∩ ball Q₀ r, fp Q ∂D.surfaceMeasure
        ≤ ∫⁻ Q in D.hemiBdryMap idx '' ball x₀ (R / 4), fp Q ∂D.surfaceMeasure :=
          lintegral_mono_set hfr_sub
      _ = ∫⁻ u in ball x₀ (R / 4),
            fp (D.hemiBdryMap idx u) * ENNReal.ofReal (D.hemiJacobian idx u) ∂volume :=
          D.lintegral_surfaceMeasure_hemiBdryMap idx measurableSet_ball hsub9_4 hfp_meas
      _ ≤ ∫⁻ u in ball x₀ (R / 4), g u ^ (2 + ε₀) * ENNReal.ofReal J_hi ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun u hu ↦ ?_)
          have hu9 := hsub9_4 hu
          have hu1 : ‖u‖ ≤ 1 := by
            have : ‖u‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hu9
            linarith
          rw [show fp (D.hemiBdryMap idx u) = g u ^ (2 + ε₀) by
            simp [fp, g, indicator_of_mem (D.hemiBdryMap_mem_frontier idx hu1)]]
          have hJle := D.hemiJacobian_le idx hu9
          rw [hDmin, hDmax, hDM] at hJle
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hJle) zero_le
      _ = ENNReal.ofReal J_hi * ∫⁻ u in ball x₀ (R / 4), g u ^ (2 + ε₀) ∂volume := by
          simp_rw [mul_comm _ (ENNReal.ofReal J_hi)]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (J_hi * ((1 / 16) * V)) *
            ⨍⁻ u in ball x₀ (R / 4), g u ^ (2 + ε₀) ∂volume := by
          rw [← measure_mul_setLAverage _ measure_ball_lt_top.ne, hvol_R4, ← mul_assoc,
            ← ENNReal.ofReal_mul hJhi_pos.le]
  -- Step 2: Bound `⨍⁻_{ball x₀ R} g` by `(V * J_lo)⁻¹ * ω_x(ball Q₀ (C_sep * r / 2))`
  have havg_R : ⨍⁻ u in ball x₀ R, g u ∂volume ≤
      (ENNReal.ofReal V)⁻¹ * ENNReal.ofReal J_lo⁻¹ *
        D.harmonicMeasure x (ball Q₀ (C_sep * r / 2)) := by
    have hhm_ge : ENNReal.ofReal J_lo * ∫⁻ u in ball x₀ R, g u ∂volume ≤
        D.harmonicMeasure x (D.hemiBdryMap idx '' ball x₀ R) := by
      rw [D.harmonicMeasure_hemiBdryMap_eq idx hx measurableSet_ball hsub9,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun u hu ↦ ?_)
      have hJge := D.hemiJacobian_ge idx (hsub9 hu)
      rw [hDmin, hDmax] at hJge
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hJge) zero_le
    have h1 : ∫⁻ u in ball x₀ R, g u ∂volume ≤
        ENNReal.ofReal J_lo⁻¹ * D.harmonicMeasure x (ball Q₀ (C_sep * r / 2)) := by
      have hm := mul_le_mul_of_nonneg_left (hhm_ge.trans (measure_mono him_sub))
        (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal J_lo⁻¹)
      rwa [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hJlo_pos.le),
        inv_mul_cancel₀ hJlo_pos.ne', ENNReal.ofReal_one, one_mul] at hm
    rw [laverage_eq, Measure.restrict_apply_univ, hvol_R, div_eq_mul_inv,
      mul_comm _ (ENNReal.ofReal V)⁻¹]
    exact (mul_le_mul_of_nonneg_left h1 zero_le).trans_eq (by rw [mul_assoc])
  -- Step 3: Upper bound `D.surfaceMeasure (ball Q₀ r) ≤ ENNReal.ofReal (c₁ * V)`
  have hσ_le : D.surfaceMeasure (ball Q₀ r) ≤ ENNReal.ofReal (c₁ * V) := by
    have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
    have h1 : D.surfaceMeasure.real (ball Q₀ r) ≤ C_up * r ^ 2 := by
      calc D.surfaceMeasure.real (ball Q₀ r)
          ≤ D.surfaceMeasure.real (closedBall Q₀ r) :=
            measureReal_mono ball_subset_closedBall (measure_ne_top _ _)
        _ ≤ surfaceUpperConst D.rMin D.rMax D.M * r ^ 2 :=
            D.surfaceMeasure_real_closedBall_le hQ₀ hr
        _ = C_up * r ^ 2 := by rw [hDmin, hDmax, hDM]
    have h2 : C_up * r ^ 2 = c₁ * V := by
      dsimp only [c₁, V, R]; field_simp [hrMin.ne', hω₂_pos.ne']; ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure (ball Q₀ r)), ← h2]
    exact ENNReal.ofReal_le_ofReal h1
  -- Step 4: Combine Gehring + exact `V` cancellation
  have hgeh_app := hgeh D hDmin hDmax hDM idx hR_pos hR_sub hκR hx hx_out_R
  have hcombine : D.surfaceMeasure (ball Q₀ r) ^ (1 + ε₀) *
      ∫⁻ Q in ball Q₀ r, ENNReal.ofReal (D.poissonKernel x Q) ^ (2 + ε₀) ∂D.surfaceMeasure ≤
      ENNReal.ofReal (c₁ * V) ^ (1 + ε₀) *
        (ENNReal.ofReal (J_hi * ((1 / 16) * V)) *
          (ENNReal.ofReal C_geh *
            ((ENNReal.ofReal V)⁻¹ * ENNReal.ofReal J_lo⁻¹ *
              D.harmonicMeasure x (ball Q₀ (C_sep * r / 2))) ^ (2 + ε₀))) := by
    refine mul_le_mul' (ENNReal.rpow_le_rpow hσ_le (by positivity)) ?_
    refine hlint_p.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    exact hgeh_app.trans (mul_le_mul_of_nonneg_left
      (ENNReal.rpow_le_rpow havg_R (by positivity)) zero_le)
  refine hcombine.trans_eq ?_
  have hV_ne0 : ENNReal.ofReal V ≠ 0 := (ENNReal.ofReal_pos.mpr hV_pos).ne'
  have hV_cancel : ENNReal.ofReal V ^ (1 + ε₀) * ENNReal.ofReal V *
      (ENNReal.ofReal V)⁻¹ ^ (2 + ε₀) = 1 := by
    have hsum : ENNReal.ofReal V ^ (1 + ε₀) * ENNReal.ofReal V =
        ENNReal.ofReal V ^ (2 + ε₀) := by
      conv_lhs => rhs; rw [← ENNReal.rpow_one (ENNReal.ofReal V)]
      rw [← ENNReal.rpow_add _ _ hV_ne0 ENNReal.ofReal_ne_top]
      congr 1; ring
    rw [hsum, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel hV_ne0 ENNReal.ofReal_ne_top, ENNReal.one_rpow]
  rw [ENNReal.ofReal_mul hc₁_pos.le, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_mul hJhi_pos.le, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 16),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hrearr :
      ENNReal.ofReal c₁ ^ (1 + ε₀) * ENNReal.ofReal V ^ (1 + ε₀) *
        (ENNReal.ofReal J_hi * (ENNReal.ofReal (1 / 16) * ENNReal.ofReal V) *
          (ENNReal.ofReal C_geh *
            ((ENNReal.ofReal V)⁻¹ ^ (2 + ε₀) * ENNReal.ofReal J_lo⁻¹ ^ (2 + ε₀) *
              D.harmonicMeasure x (ball Q₀ (C_sep * r / 2)) ^ (2 + ε₀)))) =
      (ENNReal.ofReal c₁ ^ (1 + ε₀) * ENNReal.ofReal (1 / 16) * ENNReal.ofReal J_hi *
          ENNReal.ofReal C_geh * ENNReal.ofReal J_lo⁻¹ ^ (2 + ε₀)) *
        (ENNReal.ofReal V ^ (1 + ε₀) * ENNReal.ofReal V * (ENNReal.ofReal V)⁻¹ ^ (2 + ε₀)) *
        D.harmonicMeasure x (ball Q₀ (C_sep * r / 2)) ^ (2 + ε₀) := by ring
  rw [hrearr, hV_cancel, mul_one]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos hc₁_pos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hJlo_pos),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hc₁_pos.le _),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]

end

end MeasureTheory
