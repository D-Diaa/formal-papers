/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.CostabelGehring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.DyadicAInfty
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube

/-!
# All-scales $A_\infty$ comparison between surface measure and harmonic measure

This file proves **`exists_surfaceMeasure_aInfty_harmonicMeasure_ball`**: on every smooth
star-shaped domain `D` with parameters `(rMin, rMax, M)`, `D.surfaceMeasure` satisfies a
quantitative all-scales $A_\infty$ estimate with respect to `D.harmonicMeasure 0` on every
boundary ball `ball Q₀ r` (`r > 0`), with constants depending only on `(rMin, rMax, M)`.

The proof pulls back `D.harmonicMeasure 0` through the six hemisphere charts (`CostabelHemisphere`),
establishes dyadic-cube reverse Hölder (`B₂`) and doubling via `CostabelReverseHolder` and
`CostabelCarleson`, applies `PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf_aInfty_of_b2_doubling`
(`DyadicAInfty`), and covers arbitrary boundary balls at small and macroscopic scales.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

public section

noncomputable section

private lemma hemiJacobian_continuousOn (D : SmoothStarDomain) (idx : Fin 3 × Bool) :
    ContinuousOn (D.hemiJacobian idx) (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) := by
  have hρ_c : ContinuousOn D.ρ ({0}ᶜ : Set Euclid3) := D.hρ_contDiffOn.continuousOn
  have hg_c : ContinuousOn (gradReal D.gauge) ({0}ᶜ : Set Euclid3) :=
    (contDiffOn_gradReal (m := 1) isOpen_compl_singleton D.contDiffOn_gauge
      (by norm_num)).continuousOn
  have hhc_maps : MapsTo (hemiChart idx) (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
      ({0}ᶜ : Set Euclid3) := fun v hv ↦ by
    have hv1 : ‖v‖ ≤ 1 := by
      have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
      linarith
    rw [mem_compl_iff, mem_singleton_iff]
    intro h0
    have h1 := norm_hemiChart idx hv1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hnum : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) ↦
      D.ρ (hemiChart idx v) ^ 3 * ‖gradReal D.gauge (hemiChart idx v)‖)
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :=
    ((hρ_c.comp (continuous_hemiChart idx).continuousOn hhc_maps).pow 3).mul
      (hg_c.comp (continuous_hemiChart idx).continuousOn hhc_maps).norm
  have hden : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - ‖v‖ ^ 2))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :=
    (continuous_const.sub (continuous_norm.pow 2)).sqrt.continuousOn
  have hdiv : ContinuousOn (fun v : EuclideanSpace ℝ (Fin 2) ↦
      D.ρ (hemiChart idx v) ^ 3 * ‖gradReal D.gauge (hemiChart idx v)‖ /
        Real.sqrt (1 - ‖v‖ ^ 2))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :=
    hnum.div hden fun v hv ↦ by
      have hv9 : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
      exact (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg v])).ne'
  refine hdiv.congr fun v hv ↦ ?_
  have hv1 : ‖v‖ ≤ 1 := by
    have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
    linarith
  simp only [SmoothStarDomain.hemiJacobian_def, hv1, ↓reduceDIte,
    SmoothStarDomain.surfaceJacobian_apply]

private lemma withDensity_hemi_eq_harmonicMeasure (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (hS9 : WithLp.toLp 2 '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)) :
    volume.withDensity (fun u : Fin 2 → ℝ ↦
      (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
        (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
          D.hemiJacobian idx v)) (WithLp.toLp 2 u)) S =
      D.harmonicMeasure 0 (D.hemiBdryMap idx '' (WithLp.toLp 2 '' S)) := by
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
  have hS_im_meas : MeasurableSet (WithLp.toLp 2 '' S) := hemb.measurableSet_image.mpr hS
  rw [withDensity_apply _ hS, D.harmonicMeasure_hemiBdryMap_eq idx D.zero_mem_openSet
    hS_im_meas hS9]
  let g_v : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator fun v ↦
      ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) * D.hemiJacobian idx v)
  have hgv_meas : Measurable g_v := by
    refine measurable_indicator_of_continuousOn measurableSet_ball
      (ENNReal.continuous_ofReal.comp_continuousOn ?_)
    have hsub1 : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10), ‖v‖ ≤ 1 := fun v hv ↦ by
      have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
      linarith
    exact ((D.poissonKernel_continuousOn D.zero_mem_openSet).comp
      (D.continuousOn_hemiBdryMap idx) fun v hv ↦ D.hemiBdryMap_mem_frontier idx (hsub1 v hv)).mul
      (hemiJacobian_continuousOn D idx)
  have hmp := PiLp.volume_preserving_toLp (Fin 2)
  have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
      (WithLp.toLp 2 '' S) = S := preimage_image_eq S hemb.injective
  have hl : ∫⁻ u in S, g_v (WithLp.toLp 2 u) ∂volume =
      ∫⁻ v in WithLp.toLp 2 '' S, g_v v ∂volume := by
    rw [← hmp.map_eq, setLIntegral_map hS_im_meas hgv_meas hemb.measurable, hpre]
  rw [hl]
  refine setLIntegral_congr_fun hS_im_meas fun v hv ↦ ?_
  have hv9 := hS9 hv
  have hv1 : ‖v‖ ≤ 1 := by
    have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv9
    linarith
  simp only [g_v, indicator_of_mem hv9]
  exact ENNReal.ofReal_mul (D.poissonKernel_nonneg D.zero_mem_openSet
    (D.hemiBdryMap_mem_frontier idx hv1))

/-! ### Part 5: All-scales $A_\infty$ property of `D.surfaceMeasure` w.r.t. `D.harmonicMeasure 0` -/

private lemma hemi_cube_b2_and_doubling {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_cs ≥ (1 : ℝ), ∃ D_μ ≥ (1 : ℝ),
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ (idx : Fin 3 × Bool),
      let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun u ↦
        (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
          (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
            D.hemiJacobian idx v)) (WithLp.toLp 2 u)
      let μ : Measure (Fin 2 → ℝ) := volume.withDensity w
      (∀ (k : ℤ) (m : Fin 2 → ℤ), k ≤ -8 →
        (WithLp.toLp 2 '' TauCeti.dyadicCube k m) ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
        ∀ {S : Set (Fin 2 → ℝ)}, MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
          μ S ^ 2 * volume (TauCeti.dyadicCube k m) ≤
            ENNReal.ofReal (C_cs ^ 2) * volume S * μ (TauCeti.dyadicCube k m) ^ 2) ∧
      (∀ (k : ℤ) (m m' : Fin 2 → ℤ), k ≤ -9 →
        (WithLp.toLp 2 '' TauCeti.dyadicCube (k + 1) m') ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
        TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
          μ (TauCeti.dyadicCube (k + 1) m') ≤
            ENNReal.ofReal D_μ * μ (TauCeti.dyadicCube k m)) := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_B2, hCB2, hloc0⟩ := exists_poissonKernel_zero_reverseHolder_two hrMin hrMinMax hM
  obtain ⟨C_d, hCd_pos, hdoub0⟩ :=
    exists_isDoublingMeasureWith_harmonicMeasure_zero hrMin hrMinMax hM
  set L_hi : ℝ := 8 * M + 8 * rMax
  have hLhi_pos : 0 < L_hi := by positivity
  set J_hi : ℝ := 3 * rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hJhi_pos : 0 < J_hi := by
    have : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set c_lo : ℝ := surfaceLowerConst rMin rMax M
  have hclo_pos : 0 < c_lo := surfaceLowerConst_pos hrMin hrMax hM
  set K_b : ℕ := Nat.ceil (Real.logb 2 (32 * L_hi / rMin)) + 1
  set K_d : ℕ := Nat.ceil (Real.logb 2 (128 * L_hi / rMin)) + 1
  set C_d_r : ℝ := max (C_d : ℝ) 1
  have hCdr_ge1 : 1 ≤ C_d_r := le_max_right _ _
  set D_μ : ℝ := C_d_r ^ (K_d + 1)
  have hDμ_ge1 : 1 ≤ D_μ := one_le_pow₀ hCdr_ge1
  set R_fac : ℝ := min L_hi (2 * rMax)
  have hRfac_pos : 0 < R_fac := lt_min hLhi_pos (by positivity)
  set C_cs_sq : ℝ := max 1 (J_hi * C_B2 / (c_lo * R_fac ^ 2) * (C_d_r ^ (K_b + 1)) ^ 2)
  set C_cs : ℝ := Real.sqrt C_cs_sq
  have hCcs_ge1 : 1 ≤ C_cs := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (le_max_left _ _)
  refine ⟨C_cs, hCcs_ge1, D_μ, hDμ_ge1, fun D hDmin hDmax hDM idx ↦ ?_⟩
  intro w μ
  have hμ_eq_hm : ∀ {S : Set (Fin 2 → ℝ)}, MeasurableSet S →
      (WithLp.toLp 2 '' S) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) →
      μ S = D.harmonicMeasure 0 (D.hemiBdryMap idx '' (WithLp.toLp 2 '' S)) := fun hS hS9 ↦
    withDensity_hemi_eq_harmonicMeasure D idx hS hS9
  -- Doubling helper for `D.harmonicMeasure 0` on balls around `P ∈ frontier D.openSet`
  have hdoub_app := hdoub0 D hDmin hDmax hDM
  have hhm_scale : ∀ {P : Euclid3} (hP : P ∈ frontier D.openSet) {r₁ r₂ : ℝ} (K : ℕ),
      0 < r₁ → r₂ ≤ (2 : ℝ) ^ K * r₁ →
      D.harmonicMeasure 0 (ball P r₂) ≤
        ENNReal.ofReal (C_d_r ^ (K + 1)) * D.harmonicMeasure 0 (ball P r₁) := by
    intro P hP r₁ r₂ K hr₁ hr₂
    have h1 := hdoub_app.measure_closedBall_two_pow_mul_le K ⟨P, hP⟩ hr₁
    have h2 := hdoub_app.measure_closedBall_le_mul_ball ⟨P, hP⟩ hr₁
    rw [D.harmonicMeasureBoundary_closedBall 0 ⟨P, hP⟩,
      D.harmonicMeasureBoundary_closedBall 0 ⟨P, hP⟩] at h1
    rw [D.harmonicMeasureBoundary_closedBall 0 ⟨P, hP⟩,
      D.harmonicMeasureBoundary_ball 0 ⟨P, hP⟩] at h2
    have hCd_le : (C_d : ℝ≥0∞) ≤ ENNReal.ofReal C_d_r :=
      ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc D.harmonicMeasure 0 (ball P r₂)
        ≤ D.harmonicMeasure 0 (closedBall P ((2 : ℝ) ^ K * r₁)) :=
          measure_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂))
      _ ≤ (C_d : ℝ≥0∞) ^ K * D.harmonicMeasure 0 (closedBall P r₁) := h1
      _ ≤ (C_d : ℝ≥0∞) ^ K * ((C_d : ℝ≥0∞) * D.harmonicMeasure 0 (ball P r₁)) :=
          mul_le_mul_of_nonneg_left h2 zero_le
      _ = (C_d : ℝ≥0∞) ^ (K + 1) * D.harmonicMeasure 0 (ball P r₁) := by ring
      _ ≤ ENNReal.ofReal C_d_r ^ (K + 1) * D.harmonicMeasure 0 (ball P r₁) := by gcongr
      _ = ENNReal.ofReal (C_d_r ^ (K + 1)) * D.harmonicMeasure 0 (ball P r₁) := by
          rw [ENNReal.ofReal_pow (by positivity)]
  -- Geometry helper for dyadic cube `Q = dyadicCube k m`, `k ≤ -8`, `toLp 2 '' Q ⊆ ball 0 (21/25)`
  have hcube_geom : ∀ (k : ℤ) (m : Fin 2 → ℤ), k ≤ -8 →
      (WithLp.toLp 2 '' TauCeti.dyadicCube k m) ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
      let u_c : Fin 2 → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
      let y_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u_c
      let s : ℝ := (2 : ℝ) ^ k
      (y_c ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25)) ∧
      (ball y_c (2 * s) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20)) ∧
      (WithLp.toLp 2 '' TauCeti.dyadicCube k m ⊆ ball y_c s) ∧
      (ball y_c (s / 2) ⊆ WithLp.toLp 2 '' TauCeti.dyadicCube k m) ∧
      (D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m) ⊆
        ball (D.hemiBdryMap idx y_c) (L_hi * s)) ∧
      (frontier D.openSet ∩ ball (D.hemiBdryMap idx y_c) (rMin * s / 32) ⊆
        D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m)) := by
    intro k m hk hsub u_c y_c s
    have hs_pos : 0 < s := zpow_pos two_pos k
    have hs_le : s ≤ 1 / 256 := by
      have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (-8 : ℤ) := zpow_le_zpow_right₀ one_le_two hk
      exact h1.trans_eq (by norm_num)
    have hyc_mem : y_c ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) :=
      hsub ⟨u_c, TauCeti.centre_mem_dyadicCube k m, rfl⟩
    have hball2_17 : ball y_c (2 * s) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
      fun v hv ↦ by
        rw [mem_ball_zero_iff]
        have h1 : ‖v - y_c‖ < 2 * s := by simpa [mem_ball, dist_eq_norm] using hv
        have h2 : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hyc_mem
        have htri : ‖v‖ ≤ ‖v - y_c‖ + ‖y_c‖ := by simpa using norm_add_le (v - y_c) y_c
        linarith
    have hQ_sub_ball : WithLp.toLp 2 '' TauCeti.dyadicCube k m ⊆ ball y_c s := by
      rintro _ ⟨u, hu, rfl⟩
      rw [mem_ball, dist_eq_norm]
      have hcb := TauCeti.dyadicCube_subset_closedBall k m hu
      have hcoord : ∀ i : Fin 2, |u i - u_c i| ≤ s / 2 := fun i ↦ by
        have h1 := (dist_le_pi_dist u u_c i).trans (mem_closedBall.mp hcb)
        simpa [Real.dist_eq, s] using h1
      have hsq : ‖WithLp.toLp 2 u - y_c‖ ^ 2 < s ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [y_c, PiLp.sub_apply, Real.norm_eq_abs]
        have h0 : |u 0 - u_c 0| ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
        have h1 : |u 1 - u_c 1| ^ 2 ≤ (s / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
        nlinarith [sq_pos_of_pos hs_pos]
      exact lt_of_pow_lt_pow_left₀ 2 hs_pos.le hsq
    have hball_sub_Q : ball y_c (s / 2) ⊆ WithLp.toLp 2 '' TauCeti.dyadicCube k m := fun v hv ↦ by
      refine ⟨v.ofLp, TauCeti.ball_subset_dyadicCube k m ?_, rfl⟩
      rw [mem_ball, dist_pi_lt_iff (by positivity)]
      intro i
      have hv_d : ‖v - y_c‖ < s / 2 := by simpa [mem_ball, dist_eq_norm] using hv
      have hcomp : |v.ofLp i - u_c i| ≤ ‖v - y_c‖ := by
        simpa [y_c, Real.norm_eq_abs] using PiLp.norm_apply_le (v - y_c) i
      simpa [Real.dist_eq] using hcomp.trans_lt hv_d
    have him_upper : D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m) ⊆
        ball (D.hemiBdryMap idx y_c) (L_hi * s) := by
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_ball, dist_eq_norm]
      have hv9 : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
        ball_subset_ball (by norm_num) (hsub hv)
      have hyc9 : y_c ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
        ball_subset_ball (by norm_num) hyc_mem
      have hdist := D.hemiBdryMap_dist_upper idx hv9 hyc9
      rw [hDM, hDmax] at hdist
      have hv_b : ‖v - y_c‖ < s := by simpa [mem_ball, dist_eq_norm] using hQ_sub_ball hv
      have hmul : (8 * M + 8 * rMax) * ‖v - y_c‖ < L_hi * s :=
        mul_lt_mul_of_pos_left hv_b hLhi_pos
      linarith
    have him_lower : frontier D.openSet ∩ ball (D.hemiBdryMap idx y_c) (rMin * s / 32) ⊆
        D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m) := by
      have h1 := D.frontier_inter_ball_subset_hemiBdryMap idx (y := y_c) (y_i := y_c) (ρ := s / 4)
        (r' := rMin * s / 32) (by positivity)
        (by rw [show 2 * (s / 4) = s / 2 by ring]
            exact (ball_subset_ball (by linarith)).trans hball2_17)
        (mem_ball_self (by positivity))
        (by rw [hDmin]; ring_nf; exact le_rfl)
      rw [show 2 * (s / 4) = s / 2 by ring] at h1
      exact h1.trans (image_mono hball_sub_Q)
    exact ⟨hyc_mem, hball2_17, hQ_sub_ball, hball_sub_Q, him_upper, him_lower⟩
  constructor
  · -- Part (1): Reverse Cauchy–Schwarz (`B₂`) on every dyadic cube `k ≤ -8`
    intro k m hk hsub S hS hSQ
    obtain ⟨hyc_mem, _, hQ_ball, _, him_upper, him_lower⟩ := hcube_geom k m hk hsub
    set u_c : Fin 2 → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
    set y_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u_c
    set s : ℝ := (2 : ℝ) ^ k
    have hs_pos : 0 < s := zpow_pos two_pos k
    have hs_le1 : s ≤ 1 := by
      have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      simpa [s] using this
    set P_c := D.hemiBdryMap idx y_c
    have hPc_fr : P_c ∈ frontier D.openSet := by
      have hyc1 : ‖y_c‖ ≤ 1 := by
        have : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hyc_mem
        linarith
      exact D.hemiBdryMap_mem_frontier idx hyc1
    have hQ_meas : MeasurableSet (TauCeti.dyadicCube k m) := TauCeti.measurableSet_dyadicCube k m
    have hQ9 : WithLp.toLp 2 '' TauCeti.dyadicCube k m ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
      hsub.trans (ball_subset_ball (by norm_num))
    have hS9 : WithLp.toLp 2 '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
      (image_mono hSQ).trans hQ9
    -- Cauchy–Schwarz on `Q` for `μ S = ∫⁻ u in Q, S.indicator 1 u * w u ∂volume`
    have hw_meas : Measurable w := by
      have hgv : Measurable ((ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator fun v ↦
          ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) * D.hemiJacobian idx v)) := by
        refine measurable_indicator_of_continuousOn measurableSet_ball
          (ENNReal.continuous_ofReal.comp_continuousOn ?_)
        have hsub1 : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10), ‖v‖ ≤ 1 := fun v hv ↦ by
          have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
          linarith
        exact ((D.poissonKernel_continuousOn D.zero_mem_openSet).comp
          (D.continuousOn_hemiBdryMap idx)
          fun v hv ↦ D.hemiBdryMap_mem_frontier idx (hsub1 v hv)).mul
          (hemiJacobian_continuousOn D idx)
      exact hgv.comp (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
    have hμS_eq : μ S =
        ∫⁻ u in TauCeti.dyadicCube k m, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * w u ∂volume := by
      rw [withDensity_apply _ hS]
      have h1 : ∫⁻ u in TauCeti.dyadicCube k m,
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u * w u ∂volume =
          ∫⁻ u in TauCeti.dyadicCube k m, S.indicator w u ∂volume := by
        refine setLIntegral_congr_fun hQ_meas fun u _ ↦ ?_
        by_cases hu : u ∈ S <;> simp [hu]
      rw [h1, setLIntegral_indicator hS, inter_eq_left.mpr hSQ]
    have hcs_e := ENNReal.lintegral_mul_le_Lp_mul_Lq
      (volume.restrict (TauCeti.dyadicCube k m)) Real.HolderConjugate.two_two
      ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).aemeasurable hw_meas.aemeasurable
    have hcs_sq : μ S ^ 2 ≤ volume S * ∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume := by
      have h1 : ∫⁻ u in TauCeti.dyadicCube k m,
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ^ (2 : ℝ) ∂volume = volume S := by
        have hsq : ∀ u, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u ^ (2 : ℝ) =
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
          intro u; by_cases hu : u ∈ S <;> simp [hu]
        simp_rw [hsq]
        rw [setLIntegral_indicator hS]
        simp only [setLIntegral_const, one_mul, inter_eq_left.mpr hSQ]
      rw [h1] at hcs_e
      have hpow := ENNReal.rpow_le_rpow (hμS_eq.le.trans hcs_e) (by norm_num : (0 : ℝ) ≤ 2)
      rw [ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at hpow
      exact hpow
    -- Bound `∫⁻_Q w^2` via `exists_poissonKernel_zero_reverseHolder_two` on `ball P_c (L_hi * s)`
    have hL2_w : (∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume) *
        volume (TauCeti.dyadicCube k m) ≤
        ENNReal.ofReal (C_cs ^ 2) * μ (TauCeti.dyadicCube k m) ^ 2 := by
      have hmp := PiLp.volume_preserving_toLp (Fin 2)
      have hemb := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
      have hQ_im_meas : MeasurableSet (WithLp.toLp 2 '' TauCeti.dyadicCube k m) :=
        hemb.measurableSet_image.mpr hQ_meas
      have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
          (WithLp.toLp 2 '' TauCeti.dyadicCube k m) = TauCeti.dyadicCube k m :=
        preimage_image_eq _ hemb.injective
      let g2_v : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
        (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator fun v ↦
          ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) * D.hemiJacobian idx v) ^ (2 : ℝ)
      have hg2v_meas : Measurable g2_v := by
        refine measurable_indicator_of_continuousOn measurableSet_ball
          ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).comp_continuousOn
            (ENNReal.continuous_ofReal.comp_continuousOn ?_))
        have hsub1 : ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10), ‖v‖ ≤ 1 := fun v hv ↦ by
          have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv
          linarith
        exact ((D.poissonKernel_continuousOn D.zero_mem_openSet).comp
          (D.continuousOn_hemiBdryMap idx)
          fun v hv ↦ D.hemiBdryMap_mem_frontier idx (hsub1 v hv)).mul
          (hemiJacobian_continuousOn D idx)
      have hw2_eq : ∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume =
          ∫⁻ v in WithLp.toLp 2 '' TauCeti.dyadicCube k m, g2_v v ∂volume := by
        rw [← hmp.map_eq, setLIntegral_map hQ_im_meas hg2v_meas
          (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable, hpre]
        refine setLIntegral_congr_fun hQ_meas fun u hu ↦ ?_
        have hv9 : WithLp.toLp 2 u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
          hQ9 ⟨u, hu, rfl⟩
        simp [w, g2_v, indicator_of_mem hv9]
      let f2 : Euclid3 → ℝ≥0∞ :=
        (frontier D.openSet).indicator fun Q ↦ ENNReal.ofReal (D.poissonKernel 0 Q ^ 2)
      have hf2_meas : Measurable f2 :=
        measurable_indicator_of_continuousOn isClosed_frontier.measurableSet
          (ENNReal.continuous_ofReal.comp_continuousOn
            ((D.poissonKernel_continuousOn D.zero_mem_openSet).pow 2))
      have hstep1 : ∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume ≤
          ENNReal.ofReal J_hi *
            ∫⁻ Q in ball P_c (L_hi * s), f2 Q ∂D.surfaceMeasure := by
        rw [hw2_eq]
        calc ∫⁻ v in WithLp.toLp 2 '' TauCeti.dyadicCube k m, g2_v v ∂volume
            ≤ ∫⁻ v in WithLp.toLp 2 '' TauCeti.dyadicCube k m,
                ENNReal.ofReal J_hi * (f2 (D.hemiBdryMap idx v) *
                  ENNReal.ofReal (D.hemiJacobian idx v)) ∂volume := by
              refine setLIntegral_mono_ae' hQ_im_meas (ae_of_all _ fun v hv ↦ ?_)
              have hv9 := hQ9 hv
              have hv1 : ‖v‖ ≤ 1 := by
                have : ‖v‖ < 9 / 10 := by simpa [mem_ball_zero_iff] using hv9
                linarith
              have hfr := D.hemiBdryMap_mem_frontier idx hv1
              have hk_nn := D.poissonKernel_nonneg D.zero_mem_openSet hfr
              have hJ_pos := D.hemiJacobian_pos idx hv9
              have hJ_le : D.hemiJacobian idx v ≤ J_hi := by
                have h := D.hemiJacobian_le idx hv9; rwa [hDmin, hDmax, hDM] at h
              simp only [g2_v, f2, indicator_of_mem hv9, indicator_of_mem hfr, ENNReal.rpow_two]
              rw [← ENNReal.ofReal_pow (mul_nonneg hk_nn hJ_pos.le) 2,
                ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul hJhi_pos.le]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsq : (D.poissonKernel 0 (D.hemiBdryMap idx v) * D.hemiJacobian idx v) ^ 2 =
                  D.hemiJacobian idx v *
                    (D.poissonKernel 0 (D.hemiBdryMap idx v) ^ 2 * D.hemiJacobian idx v) := by ring
              rw [hsq]
              exact mul_le_mul_of_nonneg_right hJ_le (mul_nonneg (sq_nonneg _) hJ_pos.le)
          _ = ENNReal.ofReal J_hi *
                ∫⁻ v in WithLp.toLp 2 '' TauCeti.dyadicCube k m,
                  f2 (D.hemiBdryMap idx v) * ENNReal.ofReal (D.hemiJacobian idx v) ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal J_hi *
                ∫⁻ Q in D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m),
                  f2 Q ∂D.surfaceMeasure := by
              rw [D.lintegral_surfaceMeasure_hemiBdryMap idx hQ_im_meas hQ9 hf2_meas]
          _ ≤ ENNReal.ofReal J_hi * ∫⁻ Q in ball P_c (L_hi * s), f2 Q ∂D.surfaceMeasure :=
              mul_le_mul_of_nonneg_left (lintegral_mono_set him_upper) zero_le
      have hloc_app := hloc0 D hDmin hDmax hDM hPc_fr (by positivity : 0 < L_hi * s)
      have hlint_f2 : ∫⁻ Q in ball P_c (L_hi * s), f2 Q ∂D.surfaceMeasure =
          ENNReal.ofReal
            (∫ Q in ball P_c (L_hi * s), D.poissonKernel 0 Q ^ 2 ∂D.surfaceMeasure) := by
        have hint : IntegrableOn (fun Q ↦ D.poissonKernel 0 Q ^ 2) (ball P_c (L_hi * s))
            D.surfaceMeasure :=
          (D.integrable_surfaceMeasure_of_continuousOn
            ((D.poissonKernel_continuousOn D.zero_mem_openSet).pow 2)).integrableOn
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine setLIntegral_congr_fun_ae measurableSet_ball ?_
        filter_upwards [ae_iff.mpr D.surfaceMeasure_compl_frontier] with Q hQ _
        simp [f2, indicator_of_mem hQ]
      have hσ_ge : c_lo * (R_fac * s) ^ 2 ≤ D.surfaceMeasure.real (ball P_c (L_hi * s)) := by
        have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
        have hRfac_s_le : R_fac * s ≤ L_hi * s :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hs_pos.le
        have hRfac_s_2rMax : R_fac * s ≤ 2 * D.rMax := by
          rw [hDmax]
          have h1 : R_fac ≤ 2 * rMax := min_le_right _ _
          nlinarith
        have h1 := D.surfaceMeasure_real_ball_ge hPc_fr
          (by positivity : 0 < R_fac * s) hRfac_s_2rMax
        rw [hDmin, hDmax, hDM] at h1
        exact h1.trans (measureReal_mono (ball_subset_ball hRfac_s_le) (measure_ne_top _ _))
      have hhm_ratio : D.harmonicMeasure 0 (ball P_c (L_hi * s)) ≤
          ENNReal.ofReal (C_d_r ^ (K_b + 1)) * μ (TauCeti.dyadicCube k m) := by
        have hKb : L_hi * s ≤ (2 : ℝ) ^ K_b * (rMin * s / 32) := by
          have hlog : Real.logb 2 (32 * L_hi / rMin) ≤ (K_b : ℝ) := by
            have h1 := Nat.le_ceil (Real.logb 2 (32 * L_hi / rMin))
            dsimp only [K_b]; push_cast; linarith
          have h2pow : 32 * L_hi / rMin ≤ (2 : ℝ) ^ K_b := by
            rw [← Real.rpow_natCast (2 : ℝ) K_b,
              ← Real.rpow_logb two_pos one_lt_two.ne' (by positivity : 0 < 32 * L_hi / rMin)]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog
          have h3 := (div_le_iff₀ hrMin).mp h2pow
          nlinarith
        have hsc := hhm_scale hPc_fr K_b (by positivity : 0 < rMin * s / 32) hKb
        have hlow : D.harmonicMeasure 0 (ball P_c (rMin * s / 32)) ≤
            μ (TauCeti.dyadicCube k m) := by
          rw [hμ_eq_hm hQ_meas hQ9]
          have hdiff : D.harmonicMeasure 0 (ball P_c (rMin * s / 32) \ frontier D.openSet) = 0 :=
            measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier 0)
          calc D.harmonicMeasure 0 (ball P_c (rMin * s / 32))
              ≤ D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (rMin * s / 32)) +
                  D.harmonicMeasure 0 (ball P_c (rMin * s / 32) \ frontier D.openSet) := by
                refine (measure_mono fun Q hQ ↦ ?_).trans (measure_union_le _ _)
                by_cases hfr : Q ∈ frontier D.openSet
                · exact Or.inl ⟨hfr, hQ⟩
                · exact Or.inr ⟨hQ, hfr⟩
            _ = D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (rMin * s / 32)) := by
                rw [hdiff, add_zero]
            _ ≤ D.harmonicMeasure 0 (D.hemiBdryMap idx ''
                  (WithLp.toLp 2 '' TauCeti.dyadicCube k m)) := measure_mono him_lower
        exact hsc.trans (mul_le_mul_of_nonneg_left hlow zero_le)
      have : IsProbabilityMeasure (D.harmonicMeasure 0) :=
        D.isProbabilityMeasure_harmonicMeasure D.zero_mem_openSet
      have hvol_Q : volume (TauCeti.dyadicCube k m) = ENNReal.ofReal (s ^ 2) := by
        simpa [s] using TauCeti.volume_dyadicCube k m
      have hCcs_sq_ge : J_hi * C_B2 / (c_lo * R_fac ^ 2) * (C_d_r ^ (K_b + 1)) ^ 2 ≤ C_cs ^ 2 := by
        rw [Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
        exact le_max_right _ _
      have hstep2 : ∫⁻ Q in ball P_c (L_hi * s), f2 Q ∂D.surfaceMeasure ≤
          ENNReal.ofReal (C_B2 * (c_lo * (R_fac * s) ^ 2)⁻¹) *
            D.harmonicMeasure 0 (ball P_c (L_hi * s)) ^ 2 := by
        rw [hlint_f2]
        have hinv := inv_anti₀ (by positivity : 0 < c_lo * (R_fac * s) ^ 2) hσ_ge
        calc ENNReal.ofReal (∫ Q in ball P_c (L_hi * s), D.poissonKernel 0 Q ^ 2 ∂D.surfaceMeasure)
            ≤ ENNReal.ofReal (C_B2 * (c_lo * (R_fac * s) ^ 2)⁻¹ *
                (D.harmonicMeasure 0 (ball P_c (L_hi * s))).toReal ^ 2) :=
              ENNReal.ofReal_le_ofReal (hloc_app.trans (by gcongr))
          _ = ENNReal.ofReal (C_B2 * (c_lo * (R_fac * s) ^ 2)⁻¹) *
                D.harmonicMeasure 0 (ball P_c (L_hi * s)) ^ 2 := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal (measure_ne_top _ _)]
      calc (∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume) *
              volume (TauCeti.dyadicCube k m)
          ≤ (ENNReal.ofReal J_hi * (ENNReal.ofReal (C_B2 * (c_lo * (R_fac * s) ^ 2)⁻¹) *
              (ENNReal.ofReal (C_d_r ^ (K_b + 1)) * μ (TauCeti.dyadicCube k m)) ^ 2)) *
              ENNReal.ofReal (s ^ 2) := by
            rw [hvol_Q]
            gcongr
            exact hstep1.trans (mul_le_mul_of_nonneg_left
              (hstep2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left' hhm_ratio 2) zero_le))
              zero_le)
        _ = ENNReal.ofReal (J_hi * C_B2 / (c_lo * R_fac ^ 2) * (C_d_r ^ (K_b + 1)) ^ 2) *
              μ (TauCeti.dyadicCube k m) ^ 2 := by
            rw [mul_pow (ENNReal.ofReal (C_d_r ^ (K_b + 1))),
              ← ENNReal.ofReal_pow (by positivity) 2]
            have hr : ENNReal.ofReal J_hi * (ENNReal.ofReal (C_B2 * (c_lo * (R_fac * s) ^ 2)⁻¹) *
                (ENNReal.ofReal ((C_d_r ^ (K_b + 1)) ^ 2) * μ (TauCeti.dyadicCube k m) ^ 2)) *
                ENNReal.ofReal (s ^ 2) =
                (ENNReal.ofReal J_hi * ENNReal.ofReal (C_B2 * (c_lo * (R_fac * s) ^ 2)⁻¹) *
                  ENNReal.ofReal ((C_d_r ^ (K_b + 1)) ^ 2) * ENNReal.ofReal (s ^ 2)) *
                μ (TauCeti.dyadicCube k m) ^ 2 := by ring
            rw [hr]
            congr 1
            rw [← ENNReal.ofReal_mul hJhi_pos.le, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            field_simp [hclo_pos.ne', hRfac_pos.ne', hs_pos.ne']
        _ ≤ ENNReal.ofReal (C_cs ^ 2) * μ (TauCeti.dyadicCube k m) ^ 2 := by gcongr
    calc μ S ^ 2 * volume (TauCeti.dyadicCube k m)
        ≤ (volume S * ∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume) *
            volume (TauCeti.dyadicCube k m) := mul_le_mul_of_nonneg_right hcs_sq zero_le
      _ = volume S * ((∫⁻ u in TauCeti.dyadicCube k m, w u ^ (2 : ℝ) ∂volume) *
            volume (TauCeti.dyadicCube k m)) := by ring
      _ ≤ volume S * (ENNReal.ofReal (C_cs ^ 2) * μ (TauCeti.dyadicCube k m) ^ 2) :=
          mul_le_mul_of_nonneg_left hL2_w zero_le
      _ = ENNReal.ofReal (C_cs ^ 2) * volume S * μ (TauCeti.dyadicCube k m) ^ 2 := by ring
  · -- Part (2): Parent-child doubling for `μ` on dyadic cubes `k + 1 ≤ -8`
    intro k m m' hk hsub' hpar
    have hsub : WithLp.toLp 2 '' TauCeti.dyadicCube k m ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) := (image_mono hpar).trans hsub'
    obtain ⟨hyc_mem, _, _, _, _, him_lower⟩ := hcube_geom k m (by omega) hsub
    set u_c : Fin 2 → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k
    set y_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u_c
    set s : ℝ := (2 : ℝ) ^ k
    have hs_pos : 0 < s := zpow_pos two_pos k
    set P_c := D.hemiBdryMap idx y_c
    have hPc_fr : P_c ∈ frontier D.openSet := by
      have hyc1 : ‖y_c‖ ≤ 1 := by
        have : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hyc_mem
        linarith
      exact D.hemiBdryMap_mem_frontier idx hyc1
    have hQ'_im_sub : D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube (k + 1) m') ⊆
        ball P_c (3 * L_hi * s) := by
      rintro _ ⟨v, ⟨u, hu, rfl⟩, rfl⟩
      rw [mem_ball, dist_eq_norm]
      have hv9 : WithLp.toLp 2 u ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
        ball_subset_ball (by norm_num) (hsub' ⟨u, hu, rfl⟩)
      have hyc9 : y_c ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
        ball_subset_ball (by norm_num) hyc_mem
      have hdist := D.hemiBdryMap_dist_upper idx hv9 hyc9
      rw [hDM, hDmax] at hdist
      have huc_in' : u_c ∈ TauCeti.dyadicCube (k + 1) m' :=
        hpar (TauCeti.centre_mem_dyadicCube k m)
      have hpi : dist u u_c < (2 : ℝ) ^ (k + 1) := TauCeti.dist_lt_of_mem_dyadicCube hu huc_in'
      have h2s : (2 : ℝ) ^ (k + 1) = 2 * s := by
        dsimp only [s]; rw [zpow_add_one₀ two_ne_zero, mul_comm]
      have hnorm_lt : ‖WithLp.toLp 2 u - y_c‖ < 3 * s := by
        have hcoord : ∀ i : Fin 2, |u i - u_c i| < 2 * s := fun i ↦ by
          have := (dist_le_pi_dist u u_c i).trans_lt hpi
          simpa [Real.dist_eq, h2s] using this
        have hsq : ‖WithLp.toLp 2 u - y_c‖ ^ 2 < (3 * s) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [y_c, PiLp.sub_apply, Real.norm_eq_abs]
          have h0 : |u 0 - u_c 0| ^ 2 ≤ (2 * s) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcoord 0).le 2
          have h1 : |u 1 - u_c 1| ^ 2 ≤ (2 * s) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcoord 1).le 2
          nlinarith [sq_pos_of_pos hs_pos]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hmul : (8 * M + 8 * rMax) * ‖WithLp.toLp 2 u - y_c‖ < 3 * L_hi * s := by
        have : (8 * M + 8 * rMax) * (3 * s) = 3 * L_hi * s := by dsimp only [L_hi]; ring
        rw [← this]; exact mul_lt_mul_of_pos_left hnorm_lt hLhi_pos
      linarith
    have hKd : 3 * L_hi * s ≤ (2 : ℝ) ^ K_d * (rMin * s / 32) := by
      have hlog : Real.logb 2 (128 * L_hi / rMin) ≤ (K_d : ℝ) := by
        have h1 := Nat.le_ceil (Real.logb 2 (128 * L_hi / rMin))
        dsimp only [K_d]; push_cast; linarith
      have h2pow : 128 * L_hi / rMin ≤ (2 : ℝ) ^ K_d := by
        rw [← Real.rpow_natCast (2 : ℝ) K_d,
          ← Real.rpow_logb two_pos one_lt_two.ne' (by positivity : 0 < 128 * L_hi / rMin)]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog
      have h3 := (div_le_iff₀ hrMin).mp h2pow
      nlinarith
    have hQ9 : WithLp.toLp 2 '' TauCeti.dyadicCube k m ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
      hsub.trans (ball_subset_ball (by norm_num))
    have hQ'9 : WithLp.toLp 2 '' TauCeti.dyadicCube (k + 1) m' ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
      hsub'.trans (ball_subset_ball (by norm_num))
    rw [hμ_eq_hm (TauCeti.measurableSet_dyadicCube (k + 1) m') hQ'9,
      hμ_eq_hm (TauCeti.measurableSet_dyadicCube k m) hQ9]
    have hlow : D.harmonicMeasure 0 (ball P_c (rMin * s / 32)) ≤
        D.harmonicMeasure 0 (D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m)) := by
      have hdiff : D.harmonicMeasure 0 (ball P_c (rMin * s / 32) \ frontier D.openSet) = 0 :=
        measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier 0)
      calc D.harmonicMeasure 0 (ball P_c (rMin * s / 32))
          ≤ D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (rMin * s / 32)) +
              D.harmonicMeasure 0 (ball P_c (rMin * s / 32) \ frontier D.openSet) := by
            refine (measure_mono fun Q hQ ↦ ?_).trans (measure_union_le _ _)
            by_cases hfr : Q ∈ frontier D.openSet
            · exact Or.inl ⟨hfr, hQ⟩
            · exact Or.inr ⟨hQ, hfr⟩
        _ = D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (rMin * s / 32)) := by
            rw [hdiff, add_zero]
        _ ≤ D.harmonicMeasure 0 (D.hemiBdryMap idx ''
              (WithLp.toLp 2 '' TauCeti.dyadicCube k m)) := measure_mono him_lower
    calc D.harmonicMeasure 0 (D.hemiBdryMap idx ''
            (WithLp.toLp 2 '' TauCeti.dyadicCube (k + 1) m'))
        ≤ D.harmonicMeasure 0 (ball P_c (3 * L_hi * s)) := measure_mono hQ'_im_sub
      _ ≤ ENNReal.ofReal D_μ * D.harmonicMeasure 0 (ball P_c (rMin * s / 32)) :=
          hhm_scale hPc_fr K_d (by positivity) hKd
      _ ≤ ENNReal.ofReal D_μ * D.harmonicMeasure 0
            (D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k m)) :=
          mul_le_mul_of_nonneg_left hlow zero_le

private lemma measurableSet_preimage_hemiBdryMap_inter (D : SmoothStarDomain) (idx : Fin 3 × Bool)
    {S : Set (Fin 2 → ℝ)} (hS : MeasurableSet S)
    (hS9 : WithLp.toLp 2 '' S ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10))
    {E : Set Euclid3} (hE : MeasurableSet E) :
    MeasurableSet (S ∩ (fun u : Fin 2 → ℝ ↦ D.hemiBdryMap idx (WithLp.toLp 2 u)) ⁻¹' E) := by
  let U : Set (Fin 2 → ℝ) := (WithLp.toLp 2 : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) ⁻¹'
    ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)
  have hU_open : IsOpen U := isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
  have hS_sub_U : S ⊆ U := fun u hu ↦ hS9 ⟨u, hu, rfl⟩
  let g : U → Euclid3 := fun u ↦ D.hemiBdryMap idx (WithLp.toLp 2 u.1)
  have hg_cont : Continuous g :=
    (D.continuousOn_hemiBdryMap idx).comp_continuous
      ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val) fun u ↦ u.2
  have hemb : MeasurableEmbedding (Subtype.val : U → Fin 2 → ℝ) :=
    MeasurableEmbedding.subtype_coe hU_open.measurableSet
  have hpre_meas : MeasurableSet ((Subtype.val : U → Fin 2 → ℝ) '' (g ⁻¹' E)) :=
    hemb.measurableSet_image.mpr (hE.preimage hg_cont.measurable)
  have heq : S ∩ (fun u : Fin 2 → ℝ ↦ D.hemiBdryMap idx (WithLp.toLp 2 u)) ⁻¹' E =
      S ∩ ((Subtype.val : U → Fin 2 → ℝ) '' (g ⁻¹' E)) := by
    ext u; constructor
    · rintro ⟨huS, huE⟩; exact ⟨huS, ⟨⟨u, hS_sub_U huS⟩, huE, rfl⟩⟩
    · rintro ⟨huS, ⟨v, hvE, rfl⟩⟩; exact ⟨huS, hvE⟩
  rw [heq]
  exact hS.inter hpre_meas

/-- Single dyadic cube quantitative $A_\infty$ estimate in hemisphere chart `idx`. -/
private lemma hemi_single_cube_aInfty (D : SmoothStarDomain) {rMin rMax M C_cs D_μ : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (_hM : 0 ≤ M)
    (hDmin : D.rMin = rMin) (hDmax : D.rMax = rMax) (hDM : D.M = M)
    (hCcs : 1 ≤ C_cs) (hDμ : 1 ≤ D_μ) (idx : Fin 3 × Bool)
    (hb2_c : ∀ (k : ℤ) (m : Fin 2 → ℤ), k ≤ -8 →
      (WithLp.toLp 2 '' TauCeti.dyadicCube k m) ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
      ∀ {S : Set (Fin 2 → ℝ)}, MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
        (volume.withDensity (fun u ↦
          (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
            (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
              D.hemiJacobian idx v)) (WithLp.toLp 2 u)) S) ^ 2 *
          volume (TauCeti.dyadicCube k m) ≤
        ENNReal.ofReal (C_cs ^ 2) * volume S *
          (volume.withDensity (fun u ↦
            (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
              (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
                D.hemiJacobian idx v)) (WithLp.toLp 2 u)) (TauCeti.dyadicCube k m)) ^ 2)
    (hdoub_c : ∀ (k : ℤ) (m m' : Fin 2 → ℤ), k ≤ -9 →
      (WithLp.toLp 2 '' TauCeti.dyadicCube (k + 1) m') ⊆
        ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
      TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
        volume.withDensity (fun u ↦
          (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
            (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
              D.hemiJacobian idx v)) (WithLp.toLp 2 u)) (TauCeti.dyadicCube (k + 1) m') ≤
        ENNReal.ofReal D_μ *
          volume.withDensity (fun u ↦
            (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
              (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
                D.hemiJacobian idx v)) (WithLp.toLp 2 u)) (TauCeti.dyadicCube k m))
    {Q₀ : Euclid3} {r : ℝ} {E : Set Euclid3} (hE : MeasurableSet E)
    {k₀ : ℤ} {m₀ : Fin 2 → ℤ} (hk₀ : k₀ ≤ -8)
    (hsub : WithLp.toLp 2 '' TauCeti.dyadicCube k₀ m₀ ⊆
      ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25))
    {C_hm_rat : ℝ} (hCrat : 0 < C_hm_rat)
    (hhm_rat : D.harmonicMeasure 0 (ball Q₀ r) ≤
      ENNReal.ofReal C_hm_rat *
        D.harmonicMeasure 0 (D.hemiBdryMap idx ''
          (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ m₀))) :
    let δ_r : ℝ := 1 - 1 / (4 * C_cs ^ 2)
    let γ : ℝ := -Real.log δ_r / Real.log (2 * D_μ)
    let J_hi : ℝ := 3 * rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
    D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
        D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ m₀)) *
        D.harmonicMeasure 0 (ball Q₀ r) ^ γ ≤
      ENNReal.ofReal (J_hi * (8 : ℝ) ^ γ * C_hm_rat ^ γ * ((2 : ℝ) ^ k₀) ^ 2) *
        D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
  intro δ_r γ J_hi
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  have h4C2 : 4 ≤ 4 * C_cs ^ 2 := by nlinarith
  have hδ_pos : 0 < δ_r := by
    dsimp only [δ_r]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hδ_lt1 : δ_r < 1 := by
    dsimp only [δ_r]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < 4 * C_cs ^ 2)]
  have hγ_pos : 0 < γ :=
    div_pos (neg_pos.mpr (Real.log_neg hδ_pos hδ_lt1)) (Real.log_pos (by linarith))
  have hJhi_pos : 0 < J_hi := by
    have : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have : IsProbabilityMeasure (D.harmonicMeasure 0) :=
    D.isProbabilityMeasure_harmonicMeasure D.zero_mem_openSet
  set Q := TauCeti.dyadicCube k₀ m₀
  have hQ_meas : MeasurableSet Q := TauCeti.measurableSet_dyadicCube k₀ m₀
  have hQ9 : WithLp.toLp 2 '' Q ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    hsub.trans (ball_subset_ball (by norm_num))
  let F : Set (Fin 2 → ℝ) :=
    Q ∩ (fun u ↦ D.hemiBdryMap idx (WithLp.toLp 2 u)) ⁻¹' (E ∩ ball Q₀ r)
  have hF_meas : MeasurableSet F :=
    measurableSet_preimage_hemiBdryMap_inter D idx hQ_meas hQ9 (hE.inter measurableSet_ball)
  have hF_sub : F ⊆ Q := inter_subset_left
  have hF9 : WithLp.toLp 2 '' F ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) :=
    (image_mono hF_sub).trans hQ9
  let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun u ↦
    (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
      (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
        D.hemiJacobian idx v)) (WithLp.toLp 2 u)
  let μ : Measure (Fin 2 → ℝ) := volume.withDensity w
  have hμQ_eq : μ Q = D.harmonicMeasure 0 (D.hemiBdryMap idx '' (WithLp.toLp 2 '' Q)) :=
    withDensity_hemi_eq_harmonicMeasure D idx hQ_meas hQ9
  have hμF_eq : μ F = D.harmonicMeasure 0 (D.hemiBdryMap idx '' (WithLp.toLp 2 '' F)) :=
    withDensity_hemi_eq_harmonicMeasure D idx hF_meas hF9
  have hμQ_top : μ Q ≠ ∞ := hμQ_eq ▸ measure_ne_top _ _
  have hcube_eq (j : ℤ) (m : Fin 2 → ℤ) :
      PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf j m = TauCeti.dyadicCube (-j) m :=
    PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf_eq_tauCeti_dyadicCube j m
  have hdy_ai := PaperLib.Analysis.HarmonicAnalysis.dyadicCubeOf_aInfty_of_b2_doubling
    (ι := Fin 2) hCcs hDμ (k₀ := -k₀) (m₀ := m₀) (μ := μ) (by simpa [Q, hcube_eq] using hμQ_top)
    (fun k m hk hsub' S hS hSQ ↦ by
      simp only [hcube_eq, neg_neg] at hsub' hSQ ⊢
      exact hb2_c (-k) m (by omega) ((image_mono hsub').trans hsub) hS hSQ)
    (fun k m m' hk hsub' hpar ↦ by
      have hsub_neg : -(k - 1) = -k + 1 := by omega
      simp only [hcube_eq, neg_neg, hsub_neg] at hsub' hpar ⊢
      obtain ⟨x, hx⟩ := TauCeti.dyadicCube_nonempty (-k) m
      have hpar_sub := (TauCeti.dyadicCube_subset_or_disjoint (by omega) m' m₀).resolve_right
        (Set.not_disjoint_iff.mpr ⟨x, hpar hx, hsub' hx⟩)
      exact hdoub_c (-k) m m' (by omega) ((image_mono hpar_sub).trans hsub) hpar)
    hF_meas (by simpa [Q, hcube_eq] using hF_sub)
  simp only [hcube_eq, neg_neg] at hdy_ai
  have hσ_im : D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
      D.hemiBdryMap idx '' (WithLp.toLp 2 '' Q)) ≤ ENNReal.ofReal J_hi * volume F := by
    have him_eq : (E ∩ ball Q₀ r) ∩ D.hemiBdryMap idx '' (WithLp.toLp 2 '' Q) =
        D.hemiBdryMap idx '' (WithLp.toLp 2 '' F) := by
      ext P; constructor
      · rintro ⟨hPE, ⟨v, ⟨u, huQ, rfl⟩, rfl⟩⟩
        exact ⟨WithLp.toLp 2 u, ⟨u, ⟨huQ, hPE⟩, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨u, ⟨huQ, huE⟩, rfl⟩, rfl⟩
        exact ⟨huE, ⟨WithLp.toLp 2 u, ⟨u, huQ, rfl⟩, rfl⟩⟩
    rw [him_eq]
    have hemb := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding
    have hF_im_meas : MeasurableSet (WithLp.toLp 2 '' F) := hemb.measurableSet_image.mpr hF_meas
    have h1 := D.lintegral_surfaceMeasure_hemiBdryMap idx hF_im_meas hF9 (f := fun _ ↦ 1)
      measurable_const
    simp only [setLIntegral_one, one_mul] at h1
    rw [h1]
    have hmp := PiLp.volume_preserving_toLp (Fin 2)
    have hvolF : volume (WithLp.toLp 2 '' F) = volume F := by
      rw [← hmp.map_eq,
        Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable hF_im_meas,
        preimage_image_eq F (WithLp.toLp_injective 2)]
    calc ∫⁻ v in WithLp.toLp 2 '' F, ENNReal.ofReal (D.hemiJacobian idx v) ∂volume
        ≤ ∫⁻ _ in WithLp.toLp 2 '' F, ENNReal.ofReal J_hi ∂volume := by
          refine setLIntegral_mono_ae' hF_im_meas (ae_of_all _ fun v hv ↦ ?_)
          have hJ := D.hemiJacobian_le idx (hF9 hv)
          rw [hDmin, hDmax, hDM] at hJ
          exact ENNReal.ofReal_le_ofReal hJ
      _ = ENNReal.ofReal J_hi * volume (WithLp.toLp 2 '' F) := by rw [setLIntegral_const]
      _ = ENNReal.ofReal J_hi * volume F := by rw [hvolF]
  have hμF_le : μ F ≤ D.harmonicMeasure 0 (E ∩ ball Q₀ r) := by
    rw [hμF_eq]
    refine measure_mono ?_
    rintro _ ⟨_, ⟨u, ⟨_, huE⟩, rfl⟩, rfl⟩
    exact huE
  have hvolQ : volume Q = ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ 2) := by
    simpa [Q] using TauCeti.volume_dyadicCube k₀ m₀
  calc D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
          D.hemiBdryMap idx '' (WithLp.toLp 2 '' Q)) * D.harmonicMeasure 0 (ball Q₀ r) ^ γ
      ≤ (ENNReal.ofReal J_hi * volume F) * (ENNReal.ofReal C_hm_rat * μ Q) ^ γ := by
        rw [hμQ_eq]
        exact mul_le_mul' hσ_im (ENNReal.rpow_le_rpow hhm_rat hγ_pos.le)
    _ = ENNReal.ofReal J_hi * ENNReal.ofReal (C_hm_rat ^ γ) * (volume F * μ Q ^ γ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hγ_pos.le, ENNReal.ofReal_rpow_of_pos hCrat]; ring
    _ ≤ ENNReal.ofReal J_hi * ENNReal.ofReal (C_hm_rat ^ γ) *
          (ENNReal.ofReal ((8 : ℝ) ^ γ) * volume Q * μ F ^ γ) :=
        mul_le_mul_of_nonneg_left hdy_ai zero_le
    _ ≤ ENNReal.ofReal J_hi * ENNReal.ofReal (C_hm_rat ^ γ) *
          (ENNReal.ofReal ((8 : ℝ) ^ γ) * ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ 2) *
            D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ) := by
        rw [hvolQ]; gcongr
    _ = ENNReal.ofReal (J_hi * (8 : ℝ) ^ γ * C_hm_rat ^ γ * ((2 : ℝ) ^ k₀) ^ 2) *
          D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
        have hr : ENNReal.ofReal J_hi * ENNReal.ofReal (C_hm_rat ^ γ) *
            (ENNReal.ofReal ((8 : ℝ) ^ γ) * ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ 2) *
              D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ) =
            (ENNReal.ofReal J_hi * ENNReal.ofReal ((8 : ℝ) ^ γ) * ENNReal.ofReal (C_hm_rat ^ γ) *
              ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ 2)) *
            D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by ring
        rw [hr]; congr 1
        rw [← ENNReal.ofReal_mul hJhi_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hJhi_pos.le (Real.rpow_nonneg (by norm_num) _)),
          ← ENNReal.ofReal_mul (by positivity)]

/-- Finite dyadic cover of `frontier D.openSet` across all 6 hemisphere charts at scale `2⁻⁹`. -/
private lemma macro_cube_cover (D : SmoothStarDomain) :
    ∃ idxAll : Finset ((Fin 3 × Bool) × (ℤ × ℤ)),
      idxAll.card = 6 * 1025 ^ 2 ∧
      frontier D.openSet ⊆ ⋃ p ∈ idxAll,
        D.hemiBdryMap p.1 '' (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) ![p.2.1, p.2.2] ∩
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 6)) := by
  obtain ⟨M_grid, hM_grid⟩ : ∃ M_grid : ℤ, M_grid = 512 := ⟨512, rfl⟩
  let I : Finset ℤ := Finset.Icc (-M_grid) M_grid
  have hI_card : I.card = 1025 := by
    change (Finset.Icc (-M_grid) M_grid).card = 1025
    rw [Int.card_Icc, hM_grid]; norm_num
  let grid : Finset (ℤ × ℤ) := I ×ˢ I
  have hg : grid.card = 1025 ^ 2 := by
    change (I ×ˢ I).card = 1025 ^ 2
    rw [Finset.card_product, hI_card]; norm_num
  let idxAll : Finset ((Fin 3 × Bool) × (ℤ × ℤ)) := Finset.univ ×ˢ grid
  have hidx_card : idxAll.card = 6 * 1025 ^ 2 := by
    change (Finset.univ ×ˢ grid).card = 6 * 1025 ^ 2
    rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, hg]
  refine ⟨idxAll, hidx_card, fun P hP ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := D.range_bdryMap ▸ hP
  obtain ⟨idx, u, hu_mem, hu_eq⟩ := exists_hemiChart_mem_closedBall θ
  have hu_norm : ‖u‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hu_mem
  set m : Fin 2 → ℤ := TauCeti.dyadicIndex (-9) u.ofLp
  have hm_bnd : ∀ i : Fin 2, m i ∈ I := fun i ↦ by
    have hcomp : |u.ofLp i| ≤ 5 / 6 :=
      (show |u.ofLp i| ≤ ‖u‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i).trans
        hu_norm
    have h1 : u.ofLp i / (2 : ℝ) ^ (-9 : ℤ) = u.ofLp i * 512 := by norm_num; ring
    have hlo : (-512 : ℝ) ≤ u.ofLp i / (2 : ℝ) ^ (-9 : ℤ) := by
      rw [h1]; linarith [(abs_le.mp hcomp).1]
    have hhi : u.ofLp i / (2 : ℝ) ^ (-9 : ℤ) ≤ 512 := by
      rw [h1]; linarith [(abs_le.mp hcomp).2]
    change m i ∈ Finset.Icc (-M_grid) M_grid
    rw [Finset.mem_Icc, hM_grid]
    dsimp only [m]
    rw [TauCeti.dyadicIndex_apply]
    constructor
    · exact Int.le_floor.mpr (by exact_mod_cast hlo)
    · have : (⌊u.ofLp i / (2 : ℝ) ^ (-9 : ℤ)⌋ : ℝ) ≤ 512 := (Int.floor_le _).trans hhi
      exact_mod_cast this
  refine mem_iUnion₂.mpr ⟨(idx, (m 0, m 1)),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hm_bnd 0, hm_bnd 1⟩⟩, ?_⟩
  refine ⟨u, ⟨⟨u.ofLp, ?_, rfl⟩, hu_mem⟩, ?_⟩
  · rw [TauCeti.mem_dyadicCube]; ext i; fin_cases i <;> simp [m]
  · rw [← hθ, SmoothStarDomain.hemiBdryMap_def, SmoothStarDomain.bdryMap_apply, hu_eq]

/-- Macroscopic-scale (`r > rMin / 16384`) quantitative $A_\infty$ bound via a fixed dyadic
covering of all 6 hemisphere charts at level `k₀ = -9`. -/
private lemma surfaceMeasure_aInfty_macro (D : SmoothStarDomain) {rMin rMax M C_cs D_μ C_d_r : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M)
    (hDmin : D.rMin = rMin) (hDmax : D.rMax = rMax) (hDM : D.M = M)
    (hCcs : 1 ≤ C_cs) (hDμ : 1 ≤ D_μ) (hCdr_ge1 : 1 ≤ C_d_r)
    (hcube_D : ∀ idx : Fin 3 × Bool,
      (∀ (k : ℤ) (m : Fin 2 → ℤ), k ≤ -8 →
        (WithLp.toLp 2 '' TauCeti.dyadicCube k m) ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
        ∀ {S : Set (Fin 2 → ℝ)}, MeasurableSet S → S ⊆ TauCeti.dyadicCube k m →
          (volume.withDensity (fun u ↦
            (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
              (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
                D.hemiJacobian idx v)) (WithLp.toLp 2 u)) S) ^ 2 *
            volume (TauCeti.dyadicCube k m) ≤
          ENNReal.ofReal (C_cs ^ 2) * volume S *
            (volume.withDensity (fun u ↦
              (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
                (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
                  D.hemiJacobian idx v)) (WithLp.toLp 2 u)) (TauCeti.dyadicCube k m)) ^ 2) ∧
      (∀ (k : ℤ) (m m' : Fin 2 → ℤ), k ≤ -9 →
        (WithLp.toLp 2 '' TauCeti.dyadicCube (k + 1) m') ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) →
        TauCeti.dyadicCube k m ⊆ TauCeti.dyadicCube (k + 1) m' →
          volume.withDensity (fun u ↦
            (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
              (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
                D.hemiJacobian idx v)) (WithLp.toLp 2 u)) (TauCeti.dyadicCube (k + 1) m') ≤
          ENNReal.ofReal D_μ *
            volume.withDensity (fun u ↦
              (ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10)).indicator
                (fun v ↦ ENNReal.ofReal (D.poissonKernel 0 (D.hemiBdryMap idx v) *
                  D.hemiJacobian idx v)) (WithLp.toLp 2 u)) (TauCeti.dyadicCube k m)))
    (hhm_scale : ∀ {P : Euclid3}, P ∈ frontier D.openSet → ∀ {r₁ r₂ : ℝ} (K : ℕ),
      0 < r₁ → r₂ ≤ (2 : ℝ) ^ K * r₁ →
      D.harmonicMeasure 0 (closedBall P r₂) ≤
        ENNReal.ofReal (C_d_r ^ (K + 1)) * D.harmonicMeasure 0 (ball P r₁))
    {Q₀ : Euclid3} (hQ₀ : Q₀ ∈ frontier D.openSet)
    {r : ℝ} (hr_lg : rMin / 16384 < r)
    {E : Set Euclid3} (hE : MeasurableSet E) :
    let δ_r : ℝ := 1 - 1 / (4 * C_cs ^ 2)
    let γ : ℝ := -Real.log δ_r / Real.log (2 * D_μ)
    let J_hi : ℝ := 3 * rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
    let c_lo : ℝ := surfaceLowerConst rMin rMax M
    let K_lg : ℕ := Nat.ceil (Real.logb 2 (32768 * rMax / rMin)) + 1
    let C_lg : ℝ := (6 * (1025 ^ 2 : ℝ)) * J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_lg + 1)) ^ γ *
      ((1 / 512) ^ 2 / (c_lo * (rMin / 16384) ^ 2))
    D.surfaceMeasure (E ∩ ball Q₀ r) * D.harmonicMeasure 0 (ball Q₀ r) ^ γ ≤
      ENNReal.ofReal C_lg * D.surfaceMeasure (ball Q₀ r) *
        D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
  intro δ_r γ J_hi c_lo K_lg C_lg
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  have hclo_pos : 0 < c_lo := surfaceLowerConst_pos hrMin hrMax hM
  have hJhi_pos : 0 < J_hi := by
    have : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  obtain ⟨idxAll, hidx_card, hcov_macro⟩ := macro_cube_cover D
  let cubeOf : (Fin 3 × Bool) × (ℤ × ℤ) → Set Euclid3 := fun p ↦
    D.hemiBdryMap p.1 '' (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) ![p.2.1, p.2.2] ∩
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 6))
  have hterm_macro : ∀ p ∈ idxAll,
      D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ cubeOf p) * D.harmonicMeasure 0 (ball Q₀ r) ^ γ ≤
      ENNReal.ofReal (J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_lg + 1)) ^ γ * (1 / 512 : ℝ) ^ 2) *
        D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
    intro p _
    set idx := p.1
    set m : Fin 2 → ℤ := ![p.2.1, p.2.2]
    by_cases hne : (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m ∩
        closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 6)).Nonempty
    · obtain ⟨v₀, ⟨u₀, hu₀, rfl⟩, hv₀_mem⟩ := hne
      have hQ_sub21 : WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_ball_zero_iff]
        have hpi : dist u u₀ < (2 : ℝ) ^ (-9 : ℤ) := TauCeti.dist_lt_of_mem_dyadicCube hu hu₀
        have h29 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 := by norm_num
        have hsq : ‖WithLp.toLp 2 u - WithLp.toLp 2 u₀‖ ^ 2 < (1 / 256 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Real.norm_eq_abs]
          have h0 : |u 0 - u₀ 0| < 1 / 512 := by
            have := (dist_le_pi_dist u u₀ 0).trans_lt hpi
            simpa [Real.dist_eq, h29] using this
          have h1 : |u 1 - u₀ 1| < 1 / 512 := by
            have := (dist_le_pi_dist u u₀ 1).trans_lt hpi
            simpa [Real.dist_eq, h29] using this
          have h0s : |u 0 - u₀ 0| ^ 2 ≤ (1 / 512 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h0.le 2
          have h1s : |u 1 - u₀ 1| ^ 2 ≤ (1 / 512 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1.le 2
          linarith
        have hd : ‖WithLp.toLp 2 u - WithLp.toLp 2 u₀‖ < 1 / 256 :=
          lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
        have hv0 : ‖WithLp.toLp 2 u₀‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hv₀_mem
        have htri : ‖WithLp.toLp 2 u‖ ≤ ‖WithLp.toLp 2 u - WithLp.toLp 2 u₀‖ +
            ‖WithLp.toLp 2 u₀‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (WithLp.toLp 2 u - WithLp.toLp 2 u₀) (WithLp.toLp 2 u₀)
        linarith
      have hhm_macro : D.harmonicMeasure 0 (ball Q₀ r) ≤
          ENNReal.ofReal (C_d_r ^ (K_lg + 1)) *
            D.harmonicMeasure 0 (D.hemiBdryMap idx ''
              (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m)) := by
        set u_c : Fin 2 → ℝ := fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ (-9 : ℤ)
        set y_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u_c
        set P_c := D.hemiBdryMap idx y_c
        have hyc_in : y_c ∈ WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m :=
          ⟨u_c, TauCeti.centre_mem_dyadicCube (-9) m, rfl⟩
        have hPc_fr : P_c ∈ frontier D.openSet := by
          have h1 : ‖y_c‖ ≤ 1 := by
            have : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hQ_sub21 hyc_in
            linarith
          exact D.hemiBdryMap_mem_frontier idx h1
        have hball_low : frontier D.openSet ∩ ball P_c (rMin / 16384) ⊆
            D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m) := by
          have hball_sub_Q : ball y_c (1 / 1024) ⊆
              WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m := fun v hv ↦ by
            refine ⟨v.ofLp, TauCeti.ball_subset_dyadicCube (-9) m ?_, rfl⟩
            rw [mem_ball, dist_pi_lt_iff (by positivity)]
            intro i
            have hcomp : |v.ofLp i - u_c i| ≤ ‖v - y_c‖ := by
              simpa [y_c, Real.norm_eq_abs] using PiLp.norm_apply_le (v - y_c) i
            have hv_d : ‖v - y_c‖ < 1 / 1024 := by simpa [mem_ball, dist_eq_norm] using hv
            have h29 : (2 : ℝ) ^ (-9 : ℤ) / 2 = 1 / 1024 := by norm_num
            rw [Real.dist_eq, h29]
            exact hcomp.trans_lt hv_d
          have hsub17 : ball y_c (1 / 1024) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
            fun v hv ↦ by
              rw [mem_ball_zero_iff]
              have h1 : ‖v - y_c‖ < 1 / 1024 := by simpa [mem_ball, dist_eq_norm] using hv
              have h2 : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hQ_sub21 hyc_in
              have htri : ‖v‖ ≤ ‖v - y_c‖ + ‖y_c‖ := by
                simpa [sub_add_cancel] using norm_add_le (v - y_c) y_c
              linarith
          have h1 := D.frontier_inter_ball_subset_hemiBdryMap idx (y := y_c) (y_i := y_c)
            (ρ := 1 / 2048) (r' := rMin / 16384) (by positivity)
            (by rwa [show 2 * (1 / 2048 : ℝ) = 1 / 1024 by norm_num])
            (mem_ball_self (by positivity)) (by rw [hDmin]; linarith)
          rw [show 2 * (1 / 2048 : ℝ) = 1 / 1024 by norm_num] at h1
          exact h1.trans (image_mono hball_sub_Q)
        have hKlg : 2 * rMax ≤ (2 : ℝ) ^ K_lg * (rMin / 16384) := by
          have hlog : Real.logb 2 (32768 * rMax / rMin) ≤ (K_lg : ℝ) := by
            have h1 := Nat.le_ceil (Real.logb 2 (32768 * rMax / rMin))
            dsimp only [K_lg]; push_cast; linarith
          have hxpos : 0 < 32768 * rMax / rMin := by positivity
          have h2pow : 32768 * rMax / rMin ≤ (2 : ℝ) ^ K_lg := by
            rw [← Real.rpow_natCast (2 : ℝ) K_lg, ← Real.rpow_logb two_pos one_lt_two.ne' hxpos]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog
          have h3 := (div_le_iff₀ hrMin).mp h2pow
          linarith
        have hfr_in_cb : frontier D.openSet ⊆ closedBall P_c (2 * rMax) := fun Q hQ ↦ by
          rw [mem_closedBall, dist_eq_norm]
          have h1 : ‖Q‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier hQ
          have h2 : ‖P_c‖ ≤ rMax := hDmax ▸ D.norm_le_rMax_of_mem_frontier hPc_fr
          exact (norm_sub_le Q P_c).trans (by linarith)
        have hhm_univ_le : D.harmonicMeasure 0 (ball Q₀ r) ≤
            D.harmonicMeasure 0 (closedBall P_c (2 * rMax)) := by
          have hdiff : D.harmonicMeasure 0 (ball Q₀ r \ frontier D.openSet) = 0 :=
            measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier 0)
          calc D.harmonicMeasure 0 (ball Q₀ r)
              ≤ D.harmonicMeasure 0 (frontier D.openSet) +
                  D.harmonicMeasure 0 (ball Q₀ r \ frontier D.openSet) := by
                refine (measure_mono fun P hP ↦ ?_).trans (measure_union_le _ _)
                by_cases hfr : P ∈ frontier D.openSet
                · exact Or.inl hfr
                · exact Or.inr ⟨hP, hfr⟩
            _ = D.harmonicMeasure 0 (frontier D.openSet) := by rw [hdiff, add_zero]
            _ ≤ D.harmonicMeasure 0 (closedBall P_c (2 * rMax)) := measure_mono hfr_in_cb
        have hlow_hm : D.harmonicMeasure 0 (ball P_c (rMin / 16384)) ≤
            D.harmonicMeasure 0 (D.hemiBdryMap idx ''
              (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m)) := by
          have hdiff : D.harmonicMeasure 0 (ball P_c (rMin / 16384) \ frontier D.openSet) = 0 :=
            measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier 0)
          calc D.harmonicMeasure 0 (ball P_c (rMin / 16384))
              ≤ D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (rMin / 16384)) +
                  D.harmonicMeasure 0 (ball P_c (rMin / 16384) \ frontier D.openSet) := by
                refine (measure_mono fun P hP ↦ ?_).trans (measure_union_le _ _)
                by_cases hfr : P ∈ frontier D.openSet
                · exact Or.inl ⟨hfr, hP⟩
                · exact Or.inr ⟨hP, hfr⟩
            _ = D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (rMin / 16384)) := by
                rw [hdiff, add_zero]
            _ ≤ _ := measure_mono hball_low
        exact hhm_univ_le.trans ((hhm_scale hPc_fr K_lg (by positivity) hKlg).trans
          (mul_le_mul_of_nonneg_left hlow_hm zero_le))
      have hsingle := hemi_single_cube_aInfty D hrMin hrMinMax hM hDmin hDmax hDM hCcs hDμ idx
        (hcube_D idx).1 (hcube_D idx).2 hE (by omega : (-9 : ℤ) ≤ -8) hQ_sub21
        (by positivity : 0 < C_d_r ^ (K_lg + 1)) hhm_macro
      have hsub_cube : cubeOf p ⊆
          D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube (-9) m) :=
        image_mono inter_subset_left
      have hpow9 : ((2 : ℝ) ^ (-9 : ℤ)) ^ 2 = (1 / 512 : ℝ) ^ 2 := by norm_num
      rw [hpow9] at hsingle
      exact (mul_le_mul_of_nonneg_right (measure_mono (inter_subset_inter_right _ hsub_cube))
        zero_le).trans hsingle
    · have hempty : cubeOf p = ∅ := by
        dsimp only [cubeOf]
        rw [not_nonempty_iff_eq_empty.mp hne, image_empty]
      rw [hempty, inter_empty, measure_empty, zero_mul]; exact zero_le
  have hcov_E : D.surfaceMeasure (E ∩ ball Q₀ r) ≤
      ∑ p ∈ idxAll, D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ cubeOf p) := by
    have hdiff : D.surfaceMeasure ((E ∩ ball Q₀ r) \ frontier D.openSet) = 0 :=
      measure_mono_null (sdiff_subset_compl _ _) D.surfaceMeasure_compl_frontier
    have hsub_u : (E ∩ ball Q₀ r) ∩ frontier D.openSet ⊆
        ⋃ p ∈ idxAll, (E ∩ ball Q₀ r) ∩ cubeOf p := by
      intro P ⟨hPE, hPfr⟩
      obtain ⟨p, hp, hPp⟩ := mem_iUnion₂.mp (hcov_macro hPfr)
      exact mem_iUnion₂.mpr ⟨p, hp, hPE, hPp⟩
    calc D.surfaceMeasure (E ∩ ball Q₀ r)
        ≤ D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ frontier D.openSet) +
            D.surfaceMeasure ((E ∩ ball Q₀ r) \ frontier D.openSet) := by
          refine (measure_mono fun P hP ↦ ?_).trans (measure_union_le _ _)
          by_cases hfr : P ∈ frontier D.openSet
          · exact Or.inl ⟨hP, hfr⟩
          · exact Or.inr ⟨hP, hfr⟩
      _ = D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ frontier D.openSet) := by rw [hdiff, add_zero]
      _ ≤ D.surfaceMeasure (⋃ p ∈ idxAll, (E ∩ ball Q₀ r) ∩ cubeOf p) := measure_mono hsub_u
      _ ≤ ∑ p ∈ idxAll, D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ cubeOf p) :=
          measure_biUnion_finset_le _ _
  have hσ_macro_ge : ENNReal.ofReal ((1 / 512 : ℝ) ^ 2) ≤
      ENNReal.ofReal ((1 / 512) ^ 2 / (c_lo * (rMin / 16384) ^ 2)) *
        D.surfaceMeasure (ball Q₀ r) := by
    have hlo := D.surfaceMeasure_real_ball_ge hQ₀ (by positivity : 0 < rMin / 16384)
      (by rw [hDmax]; linarith)
    rw [hDmin, hDmax, hDM] at hlo
    have hmono : D.surfaceMeasure.real (ball Q₀ (rMin / 16384)) ≤
        D.surfaceMeasure.real (ball Q₀ r) :=
      measureReal_mono (ball_subset_ball hr_lg.le) (measure_ne_top _ _)
    rw [← ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure (ball Q₀ r)),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / 512 : ℝ) ^ 2
        = ((1 / 512) ^ 2 / (c_lo * (rMin / 16384) ^ 2)) * (c_lo * (rMin / 16384) ^ 2) := by
          field_simp [hclo_pos.ne', hrMin.ne']
      _ ≤ ((1 / 512) ^ 2 / (c_lo * (rMin / 16384) ^ 2)) * D.surfaceMeasure.real (ball Q₀ r) :=
          mul_le_mul_of_nonneg_left (hlo.trans hmono) (by positivity)
  have h8γ : 0 ≤ (8 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) _
  have hCγ : 0 ≤ (C_d_r ^ (K_lg + 1)) ^ γ := Real.rpow_nonneg (by positivity) _
  calc D.surfaceMeasure (E ∩ ball Q₀ r) * D.harmonicMeasure 0 (ball Q₀ r) ^ γ
      ≤ (∑ p ∈ idxAll, D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ cubeOf p)) *
          D.harmonicMeasure 0 (ball Q₀ r) ^ γ := mul_le_mul_of_nonneg_right hcov_E zero_le
    _ = ∑ p ∈ idxAll, (D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ cubeOf p) *
          D.harmonicMeasure 0 (ball Q₀ r) ^ γ) := Finset.sum_mul ..
    _ ≤ ∑ _p ∈ idxAll, (ENNReal.ofReal (J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_lg + 1)) ^ γ *
          (1 / 512 : ℝ) ^ 2) * D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ) :=
        Finset.sum_le_sum hterm_macro
    _ = ENNReal.ofReal ((6 * (1025 ^ 2 : ℝ)) * J_hi * (8 : ℝ) ^ γ *
          (C_d_r ^ (K_lg + 1)) ^ γ) * ENNReal.ofReal ((1 / 512 : ℝ) ^ 2) *
          D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
        rw [Finset.sum_const, hidx_card, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [show ((6 * 1025 ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal (6 * (1025 ^ 2 : ℝ)) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((6 * (1025 ^ 2 : ℝ)) * J_hi * (8 : ℝ) ^ γ *
          (C_d_r ^ (K_lg + 1)) ^ γ) *
          (ENNReal.ofReal ((1 / 512) ^ 2 / (c_lo * (rMin / 16384) ^ 2)) *
            D.surfaceMeasure (ball Q₀ r)) *
          D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by gcongr
    _ = ENNReal.ofReal C_lg * D.surfaceMeasure (ball Q₀ r) *
          D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- **All-scales quantitative $A_\infty$ comparison** between `D.surfaceMeasure` and
`D.harmonicMeasure 0` on every boundary ball `ball Q₀ r` (`r > 0`), with constants depending only
on `(rMin, rMax, M)`. -/
theorem exists_surfaceMeasure_aInfty_harmonicMeasure_ball {rMin rMax M : ℝ}
    (hrMin : 0 < rMin) (hrMinMax : rMin ≤ rMax) (hM : 0 ≤ M) :
    ∃ C_ai > 0, ∃ γ_ai > (0 : ℝ),
      ∀ (D : SmoothStarDomain), D.rMin = rMin → D.rMax = rMax → D.M = M →
      ∀ {Q₀ : Euclid3}, Q₀ ∈ frontier D.openSet →
      ∀ {r : ℝ}, 0 < r →
      ∀ {E : Set Euclid3}, MeasurableSet E →
        D.surfaceMeasure (E ∩ ball Q₀ r) * D.harmonicMeasure 0 (ball Q₀ r) ^ γ_ai ≤
          ENNReal.ofReal C_ai * D.surfaceMeasure (ball Q₀ r) *
            D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ_ai := by
  have hrMax : 0 < rMax := hrMin.trans_le hrMinMax
  obtain ⟨C_cs, hCcs, D_μ, hDμ, hcube⟩ := hemi_cube_b2_and_doubling hrMin hrMinMax hM
  obtain ⟨C_d, _, hdoub0⟩ := exists_isDoublingMeasureWith_harmonicMeasure_zero hrMin hrMinMax hM
  set δ_r : ℝ := 1 - 1 / (4 * C_cs ^ 2)
  have h4C2 : 4 ≤ 4 * C_cs ^ 2 := by nlinarith
  have hδ_pos : 0 < δ_r := by
    dsimp only [δ_r]; rw [sub_pos, div_lt_one (by positivity)]; linarith
  have hδ_lt1 : δ_r < 1 := by
    dsimp only [δ_r]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < 4 * C_cs ^ 2)]
  set γ : ℝ := -Real.log δ_r / Real.log (2 * D_μ)
  have hγ_pos : 0 < γ :=
    div_pos (neg_pos.mpr (Real.log_neg hδ_pos hδ_lt1)) (Real.log_pos (by linarith))
  set L_hi : ℝ := 8 * M + 8 * rMax
  have hLhi_pos : 0 < L_hi := by positivity
  set J_hi : ℝ := 3 * rMax ^ 3 * Real.sqrt (rMin ^ 2 + M ^ 2) / rMin ^ 2
  have hJhi_pos : 0 < J_hi := by
    have : 0 < Real.sqrt (rMin ^ 2 + M ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity
  set c_lo : ℝ := surfaceLowerConst rMin rMax M
  have hclo_pos : 0 < c_lo := surfaceLowerConst_pos hrMin hrMax hM
  set C_d_r : ℝ := max (C_d : ℝ) 1
  have hCdr_ge1 : 1 ≤ C_d_r := le_max_right _ _
  set K_sm : ℕ := Nat.ceil (Real.logb 2 (4 * (96 * L_hi / rMin + 1))) + 1
  set K_lg : ℕ := Nat.ceil (Real.logb 2 (32768 * rMax / rMin)) + 1
  set C_sm : ℝ := 9 * J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_sm + 1)) ^ γ * (1024 / (rMin ^ 2 * c_lo))
  set C_lg : ℝ := (6 * (1025 ^ 2 : ℝ)) * J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_lg + 1)) ^ γ *
    ((1 / 512) ^ 2 / (c_lo * (rMin / 16384) ^ 2))
  set C_ai : ℝ := max C_sm C_lg
  have hCai_pos : 0 < C_ai := lt_of_lt_of_le (by
    have h1 : 0 < (8 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (C_d_r ^ (K_sm + 1)) ^ γ := Real.rpow_pos_of_pos (by positivity) _
    positivity) (le_max_left _ _)
  refine ⟨C_ai, hCai_pos, γ, hγ_pos, fun D hDmin hDmax hDM {Q₀} hQ₀ {r} hr {E} hE ↦ ?_⟩
  have hdoub_app := hdoub0 D hDmin hDmax hDM
  have : IsFiniteMeasure D.surfaceMeasure := D.isFiniteMeasure_surfaceMeasure
  have : IsProbabilityMeasure (D.harmonicMeasure 0) :=
    D.isProbabilityMeasure_harmonicMeasure D.zero_mem_openSet
  have hhm_scale : ∀ {P : Euclid3}, P ∈ frontier D.openSet → ∀ {r₁ r₂ : ℝ} (K : ℕ),
      0 < r₁ → r₂ ≤ (2 : ℝ) ^ K * r₁ →
      D.harmonicMeasure 0 (closedBall P r₂) ≤
        ENNReal.ofReal (C_d_r ^ (K + 1)) * D.harmonicMeasure 0 (ball P r₁) := by
    intro P hP r₁ r₂ K hr₁ hr₂
    have h1 := hdoub_app.measure_closedBall_two_pow_mul_le K ⟨P, hP⟩ hr₁
    have h2 := hdoub_app.measure_closedBall_le_mul_ball ⟨P, hP⟩ hr₁
    rw [D.harmonicMeasureBoundary_closedBall 0 ⟨P, hP⟩,
      D.harmonicMeasureBoundary_closedBall 0 ⟨P, hP⟩] at h1
    rw [D.harmonicMeasureBoundary_closedBall 0 ⟨P, hP⟩,
      D.harmonicMeasureBoundary_ball 0 ⟨P, hP⟩] at h2
    have hCd_le : (C_d : ℝ≥0∞) ≤ ENNReal.ofReal C_d_r :=
      ENNReal.ofReal_coe_nnreal.symm.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    calc D.harmonicMeasure 0 (closedBall P r₂)
        ≤ D.harmonicMeasure 0 (closedBall P ((2 : ℝ) ^ K * r₁)) :=
          measure_mono (closedBall_subset_closedBall hr₂)
      _ ≤ (C_d : ℝ≥0∞) ^ K * D.harmonicMeasure 0 (closedBall P r₁) := h1
      _ ≤ (C_d : ℝ≥0∞) ^ K * ((C_d : ℝ≥0∞) * D.harmonicMeasure 0 (ball P r₁)) :=
          mul_le_mul_of_nonneg_left h2 zero_le
      _ = (C_d : ℝ≥0∞) ^ (K + 1) * D.harmonicMeasure 0 (ball P r₁) := by ring
      _ ≤ ENNReal.ofReal C_d_r ^ (K + 1) * D.harmonicMeasure 0 (ball P r₁) := by gcongr
      _ = ENNReal.ofReal (C_d_r ^ (K + 1)) * D.harmonicMeasure 0 (ball P r₁) := by
          rw [ENNReal.ofReal_pow (by positivity)]
  by_cases hsmall : r ≤ rMin / 16384
  · obtain ⟨θ₀, hθ₀⟩ := D.range_bdryMap ▸ hQ₀
    obtain ⟨idx, x₀, hx₀_mem, hx₀_eq⟩ := exists_hemiChart_mem_closedBall θ₀
    have hQ₀_eq : D.hemiBdryMap idx x₀ = Q₀ := by
      rw [← hθ₀, SmoothStarDomain.hemiBdryMap_def, SmoothStarDomain.bdryMap_apply, hx₀_eq]
    set R : ℝ := 16 * r / rMin
    have hR_pos : 0 < R := by positivity
    have hR_le : R ≤ 1 / 1024 := by
      dsimp only [R]; rw [div_le_iff₀ hrMin]; linarith
    set k₀ : ℤ := Int.floor (Real.logb 2 R) + 1
    have hs_gt : R < (2 : ℝ) ^ k₀ := by
      have h1 : Real.logb 2 R < (k₀ : ℝ) := by
        dsimp only [k₀]; push_cast; exact Int.lt_floor_add_one _
      rw [← Real.rpow_intCast (2 : ℝ) k₀, ← Real.rpow_logb two_pos one_lt_two.ne' hR_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    have hs_le : (2 : ℝ) ^ k₀ ≤ 2 * R := by
      have h1 : (k₀ : ℝ) ≤ Real.logb 2 R + 1 := by
        dsimp only [k₀]; push_cast; linarith [Int.floor_le (Real.logb 2 R)]
      have h2 : (2 : ℝ) ^ (Real.logb 2 R + 1) = 2 * R := by
        rw [Real.rpow_add two_pos, Real.rpow_logb two_pos one_lt_two.ne' hR_pos,
          Real.rpow_one, mul_comm]
      rw [← Real.rpow_intCast (2 : ℝ) k₀, ← h2]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two h1
    have hk₀_le : k₀ ≤ -8 := by
      have h1 : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ (-8 : ℤ) :=
        (hs_le.trans (by linarith : 2 * R ≤ 1 / 256)).trans_eq (by norm_num)
      by_contra hlt; push Not at hlt
      have h2 : (2 : ℝ) ^ (-8 : ℤ) < (2 : ℝ) ^ k₀ := zpow_lt_zpow_right₀ one_lt_two hlt
      linarith
    set m_c : Fin 2 → ℤ := TauCeti.dyadicIndex k₀ x₀.ofLp
    let shifts : Finset (ℤ × ℤ) := ({-1, 0, 1} : Finset ℤ) ×ˢ ({-1, 0, 1} : Finset ℤ)
    have hshifts_card : shifts.card = 9 := by decide
    let m_of : ℤ × ℤ → Fin 2 → ℤ := fun ab ↦ ![m_c 0 + ab.1, m_c 1 + ab.2]
    have hball_cov : ball x₀ R ⊆
        ⋃ ab ∈ shifts, WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab) := by
      intro v hv
      have hvd : ‖v - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hv
      have hdiff_idx : ∀ i : Fin 2,
          TauCeti.dyadicIndex k₀ v.ofLp i - m_c i ∈ ({-1, 0, 1} : Finset ℤ) := fun i ↦ by
        have hcomp : |v.ofLp i - x₀.ofLp i| < (2 : ℝ) ^ k₀ :=
          lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (v - x₀) i)
            (hvd.trans hs_gt)
        have hdiv : |v.ofLp i / (2 : ℝ) ^ k₀ - x₀.ofLp i / (2 : ℝ) ^ k₀| < 1 := by
          rw [← sub_div, abs_div, abs_of_pos (a := (2 : ℝ) ^ k₀) (zpow_pos two_pos k₀),
            div_lt_one (zpow_pos two_pos k₀)]
          exact hcomp
        have ha := Int.floor_le (v.ofLp i / (2 : ℝ) ^ k₀)
        have hb := Int.lt_floor_add_one (v.ofLp i / (2 : ℝ) ^ k₀)
        have hc := Int.floor_le (x₀.ofLp i / (2 : ℝ) ^ k₀)
        have hd := Int.lt_floor_add_one (x₀.ofLp i / (2 : ℝ) ^ k₀)
        have hab := abs_lt.mp hdiv
        have hlo : (m_c i : ℝ) - 2 < (TauCeti.dyadicIndex k₀ v.ofLp i : ℝ) := by
          dsimp only [m_c]; rw [TauCeti.dyadicIndex_apply, TauCeti.dyadicIndex_apply]; linarith
        have hhi : (TauCeti.dyadicIndex k₀ v.ofLp i : ℝ) < (m_c i : ℝ) + 2 := by
          dsimp only [m_c]; rw [TauCeti.dyadicIndex_apply, TauCeti.dyadicIndex_apply]; linarith
        have hlo_z : m_c i - 1 ≤ TauCeti.dyadicIndex k₀ v.ofLp i := by
          have : (m_c i - 2 : ℤ) < TauCeti.dyadicIndex k₀ v.ofLp i := by exact_mod_cast hlo
          omega
        have hhi_z : TauCeti.dyadicIndex k₀ v.ofLp i ≤ m_c i + 1 := by
          have : TauCeti.dyadicIndex k₀ v.ofLp i < (m_c i + 2 : ℤ) := by exact_mod_cast hhi
          omega
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      let ab : ℤ × ℤ :=
        (TauCeti.dyadicIndex k₀ v.ofLp 0 - m_c 0, TauCeti.dyadicIndex k₀ v.ofLp 1 - m_c 1)
      have hab_mem : ab ∈ shifts := Finset.mem_product.mpr ⟨hdiff_idx 0, hdiff_idx 1⟩
      refine mem_iUnion₂.mpr ⟨ab, hab_mem, ⟨v.ofLp, ?_, rfl⟩⟩
      rw [TauCeti.mem_dyadicCube]; ext i; fin_cases i <;> simp [m_of, ab]
    have hfr_sub : frontier D.openSet ∩ ball Q₀ r ⊆ D.hemiBdryMap idx '' ball x₀ R := by
      have hsub17 : ball x₀ R ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) := fun v hv ↦ by
        rw [mem_ball_zero_iff]
        have h1 : ‖v - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hv
        have h2 : ‖x₀‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hx₀_mem
        have htri : ‖v‖ ≤ ‖v - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (v - x₀) x₀
        linarith
      have h1 := D.frontier_inter_ball_subset_hemiBdryMap idx (y := x₀) (y_i := x₀) (ρ := R / 2)
        (r' := r) (by positivity) (by rwa [show 2 * (R / 2) = R by ring])
        (mem_ball_self (by positivity))
        (by rw [hDmin]; dsimp only [R]; field_simp [hrMin.ne']; linarith)
      rwa [hQ₀_eq, show 2 * (R / 2) = R by ring] at h1
    have hterm : ∀ ab ∈ shifts,
        D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
          D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) *
          D.harmonicMeasure 0 (ball Q₀ r) ^ γ ≤
        ENNReal.ofReal (J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_sm + 1)) ^ γ * ((2 : ℝ) ^ k₀) ^ 2) *
          D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
      intro ab hab
      have hab1 : |ab.1| ≤ 1 ∧ |ab.2| ≤ 1 := by
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        refine ⟨?_, ?_⟩
        · rcases h1 with h | h | h <;> rw [h] <;> norm_num
        · rcases h2 with h | h | h <;> rw [h] <;> norm_num
      have hQ_sub_ball6 : WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab) ⊆ ball x₀ (6 * R) := by
        rintro _ ⟨u, hu, rfl⟩
        rw [mem_ball, dist_eq_norm]
        have hcoord : ∀ i : Fin 2, |u i - x₀.ofLp i| < 4 * R := fun i ↦ by
          rw [TauCeti.dyadicCube_eq_pi] at hu
          have hui := hu i (mem_univ i)
          have hxm :=
            TauCeti.dyadicCube_eq_pi k₀ m_c ▸ TauCeti.mem_dyadicCube_dyadicIndex k₀ x₀.ofLp
          have hxi := hxm i (mem_univ i)
          have hs_p : 0 < (2 : ℝ) ^ k₀ := zpow_pos two_pos k₀
          have hshift : |((m_of ab i : ℤ) : ℝ) - (m_c i : ℝ)| ≤ 1 := by
            fin_cases i
            · change |((m_c 0 + ab.1 : ℤ) : ℝ) - (m_c 0 : ℝ)| ≤ 1
              push_cast; rw [add_sub_cancel_left]; exact_mod_cast hab1.1
            · change |((m_c 1 + ab.2 : ℤ) : ℝ) - (m_c 1 : ℝ)| ≤ 1
              push_cast; rw [add_sub_cancel_left]; exact_mod_cast hab1.2
          have h1 : |u i - x₀.ofLp i| < 2 * (2 : ℝ) ^ k₀ := by
            rw [abs_lt]
            have hab_i := abs_le.mp hshift
            constructor <;> nlinarith [hui.1, hui.2, hxi.1, hxi.2]
          linarith
        have hsq : ‖WithLp.toLp 2 u - x₀‖ ^ 2 < (6 * R) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [PiLp.sub_apply, Real.norm_eq_abs]
          have h0 : |u 0 - x₀.ofLp 0| ^ 2 ≤ (4 * R) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcoord 0).le 2
          have h1 : |u 1 - x₀.ofLp 1| ^ 2 ≤ (4 * R) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hcoord 1).le 2
          nlinarith [sq_pos_of_pos hR_pos]
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hQ_sub21 : WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab) ⊆
          ball (0 : EuclideanSpace ℝ (Fin 2)) (21 / 25) := fun v hv ↦ by
        rw [mem_ball_zero_iff]
        have h1 : ‖v - x₀‖ < 6 * R := by simpa [mem_ball, dist_eq_norm] using hQ_sub_ball6 hv
        have h2 : ‖x₀‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hx₀_mem
        have htri : ‖v‖ ≤ ‖v - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (v - x₀) x₀
        linarith
      refine hemi_single_cube_aInfty D hrMin hrMinMax hM hDmin hDmax hDM hCcs hDμ idx
        (hcube D hDmin hDmax hDM idx).1 (hcube D hDmin hDmax hDM idx).2 hE hk₀_le hQ_sub21
        (by positivity : 0 < C_d_r ^ (K_sm + 1)) ?_
      set u_c : Fin 2 → ℝ := fun i ↦ ((m_of ab i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k₀
      set y_c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 u_c
      set P_c := D.hemiBdryMap idx y_c
      have hyc_in : y_c ∈ WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab) :=
        ⟨u_c, TauCeti.centre_mem_dyadicCube k₀ (m_of ab), rfl⟩
      have hPc_fr : P_c ∈ frontier D.openSet := by
        have h1 : ‖y_c‖ ≤ 1 := by
          have : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hQ_sub21 hyc_in
          linarith
        exact D.hemiBdryMap_mem_frontier idx h1
      have hPc_Q₀ : ‖P_c - Q₀‖ ≤ 6 * L_hi * R := by
        rw [← hQ₀_eq]
        have hx₀9 : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) (9 / 10) := by
          rw [mem_ball_zero_iff]
          have : ‖x₀‖ ≤ 5 / 6 := by simpa [mem_closedBall_zero_iff] using hx₀_mem
          linarith
        have h1 := D.hemiBdryMap_dist_upper idx
          (ball_subset_ball (by norm_num) (hQ_sub21 hyc_in)) hx₀9
        rw [hDM, hDmax] at h1
        have h2 : ‖y_c - x₀‖ < 6 * R := by
          simpa [mem_ball, dist_eq_norm] using hQ_sub_ball6 hyc_in
        have h3 : (8 * M + 8 * rMax) * ‖y_c - x₀‖ ≤ 6 * L_hi * R := by
          have : (8 * M + 8 * rMax) * (6 * R) = 6 * L_hi * R := by dsimp only [L_hi]; ring
          rw [← this]; exact mul_le_mul_of_nonneg_left h2.le hLhi_pos.le
        linarith
      have hball_in_cb : ball Q₀ r ⊆ closedBall P_c ((96 * L_hi / rMin + 1) * r) := fun P hP ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have h1 : ‖P - Q₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hP
        have htri : ‖P - P_c‖ ≤ ‖P - Q₀‖ + ‖P_c - Q₀‖ := by
          have h := norm_add_le (P - Q₀) (Q₀ - P_c)
          simpa [sub_add_sub_cancel, norm_sub_rev Q₀ P_c] using h
        have h6R : 6 * L_hi * R = (96 * L_hi / rMin) * r := by dsimp only [R]; ring
        linarith
      have hball_low : frontier D.openSet ∩ ball P_c (r / 4) ⊆
          D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab)) := by
        set s0 : ℝ := (2 : ℝ) ^ k₀
        have hs0_le : s0 ≤ 1 / 256 := by
          dsimp only [s0]
          exact (zpow_le_zpow_right₀ one_le_two hk₀_le).trans_eq (by norm_num)
        have hball_sub_Q : ball y_c (s0 / 2) ⊆
            WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab) := fun v hv ↦ by
          refine ⟨v.ofLp, TauCeti.ball_subset_dyadicCube k₀ (m_of ab) ?_, rfl⟩
          rw [mem_ball, dist_pi_lt_iff (by positivity)]
          intro i
          have hcomp : |v.ofLp i - u_c i| ≤ ‖v - y_c‖ := by
            simpa [y_c, Real.norm_eq_abs] using PiLp.norm_apply_le (v - y_c) i
          have hv_d : ‖v - y_c‖ < s0 / 2 := by simpa [mem_ball, dist_eq_norm] using hv
          simpa [Real.dist_eq] using hcomp.trans_lt hv_d
        have hsub17 : ball y_c (s0 / 2) ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (17 / 20) :=
          fun v hv ↦ by
            rw [mem_ball_zero_iff]
            have h1 : ‖v - y_c‖ < s0 / 2 := by simpa [mem_ball, dist_eq_norm] using hv
            have h2 : ‖y_c‖ < 21 / 25 := by simpa [mem_ball_zero_iff] using hQ_sub21 hyc_in
            have htri : ‖v‖ ≤ ‖v - y_c‖ + ‖y_c‖ := by simpa using norm_add_le (v - y_c) y_c
            linarith
        have h1 := D.frontier_inter_ball_subset_hemiBdryMap idx (y := y_c) (y_i := y_c)
          (ρ := s0 / 4) (r' := r / 4) (by positivity)
          (by rwa [show 2 * (s0 / 4) = s0 / 2 by ring]) (mem_ball_self (by positivity))
          (by rw [hDmin]; have : rMin * R = 16 * r := by
                dsimp only [R]; field_simp [hrMin.ne']
              nlinarith [hs_gt])
        rw [show 2 * (s0 / 4) = s0 / 2 by ring] at h1
        exact h1.trans (image_mono hball_sub_Q)
      have hKsm : (96 * L_hi / rMin + 1) * r ≤ (2 : ℝ) ^ K_sm * (r / 4) := by
        have hlog : Real.logb 2 (4 * (96 * L_hi / rMin + 1)) ≤ (K_sm : ℝ) := by
          have h1 := Nat.le_ceil (Real.logb 2 (4 * (96 * L_hi / rMin + 1)))
          dsimp only [K_sm]; push_cast; linarith
        have hxpos : 0 < 4 * (96 * L_hi / rMin + 1) := by positivity
        have h2pow : 4 * (96 * L_hi / rMin + 1) ≤ (2 : ℝ) ^ K_sm := by
          rw [← Real.rpow_natCast (2 : ℝ) K_sm, ← Real.rpow_logb two_pos one_lt_two.ne' hxpos]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog
        nlinarith
      have hlow_hm : D.harmonicMeasure 0 (ball P_c (r / 4)) ≤
          D.harmonicMeasure 0 (D.hemiBdryMap idx ''
            (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) := by
        have hdiff : D.harmonicMeasure 0 (ball P_c (r / 4) \ frontier D.openSet) = 0 :=
          measure_mono_null (sdiff_subset_compl _ _) (D.harmonicMeasure_compl_frontier 0)
        calc D.harmonicMeasure 0 (ball P_c (r / 4))
            ≤ D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (r / 4)) +
                D.harmonicMeasure 0 (ball P_c (r / 4) \ frontier D.openSet) := by
              refine (measure_mono fun P hP ↦ ?_).trans (measure_union_le _ _)
              by_cases hfr : P ∈ frontier D.openSet
              · exact Or.inl ⟨hfr, hP⟩
              · exact Or.inr ⟨hP, hfr⟩
          _ = D.harmonicMeasure 0 (frontier D.openSet ∩ ball P_c (r / 4)) := by
              rw [hdiff, add_zero]
          _ ≤ _ := measure_mono hball_low
      calc D.harmonicMeasure 0 (ball Q₀ r)
          ≤ D.harmonicMeasure 0 (closedBall P_c ((96 * L_hi / rMin + 1) * r)) :=
            measure_mono hball_in_cb
        _ ≤ ENNReal.ofReal (C_d_r ^ (K_sm + 1)) * D.harmonicMeasure 0 (ball P_c (r / 4)) :=
            hhm_scale hPc_fr K_sm (by positivity) hKsm
        _ ≤ ENNReal.ofReal (C_d_r ^ (K_sm + 1)) *
              D.harmonicMeasure 0 (D.hemiBdryMap idx ''
                (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) :=
            mul_le_mul_of_nonneg_left hlow_hm zero_le
    -- Sum over the 9 shifted cubes
    have hcov_E : D.surfaceMeasure (E ∩ ball Q₀ r) ≤
        ∑ ab ∈ shifts, D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
          D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) := by
      have hdiff : D.surfaceMeasure ((E ∩ ball Q₀ r) \ frontier D.openSet) = 0 :=
        measure_mono_null (sdiff_subset_compl _ _) D.surfaceMeasure_compl_frontier
      have hsub_u : (E ∩ ball Q₀ r) ∩ frontier D.openSet ⊆
          ⋃ ab ∈ shifts, (E ∩ ball Q₀ r) ∩
            D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab)) := by
        intro P ⟨hPE, hPfr⟩
        obtain ⟨v, hv, rfl⟩ := hfr_sub ⟨hPfr, hPE.2⟩
        obtain ⟨ab, hab, hv_ab⟩ := mem_iUnion₂.mp (hball_cov hv)
        exact mem_iUnion₂.mpr ⟨ab, hab, hPE, ⟨v, hv_ab, rfl⟩⟩
      calc D.surfaceMeasure (E ∩ ball Q₀ r)
          ≤ D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ frontier D.openSet) +
              D.surfaceMeasure ((E ∩ ball Q₀ r) \ frontier D.openSet) := by
            refine (measure_mono fun P hP ↦ ?_).trans (measure_union_le _ _)
            by_cases hfr : P ∈ frontier D.openSet
            · exact Or.inl ⟨hP, hfr⟩
            · exact Or.inr ⟨hP, hfr⟩
        _ = D.surfaceMeasure ((E ∩ ball Q₀ r) ∩ frontier D.openSet) := by rw [hdiff, add_zero]
        _ ≤ D.surfaceMeasure (⋃ ab ∈ shifts, (E ∩ ball Q₀ r) ∩
              D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) :=
            measure_mono hsub_u
        _ ≤ ∑ ab ∈ shifts, D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
              D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) :=
            measure_biUnion_finset_le _ _
    have hσ_ball_ge : ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ 2) ≤
        ENNReal.ofReal (1024 / (rMin ^ 2 * c_lo)) * D.surfaceMeasure (ball Q₀ r) := by
      have h1 : ((2 : ℝ) ^ k₀) ^ 2 ≤ 1024 * r ^ 2 / rMin ^ 2 := by
        have h2 : ((2 : ℝ) ^ k₀) ^ 2 ≤ (2 * R) ^ 2 :=
          pow_le_pow_left₀ (zpow_nonneg two_pos.le _) hs_le 2
        have h3 : (2 * R) ^ 2 = 1024 * r ^ 2 / rMin ^ 2 := by dsimp only [R]; ring
        linarith
      have hr_2rMax : r ≤ 2 * D.rMax := by rw [hDmax]; linarith
      have hlo := D.surfaceMeasure_real_ball_ge hQ₀ hr hr_2rMax
      rw [hDmin, hDmax, hDM] at hlo
      rw [← ENNReal.ofReal_toReal (measure_ne_top D.surfaceMeasure (ball Q₀ r)),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ((2 : ℝ) ^ k₀) ^ 2 ≤ 1024 * r ^ 2 / rMin ^ 2 := h1
        _ = (1024 / (rMin ^ 2 * c_lo)) * (c_lo * r ^ 2) := by
            field_simp [hrMin.ne', hclo_pos.ne']
        _ ≤ (1024 / (rMin ^ 2 * c_lo)) * D.surfaceMeasure.real (ball Q₀ r) :=
            mul_le_mul_of_nonneg_left hlo (by positivity)
    have h8γ : 0 ≤ (8 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) _
    have hCγ : 0 ≤ (C_d_r ^ (K_sm + 1)) ^ γ := Real.rpow_nonneg (by positivity) _
    calc D.surfaceMeasure (E ∩ ball Q₀ r) * D.harmonicMeasure 0 (ball Q₀ r) ^ γ
        ≤ (∑ ab ∈ shifts, D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
            D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab)))) *
            D.harmonicMeasure 0 (ball Q₀ r) ^ γ := mul_le_mul_of_nonneg_right hcov_E zero_le
      _ = ∑ ab ∈ shifts, (D.surfaceMeasure ((E ∩ ball Q₀ r) ∩
            D.hemiBdryMap idx '' (WithLp.toLp 2 '' TauCeti.dyadicCube k₀ (m_of ab))) *
            D.harmonicMeasure 0 (ball Q₀ r) ^ γ) := Finset.sum_mul ..
      _ ≤ ∑ _ab ∈ shifts, (ENNReal.ofReal (J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_sm + 1)) ^ γ *
            ((2 : ℝ) ^ k₀) ^ 2) * D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal (9 * J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_sm + 1)) ^ γ) *
            ENNReal.ofReal (((2 : ℝ) ^ k₀) ^ 2) * D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
          rw [Finset.sum_const, hshifts_card, nsmul_eq_mul, ← mul_assoc]
          congr 1
          rw [show ((9 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 9 by norm_num,
            ENNReal.ofReal_mul (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; congr 1; ring
      _ ≤ ENNReal.ofReal (9 * J_hi * (8 : ℝ) ^ γ * (C_d_r ^ (K_sm + 1)) ^ γ) *
            (ENNReal.ofReal (1024 / (rMin ^ 2 * c_lo)) * D.surfaceMeasure (ball Q₀ r)) *
            D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by gcongr
      _ = ENNReal.ofReal C_sm * D.surfaceMeasure (ball Q₀ r) *
            D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal C_ai * D.surfaceMeasure (ball Q₀ r) *
            D.harmonicMeasure 0 (E ∩ ball Q₀ r) ^ γ := by
          gcongr; exact le_max_left _ _
  · push Not at hsmall
    have hmacro := surfaceMeasure_aInfty_macro D hrMin hrMinMax hM hDmin hDmax hDM hCcs hDμ
      hCdr_ge1 (hcube D hDmin hDmax hDM) hhm_scale hQ₀ hsmall hE
    exact hmacro.trans (by gcongr; exact le_max_right _ _)

end

end

end MeasureTheory

