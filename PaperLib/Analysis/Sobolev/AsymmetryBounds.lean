/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SymmetrizationReduction
public import PaperLib.Geometry.MeasureTheory.IsoperimetricStability.QuantitativeIsoperimetric

import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Integrated Figalli–Maggi–Pratelli Fraenkel Asymmetry Bounds

This module establishes Borel measurability of the superlevel Fraenkel asymmetry together with the
coarea-weighted squared asymmetry bound and volume-weighted asymmetry bound in dimension `n ≥ 2` for
`u ∈ W^{1,2}_0(Ω)` on a bounded open set `Ω ⊆ ℝⁿ` (`\label{lem:ab-fraenkel}`):

* Borel measurability of `t ↦ fraenkelAsymmetry volume {x ∈ Ω | t < |u x|}`.
* Coarea-weighted squared asymmetry bound
  `∫_0^∞ (P_*(t)² / (-μ'(t))) α(t)² dt ≤ (fmpIsoperimetricConst n / 2) * E(u) * ‖∇u*‖₂²`.
* Volume-weighted asymmetry bound
  `∫_0^∞ α(t) μ(t) dt ≤ asymmetryIntegralConst n * m₀^(1/n + 1/2) * ‖∇u*‖₂ * √E(u)`.

## Main definitions

* `PaperLib.Analysis.Sobolev.asymmetryIntegralConst`: dimensional constant in the volume-weighted
  integrated Fraenkel asymmetry bound.

## Main results

* `PaperLib.Analysis.Sobolev.asymmetryIntegralConst_pos`
* `PaperLib.Analysis.Sobolev.measurable_fraenkelAsymmetry_superlevel`
* `PaperLib.Analysis.Sobolev.setIntegral_perimeter_sq_div_mul_fraenkelAsymmetry_sq_le`
* `PaperLib.Analysis.Sobolev.setIntegral_fraenkelAsymmetry_mul_distributionFun_le`
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Bornology Filter MeasureTheory Metric Module PaperLib.Analysis.SobolevSymmetrization
  PaperLib.Geometry.MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise symmDiff

/-! ### Integrated Fraenkel Asymmetry Bounds (`\label{lem:ab-fraenkel}`) -/

private lemma schwarzSymm_eq_canonical {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {hΩ₂ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))}
    {f₂ : Fact ((1 : ℝ≥0∞) ≤ 2)} {p₂ : (1 : ℝ≥0∞) < 2} {q₂ : (2 : ℝ≥0∞) ≠ ∞}
    (u : W1p0 volume Ω 2) (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar : uStar = @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
      volume _ Ω 2 f₂ hΩ₂ p₂ q₂ u) :
    ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar := by
  intro hΩ₁ f₁ p₁ q₁
  rw [Subsingleton.elim hΩ₁ hΩ₂, Subsingleton.elim f₁ f₂, Subsingleton.elim p₁ p₂,
    Subsingleton.elim q₁ q₂, huStar]

private lemma distributionFun_zero_eq_support {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : W1p0 volume Ω p) :
    distributionFun (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (W1p.value (u : W1p volume Ω p)) 0 =
      volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        W1p.value (u : W1p volume Ω p) x ≠ 0} := by
  rw [distributionFun_restrict_eq]
  congr 1; ext x
  simp only [mem_sep_iff, abs_pos]

private lemma exists_measurable_ae_w1p0 {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p0 volume Ω 2) :
    ∃ v_mk : EuclideanSpace ℝ (Fin n) → ℝ, Measurable v_mk ∧
      W1p.value (u : W1p volume Ω 2)
        =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v_mk := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hm : AEMeasurable (W1p.value (u : W1p volume Ω 2))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  exact ⟨hm.mk _, hm.measurable_mk, hm.ae_eq_mk⟩

private lemma sub_eq_deficit_mul {a b d : ℝ} (hb : b ≠ 0) (hd : d = a / b - 1) :
    a - b = d * b := by
  rw [hd]; field_simp [hb]

/-- Dimensional constant in `setIntegral_fraenkelAsymmetry_mul_distributionFun_le`. -/
def asymmetryIntegralConst (n : ℕ) : ℝ :=
  Real.sqrt (fmpIsoperimetricConst n / 2) /
    ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹)

/-- `asymmetryIntegralConst n` is strictly positive for `n ≥ 2`. -/
theorem asymmetryIntegralConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < asymmetryIntegralConst n := by
  unfold asymmetryIntegralConst
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hω_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  have hfmp := fmpIsoperimetricConst_pos hn
  positivity

private lemma measurable_fraenkelAsymmetry_superlevel_mk {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {v_mk : EuclideanSpace ℝ (Fin n) → ℝ} (hv_m : Measurable v_mk) :
    Measurable fun t : ℝ ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |v_mk x|} := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let U_mk : ℝ → Set E := fun t ↦ {x ∈ (Ω : Set E) | t < |v_mk x|}
  let μ_mk : ℝ → ℝ := fun t ↦ volume.real (U_mk t)
  have hμ_anti : Antitone μ_mk := fun _ _ hle ↦
    measureReal_mono (fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, hle.trans_lt hx2⟩)
      (((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne)
  let r_mk : ℝ → ℝ := fun t ↦ symmetrizedRadius volume (U_mk t)
  have hr_meas : Measurable r_mk := by
    have hr_eq : r_mk = fun t ↦ (μ_mk t / volume.real (ball (0 : E) 1)) ^ (n : ℝ)⁻¹ := by
      ext t; dsimp only [r_mk]
      rw [symmetrizedRadius_def, finrank_euclideanSpace_fin, ite_eq_right (by omega)]
    rw [hr_eq]
    exact (hμ_anti.measurable.div_const _).pow_const _
  let cSeq : ℕ → E := TopologicalSpace.denseSeq E
  have hc_dense : DenseRange cSeq := TopologicalSpace.denseRange_denseSeq E
  let φ_k : ℕ → ℝ → ℝ := fun k t ↦
    if μ_mk t = 0 then 0 else volume.real (U_mk t ∆ ball (cSeq k) (r_mk t)) / μ_mk t
  have hφ_meas : ∀ k : ℕ, Measurable (φ_k k) := fun k ↦ by
    have hm_set : MeasurableSet
        ({p : E × ℝ | p.1 ∈ (Ω : Set E) ∧ p.2 < |v_mk p.1|} ∆
          {p : E × ℝ | ‖p.1 - cSeq k‖ < r_mk p.2}) :=
      ((Ω.isOpen.measurableSet.preimage measurable_fst).inter
        (measurableSet_lt measurable_snd (hv_m.norm.comp measurable_fst))).symmDiff
        (measurableSet_lt ((measurable_fst.sub measurable_const).norm)
          (hr_meas.comp measurable_snd))
    have hm_vol := measurable_measure_prodMk_right (μ := (volume : Measure E)) hm_set
    have hvol_eq : ∀ t : ℝ, volume.real (U_mk t ∆ ball (cSeq k) (r_mk t)) =
        (volume ((fun x : E ↦ (x, t)) ⁻¹'
          ({p : E × ℝ | p.1 ∈ (Ω : Set E) ∧ p.2 < |v_mk p.1|} ∆
            {p : E × ℝ | ‖p.1 - cSeq k‖ < r_mk p.2}))).toReal := fun t ↦ by
      rw [measureReal_def]; rfl
    refine Measurable.ite (hμ_anti.measurable (measurableSet_singleton 0)) measurable_const ?_
    simp_rw [hvol_eq]
    exact hm_vol.ennreal_toReal.div hμ_anti.measurable
  have h_eq_iInf : (fun t : ℝ ↦ fraenkelAsymmetry volume (U_mk t)) =
      fun t : ℝ ↦ ⨅ k : ℕ, φ_k k t := by
    ext t
    have hfin : volume (U_mk t) ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
    by_cases h0 : volume (U_mk t) = 0
    · have hμ0 : μ_mk t = 0 := by simp [μ_mk, measureReal_def, h0]
      simp [fraenkelAsymmetry_of_measure_zero h0, φ_k, hμ0]
    · have hμ_pos : 0 < μ_mk t := ENNReal.toReal_pos h0 hfin
      have hφ_simp : ∀ k : ℕ, φ_k k t =
          volume.real (U_mk t ∆ ball (cSeq k) (r_mk t)) / μ_mk t := fun _ ↦
        ite_eq_right hμ_pos.ne'
      simp_rw [hφ_simp]
      refine le_antisymm ?_ ?_
      · exact le_ciInf fun k ↦ fraenkelAsymmetry_le_div h0 hfin (cSeq k)
      · rw [le_fraenkelAsymmetry_iff h0 hfin]
        intro x
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let ωₙ := volume.real (ball (0 : E) 1)
        let C_b := 2 * (n : ℝ) * ωₙ * (r_mk t) ^ (n - 1) + 1
        have hCb_pos : 0 < C_b := by
          have hr_nn : 0 ≤ r_mk t := symmetrizedRadius_nonneg volume (U_mk t)
          positivity
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.1 (hc_dense x)
          (ε * μ_mk t / C_b) (div_pos (mul_pos hε hμ_pos) hCb_pos)
        rw [dist_eq_norm] at hk
        have htri_sub : U_mk t ∆ ball (cSeq k) (r_mk t) ⊆
            (U_mk t ∆ ball x (r_mk t)) ∪ (ball x (r_mk t) ∆ ball (cSeq k) (r_mk t)) := by
          intro z hz; simp only [Set.mem_union, Set.mem_symmDiff] at hz ⊢; tauto
        have hfin1 : volume (U_mk t ∆ ball x (r_mk t)) ≠ ∞ :=
          ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin, measure_ball_lt_top.ne⟩)
            ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
        have hfin2 : volume (ball x (r_mk t) ∆ ball (cSeq k) (r_mk t)) ≠ ∞ :=
          ne_top_of_le_ne_top
            (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩)
            ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
        have hsd_le : volume.real (U_mk t ∆ ball (cSeq k) (r_mk t)) ≤
            volume.real (U_mk t ∆ ball x (r_mk t)) + ε * μ_mk t := by
          have h1 := (measureReal_mono htri_sub
            (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩)
              (measure_union_le _ _))).trans (measureReal_union_le _ _)
          have h2 := measureReal_symmDiff_ball_le hn x (cSeq k)
            (symmetrizedRadius_nonneg volume (U_mk t))
          have h3 : 2 * (n : ℝ) * ωₙ * (r_mk t) ^ (n - 1) * ‖x - cSeq k‖ ≤
              C_b * (ε * μ_mk t / C_b) :=
            mul_le_mul (by dsimp only [C_b]; linarith) hk.le (norm_nonneg _) hCb_pos.le
          rw [mul_div_cancel₀ _ hCb_pos.ne'] at h3
          linarith
        have hbdd_inf : BddBelow
            (range fun j : ℕ ↦ volume.real (U_mk t ∆ ball (cSeq j) (r_mk t)) / μ_mk t) :=
          ⟨0, by rintro _ ⟨_, rfl⟩; exact div_nonneg measureReal_nonneg hμ_pos.le⟩
        have hk_le : (⨅ j : ℕ, volume.real (U_mk t ∆ ball (cSeq j) (r_mk t)) / μ_mk t) ≤
            volume.real (U_mk t ∆ ball (cSeq k) (r_mk t)) / μ_mk t :=
          ciInf_le hbdd_inf k
        calc (⨅ j : ℕ, volume.real (U_mk t ∆ ball (cSeq j) (r_mk t)) / μ_mk t)
            ≤ (volume.real (U_mk t ∆ ball x (r_mk t)) + ε * μ_mk t) / μ_mk t :=
              hk_le.trans (div_le_div_of_nonneg_right hsd_le hμ_pos.le)
          _ = volume.real (U_mk t ∆ ball x (r_mk t)) / μ_mk t + ε := by
              rw [add_div, mul_div_cancel_right₀ _ hμ_pos.ne']
  rw [h_eq_iInf]
  exact Measurable.iInf hφ_meas

/-- Borel measurability of `t ↦ fraenkelAsymmetry volume {x ∈ Ω | t < |u x|}`. -/
theorem measurable_fraenkelAsymmetry_superlevel {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2) :
    Measurable fun t : ℝ ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω 2) x|} := by
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  have hcongr : (fun t : ℝ ↦ fraenkelAsymmetry volume
      {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
        t < |W1p.value (u : W1p volume Ω 2) x|}) =
      fun t : ℝ ↦ fraenkelAsymmetry volume
        {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) | t < |v_mk x|} := by
    ext t
    exact fraenkelAsymmetry_congr_ae (ae_eq_set_sep_of_ae_eq hv_ae (fun r ↦ t < |r|))
  rw [hcongr]
  exact measurable_fraenkelAsymmetry_superlevel_mk hn hΩ hv_m

private lemma integrableOn_symm_perimeter_sq_div {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioi 0) volume ∧
      AEMeasurable Ps (volume.restrict (Ioi 0)) := by
  intro E Ωs μu Ps
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have hΩs_bdd : IsBounded (Ωs : Set E) := isBounded_symmetrizedBallOpens volume hΩ
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have h0 := (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩs_bdd uStar
    measurableSet_Ioi subset_rfl).1
  have hnn_uS : 0 ≤ᵐ[volume.restrict (Ωs : Set E)] W1p.value (uStar : W1p volume Ωs 2) := by
    have h := W1p0.schwarzSymmetrization_nonneg_ae hΩ hp1 hp_top u
    rwa [← coe_symmetrizedBallOpens volume Ω, huStar_eq] at h
  have hPs_int : IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t)) (Ioi 0) volume := by
    refine h0.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
    simp only [Ps, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one]
    rw [perimeter_congr_ae (ae_restrict_of_ae (ae_eq_set_lt_abs_of_nonneg hnn_uS t))]
    congr 2
    exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
      have h1 := distributionFun_schwarzSymmetrization_eq_of_nonneg hp1 hp_top hΩ u hs.le
      rwa [huStar_eq] at h1)
  have hm_rhs : Measurable (fun t : ℝ ↦ (n : ℝ) *
      volume.real (ball (0 : E) 1) ^ (n : ℝ)⁻¹ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ))) :=
    ((antitone_distributionFun (volume.restrict (Ω : Set E))
      (W1p.value (u : W1p volume Ω 2))).measurable.pow_const _).const_mul _
  have hm_Ps : AEMeasurable Ps (volume.restrict (Ioi 0)) :=
    (hm_rhs.aemeasurable.restrict).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) ↦ by
        obtain ⟨_, hPs_val⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
        rw [huStar_eq] at hPs_val; exact hPs_val.symm))
  exact ⟨hPs_int, hm_Ps⟩

private lemma integrableOn_and_integral_asymmetry_sq_le {C E_diff : ℝ} (hC : 0 < C)
    {Pu Ps d α : ℝ → ℝ}
    (hdiff_int : IntegrableOn (fun t ↦ (Pu t ^ 2 - Ps t ^ 2) / d t) (Ioi 0) volume)
    (hm_Ps : AEMeasurable Ps (volume.restrict (Ioi 0)))
    (hm_d : Measurable d) (hd_nn : ∀ t, 0 ≤ d t) (hm_α : Measurable α)
    (hfmp_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), Ps t ^ 2 * (1 + 2 * α t ^ 2 / C) ≤ Pu t ^ 2)
    (hceft : ∫ t in Ioi (0 : ℝ), (Pu t ^ 2 - Ps t ^ 2) / d t ≤ E_diff) :
    IntegrableOn (fun t ↦ Ps t ^ 2 / d t * α t ^ 2) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / d t * α t ^ 2 ≤ (C / 2) * E_diff := by
  have hae_le : ∀ᵐ t ∂volume.restrict (Ioi 0),
      Ps t ^ 2 / d t * α t ^ 2 ≤ (C / 2) * ((Pu t ^ 2 - Ps t ^ 2) / d t) := by
    filter_upwards [hfmp_ae] with t ht
    have hsq_le : Ps t ^ 2 * α t ^ 2 ≤ (C / 2) * (Pu t ^ 2 - Ps t ^ 2) := by
      have h1 : 2 * (Ps t ^ 2 * α t ^ 2) / C ≤ Pu t ^ 2 - Ps t ^ 2 := by
        linarith [show Ps t ^ 2 * (1 + 2 * α t ^ 2 / C) =
          Ps t ^ 2 + 2 * (Ps t ^ 2 * α t ^ 2) / C by ring]
      rw [div_le_iff₀ hC] at h1
      linarith
    calc Ps t ^ 2 / d t * α t ^ 2
        = (Ps t ^ 2 * α t ^ 2) / d t := by ring
      _ ≤ ((C / 2) * (Pu t ^ 2 - Ps t ^ 2)) / d t := div_le_div_of_nonneg_right hsq_le (hd_nn t)
      _ = (C / 2) * ((Pu t ^ 2 - Ps t ^ 2) / d t) := by ring
  have hm_prod : AEStronglyMeasurable
      (fun t ↦ Ps t ^ 2 / d t * α t ^ 2) (volume.restrict (Ioi 0)) :=
    (((hm_Ps.pow_const 2).div hm_d.aemeasurable).mul
      (hm_α.pow_const 2).aemeasurable).aestronglyMeasurable
  have hint_prod : IntegrableOn (fun t ↦ Ps t ^ 2 / d t * α t ^ 2) (Ioi 0) volume := by
    refine (hdiff_int.const_mul (C / 2)).mono' hm_prod ?_
    filter_upwards [hae_le] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (hd_nn t)) (sq_nonneg _))]
    exact ht
  refine ⟨hint_prod, ?_⟩
  calc ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / d t * α t ^ 2
      ≤ ∫ t in Ioi (0 : ℝ), (C / 2) * ((Pu t ^ 2 - Ps t ^ 2) / d t) :=
        integral_mono_ae hint_prod (hdiff_int.const_mul _) hae_le
    _ = (C / 2) * ∫ t in Ioi (0 : ℝ), (Pu t ^ 2 - Ps t ^ 2) / d t := integral_const_mul _ _
    _ ≤ (C / 2) * E_diff := mul_le_mul_of_nonneg_left hceft (by positivity)

private lemma fmp_sq_superlevel_ae {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2)
    (uStar : W1p0 volume (symmetrizedBallOpens volume Ω) 2)
    (huStar_eq : ∀ (hΩ₁ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
      (f₁ : Fact ((1 : ℝ≥0∞) ≤ 2)) (p₁ : (1 : ℝ≥0∞) < 2) (q₁ : (2 : ℝ≥0∞) ≠ ∞),
      @W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 f₁ hΩ₁ p₁ q₁ u = uStar) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let Pu : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    ∀ᵐ t ∂volume.restrict (Ioi 0),
      Ps t ^ 2 * (1 + 2 * α t ^ 2 / fmpIsoperimetricConst n) ≤ Pu t ^ 2 := by
  intro E Ωs Ps Pu α
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u] with t (ht0 : 0 < t) hPu_lt
  have hnm : NullMeasurableSet
      {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} volume :=
    (Ω.isOpen.measurableSet.inter
      (measurableSet_lt measurable_const hv_m.norm)).nullMeasurableSet.congr
      (ae_eq_set_sep_of_ae_eq hv_ae.symm (fun r ↦ t < |r|))
  have hfin : volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ≠ ∞ :=
    ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
  have hfmp := quantitativeIsoperimetricFMP_sq_toReal hn hnm hfin hPu_lt.ne
  rw [← distributionFun_restrict_eq] at hfmp
  obtain ⟨_, hPs_val⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht0.le
  rw [huStar_eq] at hPs_val; change Ps t = _ at hPs_val
  rwa [← hPs_val] at hfmp

/-- **Integrated squared Fraenkel asymmetry bound** (`\label{lem:ab-fraenkel}`):
`∫_0^∞ (P_*(t)² / (-μ'(t))) α(t)² dt ≤ (fmpIsoperimetricConst n / 2) * E(u) * ‖∇u*‖₂²`. -/
theorem setIntegral_perimeter_sq_div_mul_fraenkelAsymmetry_sq_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let Ps : ℝ → ℝ := fun t ↦
      (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t) * α t ^ 2) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / (-deriv μu t) * α t ^ 2 ≤
        (fmpIsoperimetricConst n / 2) * polyaSzegoDeficit hΩ u (by norm_num) (by norm_num) *
          ∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2 := by
  intro E Ωs uStar μu Ps α
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE
  clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  let Pu : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}).toReal
  have hPu_int : IntegrableOn (fun t ↦ Pu t ^ 2 / (-deriv μu t)) (Ioi 0) volume := by
    simpa only [Pu, μu, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one] using
      (integrableOn_perimeter_rpow_div_neg_deriv_distributionFun hp1 hp_top hΩ u
        measurableSet_Ioi subset_rfl).1
  obtain ⟨hPs_int, hm_Ps_Ioi⟩ := integrableOn_symm_perimeter_sq_div hn hΩ u uStar huStar_eq
  have hdiff_int : IntegrableOn (fun t ↦ (Pu t ^ 2 - Ps t ^ 2) / (-deriv μu t)) (Ioi 0) volume :=
    (hPu_int.sub hPs_int).congr_fun (fun _ _ ↦ (sub_div _ _ _).symm) measurableSet_Ioi
  have hceft := setIntegral_perimeter_sq_sub_schwarzSymmetrization_sq_div_le hΩ u
    measurableSet_Ioi subset_rfl
  rw [huStar_eq] at hceft
  have hdef := polyaSzegoDeficit_eq_of_pos hΩ u (by norm_num) (by norm_num)
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hE_orig)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hdef
  rw [huStar_eq] at hdef
  have hdiff_eq := sub_eq_deficit_mul hE.ne' hdef
  obtain ⟨hint, hle⟩ := integrableOn_and_integral_asymmetry_sq_le (fmpIsoperimetricConst_pos hn)
    hdiff_int hm_Ps_Ioi (measurable_deriv μu).neg
    (fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    (measurable_fraenkelAsymmetry_superlevel (by omega) hΩ u)
    (fmp_sq_superlevel_ae hn hΩ u uStar huStar_eq) (hceft.trans_eq hdiff_eq)
  exact ⟨hint, hle.trans_eq (mul_assoc _ _ _).symm⟩

private lemma setIntegral_Ioi_neg_deriv_distributionFun_le {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (u : W1p0 volume Ω 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    ∫ t in Ioi (0 : ℝ), -deriv μu t ≤ m₀ := by
  intro E μu m₀
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let d : ℝ → ℝ := fun t ↦ -deriv μu t
  have hd_nn : ∀ t, 0 ≤ d t := fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t)
  have hd_int : Integrable d (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_neg_deriv_distributionFun hΩ u).integrableOn
  let F : ℕ → ℝ → ℝ := fun k t ↦ (Ioo (0 : ℝ) ((k : ℝ) + 1)).indicator d t
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ t in Ioi (0 : ℝ), F k t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), d t)) := by
    refine tendsto_integral_filter_of_dominated_convergence d
      (Eventually.of_forall fun k ↦ hd_int.aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun t ↦ ?_) hd_int ?_
    · dsimp only [F]
      by_cases ht : t ∈ Ioo (0 : ℝ) ((k : ℝ) + 1)
      · rw [indicator_of_mem ht, Real.norm_of_nonneg (hd_nn t)]
      · rw [indicator_of_notMem ht, norm_zero]; exact hd_nn t
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
      refine tendsto_atTop_of_eventually_const (i₀ := ⌊t⌋₊ + 1) fun k hk ↦ ?_
      have hk_gt : t < (k : ℝ) + 1 := by
        have h1 : (⌊t⌋₊ : ℝ) + 1 ≤ k := by exact_mod_cast hk
        linarith [Nat.lt_floor_add_one t]
      dsimp only [F]
      exact indicator_of_mem (mem_Ioo.2 ⟨ht0, hk_gt⟩) d
  refine le_of_tendsto hlim_int (Eventually.of_forall fun k ↦ ?_)
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 Ioo_subset_Ioi_self]
  have hk := setIntegral_neg_deriv_distributionFun_le hΩ u (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  have h0 := distributionFun_zero_eq_support u
  have hnn := distributionFun_nonneg (volume.restrict (Ω : Set E))
    (W1p.value (u : W1p volume Ω 2)) ((k : ℝ) + 1)
  linarith

private lemma cauchy_schwarz_asymmetry_distribution_le {n : ℕ} (hn : 2 ≤ n)
    {m₀ Gs_sq Eu : ℝ} (hm₀ : 0 < m₀) (hGs : 0 < Gs_sq) (hEu : 0 ≤ Eu)
    {μu d Ps α : ℝ → ℝ}
    (hμ_anti : Antitone μu) (hμ_nn : ∀ t, 0 ≤ μu t) (hμ_le : ∀ t > 0, μu t ≤ m₀)
    (hm_d : Measurable d) (hd_nn : ∀ t, 0 ≤ d t)
    (hd_int : IntegrableOn d (Ioi 0) volume) (hd_le : ∫ t in Ioi (0 : ℝ), d t ≤ m₀)
    (hm_Ps : AEMeasurable Ps (volume.restrict (Ioi 0)))
    (hPs_eq : ∀ t > 0, Ps t = (n : ℝ) *
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ^ (n : ℝ)⁻¹ *
        (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)))
    (hm_α : Measurable α) (hα_nn : ∀ t, 0 ≤ α t)
    (hd_pos_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < μu t → 0 < d t)
    (hF_int : IntegrableOn (fun t ↦ Ps t ^ 2 / d t * α t ^ 2) (Ioi 0) volume)
    (hF_le : ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / d t * α t ^ 2 ≤
      (fmpIsoperimetricConst n / 2) * Eu * Gs_sq) :
    IntegrableOn (fun t ↦ α t * μu t) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), α t * μu t ≤
        asymmetryIntegralConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt Gs_sq * Real.sqrt Eu := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  let ωₙ := volume.real (ball (0 : E) 1)
  have hω_pos : 0 < ωₙ := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let κ := (n : ℝ) * ωₙ ^ (n : ℝ)⁻¹
  have hκ_pos : 0 < κ := mul_pos hn_pos (Real.rpow_pos_of_pos hω_pos _)
  let g1 : ℝ → ℝ := fun t ↦ Ps t / Real.sqrt (d t) * α t
  let g2 : ℝ → ℝ := fun t ↦ κ⁻¹ * (μu t) ^ (n : ℝ)⁻¹ * Real.sqrt (d t)
  have hg1_sq : Integrable (fun t ↦ g1 t ^ 2) (volume.restrict (Ioi 0)) :=
    hF_int.congr (.of_forall fun t ↦ by
      dsimp only [g1]; rw [mul_pow, div_pow, Real.sq_sqrt (hd_nn t)])
  have hg2_dom : ∀ t > (0 : ℝ),
      g2 t ^ 2 ≤ κ⁻¹ ^ 2 * m₀ ^ ((2 : ℝ) / (n : ℝ)) * d t := fun t ht ↦ by
    dsimp only [g2]
    rw [mul_pow, mul_pow, Real.sq_sqrt (hd_nn t),
      ← Real.rpow_natCast (_ ^ (n : ℝ)⁻¹) 2, ← Real.rpow_mul (hμ_nn t),
      show (n : ℝ)⁻¹ * (2 : ℕ) = (2 : ℝ) / (n : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hμ_nn t) (hμ_le t ht) (by positivity))
        (sq_nonneg _)) (hd_nn t)
  have hg2_meas : Measurable g2 :=
    ((hμ_anti.measurable.pow_const _).const_mul _).mul hm_d.sqrt
  have hg2_sq : Integrable (fun t ↦ g2 t ^ 2) (volume.restrict (Ioi 0)) := by
    refine (hd_int.const_mul (κ⁻¹ ^ 2 * m₀ ^ ((2 : ℝ) / (n : ℝ)))).mono'
      (hg2_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg2_dom t ht
  have hg1_lp : MemLp g1 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq
      (((hm_Ps.div hm_d.sqrt.aemeasurable).mul hm_α.aemeasurable).aestronglyMeasurable)).2 hg1_sq
  have hg2_lp : MemLp g2 2 (volume.restrict (Ioi 0)) :=
    (memLp_two_iff_integrable_sq hg2_meas.aestronglyMeasurable.restrict).2 hg2_sq
  have hprod_ae : (fun t ↦ α t * μu t) =ᵐ[volume.restrict (Ioi 0)] fun t ↦ g1 t * g2 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hd_pos_ae] with t (ht0 : 0 < t) hdp
    rcases eq_or_lt_of_le (hμ_nn t) with hμ0 | hμ_pos
    · dsimp only [g1, g2]
      have hq_pos : (0 : ℝ) < ((n : ℝ) - 1) / (n : ℝ) := by
        have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.2 hn
        exact div_pos (by linarith) hn_pos
      rw [← hμ0, hPs_eq t ht0, ← hμ0, Real.zero_rpow hq_pos.ne']; ring
    · have hdt_pos : 0 < d t := hdp hμ_pos
      dsimp only [g1, g2]
      rw [hPs_eq t ht0]
      change α t * μu t =
        κ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) / Real.sqrt (d t) * α t *
          (κ⁻¹ * (μu t) ^ (n : ℝ)⁻¹ * Real.sqrt (d t))
      have hpow_μ : (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) * (μu t) ^ (n : ℝ)⁻¹ = μu t := by
        rw [← Real.rpow_add hμ_pos,
          show ((n : ℝ) - 1) / (n : ℝ) + (n : ℝ)⁻¹ = 1 by field_simp [hn_pos.ne']; ring,
          Real.rpow_one]
      have hsq_ne : Real.sqrt (d t) ≠ 0 := (Real.sqrt_pos.2 hdt_pos).ne'
      calc α t * μu t
          = α t * ((κ * κ⁻¹) * ((μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) * (μu t) ^ (n : ℝ)⁻¹) *
              (Real.sqrt (d t) / Real.sqrt (d t))) := by
            rw [mul_inv_cancel₀ hκ_pos.ne', one_mul, hpow_μ, div_self hsq_ne, mul_one]
        _ = κ * (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) / Real.sqrt (d t) * α t *
              (κ⁻¹ * (μu t) ^ (n : ℝ)⁻¹ * Real.sqrt (d t)) := by ring
  have hint_αμ : IntegrableOn (fun t ↦ α t * μu t) (Ioi 0) volume :=
    (hg1_lp.integrable_mul hg2_lp).congr hprod_ae.symm
  refine ⟨hint_αμ, ?_⟩
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hg1_lp hg2_lp
  have hg1_le : ∫ t in Ioi (0 : ℝ), g1 t ^ 2 ≤ (fmpIsoperimetricConst n / 2) * Eu * Gs_sq := by
    have heq : ∫ t in Ioi (0 : ℝ), g1 t ^ 2 = ∫ t in Ioi (0 : ℝ), Ps t ^ 2 / d t * α t ^ 2 :=
      integral_congr_ae (.of_forall fun t ↦ by
        dsimp only [g1]; rw [mul_pow, div_pow, Real.sq_sqrt (hd_nn t)])
    rw [heq]; exact hF_le
  have hg2_le : ∫ t in Ioi (0 : ℝ), g2 t ^ 2 ≤ κ⁻¹ ^ 2 * m₀ ^ (1 + (2 : ℝ) / (n : ℝ)) := by
    have h1 : ∫ t in Ioi (0 : ℝ), g2 t ^ 2 ≤
        ∫ t in Ioi (0 : ℝ), κ⁻¹ ^ 2 * m₀ ^ ((2 : ℝ) / (n : ℝ)) * d t :=
      integral_mono_ae hg2_sq (hd_int.const_mul _)
        ((ae_restrict_mem measurableSet_Ioi).mono hg2_dom)
    have hm_pow : m₀ ^ ((2 : ℝ) / (n : ℝ)) * m₀ = m₀ ^ (1 + (2 : ℝ) / (n : ℝ)) := by
      conv_lhs => rhs; rw [← Real.rpow_one m₀]
      rw [← Real.rpow_add hm₀, add_comm]
    calc ∫ t in Ioi (0 : ℝ), g2 t ^ 2
        ≤ (κ⁻¹ ^ 2 * m₀ ^ ((2 : ℝ) / (n : ℝ))) * ∫ t in Ioi (0 : ℝ), d t :=
          h1.trans_eq (integral_const_mul _ _)
      _ ≤ (κ⁻¹ ^ 2 * m₀ ^ ((2 : ℝ) / (n : ℝ))) * m₀ :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = κ⁻¹ ^ 2 * m₀ ^ (1 + (2 : ℝ) / (n : ℝ)) := by rw [mul_assoc, hm_pow]
  have hLHS_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), α t * μu t :=
    setIntegral_nonneg measurableSet_Ioi fun t _ ↦ mul_nonneg (hα_nn t) (hμ_nn t)
  rw [← Real.sqrt_sq hLHS_nn, integral_congr_ae hprod_ae]
  have hrhs_sq : (asymmetryIntegralConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
      Real.sqrt Gs_sq * Real.sqrt Eu) ^ 2 =
      ((fmpIsoperimetricConst n / 2) * Eu * Gs_sq) *
      (κ⁻¹ ^ 2 * m₀ ^ (1 + (2 : ℝ) / (n : ℝ))) := by
    unfold asymmetryIntegralConst
    change (Real.sqrt (fmpIsoperimetricConst n / 2) / κ * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
      Real.sqrt Gs_sq * Real.sqrt Eu) ^ 2 = _
    rw [mul_pow, mul_pow, mul_pow, div_pow,
      Real.sq_sqrt (div_nonneg (fmpIsoperimetricConst_pos hn).le zero_le_two),
      Real.sq_sqrt hGs.le, Real.sq_sqrt hEu,
      ← Real.rpow_natCast (m₀ ^ _) 2, ← Real.rpow_mul hm₀.le,
      show ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) * (2 : ℕ) = 1 + (2 : ℝ) / (n : ℝ) by push_cast; ring,
      inv_pow, div_eq_mul_inv]
    ring
  have hrhs_nn : 0 ≤ asymmetryIntegralConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
      Real.sqrt Gs_sq * Real.sqrt Eu := by
    have hc := asymmetryIntegralConst_pos hn
    have hm := Real.rpow_pos_of_pos hm₀ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹)
    positivity
  have hfmp_nn : 0 ≤ (fmpIsoperimetricConst n / 2) * Eu * Gs_sq := by
    have := fmpIsoperimetricConst_pos hn; positivity
  rw [← Real.sqrt_sq hrhs_nn, hrhs_sq]
  exact Real.sqrt_le_sqrt (hcs.trans (mul_le_mul hg1_le hg2_le
    (integral_nonneg fun _ ↦ sq_nonneg _) hfmp_nn))

/-- **Volume-weighted integrated Fraenkel asymmetry bound** (`\label{lem:ab-fraenkel}`):
`∫_0^∞ α(t) μ_u(t) dt ≤ asymmetryIntegralConst n * m₀^(1/n + 1/2) * ‖∇u*‖₂ * √E(u)`. -/
theorem setIntegral_fraenkelAsymmetry_mul_distributionFun_le {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω 2)
    (hsupp : 0 < volume.real {x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) |
      W1p.value (u : W1p volume Ω 2) x ≠ 0})
    (hE : 0 < ∫ x in (symmetrizedBallOpens volume Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖W1p.gradient ((@W1p0.schwarzSymmetrization (EuclideanSpace ℝ (Fin n)) _ _ _ _ _
        volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u) :
        W1p volume (symmetrizedBallOpens volume Ω) 2) x‖ ^ 2) :
    let E := EuclideanSpace ℝ (Fin n)
    let m₀ := volume.real {x ∈ (Ω : Set E) | W1p.value (u : W1p volume Ω 2) x ≠ 0}
    let Ωs := symmetrizedBallOpens volume Ω
    let uStar := @W1p0.schwarzSymmetrization E _ _ _ _ _
      volume _ Ω 2 ⟨by norm_num⟩ hΩ (by norm_num) (by norm_num) u
    let μu := distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2))
    let α : ℝ → ℝ := fun t ↦
      fraenkelAsymmetry volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|}
    IntegrableOn (fun t ↦ α t * μu t) (Ioi 0) volume ∧
      ∫ t in Ioi (0 : ℝ), α t * μu t ≤
        asymmetryIntegralConst n * m₀ ^ ((n : ℝ)⁻¹ + (2 : ℝ)⁻¹) *
          Real.sqrt (∫ x in (Ωs : Set E), ‖W1p.gradient (uStar : W1p volume Ωs 2) x‖ ^ 2) *
          Real.sqrt (polyaSzegoDeficit hΩ u (by norm_num) (by norm_num)) := by
  intro E m₀ Ωs uStar μu α
  have huStar_eq := schwarzSymm_eq_canonical u uStar rfl
  have hE_orig := hE; rw [huStar_eq] at hE
  clear_value uStar
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hp1 : (1 : ℝ≥0∞) < 2 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.2 hΩ.measure_lt_top.ne
  have hn0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hω_pos : 0 < volume.real (ball (0 : E) 1) := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  let Ps : ℝ → ℝ := fun t ↦
    (perimeter volume ⊤ {x ∈ (Ωs : Set E) | t < W1p.value (uStar : W1p volume Ωs 2) x}).toReal
  obtain ⟨hF_int, hF_le⟩ :=
    setIntegral_perimeter_sq_div_mul_fraenkelAsymmetry_sq_le hn hΩ u hE_orig
  dsimp only [Ωs, μu, α] at hF_int hF_le
  rw [huStar_eq] at hF_int hF_le
  change IntegrableOn (fun t ↦ Ps t ^ 2 / (-deriv μu t) * α t ^ 2) _ _ at hF_int
  change ∫ t in Ioi 0, Ps t ^ 2 / (-deriv μu t) * α t ^ 2 ≤ _ at hF_le
  have hPs_eq : ∀ t > 0, Ps t = (n : ℝ) * volume.real (ball (0 : E) 1) ^ (n : ℝ)⁻¹ *
      (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) := fun t ht ↦ by
    obtain ⟨_, hPs_val⟩ := superlevel_schwarzSymmetrization_ae_eq_ball hn hΩ u ht.le
    rw [huStar_eq] at hPs_val; exact hPs_val
  obtain ⟨_, hm_Ps_Ioi⟩ := integrableOn_symm_perimeter_sq_div hn hΩ u uStar huStar_eq
  obtain ⟨v_mk, hv_m, hv_ae⟩ := exists_measurable_ae_w1p0 u
  have hd_pos_ae : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < μu t → 0 < -deriv μu t := by
    filter_upwards [ae_perimeter_setOf_lt_abs_lt_top_Ioi hp_top hΩ u,
      ae_neg_deriv_distributionFun_pos_of_perimeter_pos hp1 hp_top hΩ u]
      with t hP_lt hd_pos hμ_pos
    have hnm : NullMeasurableSet
        {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} volume :=
      (Ω.isOpen.measurableSet.inter
        (measurableSet_lt measurable_const hv_m.norm)).nullMeasurableSet.congr
        (ae_eq_set_sep_of_ae_eq hv_ae.symm (fun r ↦ t < |r|))
    have hfin : volume {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ≠ ∞ :=
      ((measure_mono (sep_subset _ _)).trans_lt hΩ.measure_lt_top).ne
    have hfmp := quantitativeIsoperimetricFMP_toReal hn hnm hfin hP_lt.ne
    rw [← distributionFun_restrict_eq] at hfmp
    have hκ_p : 0 < (n : ℝ) * volume.real (ball (0 : E) 1) ^ (n : ℝ)⁻¹ *
        (μu t) ^ (((n : ℝ) - 1) / (n : ℝ)) :=
      mul_pos (mul_pos hn_pos (Real.rpow_pos_of_pos hω_pos _)) (Real.rpow_pos_of_pos hμ_pos _)
    have h1 : 1 ≤ 1 + fraenkelAsymmetry volume
        {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|} ^ 2 /
          fmpIsoperimetricConst n :=
      le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (fmpIsoperimetricConst_pos hn).le)
    exact hd_pos ((hκ_p.trans_le (le_mul_of_one_le_right hκ_p.le h1)).trans_le hfmp)
  exact cauchy_schwarz_asymmetry_distribution_le hn hsupp hE
    (polyaSzegoDeficit_nonneg hΩ u (by norm_num) (by norm_num))
    (antitone_distributionFun (volume.restrict (Ω : Set E)) (W1p.value (u : W1p volume Ω 2)))
    (fun t ↦ distributionFun_nonneg (volume.restrict (Ω : Set E))
      (W1p.value (u : W1p volume Ω 2)) t)
    (fun t ht ↦ by
      rw [← distributionFun_zero_eq_support u]
      exact antitone_distributionFun (volume.restrict (Ω : Set E))
        (W1p.value (u : W1p volume Ω 2)) ht.le)
    (measurable_deriv μu).neg (fun t ↦ neg_nonneg.2 (deriv_distributionFun_nonpos hΩ u t))
    (integrable_neg_deriv_distributionFun hΩ u).integrableOn
    (setIntegral_Ioi_neg_deriv_distributionFun_le hΩ u)
    hm_Ps_Ioi hPs_eq (measurable_fraenkelAsymmetry_superlevel (by omega) hΩ u)
    (fun t ↦ fraenkelAsymmetry_nonneg volume
      {x ∈ (Ω : Set E) | t < |W1p.value (u : W1p volume Ω 2) x|})
    hd_pos_ae hF_int hF_le

end PaperLib.Analysis.Sobolev

end
