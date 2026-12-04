module

public import PaperLib.Analysis.Complex.BekolleBonami.DenseDyadicRestriction
public import PaperLib.Analysis.Complex.BekolleBonami.ContinuousReverseHolder

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous $B_{1,\Omega}$ Extension Characterization via Rotated Dyadic Grids

This module proves the continuous extension characterization for restricted Békollé–Bonami
$B_{1,\Omega}$ weights of bounded hyperbolic oscillation on arbitrary unions $\Omega \subseteq
\mathbb{D}$ of Carleson $1/2$-top halves
(`PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiB1_extension`,
`PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiB1_extension_iff`), together with the
dyadic extension characterization
(`PaperLib.Analysis.Complex.BekolleBonami.isDyadicBekolleBonamiB1_extension_iff`).

## Main declarations

* `PaperLib.Analysis.Complex.BekolleBonami.isDyadicBekolleBonamiB1_denseDyadicRestrict_rpow`:
  uniform dyadic $B_{1,\mathcal{D}(\alpha),\Omega_\alpha}$ bound for
  `(denseDyadicRestrict Ω w α) ^ q`.
* `PaperLib.Analysis.Complex.BekolleBonami.one_sub_norm_le_of_hyperbolicDist`,
  `PaperLib.Analysis.Complex.BekolleBonami.dyadicHyperbolicDist_le_logb_enclosing`:
  radial and enclosing dyadic-arc hyperbolic distance comparison lemmas.
* `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiB1_extension`,
  `PaperLib.Analysis.Complex.BekolleBonami.isBekolleBonamiB1_extension_iff`:
  constructive forward extension and full characterization for restricted continuous
  $B_{1,\Omega}$ weights.
* `PaperLib.Analysis.Complex.BekolleBonami.isDyadicBekolleBonamiB1_extension_iff`:
  full characterization for restricted dyadic $B_{1,\mathcal{D}(\alpha),\Omega}$ weights.
-/

public section

namespace PaperLib.Analysis.Complex.BekolleBonami

open _root_.Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise Real

/-! ### 1. Uniform dyadic $B_1$ bound on dense dyadic domains -/

/-- Uniform dyadic $B_{1, \mathcal{D}(\alpha), \Omega_\alpha}$ bound for
`(denseDyadicRestrict Ω w α) ^ q`. -/
theorem isDyadicBekolleBonamiB1_denseDyadicRestrict_rpow {Ω : Set ℂ}
    (hΩ : IsUnionOfTopHalves Ω) {q L B : ℝ} (hq : 1 < q) (hB0 : 0 < B)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w (diskArea.restrict Ω))
    (hw_osc : HasBddHypOscOnWith Ω L w)
    (hw_B1 : IsBekolleBonamiB1 Ω (fun z ↦ w z ^ q))
    (hB : ∀ᵐ u ∂diskArea.restrict Ω,
      bekolleBonamiMaximal Ω (fun v ↦ w v ^ q) u ≤ ENNReal.ofReal B * w u ^ q) (α : ℝ) :
    let K := 18 * B * Real.exp (q * (L * (1 + (4 + 4 * Real.pi))))
    IsDyadicBekolleBonamiB1 α (denseDyadicDomain (1 / 18) α Ω)
        (fun z ↦ denseDyadicRestrict Ω w α z ^ q) ∧
      dyadicBekolleBonamiB1Char α (denseDyadicDomain (1 / 18) α Ω)
        (fun z ↦ denseDyadicRestrict Ω w α z ^ q) ≤ ENNReal.ofReal K := by
  intro K
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hK0 : 0 < K := by dsimp [K]; positivity
  have hΩα_sub := (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).subset_ball
  have hΩα_meas := (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).measurableSet
  have hae_fin : ∀ᵐ z ∂diskArea.restrict (denseDyadicDomain (1 / 18) α Ω),
      0 < denseDyadicRestrict Ω w α z ^ q ∧ denseDyadicRestrict Ω w α z ^ q < ∞ :=
    (ae_restrict_mem hΩα_meas).mono fun z hzD ↦ by
      obtain ⟨p, hp, hzp⟩ := mem_denseDyadicDomain_iff.mp hzD
      have hfin := avg_pos_lt_top_of_osc (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw_osc hp
      rw [← denseDyadicRestrict_eq_of_mem_tile hp hzp] at hfin
      exact ⟨ENNReal.rpow_pos hfin.1 hfin.2.ne, ENNReal.rpow_lt_top_of_nonneg hq0.le hfin.2.ne⟩
  have hint_fin :
      ∫⁻ z in denseDyadicDomain (1 / 18) α Ω, denseDyadicRestrict Ω w α z ^ q ∂diskArea < ∞ :=
    calc ∫⁻ z in denseDyadicDomain (1 / 18) α Ω, denseDyadicRestrict Ω w α z ^ q ∂diskArea
        = ∫⁻ z in dyadicSquare α 0 0 ∩ denseDyadicDomain (1 / 18) α Ω,
            denseDyadicRestrict Ω w α z ^ q ∂diskArea := by
          rw [Set.inter_eq_right.mpr (dyadicSquare_zero_zero α ▸ hΩα_sub)]
      _ ≤ 18 * ∫⁻ u in dyadicSquare α 0 0 ∩ Ω, w u ^ q ∂diskArea :=
          denseDyadicRestrict_rpow_lintegral_le (IsUnionOfTopHalves.nullMeasurableSet hΩ)
            hq hw_meas α (by norm_num)
      _ ≤ 18 * ∫⁻ u in Ω, w u ^ q ∂diskArea :=
          mul_le_mul' le_rfl (lintegral_mono_set Set.inter_subset_right)
      _ < ∞ := ENNReal.mul_lt_top (by norm_num) (isBekolleBonamiB1_iff.mp hw_B1).2.1
  have hae_max : ∀ᵐ z ∂diskArea.restrict (denseDyadicDomain (1 / 18) α Ω),
      dyadicBekolleBonamiMaximal α (denseDyadicDomain (1 / 18) α Ω)
        (fun z ↦ denseDyadicRestrict Ω w α z ^ q) z ≤
        ENNReal.ofReal K * denseDyadicRestrict Ω w α z ^ q :=
    (ae_restrict_mem hΩα_meas).mono fun z hzD ↦ by
      obtain ⟨p₀, hp₀, hzp₀⟩ := mem_denseDyadicDomain_iff.mp hzD
      let T₀ := dyadicTopHalf α (1 / 2) p₀.1 p₀.2
      have hT₀_null : NullMeasurableSet (T₀ ∩ Ω) diskArea :=
        (dyadicTopHalf_def α (1 / 2) p₀.1 p₀.2 ▸
          measurableSet_carlesonTopHalf.nullMeasurableSet).inter
          (IsUnionOfTopHalves.nullMeasurableSet hΩ)
      have hne_bot : NeBot (ae (diskArea.restrict (T₀ ∩ Ω))) := ae_neBot.mpr fun h0 ↦
        (tile_inter_diskArea_pos hp₀).ne' (by
          simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using
            congrArg (· univ) h0)
      obtain ⟨u₀, hu₀, hu₀_max⟩ := ((ae_restrict_mem₀ hT₀_null).and
        (ae_mono (Measure.restrict_mono Set.inter_subset_right le_rfl) hB)).exists
      have hwu₀_le : w u₀ ^ q ≤ ENNReal.ofReal (Real.exp (q * (L * (1 + (4 + 4 * Real.pi))))) *
          denseDyadicRestrict Ω w α z ^ q := by
        have h1 := ENNReal.rpow_le_rpow
          (denseDyadicRestrict_tile_ratio_le hΩ hw_osc hp₀ hzp₀ hu₀) hq0.le
        rwa [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
          ← Real.exp_mul, mul_comm _ q] at h1
      rw [dyadicBekolleBonamiMaximal_def]
      refine iSup₂_le fun n k ↦ iSup₂_le fun hk ⟨hzS, _⟩ ↦ ?_
      have hsq_le : (diskArea (dyadicSquare α n k))⁻¹ *
          ∫⁻ u in dyadicSquare α n k ∩ Ω, w u ^ q ∂diskArea ≤
          bekolleBonamiMaximal Ω (fun v ↦ w v ^ q) u₀ := by
        rw [dyadicSquare_def, bekolleBonamiMaximal_def]
        exact le_iSup₂_of_le (α + (k : ℝ) / (2 : ℝ) ^ n) ((2 : ℝ)⁻¹ ^ n) <|
          le_iSup₂_of_le (by positivity) (pow_le_one₀ (by positivity) (by norm_num)) <|
            le_iSup_of_le (dyadicSquare_def α n k ▸
              dyadicTopHalf_subset_dyadicSquare_of_nonempty hp₀.1 hk ⟨z, hzp₀, hzS⟩ hu₀.1) le_rfl
      calc (diskArea (dyadicSquare α n k))⁻¹ *
            ∫⁻ ζ in dyadicSquare α n k ∩ denseDyadicDomain (1 / 18) α Ω,
              denseDyadicRestrict Ω w α ζ ^ q ∂diskArea
          ≤ 18 * ((diskArea (dyadicSquare α n k))⁻¹ *
              ∫⁻ u in dyadicSquare α n k ∩ Ω, w u ^ q ∂diskArea) := by
            rw [mul_left_comm]
            exact mul_le_mul' le_rfl (denseDyadicRestrict_rpow_lintegral_le
              (IsUnionOfTopHalves.nullMeasurableSet hΩ) hq hw_meas α hk)
        _ ≤ 18 * bekolleBonamiMaximal Ω (fun v ↦ w v ^ q) u₀ := mul_le_mul' le_rfl hsq_le
        _ ≤ 18 * (ENNReal.ofReal B * w u₀ ^ q) := mul_le_mul' le_rfl hu₀_max
        _ ≤ 18 * (ENNReal.ofReal B *
              (ENNReal.ofReal (Real.exp (q * (L * (1 + (4 + 4 * Real.pi))))) *
                denseDyadicRestrict Ω w α z ^ q)) := by gcongr
        _ = ENNReal.ofReal K * denseDyadicRestrict Ω w α z ^ q := by
            dsimp [K]; rw [show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num, ← mul_assoc,
              ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hB0.le)]
  refine ⟨⟨hae_fin, hint_fin, K.toNNReal, hae_max.mono fun z hz ↦ hz.trans_eq ?_⟩,
    (dyadicBekolleBonamiB1Char_le_iff hae_fin).mpr hae_max⟩
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hK0.le]

/-! ### 2. Geometric-mean averaging and anchor comparison on `Ω` -/

/-- Lower bound on `1 - ‖z‖` in terms of `1 - ‖ζ‖` and the hyperbolic distance `d(z, ζ) ≤ R`. -/
lemma one_sub_norm_le_of_hyperbolicDist {z ζ : ℂ} {R : ℝ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) (hd : TauCeti.hyperbolicDist z ζ ≤ R) :
    (1 - ‖ζ‖) / (2 * Real.exp (2 * R)) ≤ 1 - ‖z‖ := by
  have hzn := mem_ball_zero_iff.mp hz; have hζn := mem_ball_zero_iff.mp hζ
  have htri := (TauCeti.hyperbolicDist_triangle hz (mem_ball_self one_pos) hζ).trans
    (add_le_add hd le_rfl)
  rw [TauCeti.hyperbolicDist_zero_right,
    Real.artanh_eq_half_log ⟨by linarith [norm_nonneg z], hzn.le⟩,
    TauCeti.hyperbolicDist_zero_right,
    Real.artanh_eq_half_log ⟨by linarith [norm_nonneg ζ], hζn.le⟩] at htri
  have hexp := Real.exp_le_exp.mpr (by linarith :
    Real.log ((1 + ‖z‖) / (1 - ‖z‖)) ≤ 2 * R + Real.log ((1 + ‖ζ‖) / (1 - ‖ζ‖)))
  rw [Real.exp_log (div_pos (by linarith [norm_nonneg z]) (by linarith)), Real.exp_add,
    Real.exp_log (div_pos (by linarith [norm_nonneg ζ]) (by linarith))] at hexp
  have hinv : 1 / (1 - ‖z‖) ≤ 2 * Real.exp (2 * R) / (1 - ‖ζ‖) := calc
    1 / (1 - ‖z‖) ≤ (1 + ‖z‖) / (1 - ‖z‖) :=
      div_le_div_of_nonneg_right (by linarith [norm_nonneg z]) (by linarith)
    _ ≤ Real.exp (2 * R) * ((1 + ‖ζ‖) / (1 - ‖ζ‖)) := hexp
    _ ≤ Real.exp (2 * R) * (2 / (1 - ‖ζ‖)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith))
        (Real.exp_pos _).le
    _ = 2 * Real.exp (2 * R) / (1 - ‖ζ‖) := by ring
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at hinv
  rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma circleArc_subset_centered_of_mem {a len c L : ℝ} (hL : len ≤ L)
    (hc : _root_.Complex.exp (2 * Real.pi * I * c) ∈ circleArc a len) :
    circleArc a len ⊆ circleArc (c - L) (2 * L) := fun _ hu ↦ by
  obtain ⟨tz, htz, htz_eq⟩ := mem_circleArc_iff.mp hc
  obtain ⟨t, ht, rfl⟩ := mem_circleArc_iff.mp hu
  obtain ⟨m, hm⟩ := exp_two_pi_I_eq_iff.mp htz_eq.symm
  exact mem_circleArc_iff.mpr ⟨t - m, ⟨by linarith [ht.1, htz.2], by linarith [ht.2, htz.1]⟩,
    exp_two_pi_I_eq_iff.mpr ⟨m, by ring⟩⟩

/-- Upper bound on the dyadic hyperbolic distance `dyadicHyperbolicDist α z ζ` in terms of `R`
and the enclosing dyadic arc length around `z` when `TauCeti.hyperbolicDist z ζ ≤ R`. -/
lemma dyadicHyperbolicDist_le_logb_enclosing {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) {R : ℝ} (hR : 0 ≤ R) (hd : TauCeti.hyperbolicDist z ζ ≤ R)
    (α : ℝ) :
    let L_P := Real.exp (4 * (1 + R)) * (1 - ‖z‖)
    let len_ball := min 1 (2 * L_P)
    let a_ball := argTurn z - len_ball / 2
    dyadicHyperbolicDist α z ζ ≤ Real.logb 2 (4 * Real.exp (4 * (1 + R) + 2 * R)) +
      Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball) := by
  intro L_P len_ball a_ball
  have hzn := mem_ball_zero_iff.mp hz; have hζn := mem_ball_zero_iff.mp hζ
  have hLP_pos : 0 < L_P := mul_pos (Real.exp_pos _) (sub_pos.mpr hzn)
  have hlen_pos : 0 < len_ball := lt_min one_pos (by positivity)
  have hmin_lo : (1 - ‖z‖) / (2 * Real.exp (2 * R)) ≤ min (1 - ‖z‖) (1 - ‖ζ‖) := le_min
    (div_le_self (sub_pos.mpr hzn).le (by nlinarith [Real.one_le_exp (by linarith : 0 ≤ 2 * R)]))
    (one_sub_norm_le_of_hyperbolicDist hζ hz (TauCeti.hyperbolicDist_comm z ζ ▸ hd))
  have hP_le : minSpanningArcLen z ζ ≤ L_P := by
    have hmin_pos : 0 < min (1 - ‖z‖) (1 - ‖ζ‖) := lt_min (sub_pos.mpr hzn) (sub_pos.mpr hζn)
    have hexp := Real.exp_le_exp.mpr ((log_minSpanningArcLen_div_min_le_hyperbolicDist hz hζ).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right hd 1) (by norm_num)))
    rw [Real.exp_log (div_pos (minSpanningArcLen_pos hz) hmin_pos)] at hexp
    exact ((div_le_iff₀ hmin_pos).mp hexp).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.exp_pos _).le)
  have harc_sub : circleArc (minSpanningArcStart z ζ) (minSpanningArcLen z ζ) ⊆
      circleArc a_ball len_ball := by
    rcases le_or_gt 1 (2 * L_P) with h1 | hlt
    · dsimp only [len_ball]; rw [min_eq_left h1, circleArc_len_one]; exact circleArc_subset_sphere
    · have hlen2 : len_ball = 2 * L_P := min_eq_right hlt.le
      rw [hlen2, show a_ball = argTurn z - L_P by dsimp [a_ball]; rw [hlen2]; ring]
      exact circleArc_subset_centered_of_mem hP_le
        (by rw [exp_two_pi_I_mul_argTurn]
            exact pointArc_subset_minSpanningArc_left z ζ (mem_carlesonTopHalf_pointArc hz).2.1)
  have henc_le : enclosingDyadicLen α (minSpanningArcStart z ζ) (minSpanningArcLen z ζ) ≤
      enclosingDyadicLen α a_ball len_ball := by
    rw [enclosingDyadicLen_def, enclosingDyadicLen_def]
    exact pow_le_pow_of_le_one (by positivity) (by norm_num)
      (le_enclosingDyadicGen_of_subset (minSpanningArcLen_pos hz)
        (enclosingDyadicIdx_lt_two_pow α a_ball len_ball)
        (harc_sub.trans (circleArc_subset_enclosingDyadicArc α a_ball len_ball)))
  have hmin_pow : len_ball / (4 * Real.exp (4 * (1 + R) + 2 * R)) ≤
      min ((2 : ℝ)⁻¹ ^ dyadicGen z) ((2 : ℝ)⁻¹ ^ dyadicGen ζ) := by
    have h1 : len_ball / (2 * Real.exp (4 * (1 + R))) ≤ 1 - ‖z‖ := by
      rw [div_le_iff₀ (by positivity)]
      exact (min_le_right _ _).trans_eq (by dsimp [L_P]; ring)
    calc len_ball / (4 * Real.exp (4 * (1 + R) + 2 * R))
        = (len_ball / (2 * Real.exp (4 * (1 + R)))) / (2 * Real.exp (2 * R)) := by
          rw [Real.exp_add]; field_simp; ring
      _ ≤ (1 - ‖z‖) / (2 * Real.exp (2 * R)) := div_le_div_of_nonneg_right h1 (by positivity)
      _ ≤ min ((2 : ℝ)⁻¹ ^ dyadicGen z) ((2 : ℝ)⁻¹ ^ dyadicGen ζ) := hmin_lo.trans
          (le_min ((min_le_left _ _).trans (dyadicGen_radial_spec hz).2)
            ((min_le_right _ _).trans (dyadicGen_radial_spec hζ).2))
  have hdiv_le : ((2 : ℝ)⁻¹ ^ dyadicLCAGen α z ζ) /
      min ((2 : ℝ)⁻¹ ^ dyadicGen z) ((2 : ℝ)⁻¹ ^ dyadicGen ζ) ≤
      4 * Real.exp (4 * (1 + R) + 2 * R) * (enclosingDyadicLen α a_ball len_ball / len_ball) :=
    (div_le_div₀ (enclosingDyadicLen_pos α a_ball len_ball).le
      ((two_inv_pow_dyadicLCAGen_le_enclosingDyadicLen α hz hζ).2.trans henc_le)
      (by positivity) hmin_pow).trans_eq (by
        rw [div_div_eq_mul_div, mul_comm _ (4 * _), mul_div_assoc])
  rw [dyadicHyperbolicDist_eq_logb]
  have hlogb := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (div_pos (by positivity) (lt_min (by positivity) (by positivity))) hdiv_le
  rwa [Real.logb_mul (by positivity)
    (div_pos (enclosingDyadicLen_pos α a_ball len_ball) hlen_pos).ne'] at hlogb

/-! ### 3. Main continuous and dyadic $B_1$ extension characterizations -/

private lemma dyadicB1Ext_uniform_props {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    (hΩ_ne : Ω.Nonempty) {q L B : ℝ} (hq : 1 < q) (hB0 : 0 < B) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω)) (hw_osc : HasBddHypOscOnWith Ω L w)
    (hw_B1 : IsBekolleBonamiB1 Ω (fun z ↦ w z ^ q))
    (hB : ∀ᵐ u ∂diskArea.restrict Ω,
      bekolleBonamiMaximal Ω (fun v ↦ w v ^ q) u ≤ ENNReal.ofReal B * w u ^ q) :
    ∃ K_out L_out : ℝ, 0 < K_out ∧ 0 ≤ L_out ∧
      Measurable (fun p : ℝ × ℂ ↦ dyadicB1Ext p.1 (denseDyadicDomain (1 / 18) p.1 Ω)
        (denseDyadicRestrict Ω w p.1) q p.2) ∧
      ∀ α : ℝ,
        (∀ z ∈ denseDyadicDomain (1 / 18) α Ω,
          dyadicB1Ext α (denseDyadicDomain (1 / 18) α Ω) (denseDyadicRestrict Ω w α) q z =
            denseDyadicRestrict Ω w α z) ∧
        IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1)
          (dyadicB1Ext α (denseDyadicDomain (1 / 18) α Ω) (denseDyadicRestrict Ω w α) q) ∧
        dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1)
          (dyadicB1Ext α (denseDyadicDomain (1 / 18) α Ω) (denseDyadicRestrict Ω w α) q) ≤
            ENNReal.ofReal K_out ∧
        HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_out
          (dyadicB1Ext α (denseDyadicDomain (1 / 18) α Ω) (denseDyadicRestrict Ω w α) q) := by
  have hdense_meas : Measurable (fun p : ℝ × ℂ ↦ denseDyadicRestrict Ω w p.1 p.2) :=
    measurable_denseDyadicRestrict_prod (IsUnionOfTopHalves.nullMeasurableSet hΩ) hw_osc
  have hW_meas : Measurable (fun p : ℝ × ℂ ↦
      dyadicB1Ext p.1 (denseDyadicDomain (1 / 18) p.1 Ω) (denseDyadicRestrict Ω w p.1) q p.2) :=
    measurable_dyadicB1Ext_prod (Ω := fun α ↦ denseDyadicDomain (1 / 18) α Ω)
      (w := denseDyadicRestrict Ω w) measurableSet_denseDyadicDomain_prod hdense_meas q
  have hres : ∀ α : ℝ,
      let L_dyad := 7 * L
      let B_dyad := 18 * B * Real.exp (q * (L * (1 + (4 + 4 * Real.pi))))
      let c₁ := (4 : ℝ) ^ (-(1 / q)) * Real.exp (-L_dyad)
      let C₁ := max 1 (B_dyad ^ (1 / q) * Real.exp L_dyad)
      let K_out := ((2 * q - 1) / (q - 1)) * (C₁ / c₁)
      let L_out := 2 * Real.log (4 * (C₁ / c₁))
      let W_α := dyadicB1Ext α (denseDyadicDomain (1 / 18) α Ω) (denseDyadicRestrict Ω w α) q
      (∀ z ∈ denseDyadicDomain (1 / 18) α Ω, W_α z = denseDyadicRestrict Ω w α z) ∧
        IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W_α ∧
        dyadicBekolleBonamiB1Char α (ball (0 : ℂ) 1) W_α ≤ ENNReal.ofReal K_out ∧
        HasDyadicBddHypOscOnWith α (ball (0 : ℂ) 1) L_out W_α := fun α ↦ by
    have hwα_meas : Measurable (fun z : ℂ ↦ denseDyadicRestrict Ω w α z) :=
      hdense_meas.of_uncurry_left
    have hB1_α := isDyadicBekolleBonamiB1_denseDyadicRestrict_rpow hΩ hq hB0 hw_meas hw_osc
      hw_B1 hB α
    have h := dyadicB1Ext_extension (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω)
      (diskArea_denseDyadicDomain_pos hΩ hΩ_ne α) hq hwα_meas
      (hasDyadicBddHypOscOnWith_denseDyadicRestrict hΩ hw_osc α) hB1_α.1 hB1_α.2
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  refine ⟨_, _, ?_, (hres 0).2.2.2.1, hW_meas, fun α ↦
    ⟨(hres α).1, (hres α).2.1, (hres α).2.2.1, (hres α).2.2.2⟩⟩
  have h1 : 0 < (2 * q - 1) / (q - 1) := div_pos (by linarith) (sub_pos.mpr hq)
  have h2 : 0 < (4 : ℝ) ^ (-(1 / q)) * Real.exp (-(7 * L)) := by positivity
  exact mul_pos h1 (div_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) h2)

private lemma extension_of_sandwich {W₀ W_ext : ℂ → ℝ≥0∞} {M : ℝ} (hM : 0 ≤ M)
    (hW₀_B1 : IsBekolleBonamiB1 (ball (0 : ℂ) 1) W₀)
    (hW₀_osc : HasBddHypOscOn (ball (0 : ℂ) 1) W₀)
    (hsand : ∀ z : ℂ, ENNReal.ofReal (Real.exp (-M)) * W₀ z ≤ W_ext z ∧
      W_ext z ≤ ENNReal.ofReal (Real.exp M) * W₀ z) :
    IsBekolleBonamiB1 (ball (0 : ℂ) 1) W_ext ∧ HasBddHypOscOn (ball (0 : ℂ) 1) W_ext := by
  have hB1 : IsBekolleBonamiB1 (ball (0 : ℂ) 1) W_ext := by
    obtain ⟨hW₀_fin, hW₀_int, C_B1, hC_B1⟩ := isBekolleBonamiB1_iff.mp hW₀_B1
    have hae_fin : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), 0 < W_ext z ∧ W_ext z < ∞ :=
      hW₀_fin.mono fun z ⟨h0, htop⟩ ↦
        ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0.ne').trans_le
          (hsand z).1, (hsand z).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)⟩
    have hint : ∫⁻ z in ball (0 : ℂ) 1, W_ext z ∂diskArea < ∞ := calc
      ∫⁻ z in ball (0 : ℂ) 1, W_ext z ∂diskArea
          ≤ ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.exp M) * W₀ z ∂diskArea :=
            lintegral_mono fun z ↦ (hsand z).2
      _ = ENNReal.ofReal (Real.exp M) * ∫⁻ z in ball (0 : ℂ) 1, W₀ z ∂diskArea :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW₀_int
    let C_ext : ℝ≥0 := (Real.exp (2 * M)).toNNReal * C_B1
    have hC_eq : (C_ext : ℝ≥0∞) = ENNReal.ofReal (Real.exp (2 * M)) * C_B1 := by
      dsimp [C_ext]
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.exp_pos _).le]
    refine ⟨hae_fin, hint, C_ext, hC_B1.mono fun z hz ↦ ?_⟩
    have hM_le : bekolleBonamiMaximal (ball (0 : ℂ) 1) W_ext z ≤
        ENNReal.ofReal (Real.exp M) * bekolleBonamiMaximal (ball (0 : ℂ) 1) W₀ z := by
      rw [bekolleBonamiMaximal_def, bekolleBonamiMaximal_def]
      refine iSup₂_le fun a len ↦ iSup₂_le fun h0 h1 ↦ iSup_le fun hza ↦ ?_
      calc (diskArea (carlesonSquare a len))⁻¹ *
            ∫⁻ u in carlesonSquare a len ∩ ball (0 : ℂ) 1, W_ext u ∂diskArea
          ≤ (diskArea (carlesonSquare a len))⁻¹ *
              ∫⁻ u in carlesonSquare a len ∩ ball (0 : ℂ) 1,
                ENNReal.ofReal (Real.exp M) * W₀ u ∂diskArea :=
            mul_le_mul' le_rfl (lintegral_mono fun u ↦ (hsand u).2)
        _ = ENNReal.ofReal (Real.exp M) * ((diskArea (carlesonSquare a len))⁻¹ *
              ∫⁻ u in carlesonSquare a len ∩ ball (0 : ℂ) 1, W₀ u ∂diskArea) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm]
        _ ≤ ENNReal.ofReal (Real.exp M) * bekolleBonamiMaximal (ball (0 : ℂ) 1) W₀ z :=
            mul_le_mul' le_rfl
              (le_iSup₂_of_le a len <| le_iSup₂_of_le h0 h1 <| le_iSup_of_le hza le_rfl)
    calc bekolleBonamiMaximal (ball (0 : ℂ) 1) W_ext z
        ≤ ENNReal.ofReal (Real.exp M) * (C_B1 * W₀ z) := hM_le.trans (mul_le_mul' le_rfl hz)
      _ ≤ ENNReal.ofReal (Real.exp M) *
            (C_B1 * (ENNReal.ofReal (Real.exp M) * W_ext z)) := by
          gcongr
          calc W₀ z = ENNReal.ofReal (Real.exp M) * (ENNReal.ofReal (Real.exp (-M)) * W₀ z) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
                  add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
            _ ≤ ENNReal.ofReal (Real.exp M) * W_ext z := by gcongr; exact (hsand z).1
      _ = C_ext * W_ext z := by
          rw [hC_eq, show 2 * M = M + M by ring, Real.exp_add,
            ENNReal.ofReal_mul (Real.exp_pos _).le]
          ac_rfl
  refine ⟨hB1, ?_⟩
  obtain ⟨L₀, hL₀0, hW₀_fin, hW₀_osc⟩ := hW₀_osc
  refine ⟨L₀ + 2 * M, by linarith, fun z hz ↦ ?_, fun z hz ζ hζ ↦ ?_⟩
  · obtain ⟨h0, htop⟩ := hW₀_fin z hz
    exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0.ne').trans_le
        (hsand z).1, (hsand z).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)⟩
  · have hlog_diff : ∀ u ∈ ball (0 : ℂ) 1,
        |Real.log (W_ext u).toReal - Real.log (W₀ u).toReal| ≤ M := fun u hu ↦ by
      obtain ⟨h0, htop⟩ := hW₀_fin u ⟨hu, hu⟩
      have h0' : 0 < W_ext u :=
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0.ne').trans_le (hsand u).1
      have htop' : W_ext u < ∞ :=
        (hsand u).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)
      exact abs_log_sub_le_of_sand h0' htop' h0 htop (hsand u).1 (hsand u).2
    have htri1 := abs_sub_le (Real.log (W_ext z).toReal) (Real.log (W₀ z).toReal)
      (Real.log (W_ext ζ).toReal)
    have htri2 := abs_sub_le (Real.log (W₀ z).toReal) (Real.log (W₀ ζ).toReal)
      (Real.log (W_ext ζ).toReal)
    have hz_d := hlog_diff z hz.1
    have hζ_d := hlog_diff ζ hζ.1
    rw [abs_sub_comm (Real.log (W_ext ζ).toReal)] at hζ_d
    have h0_d := hW₀_osc z hz ζ hζ
    have hnn := TauCeti.hyperbolicDist_nonneg z ζ
    nlinarith

/-- **Constructive forward continuous $B_{1,\Omega}$ extension theorem**: if `Ω` is a nonempty
union of Carleson `1 / 2`-top halves, `1 < q`, `w` is `diskArea.restrict Ω`-a.e.-measurable with
bounded hyperbolic oscillation on `Ω`, and `w ^ q ∈ B_{1,\Omega}`, then there exists a global
`diskArea`-a.e.-measurable weight `W ∈ B_1(ball 0 1)` with bounded hyperbolic oscillation on
`ball 0 1` agreeing pointwise with `w` on `Ω`. -/
theorem isBekolleBonamiB1_extension {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    (hΩ_ne : Ω.Nonempty) {q : ℝ} (hq : 1 < q) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω)) (hw_osc : HasBddHypOscOn Ω w)
    (hw_B1 : IsBekolleBonamiB1 Ω (fun z ↦ w z ^ q)) :
    ∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) W ∧
      HasBddHypOscOn (ball (0 : ℂ) 1) W ∧ ∀ z ∈ Ω, W z = w z := by
  obtain ⟨L, hwL⟩ := hw_osc
  have hL0 : 0 ≤ L := (hasBddHypOscOnWith_iff.mp hwL).1
  obtain ⟨_, _, C₀, hC₀⟩ := isBekolleBonamiB1_iff.mp hw_B1
  set B : ℝ := max 1 (C₀ : ℝ)
  have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hC₀_le : (C₀ : ℝ≥0∞) ≤ ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hB_ae : ∀ᵐ u ∂diskArea.restrict Ω,
      bekolleBonamiMaximal Ω (fun v ↦ w v ^ q) u ≤ ENNReal.ofReal B * w u ^ q :=
    hC₀.mono fun u hu ↦ hu.trans (mul_le_mul' hC₀_le le_rfl)
  obtain ⟨K_out, L_out, hK_pos, hL_out0, hW_meas, hα_ext⟩ :=
    dyadicB1Ext_uniform_props hΩ hΩ_ne hq hB_pos hw_meas hwL hw_B1 hB_ae
  let W : ℝ → ℂ → ℝ≥0∞ := fun α ↦
    dyadicB1Ext α (denseDyadicDomain (1 / 18) α Ω) (denseDyadicRestrict Ω w α) q
  have hW_uncurry : Measurable (Function.uncurry W) := hW_meas
  have hlog0_int : IntegrableOn (fun α ↦ Real.log (W α 0).toReal) (Icc (0 : ℝ) 1) volume := by
    rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, hS, hΩ_union⟩
    obtain ⟨ζ₀, hζ₀Ω⟩ := hΩ_ne
    have hζ₀u : ζ₀ ∈ ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2 := hΩ_union ▸ hζ₀Ω
    simp only [Set.mem_iUnion, exists_prop] at hζ₀u
    obtain ⟨⟨a₀, len₀⟩, hpS, hζ₀T⟩ := hζ₀u
    obtain ⟨hlen₀0, hlen₀1⟩ := hS _ hpS
    have hT₀_sub : carlesonTopHalf (1 / 2) a₀ len₀ ⊆ Ω :=
      hΩ_union.symm ▸ Set.subset_biUnion_of_mem
        (u := fun p : ℝ × ℝ ↦ carlesonTopHalf (1 / 2) p.1 p.2) hpS
    have hζ₀b : ζ₀ ∈ ball (0 : ℂ) 1 := IsUnionOfTopHalves.subset_ball hΩ hζ₀Ω
    set R₀ : ℝ := 9 + 18 * Real.pi + TauCeti.hyperbolicDist ζ₀ 0
    set C₀_bd : ℝ := |Real.log (w ζ₀).toReal| + L * (1 + 6 + (9 + 18 * Real.pi)) +
      L_out * (1 + 2 * R₀ / Real.log 2 + 2)
    have hW0 : Measurable (fun α : ℝ ↦ W α 0) := hW_uncurry.of_uncurry_right
    have hmeas0 : Measurable (fun α ↦ Real.log (W α 0).toReal) :=
      Real.measurable_log.comp (ENNReal.measurable_toReal.comp hW0)
    refine Integrable.mono' (integrableOn_const (C := C₀_bd) (hs := by simp))
      hmeas0.aestronglyMeasurable (ae_of_all _ fun α ↦ ?_)
    obtain ⟨_, _, _, hanc⟩ :=
      exists_finite_topHalf_anchors_hitting_denseDyadicTiles
        (by norm_num : (1 / 18 : ℝ) ≤ 1 / 18) α a₀ hlen₀0 hlen₀1
    obtain ⟨z_α, _, hzαD, hdist⟩ := hanc Ω hT₀_sub
    have hzαb : z_α ∈ ball (0 : ℂ) 1 :=
      (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).subset_ball hzαD
    have hdz0 : TauCeti.hyperbolicDist z_α 0 ≤ R₀ :=
      (TauCeti.hyperbolicDist_triangle hzαb (mem_ball_self one_pos) hζ₀b).trans
        (add_le_add (hdist ζ₀ hζ₀T) le_rfl)
    have h1_lo : 1 / (2 * Real.exp (2 * R₀)) ≤ 1 - ‖z_α‖ := by
      simpa using one_sub_norm_le_of_hyperbolicDist hzαb (mem_ball_self one_pos) hdz0
    have hgen_le : (dyadicGen z_α : ℝ) ≤ (2 * R₀ + Real.log 2) / Real.log 2 := by
      have hpow : 1 / (2 * Real.exp (2 * R₀)) ≤ (2 : ℝ)⁻¹ ^ dyadicGen z_α :=
        h1_lo.trans (dyadicGen_radial_spec hzαb).2
      have hlog := Real.log_le_log (by positivity) hpow
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (Real.exp_pos _).ne',
        Real.log_exp, Real.log_pow, Real.log_inv] at hlog
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith
    have hosc_α := (hα_ext α).2.2.2.2.2 0 ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
      z_α ⟨hzαb, hzαb⟩
    rw [dyadicHyperbolicDist_comm α 0 z_α, dyadicHyperbolicDist_zero_right] at hosc_α
    have hanc_log := denseDyadicRestrict_log_diff_anchor hΩ hwL hzαD ⟨hζ₀Ω, hζ₀b⟩ (hdist ζ₀ hζ₀T)
    rw [← (hα_ext α).1 z_α hzαD] at hanc_log
    have htri : |Real.log (W α 0).toReal| ≤ C₀_bd := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hsub := abs_sub_abs_le_abs_sub (Real.log (W α 0).toReal) (Real.log (W α z_α).toReal)
      have hsub2 := abs_sub_abs_le_abs_sub (Real.log (W α z_α).toReal) (Real.log (w ζ₀).toReal)
      have h1 : 1 + (dyadicGen z_α : ℝ) ≤ 1 + 2 * R₀ / Real.log 2 + 2 := by
        have : (2 * R₀ + Real.log 2) / Real.log 2 = 2 * R₀ / Real.log 2 + 1 := by
          field_simp [hlog2.ne']
        linarith
      have := mul_le_mul_of_nonneg_left h1 hL_out0
      dsimp [C₀_bd]; linarith
    simpa only [Real.norm_eq_abs] using htri
  set W₀ := geomAvgWeight W
  obtain ⟨hW₀_B1, _, hW₀_osc⟩ := isBekolleBonamiB1_and_hasBddHypOscOn_geomAvgWeight hK_pos hL_out0
    hW_uncurry (fun α _ ↦ ⟨(hα_ext α).2.1, (hα_ext α).2.2.1⟩)
    (fun α _ ↦ (hα_ext α).2.2.2) hlog0_int
  have hW₀_meas : Measurable W₀ := by
    classical
    let g : ℂ → ℝ := fun z ↦ ∫ α in Icc (0 : ℝ) 1, Real.log (W α z).toReal
    have hg_meas : Measurable g :=
      (StronglyMeasurable.integral_prod_left (μ := volume.restrict (Icc (0 : ℝ) 1))
        (f := fun α z ↦ Real.log (W α z).toReal)
        (Real.measurable_log.comp (ENNReal.measurable_toReal.comp hW_uncurry)).stronglyMeasurable
        ).measurable
    have heq : W₀ = fun z ↦ if z ∈ ball (0 : ℂ) 1 then ENNReal.ofReal (Real.exp (g z)) else 1 := by
      ext z
      by_cases hz : z ∈ ball (0 : ℂ) 1 <;>
        simp [W₀, geomAvgWeight_of_mem_ball, geomAvgWeight_of_notMem_ball, hz, g]
    rw [heq]
    exact Measurable.ite isOpen_ball.measurableSet
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hg_meas))
      measurable_const
  set R_anc : ℝ := 9 + 18 * Real.pi
  set M_anc : ℝ := L * (1 + 6 + R_anc) +
    L_out * (1 + Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)) + 9)
  have hM_anc0 : 0 ≤ M_anc := by
    have : 0 ≤ Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)) :=
      Real.logb_nonneg (by norm_num) (by
        have := Real.one_le_exp (by dsimp [R_anc]; positivity : 0 ≤ 4 * (1 + R_anc) + 2 * R_anc)
        linarith)
    dsimp [M_anc]; positivity
  have hanc_cmp : ∀ z ∈ Ω, |Real.log (W₀ z).toReal - Real.log (w z).toReal| ≤ M_anc := by
    intro z hzΩ
    have hzb : z ∈ ball (0 : ℂ) 1 := IsUnionOfTopHalves.subset_ball hΩ hzΩ
    rcases isUnionOfTopHalves_iff.mp hΩ with ⟨S, hS, hΩ_union⟩
    have hzu : z ∈ ⋃ p ∈ S, carlesonTopHalf (1 / 2) p.1 p.2 := hΩ_union ▸ hzΩ
    simp only [Set.mem_iUnion, exists_prop] at hzu
    obtain ⟨⟨a, len⟩, hpS, hzT⟩ := hzu
    obtain ⟨hlen0, hlen1⟩ := hS _ hpS
    have hT_sub : carlesonTopHalf (1 / 2) a len ⊆ Ω :=
      hΩ_union.symm ▸ Set.subset_biUnion_of_mem
        (u := fun p : ℝ × ℝ ↦ carlesonTopHalf (1 / 2) p.1 p.2) hpS
    let L_P : ℝ := Real.exp (4 * (1 + R_anc)) * (1 - ‖z‖)
    let len_ball : ℝ := min 1 (2 * L_P)
    let a_ball : ℝ := argTurn z - len_ball / 2
    have hlen_ball0 : 0 < len_ball := lt_min one_pos (by
      have := sub_pos.mpr (mem_ball_zero_iff.mp hzb); positivity)
    obtain ⟨hpred_int, hpred_le⟩ :=
      integral_logb_enclosingDyadicLen_le a_ball hlen_ball0 (min_le_left _ _)
    have hlogW_int : IntegrableOn (fun α ↦ Real.log (W α z).toReal) (Icc (0 : ℝ) 1) volume := by
      have hWz : Measurable (fun α : ℝ ↦ W α z) := hW_uncurry.of_uncurry_right
      have hm : Measurable (fun α ↦ Real.log (W α z).toReal) :=
        Real.measurable_log.comp (ENNReal.measurable_toReal.comp hWz)
      have hae : ∀ᵐ α ∂volume.restrict (Icc (0 : ℝ) 1),
          ‖Real.log (W α z).toReal‖ ≤
            |Real.log (W α 0).toReal| + L_out * (1 + (dyadicGen z : ℝ)) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards with α _
        have hbd := (hα_ext α).2.2.2.2.2 z ⟨hzb, hzb⟩ 0
          ⟨mem_ball_self one_pos, mem_ball_self one_pos⟩
        rw [dyadicHyperbolicDist_zero_right] at hbd
        rw [Real.norm_eq_abs]
        linarith [abs_sub_abs_le_abs_sub (Real.log (W α z).toReal) (Real.log (W α 0).toReal)]
      exact Integrable.mono' (hlog0_int.abs.add (integrableOn_const (hs := by simp)))
        hm.aestronglyMeasurable hae
    let C_const : ℝ := L * (1 + 6 + R_anc) +
      L_out * (1 + Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)))
    have hpt_bd : ∀ α : ℝ, |Real.log (W α z).toReal - Real.log (w z).toReal| ≤
        C_const + L_out * Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball) :=
      fun α ↦ by
        obtain ⟨_, _, _, hanc⟩ :=
          exists_finite_topHalf_anchors_hitting_denseDyadicTiles
            (by norm_num : (1 / 18 : ℝ) ≤ 1 / 18) α a hlen0 hlen1
        obtain ⟨z_α, _, hzαD, hdist⟩ := hanc Ω hT_sub
        have hzαb : z_α ∈ ball (0 : ℂ) 1 :=
          (isUnionOfDyadicTopHalves_denseDyadicDomain (1 / 18) α Ω).subset_ball hzαD
        have h1 := (hα_ext α).2.2.2.2.2 z ⟨hzb, hzb⟩ z_α ⟨hzαb, hzαb⟩
        have h2 := denseDyadicRestrict_log_diff_anchor hΩ hwL hzαD ⟨hzΩ, hzb⟩ (hdist z hzT)
        rw [← (hα_ext α).1 z_α hzαD] at h2
        have h3 := dyadicHyperbolicDist_le_logb_enclosing hzb hzαb (by positivity)
          (TauCeti.hyperbolicDist_comm z_α z ▸ hdist z hzT) α
        have htri := (abs_sub_le (Real.log (W α z).toReal) (Real.log (W α z_α).toReal)
          (Real.log (w z).toReal)).trans (add_le_add h1 h2)
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 + dyadicHyperbolicDist α z z_α ≤
          1 + Real.logb 2 (4 * Real.exp (4 * (1 + R_anc) + 2 * R_anc)) +
            Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball)) hL_out0
        dsimp [C_const]; linarith
    have hint_diff : IntegrableOn (fun α ↦ Real.log (W α z).toReal - Real.log (w z).toReal)
        (Icc (0 : ℝ) 1) volume := hlogW_int.sub (integrableOn_const (hs := by simp))
    have hint_rhs : IntegrableOn
        (fun α ↦ C_const + L_out * Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball))
        (Icc (0 : ℝ) 1) volume := (integrableOn_const (hs := by simp)).add (hpred_int.const_mul _)
    have hlog_eq : Real.log (W₀ z).toReal - Real.log (w z).toReal =
        ∫ α in Icc (0 : ℝ) 1, (Real.log (W α z).toReal - Real.log (w z).toReal) := by
      rw [log_toReal_geomAvgWeight W hzb,
        integral_sub hlogW_int (integrableOn_const (hs := by simp)),
        setIntegral_const, Measure.real_def, Real.volume_Icc]
      norm_num
    calc |Real.log (W₀ z).toReal - Real.log (w z).toReal|
        = ‖∫ α in Icc (0 : ℝ) 1, (Real.log (W α z).toReal - Real.log (w z).toReal)‖ := by
          rw [hlog_eq, Real.norm_eq_abs]
      _ ≤ ∫ α in Icc (0 : ℝ) 1, |Real.log (W α z).toReal - Real.log (w z).toReal| :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ α in Icc (0 : ℝ) 1,
            (C_const + L_out * Real.logb 2 (enclosingDyadicLen α a_ball len_ball / len_ball)) :=
          integral_mono_ae hint_diff.abs hint_rhs (ae_of_all _ hpt_bd)
      _ ≤ M_anc := by
          rw [integral_add (integrableOn_const (hs := by simp)) (hpred_int.const_mul _),
            setIntegral_const, Measure.real_def, Real.volume_Icc, integral_const_mul]
          norm_num
          have := mul_le_mul_of_nonneg_left hpred_le hL_out0
          dsimp [C_const, M_anc]; linarith
  classical
  let W_ext : ℂ → ℝ≥0∞ := fun z ↦ if z ∈ Ω then w z else W₀ z
  have hW_ext_meas : AEMeasurable W_ext diskArea := by
    let Ω₀ : Set ℂ := toMeasurable diskArea Ω
    have hΩ₀_meas : MeasurableSet Ω₀ := measurableSet_toMeasurable diskArea Ω
    have hΩ₀_ae : Ω₀ =ᵐ[diskArea] Ω :=
      (IsUnionOfTopHalves.nullMeasurableSet hΩ).toMeasurable_ae_eq
    let w₀ := hw_meas.mk w
    let W_aux : ℂ → ℝ≥0∞ := fun z ↦ if z ∈ Ω₀ then w₀ z else W₀ z
    have haux_meas : Measurable W_aux :=
      Measurable.ite hΩ₀_meas hw_meas.measurable_mk hW₀_meas
    have hmk_ae : ∀ᵐ z ∂diskArea, z ∈ Ω₀ → w z = w₀ z :=
      (ae_restrict_iff' hΩ₀_meas).mp ((Measure.restrict_congr_set hΩ₀_ae).symm ▸ hw_meas.ae_eq_mk)
    have haux_ae : W_aux =ᵐ[diskArea] W_ext := by
      filter_upwards [hΩ₀_ae, hmk_ae] with z hz_set hzw
      by_cases hzΩ₀ : z ∈ Ω₀
      · have hzΩ : z ∈ Ω := hz_set.mp hzΩ₀
        simp [W_aux, W_ext, hzΩ₀, hzΩ, hzw hzΩ₀]
      · have hzΩ : z ∉ Ω := by rwa [← hz_set]
        simp [W_aux, W_ext, hzΩ₀, hzΩ]
    exact haux_meas.aemeasurable.congr haux_ae
  have hsand : ∀ z : ℂ,
      ENNReal.ofReal (Real.exp (-M_anc)) * W₀ z ≤ W_ext z ∧
        W_ext z ≤ ENNReal.ofReal (Real.exp M_anc) * W₀ z := fun z ↦ by
    by_cases hzΩ : z ∈ Ω
    · simp only [W_ext, hzΩ, ↓reduceIte]
      obtain ⟨hw0, hwtop⟩ := (hasBddHypOscOnWith_iff.mp hwL).2.1 z
        ⟨hzΩ, IsUnionOfTopHalves.subset_ball hΩ hzΩ⟩
      obtain ⟨hW0, hWtop⟩ := geomAvgWeight_pos_and_lt_top W z
      exact ennreal_sand_of_abs_log_sub_le hw0 hwtop hW0 hWtop
        (abs_sub_comm (Real.log (W₀ z).toReal) _ ▸ hanc_cmp z hzΩ)
    · simp only [W_ext, hzΩ, ↓reduceIte]
      exact ⟨mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM_anc0))),
        le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hM_anc0))⟩
  obtain ⟨hW_ext_B1, hW_ext_osc⟩ := extension_of_sandwich hM_anc0 hW₀_B1 ⟨_, hW₀_osc⟩ hsand
  exact ⟨W_ext, hW_ext_meas, hW_ext_B1, hW_ext_osc, fun z hz ↦ by simp [W_ext, hz]⟩

/-- **Continuous $B_{1,\Omega}$ extension characterization**
(`\label{thm:continuous-b1-extension}`, `\label{ExtensionContB1}`): for any union `Ω` of
Carleson `1 / 2`-top halves and any `diskArea.restrict Ω`-a.e.-measurable weight `w` of bounded
hyperbolic oscillation on `Ω`, there exists `q > 1` with `w ^ q ∈ B_{1,\Omega}` if and only if
`w` agrees `diskArea.restrict Ω`-a.e. with a global `B_1(ball 0 1)` weight `W` of bounded
hyperbolic oscillation. -/
theorem isBekolleBonamiB1_extension_iff {Ω : Set ℂ} (hΩ : IsUnionOfTopHalves Ω)
    {w : ℂ → ℝ≥0∞} (hw_meas : AEMeasurable w (diskArea.restrict Ω))
    (hw_osc : HasBddHypOscOn Ω w) :
    (∃ q : ℝ, 1 < q ∧ IsBekolleBonamiB1 Ω (fun z ↦ w z ^ q)) ↔
      ∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧ IsBekolleBonamiB1 (ball (0 : ℂ) 1) W ∧
        HasBddHypOscOn (ball (0 : ℂ) 1) W ∧ W =ᵐ[diskArea.restrict Ω] w := by
  constructor
  · rintro ⟨q, hq, hw_B1⟩
    by_cases hΩ_ne : Ω.Nonempty
    · obtain ⟨W, hW_meas, hW_B1, hW_osc, hW_eq⟩ :=
        isBekolleBonamiB1_extension hΩ hΩ_ne hq hw_meas hw_osc hw_B1
      exact ⟨W, hW_meas, hW_B1, hW_osc,
        (ae_restrict_mem₀ (IsUnionOfTopHalves.nullMeasurableSet hΩ)).mono fun z hz ↦ hW_eq z hz⟩
    · have hΩ_mt : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩ_ne
      refine ⟨fun _ ↦ 1, aemeasurable_const,
        by simpa using isBekolleBonami_const_one (ball 0 1) le_rfl,
        hasBddHypOscOn_const_one (ball 0 1), ?_⟩
      subst hΩ_mt; simp [Filter.EventuallyEq, Filter.eventually_bot]
  · rintro ⟨W, hW_meas, hW_B1, hW_osc, hw_eq⟩
    obtain ⟨q, hq, hres⟩ := IsBekolleBonami.exists_rpow_restrict_of_ae_eq hW_meas
      (isBekolleBonami_one_iff.mpr hW_B1)
      (hW_osc.hasAEBddHypOscOn isOpen_ball.measurableSet) hw_eq
    exact ⟨q, hq, isBekolleBonami_one_iff.mp hres⟩

/-- **Dyadic $B_{1,\mathcal{D}(\alpha),\Omega}$ extension characterization**
(`\label{thm:dyadic-b1-extension}`, `\label{ExtensionDyadicB1}`): for any rotation `α : ℝ`, any
union `Ω` of dyadic `1 / 2`-top halves relative to $\mathcal{D}(\alpha)$, and any
`diskArea.restrict Ω`-a.e.-measurable weight `w` of dyadic bounded hyperbolic oscillation on `Ω`,
there exists `q > 1` with `w ^ q ∈ B_{1,\mathcal{D}(\alpha),\Omega}` if and only if `w` agrees
`diskArea.restrict Ω`-a.e. with a global `B_{1,\mathcal{D}(\alpha)}(ball 0 1)` weight `W` of
dyadic bounded hyperbolic oscillation. -/
theorem isDyadicBekolleBonamiB1_extension_iff {α : ℝ} {Ω : Set ℂ}
    (hΩ : IsUnionOfDyadicTopHalves α Ω) {w : ℂ → ℝ≥0∞}
    (hw_meas : AEMeasurable w (diskArea.restrict Ω))
    (hw_osc : HasDyadicBddHypOscOn α Ω w) :
    (∃ q : ℝ, 1 < q ∧ IsDyadicBekolleBonamiB1 α Ω (fun z ↦ w z ^ q)) ↔
      ∃ W : ℂ → ℝ≥0∞, AEMeasurable W diskArea ∧ IsDyadicBekolleBonamiB1 α (ball (0 : ℂ) 1) W ∧
        HasDyadicBddHypOscOn α (ball (0 : ℂ) 1) W ∧ W =ᵐ[diskArea.restrict Ω] w := by
  classical
  constructor
  · rintro ⟨q, hq, hw_B1⟩
    by_cases hΩ_ne : Ω.Nonempty
    · obtain ⟨L, hwL⟩ := hw_osc
      obtain ⟨hL0, hfin, hosc⟩ := hasDyadicBddHypOscOnWith_iff.mp hwL
      have hΩ_meas := hΩ.measurableSet
      have hΩ_sub := hΩ.subset_ball
      have hΩ_pos : 0 < diskArea Ω := by
        obtain ⟨z₀, hz₀⟩ := hΩ_ne
        exact (diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) (dyadicGen z₀)
          (dyadicIdx α z₀)).trans_le (measure_mono (hΩ.dyadicTopHalf_subset_of_mem hz₀))
      let w₀ := hw_meas.mk w
      have hae_w : w =ᵐ[diskArea.restrict Ω] w₀ := hw_meas.ae_eq_mk
      let N : Set ℂ := toMeasurable (diskArea.restrict Ω) {z ∈ Ω | w₀ z ≠ w z}
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
      have hN_zero : diskArea.restrict Ω N = 0 := by
        rw [measure_toMeasurable]
        have hsub : {z ∈ Ω | w₀ z ≠ w z} ⊆ {z | w z ≠ w₀ z} := fun _ hz ↦ hz.2.symm
        exact le_zero_iff.mp ((measure_mono hsub).trans (ae_iff.mp hae_w).le)
      let avgTile : ℕ → ℕ → ℝ≥0∞ := fun n k ↦
        (diskArea (dyadicTopHalf α (1 / 2) n k))⁻¹ *
          ∫⁻ u in dyadicTopHalf α (1 / 2) n k, w₀ u ∂diskArea
      let tileFn : ℂ → ℝ≥0∞ := fun z ↦
        ⨆ n : ℕ, ⨆ k : ℕ, if k < 2 ^ n then
          (dyadicTopHalf α (1 / 2) n k).indicator (fun _ ↦ avgTile n k) z else 0
      have htileFn_meas : Measurable tileFn :=
        Measurable.iSup fun n ↦ Measurable.iSup fun k ↦ by
          by_cases hk : k < 2 ^ n
          · simp only [hk, ↓reduceIte]
            exact measurable_const.indicator
              (dyadicTopHalf_def α (1 / 2) n k ▸ measurableSet_carlesonTopHalf)
          · simp only [hk, ↓reduceIte]; exact measurable_const
      have htileFn_eq : ∀ z ∈ ball (0 : ℂ) 1,
          tileFn z = avgTile (dyadicGen z) (dyadicIdx α z) := fun z hz ↦ by
        have hzp := mem_dyadicTopHalf_dyadicGen_dyadicIdx α hz
        have hk := dyadicIdx_lt_two_pow α z
        refine le_antisymm (iSup₂_le fun n k ↦ ?_) (le_iSup₂_of_le (dyadicGen z) (dyadicIdx α z) ?_)
        · split_ifs with hnk
          · by_cases hmem : z ∈ dyadicTopHalf α (1 / 2) n k
            · obtain ⟨rfl, rfl⟩ := eq_dyadicGen_and_dyadicIdx_of_mem_dyadicTopHalf hnk hmem
              rw [Set.indicator_of_mem (by simpa using hmem)]
            · rw [Set.indicator_of_notMem (by simpa using hmem)]; exact zero_le
          · exact zero_le
        · simp only [hk, ↓reduceIte, Set.indicator_of_mem hzp, le_rfl]
      let w' : ℂ → ℝ≥0∞ := fun z ↦ if z ∈ Ω then (if z ∈ N then tileFn z else w₀ z) else 1
      have hw'_meas : Measurable w' :=
        Measurable.ite hΩ_meas (Measurable.ite hN_meas htileFn_meas hw_meas.measurable_mk)
          measurable_const
      have hw'_ae : w =ᵐ[diskArea.restrict Ω] w' := by
        have hN_ae : ∀ᵐ z ∂diskArea.restrict Ω, z ∉ N := ae_iff.mpr (by simpa using hN_zero)
        filter_upwards [ae_restrict_mem hΩ_meas, hae_w, hN_ae] with z hzΩ hzw hzN
        simp [w', hzΩ, hzN, hzw]
      have htile_cmp : ∀ z ∈ Ω,
          ENNReal.ofReal (Real.exp (-L)) * w z ≤ avgTile (dyadicGen z) (dyadicIdx α z) ∧
            avgTile (dyadicGen z) (dyadicIdx α z) ≤ ENNReal.ofReal (Real.exp L) * w z := by
        intro z hzΩ
        have hzb := hΩ_sub hzΩ
        let T := dyadicTopHalf α (1 / 2) (dyadicGen z) (dyadicIdx α z)
        have hT_sub := hΩ.dyadicTopHalf_subset_of_mem hzΩ
        have hT_meas : MeasurableSet T := by
          dsimp [T]; rw [dyadicTopHalf_def]; exact measurableSet_carlesonTopHalf
        have hT_pos : 0 < diskArea T :=
          diskArea_dyadicTopHalf_pos (by norm_num) (by norm_num) _ _
        have hcongr : ∫⁻ u in T, w₀ u ∂diskArea = ∫⁻ u in T, w u ∂diskArea :=
          lintegral_congr_ae (ae_mono (Measure.restrict_mono hT_sub le_rfl) hae_w.symm)
        obtain ⟨hwz0, hwztop⟩ := hfin z ⟨hzΩ, hzb⟩
        have hsand : ∀ u ∈ T, ENNReal.ofReal (Real.exp (-L)) * w z ≤ w u ∧
            w u ≤ ENNReal.ofReal (Real.exp L) * w z := fun u hu ↦ by
          have huΩ := hT_sub hu
          have hub := hΩ_sub huΩ
          have hd0 := dyadicHyperbolicDist_eq_zero_of_mem_tile (dyadicIdx_lt_two_pow α z) hu
            (mem_dyadicTopHalf_dyadicGen_dyadicIdx α hzb)
          have hlog := hosc u ⟨huΩ, hub⟩ z ⟨hzΩ, hzb⟩
          rw [hd0, add_zero, mul_one] at hlog
          obtain ⟨hwu0, hwutop⟩ := hfin u ⟨huΩ, hub⟩
          exact ennreal_sand_of_abs_log_sub_le hwu0 hwutop hwz0 hwztop hlog
        dsimp [avgTile]; rw [hcongr]
        exact ⟨le_avg_of_le hT_meas.nullMeasurableSet hT_pos (measure_ne_top _ _)
            fun u hu ↦ (hsand u hu).1,
          avg_le_of_mul_le hT_meas.nullMeasurableSet hT_pos (measure_ne_top _ _)
            fun u hu ↦ (hsand u hu).2⟩
      have hw'_cmp : ∀ z ∈ Ω, ENNReal.ofReal (Real.exp (-L)) * w z ≤ w' z ∧
          w' z ≤ ENNReal.ofReal (Real.exp L) * w z := fun z hzΩ ↦ by
        by_cases hzN : z ∈ N
        · simp only [w', hzΩ, hzN, ↓reduceIte, htileFn_eq z (hΩ_sub hzΩ)]
          exact htile_cmp z hzΩ
        · have hw0_eq : w₀ z = w z := by
            by_contra hne
            exact hzN (subset_toMeasurable (diskArea.restrict Ω) _ ⟨hzΩ, hne⟩)
          simp only [w', hzΩ, hzN, ↓reduceIte, hw0_eq]
          exact ⟨mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.mpr
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL0))),
            le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.mpr (Real.one_le_exp hL0))⟩
      have hw'_osc : HasDyadicBddHypOscOnWith α Ω (3 * L) w' := by
        refine ⟨by linarith, fun z ⟨hzΩ, hzb⟩ ↦ ?_, fun z ⟨hzΩ, hzb⟩ ζ ⟨hζΩ, hζb⟩ ↦ ?_⟩
        · obtain ⟨h0, htop⟩ := hfin z ⟨hzΩ, hzb⟩
          exact ⟨(ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0.ne').trans_le
              (hw'_cmp z hzΩ).1,
            (hw'_cmp z hzΩ).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)⟩
        · have hdiff : ∀ u ∈ Ω ∩ ball (0 : ℂ) 1,
              |Real.log (w' u).toReal - Real.log (w u).toReal| ≤ L := fun u ⟨huΩ, hub⟩ ↦ by
            obtain ⟨h0, htop⟩ := hfin u ⟨huΩ, hub⟩
            have h0' : 0 < w' u :=
              (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' h0.ne').trans_le
                (hw'_cmp u huΩ).1
            have htop' : w' u < ∞ :=
              (hw'_cmp u huΩ).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htop)
            exact abs_log_sub_le_of_sand h0' htop' h0 htop (hw'_cmp u huΩ).1 (hw'_cmp u huΩ).2
          have htri1 := abs_sub_le (Real.log (w' z).toReal) (Real.log (w z).toReal)
            (Real.log (w' ζ).toReal)
          have htri2 := abs_sub_le (Real.log (w z).toReal) (Real.log (w ζ).toReal)
            (Real.log (w' ζ).toReal)
          have h1 := hdiff z ⟨hzΩ, hzb⟩
          have h2 := hdiff ζ ⟨hζΩ, hζb⟩
          rw [abs_sub_comm (Real.log (w' ζ).toReal)] at h2
          have h3 := hosc z ⟨hzΩ, hzb⟩ ζ ⟨hζΩ, hζb⟩
          have hLnn : 0 ≤ L * dyadicHyperbolicDist α z ζ :=
            mul_nonneg hL0 (dyadicHyperbolicDist_nonneg α z ζ)
          linarith
      have hw'_B1 : IsDyadicBekolleBonamiB1 α Ω (fun z ↦ w' z ^ q) :=
        hw_B1.restrict_subset_of_ae_eq Subset.rfl (hw'_ae.fun_comp (fun x ↦ x ^ q))
      obtain ⟨_, _, C₀, hC₀⟩ := isDyadicBekolleBonamiB1_iff.mp hw'_B1
      have hC_le : dyadicBekolleBonamiB1Char α Ω (fun z ↦ w' z ^ q) ≤
          ENNReal.ofReal (max 1 (C₀ : ℝ)) := by
        have hC₀_le : (C₀ : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 (C₀ : ℝ)) := by
          rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
        rw [dyadicBekolleBonamiB1Char_def]
        exact sInf_le (hC₀.mono fun z hz ↦ hz.trans (mul_le_mul' hC₀_le le_rfl))
      have hext := dyadicB1Ext_extension hΩ hΩ_pos hq hw'_meas hw'_osc hw'_B1 hC_le
      have hW_meas : Measurable (dyadicB1Ext α Ω w' q) :=
        (measurable_dyadicB1Ext_prod (Ω := fun _ ↦ Ω) (w := fun _ ↦ w')
          (hΩ_meas.preimage measurable_snd) (hw'_meas.comp measurable_snd) q).comp
          (measurable_const.prodMk measurable_id)
      refine ⟨dyadicB1Ext α Ω w' q, hW_meas.aemeasurable, hext.2.1, ⟨_, hext.2.2.2.1⟩, ?_⟩
      exact EventuallyEq.trans ((ae_restrict_mem hΩ_meas).mono fun z hzΩ ↦ hext.1 z hzΩ)
        hw'_ae.symm
    · have hΩ_mt : Ω = ∅ := Set.not_nonempty_iff_eq_empty.mp hΩ_ne
      refine ⟨fun _ ↦ 1, aemeasurable_const,
        isDyadicBekolleBonami_one_iff.mp (isDyadicBekolleBonami_const_one α (ball 0 1) le_rfl),
        (hasBddHypOscOn_const_one (ball 0 1)).hasDyadicBddHypOscOn α, ?_⟩
      subst hΩ_mt; simp [Filter.EventuallyEq, Filter.eventually_bot]
  · rintro ⟨W, hW_meas, hW_B1, hW_osc, hw_eq⟩
    have hW_ae_osc : HasAEDyadicBddHypOscOn α (ball (0 : ℂ) 1) W := by
      obtain ⟨L, hL0, hfin, hosc⟩ := hW_osc
      have hball : ∀ᵐ z ∂diskArea.restrict (ball (0 : ℂ) 1), z ∈ ball (0 : ℂ) 1 :=
        ae_restrict_mem isOpen_ball.measurableSet
      refine ⟨L, hL0, hball.mono fun z hz ↦ hfin z ⟨hz, hz⟩,
        hball.mono fun z hz ↦ hball.mono fun ζ hζ ↦ hosc z ⟨hz, hz⟩ ζ ⟨hζ, hζ⟩⟩
    obtain ⟨q, hq, hWq⟩ := (isDyadicBekolleBonami_one_iff.mpr hW_B1).self_improve_exponent
      hW_meas hW_ae_osc
    exact ⟨q, hq, (isDyadicBekolleBonami_one_iff.mp hWq).restrict_subset_of_ae_eq
      hΩ.subset_ball (hw_eq.fun_comp (fun x ↦ x ^ q))⟩

end PaperLib.Analysis.Complex.BekolleBonami
