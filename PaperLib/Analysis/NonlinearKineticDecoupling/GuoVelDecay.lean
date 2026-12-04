/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoOpTame

/-!
# Truncated Velocity-Weight Propagation, Moments, and Torus-Sobolev Envelopes

1. Truncated quadratic velocity weight `velTruncWeight K v = (min (1 + ‖v‖) K) ^ 2` (`K ≥ 1`)
   and elastic-collision splitting inequalities.
2. `ν⁻¹ L²` absorption and uniform-in-`K` bounds for `velTruncWeight K` composed with
   `guoKSplit`, `guoLinearK`, and `guoGammaWith d γ b (thetaR γ R)`.
3. Uniform-in-`K` energy propagation and monotone convergence yielding `vel_moment` and
   torus-Sobolev + FTC dominating envelopes (`deriv_and_dom`) for smooth `H^∞` PDE solutions.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section VelTruncWeight

variable {d : ℕ}

/-- Truncated quadratic velocity weight `w_K(v) = (min (1 + ‖v‖) K) ^ 2`. -/
noncomputable def velTruncWeight (K : ℝ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (min (1 + ‖v‖) K) ^ 2

lemma velTruncWeight_nonneg (K : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ velTruncWeight K v :=
  sq_nonneg _

lemma one_le_velTruncWeight {K : ℝ} (hK : 1 ≤ K) (v : EuclideanSpace ℝ (Fin d)) :
    1 ≤ velTruncWeight K v := by
  have h1 : 1 ≤ min (1 + ‖v‖) K := le_min (by linarith [norm_nonneg v]) hK
  have hsq : (1 : ℝ) ^ 2 ≤ (min (1 + ‖v‖) K) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  simpa [velTruncWeight] using hsq

lemma velTruncWeight_le_sq {K : ℝ} (hK : 0 ≤ K) (v : EuclideanSpace ℝ (Fin d)) :
    velTruncWeight K v ≤ K ^ 2 := by
  have hmin : min (1 + ‖v‖) K ≤ K := min_le_right _ _
  have hnn : 0 ≤ min (1 + ‖v‖) K := le_min (by linarith [norm_nonneg v]) hK
  exact pow_le_pow_left₀ hnn hmin 2

lemma velTruncWeight_le_one_add_norm_sq {K : ℝ} (hK : 0 ≤ K)
    (v : EuclideanSpace ℝ (Fin d)) :
    velTruncWeight K v ≤ (1 + ‖v‖) ^ 2 := by
  have hmin : min (1 + ‖v‖) K ≤ 1 + ‖v‖ := min_le_left _ _
  have hnn : 0 ≤ min (1 + ‖v‖) K := le_min (by linarith [norm_nonneg v]) hK
  exact pow_le_pow_left₀ hnn hmin 2

lemma velTruncWeight_mono {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK : K₁ ≤ K₂)
    (v : EuclideanSpace ℝ (Fin d)) :
    velTruncWeight K₁ v ≤ velTruncWeight K₂ v := by
  have hmin : min (1 + ‖v‖) K₁ ≤ min (1 + ‖v‖) K₂ := min_le_min le_rfl hK
  have hnn : 0 ≤ min (1 + ‖v‖) K₁ := le_min (by linarith [norm_nonneg v]) hK₁
  exact pow_le_pow_left₀ hnn hmin 2

lemma continuous_velTruncWeight (K : ℝ) :
    Continuous (velTruncWeight (d := d) K) :=
  ((continuous_const.add continuous_norm).min continuous_const).pow 2

lemma measurable_velTruncWeight (K : ℝ) :
    Measurable (velTruncWeight (d := d) K) :=
  (continuous_velTruncWeight K).measurable

lemma tendsto_velTruncWeight (v : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ velTruncWeight (n : ℝ) v) atTop (𝓝 ((1 + ‖v‖) ^ 2)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 + ‖v‖)
  refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
  have hle : 1 + ‖v‖ ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
  simp only [velTruncWeight, min_eq_left hle]

private lemma one_add_norm_sq_le (v : EuclideanSpace ℝ (Fin d)) :
    1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
  nlinarith [norm_nonneg v]

private lemma min_add_le_min_add_right {a b c K : ℝ} (hb : 0 ≤ b) (_hK : 0 ≤ K)
    (hc : c ≤ a + b) :
    min c K ≤ min a K + b := by
  by_cases ha : K ≤ a
  · calc min c K ≤ K := min_le_right _ _
      _ = min a K := (min_eq_right ha).symm
      _ ≤ min a K + b := le_add_of_nonneg_right hb
  · have ha' : a ≤ K := (not_le.mp ha).le
    rw [min_eq_left ha']
    exact (min_le_left c K).trans hc

private lemma min_add_le_min_add_min {a b c K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (hc : c ≤ a + b) :
    min c K ≤ min a K + min b K := by
  by_cases haK : K ≤ a
  · have hminb : 0 ≤ min b K := le_min hb hK
    calc min c K ≤ K := min_le_right _ _
      _ = min a K := (min_eq_right haK).symm
      _ ≤ min a K + min b K := le_add_of_nonneg_right hminb
  · by_cases hbK : K ≤ b
    · have hmina : 0 ≤ min a K := le_min ha hK
      calc min c K ≤ K := min_le_right _ _
        _ = min b K := (min_eq_right hbK).symm
        _ ≤ min a K + min b K := le_add_of_nonneg_left hmina
    · rw [min_eq_left (not_le.mp haK).le, min_eq_left (not_le.mp hbK).le]
      exact (min_le_left c K).trans hc

lemma velTruncWeight_le_elasticPostVel_norm {K : ℝ} (hK : 0 ≤ K)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hu : ‖uω‖ = 1) :
    velTruncWeight K v ≤
      2 * velTruncWeight K (elasticPostVel v vStar uω) +
        2 * ‖elasticPostVelStar v vStar uω‖ ^ 2 := by
  have hsq : ‖v‖ ^ 2 + ‖vStar‖ ^ 2 =
      ‖elasticPostVel v vStar uω‖ ^ 2 + ‖elasticPostVelStar v vStar uω‖ ^ 2 :=
    (norm_sq_elasticPostVel_add_norm_sq v vStar hu).symm
  have hnorm_sq : ‖v‖ ^ 2 ≤
      (‖elasticPostVel v vStar uω‖ + ‖elasticPostVelStar v vStar uω‖) ^ 2 := by
    nlinarith [sq_nonneg ‖vStar‖, norm_nonneg (elasticPostVel v vStar uω),
      norm_nonneg (elasticPostVelStar v vStar uω)]
  have hnorm :
      ‖v‖ ≤ ‖elasticPostVel v vStar uω‖ + ‖elasticPostVelStar v vStar uω‖ :=
    le_of_sq_le_sq hnorm_sq (by positivity)
  have hmin : min (1 + ‖v‖) K ≤
      min (1 + ‖elasticPostVel v vStar uω‖) K + ‖elasticPostVelStar v vStar uω‖ :=
    min_add_le_min_add_right (norm_nonneg _) hK (by linarith)
  have hmin_nn : 0 ≤ min (1 + ‖v‖) K := le_min (by linarith [norm_nonneg v]) hK
  have hpow : (min (1 + ‖v‖) K) ^ 2 ≤
      (min (1 + ‖elasticPostVel v vStar uω‖) K + ‖elasticPostVelStar v vStar uω‖) ^ 2 :=
    pow_le_pow_left₀ hmin_nn hmin 2
  have h2 : (min (1 + ‖elasticPostVel v vStar uω‖) K +
      ‖elasticPostVelStar v vStar uω‖) ^ 2 ≤
      2 * velTruncWeight K (elasticPostVel v vStar uω) +
        2 * ‖elasticPostVelStar v vStar uω‖ ^ 2 := by
    dsimp only [velTruncWeight]
    nlinarith [sq_nonneg (min (1 + ‖elasticPostVel v vStar uω‖) K -
      ‖elasticPostVelStar v vStar uω‖)]
  exact hpow.trans h2

lemma velTruncWeight_le_elasticPostVelStar_norm {K : ℝ} (hK : 0 ≤ K)
    (v vStar uω : EuclideanSpace ℝ (Fin d)) (hu : ‖uω‖ = 1) :
    velTruncWeight K v ≤
      2 * velTruncWeight K (elasticPostVelStar v vStar uω) +
        2 * ‖elasticPostVel v vStar uω‖ ^ 2 := by
  have hsq : ‖v‖ ^ 2 + ‖vStar‖ ^ 2 =
      ‖elasticPostVel v vStar uω‖ ^ 2 + ‖elasticPostVelStar v vStar uω‖ ^ 2 :=
    (norm_sq_elasticPostVel_add_norm_sq v vStar hu).symm
  have hnorm_sq : ‖v‖ ^ 2 ≤
      (‖elasticPostVelStar v vStar uω‖ + ‖elasticPostVel v vStar uω‖) ^ 2 := by
    nlinarith [sq_nonneg ‖vStar‖, norm_nonneg (elasticPostVel v vStar uω),
      norm_nonneg (elasticPostVelStar v vStar uω)]
  have hnorm :
      ‖v‖ ≤ ‖elasticPostVelStar v vStar uω‖ + ‖elasticPostVel v vStar uω‖ :=
    le_of_sq_le_sq hnorm_sq (by positivity)
  have hmin : min (1 + ‖v‖) K ≤
      min (1 + ‖elasticPostVelStar v vStar uω‖) K + ‖elasticPostVel v vStar uω‖ :=
    min_add_le_min_add_right (norm_nonneg _) hK (by linarith)
  have hmin_nn : 0 ≤ min (1 + ‖v‖) K := le_min (by linarith [norm_nonneg v]) hK
  have hpow : (min (1 + ‖v‖) K) ^ 2 ≤
      (min (1 + ‖elasticPostVelStar v vStar uω‖) K + ‖elasticPostVel v vStar uω‖) ^ 2 :=
    pow_le_pow_left₀ hmin_nn hmin 2
  have h2 : (min (1 + ‖elasticPostVelStar v vStar uω‖) K +
      ‖elasticPostVel v vStar uω‖) ^ 2 ≤
      2 * velTruncWeight K (elasticPostVelStar v vStar uω) +
        2 * ‖elasticPostVel v vStar uω‖ ^ 2 := by
    dsimp only [velTruncWeight]
    nlinarith [sq_nonneg (min (1 + ‖elasticPostVelStar v vStar uω‖) K -
      ‖elasticPostVel v vStar uω‖)]
  exact hpow.trans h2

lemma velTruncWeight_le_gainShifts {K : ℝ} (hK : 0 ≤ K)
    (v w uω : EuclideanSpace ℝ (Fin d)) (hu : ‖uω‖ = 1) :
    velTruncWeight K v ≤
      2 * velTruncWeight K (v - gainShiftA d w uω) +
        2 * velTruncWeight K (v - gainShiftB d w uω) := by
  have he1 : v - gainShiftA d w uω = elasticPostVel v (v - w) uω := by
    simp [gainShiftA_def, elasticPostVel_apply, sub_sub_cancel]
  have he2 : v - gainShiftB d w uω = elasticPostVelStar v (v - w) uω := by
    simp [gainShiftB_def, elasticPostVelStar_apply, sub_sub_cancel]
    abel
  rw [he1, he2]
  have hsq : ‖v‖ ^ 2 + ‖v - w‖ ^ 2 =
      ‖elasticPostVel v (v - w) uω‖ ^ 2 + ‖elasticPostVelStar v (v - w) uω‖ ^ 2 :=
    (norm_sq_elasticPostVel_add_norm_sq v (v - w) hu).symm
  have hnorm_sq : ‖v‖ ^ 2 ≤
      (‖elasticPostVel v (v - w) uω‖ + ‖elasticPostVelStar v (v - w) uω‖) ^ 2 := by
    nlinarith [sq_nonneg ‖v - w‖, norm_nonneg (elasticPostVel v (v - w) uω),
      norm_nonneg (elasticPostVelStar v (v - w) uω)]
  have hnorm :
      ‖v‖ ≤ ‖elasticPostVel v (v - w) uω‖ + ‖elasticPostVelStar v (v - w) uω‖ :=
    le_of_sq_le_sq hnorm_sq (by positivity)
  have hmin : min (1 + ‖v‖) K ≤
      min (1 + ‖elasticPostVel v (v - w) uω‖) K +
        min (1 + ‖elasticPostVelStar v (v - w) uω‖) K :=
    min_add_le_min_add_min (by linarith [norm_nonneg (elasticPostVel v (v - w) uω)])
      (by linarith [norm_nonneg (elasticPostVelStar v (v - w) uω)]) hK (by linarith)
  have hmin_nn : 0 ≤ min (1 + ‖v‖) K := le_min (by linarith [norm_nonneg v]) hK
  have hpow : (min (1 + ‖v‖) K) ^ 2 ≤
      (min (1 + ‖elasticPostVel v (v - w) uω‖) K +
        min (1 + ‖elasticPostVelStar v (v - w) uω‖) K) ^ 2 :=
    pow_le_pow_left₀ hmin_nn hmin 2
  have h2 : (min (1 + ‖elasticPostVel v (v - w) uω‖) K +
      min (1 + ‖elasticPostVelStar v (v - w) uω‖) K) ^ 2 ≤
      2 * velTruncWeight K (elasticPostVel v (v - w) uω) +
        2 * velTruncWeight K (elasticPostVelStar v (v - w) uω) := by
    dsimp only [velTruncWeight]
    nlinarith [sq_nonneg (min (1 + ‖elasticPostVel v (v - w) uω‖) K -
      min (1 + ‖elasticPostVelStar v (v - w) uω‖) K)]
  exact hpow.trans h2

end VelTruncWeight

section WeightedGuoKSplit

variable {d : ℕ}

private lemma sqrt_standardMaxwellian_inv_sqrt2_smul (w : EuclideanSpace ℝ (Fin d)) :
    Real.sqrt (standardMaxwellian d ((1 / Real.sqrt 2 : ℝ) • w)) =
      (2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d w := by
  rw [sqrt_standardMaxwellian_eq, qM_eq]
  have hnorm : -‖(1 / Real.sqrt 2 : ℝ) • w‖ ^ 2 / 4 = -‖w‖ ^ 2 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  rw [hnorm]
  have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) =
      (2 * Real.pi) ^ (-(d : ℝ) / 4) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; ring
  calc (2 * Real.pi) ^ (-(d : ℝ) / 4) * Real.exp (-‖w‖ ^ 2 / 8)
      = ((2 * Real.pi) ^ (-(d : ℝ) / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)) *
          Real.exp (-‖w‖ ^ 2 / 8) := by rw [hpi]
    _ = (2 * Real.pi) ^ (-(d : ℝ) / 8) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖w‖ ^ 2 / 8)) := by ring

private lemma elasticPostVel_smul (c : ℝ) (v vStar uω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVel (c • v) (c • vStar) uω = c • elasticPostVel v vStar uω := by
  simp only [elasticPostVel_apply, ← smul_sub, real_inner_smul_left]
  module

private lemma elasticPostVelStar_smul (c : ℝ) (v vStar uω : EuclideanSpace ℝ (Fin d)) :
    elasticPostVelStar (c • v) (c • vStar) uω = c • elasticPostVelStar v vStar uω := by
  simp only [elasticPostVelStar_apply, ← smul_sub, real_inner_smul_left]
  module

lemma guoK2GainSplit_qM_eq {γ : ℝ} (_hγ₀ : 0 ≤ γ) (φ : ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoK2GainSplit d γ φ (qM d) (qM d) H v =
      (1 / Real.sqrt 2 : ℝ) ^ (-γ - (d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 4) *
        guoLinearK2GainProf d γ φ (fun u ↦ H (Real.sqrt 2 • u))
          ((1 / Real.sqrt 2 : ℝ) • v) := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsq2_c : Real.sqrt 2 * c = 1 := by
    dsimp [c]; rw [one_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun uStar ↦
    ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖c • v - uStar‖ ^ γ * φ (inner ℝ (c • v - uStar) uω / ‖c • v - uStar‖) *
        Real.sqrt (standardMaxwellian d uStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVelStar (c • v) uStar uω)) *
        H (Real.sqrt 2 • elasticPostVel (c • v) uStar uω) ∂sphereSurfaceMeasure d
  have hF_comp : ∀ vStar : EuclideanSpace ℝ (Fin d),
      F (c • vStar) = c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4) *
        ∫ uω : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            qM d vStar * qM d (elasticPostVelStar v vStar uω) *
            H (elasticPostVel v vStar uω) ∂sphereSurfaceMeasure d := fun vStar ↦ by
    dsimp only [F]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun uω ↦ ?_)
    dsimp only
    have hsub : c • v - c • vStar = c • (v - vStar) := (smul_sub c v vStar).symm
    have hnr : ‖c • (v - vStar)‖ ^ γ = c ^ γ * ‖v - vStar‖ ^ γ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, Real.mul_rpow hc_pos.le (norm_nonneg _)]
    have hin : inner ℝ (c • (v - vStar)) uω / ‖c • (v - vStar)‖ =
        inner ℝ (v - vStar) uω / ‖v - vStar‖ := by
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc_pos.le]
      by_cases hn : ‖v - vStar‖ = 0
      · simp [hn]
      · field_simp [hc_ne, hn]
    have hsm1 := sqrt_standardMaxwellian_inv_sqrt2_smul vStar
    have hsm2 : Real.sqrt (standardMaxwellian d (elasticPostVelStar (c • v) (c • vStar) uω)) =
        (2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d (elasticPostVelStar v vStar uω) := by
      rw [elasticPostVelStar_smul, sqrt_standardMaxwellian_inv_sqrt2_smul]
    have hH : Real.sqrt 2 • elasticPostVel (c • v) (c • vStar) uω =
        elasticPostVel v vStar uω := by
      rw [elasticPostVel_smul, smul_smul, hsq2_c, one_smul]
    rw [hsub, hnr, hin, hsm1, hsm2, hH]
    have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) =
        (2 * Real.pi) ^ (-(d : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc c ^ γ * ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d vStar) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d (elasticPostVelStar v vStar uω)) *
          H (elasticPostVel v vStar uω)
        = c ^ γ * ((2 * Real.pi) ^ (-(d : ℝ) / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)) *
            (‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
              qM d vStar * qM d (elasticPostVelStar v vStar uω) *
              H (elasticPostVel v vStar uω)) := by ring
      _ = c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4) *
            (‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
              qM d vStar * qM d (elasticPostVelStar v vStar uω) *
              H (elasticPostVel v vStar uω)) := by rw [hpi]
  have hsc : (∫ vStar : EuclideanSpace ℝ (Fin d), F (c • vStar)) =
      (c ^ (d : ℕ))⁻¹ * ∫ uStar : EuclideanSpace ℝ (Fin d), F uStar := by
    rw [Measure.integral_comp_smul_of_nonneg volume F c (hR := hc_pos.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hL : (∫ vStar : EuclideanSpace ℝ (Fin d), F (c • vStar)) =
      c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4) *
        guoK2GainSplit d γ φ (qM d) (qM d) H v := by
    simp_rw [hF_comp]
    rw [integral_const_mul, guoK2GainSplit_def]
  have hR : (∫ uStar : EuclideanSpace ℝ (Fin d), F uStar) =
      guoLinearK2GainProf d γ φ (fun u ↦ H (Real.sqrt 2 • u)) (c • v) := by
    simp_rw [guoLinearK2GainProf_def]; rfl
  rw [hL, hR] at hsc
  have hcg_ne : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc_pos γ).ne'
  have hpi_ne : (2 * Real.pi) ^ (-(d : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hcd_ne : (c ^ (d : ℕ)) ≠ 0 := pow_ne_zero d hc_ne
  have hc_pow : c ^ (-γ - (d : ℝ)) = (c ^ γ)⁻¹ * (c ^ (d : ℕ))⁻¹ := by
    rw [show (-γ - (d : ℝ)) = -γ + -(d : ℝ) by ring,
      Real.rpow_add hc_pos, Real.rpow_neg hc_pos.le,
      Real.rpow_neg hc_pos.le, Real.rpow_natCast]
  have hpi_pow : (2 * Real.pi) ^ ((d : ℝ) / 4) = ((2 * Real.pi) ^ (-(d : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  rw [hc_pow, hpi_pow]
  have heq : guoK2GainSplit d γ φ (qM d) (qM d) H v =
      (c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4))⁻¹ *
        ((c ^ (d : ℕ))⁻¹ *
          guoLinearK2GainProf d γ φ (fun u ↦ H (Real.sqrt 2 • u)) (c • v)) := by
    have hmul := congrArg (fun x ↦ (c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4))⁻¹ * x) hsc
    simpa [mul_assoc, hcg_ne, hpi_ne] using hmul
  rw [heq]
  ring

lemma guoK2StarSplit_qM_eq {γ : ℝ} (_hγ₀ : 0 ≤ γ) (φ : ℝ → ℝ)
    (H : EuclideanSpace ℝ (Fin d) → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoK2StarSplit d γ φ (qM d) (qM d) H v =
      (1 / Real.sqrt 2 : ℝ) ^ (-γ - (d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 4) *
        guoLinearK2StarProf d γ φ (fun u ↦ H (Real.sqrt 2 • u))
          ((1 / Real.sqrt 2 : ℝ) • v) := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hsq2_c : Real.sqrt 2 * c = 1 := by
    dsimp [c]; rw [one_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne']
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun uStar ↦
    ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖c • v - uStar‖ ^ γ * φ (inner ℝ (c • v - uStar) uω / ‖c • v - uStar‖) *
        Real.sqrt (standardMaxwellian d uStar) *
        Real.sqrt (standardMaxwellian d (elasticPostVel (c • v) uStar uω)) *
        H (Real.sqrt 2 • elasticPostVelStar (c • v) uStar uω) ∂sphereSurfaceMeasure d
  have hF_comp : ∀ vStar : EuclideanSpace ℝ (Fin d),
      F (c • vStar) = c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4) *
        ∫ uω : EuclideanSpace ℝ (Fin d),
          ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
            qM d vStar * qM d (elasticPostVel v vStar uω) *
            H (elasticPostVelStar v vStar uω) ∂sphereSurfaceMeasure d := fun vStar ↦ by
    dsimp only [F]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun uω ↦ ?_)
    dsimp only
    have hsub : c • v - c • vStar = c • (v - vStar) := (smul_sub c v vStar).symm
    have hnr : ‖c • (v - vStar)‖ ^ γ = c ^ γ * ‖v - vStar‖ ^ γ := by
      rw [norm_smul, Real.norm_of_nonneg hc_pos.le, Real.mul_rpow hc_pos.le (norm_nonneg _)]
    have hin : inner ℝ (c • (v - vStar)) uω / ‖c • (v - vStar)‖ =
        inner ℝ (v - vStar) uω / ‖v - vStar‖ := by
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc_pos.le]
      by_cases hn : ‖v - vStar‖ = 0
      · simp [hn]
      · field_simp [hc_ne, hn]
    have hsm1 := sqrt_standardMaxwellian_inv_sqrt2_smul vStar
    have hsm2 : Real.sqrt (standardMaxwellian d (elasticPostVel (c • v) (c • vStar) uω)) =
        (2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d (elasticPostVel v vStar uω) := by
      rw [elasticPostVel_smul, sqrt_standardMaxwellian_inv_sqrt2_smul]
    have hH : Real.sqrt 2 • elasticPostVelStar (c • v) (c • vStar) uω =
        elasticPostVelStar v vStar uω := by
      rw [elasticPostVelStar_smul, smul_smul, hsq2_c, one_smul]
    rw [hsub, hnr, hin, hsm1, hsm2, hH]
    have hpi : (2 * Real.pi) ^ (-(d : ℝ) / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) =
        (2 * Real.pi) ^ (-(d : ℝ) / 4) := by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring
    calc c ^ γ * ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d vStar) *
          ((2 * Real.pi) ^ (-(d : ℝ) / 8) * qM d (elasticPostVel v vStar uω)) *
          H (elasticPostVelStar v vStar uω)
        = c ^ γ * ((2 * Real.pi) ^ (-(d : ℝ) / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)) *
            (‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
              qM d vStar * qM d (elasticPostVel v vStar uω) *
              H (elasticPostVelStar v vStar uω)) := by ring
      _ = c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4) *
            (‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
              qM d vStar * qM d (elasticPostVel v vStar uω) *
              H (elasticPostVelStar v vStar uω)) := by rw [hpi]
  have hsc : (∫ vStar : EuclideanSpace ℝ (Fin d), F (c • vStar)) =
      (c ^ (d : ℕ))⁻¹ * ∫ uStar : EuclideanSpace ℝ (Fin d), F uStar := by
    rw [Measure.integral_comp_smul_of_nonneg volume F c (hR := hc_pos.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
  have hL : (∫ vStar : EuclideanSpace ℝ (Fin d), F (c • vStar)) =
      c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4) *
        guoK2StarSplit d γ φ (qM d) (qM d) H v := by
    simp_rw [hF_comp]
    rw [integral_const_mul, guoK2StarSplit_def]
  have hR : (∫ uStar : EuclideanSpace ℝ (Fin d), F uStar) =
      guoLinearK2StarProf d γ φ (fun u ↦ H (Real.sqrt 2 • u)) (c • v) := by
    simp_rw [guoLinearK2StarProf_def]; rfl
  rw [hL, hR] at hsc
  have hcg_ne : c ^ γ ≠ 0 := (Real.rpow_pos_of_pos hc_pos γ).ne'
  have hpi_ne : (2 * Real.pi) ^ (-(d : ℝ) / 4) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hcd_ne : (c ^ (d : ℕ)) ≠ 0 := pow_ne_zero d hc_ne
  have hc_pow : c ^ (-γ - (d : ℝ)) = (c ^ γ)⁻¹ * (c ^ (d : ℕ))⁻¹ := by
    rw [show (-γ - (d : ℝ)) = -γ + -(d : ℝ) by ring,
      Real.rpow_add hc_pos, Real.rpow_neg hc_pos.le,
      Real.rpow_neg hc_pos.le, Real.rpow_natCast]
  have hpi_pow : (2 * Real.pi) ^ ((d : ℝ) / 4) = ((2 * Real.pi) ^ (-(d : ℝ) / 4))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]; congr 1; ring
  rw [hc_pow, hpi_pow]
  have heq : guoK2StarSplit d γ φ (qM d) (qM d) H v =
      (c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4))⁻¹ *
        ((c ^ (d : ℕ))⁻¹ *
          guoLinearK2StarProf d γ φ (fun u ↦ H (Real.sqrt 2 • u)) (c • v)) := by
    have hmul := congrArg (fun x ↦ (c ^ γ * (2 * Real.pi) ^ (-(d : ℝ) / 4))⁻¹ * x) hsc
    simpa [mul_assoc, hcg_ne, hpi_ne] using hmul
  rw [heq]
  ring

lemma guoNu_pos {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (v : EuclideanSpace ℝ (Fin d)) :
    0 < guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  exact lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1

private lemma nu_inv_sqrt2_smul_le (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_nu : ℝ, 0 < C_nu ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v ≤
        C_nu * guoCollisionFreq d γ b ((1 / Real.sqrt 2 : ℝ) • v) ∧
      guoCollisionFreq d γ b ((1 / Real.sqrt 2 : ℝ) • v) ≤
        C_nu * guoCollisionFreq d γ b v := by
  obtain ⟨ν₀, ν₁, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν1_nn : 0 ≤ ν₁ := by
    have h0pos : 0 < guoCollisionFreq d γ b 0 := guoNu_pos hd hγ₀ hγ₁ hb 0
    have hle0 :
        guoCollisionFreq d γ b 0 ≤ ν₁ * (1 + ‖(0 : EuclideanSpace ℝ (Fin d))‖) ^ γ :=
      (hbd 0).2
    simp only [norm_zero, add_zero, Real.one_rpow, mul_one] at hle0
    exact (h0pos.trans_le hle0).le
  let C_nu : ℝ := (ν₁ / ν₀) * (Real.sqrt 2) ^ γ + 1
  have hC_pos : 0 < C_nu := by
    have h1 : 0 ≤ (ν₁ / ν₀) * (Real.sqrt 2) ^ γ := by positivity
    linarith
  refine ⟨C_nu, hC_pos, fun v ↦ ?_⟩
  have h1s : (1 / Real.sqrt 2 : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hnorm_sc : ‖(1 / Real.sqrt 2 : ℝ) • v‖ = (1 / Real.sqrt 2 : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hle1 : 1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖ ≤ 1 + ‖v‖ := by
    rw [hnorm_sc]
    nlinarith [norm_nonneg v]
  have hle2 : 1 + ‖v‖ ≤ Real.sqrt 2 * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) := by
    rw [hnorm_sc]
    have hsq : Real.sqrt 2 * (1 / Real.sqrt 2 : ℝ) = 1 :=
      mul_div_cancel₀ 1 (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    nlinarith [norm_nonneg v, hsq]
  have hr1 : (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) ^ γ ≤ (1 + ‖v‖) ^ γ :=
    Real.rpow_le_rpow (by positivity) hle1 hγ₀
  have hr2 : (1 + ‖v‖) ^ γ ≤
      (Real.sqrt 2) ^ γ * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) ^ γ := by
    calc (1 + ‖v‖) ^ γ
        ≤ (Real.sqrt 2 * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖)) ^ γ :=
          Real.rpow_le_rpow (by positivity) hle2 hγ₀
      _ = (Real.sqrt 2) ^ γ * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) ^ γ :=
          Real.mul_rpow (by positivity) (by positivity)
  have h_le_C : (ν₁ / ν₀) * (Real.sqrt 2) ^ γ ≤ C_nu := by dsimp [C_nu]; linarith
  have h_le_C' : ν₁ / ν₀ ≤ C_nu := by
    have hs : 1 ≤ (Real.sqrt 2) ^ γ :=
      Real.one_le_rpow (Real.one_le_sqrt.mpr (by norm_num)) hγ₀
    have : ν₁ / ν₀ ≤ (ν₁ / ν₀) * (Real.sqrt 2) ^ γ :=
      le_mul_of_one_le_right (div_nonneg hν1_nn hν₀.le) hs
    linarith
  constructor
  · calc guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖) ^ γ := (hbd v).2
      _ ≤ ν₁ * ((Real.sqrt 2) ^ γ * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) ^ γ) :=
          mul_le_mul_of_nonneg_left hr2 hν1_nn
      _ = (ν₁ / ν₀) * (Real.sqrt 2) ^ γ *
            (ν₀ * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) ^ γ) := by
          field_simp [hν₀.ne']
      _ ≤ C_nu * guoCollisionFreq d γ b ((1 / Real.sqrt 2 : ℝ) • v) :=
          mul_le_mul h_le_C (hbd _).1 (by positivity) hC_pos.le
  · calc guoCollisionFreq d γ b ((1 / Real.sqrt 2 : ℝ) • v)
        ≤ ν₁ * (1 + ‖(1 / Real.sqrt 2 : ℝ) • v‖) ^ γ := (hbd _).2
      _ ≤ ν₁ * (1 + ‖v‖) ^ γ :=
          mul_le_mul_of_nonneg_left hr1 hν1_nn
      _ = (ν₁ / ν₀) * (ν₀ * (1 + ‖v‖) ^ γ) := by field_simp [hν₀.ne']
      _ ≤ C_nu * guoCollisionFreq d γ b v :=
          mul_le_mul h_le_C' (hbd v).1 (by positivity) hC_pos.le

private lemma guoNuMem_comp_sqrt2_smul {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_sc : ℝ, 0 < C_sc ∧
      ∀ {H : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable H → guoNuMem d γ b H →
        guoNuMem d γ b (fun u ↦ H (Real.sqrt 2 • u)) ∧
        guoNuNormSq d γ b (fun u ↦ H (Real.sqrt 2 • u)) ≤ C_sc * guoNuNormSq d γ b H := by
  obtain ⟨C_nu, hC_nu, hnu_bd⟩ := nu_inv_sqrt2_smul_le hd hγ₀ hγ₁ hb
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let C_sc : ℝ := C_nu * (Real.sqrt 2 ^ (d : ℕ))⁻¹
  refine ⟨C_sc, by positivity, fun {H} hH_m hH_nu ↦ ?_⟩
  have hm : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ H (Real.sqrt 2 • u)) :=
    hH_m.comp (measurable_const_smul _)
  have hν_m : Measurable (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
  have hsc_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b (Real.sqrt 2 • u) * (H (Real.sqrt 2 • u)) ^ 2) volume :=
    (hH_nu.2).comp_smul hsq2_pos.ne'
  have hbd_pt : ∀ u : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b u * (H (Real.sqrt 2 • u)) ^ 2 ≤
        C_nu * (guoCollisionFreq d γ b (Real.sqrt 2 • u) *
          (H (Real.sqrt 2 • u)) ^ 2) := fun u ↦ by
    have hu_eq : (1 / Real.sqrt 2 : ℝ) • (Real.sqrt 2 • u) = u := by
      rw [smul_smul, one_div, inv_mul_cancel₀ hsq2_pos.ne', one_smul]
    have hbd :
        guoCollisionFreq d γ b u ≤ C_nu * guoCollisionFreq d γ b (Real.sqrt 2 • u) := by
      simpa only [hu_eq] using (hnu_bd (Real.sqrt 2 • u)).2
    calc guoCollisionFreq d γ b u * (H (Real.sqrt 2 • u)) ^ 2
        ≤ (C_nu * guoCollisionFreq d γ b (Real.sqrt 2 • u)) * (H (Real.sqrt 2 • u)) ^ 2 :=
          mul_le_mul_of_nonneg_right hbd (sq_nonneg _)
      _ = C_nu *
            (guoCollisionFreq d γ b (Real.sqrt 2 • u) * (H (Real.sqrt 2 • u)) ^ 2) := by ring
  have hdom_int : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b u * (H (Real.sqrt 2 • u)) ^ 2) volume := by
    refine (hsc_int.const_mul C_nu).mono' ((hν_m.mul (hm.pow_const 2)).aestronglyMeasurable)
      (.of_forall fun u ↦ ?_)
    have hνu_nn : 0 ≤ guoCollisionFreq d γ b u := (guoNu_pos hd hγ₀ hγ₁ hb u).le
    rw [Real.norm_of_nonneg (mul_nonneg hνu_nn (sq_nonneg _))]
    exact hbd_pt u
  refine ⟨⟨hm.aestronglyMeasurable, hdom_int⟩, ?_⟩
  have hmono : (∫ u : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b u * (H (Real.sqrt 2 • u)) ^ 2) ≤
      C_nu * ∫ u : EuclideanSpace ℝ (Fin d),
        guoCollisionFreq d γ b (Real.sqrt 2 • u) * (H (Real.sqrt 2 • u)) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hdom_int (hsc_int.const_mul C_nu) hbd_pt
  have hcomp_eq : (∫ u : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b (Real.sqrt 2 • u) * (H (Real.sqrt 2 • u)) ^ 2) =
      (Real.sqrt 2 ^ (d : ℕ))⁻¹ * guoNuNormSq d γ b H := by
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun u ↦ guoCollisionFreq d γ b u * (H u) ^ 2) (Real.sqrt 2),
      finrank_euclideanSpace_fin, smul_eq_mul, guoNuNormSq_def]
    exact hsq2_pos.le
  rw [guoNuNormSq_def]
  calc (∫ u, guoCollisionFreq d γ b u * (H (Real.sqrt 2 • u)) ^ 2)
      ≤ C_nu * ((Real.sqrt 2 ^ (d : ℕ))⁻¹ * guoNuNormSq d γ b H) :=
        hmono.trans_eq (by rw [hcomp_eq])
    _ = C_sc * guoNuNormSq d γ b H := by dsimp [C_sc]; ring

private lemma inv_nu_sq_comp_inv_sqrt2_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_inv : ℝ, 0 < C_inv ∧
      ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ},
        AEStronglyMeasurable F volume →
        Integrable (fun u ↦ (guoCollisionFreq d γ b u)⁻¹ * (F u) ^ 2) volume →
        Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (F ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) volume ∧
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (F ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) ≤
          C_inv * ∫ u, (guoCollisionFreq d γ b u)⁻¹ * (F u) ^ 2 := by
  obtain ⟨C_nu, hC_nu, hnu_bd⟩ := nu_inv_sqrt2_smul_le hd hγ₀ hγ₁ hb
  let c : ℝ := 1 / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  let C_inv : ℝ := C_nu * (c ^ (d : ℕ))⁻¹
  refine ⟨C_inv, by positivity, fun {F} hF_m hF_int ↦ ?_⟩
  have hsc_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b (c • v))⁻¹ * (F (c • v)) ^ 2) volume :=
    hF_int.comp_smul hc_pos.ne'
  have hν_m : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
    (((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
      (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).aestronglyMeasurable)
  have hFc_m : AEStronglyMeasurable (fun v ↦ (F (c • v)) ^ 2) volume :=
    (hF_m.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hc_pos.ne')).pow 2
  have hbd_pt : ∀ v : EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b v)⁻¹ * (F (c • v)) ^ 2 ≤
        C_nu * ((guoCollisionFreq d γ b (c • v))⁻¹ * (F (c • v)) ^ 2) := fun v ↦ by
    have hν1 := guoNu_pos hd hγ₀ hγ₁ hb v
    have hν2 := guoNu_pos hd hγ₀ hγ₁ hb (c • v)
    have hle : (guoCollisionFreq d γ b v)⁻¹ ≤
        C_nu * (guoCollisionFreq d γ b (c • v))⁻¹ := by
      have h1 := (hnu_bd v).2
      rw [← div_eq_mul_inv, le_div_iff₀ hν2]
      calc (guoCollisionFreq d γ b v)⁻¹ * guoCollisionFreq d γ b (c • v)
          ≤ (guoCollisionFreq d γ b v)⁻¹ * (C_nu * guoCollisionFreq d γ b v) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hν1.le)
        _ = C_nu := by field_simp [hν1.ne']
    calc (guoCollisionFreq d γ b v)⁻¹ * (F (c • v)) ^ 2
        ≤ (C_nu * (guoCollisionFreq d γ b (c • v))⁻¹) * (F (c • v)) ^ 2 :=
          mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = C_nu * ((guoCollisionFreq d γ b (c • v))⁻¹ * (F (c • v)) ^ 2) := by ring
  have hInt : Integrable (fun v ↦
      (guoCollisionFreq d γ b v)⁻¹ * (F (c • v)) ^ 2) volume := by
    refine (hsc_int.const_mul C_nu).mono' (hν_m.mul hFc_m) (.of_forall fun v ↦ ?_)
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
    exact hbd_pt v
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (F (c • v)) ^ 2) ≤
      C_nu * ∫ v, (guoCollisionFreq d γ b (c • v))⁻¹ * (F (c • v)) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hInt (hsc_int.const_mul C_nu) hbd_pt
  have hcomp_eq : (∫ v : EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b (c • v))⁻¹ * (F (c • v)) ^ 2) =
      (c ^ (d : ℕ))⁻¹ * ∫ u, (guoCollisionFreq d γ b u)⁻¹ * (F u) ^ 2 := by
    rw [Measure.integral_comp_smul_of_nonneg volume
      (fun u ↦ (guoCollisionFreq d γ b u)⁻¹ * (F u) ^ 2) c,
      finrank_euclideanSpace_fin, smul_eq_mul]
    exact hc_pos.le
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (F (c • v)) ^ 2)
      ≤ C_nu * ((c ^ (d : ℕ))⁻¹ * ∫ u, (guoCollisionFreq d γ b u)⁻¹ * (F u) ^ 2) :=
        hmono.trans_eq (by rw [hcomp_eq])
    _ = C_inv * ∫ u, (guoCollisionFreq d γ b u)⁻¹ * (F u) ^ 2 := by
        dsimp [C_inv]; ring

lemma integrable_inv_nu_sq_guoK2GainSplit_qM_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ s, φ (-s) = φ s) →
        IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume →
        ∀ {H : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable H → guoNuMem d γ b H →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2GainSplit d γ φ (qM d) (qM d) H v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2GainSplit d γ φ (qM d) (qM d) H v) ^ 2) ≤
            C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
              guoNuNormSq d γ b H := by
  obtain ⟨C_sc, hC_sc, hnu_sc⟩ := guoNuMem_comp_sqrt2_smul (d := d) hd hγ₀ hγ₁ hb
  obtain ⟨C_inv, hC_inv, hinv_sc⟩ := inv_nu_sq_comp_inv_sqrt2_le (d := d) hd hγ₀ hγ₁ hb
  let K_sc : ℝ := (1 / Real.sqrt 2 : ℝ) ^ (-γ - (d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 4)
  refine ⟨K_sc ^ 2 * C_inv * C_sc, by positivity,
    fun {φ} hφ_m hφ_even hφ_int {H} hH_m hH_nu ↦ ?_⟩
  obtain ⟨hHsc_nu, hHsc_bd⟩ := hnu_sc hH_m hH_nu
  obtain ⟨_, hK_aem, hK_int, hK_bd⟩ := integrable_inv_nu_sq_guoLinearK2GainProf_le
    hd hγ₀ hγ₁ hb hφ_m hφ_even hφ_int hHsc_nu
  obtain ⟨hinv_int, hinv_bd⟩ := hinv_sc hK_aem hK_int
  have heq : (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoK2GainSplit d γ φ (qM d) (qM d) H v) ^ 2) =
      fun v ↦ K_sc ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
        (guoLinearK2GainProf d γ φ (fun u ↦ H (Real.sqrt 2 • u))
          ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) := by
    ext v
    rw [guoK2GainSplit_qM_eq hγ₀ φ H v]
    dsimp [K_sc]
    ring
  rw [heq]
  refine ⟨hinv_int.const_mul (K_sc ^ 2), ?_⟩
  rw [integral_const_mul]
  calc K_sc ^ 2 * ∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (guoLinearK2GainProf d γ φ (fun u ↦ H (Real.sqrt 2 • u))
          ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2
      ≤ K_sc ^ 2 * (C_inv * ∫ u, (guoCollisionFreq d γ b u)⁻¹ *
          (guoLinearK2GainProf d γ φ (fun u ↦ H (Real.sqrt 2 • u)) u) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_bd (sq_nonneg _)
    _ ≤ K_sc ^ 2 * (C_inv * ((gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          guoNuNormSq d γ b (fun u ↦ H (Real.sqrt 2 • u)))) := by gcongr
    _ ≤ K_sc ^ 2 * (C_inv * ((gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          (C_sc * guoNuNormSq d γ b H))) := by gcongr
    _ = (K_sc ^ 2 * C_inv * C_sc) *
          (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 * guoNuNormSq d γ b H := by ring

lemma integrable_inv_nu_sq_guoK2StarSplit_qM_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ →
        IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume →
        ∀ {H : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable H → guoNuMem d γ b H →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2StarSplit d γ φ (qM d) (qM d) H v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (guoK2StarSplit d γ φ (qM d) (qM d) H v) ^ 2) ≤
            C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
              guoNuNormSq d γ b H := by
  obtain ⟨C_sc, hC_sc, hnu_sc⟩ := guoNuMem_comp_sqrt2_smul (d := d) hd hγ₀ hγ₁ hb
  obtain ⟨C_inv, hC_inv, hinv_sc⟩ := inv_nu_sq_comp_inv_sqrt2_le (d := d) hd hγ₀ hγ₁ hb
  let K_sc : ℝ := (1 / Real.sqrt 2 : ℝ) ^ (-γ - (d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 4)
  refine ⟨K_sc ^ 2 * C_inv * C_sc, by positivity,
    fun {φ} hφ_m hφ_int {H} hH_m hH_nu ↦ ?_⟩
  obtain ⟨hHsc_nu, hHsc_bd⟩ := hnu_sc hH_m hH_nu
  obtain ⟨_, hK_aem, hK_int, hK_bd⟩ := integrable_inv_nu_sq_guoLinearK2StarProf_le
    hd hγ₀ hγ₁ hb hφ_m hφ_int hHsc_nu
  obtain ⟨hinv_int, hinv_bd⟩ := hinv_sc hK_aem hK_int
  have heq : (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoK2StarSplit d γ φ (qM d) (qM d) H v) ^ 2) =
      fun v ↦ K_sc ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
        (guoLinearK2StarProf d γ φ (fun u ↦ H (Real.sqrt 2 • u))
          ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) := by
    ext v
    rw [guoK2StarSplit_qM_eq hγ₀ φ H v]
    dsimp [K_sc]
    ring
  rw [heq]
  refine ⟨hinv_int.const_mul (K_sc ^ 2), ?_⟩
  rw [integral_const_mul]
  calc K_sc ^ 2 * ∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (guoLinearK2StarProf d γ φ (fun u ↦ H (Real.sqrt 2 • u))
          ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2
      ≤ K_sc ^ 2 * (C_inv * ∫ u, (guoCollisionFreq d γ b u)⁻¹ *
          (guoLinearK2StarProf d γ φ (fun u ↦ H (Real.sqrt 2 • u)) u) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv_bd (sq_nonneg _)
    _ ≤ K_sc ^ 2 * (C_inv * ((gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          guoNuNormSq d γ b (fun u ↦ H (Real.sqrt 2 • u)))) := by gcongr
    _ ≤ K_sc ^ 2 * (C_inv * ((gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          (C_sc * guoNuNormSq d γ b H))) := by gcongr
    _ = (K_sc ^ 2 * C_inv * C_sc) *
          (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 * guoNuNormSq d γ b H := by ring

private lemma velTruncWeight_guoLinearK2GainProf_carleman_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {η M : ℝ} (hη₀ : 0 < η) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_bd : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ M) (hψ_even : ∀ s, ψ (-s) = ψ s)
    (hψ_supp : ∀ s, |s| < η ∨ 1 - η < |s| → ψ s = 0) :
    ∃ C_ker_l2 : ℝ, 0 ≤ C_ker_l2 ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable g → Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v *
              guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
                ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v *
              guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
                ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) ≤
            C_ker_l2 * ∫ u, (g u) ^ 2 := by
  obtain ⟨C_ker, cη, hC_ker, hcη, hker_bd⟩ :=
    carlemanKernel_le_gaussian hd hγ₀ hη₀ hψ_meas hψ_bd hψ_supp
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  let c : ℝ := 1 / Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    (1 + ‖u‖) ^ γ * Real.exp (-cη * ‖u‖ ^ 2)
  have hG_meas : Measurable G :=
    (((continuous_const.add (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).rpow_const
      (fun _ ↦ Or.inr hγ₀)).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_norm (E := EuclideanSpace ℝ (Fin d))).pow 2)))).measurable
  have hG_nn : ∀ u, 0 ≤ G u := fun u ↦ by dsimp only [G]; positivity
  have hG_sq_int : Integrable (fun u ↦ (G u) ^ 2) volume := by
    have hint := integrable_rpow_norm_rexp_neg_mul_sq (d := d)
      (by positivity : 0 < 2 * cη) (2 * γ)
    refine (hint.const_mul ((2 : ℝ) ^ (2 * γ))).mono' (hG_meas.pow_const 2).aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [G]
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
    have h1 : (1 + ‖u‖) ^ (γ * 2) ≤ (2 : ℝ) ^ (2 * γ) * (1 + ‖u‖ ^ 2) ^ (2 * γ) := by
      rw [mul_comm γ 2, ← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by nlinarith [sq_nonneg (‖u‖ - 1)]) (by positivity)
    have hexp :
        Real.exp ((2 : ℕ) * (-cη * ‖u‖ ^ 2)) = Real.exp (-(2 * cη) * ‖u‖ ^ 2) := by
      push_cast; congr 1; ring
    rw [hexp]
    calc (1 + ‖u‖) ^ (γ * 2) * Real.exp (-(2 * cη) * ‖u‖ ^ 2)
        ≤ ((2 : ℝ) ^ (2 * γ) * (1 + ‖u‖ ^ 2) ^ (2 * γ)) *
            Real.exp (-(2 * cη) * ‖u‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hV_int : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2) volume := by
      have hνm := ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable
      have hvm : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖v‖) ^ 2) :=
        ((continuous_const.add continuous_norm).pow 2).measurable
      exact (hνm.mul
        ((hvm.mul (hG_meas.comp (measurable_const_smul c))).pow_const 2)).aestronglyMeasurable
    have hsc_base : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖c • v‖ ^ 2) ^ (2 * γ + 4) *
          Real.exp (-(2 * cη) * ‖c • v‖ ^ 2)) volume :=
      (integrable_rpow_norm_rexp_neg_mul_sq (d := d) (by positivity : 0 < 2 * cη)
        (2 * γ + 4)).comp_smul hc_pos.ne'
    let C_V : ℝ := ν₀⁻¹ * 4 * (2 : ℝ) ^ (2 * γ + 4)
    refine (hsc_base.const_mul C_V).mono' hm (.of_forall fun v ↦ ?_)
    have hν_pos := guoNu_pos hd hγ₀ hγ₁ hb v
    have hν_inv : (guoCollisionFreq d γ b v)⁻¹ ≤ ν₀⁻¹ := by
      rw [inv_le_inv₀ hν_pos hν₀]
      have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
        Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
      exact le_trans (le_mul_of_one_le_right hν₀.le h1) (hbd v).1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))]
    have hnorm_v : 1 + ‖v‖ ≤ Real.sqrt 2 * (1 + ‖c • v‖) := by
      have hn : ‖c • v‖ = c * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hsq : Real.sqrt 2 * c = 1 := by
        dsimp [c]; rw [one_div, mul_inv_cancel₀ hsq2_pos.ne']
      have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      rw [hn]; nlinarith [norm_nonneg v, hsq]
    have hv4 : (1 + ‖v‖) ^ 4 ≤ 4 * (1 + ‖c • v‖) ^ 4 := by
      calc (1 + ‖v‖) ^ 4 ≤ (Real.sqrt 2 * (1 + ‖c • v‖)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hnorm_v 4
        _ = (Real.sqrt 2) ^ 4 * (1 + ‖c • v‖) ^ 4 := mul_pow _ _ _
        _ = 4 * (1 + ‖c • v‖) ^ 4 := by
            have h4 : (Real.sqrt 2) ^ 4 = 4 := by
              calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
                _ = 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
                _ = 4 := by norm_num
            rw [h4]
    have hpow_g : (1 + ‖c • v‖) ^ 4 * (1 + ‖c • v‖) ^ (2 * γ) =
        (1 + ‖c • v‖) ^ (2 * γ + 4) := by
      rw [← Real.rpow_natCast (1 + ‖c • v‖) 4, ← Real.rpow_add (by positivity)]
      congr 1; ring
    have hpoly : (1 + ‖c • v‖) ^ (2 * γ + 4) ≤
        (2 : ℝ) ^ (2 * γ + 4) * (1 + ‖c • v‖ ^ 2) ^ (2 * γ + 4) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by nlinarith [sq_nonneg (‖c • v‖ - 1)]) (by positivity)
    have hsq_G : (G (c • v)) ^ 2 =
        (1 + ‖c • v‖) ^ (2 * γ) * Real.exp (-(2 * cη) * ‖c • v‖ ^ 2) := by
      dsimp only [G]
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity),
        mul_comm γ 2, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    calc (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2
        ≤ ν₀⁻¹ * ((1 + ‖v‖) ^ 4 * (G (c • v)) ^ 2) := by
          gcongr; rw [mul_pow, ← pow_mul]
      _ ≤ ν₀⁻¹ * ((4 * (1 + ‖c • v‖) ^ 4) * ((1 + ‖c • v‖) ^ (2 * γ) *
            Real.exp (-(2 * cη) * ‖c • v‖ ^ 2))) := by
          rw [hsq_G]; gcongr
      _ = ν₀⁻¹ * 4 *
            ((1 + ‖c • v‖) ^ (2 * γ + 4) * Real.exp (-(2 * cη) * ‖c • v‖ ^ 2)) := by
          rw [← hpow_g]; ring
      _ ≤ ν₀⁻¹ * 4 * (((2 : ℝ) ^ (2 * γ + 4) * (1 + ‖c • v‖ ^ 2) ^ (2 * γ + 4)) *
            Real.exp (-(2 * cη) * ‖c • v‖ ^ 2)) := by gcongr
      _ = C_V * ((1 + ‖c • v‖ ^ 2) ^ (2 * γ + 4) *
            Real.exp (-(2 * cη) * ‖c • v‖ ^ 2)) := by
          dsimp [C_V]; ring
  let I_V : ℝ := ∫ v, (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2
  let I_G : ℝ := ∫ u, (G u) ^ 2
  have hI_V_nn : 0 ≤ I_V := integral_nonneg fun v ↦
    mul_nonneg (inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le) (sq_nonneg _)
  have hI_G_nn : 0 ≤ I_G := integral_nonneg fun _ ↦ sq_nonneg _
  let C_ker_l2 : ℝ := C_ker ^ 2 * I_G * (Real.sqrt 2 ^ (d : ℕ))⁻¹ * I_V
  refine ⟨C_ker_l2, by positivity, fun {K} hK {g} hg_m hg_l2 ↦ ?_⟩
  let Hsc : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ |g (Real.sqrt 2 • u)|
  have hHsc_m : Measurable Hsc :=
    continuous_abs.measurable.comp (hg_m.comp (measurable_const_smul (Real.sqrt 2)))
  have hHsc_l2 : Integrable (fun u ↦ (Hsc u) ^ 2) volume := by
    have hcomp : Integrable
        (fun u : EuclideanSpace ℝ (Fin d) ↦ (g (Real.sqrt 2 • u)) ^ 2) volume :=
      hg_l2.comp_smul hsq2_pos.ne'
    refine hcomp.congr (.of_forall fun u ↦ ?_)
    dsimp only [Hsc]; rw [sq_abs]
  have hHsc_l2_eq : (∫ u, (Hsc u) ^ 2) = (Real.sqrt 2 ^ (d : ℕ))⁻¹ * ∫ u, (g u) ^ 2 := by
    have heq : (fun u ↦ (Hsc u) ^ 2) = fun u ↦ (g (Real.sqrt 2 • u)) ^ 2 :=
      funext fun u ↦ sq_abs _
    rw [heq, Measure.integral_comp_smul_of_nonneg volume (fun u ↦ (g u) ^ 2) (Real.sqrt 2),
      finrank_euclideanSpace_fin, smul_eq_mul]
    exact hsq2_pos.le
  have hGH_int : Integrable (fun v' ↦ G v' * Hsc v') volume := by
    refine (hG_sq_int.add hHsc_l2).mono' (hG_meas.mul hHsc_m).aestronglyMeasurable
      (.of_forall fun v' ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hG_nn v') (abs_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (G v' - Hsc v')]
  have hCS : (∫ v', G v' * Hsc v') ^ 2 ≤ I_G * ∫ v', (Hsc v') ^ 2 :=
    integral_sq_mul_le hG_sq_int hHsc_l2 hGH_int
  have hker_int :
      ∀ u, Integrable (fun v' ↦ carlemanKernel d γ ψ u v' * Hsc v') volume := fun u ↦ by
    have hm_sl : Measurable (fun v' ↦ carlemanKernel d γ ψ u v' * Hsc v') :=
      ((measurable_carlemanKernel d γ hψ_meas).comp (measurable_const.prodMk measurable_id)).mul
        hHsc_m
    refine (hGH_int.const_mul (C_ker * G u)).mono' hm_sl.aestronglyMeasurable
      (.of_forall fun v' ↦ ?_)
    have hk0 := (hker_bd u v').1
    rw [Real.norm_of_nonneg (mul_nonneg hk0 (abs_nonneg _))]
    calc carlemanKernel d γ ψ u v' * Hsc v'
        ≤ (C_ker * G u * G v') * Hsc v' :=
          mul_le_mul_of_nonneg_right (hker_bd u v').2 (abs_nonneg _)
      _ = (C_ker * G u) * (G v' * Hsc v') := by ring
  have hpt : ∀ v, velTruncWeight K v *
      guoLinearK2GainProf d γ ψ Hsc (c • v) ≤
      (C_ker * ∫ v', G v' * Hsc v') * ((1 + ‖v‖) ^ 2 * G (c • v)) := fun v ↦ by
    rw [guoLinearK2GainProf_eq_integral_carlemanKernel
      hd hγ₀ hη₀ hψ_meas hψ_bd hψ_even hψ_supp hHsc_m (hker_int (c • v))]
    have hint_le : (∫ v', carlemanKernel d γ ψ (c • v) v' * Hsc v') ≤
        (C_ker * G (c • v)) * ∫ v', G v' * Hsc v' := by
      rw [← integral_const_mul]
      refine integral_mono
        (hker_int (c • v)) (hGH_int.const_mul (C_ker * G (c • v))) fun v' ↦ ?_
      calc carlemanKernel d γ ψ (c • v) v' * Hsc v'
          ≤ (C_ker * G (c • v) * G v') * Hsc v' :=
            mul_le_mul_of_nonneg_right (hker_bd (c • v) v').2 (abs_nonneg _)
        _ = C_ker * G (c • v) * (G v' * Hsc v') := by ring
    calc velTruncWeight K v * ∫ v', carlemanKernel d γ ψ (c • v) v' * Hsc v'
        ≤ (1 + ‖v‖) ^ 2 * ((C_ker * G (c • v)) * ∫ v', G v' * Hsc v') :=
          mul_le_mul (velTruncWeight_le_one_add_norm_sq (by linarith) v) hint_le
            (integral_nonneg fun v' ↦ mul_nonneg (hker_bd (c • v) v').1 (abs_nonneg _))
            (by positivity)
      _ = (C_ker * ∫ v', G v' * Hsc v') * ((1 + ‖v‖) ^ 2 * G (c • v)) := by ring
  have hm_prof : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      guoLinearK2GainProf d γ ψ Hsc (c • v)) volume := by
    have heq : (fun v ↦ guoLinearK2GainProf d γ ψ Hsc (c • v)) =
        fun v ↦ ∫ v', carlemanKernel d γ ψ (c • v) v' * Hsc v' := funext fun v ↦
      guoLinearK2GainProf_eq_integral_carlemanKernel
        hd hγ₀ hη₀ hψ_meas hψ_bd hψ_even hψ_supp hHsc_m (hker_int (c • v))
    rw [heq]
    have hm_prod : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        carlemanKernel d γ ψ (c • p.1) p.2 * Hsc p.2) :=
      ((measurable_carlemanKernel d γ hψ_meas).comp
        ((measurable_const_smul c).comp measurable_fst |>.prodMk measurable_snd)).mul
        (hHsc_m.comp measurable_snd)
    exact hm_prod.aestronglyMeasurable.integral_prod_right'
  have hm_lhs : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2) volume := by
    have hνm : AEStronglyMeasurable
        (fun v : EuclideanSpace ℝ (Fin d) ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    have hwm : AEStronglyMeasurable (velTruncWeight (d := d) K) volume :=
      (measurable_velTruncWeight (d := d) K).aestronglyMeasurable
    exact hνm.mul ((hwm.mul hm_prof).pow 2)
  let C_lhs : ℝ := (C_ker * ∫ v', G v' * Hsc v') ^ 2
  have hpt_sq : ∀ v,
      (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2 ≤
        C_lhs * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2 := fun v ↦ by
    have hnn_L : 0 ≤ velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v) := by
      rw [guoLinearK2GainProf_eq_integral_carlemanKernel
        hd hγ₀ hη₀ hψ_meas hψ_bd hψ_even hψ_supp hHsc_m (hker_int (c • v))]
      exact mul_nonneg (velTruncWeight_nonneg K v)
        (integral_nonneg fun v' ↦ mul_nonneg (hker_bd (c • v) v').1 (abs_nonneg _))
    have hsq := pow_le_pow_left₀ hnn_L (hpt v) 2
    rw [mul_pow (C_ker * ∫ v', G v' * Hsc v')] at hsq
    exact hsq
  have hInt_lhs : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2) volume := by
    refine (hV_int.const_mul C_lhs).mono' hm_lhs (.of_forall fun v ↦ ?_)
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * (C_lhs * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt_sq v) hν_nn
      _ = C_lhs *
            ((guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2) := by ring
  refine ⟨hInt_lhs, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2) ≤
      C_lhs * I_V := by
    rw [← integral_const_mul]
    refine integral_mono hInt_lhs (hV_int.const_mul C_lhs) fun v ↦ ?_
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * (C_lhs * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2) :=
          mul_le_mul_of_nonneg_left (hpt_sq v) hν_nn
      _ = C_lhs *
            ((guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ 2 * G (c • v)) ^ 2) := by ring
  have hC_lhs_bd :
      C_lhs ≤ C_ker ^ 2 * (I_G * ((Real.sqrt 2 ^ (d : ℕ))⁻¹ * ∫ u, (g u) ^ 2)) := by
    dsimp only [C_lhs]
    rw [mul_pow, ← hHsc_l2_eq]
    exact mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoLinearK2GainProf d γ ψ Hsc (c • v)) ^ 2)
      ≤ C_lhs * I_V := hmono
    _ ≤ C_ker ^ 2 * (I_G * ((Real.sqrt 2 ^ (d : ℕ))⁻¹ * ∫ u, (g u) ^ 2)) * I_V :=
        mul_le_mul_of_nonneg_right hC_lhs_bd hI_V_nn
    _ = C_ker_l2 * ∫ u, (g u) ^ 2 := by dsimp [C_ker_l2]; ring

lemma integrable_postSplit_prod_of_bdd {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {postF postG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpostF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postF r.1 r.2.1 r.2.2))
    (hpostG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postG r.1 r.2.1 r.2.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ Mg : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (_hMg : 0 ≤ Mg)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂) (hg_m : Measurable g)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w) (hf₂_bd : ∀ w, |f₂ w| ≤ C₂ * qM d w)
    (hg_bd : ∀ w, |g w| ≤ Mg) (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hbase := integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁ hφ_meas hφ_int v
  have hT := (Measure.measurePreserving_sub_left volume v).prod
    (MeasurePreserving.id (sphereSurfaceMeasure d))
  have htr : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        Real.exp (-‖p.1‖ ^ 2 / 16))
      (volume.prod (sphereSurfaceMeasure d)) := by
    refine (hT.integrable_comp_of_integrable hbase).congr (.of_forall fun p ↦ ?_)
    change ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        Real.exp (-‖v - (v - p.1)‖ ^ 2 / 16) = _
    rw [sub_sub_cancel]
  have hm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2))
      (volume.prod (sphereSurfaceMeasure d)) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ) :=
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable.pow_const γ
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
      hφ_meas.comp (((continuous_const.sub continuous_fst).inner continuous_snd).measurable.div
        (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)
    have hmF : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        f₂ (postF v p.1 p.2)) :=
      hf₂_m.comp (hpostF.comp (continuous_const.prodMk continuous_id)).measurable
    have hmG : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        g (postG v p.1 p.2)) :=
      hg_m.comp (hpostG.comp (continuous_const.prodMk continuous_id)).measurable
    exact ((((hm1.mul hm2).mul (hf₁_m.comp measurable_fst)).mul hmF).mul hmG).aestronglyMeasurable
  let C_dom : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 8) * (C₁ * C₂ * Mg)
  refine (htr.const_mul C_dom).mono' hm (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hq1 : qM d p.1 ≤ (2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖p.1‖ ^ 2 / 16) := by
    rw [qM_eq]
    have hexp : Real.exp (-‖p.1‖ ^ 2 / 8) ≤ Real.exp (-‖p.1‖ ^ 2 / 16) := by
      apply Real.exp_le_exp.mpr
      have hn : 0 ≤ ‖p.1‖ ^ 2 := sq_nonneg _
      linarith
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  have h1 : |f₁ p.1| ≤
      C₁ * ((2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖p.1‖ ^ 2 / 16)) :=
    (hf₁_bd p.1).trans (mul_le_mul_of_nonneg_left hq1 hC₁)
  have h2 : |f₂ (postF v p.1 p.2)| ≤ C₂ := by
    calc |f₂ (postF v p.1 p.2)| ≤ C₂ * qM d (postF v p.1 p.2) := hf₂_bd _
      _ ≤ C₂ * 1 := mul_le_mul_of_nonneg_left (qM_le_one _) hC₂
      _ = C₂ := mul_one C₂
  calc ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        |f₁ p.1| * |f₂ (postF v p.1 p.2)| * |g (postG v p.1 p.2)|
      ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          (C₁ * ((2 * Real.pi) ^ (-(d : ℝ) / 8) * Real.exp (-‖p.1‖ ^ 2 / 16))) *
          C₂ * Mg := by
        gcongr; exact hg_bd _
    _ = C_dom * (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.exp (-‖p.1‖ ^ 2 / 16)) := by dsimp [C_dom]; ring

lemma postSplit_add_prof_of_bdd {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ₁ φ₂ : ℝ → ℝ} (hφ₁_m : Measurable φ₁) (hφ₂_m : Measurable φ₂)
    (hφ₁_int :
      IntegrableOn (fun s ↦ |φ₁ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (hφ₂_int :
      IntegrableOn (fun s ↦ |φ₂ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {postF postG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpostF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postF r.1 r.2.1 r.2.2))
    (hpostG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postG r.1 r.2.1 r.2.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ Mg : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hMg : 0 ≤ Mg)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂) (hg_m : Measurable g)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w) (hf₂_bd : ∀ w, |f₂ w| ≤ C₂ * qM d w)
    (hg_bd : ∀ w, |g w| ≤ Mg) (v : EuclideanSpace ℝ (Fin d)) :
    (∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * (φ₁ (inner ℝ (v - vStar) uω / ‖v - vStar‖) +
          φ₂ (inner ℝ (v - vStar) uω / ‖v - vStar‖)) *
        f₁ vStar * f₂ (postF v vStar uω) * g (postG v vStar uω)
      ∂sphereSurfaceMeasure d) =
    (∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ₁ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        f₁ vStar * f₂ (postF v vStar uω) * g (postG v vStar uω)
      ∂sphereSurfaceMeasure d) +
    (∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ₂ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        f₁ vStar * f₂ (postF v vStar uω) * g (postG v vStar uω)
      ∂sphereSurfaceMeasure d) := by
  have hi1 := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ₁_m hφ₁_int hpostF hpostG
    hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
  have hi2 := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ₂_m hφ₂_int hpostF hpostG
    hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
  have hi12 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ * (φ₁ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) +
          φ₂ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) *
        f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2))
      (volume.prod (sphereSurfaceMeasure d)) :=
    (hi1.add hi2).congr (.of_forall fun p ↦ by dsimp only [Pi.add_apply]; ring)
  rw [← integral_prod _ hi12, ← integral_prod _ hi1, ← integral_prod _ hi2,
    ← integral_add hi1 hi2]
  exact integral_congr_ae (.of_forall fun p ↦ by dsimp only [Pi.add_apply]; ring)

lemma abs_postSplit_le_of_bdd {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ s, 0 ≤ φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {postF postG : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpostF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postF r.1 r.2.1 r.2.2))
    (hpostG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ postG r.1 r.2.1 r.2.2))
    {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ Mg : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hMg : 0 ≤ Mg)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂) (hg_m : Measurable g)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w) (hf₂_bd : ∀ w, |f₂ w| ≤ C₂ * qM d w)
    (hg_bd : ∀ w, |g w| ≤ Mg) (v : EuclideanSpace ℝ (Fin d)) :
    |∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        f₁ vStar * f₂ (postF v vStar uω) * g (postG v vStar uω)
      ∂sphereSurfaceMeasure d| ≤
    C₁ * C₂ * ∫ vStar : EuclideanSpace ℝ (Fin d), ∫ uω : EuclideanSpace ℝ (Fin d),
      ‖v - vStar‖ ^ γ * φ (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        qM d vStar * qM d (postF v vStar uω) * |g (postG v vStar uω)|
      ∂sphereSurfaceMeasure d := by
  have hi := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hpostF hpostG
    hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
  have hiM := integrable_postSplit_prod_of_bdd (g := fun w ↦ |g w|)
    hd hγ₀ hγ₁ hφ_m hφ_int hpostF hpostG
    zero_le_one zero_le_one hMg (contDiff_qM d).continuous.measurable
    (contDiff_qM d).continuous.measurable (continuous_abs.measurable.comp hg_m)
    (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
    (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
    (fun w ↦ by rw [abs_abs]; exact hg_bd w) v
  rw [← integral_prod _ hi, ← integral_prod _ hiM, ← integral_const_mul]
  calc |∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2)
        ∂(volume.prod (sphereSurfaceMeasure d))|
      = ‖∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2)
          ∂(volume.prod (sphereSurfaceMeasure d))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ p, ‖‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          f₁ p.1 * f₂ (postF v p.1 p.2) * g (postG v p.1 p.2)‖
          ∂(volume.prod (sphereSurfaceMeasure d)) := norm_integral_le_integral_norm _
    _ ≤ ∫ p, (C₁ * C₂) *
          (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          qM d p.1 * qM d (postF v p.1 p.2) * |g (postG v p.1 p.2)|)
          ∂(volume.prod (sphereSurfaceMeasure d)) := by
        refine integral_mono hi.norm (hiM.const_mul (C₁ * C₂)) fun p ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg (hφ_nn _)]
        have hker_nn : 0 ≤ ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) :=
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hφ_nn _)
        have h12 : |f₁ p.1| * |f₂ (postF v p.1 p.2)| ≤
            (C₁ * qM d p.1) * (C₂ * qM d (postF v p.1 p.2)) :=
          mul_le_mul (hf₁_bd p.1) (hf₂_bd _) (abs_nonneg _)
            (mul_nonneg hC₁ (qM_pos _).le)
        have h12g : |f₁ p.1| * |f₂ (postF v p.1 p.2)| * |g (postG v p.1 p.2)| ≤
            (C₁ * qM d p.1) * (C₂ * qM d (postF v p.1 p.2)) * |g (postG v p.1 p.2)| :=
          mul_le_mul_of_nonneg_right h12 (abs_nonneg _)
        have hall := mul_le_mul_of_nonneg_left h12g hker_nn
        calc ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              |f₁ p.1| * |f₂ (postF v p.1 p.2)| * |g (postG v p.1 p.2)|
            = ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
                (|f₁ p.1| * |f₂ (postF v p.1 p.2)| * |g (postG v p.1 p.2)|) := by ring
          _ ≤ ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
                ((C₁ * qM d p.1) * (C₂ * qM d (postF v p.1 p.2)) *
                  |g (postG v p.1 p.2)|) := hall
          _ = (C₁ * C₂) * (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
                qM d p.1 * qM d (postF v p.1 p.2) * |g (postG v p.1 p.2)|) := by ring

lemma velTruncWeight_guoK2GainSplit_trunc_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (n : ℕ) :
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ Mg : ℝ},
          0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ Mg →
          Measurable f₁ → Measurable f₂ → Measurable g →
          (∀ w, |f₁ w| ≤ C₁ * qM d w) → (∀ w, |f₂ w| ≤ C₂ * qM d w) →
          (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
          Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v *
              guoK2GainSplit d γ (symCutoffTrunc b n) f₁ f₂ g v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoK2GainSplit d γ (symCutoffTrunc b n) f₁ f₂ g v) ^ 2) ≤
            C_tr * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2 := by
  let ψ := symCutoffTrunc b n
  have hψ_m : Measurable ψ := measurable_symCutoffTrunc b n
  have hψ_even : ∀ s, ψ (-s) = ψ s := symCutoffTrunc_neg b n
  have hψ_int : IntegrableOn (fun s ↦ |ψ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume :=
    integrableOn_symCutoffTrunc hb n
  obtain ⟨C_ker_l2, hC_nn, hker⟩ :=
    velTruncWeight_guoLinearK2GainProf_carleman_le hd hγ₀ hγ₁ hb
      (by positivity : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1))) hψ_m
      (fun s ↦ ⟨symCutoffTrunc_nonneg b n s, symCutoffTrunc_le_succ b n s⟩)
      hψ_even (symCutoffTrunc_supp b n)
  let K_sc : ℝ := (1 / Real.sqrt 2 : ℝ) ^ (-γ - (d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 4)
  refine ⟨K_sc ^ 2 * C_ker_l2, by positivity,
    fun {K} hK {f₁ f₂ g} {C₁ C₂ Mg} hC₁ hC₂ hMg hf₁_m hf₂_m hg_m
      hf₁_bd hf₂_bd hg_bd hg_nu hg_l2 ↦ ?_⟩
  obtain ⟨hprof_int, hprof_bd⟩ := hker hK hg_m hg_l2
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hpt : ∀ v,
      |velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v| ≤
        (C₁ * C₂ * K_sc) * (velTruncWeight K v *
          guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) := fun v ↦ by
    have habs : |guoK2GainSplit d γ ψ f₁ f₂ g v| ≤
        C₁ * C₂ * guoK2GainSplit d γ ψ (qM d) (qM d) (fun u ↦ |g u|) v := by
      rw [guoK2GainSplit_def, guoK2GainSplit_def]
      exact abs_postSplit_le_of_bdd hd hγ₀ hγ₁ hψ_m (symCutoffTrunc_nonneg b n) hψ_int
        hcontF hcontG hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
    rw [guoK2GainSplit_qM_eq hγ₀ ψ (fun u ↦ |g u|) v] at habs
    rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K v)]
    calc velTruncWeight K v * |guoK2GainSplit d γ ψ f₁ f₂ g v|
        ≤ velTruncWeight K v * (C₁ * C₂ * (K_sc *
            guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
              ((1 / Real.sqrt 2 : ℝ) • v))) :=
          mul_le_mul_of_nonneg_left habs (velTruncWeight_nonneg K v)
      _ = (C₁ * C₂ * K_sc) * (velTruncWeight K v *
            guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
              ((1 / Real.sqrt 2 : ℝ) • v)) := by ring
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2) volume := by
    have hνm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    obtain ⟨_, _, hK_split⟩ :=
      integrable_inv_nu_sq_guoK2GainSplit_le hd hγ₀ hγ₁ hb hψ_m hψ_even hψ_int
    exact hνm.mul (((measurable_velTruncWeight K).aestronglyMeasurable.mul
      (hK_split hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu).1).pow 2)
  have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 ≤
      (C₁ * C₂ * K_sc) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v *
          guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) := fun v ↦ by
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    have hsq : (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 ≤
        (C₁ * C₂ * K_sc) ^ 2 * (velTruncWeight K v *
          guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2 := by
      rw [← sq_abs (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * ((C₁ * C₂ * K_sc) ^ 2 * (velTruncWeight K v *
            guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
              ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) := mul_le_mul_of_nonneg_left hsq hν_nn
      _ = _ := by ring
  have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2) volume := by
    refine (hprof_int.const_mul ((C₁ * C₂ * K_sc) ^ 2)).mono' hm_lhs (.of_forall fun v ↦ ?_)
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
    exact hdom v
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2) ≤
      (C₁ * C₂ * K_sc) ^ 2 * ∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v *
          guoLinearK2GainProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hInt (hprof_int.const_mul _) hdom
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2)
      ≤ (C₁ * C₂ * K_sc) ^ 2 * (C_ker_l2 * ∫ u, (g u) ^ 2) :=
        hmono.trans (mul_le_mul_of_nonneg_left hprof_bd (sq_nonneg _))
    _ = (K_sc ^ 2 * C_ker_l2) * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2 := by ring

lemma velTruncWeight_guoK2StarSplit_trunc_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (n : ℕ) :
    ∃ C_tr : ℝ, 0 ≤ C_tr ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ Mg : ℝ},
          0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ Mg →
          Measurable f₁ → Measurable f₂ → Measurable g →
          (∀ w, |f₁ w| ≤ C₁ * qM d w) → (∀ w, |f₂ w| ≤ C₂ * qM d w) →
          (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
          Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoK2StarSplit d γ (symCutoffTrunc b n) f₁ f₂ g v) ^ 2)
            volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoK2StarSplit d γ (symCutoffTrunc b n) f₁ f₂ g v) ^ 2) ≤
            C_tr * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2 := by
  let ψ := symCutoffTrunc b n
  have hψ_m : Measurable ψ := measurable_symCutoffTrunc b n
  have hψ_even : ∀ s, ψ (-s) = ψ s := symCutoffTrunc_neg b n
  have hψ_int : IntegrableOn (fun s ↦ |ψ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume :=
    integrableOn_symCutoffTrunc hb n
  have hη₀ : (0 : ℝ) < 1 / (4 * ((n : ℝ) + 1)) := by positivity
  have hη₁ : 1 / (4 * ((n : ℝ) + 1)) ≤ (1 / 4 : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨hη2_pos, _, hst_bd, hst_supp⟩ :=
    starToGainProfile_support_bound (d := d) hη₀ hη₁
      (fun s ↦ ⟨symCutoffTrunc_nonneg b n s, symCutoffTrunc_le_succ b n s⟩)
      (symCutoffTrunc_supp b n)
  have hst_m := measurable_starToGainProfile (d := d) hψ_m
  have hst_even : ∀ s, starToGainProfile d ψ (-s) = starToGainProfile d ψ s :=
    starToGainProfile_neg d ψ
  obtain ⟨C_ker_l2, hC_nn, hker⟩ :=
    velTruncWeight_guoLinearK2GainProf_carleman_le hd hγ₀ hγ₁ hb
      hη2_pos hst_m hst_bd hst_even hst_supp
  let K_sc : ℝ := (1 / Real.sqrt 2 : ℝ) ^ (-γ - (d : ℝ)) * (2 * Real.pi) ^ ((d : ℝ) / 4)
  refine ⟨K_sc ^ 2 * C_ker_l2, by positivity,
    fun {K} hK {f₁ f₂ g} {C₁ C₂ Mg} hC₁ hC₂ hMg hf₁_m hf₂_m hg_m
      hf₁_bd hf₂_bd hg_bd hg_nu hg_l2 ↦ ?_⟩
  obtain ⟨hprof_int, hprof_bd⟩ := hker hK hg_m hg_l2
  have hHsc_m : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ |g (Real.sqrt 2 • u)|) :=
    continuous_abs.measurable.comp (hg_m.comp (measurable_const_smul (Real.sqrt 2)))
  have hprof_eq : (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
        ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) =
      fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoLinearK2GainProf d γ (starToGainProfile d ψ)
          (fun u ↦ |g (Real.sqrt 2 • u)|) ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2 := by
    ext v
    rw [guoLinearK2StarProf_eq_guoLinearK2GainProf hd γ hψ_m hψ_even hHsc_m
      ((1 / Real.sqrt 2 : ℝ) • v)]
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hpt : ∀ v,
      |velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v| ≤
        (C₁ * C₂ * K_sc) * (velTruncWeight K v *
          guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) := fun v ↦ by
    have habs : |guoK2StarSplit d γ ψ f₁ f₂ g v| ≤
        C₁ * C₂ * guoK2StarSplit d γ ψ (qM d) (qM d) (fun u ↦ |g u|) v := by
      rw [guoK2StarSplit_def, guoK2StarSplit_def]
      exact abs_postSplit_le_of_bdd hd hγ₀ hγ₁ hψ_m (symCutoffTrunc_nonneg b n) hψ_int
        hcontF hcontG hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
    rw [guoK2StarSplit_qM_eq hγ₀ ψ (fun u ↦ |g u|) v] at habs
    rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K v)]
    calc velTruncWeight K v * |guoK2StarSplit d γ ψ f₁ f₂ g v|
        ≤ velTruncWeight K v * (C₁ * C₂ * (K_sc *
            guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
              ((1 / Real.sqrt 2 : ℝ) • v))) :=
          mul_le_mul_of_nonneg_left habs (velTruncWeight_nonneg K v)
      _ = (C₁ * C₂ * K_sc) * (velTruncWeight K v *
            guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
              ((1 / Real.sqrt 2 : ℝ) • v)) := by ring
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2) volume := by
    have hνm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    obtain ⟨_, _, hK_split⟩ :=
      integrable_inv_nu_sq_guoK2StarSplit_le hd hγ₀ hγ₁ hb hψ_m hψ_int
    exact hνm.mul (((measurable_velTruncWeight K).aestronglyMeasurable.mul
      (hK_split hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu).1).pow 2)
  have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 ≤
      (C₁ * C₂ * K_sc) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v *
          guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) := fun v ↦ by
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    have hsq : (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 ≤
        (C₁ * C₂ * K_sc) ^ 2 * (velTruncWeight K v *
          guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2 := by
      rw [← sq_abs (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * ((C₁ * C₂ * K_sc) ^ 2 * (velTruncWeight K v *
            guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
              ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2) := mul_le_mul_of_nonneg_left hsq hν_nn
      _ = _ := by ring
  rw [← hprof_eq] at hprof_int hprof_bd
  have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2) volume := by
    refine (hprof_int.const_mul ((C₁ * C₂ * K_sc) ^ 2)).mono' hm_lhs (.of_forall fun v ↦ ?_)
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
    exact hdom v
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2) ≤
      (C₁ * C₂ * K_sc) ^ 2 * ∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v *
          guoLinearK2StarProf d γ ψ (fun u ↦ |g (Real.sqrt 2 • u)|)
            ((1 / Real.sqrt 2 : ℝ) • v)) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hInt (hprof_int.const_mul _) hdom
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2)
      ≤ (C₁ * C₂ * K_sc) ^ 2 * (C_ker_l2 * ∫ u, (g u) ^ 2) :=
        hmono.trans (mul_le_mul_of_nonneg_left hprof_bd (sq_nonneg _))
    _ = (K_sc ^ 2 * C_ker_l2) * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2 := by ring

end WeightedGuoKSplit

end MeasureTheory
