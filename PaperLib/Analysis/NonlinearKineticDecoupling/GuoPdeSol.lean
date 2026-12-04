/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoSplitEnv

/-!
# Assembly of `IsGuoApproxPdeSolOn` from Smooth Duhamel PDE Solutions

Constructs time- and space-uniform $L^2(\mathbb{R}^d_v)$ dominating envelopes for every
derivative $\partial_x^\alpha \partial_v^\beta h$ and $\partial_x^\alpha \partial_v^\beta
(\mathrm{guoPdeRhs}\;h)$ via FTC on $[0, s]$, torus Sobolev embedding, `GuoVelEnv` weighted
spacetime estimates, and `GuoSplitEnv` $L^2$ bounds, yielding `IsGuoApproxPdeSolOn`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section PdeSolAssembly

private lemma integrable_phaseShift_bdd {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (_hR : 0 < R)
    {a b₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ A B : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ MA MB : ℝ}
    (hC₁ : 0 ≤ C₁) (_hMA : 0 ≤ MA) (_hMB : 0 ≤ MB)
    (hf₁_m : Measurable f₁) (hA_m : Measurable A) (hB_m : Measurable B)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    (hA_bd : ∀ w, |A w| ≤ MA) (hB_bd : ∀ w, |B w| ≤ MB)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
        (f₁ (v₀ - p.1) * A (v₀ - a p.1 p.2) * B (v₀ - b₀ p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
  have hker_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1) :=
    (((continuous_norm.comp continuous_fst).measurable.pow_const γ).mul
      ((measurable_symCutoffProfile b).comp
        (continuous_inner.measurable.div
          (continuous_norm.comp continuous_fst).measurable))).mul
      ((measurable_thetaR γ R).comp measurable_fst)
  have hf_m : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f₁ (v₀ - p.1) * A (v₀ - a p.1 p.2) * B (v₀ - b₀ p.1 p.2)) :=
    ((hf₁_m.comp (continuous_const.sub continuous_fst).measurable).mul
      (hA_m.comp (continuous_const.sub ha_cont).measurable)).mul
      (hB_m.comp (continuous_const.sub hb_cont).measurable)
  have hmaj := integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb) v₀
  refine (hmaj.const_mul
    (1 * Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (C₁ * MA * MB))).mono'
    (hker_m.mul hf_m).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  have hq := qM_ball_le v₀ (w := p.1) (Metric.mem_ball_self zero_lt_one)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (thetaR_nonneg γ R p.1)]
  calc ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| * thetaR γ R p.1 *
        (|f₁ (v₀ - p.1)| * |A (v₀ - a p.1 p.2)| * |B (v₀ - b₀ p.1 p.2)|)
      ≤ ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| * 1 *
          (C₁ * (Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) *
            Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) * MA * MB) := by
        gcongr
        · exact thetaR_le_one hγ₀ R p.1
        · exact (hf₁_bd _).trans (mul_le_mul_of_nonneg_left hq hC₁)
        · exact hA_bd _
        · exact hB_bd _
    _ = (1 * Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8) * (C₁ * MA * MB)) *
          (‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
            Real.exp (-‖v₀ - p.1‖ ^ 2 / 16)) := by ring

lemma abs_guoGammaPhaseShiftOp_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R)
    {a b₀ :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      a p.1 p.2))
    (hb_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      b₀ p.1 p.2))
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (_hf₁_m : Measurable f₁) (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    (_hA_m : Measurable (A x)) (_hB_m : Measurable (B x))
    (hA_bd : ∀ w, |A x w| ≤ E w) (hB_bd : ∀ w, |B x w| ≤ E w)
    (v : EuclideanSpace ℝ (Fin d)) :
    let Econst : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ E w
    |guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R) a b₀ f₁ A B x v| ≤
      C₁ * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        a b₀ (qM d) Econst Econst 0 v := by
  intro Econst
  have hi_maj := integrable_phaseShift_bdd hd hγ₀ hγ₁ hb hR ha_cont hb_cont
    zero_le_one hME hME (contDiff_qM d).continuous.measurable hE_m hE_m
    (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
    (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w)
    (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w) v
  rw [guoGammaPhaseShiftOp_def, guoGammaPhaseShiftOp_def, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hi_maj.const_mul C₁)
      (.of_forall fun p ↦ ?_))
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (symCutoffProfile_nonneg b _),
    abs_of_nonneg (thetaR_nonneg γ R p.1)]
  calc ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
        (|f₁ (v - p.1)| * |A x (v - a p.1 p.2)| * |B x (v - b₀ p.1 p.2)|)
      ≤ ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
          (C₁ * qM d (v - p.1) * E (v - a p.1 p.2) * E (v - b₀ p.1 p.2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _))
          (thetaR_nonneg γ R p.1))
        refine mul_le_mul (mul_le_mul (hf₁_bd _) (hA_bd _) (abs_nonneg _)
          (mul_nonneg hC₁ (qM_pos _).le)) (hB_bd _) (abs_nonneg _) ?_
        exact mul_nonneg (mul_nonneg hC₁ (qM_pos _).le) (hE_nn _)
    _ = C₁ * (‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
          thetaR γ R p.1 *
          (qM d (v - p.1) * Econst 0 (v - a p.1 p.2) * Econst 0 (v - b₀ p.1 p.2))) := by
        dsimp only [Econst]; ring

lemma abs_guoGammaWith_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME)
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    (hA_m : Measurable (A x)) (hB_m : Measurable (B x))
    (hA_bd : ∀ w, |A x w| ≤ E w) (hB_bd : ∀ w, |B x w| ≤ E w)
    (v : EuclideanSpace ℝ (Fin d)) :
    let Econst : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ E w
    |guoGammaWith d γ b (thetaR γ R) (A x) (B x) v| ≤
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) (qM d) Econst Econst 0 v +
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (lossShiftA d) (lossShiftB d) (qM d) Econst Econst 0 v := by
  intro Econst
  have hraw : ∀ {U V : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
      Measurable (U x) → Measurable (V x) →
      (∀ w, |U x w| ≤ E w) → (∀ w, |V x w| ≤ E w) →
      |guoGammaRawWith d γ b (thetaR γ R) (U x) (V x) v| ≤
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) (qM d) Econst Econst 0 v +
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d) (qM d) Econst Econst 0 v := by
    intro U V hU_m hV_m hU_bd hV_bd
    have h_sqm_m : Measurable
        (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d w)) :=
      (contDiff_sqrt_standardMaxwellian d).continuous.measurable
    have h_sqm_bd : ∀ w, |Real.sqrt (standardMaxwellian d w)| ≤ 1 * qM d w := fun w ↦ by
      rw [← qM_sq w, abs_of_nonneg (sq_nonneg _), one_mul, sq]
      exact mul_le_of_le_one_right (qM_pos w).le (qM_le_one w)
    let e_sub :=
      (MeasurableEquiv.subLeft v).prodCongr (MeasurableEquiv.refl (EuclideanSpace ℝ (Fin d)))
    have hmp : MeasurePreserving e_sub
        (volume.prod (sphereSurfaceMeasure d))
        (volume.prod (sphereSurfaceMeasure d)) :=
      (Measure.measurePreserving_sub_left volume v).prod (MeasurePreserving.id _)
    have he_to : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        e_sub p = (v - p.1, p.2) := fun _ ↦ rfl
    have hg_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velGainIntegrand d γ b (thetaR γ R) (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (U x) (V x) v p) =
        fun p ↦ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖q.1‖ ^ γ * symCutoffProfile b (inner ℝ q.1 q.2 / ‖q.1‖) * thetaR γ R q.1 *
            (Real.sqrt (standardMaxwellian d (v - q.1)) *
              U x (v - gainShiftA d q.1 q.2) *
              V x (v - gainShiftB d q.1 q.2))) (e_sub p) := by
      ext p
      rw [he_to p]
      simp only [velGainIntegrand_def, gainShiftA_def, gainShiftB_def,
        elasticPostVel_apply, elasticPostVelStar_apply, div_eq_mul_inv]
      have h2 : p.1 + ⟪v - p.1, p.2⟫ • p.2 =
          v - (v - p.1 - ⟪v - p.1, p.2⟫ • p.2) := by abel
      have h3 : v - (v - p.1) = p.1 := by abel
      rw [h2, h3]; ring
    have hl_eq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velLossIntegrand d γ b (thetaR γ R) (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (U x) (V x) v p) =
        fun p ↦ (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖q.1‖ ^ γ * symCutoffProfile b (inner ℝ q.1 q.2 / ‖q.1‖) * thetaR γ R q.1 *
            (Real.sqrt (standardMaxwellian d (v - q.1)) *
              U x (v - lossShiftA d q.1 q.2) *
              V x (v - lossShiftB d q.1 q.2))) (e_sub p) := by
      ext p
      rw [he_to p]
      simp only [velLossIntegrand_def, lossShiftA_def, lossShiftB_def, sub_sub_cancel, sub_zero]
      ring
    have hg_ps_m : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1‖ ^ γ * symCutoffProfile b (inner ℝ q.1 q.2 / ‖q.1‖) * thetaR γ R q.1 *
          (Real.sqrt (standardMaxwellian d (v - q.1)) *
            U x (v - gainShiftA d q.1 q.2) *
            V x (v - gainShiftB d q.1 q.2)))
        (volume.prod (sphereSurfaceMeasure d)) :=
      integrable_phaseShift_bdd hd hγ₀ hγ₁ hb hR
        (continuous_gainShiftA d) (continuous_gainShiftB d) zero_le_one hME hME
        h_sqm_m hU_m hV_m h_sqm_bd
        (fun w ↦ (hU_bd w).trans (hE_bd w)) (fun w ↦ (hV_bd w).trans (hE_bd w)) v
    have hl_ps_m : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1‖ ^ γ * symCutoffProfile b (inner ℝ q.1 q.2 / ‖q.1‖) * thetaR γ R q.1 *
          (Real.sqrt (standardMaxwellian d (v - q.1)) *
            U x (v - lossShiftA d q.1 q.2) *
            V x (v - lossShiftB d q.1 q.2)))
        (volume.prod (sphereSurfaceMeasure d)) :=
      integrable_phaseShift_bdd hd hγ₀ hγ₁ hb hR
        (continuous_lossShiftA d) (continuous_lossShiftB d) zero_le_one hME hME
        h_sqm_m hU_m hV_m h_sqm_bd
        (fun w ↦ (hU_bd w).trans (hE_bd w)) (fun w ↦ (hV_bd w).trans (hE_bd w)) v
    have hg_int : Integrable (fun p ↦ velGainIntegrand d γ b (thetaR γ R)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (U x) (V x) v p)
        (volume.prod (sphereSurfaceMeasure d)) := by
      rw [hg_eq]; exact hmp.integrable_comp_of_integrable hg_ps_m
    have hl_int : Integrable (fun p ↦ velLossIntegrand d γ b (thetaR γ R)
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (U x) (V x) v p)
        (volume.prod (sphereSurfaceMeasure d)) := by
      rw [hl_eq]; exact hmp.integrable_comp_of_integrable hl_ps_m
    have hsplit : guoGammaRawWith d γ b (thetaR γ R) (U x) (V x) v =
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) (fun w ↦ Real.sqrt (standardMaxwellian d w)) U V x v -
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (lossShiftA d) (lossShiftB d) (fun w ↦ Real.sqrt (standardMaxwellian d w)) U V x v := by
      rw [guoGammaPhaseShiftOp_gain_eq_velGain, guoGammaPhaseShiftOp_loss_eq_velLoss,
        guoGammaRawWith_def, ← integral_sub hg_int hl_int]
      change _ = ∫ a, ((fun p ↦ velGainIntegrand d γ b (thetaR γ R)
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) (U x) (V x) v p) -
          (fun p ↦ velLossIntegrand d γ b (thetaR γ R)
            (fun w ↦ Real.sqrt (standardMaxwellian d w)) (U x) (V x) v p)) a
        ∂(volume.prod (sphereSurfaceMeasure d))
      rw [integral_prod _ (hg_int.sub hl_int)]
      congr 1; ext vStar; congr 1; ext uω
      simp only [Pi.sub_apply, velGainIntegrand_def, velLossIntegrand_def,
        gradCutoffKernel_apply]; ring
    rw [hsplit]
    have hg_le := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
      (continuous_gainShiftA d) (continuous_gainShiftB d) zero_le_one
      h_sqm_m h_sqm_bd hME hE_m hE_nn hE_bd hU_m hV_m hU_bd hV_bd v
    have hl_le := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
      (continuous_lossShiftA d) (continuous_lossShiftB d) zero_le_one
      h_sqm_m h_sqm_bd hME hE_m hE_nn hE_bd hU_m hV_m hU_bd hV_bd v
    dsimp only at hg_le hl_le
    rw [one_mul] at hg_le hl_le
    exact (abs_sub _ _).trans (add_le_add hg_le hl_le)
  rw [guoGammaWith_def]
  have h1 := hraw hA_m hB_m hA_bd hB_bd
  have h2 := hraw hB_m hA_m hB_bd hA_bd
  calc |(guoGammaRawWith d γ b (thetaR γ R) (A x) (B x) v +
          guoGammaRawWith d γ b (thetaR γ R) (B x) (A x) v) / 2|
      = (1 / 2 : ℝ) * |guoGammaRawWith d γ b (thetaR γ R) (A x) (B x) v +
          guoGammaRawWith d γ b (thetaR γ R) (B x) (A x) v| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_eq_inv_mul, one_div]
    _ ≤ (1 / 2 : ℝ) * (|guoGammaRawWith d γ b (thetaR γ R) (A x) (B x) v| +
          |guoGammaRawWith d γ b (thetaR γ R) (B x) (A x) v|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ _ := by linarith

private lemma abs_postSplit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : Continuous fun r : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F r.1 r.2.1 r.2.2)
    (hG : Continuous fun r : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ G r.1 r.2.1 r.2.2)
    {f₁ f₂ g E : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ ME : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hME : 0 ≤ ME)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hg_m : Measurable g) (hE_m : Measurable E)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    (hf₂_bd : ∀ w, |f₂ w| ≤ C₂ * ((1 + ‖w‖ ^ 2)⁻¹ * qM d w))
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME) (hg_bd : ∀ w, |g w| ≤ E w)
    (v : EuclideanSpace ℝ (Fin d)) :
    let f₂₀ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    |∫ vStar, ∫ uω,
        ‖v - vStar‖ ^ γ * symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
        f₁ vStar * f₂ (F v vStar uω) * g (G v vStar uω) ∂sphereSurfaceMeasure d| ≤
      C₁ * C₂ * ∫ vStar, ∫ uω,
        ‖v - vStar‖ ^ γ * symCutoffProfile b (inner ℝ (v - vStar) uω / ‖v - vStar‖) *
          qM d vStar * f₂₀ (F v vStar uω) * E (G v vStar uω) ∂sphereSurfaceMeasure d := by
  intro f₂₀
  obtain ⟨hf2_m, hf2_nn, hf2_le_qM, _⟩ := f2_qM_props d
  have hi := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) hF hG hC₁ hC₂ hME hf₁_m hf₂_m hg_m hf₁_bd
    (fun w ↦ (hf₂_bd w).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hf2_le_qM w)) hC₂))
    (fun w ↦ (hg_bd w).trans (hE_bd w)) v
  have hi_m := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ (measurable_symCutoffProfile b)
    (symCutoffProfile_integrableOn hb) hF hG zero_le_one zero_le_one hME
    (contDiff_qM d).continuous.measurable hf2_m hE_m
    (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
    (fun w ↦ by rw [one_mul]; exact hf2_le_qM w)
    (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w) v
  rw [← integral_prod _ hi, ← integral_prod _ hi_m, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hi_m.const_mul (C₁ * C₂))
      (.of_forall fun p ↦ ?_))
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (symCutoffProfile_nonneg b _)]
  calc ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        |f₁ p.1| * |f₂ (F v p.1 p.2)| * |g (G v p.1 p.2)|
      ≤ ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          (C₁ * qM d p.1) * (C₂ * f₂₀ (F v p.1 p.2)) * E (G v p.1 p.2) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hf₁_bd _)
          (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (symCutoffProfile_nonneg b _)))
          (hf₂_bd _) (abs_nonneg _) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (symCutoffProfile_nonneg b _)) (mul_nonneg hC₁ (qM_pos _).le)))
          (hg_bd _) (abs_nonneg _) ?_
        exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (symCutoffProfile_nonneg b _)) (mul_nonneg hC₁ (qM_pos _).le))
          (mul_nonneg hC₂ (hf2_nn _))
    _ = (C₁ * C₂) * (‖v - p.1‖ ^ γ *
          symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          qM d p.1 * f₂₀ (F v p.1 p.2) * E (G v p.1 p.2)) := by ring

lemma abs_guoKSplit_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f₁ f₂ g E : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ ME : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hME : 0 ≤ ME)
    (hf₁_m : Measurable f₁) (hf₂_m : Measurable f₂)
    (hg_m : Measurable g) (hE_m : Measurable E)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    (hf₂_bd : ∀ w, |f₂ w| ≤ C₂ * ((1 + ‖w‖ ^ 2)⁻¹ * qM d w))
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME) (hg_bd : ∀ w, |g w| ≤ E w)
    (v : EuclideanSpace ℝ (Fin d)) :
    let f₂₀ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    |guoKSplit d γ b f₁ f₂ g v| ≤ C₁ * C₂ *
      (guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ E v +
        guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ E v +
        guoK1Split d γ b (qM d) f₂₀ E v) := by
  intro f₂₀
  obtain ⟨hf2_m, hf2_nn, hf2_le_qM, _⟩ := f2_qM_props d
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hG := abs_postSplit_le hd hγ₀ hγ₁ hb hcontG hcontF
    hC₁ hC₂ hME hf₁_m hf₂_m hg_m hE_m hf₁_bd hf₂_bd hE_nn hE_bd hg_bd v
  have hS := abs_postSplit_le hd hγ₀ hγ₁ hb hcontF hcontG
    hC₁ hC₂ hME hf₁_m hf₂_m hg_m hE_m hf₁_bd hf₂_bd hE_nn hE_bd hg_bd v
  have hK1 : |guoK1Split d γ b f₁ f₂ g v| ≤
      C₁ * C₂ * guoK1Split d γ b (qM d) f₂₀ E v := by
    have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
    have hint_rhs : Integrable
        (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂₀ vStar * E vStar) volume := by
      have hm : AEStronglyMeasurable
          (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂₀ vStar * E vStar) volume :=
        ((((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
          (fun _ ↦ Or.inr hγ₀)).measurable.mul hf2_m).aestronglyMeasurable.mul
          hE_m.aestronglyMeasurable)
      refine ((integrable_poly_mul_qM d 1).const_mul ((1 + ‖v‖) ^ γ * ME)).mono' hm
        (.of_forall fun vStar ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (hf2_nn vStar)) (hE_nn vStar))]
      have hsub : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
        have h1 : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
          have := norm_sub_le v vStar; nlinarith [norm_nonneg v, norm_nonneg vStar]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) h1 hγ₀
      have hpow : (1 + ‖vStar‖) ^ γ ≤ (1 + ‖vStar‖) ^ 1 := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le
          (by linarith [norm_nonneg vStar]) (by norm_num; linarith)
      calc ‖v - vStar‖ ^ γ * f₂₀ vStar * E vStar
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ 1) * qM d vStar * ME := by
            refine mul_le_mul (mul_le_mul
              (hsub.trans (mul_le_mul_of_nonneg_left hpow (by positivity)))
              ((le_abs_self _).trans (hf2_le_qM vStar)) (hf2_nn vStar) (by positivity))
              (hE_bd vStar) (hE_nn vStar)
              (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (qM_pos _).le)
        _ = (1 + ‖v‖) ^ γ * ME * ((1 + ‖vStar‖) ^ 1 * qM d vStar) := by ring
    rw [guoK1Split_def, guoK1Split_def, abs_mul, abs_mul, abs_of_nonneg hcb_nn]
    have hint_abs : |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar| ≤
        C₂ * ∫ vStar, ‖v - vStar‖ ^ γ * f₂₀ vStar * E vStar := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hint_rhs.const_mul C₂)
          (.of_forall fun vStar ↦ ?_))
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      calc ‖v - vStar‖ ^ γ * |f₂ vStar| * |g vStar|
          ≤ ‖v - vStar‖ ^ γ * (C₂ * f₂₀ vStar) * E vStar := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hf₂_bd vStar)
              (Real.rpow_nonneg (norm_nonneg _) _)) (hg_bd vStar) (abs_nonneg _) ?_
            exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (mul_nonneg hC₂ (hf2_nn vStar))
        _ = C₂ * (‖v - vStar‖ ^ γ * f₂₀ vStar * E vStar) := by ring
    calc gradCutoffConst d b * |f₁ v| * |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar|
        ≤ gradCutoffConst d b * (C₁ * qM d v) *
            (C₂ * ∫ vStar, ‖v - vStar‖ ^ γ * f₂₀ vStar * E vStar) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hf₁_bd v) hcb_nn)
            hint_abs (abs_nonneg _) (mul_nonneg hcb_nn (mul_nonneg hC₁ (qM_pos v).le))
      _ = _ := by ring
  rw [guoKSplit_def]
  have htri : |guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v +
      guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v - guoK1Split d γ b f₁ f₂ g v| ≤
      |guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v| +
        |guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v| +
        |guoK1Split d γ b f₁ f₂ g v| := by
    calc |guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v +
          guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v - guoK1Split d γ b f₁ f₂ g v|
        ≤ |guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v +
            guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v| +
            |guoK1Split d γ b f₁ f₂ g v| := abs_sub _ _
      _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
  exact htri.trans (by
    simp only [guoK2GainSplit_def, guoK2StarSplit_def] at hG hS ⊢
    dsimp only [f₂₀] at hG hS ⊢
    linarith [hG, hS, hK1])

private lemma slice_torus_sq_ptwise_bound {T : ℝ} (hT : 0 ≤ T)
    {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_diff : ∀ u ∈ Set.Ioo 0 T, HasDerivAt φ (φ' u) u)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 T))
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    (φ s) ^ 2 ≤ 2 * (φ 0) ^ 2 + 2 * T * ∫ u in Set.Ioc 0 T, (φ' u) ^ 2 := by
  have hφ_cs : ContinuousOn φ (Set.Icc 0 s) := hφ_cont.mono (Set.Icc_subset_Icc_right hs.2)
  have hφ_ds : ∀ u ∈ Set.Ioo 0 s, HasDerivAt φ (φ' u) u := fun u hu ↦
    hφ_diff u ⟨hu.1, hu.2.trans_le hs.2⟩
  have hφ'_ii : IntervalIntegrable φ' volume 0 s :=
    (hφ'_cont.mono (Set.Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hφ_cs hφ_ds hφ'_ii
  have hsq_sub : (φ s) ^ 2 ≤ 2 * (φ 0) ^ 2 + 2 * (∫ u in (0 : ℝ)..s, φ' u) ^ 2 := by
    rw [hftc]; nlinarith [sq_nonneg (φ s - 2 * φ 0)]
  have hcs : (∫ u in (0 : ℝ)..s, φ' u) ^ 2 ≤ s * ∫ u in (0 : ℝ)..s, (φ' u) ^ 2 := by
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2) volume 0 s :=
      intervalIntegrable_const
    have hφ'2_ii : IntervalIntegrable (fun u ↦ (φ' u) ^ 2) volume 0 s :=
      ((hφ'_cont.mono (Set.Icc_subset_Icc_right hs.2)).pow 2).intervalIntegrable_of_Icc hs.1
    have h2 := sq_intervalIntegral_mul_le hs.1
      aestronglyMeasurable_const
      ((hφ'_cont.mono (Set.Icc_subset_Icc_right hs.2)).aestronglyMeasurable
        measurableSet_Icc |>.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
      h1 hφ'2_ii
    have h_abs : |∫ u in (0 : ℝ)..s, φ' u| ≤ ∫ u in (0 : ℝ)..s, |(1 : ℝ) * φ' u| := by
      simpa only [one_mul] using intervalIntegral.abs_integral_le_integral_abs hs.1
    have hsq_abs : (∫ u in (0 : ℝ)..s, φ' u) ^ 2 ≤
        (∫ u in (0 : ℝ)..s, |(1 : ℝ) * φ' u|) ^ 2 := by
      rw [← sq_abs (∫ u in (0 : ℝ)..s, φ' u)]
      exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
    have h1s : ∫ _ in (0 : ℝ)..s, (1 : ℝ) ^ 2 = s := by simp
    exact hsq_abs.trans (h2.trans_eq (by rw [h1s]))
  have h_ioc : ∫ u in (0 : ℝ)..s, (φ' u) ^ 2 ≤ ∫ u in Set.Ioc 0 T, (φ' u) ^ 2 := by
    rw [intervalIntegral.integral_of_le hs.1]
    have h_intT : IntegrableOn (fun u ↦ (φ' u) ^ 2) (Set.Ioc 0 T) volume :=
      (hφ'_cont.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    exact integral_mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs.2) le_rfl)
      (.of_forall fun _ ↦ sq_nonneg _) h_intT
  have hsT : s * ∫ u in (0 : ℝ)..s, (φ' u) ^ 2 ≤ T * ∫ u in Set.Ioc 0 T, (φ' u) ^ 2 :=
    mul_le_mul hs.2 h_ioc (intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _) hT
  linarith [hsq_sub, hcs, hsT]

private lemma uniform_slice_torus_sq_of_rhs {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Rhs_icc : Set.Icc (0 : ℝ) T → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {Rhs_raw : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : ∀ s ∈ Set.Icc (0 : ℝ) T,
      Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f s q.1 q.2))
    (hRhs_cont_icc : Continuous
      (fun r : Set.Icc (0 : ℝ) T × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Rhs_icc r.1 r.2.1 r.2.2))
    (hf_deriv_icc : ∀ y v u (hu : u ∈ Set.Icc (0 : ℝ) T),
      HasDerivWithinAt (fun s ↦ f s y v) (Rhs_icc ⟨u, hu⟩ y v) (Set.Icc (0 : ℝ) T) u)
    (hRhs_eq : ∀ u (_hu : u ∈ Set.Icc (0 : ℝ) T) y v,
      Rhs_raw u y v = Rhs_icc ⟨u, _hu⟩ y v)
    (hf0_mom : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖q.2‖) ^ 4 * (f 0 q.1 q.2) ^ 2) (volume.prod volume))
    (hRhs_st_raw : Integrable
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖r.2.2‖) ^ 2 * (Rhs_raw r.1 r.2.1 r.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume))) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable G ∧ (∀ v, 0 ≤ G v) ∧
      Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G v) volume ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ v,
        ∫ y : UnitAddTorus (Fin d), (f s y v) ^ 2 ≤ G v := by
  let Rhs : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun u y v ↦ Rhs_icc (Set.projIcc 0 T hT u) y v
  have hRhs_cont : Continuous
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Rhs r.1 r.2.1 r.2.2) :=
    hRhs_cont_icc.comp
      ((continuous_projIcc (h := hT) |>.comp continuous_fst).prodMk continuous_snd)
  have hf_deriv : ∀ y v u, u ∈ Set.Icc (0 : ℝ) T →
      HasDerivWithinAt (fun s ↦ f s y v) (Rhs u y v) (Set.Icc (0 : ℝ) T) u :=
    fun y v u hu ↦ by
    dsimp only [Rhs]; rw [Set.projIcc_of_mem hT hu]
    exact hf_deriv_icc y v u hu
  have hRhs_st : Integrable
      (fun r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        (1 + ‖r.2.2‖) ^ 2 * (Rhs r.1 r.2.1 r.2.2) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)) := by
    refine hRhs_st_raw.congr ?_
    have hmem : ∀ᵐ (r : ℝ × (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))
        ∂((volume.restrict (Set.Ioc 0 T)).prod (volume.prod volume)),
        r.1 ∈ Set.Ioc (0 : ℝ) T := by
      have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ :
          Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d)))) :=
        measurableSet_Ioc.prod MeasurableSet.univ
      have h1 : ∀ᵐ r ∂(((volume : Measure ℝ).prod (volume.prod volume)).restrict
          (Set.Ioc (0 : ℝ) T ×ˢ (Set.univ :
            Set (UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d))))),
          r.1 ∈ Set.Ioc (0 : ℝ) T := by
        filter_upwards [ae_restrict_mem hmeas] with r hr
        exact hr.1
      rwa [← Measure.prod_restrict, Measure.restrict_univ] at h1
    filter_upwards [hmem] with r hr
    have hu : r.1 ∈ Set.Icc (0 : ℝ) T := ⟨hr.1.le, hr.2⟩
    dsimp only [Rhs]
    rw [Set.projIcc_of_mem hT hu, hRhs_eq r.1 hu r.2.1 r.2.2]
  let I₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ∫ y : UnitAddTorus (Fin d), (f 0 y v) ^ 2
  let I_r : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ∫ p : ℝ × UnitAddTorus (Fin d), (Rhs p.1 p.2 v) ^ 2
      ∂((volume.restrict (Set.Ioc 0 T)).prod volume)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ 2 * I₀ v + 2 * T * I_r v
  have h0_cont : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (f 0 q.1 q.2) ^ 2) := (hf_cont 0 ⟨le_rfl, hT⟩).pow 2
  have h0_sm : StronglyMeasurable
      (Function.uncurry fun (v : EuclideanSpace ℝ (Fin d)) (y : UnitAddTorus (Fin d)) ↦
        (f 0 y v) ^ 2) :=
    (h0_cont.comp continuous_swap).stronglyMeasurable
  have hI0_m : Measurable I₀ := h0_sm.integral_prod_right.measurable
  have hr_cont' : Continuous
      (fun p : (ℝ × UnitAddTorus (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        (Rhs p.1.1 p.1.2 p.2) ^ 2) :=
    (hRhs_cont.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).pow 2
  have hr_sm : StronglyMeasurable
      (Function.uncurry fun (v : EuclideanSpace ℝ (Fin d))
          (p : ℝ × UnitAddTorus (Fin d)) ↦ (Rhs p.1 p.2 v) ^ 2) :=
    (hr_cont'.comp continuous_swap).stronglyMeasurable
  have hIr_m : Measurable I_r := hr_sm.integral_prod_right.measurable
  have hG_m : Measurable G := (hI0_m.const_mul 2).add (hIr_m.const_mul (2 * T))
  have hG_nn : ∀ v, 0 ≤ G v := fun v ↦ by
    have h1 : 0 ≤ I₀ v := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ I_r v := integral_nonneg fun _ ↦ sq_nonneg _
    dsimp only [G]; positivity
  have hI0_w_int : Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * I₀ v) volume := by
    have hw_int : Integrable (fun v ↦ ∫ y : UnitAddTorus (Fin d),
        (1 + ‖v‖) ^ 4 * (f 0 y v) ^ 2) volume := hf0_mom.integral_prod_right
    have hm : AEStronglyMeasurable (fun v ↦ (1 + ‖v‖) ^ 2 * I₀ v) volume :=
      (((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable.mul
        hI0_m.aestronglyMeasurable)
    refine hw_int.mono' hm (.of_forall fun v ↦ ?_)
    have hI0_nn : 0 ≤ I₀ v := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hI0_nn)]
    dsimp only [I₀]; rw [← integral_const_mul]
    have hy_cont : Continuous (fun y : UnitAddTorus (Fin d) ↦ (f 0 y v) ^ 2) :=
      h0_cont.comp (continuous_id.prodMk continuous_const)
    have hy0_int : Integrable (fun y : UnitAddTorus (Fin d) ↦
        (1 + ‖v‖) ^ 2 * (f 0 y v) ^ 2) volume :=
      (continuous_const.mul hy_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hy4_int : Integrable (fun y : UnitAddTorus (Fin d) ↦
        (1 + ‖v‖) ^ 4 * (f 0 y v) ^ 2) volume :=
      (continuous_const.mul hy_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine integral_mono hy0_int hy4_int fun y ↦ ?_
    have h24 : (1 + ‖v‖) ^ 2 ≤ (1 + ‖v‖) ^ 4 :=
      pow_le_pow_right₀ (by linarith [norm_nonneg v]) (by norm_num)
    exact mul_le_mul_of_nonneg_right h24 (sq_nonneg _)
  have hIr_w_int : Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * I_r v) volume := by
    let μ_st := (volume.restrict (Set.Ioc 0 T)).prod (volume : Measure (UnitAddTorus (Fin d)))
    have hmp := measurePreserving_prodAssoc (volume.restrict (Set.Ioc 0 T))
      (volume : Measure (UnitAddTorus (Fin d))) (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hst_int : Integrable
        (fun p : (ℝ × UnitAddTorus (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖p.2‖) ^ 2 * (Rhs p.1.1 p.1.2 p.2) ^ 2) (μ_st.prod volume) :=
      (hmp.integrable_comp_emb (MeasurableEquiv.prodAssoc.measurableEmbedding)).mpr hRhs_st
    refine hst_int.integral_prod_right.congr (.of_forall fun v ↦ ?_)
    dsimp only [I_r]; rw [← integral_const_mul]
  have hG_w_int : Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G v) volume := by
    have heq : (fun v ↦ (1 + ‖v‖) ^ 2 * G v) =
        fun v ↦ 2 * ((1 + ‖v‖) ^ 2 * I₀ v) + (2 * T) * ((1 + ‖v‖) ^ 2 * I_r v) := by
      ext v; dsimp only [G]; ring
    rw [heq]; exact (hI0_w_int.const_mul 2).add (hIr_w_int.const_mul (2 * T))
  refine ⟨G, hG_m, hG_nn, hG_w_int, fun s hs v ↦ ?_⟩
  have hpt : ∀ y : UnitAddTorus (Fin d), (f s y v) ^ 2 ≤
      2 * (f 0 y v) ^ 2 + 2 * T * ∫ u in Set.Ioc 0 T, (Rhs u y v) ^ 2 := fun y ↦
    slice_torus_sq_ptwise_bound hT
      (fun u hu ↦ (hf_deriv y v u hu).continuousWithinAt)
      (fun u hu ↦ (hf_deriv y v u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
      ((hRhs_cont.comp (continuous_id.prodMk (continuous_const (y := (y, v))))).continuousOn) hs
  have hs_y_int : Integrable (fun y : UnitAddTorus (Fin d) ↦ (f s y v) ^ 2) volume :=
    (((hf_cont s hs).comp
      (continuous_id.prodMk continuous_const)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h0_y_int : Integrable (fun y : UnitAddTorus (Fin d) ↦ (f 0 y v) ^ 2) volume :=
    (h0_cont.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr_uy_int : Integrable (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Rhs p.1 p.2 v) ^ 2)
      ((volume.restrict (Set.Ioc 0 T)).prod volume) := by
    have hc : Continuous (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Rhs p.1 p.2 v) ^ 2) :=
      (hRhs_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).pow 2
    have hIoc_int : IntegrableOn (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Rhs p.1 p.2 v) ^ 2)
        (Set.Ioc (0 : ℝ) T ×ˢ Set.univ) (volume.prod volume) :=
      (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Subset.rfl)
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hIoc_int
    exact hIoc_int
  have hy_r_int : Integrable
      (fun y : UnitAddTorus (Fin d) ↦ ∫ u in Set.Ioc 0 T, (Rhs u y v) ^ 2) volume :=
    hr_uy_int.integral_prod_right
  have h_rhs_y_int : Integrable (fun y : UnitAddTorus (Fin d) ↦
      2 * (f 0 y v) ^ 2 + 2 * T * ∫ u in Set.Ioc 0 T, (Rhs u y v) ^ 2) volume :=
    (h0_y_int.const_mul 2).add (hy_r_int.const_mul (2 * T))
  have hmono := integral_mono hs_y_int h_rhs_y_int hpt
  have hir_eq : (∫ a : UnitAddTorus (Fin d), ∫ u in Set.Ioc 0 T, (Rhs u a v) ^ 2) = I_r v :=
    (integral_prod_symm
      (fun p : ℝ × UnitAddTorus (Fin d) ↦ (Rhs p.1 p.2 v) ^ 2) hr_uy_int).symm
  rw [integral_add (h0_y_int.const_mul 2) (hy_r_int.const_mul (2 * T)),
    integral_const_mul, integral_const_mul, hir_eq] at hmono
  exact hmono

private lemma uniform_slice_torus_sq_envelope {d M : ℕ} (hd : 2 ≤ d)
    (hM : d + 2 ≤ M) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {C_HM : ℝ} (hCHM : 0 ≤ C_HM) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (hh_deriv : ∀ α' β' : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α' β' (h s) x v)
        (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) T) t)
    (hh_nu_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s))
    (hh_nu_int : IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    (hh_hm : ∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM)
    (hh0_mom : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h 0) q.1 q.2) ^ 2)
        (volume.prod volume))
    {α'' β'' : Fin d → ℕ} (hαβ : ∑ i, α'' i + ∑ i, β'' i + 1 ≤ M) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable G ∧ (∀ v, 0 ≤ G v) ∧
      Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G v) volume ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ v,
        ∫ y : UnitAddTorus (Fin d), (phasePartialDeriv α'' β'' (h s) y v) ^ 2 ≤ G v := by
  have hαβM : (α'', β'') ∈ phaseMultiIndices d M :=
    mem_phaseMultiIndices.mpr (by dsimp only; omega)
  have hRhs_st := spacetime_weighted_pde_rhs_integrable hd hM hγ₀ hγ₁ hb hR hCHM hT
    hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_mom hαβ
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  have hDF_rhs := isDuhamelForcing_guoPdeRhs hd hγ₀ hγ₁ hb hth_m hth_bd hh hh_fin hh_bd
  have hf_cont : ∀ s ∈ Set.Icc (0 : ℝ) T, Continuous
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        phasePartialDeriv α'' β'' (h s) q.1 q.2) := fun s hs ↦
    (hh.cont_deriv α'' β'').comp
      ((continuous_const (y := (⟨s, hs⟩ : Set.Icc (0 : ℝ) T))).prodMk continuous_id)
  exact uniform_slice_torus_sq_of_rhs hT
    (f := fun s y v ↦ phasePartialDeriv α'' β'' (h s) y v)
    (Rhs_icc := fun t y v ↦
      phasePartialDeriv α'' β'' (guoPdeRhs d γ b (thetaR γ R) (h t.1)) y v)
    (Rhs_raw := fun u y v ↦
      phasePartialDeriv α'' β''
        (guoPdeRhs d γ b (thetaR γ R) (h (Set.projIcc 0 T hT u).1)) y v)
    hf_cont (hDF_rhs.cont_deriv α'' β'')
    (fun y v u hu ↦ hh_deriv α'' β'' u hu y v)
    (fun u hu y v ↦ by rw [Set.projIcc_of_mem hT hu])
    (hh0_mom (α'', β'') hαβM) hRhs_st

private lemma uniform_deriv_envelope {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (hh_deriv : ∀ α' β' : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α' β' (h s) x v)
        (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) T) t)
    (hh_apriori : ∀ M : ℕ, d + 2 ≤ M → ∃ C_HM : ℝ, 0 ≤ C_HM ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s)) ∧
      IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    (hh0_mom : ∀ α' β' : Fin d → ℕ,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α' β' (h 0) q.1 q.2) ^ 2)
        (volume.prod volume))
    (k : ℕ) :
    ∃ E : EuclideanSpace ℝ (Fin d) → ℝ, ∃ ME : ℝ,
      0 ≤ ME ∧ Measurable E ∧ (∀ w, 0 ≤ E w) ∧ (∀ w, E w ≤ ME) ∧
      Integrable (fun w ↦ (1 + ‖w‖) ^ 2 * (E w) ^ 2) volume ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k →
          ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ E v := by
  let M : ℕ := max (d + 2) (k + (d / 2 + 1) + 1)
  have hM_ge : d + 2 ≤ M := le_max_left _ _
  obtain ⟨C_HM, hCHM, hh_hm, hh_nu_ae, hh_nu_int⟩ := hh_apriori M hM_ge
  obtain ⟨C_bd, hC_bd_nn, hbd_all⟩ := hh_bd k
  have hh0_M : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h 0) q.1 q.2) ^ 2)
        (volume.prod volume) := fun p _ ↦ hh0_mom p.1 p.2
  have hex₀ : ∀ p ∈ phaseMultiIndices d k, ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable G ∧ (∀ v, 0 ≤ G v) ∧
      Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G v) volume ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ v,
        ∫ y : UnitAddTorus (Fin d), (phasePartialDeriv p.1 p.2 (h s) y v) ^ 2 ≤ G v :=
    fun p hp ↦ by
      have hp_le : ∑ i, p.1 i + ∑ i, p.2 i + 1 ≤ M := by
        have := mem_phaseMultiIndices.mp hp; omega
      exact uniform_slice_torus_sq_envelope hd hM_ge hγ₀ hγ₁ hb hR hCHM hT
        hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_M hp_le
  have hex₁ : ∀ p ∈ phaseMultiIndices d k, ∀ j : Fin d,
      ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
        Measurable G ∧ (∀ v, 0 ≤ G v) ∧
        Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G v) volume ∧
        ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ v,
          ∫ y : UnitAddTorus (Fin d),
            (phasePartialDeriv (p.1 + (d / 2 + 1) • Pi.single j 1) p.2 (h s) y v) ^ 2 ≤
              G v :=
    fun p hp j ↦ by
      have hp_le : ∑ i, (p.1 + (d / 2 + 1) • Pi.single j 1 : Fin d → ℕ) i +
          ∑ i, p.2 i + 1 ≤ M := by
        have hpk := mem_phaseMultiIndices.mp hp
        have hsj : ∑ i, (p.1 + (d / 2 + 1) • Pi.single j 1 : Fin d → ℕ) i =
            ∑ i, p.1 i + (d / 2 + 1) := by
          have : (fun i : Fin d ↦ (p.1 + (d / 2 + 1) • Pi.single j 1 : Fin d → ℕ) i) =
              fun i ↦ p.1 i + (d / 2 + 1) * (Pi.single j 1 : Fin d → ℕ) i := rfl
          rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
        rw [hsj]; omega
      exact uniform_slice_torus_sq_envelope hd hM_ge hγ₀ hγ₁ hb hR hCHM hT
        hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_M hp_le
  classical
  choose G₀ hG₀_m hG₀_nn hG₀_int hG₀_bd using hex₀
  choose G₁ hG₁_m hG₁_nn hG₁_int hG₁_bd using hex₁
  let G_p : ((Fin d → ℕ) × (Fin d → ℕ)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p v ↦
      if hp : p ∈ phaseMultiIndices d k then
        torusSobolevConst d * (G₀ p hp v + ∑ j : Fin d, G₁ p hp j v)
      else 0
  let G_raw : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ∑ p ∈ phaseMultiIndices d k, G_p p v
  let G_all : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ min (C_bd ^ 2) (G_raw v)
  let E : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ Real.sqrt (G_all v)
  have hGp_m : ∀ p, Measurable (G_p p) := fun p ↦ by
    dsimp only [G_p]; split_ifs with hp
    · exact ((hG₀_m p hp).add (Finset.measurable_sum _ fun j _ ↦ hG₁_m p hp j)).const_mul _
    · exact measurable_const
  have hGp_nn : ∀ p v, 0 ≤ G_p p v := fun p v ↦ by
    dsimp only [G_p]; split_ifs with hp
    · exact mul_nonneg (torusSobolevConst_pos d).le
        (add_nonneg (hG₀_nn p hp v) (Finset.sum_nonneg fun j _ ↦ hG₁_nn p hp j v))
    · exact le_rfl
  have hGp_int : ∀ p, Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G_p p v) volume := fun p ↦ by
    dsimp only [G_p]; split_ifs with hp
    · have heq : (fun v ↦ (1 + ‖v‖) ^ 2 * (torusSobolevConst d *
          (G₀ p hp v + ∑ j : Fin d, G₁ p hp j v))) =
          fun v ↦ torusSobolevConst d * ((1 + ‖v‖) ^ 2 * G₀ p hp v +
            ∑ j : Fin d, (1 + ‖v‖) ^ 2 * G₁ p hp j v) := by
        ext v
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        simp only [mul_left_comm ((1 + ‖v‖) ^ 2) (torusSobolevConst d)]
        rw [← Finset.mul_sum, ← mul_add]
      rw [heq]
      exact ((hG₀_int p hp).add
        (integrable_finset_sum_macro Finset.univ fun j _ ↦ hG₁_int p hp j)).const_mul _
    · simp
  have hGraw_m : Measurable G_raw := Finset.measurable_sum _ fun p _ ↦ hGp_m p
  have hGraw_nn : ∀ v, 0 ≤ G_raw v := fun v ↦ Finset.sum_nonneg fun p _ ↦ hGp_nn p v
  have hGraw_int : Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * G_raw v) volume := by
    have heq : (fun v ↦ (1 + ‖v‖) ^ 2 * G_raw v) =
        fun v ↦ ∑ p ∈ phaseMultiIndices d k, (1 + ‖v‖) ^ 2 * G_p p v := by
      ext v; dsimp only [G_raw]; rw [Finset.mul_sum]
    rw [heq]
    exact integrable_finset_sum_macro (phaseMultiIndices d k) fun p _ ↦ hGp_int p
  have hGall_m : Measurable G_all := measurable_const.min hGraw_m
  have hGall_nn : ∀ v, 0 ≤ G_all v := fun v ↦ le_min (sq_nonneg _) (hGraw_nn v)
  have hE_m : Measurable E := hGall_m.sqrt
  have hE_nn : ∀ v, 0 ≤ E v := fun v ↦ Real.sqrt_nonneg _
  have hE_bd : ∀ v, E v ≤ C_bd := fun v ↦ by
    dsimp only [E, G_all]
    exact (Real.sqrt_le_sqrt (min_le_left _ _)).trans_eq (Real.sqrt_sq hC_bd_nn)
  have hE_l2 : Integrable (fun v ↦ (1 + ‖v‖) ^ 2 * (E v) ^ 2) volume := by
    have heq : (fun v ↦ (1 + ‖v‖) ^ 2 * (E v) ^ 2) =
        fun v ↦ (1 + ‖v‖) ^ 2 * G_all v := by
      ext v; dsimp only [E]; rw [Real.sq_sqrt (hGall_nn v)]
    rw [heq]
    refine hGraw_int.mono' (((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable.mul
      hGall_m.aestronglyMeasurable) (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hGall_nn v))]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)
  refine ⟨E, C_bd, hC_bd_nn, hE_m, hE_nn, hE_bd, hE_l2, fun s hs α' β' hαβ' x v ↦ ?_⟩
  have hp_mem : (α', β') ∈ phaseMultiIndices d k := mem_phaseMultiIndices.mpr hαβ'
  have h_bd_sq : (phasePartialDeriv α' β' (h s) x v) ^ 2 ≤ C_bd ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd_all s hs α' β' hαβ' x v) 2
  have h_emb := sq_apply_le_torus_integral
    (IsPhaseSmooth.phasePartialDeriv_smooth (k := d / 2 + 1) α' β'
      (hh.smooth s hs).of_infty) x v
  have h_it : ∀ j : Fin d, (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α' β' (h s)) =
      phasePartialDeriv (α' + (d / 2 + 1) • Pi.single j 1) β' (h s) := fun j ↦
    iterate_torusDeriv_phasePartialDeriv α' β' j (d / 2 + 1) ((hh.smooth s hs).of_infty)
  have h_tor_le : torusSobolevConst d *
      ((∫ y : UnitAddTorus (Fin d), (phasePartialDeriv α' β' (h s) y v) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d),
          ((torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α' β' (h s)) y v) ^ 2) ≤
      G_p (α', β') v := by
    dsimp only [G_p]
    split_ifs
    refine mul_le_mul_of_nonneg_left (add_le_add (hG₀_bd (α', β') hp_mem s hs v)
      (Finset.sum_le_sum fun j _ ↦ ?_)) (torusSobolevConst_pos d).le
    rw [h_it j]
    exact hG₁_bd (α', β') hp_mem j s hs v
  have h_raw_le : (phasePartialDeriv α' β' (h s) x v) ^ 2 ≤ G_raw v :=
    h_emb.trans (h_tor_le.trans (Finset.single_le_sum (fun q _ ↦ hGp_nn q v) hp_mem))
  have h_all_le : (phasePartialDeriv α' β' (h s) x v) ^ 2 ≤ G_all v :=
    le_min h_bd_sq h_raw_le
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h_all_le

private lemma deriv_and_dom_of_duhamel_pde {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (hh_deriv : ∀ α' β' : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α' β' (h s) x v)
        (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) T) t)
    (hh_apriori : ∀ M : ℕ, d + 2 ≤ M → ∃ C_HM : ℝ, 0 ≤ C_HM ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s)) ∧
      IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    (hh0_mom : ∀ α' β' : Fin d → ℕ,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α' β' (h 0) q.1 q.2) ^ 2)
        (volume.prod volume))
    (α β : Fin d → ℕ) :
    ∃ M : EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable (fun v ↦ (M v) ^ 2) volume ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ x v,
        |phasePartialDeriv α β (h s) x v| ≤ M v ∧
        |phasePartialDeriv α β (guoPdeRhs d γ b (thetaR γ R) (h s)) x v| ≤ M v := by
  let k : ℕ := ∑ i, α i + ∑ i, β i + 1
  obtain ⟨E, ME, hME, hE_m, hE_nn, hE_bd, hE_w_l2, hE_dom⟩ := uniform_deriv_envelope
    hd hγ₀ hγ₁ hb hR hT hh hh_fin hh_bd hh_deriv hh_apriori hh0_mom k
  have hE_sq : Integrable (fun v ↦ (E v) ^ 2) volume := by
    refine hE_w_l2.mono' (hE_m.pow_const 2).aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg v]))
  have hth_m : Measurable (thetaR (d := d) γ R) := measurable_thetaR γ R
  have hth_bd : ∀ w, |thetaR (d := d) γ R w| ≤ (1 : ℝ) := fun w ↦ by
    rw [abs_of_nonneg (thetaR_nonneg γ R w)]; exact thetaR_le_one hγ₀ R w
  obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbdν⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le hν₀ hν₀₁
  have hν_le1 : ∀ v : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖) := fun v ↦ by
    have hpow : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ ((1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) (by norm_num; linarith)
    rw [Real.rpow_natCast, pow_one] at hpow
    exact (hbdν v).2.trans (mul_le_mul_of_nonneg_left hpow hν₁_pos.le)
  obtain ⟨S, c, hS_lt, hS_eq⟩ := phasePartialDeriv_velFun_mul (d := d) α β
  choose C_ν hCν_nn hCν_bd using fun p : (Fin d → ℕ) × (Fin d → ℕ) ↦
    exists_velOnlyMultiDeriv_guoCollisionFreq_le hd hγ₀ hγ₁ hb p.1
  obtain ⟨L_K, hLK_lt, hLK_eq⟩ := exists_multiDeriv_guoKSplit hd hγ₀ hγ₁ hb β
  choose C_f hCf_nn hCf_bd using fun q : Fin d → ℕ ↦
    exists_velOnlyMultiDeriv_sqrtM_f2_maj (d := d) q
  have hCf_qM : ∀ q w,
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
        C_f q * qM d w := fun q w ↦ by
    refine (hCf_bd q w).trans (mul_le_mul_of_nonneg_left ?_ (hCf_nn q))
    have hpos : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    calc (1 + ‖w‖ ^ 2)⁻¹ * qM d w ≤ 1 * qM d w :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hpos) (qM_pos w).le
      _ = qM d w := one_mul _
  let f₂₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
  let K2G : EuclideanSpace ℝ (Fin d) → ℝ :=
    guoK2GainSplit d γ (symCutoffProfile b) (qM d) f₂₀ E
  let K2S : EuclideanSpace ℝ (Fin d) → ℝ :=
    guoK2StarSplit d γ (symCutoffProfile b) (qM d) f₂₀ E
  let K1S : EuclideanSpace ℝ (Fin d) → ℝ :=
    guoK1Split d γ b (qM d) f₂₀ E
  let Econst : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ E w
  let G_gain : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (gainShiftA d) (gainShiftB d) (qM d) Econst Econst 0 v
  let G_loss : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (lossShiftA d) (lossShiftB d) (qM d) Econst Econst 0 v
  have hK2G_l2 := integrable_sq_guoK2GainSplit_qM_maj_of_weighted_l2 hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (symCutoffProfile_nonneg b) (symCutoffProfile_neg b)
    (symCutoffProfile_integrableOn hb) hME hE_m hE_nn hE_bd hE_w_l2
  have hK2S_l2 := integrable_sq_guoK2StarSplit_qM_maj_of_weighted_l2 hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (symCutoffProfile_nonneg b)
    (symCutoffProfile_integrableOn hb) hME hE_m hE_nn hE_bd hE_w_l2
  have hK1S_l2 := integrable_sq_guoK1Split_qM_maj_of_weighted_l2 hd hγ₀ hγ₁ hb
    hME hE_m hE_nn hE_bd hE_w_l2
  have hGg_l2 := integrable_sq_guoGammaPhaseShiftOp_gain_of_weighted_l2 hd hγ₀ hγ₁ hb hR
    zero_le_one (contDiff_qM d).continuous.measurable
    (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
    hME hE_m hE_nn hE_bd hE_sq
  have hGl_l2 := integrable_sq_guoGammaPhaseShiftOp_loss_of_weighted_l2 hd hγ₀ hb hR
    zero_le_one (contDiff_qM d).continuous.measurable
    (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hE_m hE_sq
  have hK2G_nn : ∀ v, 0 ≤ K2G v := fun v ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (qM_pos _).le)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) (hE_nn _)
  have hK2S_nn : ∀ v, 0 ≤ K2S v := fun v ↦
    integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (symCutoffProfile_nonneg b _)) (qM_pos _).le)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) (hE_nn _)
  have hK1S_nn : ∀ v, 0 ≤ K1S v := fun v ↦
    mul_nonneg (mul_nonneg (gradCutoffConst_pos hd hb).le (qM_pos v).le)
      (integral_nonneg fun _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos _).le)) (hE_nn _))
  have hGg_nn : ∀ v, 0 ≤ G_gain v := fun v ↦ integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (thetaR_nonneg γ R _))
      (mul_nonneg (mul_nonneg (qM_pos _).le (hE_nn _)) (hE_nn _))
  have hGl_nn : ∀ v, 0 ≤ G_loss v := fun v ↦ integral_nonneg fun _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (symCutoffProfile_nonneg b _)) (thetaR_nonneg γ R _))
      (mul_nonneg (mul_nonneg (qM_pos _).le (hE_nn _)) (hE_nn _))
  have aem_of_sq_nn : ∀ {F : EuclideanSpace ℝ (Fin d) → ℝ}, (∀ v, 0 ≤ F v) →
      Integrable (fun v ↦ (F v) ^ 2) volume → AEStronglyMeasurable F volume :=
    fun hnn hsq ↦ (Real.continuous_sqrt.comp_aestronglyMeasurable
      hsq.aestronglyMeasurable).congr (.of_forall fun v ↦ Real.sqrt_sq (hnn v))
  have hL_gam_ex : ∀ (hm : 1 ≤ ∑ i, α i + ∑ i, β i),
      ∃ L_g : List ((Fin d → ℕ) ×
          ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
        (∀ t ∈ L_g, t.2.1.1 + t.2.2.1 = α ∧ t.1 + t.2.1.2 + t.2.2.2 = β ∧
          ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
          ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) ∧
        ∀ {g h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ},
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) g →
          HasPhaseBoundedDerivs d (2 * (∑ i, α i + ∑ i, β i + 1)) h →
          ∀ x v,
            phasePartialDeriv α β
                (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (g y) (h y) w) x v =
              guoGammaWith d γ b (thetaR γ R) (phasePartialDeriv α β g x) (h x) v +
              guoGammaWith d γ b (thetaR γ R) (g x) (phasePartialDeriv α β h x) v +
              (1 / 2 : ℝ) * ((L_g.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 g)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 h) x v).sum +
              (L_g.map fun t ↦
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 h)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 g) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 h)
                  (phasePartialDeriv t.2.2.1 t.2.2.2 g) x v).sum) := fun hm ↦ by
    obtain ⟨L_g, hLg1, hLg2⟩ := exists_phasePartialDeriv_guoGammaWith (d := d) α β hm
    exact ⟨L_g, hLg1, fun hg hh_b x v ↦ hLg2 hd hγ₀ hγ₁ hb hth_m hth_bd hg hh_b x v⟩
  let L_gam : List ((Fin d → ℕ) ×
      ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))) :=
    if hm : 1 ≤ ∑ i, α i + ∑ i, β i then (hL_gam_ex hm).choose else []
  let C_lin : ℝ := 1 + (d : ℝ) + (∑ i : Fin d, (β i : ℝ)) +
    ν₁ + ∑ p ∈ S, |c p| * C_ν p * ν₁
  let C_K : ℝ := C_f 0 * C_f 0 + (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum
  let C_gam : ℝ := 2 + (L_gam.map fun t ↦ C_f t.1).sum
  let M_dom : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    C_lin * ((1 + ‖v‖) * E v) + C_K * (K2G v + K2S v + K1S v) +
      C_gam * (G_gain v + G_loss v)
  have hC_lin_ge : 1 ≤ C_lin := by
    have hs : 0 ≤ ∑ p ∈ S, |c p| * C_ν p * ν₁ :=
      Finset.sum_nonneg fun p _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (hCν_nn p)) hν₁_pos.le
    have hb : 0 ≤ ∑ i : Fin d, (β i : ℝ) := Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _
    dsimp only [C_lin]; linarith
  have hC_K_nn : 0 ≤ C_K :=
    add_nonneg (mul_nonneg (hCf_nn 0) (hCf_nn 0))
      (List.sum_nonneg fun _ hx ↦ by
        obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
        exact mul_nonneg (hCf_nn t.1) (hCf_nn t.2.1))
  have hC_gam_nn : 0 ≤ C_gam :=
    add_nonneg (by norm_num) (List.sum_nonneg fun _ hx ↦ by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx; exact hCf_nn t.1)
  have hM_int : Integrable (fun v ↦ (M_dom v) ^ 2) volume := by
    have h1_aem : AEStronglyMeasurable (fun v ↦ (1 + ‖v‖) * E v) volume :=
      (continuous_const.add continuous_norm).aestronglyMeasurable.mul
        hE_m.aestronglyMeasurable
    have h1_sq : Integrable (fun v ↦ ((1 + ‖v‖) * E v) ^ 2) volume := by
      simpa only [mul_pow] using hE_w_l2
    have hK_aem : AEStronglyMeasurable (fun v ↦ K2G v + K2S v + K1S v) volume :=
      ((aem_of_sq_nn hK2G_nn hK2G_l2).add (aem_of_sq_nn hK2S_nn hK2S_l2)).add
        (aem_of_sq_nn hK1S_nn hK1S_l2)
    have hG_aem : AEStronglyMeasurable (fun v ↦ G_gain v + G_loss v) volume :=
      (aem_of_sq_nn hGg_nn hGg_l2).add (aem_of_sq_nn hGl_nn hGl_l2)
    have hm_sq : AEStronglyMeasurable (fun v ↦ (M_dom v) ^ 2) volume :=
      (((h1_aem.const_mul C_lin).add (hK_aem.const_mul C_K)).add
        (hG_aem.const_mul C_gam)).pow 2
    have hdom_int : Integrable (fun v ↦
        3 * C_lin ^ 2 * ((1 + ‖v‖) * E v) ^ 2 +
        9 * C_K ^ 2 * ((K2G v) ^ 2 + (K2S v) ^ 2 + (K1S v) ^ 2) +
        6 * C_gam ^ 2 * ((G_gain v) ^ 2 + (G_loss v) ^ 2)) volume :=
      ((h1_sq.const_mul _).add (((hK2G_l2.add hK2S_l2).add hK1S_l2).const_mul _)).add
        ((hGg_l2.add hGl_l2).const_mul _)
    refine hdom_int.mono' hm_sq (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [M_dom]
    have ha3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) :=
      fun a b c ↦ by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have ha2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
      fun a b ↦ by nlinarith [sq_nonneg (a - b)]
    have hm3 := ha3 (C_lin * ((1 + ‖v‖) * E v)) (C_K * (K2G v + K2S v + K1S v))
      (C_gam * (G_gain v + G_loss v))
    have hk3 := ha3 (K2G v) (K2S v) (K1S v)
    have hg2 := ha2 (G_gain v) (G_loss v)
    have hk_sq : (C_K * (K2G v + K2S v + K1S v)) ^ 2 ≤
        3 * C_K ^ 2 * ((K2G v) ^ 2 + (K2S v) ^ 2 + (K1S v) ^ 2) := by
      rw [mul_pow]
      calc C_K ^ 2 * (K2G v + K2S v + K1S v) ^ 2
          ≤ C_K ^ 2 * (3 * ((K2G v) ^ 2 + (K2S v) ^ 2 + (K1S v) ^ 2)) :=
            mul_le_mul_of_nonneg_left hk3 (sq_nonneg _)
        _ = _ := by ring
    have hg_sq : (C_gam * (G_gain v + G_loss v)) ^ 2 ≤
        2 * C_gam ^ 2 * ((G_gain v) ^ 2 + (G_loss v) ^ 2) := by
      rw [mul_pow]
      calc C_gam ^ 2 * (G_gain v + G_loss v) ^ 2
          ≤ C_gam ^ 2 * (2 * ((G_gain v) ^ 2 + (G_loss v) ^ 2)) :=
            mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
        _ = _ := by ring
    have hlin_sq : (C_lin * ((1 + ‖v‖) * E v)) ^ 2 =
        C_lin ^ 2 * ((1 + ‖v‖) * E v) ^ 2 := mul_pow _ _ _
    linarith [hm3, hk_sq, hg_sq, hlin_sq]
  refine ⟨M_dom, hM_int, fun s hs x v ↦ ?_⟩
  have h_hs_dom : |phasePartialDeriv α β (h s) x v| ≤ M_dom v := by
    have hle : |phasePartialDeriv α β (h s) x v| ≤ E v :=
      hE_dom s hs α β (by omega) x v
    have h1e : E v ≤ (1 + ‖v‖) * E v :=
      le_mul_of_one_le_left (hE_nn v) (by linarith [norm_nonneg v])
    have hce : (1 + ‖v‖) * E v ≤ C_lin * ((1 + ‖v‖) * E v) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith [norm_nonneg v]) (hE_nn v)) hC_lin_ge
    have hk_nn : 0 ≤ C_K * (K2G v + K2S v + K1S v) :=
      mul_nonneg hC_K_nn (add_nonneg (add_nonneg (hK2G_nn v) (hK2S_nn v)) (hK1S_nn v))
    have hg_nn : 0 ≤ C_gam * (G_gain v + G_loss v) :=
      mul_nonneg hC_gam_nn (add_nonneg (hGg_nn v) (hGl_nn v))
    dsimp only [M_dom]; linarith
  refine ⟨h_hs_dom, ?_⟩
  have hsm_s := hh.smooth s hs
  have hfin_s := hh_fin s hs
  have hbdd_s : ∀ m : ℕ, HasPhaseBoundedDerivs d m (h s) :=
    fun m ↦ hasPhaseBoundedDerivs_of_infty hsm_s hfin_s m
  have hpde := congrFun (congrFun (phasePartialDeriv_guoPdeRhs_eq hd hγ₀ hγ₁ hb hth_m hth_bd
    α β hsm_s hbdd_s) x) v
  have htr_pt := congrFun (congrFun (phasePartialDeriv_transportOp α β hsm_s.of_infty) x) v
  have htr_sum : transportOp (phasePartialDeriv α β (h s)) x v =
      ∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (h s) x v := by
    rw [transportOp_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← phasePartialDeriv_add_single_left_sharp α β i hsm_s.of_infty]
  have htr_bd : |phasePartialDeriv α β (transportOp (h s)) x v| ≤
      ((d : ℝ) + ∑ i : Fin d, (β i : ℝ)) * ((1 + ‖v‖) * E v) := by
    rw [htr_pt, htr_sum]
    have h1 : |∑ i : Fin d, v i * phasePartialDeriv (α + Pi.single i 1) β (h s) x v| ≤
        (d : ℝ) * ((1 + ‖v‖) * E v) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin d, |v i * phasePartialDeriv (α + Pi.single i 1) β (h s) x v|
          ≤ ∑ _i : Fin d, (1 + ‖v‖) * E v := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            have hvi : |v i| ≤ 1 + ‖v‖ :=
              (PiLp.norm_apply_le v i).trans (by linarith [norm_nonneg v])
            have hdi : |phasePartialDeriv (α + Pi.single i 1) β (h s) x v| ≤ E v := by
              refine hE_dom s hs (α + Pi.single i 1) β ?_ x v
              have hsi : ∑ j, (α + Pi.single i 1 : Fin d → ℕ) j = ∑ j, α j + 1 := by
                have : (fun j : Fin d ↦ (α + Pi.single i 1 : Fin d → ℕ) j) =
                    fun j ↦ α j + (Pi.single i 1 : Fin d → ℕ) j := rfl
                rw [this, Finset.sum_add_distrib]; simp
              change ∑ j, (α + Pi.single i 1 : Fin d → ℕ) j + ∑ j, β j ≤ k
              rw [hsi]; dsimp only [k]; omega
            exact mul_le_mul hvi hdi (abs_nonneg _) (by positivity)
        _ = (d : ℝ) * ((1 + ‖v‖) * E v) := by simp
    have h2 : |∑ i : Fin d, (β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
          (fun j ↦ if j = i then β j - 1 else β j) (h s) x v| ≤
        (∑ i : Fin d, (β i : ℝ)) * ((1 + ‖v‖) * E v) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i : Fin d, |(β i : ℝ) * phasePartialDeriv (α + Pi.single i 1)
            (fun j ↦ if j = i then β j - 1 else β j) (h s) x v|
          ≤ ∑ i : Fin d, (β i : ℝ) * ((1 + ‖v‖) * E v) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            refine (hE_dom s hs (α + Pi.single i 1)
              (fun j ↦ if j = i then β j - 1 else β j) ?_ x v).trans
              (le_mul_of_one_le_left (hE_nn v) (by linarith [norm_nonneg v]))
            have hsi : ∑ j, (α + Pi.single i 1 : Fin d → ℕ) j = ∑ j, α j + 1 := by
              have : (fun j : Fin d ↦ (α + Pi.single i 1 : Fin d → ℕ) j) =
                  fun j ↦ α j + (Pi.single i 1 : Fin d → ℕ) j := rfl
              rw [this, Finset.sum_add_distrib]; simp
            have hsb : ∑ j, (if j = i then β j - 1 else β j) ≤ ∑ j, β j :=
              Finset.sum_le_sum fun j _ ↦ by split_ifs <;> omega
            change ∑ j, (α + Pi.single i 1 : Fin d → ℕ) j +
              ∑ j, (if j = i then β j - 1 else β j) ≤ k
            rw [hsi]; dsimp only [k]; omega
        _ = (∑ i : Fin d, (β i : ℝ)) * ((1 + ‖v‖) * E v) := by rw [← Finset.sum_mul]
    exact (abs_add_le _ _).trans (by linarith)
  have hL_pt : phasePartialDeriv α β (fun y w ↦ guoLinearL d γ b (h s y) w) x v =
      guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v +
        (∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α p.2 (h s) x v) -
        phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v := by
    have heqL : (fun y w ↦ guoLinearL d γ b (h s y) w) =
        (fun y w ↦ guoCollisionFreq d γ b w * h s y w) -
          (fun y w ↦ guoLinearK d γ b (h s y) w) := by
      ext y w; dsimp only [Pi.sub_apply]
      linarith [guoLinearK_eq_nu_mul_sub_L d γ b (h s y) w]
    have hν_sm : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
        (fun _ w ↦ guoCollisionFreq d γ b w) :=
      fun _ ↦ ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).of_le
        (by exact_mod_cast le_top)).comp contDiff_snd
    have h1 : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
        (fun y w ↦ guoCollisionFreq d γ b w * h s y w) := hν_sm.mul hsm_s.of_infty
    have h2 : IsPhaseSmooth d (∑ i, α i + ∑ i, β i : ℕ)
        (fun y w ↦ guoLinearK d γ b (h s y) w) :=
      (isPhaseSmooth_guoLinearK_infty hd hγ₀ hγ₁ hb hsm_s hfin_s).of_infty
    rw [heqL, phasePartialDeriv_sub α β h1 h2]
    dsimp only [Pi.sub_apply]
    rw [hS_eq (contDiff_guoCollisionFreq hγ₀ hγ₁ b) hsm_s x v]
  have hnu_bd : |guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v +
      ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
        phasePartialDeriv α p.2 (h s) x v| ≤
      (ν₁ + ∑ p ∈ S, |c p| * C_ν p * ν₁) * ((1 + ‖v‖) * E v) := by
    have h0 : |guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v| ≤
        ν₁ * ((1 + ‖v‖) * E v) := by
      rw [abs_mul, abs_of_pos (guoNu_pos hd hγ₀ hγ₁ hb v)]
      calc guoCollisionFreq d γ b v * |phasePartialDeriv α β (h s) x v|
          ≤ (ν₁ * (1 + ‖v‖)) * E v :=
            mul_le_mul (hν_le1 v) (hE_dom s hs α β (by omega) x v)
              (abs_nonneg _) (by positivity)
        _ = ν₁ * ((1 + ‖v‖) * E v) := by ring
    have hsum : |∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α p.2 (h s) x v| ≤
        (∑ p ∈ S, |c p| * C_ν p * ν₁) * ((1 + ‖v‖) * E v) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      rw [abs_mul, abs_mul]
      have hdp : |phasePartialDeriv α p.2 (h s) x v| ≤ E v :=
        hE_dom s hs α p.2 (by have := hS_lt p hp; omega) x v
      have hν_nn : 0 ≤ guoCollisionFreq d γ b v :=
        le_trans (mul_nonneg hν₀.le (Real.rpow_nonneg (by linarith [norm_nonneg v]) _))
          (hbdν v).1
      calc |c p| * |velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v| *
            |phasePartialDeriv α p.2 (h s) x v|
          ≤ |c p| * (C_ν p * guoCollisionFreq d γ b v) * E v :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hCν_bd p v) (abs_nonneg _)) hdp
              (abs_nonneg _) (mul_nonneg (abs_nonneg _) (mul_nonneg (hCν_nn p) hν_nn))
        _ ≤ |c p| * (C_ν p * (ν₁ * (1 + ‖v‖))) * E v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hν_le1 v) (hCν_nn p)) (abs_nonneg _)) (hE_nn v)
        _ = |c p| * C_ν p * ν₁ * ((1 + ‖v‖) * E v) := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hK_bd : |phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v| ≤
      C_K * (K2G v + K2S v + K1S v) := by
    rw [phasePartialDeriv_guoLinearK_vel_eq hd hγ₀ hγ₁ hb α β hsm_s hfin_s x v]
    have hg_bd : ∀ β' : Fin d → ℕ, ∑ i, β' i ≤ ∑ i, β i →
        HasBoundedVelDerivs d (phasePartialDeriv α β' (h s) x) ∧
        Measurable (phasePartialDeriv α β' (h s) x) ∧
        (∀ w, |phasePartialDeriv α β' (h s) x w| ≤ E w) := fun β' hβ' ↦ by
      have hcd : ContDiff ℝ ∞ (phasePartialDeriv α β' (h s) x) :=
        contDiff_infty.mpr fun n ↦ by
          have hsm' := IsPhaseSmooth.phasePartialDeriv_smooth (k := n) α β' (hsm_s.of_infty)
          have h0 : phasePartialDeriv α β' (h s) x =
              fun w ↦ phasePartialDeriv α β' (h s) (x + toUnitAddTorus 0) w := by
            ext w; simp
          rw [h0]
          exact (hsm' x).comp (contDiff_const.prodMk contDiff_id)
      have hb' : HasBoundedVelDerivs d (phasePartialDeriv α β' (h s) x) := by
        refine ⟨hcd, fun q ↦ ?_⟩
        obtain ⟨C, hC_nn, hC⟩ := hh_bd (∑ i, α i + ∑ i, β' i + ∑ i, q i)
        refine ⟨C, hC_nn, fun w ↦ ?_⟩
        rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
          phasePartialDeriv_comp_phasePartialDeriv 0 q α β' (hsm_s.of_infty)]
        simpa only [zero_add] using hC s hs (0 + α) (q + β') (by
          have : ∑ i, (0 + α : Fin d → ℕ) i + ∑ i, (q + β' : Fin d → ℕ) i =
              ∑ i, α i + ∑ i, β' i + ∑ i, q i := by
            simp only [Finset.sum_add_distrib, Pi.add_apply, Pi.zero_apply]; simp; omega
          omega) x w
      exact ⟨hb', hb'.1.continuous.measurable, fun w ↦
        hE_dom s hs α β' (by omega) x w⟩
    have h0_bd := hg_bd β le_rfl
    have hK_eq := hLK_eq (hasQMDecay_sqrt_standardMaxwellian d)
      (hasQMDecay_sqrt_standardMaxwellian d) h0_bd.1 v
    rw [guoKSplit_sqrt_maxwellian] at hK_eq
    have hK_eq0 := hLK_eq (hasQMDecay_sqrt_standardMaxwellian d)
      (hasQMDecay_sqrt_standardMaxwellian d) (hg_bd 0 (by simp)).1 v
    have hKS_0 : guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) (phasePartialDeriv α 0 (h s) x) =
        guoLinearK d γ b (phasePartialDeriv α 0 (h s) x) := by
      ext w; exact guoKSplit_sqrt_maxwellian d γ b (phasePartialDeriv α 0 (h s) x) w
    have hrew1 : velOnlyMultiDeriv β (phasePartialDeriv α 0 (h s) x) =
        phasePartialDeriv α β (h s) x := by
      ext w; rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
        phasePartialDeriv_comp_phasePartialDeriv 0 β α 0 (hsm_s.of_infty)]
      simp
    have hrew2 : ∀ t : (Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ),
        velOnlyMultiDeriv t.2.2 (phasePartialDeriv α 0 (h s) x) =
        phasePartialDeriv α t.2.2 (h s) x := fun t ↦ by
      ext w; rw [velOnlyMultiDeriv_eq_phasePartialDeriv,
        phasePartialDeriv_comp_phasePartialDeriv 0 t.2.2 α 0 (hsm_s.of_infty)]
      simp
    have hK_split : velOnlyMultiDeriv β (guoLinearK d γ b (phasePartialDeriv α 0 (h s) x)) v =
        guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (phasePartialDeriv α β (h s) x) v +
        (L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 (h s) x) v).sum := by
      rw [hKS_0] at hK_eq0
      simpa only [hrew1, hrew2] using hK_eq0
    have h_sqrt_meas : ∀ q : Fin d → ℕ, Measurable
        (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w))) := fun q ↦
      (contDiff_velOnlyMultiDeriv (k := 0) q
        ((contDiff_sqrt_standardMaxwellian d).of_le (by simp))).continuous.measurable
    have hmain : |guoKSplit d γ b (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (phasePartialDeriv α β (h s) x) v| ≤
        (C_f 0 * C_f 0) * (K2G v + K2S v + K1S v) := by
      simpa only [velOnlyMultiDeriv_zero] using
        abs_guoKSplit_le hd hγ₀ hγ₁ hb (hCf_nn 0) (hCf_nn 0) hME
          (h_sqrt_meas 0) (h_sqrt_meas 0) h0_bd.2.1 hE_m
          (hCf_qM 0) (hCf_bd 0) hE_nn hE_bd h0_bd.2.2 v
    have hrem : |(L_K.map fun t ↦ guoKSplit d γ b
          (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
          (phasePartialDeriv α t.2.2 (h s) x) v).sum| ≤
        (L_K.map fun t ↦ C_f t.1 * C_f t.2.1).sum * (K2G v + K2S v + K1S v) := by
      have hlist : ∀ L' : List ((Fin d → ℕ) × (Fin d → ℕ) × (Fin d → ℕ)),
          (∀ t ∈ L', ∑ i, t.2.2 i < ∑ i, β i) →
          |(L'.map fun t ↦ guoKSplit d γ b
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (velOnlyMultiDeriv t.2.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv α t.2.2 (h s) x) v).sum| ≤
          (L'.map fun t ↦ C_f t.1 * C_f t.2.1).sum * (K2G v + K2S v + K1S v) := by
        intro L' hL'
        induction L' with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, add_mul]
          have ht := abs_guoKSplit_le hd hγ₀ hγ₁ hb (hCf_nn t.1) (hCf_nn t.2.1) hME
            (h_sqrt_meas t.1) (h_sqrt_meas t.2.1)
            (hg_bd t.2.2 (hL' t (by simp)).le).2.1 hE_m
            (hCf_qM t.1) (hCf_bd t.2.1) hE_nn hE_bd
            (hg_bd t.2.2 (hL' t (by simp)).le).2.2 v
          have hts := ih fun u hu ↦ hL' u (by simp [hu])
          exact (abs_add_le _ _).trans (add_le_add ht hts)
      exact hlist L_K hLK_lt
    rw [hK_split]
    exact (abs_add_le _ _).trans (by dsimp only [C_K]; linarith)
  have hgam_bd : |phasePartialDeriv α β
      (fun y w ↦ guoGammaWith d γ b (thetaR γ R) (h s y) (h s y) w) x v| ≤
      C_gam * (G_gain v + G_loss v) := by
    have hg_m : ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ ∑ i, α i + ∑ i, β i →
        Measurable (phasePartialDeriv α' β' (h s) x) ∧
        (∀ w, |phasePartialDeriv α' β' (h s) x w| ≤ E w) := fun α' β' hord ↦
      ⟨((IsPhaseSmooth.phasePartialDeriv_smooth (k := 0) α' β' hsm_s.of_infty).continuous.comp
        (continuous_const.prodMk continuous_id)).measurable,
       fun w ↦ hE_dom s hs α' β' (by omega) x w⟩
    have h_sqrt_meas : ∀ q : Fin d → ℕ, Measurable
        (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w))) := fun q ↦
      (contDiff_velOnlyMultiDeriv (k := 0) q
        ((contDiff_sqrt_standardMaxwellian d).of_le (by simp))).continuous.measurable
    by_cases hm : 1 ≤ ∑ i, α i + ∑ i, β i
    · have hLg_spec := (hL_gam_ex hm).choose_spec
      have hLg_eq : L_gam = (hL_gam_ex hm).choose := by
        dsimp only [L_gam]; split_ifs; rfl
      have heq := hLg_spec.2 (hbdd_s _) (hbdd_s _) x v
      rw [← hLg_eq] at heq hLg_spec
      rw [heq]
      have h1 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR hME hE_m hE_nn hE_bd
        (hg_m α β le_rfl).1 (hg_m 0 0 (by simp)).1
        (hg_m α β le_rfl).2
        (by simpa only [phasePartialDeriv_zero_zero] using (hg_m 0 0 (by simp)).2) v
      have h2 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR hME hE_m hE_nn hE_bd
        (hg_m 0 0 (by simp)).1 (hg_m α β le_rfl).1
        (by simpa only [phasePartialDeriv_zero_zero] using (hg_m 0 0 (by simp)).2)
        (hg_m α β le_rfl).2 v
      have hsum_bd : |(L_gam.map fun t ↦
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 (h s))
            (phasePartialDeriv t.2.2.1 t.2.2.2 (h s)) x v -
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d)
            (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
            (phasePartialDeriv t.2.1.1 t.2.1.2 (h s))
            (phasePartialDeriv t.2.2.1 t.2.2.2 (h s)) x v).sum| ≤
          (L_gam.map fun t ↦ C_f t.1).sum * (G_gain v + G_loss v) := by
        have hlist : ∀ L' : List ((Fin d → ℕ) ×
              ((Fin d → ℕ) × (Fin d → ℕ)) × ((Fin d → ℕ) × (Fin d → ℕ))),
            (∀ t ∈ L', ∑ i, t.2.1.1 i + ∑ i, t.2.1.2 i < ∑ i, α i + ∑ i, β i ∧
              ∑ i, t.2.2.1 i + ∑ i, t.2.2.2 i < ∑ i, α i + ∑ i, β i) →
            |(L'.map fun t ↦
              guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                (gainShiftA d) (gainShiftB d)
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv t.2.1.1 t.2.1.2 (h s))
                (phasePartialDeriv t.2.2.1 t.2.2.2 (h s)) x v -
              guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                (lossShiftA d) (lossShiftB d)
                (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                (phasePartialDeriv t.2.1.1 t.2.1.2 (h s))
                (phasePartialDeriv t.2.2.1 t.2.2.2 (h s)) x v).sum| ≤
            (L'.map fun t ↦ C_f t.1).sum * (G_gain v + G_loss v) := by
          intro L' hL'
          induction L' with
          | nil => simp
          | cons t ts ih =>
            simp only [List.map_cons, List.sum_cons, add_mul]
            have ht := hL' t (by simp)
            have hgA := hg_m t.2.1.1 t.2.1.2 ht.1.le
            have hgB := hg_m t.2.2.1 t.2.2.2 ht.2.le
            have htg := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
              (continuous_gainShiftA d) (continuous_gainShiftB d) (hCf_nn t.1)
              (h_sqrt_meas t.1) (hCf_qM t.1) hME hE_m hE_nn hE_bd
              hgA.1 hgB.1 hgA.2 hgB.2 v
            have htl := abs_guoGammaPhaseShiftOp_le hd hγ₀ hγ₁ hb hR
              (continuous_lossShiftA d) (continuous_lossShiftB d) (hCf_nn t.1)
              (h_sqrt_meas t.1) (hCf_qM t.1) hME hE_m hE_nn hE_bd
              hgA.1 hgB.1 hgA.2 hgB.2 v
            have hdiff : |guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (gainShiftA d) (gainShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 (h s))
                  (phasePartialDeriv t.2.2.1 t.2.2.2 (h s)) x v -
                guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
                  (lossShiftA d) (lossShiftB d)
                  (velOnlyMultiDeriv t.1 (fun w ↦ Real.sqrt (standardMaxwellian d w)))
                  (phasePartialDeriv t.2.1.1 t.2.1.2 (h s))
                  (phasePartialDeriv t.2.2.1 t.2.2.2 (h s)) x v| ≤
                C_f t.1 * (G_gain v + G_loss v) :=
              (abs_sub _ _).trans (by linarith [htg, htl])
            have hts := ih fun u hu ↦ hL' u (by simp [hu])
            exact (abs_add_le _ _).trans (add_le_add hdiff hts)
        exact hlist L_gam fun t ht ↦ ⟨(hLg_spec.1 t ht).2.2.1, (hLg_spec.1 t ht).2.2.2⟩
      rw [phasePartialDeriv_zero_zero] at h1 h2
      have h12 := (abs_add_le _ _).trans (add_le_add h1 h2)
      have hsum2 := (abs_add_le _ _).trans (add_le_add hsum_bd hsum_bd)
      have h3 := (abs_mul (1 / 2 : ℝ) _).trans_le
        (mul_le_mul_of_nonneg_left hsum2 (abs_nonneg (1 / 2 : ℝ)))
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h3
      have htri := (abs_add_le _ _).trans (add_le_add h12 h3)
      dsimp only [C_gam]; linarith [htri]
    · have hα0 : α = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_univ i)
      have hβ0 : β = 0 := by
        ext i; exact (Finset.sum_eq_zero_iff.mp (by omega)) i (Finset.mem_univ i)
      subst hα0; subst hβ0
      rw [phasePartialDeriv_zero_zero]
      have h00 := abs_guoGammaWith_le hd hγ₀ hγ₁ hb hR hME hE_m hE_nn hE_bd
        (hg_m 0 0 le_rfl).1 (hg_m 0 0 le_rfl).1
        (by simpa only [phasePartialDeriv_zero_zero] using (hg_m 0 0 le_rfl).2)
        (by simpa only [phasePartialDeriv_zero_zero] using (hg_m 0 0 le_rfl).2) v
      simp only [phasePartialDeriv_zero_zero] at h00
      have hL0 : L_gam = [] := by
        dsimp only [L_gam]; exact dite_eq_right fun h' ↦ absurd h' hm
      have hC2 : C_gam = 2 := by dsimp only [C_gam]; rw [hL0]; simp
      rw [hC2]
      have hg_nn : 0 ≤ G_gain v + G_loss v := add_nonneg (hGg_nn v) (hGl_nn v)
      linarith [h00]
  rw [hpde, hL_pt]
  have htr_neg : |-phasePartialDeriv α β (transportOp (h s)) x v| ≤
      (↑d + ∑ i, ↑(β i)) * ((1 + ‖v‖) * E v) := by
    rw [abs_neg]; exact htr_bd
  have hlin_bd : |guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v +
        ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
          phasePartialDeriv α p.2 (h s) x v -
        phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v| ≤
      (ν₁ + ∑ p ∈ S, |c p| * C_ν p * ν₁) * ((1 + ‖v‖) * E v) +
        C_K * (K2G v + K2S v + K1S v) :=
    (abs_sub _ _).trans (add_le_add hnu_bd hK_bd)
  have hleft_bd : |-phasePartialDeriv α β (transportOp (h s)) x v -
        (guoCollisionFreq d γ b v * phasePartialDeriv α β (h s) x v +
          ∑ p ∈ S, c p * velOnlyMultiDeriv p.1 (guoCollisionFreq d γ b) v *
            phasePartialDeriv α p.2 (h s) x v -
          phasePartialDeriv α β (fun y w ↦ guoLinearK d γ b (h s y) w) x v)| ≤
      (↑d + ∑ i, ↑(β i)) * ((1 + ‖v‖) * E v) +
        ((ν₁ + ∑ p ∈ S, |c p| * C_ν p * ν₁) * ((1 + ‖v‖) * E v) +
          C_K * (K2G v + K2S v + K1S v)) :=
    (abs_sub _ _).trans (add_le_add htr_neg hlin_bd)
  have hcomb := (abs_add_le _ _).trans (add_le_add hleft_bd hgam_bd)
  dsimp only [M_dom, C_lin] at hcomb ⊢
  have he_nn : 0 ≤ (1 + ‖v‖) * E v := mul_nonneg (by linarith [norm_nonneg v]) (hE_nn v)
  linarith [hcomb]

theorem isGuoApproxPdeSolOn_of_duhamel_pde {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T)
    {h : ℝ → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsDuhamelForcing d T h)
    (hh_fin : ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ k : ℕ, phaseSobolevENorm k (h s) < ⊤)
    (hh_bd : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ α' β' : Fin d → ℕ,
        ∑ i, α' i + ∑ i, β' i ≤ k → ∀ x v, |phasePartialDeriv α' β' (h s) x v| ≤ C)
    (hh_deriv : ∀ α' β' : Fin d → ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x v,
      HasDerivWithinAt (fun s ↦ phasePartialDeriv α' β' (h s) x v)
        (phasePartialDeriv α' β' (guoPdeRhs d γ b (thetaR γ R) (h t)) x v)
        (Set.Icc (0 : ℝ) T) t)
    (hh_apriori : ∀ M : ℕ, d + 2 ≤ M → ∃ C_HM : ℝ, 0 ≤ C_HM ∧
      (∀ s ∈ Set.Icc (0 : ℝ) T, phaseNormSq d M (h s) ≤ C_HM) ∧
      (∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), HasPhaseNuNorm d γ b M (h s)) ∧
      IntervalIntegrable (fun s ↦ phaseNuNormSq d γ b M (h s)) volume 0 T)
    (hh0_mom : ∀ α' β' : Fin d → ℕ,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv α' β' (h 0) q.1 q.2) ^ 2)
        (volume.prod volume)) :
    IsGuoApproxPdeSolOn d γ b (thetaR γ R) T h where
  smooth := hh.smooth
  enorm_fin := hh_fin
  vel_moment := fun t ht α β ↦ by
    let M : ℕ := max (d + 2) (∑ i, α i + ∑ i, β i)
    obtain ⟨C_HM, hCHM, hh_hm, hh_nu_ae, hh_nu_int⟩ := hh_apriori M (le_max_left _ _)
    have hh0_M : ∀ p ∈ phaseMultiIndices d M,
        Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 + ‖q.2‖) ^ 4 * (phasePartialDeriv p.1 p.2 (h 0) q.1 q.2) ^ 2)
          (volume.prod volume) := fun p _ ↦ hh0_mom p.1 p.2
    obtain ⟨_, _, hC4⟩ := vel_four_moment_of_uniform_gronwall hd (le_max_left _ _) hγ₀ hγ₁
      hb hR hCHM hT hh hh_fin hh_bd hh_deriv hh_nu_ae hh_nu_int hh_hm hh0_M
    have h4 := hC4.1 t ht (α, β) (mem_phaseMultiIndices.mpr (le_max_right _ _))
    have hc : Continuous (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖q.2‖ ^ 2) * (phasePartialDeriv α β (h t) q.1 q.2) ^ 2) :=
      (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).mul
        (((hh.cont_deriv α β).comp
          ((continuous_const (y := (⟨t, ht⟩ : Set.Icc (0 : ℝ) T))).prodMk
            continuous_id)).pow 2)
    refine h4.1.mono' hc.aestronglyMeasurable (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    have h24 : 1 + ‖q.2‖ ^ 2 ≤ (1 + ‖q.2‖) ^ 4 := by
      have h12 : 1 + ‖q.2‖ ^ 2 ≤ (1 + ‖q.2‖) ^ 2 := by nlinarith [norm_nonneg q.2]
      have h24' : (1 + ‖q.2‖) ^ 2 ≤ (1 + ‖q.2‖) ^ 4 :=
        pow_le_pow_right₀ (by linarith [norm_nonneg q.2]) (by norm_num)
      exact h12.trans h24'
    exact mul_le_mul_of_nonneg_right h24 (sq_nonneg _)
  deriv_and_dom := fun α β ↦
    ⟨hh_deriv α β, deriv_and_dom_of_duhamel_pde hd hγ₀ hγ₁ hb hR hT
      hh hh_fin hh_bd hh_deriv hh_apriori hh0_mom α β⟩

end PdeSolAssembly

end MeasureTheory
