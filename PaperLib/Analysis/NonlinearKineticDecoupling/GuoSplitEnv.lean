/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelEnv

/-!
# Weighted $L^2$ Envelope Bounds for Split Collision Operators

Establishes $L^2(\mathbb{R}^d_v)$ integrability bounds for the split linear collision operators
(`guoK2GainSplit`, `guoK2StarSplit`, `guoK1Split`, and `guoKSplit`) and for the gain and loss
parts of the phase-shifted bilinear operator `guoGammaPhaseShiftOp` applied to `qM`-bounded
functions and $L^2$ velocity envelopes, together with a pointwise majorant for velocity
multi-derivatives of $\sqrt{M}$.

## Main results

* `MeasureTheory.f2_qM_props`: basic properties of `w ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w`.
* `MeasureTheory.integrable_sq_guoK2GainSplit_qM_maj_of_weighted_l2`: weighted $L^2$ bound for
  `guoK2GainSplit` with the `qM`-weighted majorant.
* `MeasureTheory.integrable_sq_guoK2StarSplit_qM_maj_of_weighted_l2`: weighted $L^2$ bound for
  `guoK2StarSplit` with the `qM`-weighted majorant.
* `MeasureTheory.integrable_sq_guoK1Split_qM_maj_of_weighted_l2`: weighted $L^2$ bound for
  `guoK1Split` with the `qM`-weighted majorant.
* `MeasureTheory.integrable_sq_guoKSplit_qM_maj_of_weighted_l2`: combined weighted $L^2$ bound
  for `guoKSplit`.
* `MeasureTheory.exists_velOnlyMultiDeriv_sqrtM_f2_maj`: velocity multi-derivative bound for
  $\sqrt{M}$ in terms of `(1 + ‖w‖ ^ 2)⁻¹ * qM d w`.
* `MeasureTheory.integrable_sq_guoGammaPhaseShiftOp_gain_of_weighted_l2`: $L^2$ bound for the
  gain part of `guoGammaPhaseShiftOp`.
* `MeasureTheory.integrable_sq_guoGammaPhaseShiftOp_loss_of_weighted_l2`: $L^2$ bound for the
  loss part of `guoGammaPhaseShiftOp`.
-/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section SplitEnvL2

private lemma velTruncWeight_one_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    velTruncWeight 1 v = 1 :=
  le_antisymm ((velTruncWeight_le_sq zero_le_one v).trans_eq (by norm_num))
    (one_le_velTruncWeight le_rfl v)

private lemma min_sqrt_le_min_sqrt_add {A B C M : ℝ}
    (hC : 0 ≤ C) (hABC : A ≤ B + C) :
    min A M ≤ min B M + C := by
  by_cases hBM : B ≤ M
  · rw [min_eq_left hBM]; exact (min_le_left A M).trans hABC
  · rw [min_eq_right (le_of_not_ge hBM)]; linarith [min_le_right A M]

lemma f2_qM_props (d : ℕ) :
    let f₂ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    Measurable f₂ ∧ (∀ w, 0 ≤ f₂ w) ∧ (∀ w, |f₂ w| ≤ qM d w) ∧
      (∀ w, Real.sqrt ‖w‖ * f₂ w ≤ qM d w) := by
  intro f₂
  have hm : Measurable f₂ :=
    ((continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun w ↦ (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖w‖)).ne')).measurable.mul
      (contDiff_qM d).continuous.measurable
  have hnn : ∀ w, 0 ≤ f₂ w := fun w ↦
    mul_nonneg (inv_nonneg.mpr (by positivity)) (qM_pos w).le
  have hle : ∀ w, |f₂ w| ≤ qM d w := fun w ↦ by
    have h1n : (1 : ℝ) ≤ 1 + ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w‖]
    rw [abs_of_nonneg (hnn w)]
    exact mul_le_of_le_one_left (qM_pos w).le (inv_le_one_of_one_le₀ h1n)
  have hsqrt : ∀ w, Real.sqrt ‖w‖ * f₂ w ≤ qM d w := fun w ↦ by
    have hsq_le : Real.sqrt ‖w‖ ≤ 1 + ‖w‖ ^ 2 := by
      by_cases hw : ‖w‖ ≤ 1
      · have h1 : Real.sqrt ‖w‖ ≤ 1 := Real.sqrt_le_one.mpr hw
        linarith [sq_nonneg ‖w‖]
      · have hw1 : 1 ≤ ‖w‖ := le_of_not_ge hw
        have h1 : Real.sqrt ‖w‖ ≤ ‖w‖ :=
          (Real.sqrt_le_iff).mpr ⟨norm_nonneg w, by nlinarith⟩
        have h2 : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
        linarith
    have hmul : Real.sqrt ‖w‖ * (1 + ‖w‖ ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hsq_le
    calc Real.sqrt ‖w‖ * f₂ w
        = (Real.sqrt ‖w‖ * (1 + ‖w‖ ^ 2)⁻¹) * qM d w := by dsimp [f₂]; ring
      _ ≤ 1 * qM d w := mul_le_mul_of_nonneg_right hmul (qM_pos w).le
      _ = qM d w := one_mul _
  exact ⟨hm, hnn, hle, hsqrt⟩

private lemma guoNuMem_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ ν₁ : ℝ, 0 < ν₁ ∧
      (∀ w : EuclideanSpace ℝ (Fin d), guoCollisionFreq d γ b w ≤ ν₁ * (1 + ‖w‖)) ∧
      ∀ {E : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable E →
        Integrable (fun w ↦ (1 + ‖w‖) ^ 2 * (E w) ^ 2) volume →
        guoNuMem d γ b E ∧
          guoNuNormSq d γ b E ≤ ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2 := by
  obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbdν⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁_pos : 0 < ν₁ := lt_of_lt_of_le hν₀ hν₀₁
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  have hν_le1 : ∀ w : EuclideanSpace ℝ (Fin d),
      guoCollisionFreq d γ b w ≤ ν₁ * (1 + ‖w‖) := fun w ↦ by
    have h1n : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
    have hpow : (1 + ‖w‖) ^ γ ≤ (1 + ‖w‖) ^ ((1 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1n (by norm_num; linarith)
    rw [Real.rpow_natCast, pow_one] at hpow
    exact (hbdν w).2.trans (mul_le_mul_of_nonneg_left hpow hν₁_pos.le)
  refine ⟨ν₁, hν₁_pos, hν_le1, fun {E} hE_m hE_l2 ↦ ?_⟩
  have hpt : ∀ w,
      guoCollisionFreq d γ b w * (E w) ^ 2 ≤ ν₁ * ((1 + ‖w‖) ^ 2 * (E w) ^ 2) :=
    fun w ↦ by
      have h1n : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
      calc guoCollisionFreq d γ b w * (E w) ^ 2
          ≤ ν₁ * (1 + ‖w‖) * (E w) ^ 2 :=
            mul_le_mul_of_nonneg_right (hν_le1 w) (sq_nonneg _)
        _ ≤ ν₁ * (1 + ‖w‖) ^ 2 * (E w) ^ 2 := by
            gcongr; exact le_self_pow₀ h1n (by norm_num)
        _ = ν₁ * ((1 + ‖w‖) ^ 2 * (E w) ^ 2) := by ring
  have hE_nu : guoNuMem d γ b E :=
    ⟨hE_m.aestronglyMeasurable, (hE_l2.const_mul ν₁).mono'
      ((hν_cont.measurable.mul (hE_m.pow_const 2)).aestronglyMeasurable)
      (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hν_pos w).le (sq_nonneg _))]; exact hpt w)⟩
  refine ⟨hE_nu, ?_⟩
  rw [guoNuNormSq_def, ← integral_const_mul]
  exact integral_mono hE_nu.2 (hE_l2.const_mul ν₁) hpt

lemma integrable_sq_guoK2GainSplit_qM_maj_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ s, 0 ≤ φ s)
    (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME)
    (hE_l2 : Integrable (fun w ↦ (1 + ‖w‖) ^ 2 * (E w) ^ 2) volume) :
    let f₂ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    Integrable (fun v ↦ (guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2) volume := by
  intro f₂
  obtain ⟨ν₁, hν₁_pos, hν_le1, hNu⟩ := guoNuMem_of_weighted_l2 hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  obtain ⟨hf2_m, hf2_nn, hf2_le_qM, hsqrt_f2_le⟩ := f2_qM_props d
  obtain ⟨hE_nu, hE_nu_le⟩ := hNu hE_m hE_l2
  obtain ⟨C0, hC0_nn, hqM⟩ :=
    integrable_inv_nu_sq_guoK2GainSplit_qM_le hd hγ₀ hγ₁ hb
  obtain ⟨_, _, hgen⟩ := integrable_inv_nu_sq_guoK2GainSplit_le hd hγ₀ hγ₁ hb
    hφ_m hφ_even hφ_int
  have hG_aem : AEStronglyMeasurable (guoK2GainSplit d γ φ (qM d) f₂ E) volume :=
    (hgen zero_le_one zero_le_one (contDiff_qM d).continuous.measurable hf2_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [one_mul]; exact hf2_le_qM w) hE_nu).1
  let rK : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun K v ↦
    min (Real.sqrt (1 + ‖v‖)) (K + 1 : ℝ)
  have hrK_m : ∀ K, Measurable (rK K) := fun K ↦
    ((continuous_const.add continuous_norm).sqrt.min continuous_const).measurable
  have hrK_nn : ∀ K v, 0 ≤ rK K v := fun K v ↦
    le_min (Real.sqrt_nonneg _) (by positivity)
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  let B_unif : ℝ :=
    4 * (C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
      (ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2))
  have hB_unif_nn : 0 ≤ B_unif := by
    have hi_nn : 0 ≤ ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    positivity
  have hstepK : ∀ K : ℕ,
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2) ≤ B_unif := by
    intro K
    let wE : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ rK K u * E u
    have hwE_m : Measurable wE := (hrK_m K).mul hE_m
    have hwE_bd : ∀ w, |wE w| ≤ (K + 1 : ℝ) * ME := fun w ↦ by
      dsimp only [wE]
      rw [abs_mul, abs_of_nonneg (hrK_nn K w), abs_of_nonneg (hE_nn w)]
      exact mul_le_mul (min_le_right _ _) (hE_bd w) (hE_nn w) (by positivity)
    have hwE_l2 : Integrable (fun u ↦ (1 + ‖u‖) ^ 2 * (wE u) ^ 2) volume := by
      have hm_u : AEStronglyMeasurable (fun u ↦ (1 + ‖u‖) ^ 2 * (wE u) ^ 2) volume :=
        (((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable.mul
          (hwE_m.pow_const 2).aestronglyMeasurable)
      refine ((hE_l2.const_mul ((K + 1 : ℝ) ^ 2))).mono' hm_u (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hru : (rK K u) ^ 2 ≤ (K + 1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hrK_nn K u) (min_le_right _ _) 2
      calc (1 + ‖u‖) ^ 2 * (rK K u * E u) ^ 2
          = (rK K u) ^ 2 * ((1 + ‖u‖) ^ 2 * (E u) ^ 2) := by ring
        _ ≤ (K + 1 : ℝ) ^ 2 * ((1 + ‖u‖) ^ 2 * (E u) ^ 2) :=
            mul_le_mul_of_nonneg_right hru (by positivity)
    have hwE_nu : guoNuMem d γ b wE := (hNu hwE_m hwE_l2).1
    have hwE_nu_le : guoNuNormSq d γ b wE ≤
        ν₁ * ∫ u, (1 + ‖u‖) ^ 2 * (E u) ^ 2 := by
      rw [guoNuNormSq_def, ← integral_const_mul]
      refine integral_mono hwE_nu.2 (hE_l2.const_mul ν₁) fun u ↦ ?_
      have hr2 : (rK K u) ^ 2 ≤ 1 + ‖u‖ := by
        calc (rK K u) ^ 2 ≤ (Real.sqrt (1 + ‖u‖)) ^ 2 :=
              pow_le_pow_left₀ (hrK_nn K u) (min_le_left _ _) 2
          _ = 1 + ‖u‖ := Real.sq_sqrt (by linarith [norm_nonneg u])
      calc guoCollisionFreq d γ b u * (rK K u * E u) ^ 2
          ≤ ν₁ * (1 + ‖u‖) * ((1 + ‖u‖) * (E u) ^ 2) := by
            refine mul_le_mul (hν_le1 u) ?_ (sq_nonneg _) (by positivity)
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
        _ = ν₁ * ((1 + ‖u‖) ^ 2 * (E u) ^ 2) := by ring
    obtain ⟨hIw, hBw⟩ := hqM hφ_m hφ_even hφ_int hwE_m hwE_nu
    obtain ⟨hIe, hBe⟩ := hqM hφ_m hφ_even hφ_int hE_m hE_nu
    have hpt : ∀ v, |rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v| ≤
        guoK2GainSplit d γ φ (qM d) (qM d) wE v +
          guoK2GainSplit d γ φ (qM d) (qM d) E v := fun v ↦ by
      have hi := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
        zero_le_one zero_le_one hME (contDiff_qM d).continuous.measurable hf2_m hE_m
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [one_mul]; exact hf2_le_qM w)
        (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w) v
      have hiw := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
        zero_le_one zero_le_one (by positivity : 0 ≤ (K + 1 : ℝ) * ME)
        (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hwE_m
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hwE_bd v
      have hie := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
        zero_le_one zero_le_one hME
        (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hE_m
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w) v
      rw [guoK2GainSplit_def, guoK2GainSplit_def, guoK2GainSplit_def,
        abs_mul, abs_of_nonneg (hrK_nn K v),
        ← integral_prod _ hi, ← integral_prod _ hiw, ← integral_prod _ hie,
        ← integral_add hiw hie]
      have hnorm_le : rK K v * |∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              qM d p.1 * f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2)
            ∂(volume.prod (sphereSurfaceMeasure d))| ≤
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            rK K v * ‖‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              qM d p.1 * f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2)‖
            ∂(volume.prod (sphereSurfaceMeasure d)) := by
        rw [integral_const_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hrK_nn K v)
      refine hnorm_le.trans (integral_mono_ae (hi.norm.const_mul (rK K v)) (hiw.add hie) ?_)
      filter_upwards [ae_norm_eq_one_prod_sphere (d := d)] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg (hφ_nn _),
        abs_of_pos (qM_pos _), abs_of_nonneg (hf2_nn _), abs_of_nonneg (hE_nn _)]
      have hsq_cons : ‖v‖ ^ 2 + ‖p.1‖ ^ 2 =
          ‖elasticPostVel v p.1 p.2‖ ^ 2 + ‖elasticPostVelStar v p.1 p.2‖ ^ 2 :=
        (norm_sq_elasticPostVel_add_norm_sq v p.1 hp).symm
      have hnorm_sq : ‖v‖ ^ 2 ≤
          (‖elasticPostVel v p.1 p.2‖ + ‖elasticPostVelStar v p.1 p.2‖) ^ 2 := by
        nlinarith [sq_nonneg ‖p.1‖, norm_nonneg (elasticPostVel v p.1 p.2),
          norm_nonneg (elasticPostVelStar v p.1 p.2)]
      have hnorm_v :
          ‖v‖ ≤ ‖elasticPostVel v p.1 p.2‖ + ‖elasticPostVelStar v p.1 p.2‖ :=
        le_of_sq_le_sq hnorm_sq (by positivity)
      have hsqrt_le : Real.sqrt (1 + ‖v‖) ≤
          Real.sqrt (1 + ‖elasticPostVel v p.1 p.2‖) +
            Real.sqrt ‖elasticPostVelStar v p.1 p.2‖ := by
        have h1 : 1 + ‖v‖ ≤
            (1 + ‖elasticPostVel v p.1 p.2‖) + ‖elasticPostVelStar v p.1 p.2‖ := by linarith
        refine (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        nlinarith [Real.sqrt_nonneg (1 + ‖elasticPostVel v p.1 p.2‖),
          Real.sqrt_nonneg ‖elasticPostVelStar v p.1 p.2‖,
          Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖elasticPostVel v p.1 p.2‖),
          Real.sq_sqrt (norm_nonneg (elasticPostVelStar v p.1 p.2))]
      have hr_split : rK K v ≤
          rK K (elasticPostVel v p.1 p.2) + Real.sqrt ‖elasticPostVelStar v p.1 p.2‖ :=
        min_sqrt_le_min_sqrt_add (Real.sqrt_nonneg _) hsqrt_le
      have hker_nn :
          0 ≤ ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hφ_nn _)) (qM_pos _).le
      have hf2a : f₂ (elasticPostVelStar v p.1 p.2) ≤ qM d (elasticPostVelStar v p.1 p.2) :=
        (le_abs_self _).trans (hf2_le_qM _)
      have hf2b :
          Real.sqrt ‖elasticPostVelStar v p.1 p.2‖ * f₂ (elasticPostVelStar v p.1 p.2) ≤
            qM d (elasticPostVelStar v p.1 p.2) := hsqrt_f2_le _
      have hcore : rK K v * (f₂ (elasticPostVelStar v p.1 p.2) *
            E (elasticPostVel v p.1 p.2)) ≤
          qM d (elasticPostVelStar v p.1 p.2) * wE (elasticPostVel v p.1 p.2) +
            qM d (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2) := by
        have h1 := mul_le_mul_of_nonneg_right hr_split
          (mul_nonneg (hf2_nn (elasticPostVelStar v p.1 p.2))
            (hE_nn (elasticPostVel v p.1 p.2)))
        have h2 : rK K (elasticPostVel v p.1 p.2) *
              (f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2)) ≤
            qM d (elasticPostVelStar v p.1 p.2) * wE (elasticPostVel v p.1 p.2) := by
          calc rK K (elasticPostVel v p.1 p.2) *
                (f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2))
              = f₂ (elasticPostVelStar v p.1 p.2) * wE (elasticPostVel v p.1 p.2) := by
                  dsimp [wE]; ring
            _ ≤ qM d (elasticPostVelStar v p.1 p.2) * wE (elasticPostVel v p.1 p.2) :=
                  mul_le_mul_of_nonneg_right hf2a (mul_nonneg (hrK_nn K _) (hE_nn _))
        have h3 : Real.sqrt ‖elasticPostVelStar v p.1 p.2‖ *
              (f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2)) ≤
            qM d (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2) := by
          calc Real.sqrt ‖elasticPostVelStar v p.1 p.2‖ *
                (f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2))
              = (Real.sqrt ‖elasticPostVelStar v p.1 p.2‖ *
                  f₂ (elasticPostVelStar v p.1 p.2)) * E (elasticPostVel v p.1 p.2) := by ring
            _ ≤ qM d (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2) :=
                  mul_le_mul_of_nonneg_right hf2b (hE_nn _)
        linarith
      calc rK K v * (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1 *
            f₂ (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2))
          = (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1) *
              (rK K v * (f₂ (elasticPostVelStar v p.1 p.2) *
                E (elasticPostVel v p.1 p.2))) := by ring
        _ ≤ (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1) *
              (qM d (elasticPostVelStar v p.1 p.2) * wE (elasticPostVel v p.1 p.2) +
                qM d (elasticPostVelStar v p.1 p.2) * E (elasticPostVel v p.1 p.2)) :=
            mul_le_mul_of_nonneg_left hcore hker_nn
        _ = _ := by ring
    have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2) volume :=
      (((hν_cont.inv₀ fun v ↦ (hν_pos v).ne').aestronglyMeasurable).mul
        (((hrK_m K).aestronglyMeasurable.mul hG_aem).pow 2))
    have hRHS_int : Integrable (fun v ↦
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) wE v) ^ 2) +
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) E v) ^ 2)) volume :=
      (hIw.const_mul 2).add (hIe.const_mul 2)
    have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 ≤
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) wE v) ^ 2) +
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) E v) ^ 2) := fun v ↦ by
      have h1 : (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 ≤
          2 * (guoK2GainSplit d γ φ (qM d) (qM d) wE v) ^ 2 +
            2 * (guoK2GainSplit d γ φ (qM d) (qM d) E v) ^ 2 := by
        have hsq := (sq_abs (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v)).symm.le.trans
          (pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2)
        have h2ab : (guoK2GainSplit d γ φ (qM d) (qM d) wE v +
            guoK2GainSplit d γ φ (qM d) (qM d) E v) ^ 2 ≤
            2 * (guoK2GainSplit d γ φ (qM d) (qM d) wE v) ^ 2 +
              2 * (guoK2GainSplit d γ φ (qM d) (qM d) E v) ^ 2 := by
          nlinarith [sq_nonneg (guoK2GainSplit d γ φ (qM d) (qM d) wE v -
            guoK2GainSplit d γ φ (qM d) (qM d) E v)]
        exact hsq.trans h2ab
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hν_pos v).le)).trans_eq (by ring)
    have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2) volume :=
      hRHS_int.mono' hm_lhs (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos v).le) (sq_nonneg _))]
        exact hdom v)
    refine ⟨hInt, ?_⟩
    have hmono := integral_mono hInt hRHS_int hdom
    rw [integral_add (hIw.const_mul 2) (hIe.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hc1 : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
        guoNuNormSq d γ b wE ≤ B_unif / 4 := by
      dsimp only [B_unif]
      have : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          guoNuNormSq d γ b wE ≤
          C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            (ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2) :=
        mul_le_mul_of_nonneg_left hwE_nu_le (by positivity)
      linarith
    have hc2 : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
        guoNuNormSq d γ b E ≤ B_unif / 4 := by
      dsimp only [B_unif]
      have : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          guoNuNormSq d γ b E ≤
          C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            (ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2) :=
        mul_le_mul_of_nonneg_left hE_nu_le (by positivity)
      linarith
    linarith [hBw, hBe]
  let fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun K v ↦
    ENNReal.ofReal ((guoCollisionFreq d γ b v)⁻¹ *
      (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2)
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal ((guoCollisionFreq d γ b v)⁻¹ *
      (Real.sqrt (1 + ‖v‖) * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2)
  have hfn_meas : ∀ K : ℕ, AEMeasurable (fn K) volume := fun K ↦
    (ENNReal.continuous_ofReal.measurable.aemeasurable).comp_aemeasurable
      (((hν_cont.inv₀ fun v ↦ (hν_pos v).ne').aestronglyMeasurable.mul
        (((hrK_m K).aestronglyMeasurable.mul hG_aem).pow 2)).aemeasurable)
  have hfn_mono : ∀ v K₁ K₂, K₁ ≤ K₂ → fn K₁ v ≤ fn K₂ v :=
    fun v K₁ K₂ hK ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : rK K₁ v ≤ rK K₂ v :=
      min_le_min_left _ (by exact_mod_cast Nat.succ_le_succ hK)
    have hsq : (rK K₁ v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 ≤
        (rK K₂ v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hrK_nn K₁ v) hk 2) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (hν_pos v).le)
  have hfn_lim : ∀ᵐ v ∂volume, Tendsto (fun K : ℕ ↦ fn K v) atTop (𝓝 (F v)) :=
    .of_forall fun v ↦ by
      have hrK_lim : Tendsto (fun K : ℕ ↦ rK K v) atTop (𝓝 (Real.sqrt (1 + ‖v‖))) := by
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Real.sqrt (1 + ‖v‖)))
          fun K hK ↦ ?_
        dsimp only [rK]; refine min_eq_left ?_
        have h1 : Real.sqrt (1 + ‖v‖) ≤ (Nat.ceil (Real.sqrt (1 + ‖v‖)) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (Real.sqrt (1 + ‖v‖)) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      have hsq : Tendsto (fun K : ℕ ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (rK K v * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2) atTop
          (𝓝 ((guoCollisionFreq d γ b v)⁻¹ *
            (Real.sqrt (1 + ‖v‖) * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2)) :=
        ((hrK_lim.mul_const _).pow 2).const_mul _
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have htend := lintegral_tendsto_of_tendsto_of_monotone hfn_meas
    (.of_forall fun v K₁ K₂ hK ↦ hfn_mono v K₁ K₂ hK) hfn_lim
  have hle_K : ∀ K : ℕ, ∫⁻ v, fn K v ∂volume ≤ ENNReal.ofReal B_unif := fun K ↦ by
    obtain ⟨hIK, hBK⟩ := hstepK K
    rw [← ofReal_integral_eq_lintegral_ofReal hIK
      (.of_forall fun v ↦ mul_nonneg (inv_nonneg.mpr (hν_pos v).le) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hBK
  have hF_lt : ∫⁻ v, F v ∂volume < ⊤ :=
    (le_of_tendsto htend (.of_forall hle_K)).trans_lt ENNReal.ofReal_lt_top
  let f_tgt : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (guoCollisionFreq d γ b v)⁻¹ *
      (Real.sqrt (1 + ‖v‖) * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2
  have hF_int : Integrable f_tgt volume := by
    have hm : AEStronglyMeasurable f_tgt volume :=
      ((hν_cont.inv₀ fun v ↦ (hν_pos v).ne').aestronglyMeasurable.mul
        (((continuous_const.add continuous_norm).sqrt.aestronglyMeasurable.mul hG_aem).pow 2))
    have hnn : ∀ᵐ v ∂volume, 0 ≤ f_tgt v :=
      .of_forall fun v ↦ mul_nonneg (inv_nonneg.mpr (hν_pos v).le) (sq_nonneg _)
    exact ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hF_lt⟩
  refine (hF_int.const_mul ν₁).mono' (hG_aem.pow 2) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 1 ≤ ν₁ * (1 + ‖v‖) * (guoCollisionFreq d γ b v)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (hν_pos v)]; exact hν_le1 v
  have hsq : (Real.sqrt (1 + ‖v‖) * guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 =
      (1 + ‖v‖) * (guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [norm_nonneg v])]
  calc (guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2
      ≤ (ν₁ * (1 + ‖v‖) * (guoCollisionFreq d γ b v)⁻¹) *
          (guoK2GainSplit d γ φ (qM d) f₂ E v) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) h1
    _ = ν₁ * f_tgt v := by dsimp only [f_tgt]; rw [hsq]; ring

lemma integrable_sq_guoK2StarSplit_qM_maj_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_m : Measurable φ) (hφ_nn : ∀ s, 0 ≤ φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME)
    (hE_l2 : Integrable (fun w ↦ (1 + ‖w‖) ^ 2 * (E w) ^ 2) volume) :
    let f₂ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    Integrable (fun v ↦ (guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2) volume := by
  intro f₂
  obtain ⟨ν₁, hν₁_pos, hν_le1, hNu⟩ := guoNuMem_of_weighted_l2 hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := guoNu_pos hd hγ₀ hγ₁ hb
  have hν_cont : Continuous (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous
  obtain ⟨hf2_m, hf2_nn, hf2_le_qM, hsqrt_f2_le⟩ := f2_qM_props d
  obtain ⟨hE_nu, hE_nu_le⟩ := hNu hE_m hE_l2
  obtain ⟨C0, hC0_nn, hqM⟩ :=
    integrable_inv_nu_sq_guoK2StarSplit_qM_le hd hγ₀ hγ₁ hb
  obtain ⟨_, _, hgen⟩ :=
    integrable_inv_nu_sq_guoK2StarSplit_le hd hγ₀ hγ₁ hb hφ_m hφ_int
  have hG_aem : AEStronglyMeasurable (guoK2StarSplit d γ φ (qM d) f₂ E) volume :=
    (hgen zero_le_one zero_le_one (contDiff_qM d).continuous.measurable hf2_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [one_mul]; exact hf2_le_qM w) hE_nu).1
  let rK : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun K v ↦
    min (Real.sqrt (1 + ‖v‖)) (K + 1 : ℝ)
  have hrK_m : ∀ K, Measurable (rK K) := fun K ↦
    ((continuous_const.add continuous_norm).sqrt.min continuous_const).measurable
  have hrK_nn : ∀ K v, 0 ≤ rK K v := fun K v ↦
    le_min (Real.sqrt_nonneg _) (by positivity)
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  let B_unif : ℝ :=
    4 * (C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
      (ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2))
  have hB_unif_nn : 0 ≤ B_unif := by
    have hi_nn : 0 ≤ ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2 :=
      integral_nonneg fun _ ↦ by positivity
    positivity
  have hstepK : ∀ K : ℕ,
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2) ≤ B_unif := by
    intro K
    let wE : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ rK K u * E u
    have hwE_m : Measurable wE := (hrK_m K).mul hE_m
    have hwE_bd : ∀ w, |wE w| ≤ (K + 1 : ℝ) * ME := fun w ↦ by
      dsimp only [wE]
      rw [abs_mul, abs_of_nonneg (hrK_nn K w), abs_of_nonneg (hE_nn w)]
      exact mul_le_mul (min_le_right _ _) (hE_bd w) (hE_nn w) (by positivity)
    have hwE_l2 : Integrable (fun u ↦ (1 + ‖u‖) ^ 2 * (wE u) ^ 2) volume := by
      have hm_u : AEStronglyMeasurable (fun u ↦ (1 + ‖u‖) ^ 2 * (wE u) ^ 2) volume :=
        (((continuous_const.add continuous_norm).pow 2).aestronglyMeasurable.mul
          (hwE_m.pow_const 2).aestronglyMeasurable)
      refine ((hE_l2.const_mul ((K + 1 : ℝ) ^ 2))).mono' hm_u (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hru : (rK K u) ^ 2 ≤ (K + 1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hrK_nn K u) (min_le_right _ _) 2
      calc (1 + ‖u‖) ^ 2 * (rK K u * E u) ^ 2
          = (rK K u) ^ 2 * ((1 + ‖u‖) ^ 2 * (E u) ^ 2) := by ring
        _ ≤ (K + 1 : ℝ) ^ 2 * ((1 + ‖u‖) ^ 2 * (E u) ^ 2) :=
            mul_le_mul_of_nonneg_right hru (by positivity)
    have hwE_nu : guoNuMem d γ b wE := (hNu hwE_m hwE_l2).1
    have hwE_nu_le : guoNuNormSq d γ b wE ≤
        ν₁ * ∫ u, (1 + ‖u‖) ^ 2 * (E u) ^ 2 := by
      rw [guoNuNormSq_def, ← integral_const_mul]
      refine integral_mono hwE_nu.2 (hE_l2.const_mul ν₁) fun u ↦ ?_
      have hr2 : (rK K u) ^ 2 ≤ 1 + ‖u‖ := by
        calc (rK K u) ^ 2 ≤ (Real.sqrt (1 + ‖u‖)) ^ 2 :=
              pow_le_pow_left₀ (hrK_nn K u) (min_le_left _ _) 2
          _ = 1 + ‖u‖ := Real.sq_sqrt (by linarith [norm_nonneg u])
      calc guoCollisionFreq d γ b u * (rK K u * E u) ^ 2
          ≤ ν₁ * (1 + ‖u‖) * ((1 + ‖u‖) * (E u) ^ 2) := by
            refine mul_le_mul (hν_le1 u) ?_ (sq_nonneg _) (by positivity)
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
        _ = ν₁ * ((1 + ‖u‖) ^ 2 * (E u) ^ 2) := by ring
    obtain ⟨hIw, hBw⟩ := hqM hφ_m hφ_int hwE_m hwE_nu
    obtain ⟨hIe, hBe⟩ := hqM hφ_m hφ_int hE_m hE_nu
    have hpt : ∀ v, |rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v| ≤
        guoK2StarSplit d γ φ (qM d) (qM d) wE v +
          guoK2StarSplit d γ φ (qM d) (qM d) E v := fun v ↦ by
      have hi := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
        zero_le_one zero_le_one hME (contDiff_qM d).continuous.measurable hf2_m hE_m
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [one_mul]; exact hf2_le_qM w)
        (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w) v
      have hiw := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
        zero_le_one zero_le_one (by positivity : 0 ≤ (K + 1 : ℝ) * ME)
        (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hwE_m
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hwE_bd v
      have hie := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
        zero_le_one zero_le_one hME
        (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hE_m
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
        (fun w ↦ by rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w) v
      rw [guoK2StarSplit_def, guoK2StarSplit_def, guoK2StarSplit_def,
        abs_mul, abs_of_nonneg (hrK_nn K v),
        ← integral_prod _ hi, ← integral_prod _ hiw, ← integral_prod _ hie,
        ← integral_add hiw hie]
      have hnorm_le : rK K v * |∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              qM d p.1 * f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2)
            ∂(volume.prod (sphereSurfaceMeasure d))| ≤
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            rK K v * ‖‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              qM d p.1 * f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2)‖
            ∂(volume.prod (sphereSurfaceMeasure d)) := by
        rw [integral_const_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hrK_nn K v)
      refine hnorm_le.trans (integral_mono_ae (hi.norm.const_mul (rK K v)) (hiw.add hie) ?_)
      filter_upwards [ae_norm_eq_one_prod_sphere (d := d)] with p hp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg (hφ_nn _),
        abs_of_pos (qM_pos _), abs_of_nonneg (hf2_nn _), abs_of_nonneg (hE_nn _)]
      have hsq_cons : ‖v‖ ^ 2 + ‖p.1‖ ^ 2 =
          ‖elasticPostVel v p.1 p.2‖ ^ 2 + ‖elasticPostVelStar v p.1 p.2‖ ^ 2 :=
        (norm_sq_elasticPostVel_add_norm_sq v p.1 hp).symm
      have hnorm_sq : ‖v‖ ^ 2 ≤
          (‖elasticPostVelStar v p.1 p.2‖ + ‖elasticPostVel v p.1 p.2‖) ^ 2 := by
        nlinarith [sq_nonneg ‖p.1‖, norm_nonneg (elasticPostVel v p.1 p.2),
          norm_nonneg (elasticPostVelStar v p.1 p.2)]
      have hnorm_v :
          ‖v‖ ≤ ‖elasticPostVelStar v p.1 p.2‖ + ‖elasticPostVel v p.1 p.2‖ :=
        le_of_sq_le_sq hnorm_sq (by positivity)
      have hsqrt_le : Real.sqrt (1 + ‖v‖) ≤
          Real.sqrt (1 + ‖elasticPostVelStar v p.1 p.2‖) +
            Real.sqrt ‖elasticPostVel v p.1 p.2‖ := by
        have h1 : 1 + ‖v‖ ≤
            (1 + ‖elasticPostVelStar v p.1 p.2‖) + ‖elasticPostVel v p.1 p.2‖ := by linarith
        refine (Real.sqrt_le_sqrt h1).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        nlinarith [Real.sqrt_nonneg (1 + ‖elasticPostVelStar v p.1 p.2‖),
          Real.sqrt_nonneg ‖elasticPostVel v p.1 p.2‖,
          Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖elasticPostVelStar v p.1 p.2‖),
          Real.sq_sqrt (norm_nonneg (elasticPostVel v p.1 p.2))]
      have hr_split : rK K v ≤
          rK K (elasticPostVelStar v p.1 p.2) + Real.sqrt ‖elasticPostVel v p.1 p.2‖ :=
        min_sqrt_le_min_sqrt_add (Real.sqrt_nonneg _) hsqrt_le
      have hker_nn :
          0 ≤ ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hφ_nn _)) (qM_pos _).le
      have hf2a : f₂ (elasticPostVel v p.1 p.2) ≤ qM d (elasticPostVel v p.1 p.2) :=
        (le_abs_self _).trans (hf2_le_qM _)
      have hf2b : Real.sqrt ‖elasticPostVel v p.1 p.2‖ * f₂ (elasticPostVel v p.1 p.2) ≤
          qM d (elasticPostVel v p.1 p.2) := hsqrt_f2_le _
      have hcore : rK K v * (f₂ (elasticPostVel v p.1 p.2) *
            E (elasticPostVelStar v p.1 p.2)) ≤
          qM d (elasticPostVel v p.1 p.2) * wE (elasticPostVelStar v p.1 p.2) +
            qM d (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2) := by
        have h1 := mul_le_mul_of_nonneg_right hr_split
          (mul_nonneg (hf2_nn (elasticPostVel v p.1 p.2))
            (hE_nn (elasticPostVelStar v p.1 p.2)))
        have h2 : rK K (elasticPostVelStar v p.1 p.2) *
              (f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2)) ≤
            qM d (elasticPostVel v p.1 p.2) * wE (elasticPostVelStar v p.1 p.2) := by
          calc rK K (elasticPostVelStar v p.1 p.2) *
                (f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2))
              = f₂ (elasticPostVel v p.1 p.2) * wE (elasticPostVelStar v p.1 p.2) := by
                  dsimp [wE]; ring
            _ ≤ qM d (elasticPostVel v p.1 p.2) * wE (elasticPostVelStar v p.1 p.2) :=
                  mul_le_mul_of_nonneg_right hf2a (mul_nonneg (hrK_nn K _) (hE_nn _))
        have h3 : Real.sqrt ‖elasticPostVel v p.1 p.2‖ *
              (f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2)) ≤
            qM d (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2) := by
          calc Real.sqrt ‖elasticPostVel v p.1 p.2‖ *
                (f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2))
              = (Real.sqrt ‖elasticPostVel v p.1 p.2‖ *
                  f₂ (elasticPostVel v p.1 p.2)) * E (elasticPostVelStar v p.1 p.2) := by ring
            _ ≤ qM d (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2) :=
                  mul_le_mul_of_nonneg_right hf2b (hE_nn _)
        linarith
      calc rK K v * (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1 *
            f₂ (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2))
          = (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1) *
              (rK K v * (f₂ (elasticPostVel v p.1 p.2) *
                E (elasticPostVelStar v p.1 p.2))) := by ring
        _ ≤ (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1) *
              (qM d (elasticPostVel v p.1 p.2) * wE (elasticPostVelStar v p.1 p.2) +
                qM d (elasticPostVel v p.1 p.2) * E (elasticPostVelStar v p.1 p.2)) :=
            mul_le_mul_of_nonneg_left hcore hker_nn
        _ = _ := by ring
    have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2) volume :=
      (((hν_cont.inv₀ fun v ↦ (hν_pos v).ne').aestronglyMeasurable).mul
        (((hrK_m K).aestronglyMeasurable.mul hG_aem).pow 2))
    have hRHS_int : Integrable (fun v ↦
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) wE v) ^ 2) +
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) E v) ^ 2)) volume :=
      (hIw.const_mul 2).add (hIe.const_mul 2)
    have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 ≤
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) wE v) ^ 2) +
        2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) E v) ^ 2) := fun v ↦ by
      have h1 : (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 ≤
          2 * (guoK2StarSplit d γ φ (qM d) (qM d) wE v) ^ 2 +
            2 * (guoK2StarSplit d γ φ (qM d) (qM d) E v) ^ 2 := by
        have hsq := (sq_abs (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v)).symm.le.trans
          (pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2)
        have h2ab : (guoK2StarSplit d γ φ (qM d) (qM d) wE v +
            guoK2StarSplit d γ φ (qM d) (qM d) E v) ^ 2 ≤
            2 * (guoK2StarSplit d γ φ (qM d) (qM d) wE v) ^ 2 +
              2 * (guoK2StarSplit d γ φ (qM d) (qM d) E v) ^ 2 := by
          nlinarith [sq_nonneg (guoK2StarSplit d γ φ (qM d) (qM d) wE v -
            guoK2StarSplit d γ φ (qM d) (qM d) E v)]
        exact hsq.trans h2ab
      exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (hν_pos v).le)).trans_eq (by ring)
    have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2) volume :=
      hRHS_int.mono' hm_lhs (.of_forall fun v ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν_pos v).le) (sq_nonneg _))]
        exact hdom v)
    refine ⟨hInt, ?_⟩
    have hmono := integral_mono hInt hRHS_int hdom
    rw [integral_add (hIw.const_mul 2) (hIe.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have hc1 : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
        guoNuNormSq d γ b wE ≤ B_unif / 4 := by
      dsimp only [B_unif]
      have : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          guoNuNormSq d γ b wE ≤
          C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            (ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2) :=
        mul_le_mul_of_nonneg_left hwE_nu_le (by positivity)
      linarith
    have hc2 : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
        guoNuNormSq d γ b E ≤ B_unif / 4 := by
      dsimp only [B_unif]
      have : C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          guoNuNormSq d γ b E ≤
          C0 * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            (ν₁ * ∫ w, (1 + ‖w‖) ^ 2 * (E w) ^ 2) :=
        mul_le_mul_of_nonneg_left hE_nu_le (by positivity)
      linarith
    linarith [hBw, hBe]
  let fn : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun K v ↦
    ENNReal.ofReal ((guoCollisionFreq d γ b v)⁻¹ *
      (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2)
  let F : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun v ↦
    ENNReal.ofReal ((guoCollisionFreq d γ b v)⁻¹ *
      (Real.sqrt (1 + ‖v‖) * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2)
  have hfn_meas : ∀ K : ℕ, AEMeasurable (fn K) volume := fun K ↦
    (ENNReal.continuous_ofReal.measurable.aemeasurable).comp_aemeasurable
      (((hν_cont.inv₀ fun v ↦ (hν_pos v).ne').aestronglyMeasurable.mul
        (((hrK_m K).aestronglyMeasurable.mul hG_aem).pow 2)).aemeasurable)
  have hfn_mono : ∀ v K₁ K₂, K₁ ≤ K₂ → fn K₁ v ≤ fn K₂ v :=
    fun v K₁ K₂ hK ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    have hk : rK K₁ v ≤ rK K₂ v :=
      min_le_min_left _ (by exact_mod_cast Nat.succ_le_succ hK)
    have hsq : (rK K₁ v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 ≤
        (rK K₂ v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hrK_nn K₁ v) hk 2) (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (hν_pos v).le)
  have hfn_lim : ∀ᵐ v ∂volume, Tendsto (fun K : ℕ ↦ fn K v) atTop (𝓝 (F v)) :=
    .of_forall fun v ↦ by
      have hrK_lim : Tendsto (fun K : ℕ ↦ rK K v) atTop (𝓝 (Real.sqrt (1 + ‖v‖))) := by
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (Real.sqrt (1 + ‖v‖)))
          fun K hK ↦ ?_
        dsimp only [rK]; refine min_eq_left ?_
        have h1 : Real.sqrt (1 + ‖v‖) ≤ (Nat.ceil (Real.sqrt (1 + ‖v‖)) : ℝ) :=
          Nat.le_ceil _
        have h2 : (Nat.ceil (Real.sqrt (1 + ‖v‖)) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      have hsq : Tendsto (fun K : ℕ ↦ (guoCollisionFreq d γ b v)⁻¹ *
          (rK K v * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2) atTop
          (𝓝 ((guoCollisionFreq d γ b v)⁻¹ *
            (Real.sqrt (1 + ‖v‖) * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2)) :=
        ((hrK_lim.mul_const _).pow 2).const_mul _
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsq
  have htend := lintegral_tendsto_of_tendsto_of_monotone hfn_meas
    (.of_forall fun v K₁ K₂ hK ↦ hfn_mono v K₁ K₂ hK) hfn_lim
  have hle_K : ∀ K : ℕ, ∫⁻ v, fn K v ∂volume ≤ ENNReal.ofReal B_unif := fun K ↦ by
    obtain ⟨hIK, hBK⟩ := hstepK K
    rw [← ofReal_integral_eq_lintegral_ofReal hIK
      (.of_forall fun v ↦ mul_nonneg (inv_nonneg.mpr (hν_pos v).le) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hBK
  have hF_lt : ∫⁻ v, F v ∂volume < ⊤ :=
    (le_of_tendsto htend (.of_forall hle_K)).trans_lt ENNReal.ofReal_lt_top
  let f_tgt : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    (guoCollisionFreq d γ b v)⁻¹ *
      (Real.sqrt (1 + ‖v‖) * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2
  have hF_int : Integrable f_tgt volume := by
    have hm : AEStronglyMeasurable f_tgt volume :=
      ((hν_cont.inv₀ fun v ↦ (hν_pos v).ne').aestronglyMeasurable.mul
        (((continuous_const.add continuous_norm).sqrt.aestronglyMeasurable.mul hG_aem).pow 2))
    have hnn : ∀ᵐ v ∂volume, 0 ≤ f_tgt v :=
      .of_forall fun v ↦ mul_nonneg (inv_nonneg.mpr (hν_pos v).le) (sq_nonneg _)
    exact ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr hF_lt⟩
  refine (hF_int.const_mul ν₁).mono' (hG_aem.pow 2) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : 1 ≤ ν₁ * (1 + ‖v‖) * (guoCollisionFreq d γ b v)⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (hν_pos v)]; exact hν_le1 v
  have hsq : (Real.sqrt (1 + ‖v‖) * guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 =
      (1 + ‖v‖) * (guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith [norm_nonneg v])]
  calc (guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2
      ≤ (ν₁ * (1 + ‖v‖) * (guoCollisionFreq d γ b v)⁻¹) *
          (guoK2StarSplit d γ φ (qM d) f₂ E v) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) h1
    _ = ν₁ * f_tgt v := by dsimp only [f_tgt]; rw [hsq]; ring

lemma integrable_sq_guoK1Split_qM_maj_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (_hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (_hE_bd : ∀ w, E w ≤ ME)
    (hE_l2 : Integrable (fun w ↦ (1 + ‖w‖) ^ 2 * (E w) ^ 2) volume) :
    let f₂ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    Integrable (fun v ↦ (guoK1Split d γ b (qM d) f₂ E v) ^ 2) volume := by
  intro f₂
  obtain ⟨_, _, _, hNu⟩ := guoNuMem_of_weighted_l2 hd hγ₀ hγ₁ hb
  obtain ⟨hf2_m, hf2_nn, hf2_le_qM, _⟩ := f2_qM_props d
  have hE_sq : Integrable (fun w ↦ (E w) ^ 2) volume := by
    refine hE_l2.mono' ((hE_m.pow_const 2).aestronglyMeasurable) (.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg w]))
  have hE_nu : guoNuMem d γ b E := (hNu hE_m hE_l2).1
  obtain ⟨_, _, hK1⟩ := integrable_inv_nu_sq_guoK1Split_le hd hγ₀ hγ₁ hb
  have hK1_aem : AEStronglyMeasurable (guoK1Split d γ b (qM d) f₂ E) volume :=
    (hK1 zero_le_one zero_le_one (contDiff_qM d).continuous.measurable hf2_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [one_mul]; exact hf2_le_qM w) hE_nu).1
  have hI_s : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖u‖) ^ γ * qM d u) ^ 2) volume := by
    have hm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ((1 + ‖u‖) ^ γ * qM d u) ^ 2) volume :=
      ((((continuous_const.add
        (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).rpow_const
          (fun _ ↦ Or.inr hγ₀)).mul (contDiff_qM d).continuous).pow 2).aestronglyMeasurable
    refine (integrable_poly_mul_qM d 2).mono' hm (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
    have hpow : ((1 + ‖u‖) ^ γ) ^ 2 ≤ (1 + ‖u‖) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      calc (1 + ‖u‖) ^ (γ * 2) ≤ (1 + ‖u‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by linarith)
        _ = (1 + ‖u‖) ^ 2 := Real.rpow_natCast _ 2
    have hqm_sq : (qM d u) ^ 2 ≤ qM d u := by
      rw [sq]
      exact (mul_le_mul_of_nonneg_right (qM_le_one u) (qM_pos u).le).trans_eq (one_mul _)
    exact mul_le_mul hpow hqm_sq (sq_nonneg _) (by positivity)
  have hgs_int : Integrable (fun u ↦ ((1 + ‖u‖) ^ γ * qM d u) * E u) volume := by
    have hm : AEStronglyMeasurable (fun u ↦ ((1 + ‖u‖) ^ γ * qM d u) * E u) volume :=
      ((((continuous_const.add
        (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).rpow_const
          (fun _ ↦ Or.inr hγ₀)).mul (contDiff_qM d).continuous).aestronglyMeasurable.mul
        hE_m.aestronglyMeasurable)
    refine (hI_s.add hE_sq).mono' hm (.of_forall fun u ↦ ?_)
    have hrp_nn : 0 ≤ (1 + ‖u‖) ^ γ * qM d u :=
      mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (qM_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hrp_nn (hE_nn u))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((1 + ‖u‖) ^ γ * qM d u - E u)]
  let C_k : ℝ := (gradCutoffConst d b * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * E u) ^ 2
  refine ((integrable_poly_mul_qM d 2).const_mul C_k).mono' (hK1_aem.pow 2)
    (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have hint_v : Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * E vStar) volume := by
    have hm_s : AEStronglyMeasurable
        (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * E vStar) volume :=
      ((((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
        (fun _ ↦ Or.inr hγ₀)).measurable.mul hf2_m).aestronglyMeasurable.mul
        hE_m.aestronglyMeasurable)
    refine (hgs_int.const_mul ((1 + ‖v‖) ^ γ)).mono' hm_s (.of_forall fun vStar ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hf2_nn vStar)) (hE_nn vStar))]
    have hsub : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
      have h1 : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
        have := norm_sub_le v vStar; nlinarith [norm_nonneg v, norm_nonneg vStar]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 hγ₀
    have hf2_le : f₂ vStar ≤ qM d vStar := (le_abs_self _).trans (hf2_le_qM vStar)
    calc ‖v - vStar‖ ^ γ * f₂ vStar * E vStar
        ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * qM d vStar * E vStar :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsub hf2_le (hf2_nn vStar) (by positivity))
            (hE_nn _)
      _ = (1 + ‖v‖) ^ γ * (((1 + ‖vStar‖) ^ γ * qM d vStar) * E vStar) := by ring
  have hnorm_int : |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * E vStar| ≤
      (1 + ‖v‖) ^ γ * ∫ vStar, ((1 + ‖vStar‖) ^ γ * qM d vStar) * E vStar := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono hint_v.norm (hgs_int.const_mul _) fun vStar ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (hf2_nn vStar)) (hE_nn vStar))]
    have hsub : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
      have h1 : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
        have := norm_sub_le v vStar; nlinarith [norm_nonneg v, norm_nonneg vStar]
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (norm_nonneg _) h1 hγ₀
    have hf2_le : f₂ vStar ≤ qM d vStar := (le_abs_self _).trans (hf2_le_qM vStar)
    calc ‖v - vStar‖ ^ γ * f₂ vStar * E vStar
        ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * qM d vStar * E vStar :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsub hf2_le (hf2_nn vStar) (by positivity))
            (hE_nn _)
      _ = (1 + ‖v‖) ^ γ * (((1 + ‖vStar‖) ^ γ * qM d vStar) * E vStar) := by ring
  have hpt_abs : |guoK1Split d γ b (qM d) f₂ E v| ≤
      (gradCutoffConst d b * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * E u) *
        ((1 + ‖v‖) ^ γ * qM d v) := by
    rw [guoK1Split_def, abs_mul, abs_mul, abs_of_nonneg hcb_nn, abs_of_pos (qM_pos v)]
    calc gradCutoffConst d b * qM d v * |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * E vStar|
        ≤ gradCutoffConst d b * qM d v *
            ((1 + ‖v‖) ^ γ * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * E u) :=
          mul_le_mul_of_nonneg_left hnorm_int (mul_nonneg hcb_nn (qM_pos v).le)
      _ = _ := by ring
  have hsq_le := (sq_abs (guoK1Split d γ b (qM d) f₂ E v)).symm.le.trans
    (pow_le_pow_left₀ (abs_nonneg _) hpt_abs 2)
  rw [mul_pow, mul_pow] at hsq_le
  have hpow : ((1 + ‖v‖) ^ γ) ^ 2 ≤ (1 + ‖v‖) ^ 2 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    calc (1 + ‖v‖) ^ (γ * 2) ≤ (1 + ‖v‖) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) (by linarith)
      _ = (1 + ‖v‖) ^ 2 := Real.rpow_natCast _ 2
  have hqm_sq : (qM d v) ^ 2 ≤ qM d v := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right (qM_le_one v) (qM_pos v).le).trans_eq (one_mul _)
  calc (guoK1Split d γ b (qM d) f₂ E v) ^ 2
      ≤ C_k * (((1 + ‖v‖) ^ γ) ^ 2 * (qM d v) ^ 2) := by
          simpa only [C_k, mul_pow] using hsq_le
    _ ≤ C_k * ((1 + ‖v‖) ^ 2 * qM d v) := by gcongr

lemma integrable_sq_guoKSplit_qM_maj_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME)
    (hE_l2 : Integrable (fun w ↦ (1 + ‖w‖) ^ 2 * (E w) ^ 2) volume) :
    let f₂ := fun w : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖w‖ ^ 2)⁻¹ * qM d w
    Integrable (fun v ↦ (guoKSplit d γ b (qM d) f₂ E v) ^ 2) volume := by
  intro f₂
  have hGain := integrable_sq_guoK2GainSplit_qM_maj_of_weighted_l2 hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (symCutoffProfile_nonneg b) (symCutoffProfile_neg b)
    (symCutoffProfile_integrableOn hb) hME hE_m hE_nn hE_bd hE_l2
  have hStar := integrable_sq_guoK2StarSplit_qM_maj_of_weighted_l2 hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (symCutoffProfile_nonneg b)
    (symCutoffProfile_integrableOn hb) hME hE_m hE_nn hE_bd hE_l2
  have hK1 := integrable_sq_guoK1Split_qM_maj_of_weighted_l2 hd hγ₀ hγ₁ hb
    hME hE_m hE_nn hE_bd hE_l2
  obtain ⟨_, _, _, hNu⟩ := guoNuMem_of_weighted_l2 hd hγ₀ hγ₁ hb
  obtain ⟨hf2_m, _, hf2_le_qM, _⟩ := f2_qM_props d
  have hE_nu : guoNuMem d γ b E := (hNu hE_m hE_l2).1
  obtain ⟨_, _, hKS⟩ := integrable_inv_nu_sq_guoKSplit_le hd hγ₀ hγ₁ hb
  have hKS_aem : AEStronglyMeasurable (guoKSplit d γ b (qM d) f₂ E) volume :=
    (hKS zero_le_one zero_le_one (contDiff_qM d).continuous.measurable hf2_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [one_mul]; exact hf2_le_qM w) hE_nu).1
  refine (((hGain.add hStar).add hK1).const_mul 3).mono' (hKS_aem.pow 2)
    (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), guoKSplit_def]
  have hsq : ∀ x y z : ℝ, (x + y - z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) :=
    fun x y z ↦ by nlinarith [sq_nonneg (x - y), sq_nonneg (x + z), sq_nonneg (y + z)]
  dsimp only [Pi.add_apply]
  exact hsq _ _ _

lemma exists_velOnlyMultiDeriv_sqrtM_f2_maj {d : ℕ} (q : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : EuclideanSpace ℝ (Fin d),
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
        C * ((1 + ‖w‖ ^ 2)⁻¹ * qM d w) := by
  obtain ⟨Cq, hCq_nn, hq_bd⟩ := exists_velOnlyMultiDeriv_sqrt_maxwellian_bound (d := d) q
  obtain ⟨Cm, hCm_nn, hm_bd⟩ := exists_poly_mul_qM_le d (∑ i, q i + 2)
  refine ⟨Cq * Cm, mul_nonneg hCq_nn hCm_nn, fun w ↦ ?_⟩
  have h1n : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h2n : 1 + ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by nlinarith [norm_nonneg w]
  have hbd : (1 + ‖w‖ ^ 2) *
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
      (Cq * Cm) * qM d w := by
    calc (1 + ‖w‖ ^ 2) *
          |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w|
        ≤ (1 + ‖w‖) ^ 2 *
            (Cq * (1 + ‖w‖) ^ (∑ i, q i) * Real.sqrt (standardMaxwellian d w)) :=
          mul_le_mul h2n (hq_bd w) (abs_nonneg _) (by positivity)
      _ = Cq * (((1 + ‖w‖) ^ (∑ i, q i + 2) * qM d w) * qM d w) := by
          rw [← qM_sq w, sq, pow_add]; ring
      _ ≤ Cq * (Cm * qM d w) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hm_bd w) (qM_pos w).le) hCq_nn
      _ = (Cq * Cm) * qM d w := by ring
  have hpos : 0 < 1 + ‖w‖ ^ 2 := by positivity
  calc |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w|
      = (1 + ‖w‖ ^ 2)⁻¹ * ((1 + ‖w‖ ^ 2) *
          |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w|) := by
        rw [inv_mul_cancel_left₀ hpos.ne']
    _ ≤ (1 + ‖w‖ ^ 2)⁻¹ * (Cq * Cm * qM d w) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hpos.le)
    _ = Cq * Cm * ((1 + ‖w‖ ^ 2)⁻¹ * qM d w) := by ring

lemma integrable_sq_guoGammaPhaseShiftOp_gain_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hf₁_m : Measurable f₁) (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {ME : ℝ} (hME : 0 ≤ ME) (hE_m : Measurable E)
    (hE_nn : ∀ w, 0 ≤ E w) (hE_bd : ∀ w, E w ≤ ME)
    (hE_sq : Integrable (fun w ↦ (E w) ^ 2) volume) :
    let Econst : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ E w
    Integrable (fun v ↦ (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (gainShiftA d) (gainShiftB d) f₁ Econst Econst 0 v) ^ 2) volume := by
  intro Econst
  obtain ⟨Cg, _, hGain⟩ := velTruncWeight_guoGammaPhaseShiftOp_gain_l2_le hd hγ₀ hγ₁ hb
  have hwE_sq : Integrable (fun v ↦ (velTruncWeight 1 v * Econst 0 v) ^ 2) volume := by
    simpa only [velTruncWeight_one_eq, one_mul, Econst] using hE_sq
  have hBd : ∀ w, |Econst 0 w| ≤ ME := fun w ↦ by
    dsimp only [Econst]; rw [abs_of_nonneg (hE_nn w)]; exact hE_bd w
  have hres := (hGain hR le_rfl hC₁ hf₁_m hf₁_bd hME hME 0 hE_m hE_m hBd hBd hwE_sq hwE_sq).1
  simpa only [velTruncWeight_one_eq, one_mul] using hres

lemma integrable_sq_guoGammaPhaseShiftOp_loss_of_weighted_l2 {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {R : ℝ} (hR : 0 < R)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hf₁_m : Measurable f₁) (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {E : EuclideanSpace ℝ (Fin d) → ℝ} (hE_m : Measurable E)
    (hE_sq : Integrable (fun w ↦ (E w) ^ 2) volume) :
    let Econst : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun _ w ↦ E w
    Integrable (fun v ↦ (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (lossShiftA d) (lossShiftB d) f₁ Econst Econst 0 v) ^ 2) volume := by
  intro Econst
  obtain ⟨Cl, _, hLoss⟩ := velTruncWeight_guoGammaPhaseShiftOp_loss_l2_le hd hγ₀ hb
  have hwE_sq : Integrable (fun v ↦ (velTruncWeight 1 v * Econst 0 v) ^ 2) volume := by
    simpa only [velTruncWeight_one_eq, one_mul, Econst] using hE_sq
  have hres := (hLoss hR le_rfl hC₁ hf₁_m hf₁_bd 0 hE_m hE_m hwE_sq hwE_sq).1
  simpa only [velTruncWeight_one_eq, one_mul] using hres

end SplitEnvL2

end MeasureTheory
