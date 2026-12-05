/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelDecay

/-!
# Weighted Collision-Operator Absorption Bounds

Tail and `K₁` bounds for `velTruncWeight K * guoKSplit`, together with `ε`-absorption estimates
for `guoKSplit`, `guoLinearK`, and `velOnlyMultiDeriv q (√M)` commutator terms.

## Main results

- `MeasureTheory.velTruncWeight_guoK2GainSplit_tail_le`
- `MeasureTheory.velTruncWeight_guoK2StarSplit_tail_le`
- `MeasureTheory.velTruncWeight_guoK1Split_le`
- `MeasureTheory.exists_velTruncWeight_guoKSplit_absorb`
- `MeasureTheory.exists_velTruncWeight_guoLinearK_absorb`
- `MeasureTheory.exists_velTruncWeight_guoKSplit_sqrtM_deriv_absorb`
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section WeightedGuoKSplitAbsorb

variable {d : ℕ}

private lemma integrable_inv_nu_mul_sq_of_dom {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {F R : EuclideanSpace ℝ (Fin d) → ℝ} (hR : Integrable R volume)
    (hm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (F v) ^ 2) volume)
    (hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ * (F v) ^ 2 ≤ R v) :
    Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (F v) ^ 2) volume := by
  refine hR.mono' hm (.of_forall fun v ↦ ?_)
  have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
    inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
  rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
  exact hdom v

private lemma guoNuMem_velTruncWeight_mul_abs {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {K : ℝ} (hK : 1 ≤ K) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_m : Measurable g) (hg_nu : guoNuMem d γ b g) :
    guoNuMem d γ b (fun u ↦ velTruncWeight K u * |g u|) ∧
    guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * |g u|) =
      guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) := by
  have hw_m : Measurable (velTruncWeight (d := d) K) := measurable_velTruncWeight (d := d) K
  have hw_le : ∀ u : EuclideanSpace ℝ (Fin d), velTruncWeight K u ≤ K ^ 2 := fun u ↦
    velTruncWeight_le_sq (by linarith) u
  have hwg_m : Measurable (fun u ↦ velTruncWeight K u * |g u|) :=
    hw_m.mul (continuous_abs.measurable.comp hg_m)
  have hν_m : Measurable (guoCollisionFreq d γ b) :=
    (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
  have hInt : Integrable (fun u ↦ guoCollisionFreq d γ b u *
      (velTruncWeight K u * |g u|) ^ 2) volume := by
    refine ((hg_nu.2).const_mul (K ^ 4)).mono'
      (hν_m.mul (hwg_m.pow_const 2)).aestronglyMeasurable (.of_forall fun u ↦ ?_)
    have hν_nn : 0 ≤ guoCollisionFreq d γ b u := (guoNu_pos hd hγ₀ hγ₁ hb u).le
    rw [Real.norm_of_nonneg (mul_nonneg hν_nn (sq_nonneg _))]
    have hsq : (velTruncWeight K u * |g u|) ^ 2 ≤ K ^ 4 * (g u) ^ 2 := by
      have h1 : velTruncWeight K u * |g u| ≤ K ^ 2 * |g u| :=
        mul_le_mul_of_nonneg_right (hw_le u) (abs_nonneg _)
      have h2 := pow_le_pow_left₀
        (mul_nonneg (velTruncWeight_nonneg K u) (abs_nonneg _)) h1 2
      calc (velTruncWeight K u * |g u|) ^ 2 ≤ (K ^ 2 * |g u|) ^ 2 := h2
        _ = K ^ 4 * (g u) ^ 2 := by rw [mul_pow, sq_abs]; ring
    calc guoCollisionFreq d γ b u * (velTruncWeight K u * |g u|) ^ 2
        ≤ guoCollisionFreq d γ b u * (K ^ 4 * (g u) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hν_nn
      _ = K ^ 4 * (guoCollisionFreq d γ b u * (g u) ^ 2) := by ring
  refine ⟨⟨hwg_m.aestronglyMeasurable, hInt⟩, ?_⟩
  simp only [guoNuNormSq_def]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [mul_pow, sq_abs, ← mul_pow]

lemma velTruncWeight_guoK2GainSplit_tail_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ s, 0 ≤ φ s) → (∀ s, φ (-s) = φ s) →
        IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume →
        ∀ {K : ℝ}, 1 ≤ K →
          ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ C'₂ Mg : ℝ},
            0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C'₂ → 0 ≤ Mg →
            Measurable f₁ → Measurable f₂ → Measurable g →
            (∀ w, |f₁ w| ≤ C₁ * qM d w) → (∀ w, |f₂ w| ≤ C₂ * qM d w) →
            (∀ w, ‖w‖ ^ 2 * |f₂ w| ≤ C'₂ * qM d w) →
            (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
            Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) volume ∧
            (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) ≤
              C_tail * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
                ((C₁ * C₂) ^ 2 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
                  (C₁ * C'₂) ^ 2 * guoNuNormSq d γ b g) := by
  obtain ⟨C_op, hC_op, hqM⟩ :=
    integrable_inv_nu_sq_guoK2GainSplit_qM_le hd hγ₀ hγ₁ hb
  refine ⟨8 * C_op, by positivity,
    fun {φ} hφ_m hφ_nn hφ_even hφ_int {K} hK {f₁ f₂ g} {C₁ C₂ C'₂ Mg}
      hC₁ hC₂ hC'₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hf₂_n2 hg_bd hg_nu ↦ ?_⟩
  have hK_nn : 0 ≤ K := by linarith
  have hw_m : Measurable (velTruncWeight (d := d) K) := measurable_velTruncWeight (d := d) K
  have hw_le : ∀ u : EuclideanSpace ℝ (Fin d), velTruncWeight K u ≤ K ^ 2 := fun u ↦
    velTruncWeight_le_sq hK_nn u
  let wg : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ velTruncWeight K u * |g u|
  let ag : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ |g u|
  have hwg_m : Measurable wg := hw_m.mul (continuous_abs.measurable.comp hg_m)
  have hag_m : Measurable ag := continuous_abs.measurable.comp hg_m
  have hwg_bd : ∀ w, |wg w| ≤ K ^ 2 * Mg := fun w ↦ by
    rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K w), abs_abs]
    exact mul_le_mul (hw_le w) (hg_bd w) (abs_nonneg _) (sq_nonneg K)
  have hag_bd : ∀ w, |ag w| ≤ Mg := fun w ↦ by dsimp [ag]; rw [abs_abs]; exact hg_bd w
  have hwg_nu_res := guoNuMem_velTruncWeight_mul_abs hd hγ₀ hγ₁ hb hK hg_m hg_nu
  have hag_nu : guoNuMem d γ b ag :=
    ⟨hag_m.aestronglyMeasurable,
      (hg_nu.2).congr (.of_forall fun u ↦ by dsimp [ag]; rw [sq_abs])⟩
  have hag_norm : guoNuNormSq d γ b ag = guoNuNormSq d γ b g := by
    simp only [guoNuNormSq_def]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp [ag]; rw [sq_abs])
  obtain ⟨hInt_wg, hBd_wg⟩ := hqM hφ_m hφ_even hφ_int hwg_m hwg_nu_res.1
  obtain ⟨hInt_ag, hBd_ag⟩ := hqM hφ_m hφ_even hφ_int hag_m hag_nu
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hpt : ∀ v, |velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v| ≤
      (2 * C₁ * C₂) * guoK2GainSplit d γ φ (qM d) (qM d) wg v +
        (2 * C₁ * C'₂) * guoK2GainSplit d γ φ (qM d) (qM d) ag v := fun v ↦ by
    have hi := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
      hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
    have hiw := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
      zero_le_one zero_le_one (by positivity : 0 ≤ K ^ 2 * Mg)
      (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hwg_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hwg_bd v
    have hia := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
      zero_le_one zero_le_one hMg
      (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hag_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hag_bd v
    rw [guoK2GainSplit_def, guoK2GainSplit_def, guoK2GainSplit_def,
      abs_mul, abs_of_nonneg (velTruncWeight_nonneg K v),
      ← integral_prod _ hi, ← integral_prod _ hiw, ← integral_prod _ hia,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiw.const_mul (2 * C₁ * C₂)) (hia.const_mul (2 * C₁ * C'₂))]
    have hnorm_le : velTruncWeight K v *
        |∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            f₁ p.1 * f₂ (elasticPostVelStar v p.1 p.2) *
            g (elasticPostVel v p.1 p.2)
          ∂(volume.prod (sphereSurfaceMeasure d))| ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          velTruncWeight K v *
            ‖‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              f₁ p.1 * f₂ (elasticPostVelStar v p.1 p.2) *
              g (elasticPostVel v p.1 p.2)‖
          ∂(volume.prod (sphereSurfaceMeasure d)) := by
      rw [integral_const_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (velTruncWeight_nonneg K v)
    refine hnorm_le.trans (integral_mono_ae (hi.norm.const_mul (velTruncWeight K v))
      ((hiw.const_mul (2 * C₁ * C₂)).add (hia.const_mul (2 * C₁ * C'₂))) ?_)
    filter_upwards [ae_norm_eq_one_prod_sphere (d := d)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg (hφ_nn _)]
    have hw_split := velTruncWeight_le_elasticPostVel_norm hK_nn v p.1 p.2 hp
    have hker_nn : 0 ≤ ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hφ_nn _)
    have h1 : |f₁ p.1| ≤ C₁ * qM d p.1 := hf₁_bd p.1
    have h2 : |f₂ (elasticPostVelStar v p.1 p.2)| ≤
        C₂ * qM d (elasticPostVelStar v p.1 p.2) := hf₂_bd _
    have h2n : ‖elasticPostVelStar v p.1 p.2‖ ^ 2 * |f₂ (elasticPostVelStar v p.1 p.2)| ≤
        C'₂ * qM d (elasticPostVelStar v p.1 p.2) := hf₂_n2 _
    have hmain : velTruncWeight K v *
        (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|) ≤
        (2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
            wg (elasticPostVel v p.1 p.2)) +
          (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
            ag (elasticPostVel v p.1 p.2)) := by
      have hw1 : velTruncWeight K v *
          (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|) ≤
          (2 * velTruncWeight K (elasticPostVel v p.1 p.2) +
            2 * ‖elasticPostVelStar v p.1 p.2‖ ^ 2) *
            (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|) :=
        mul_le_mul_of_nonneg_right hw_split (by positivity)
      have ha_t : 2 * velTruncWeight K (elasticPostVel v p.1 p.2) *
          (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|) ≤
          (2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
            wg (elasticPostVel v p.1 p.2)) := by
        have hmul := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁ (qM_pos _).le)
        have hwg_nn : 0 ≤ velTruncWeight K (elasticPostVel v p.1 p.2) *
            |g (elasticPostVel v p.1 p.2)| :=
          mul_nonneg (velTruncWeight_nonneg K _) (abs_nonneg _)
        calc 2 * velTruncWeight K (elasticPostVel v p.1 p.2) *
              (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|)
            = 2 * ((|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)|) *
                (velTruncWeight K (elasticPostVel v p.1 p.2) *
                  |g (elasticPostVel v p.1 p.2)|)) := by ring
          _ ≤ 2 * (((C₁ * qM d p.1) * (C₂ * qM d (elasticPostVelStar v p.1 p.2))) *
                (velTruncWeight K (elasticPostVel v p.1 p.2) *
                  |g (elasticPostVel v p.1 p.2)|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hwg_nn) zero_le_two
          _ = (2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
                wg (elasticPostVel v p.1 p.2)) := by dsimp [wg]; ring
      have hb_t : 2 * ‖elasticPostVelStar v p.1 p.2‖ ^ 2 *
          (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|) ≤
          (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
            ag (elasticPostVel v p.1 p.2)) := by
        have hmul := mul_le_mul h1 h2n (by positivity) (mul_nonneg hC₁ (qM_pos _).le)
        calc 2 * ‖elasticPostVelStar v p.1 p.2‖ ^ 2 *
              (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|)
            = 2 * (|f₁ p.1| * (‖elasticPostVelStar v p.1 p.2‖ ^ 2 *
                |f₂ (elasticPostVelStar v p.1 p.2)|) * |g (elasticPostVel v p.1 p.2)|) := by ring
          _ ≤ 2 * ((C₁ * qM d p.1) * (C'₂ * qM d (elasticPostVelStar v p.1 p.2)) *
                |g (elasticPostVel v p.1 p.2)|) := by gcongr
          _ = (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
                ag (elasticPostVel v p.1 p.2)) := by dsimp [ag]; ring
      calc velTruncWeight K v *
            (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|)
          ≤ (2 * velTruncWeight K (elasticPostVel v p.1 p.2) +
              2 * ‖elasticPostVelStar v p.1 p.2‖ ^ 2) *
              (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| *
                |g (elasticPostVel v p.1 p.2)|) := hw1
        _ = 2 * velTruncWeight K (elasticPostVel v p.1 p.2) *
              (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| *
                |g (elasticPostVel v p.1 p.2)|) +
            2 * ‖elasticPostVelStar v p.1 p.2‖ ^ 2 *
              (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| *
                |g (elasticPostVel v p.1 p.2)|) := by ring
        _ ≤ _ := add_le_add ha_t hb_t
    calc velTruncWeight K v * (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          |f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| * |g (elasticPostVel v p.1 p.2)|)
        = (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) *
            (velTruncWeight K v * (|f₁ p.1| * |f₂ (elasticPostVelStar v p.1 p.2)| *
              |g (elasticPostVel v p.1 p.2)|)) := by ring
      _ ≤ (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) *
            ((2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
                wg (elasticPostVel v p.1 p.2)) +
              (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVelStar v p.1 p.2) *
                ag (elasticPostVel v p.1 p.2))) :=
          mul_le_mul_of_nonneg_left hmain hker_nn
      _ = _ := by ring
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) volume := by
    have hνm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    obtain ⟨_, _, hK_split⟩ :=
      integrable_inv_nu_sq_guoK2GainSplit_le hd hγ₀ hγ₁ hb hφ_m hφ_even hφ_int
    exact hνm.mul (((hw_m.aestronglyMeasurable).mul
      (hK_split hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu).1).pow 2)
  have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2 ≤
      8 * (C₁ * C₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
        8 * (C₁ * C'₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2) := fun v ↦ by
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    have hsq : (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2 ≤
        ((2 * C₁ * C₂) * guoK2GainSplit d γ φ (qM d) (qM d) wg v +
          (2 * C₁ * C'₂) * guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2 := by
      rw [← sq_abs (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
    have hsq2 : ((2 * C₁ * C₂) * guoK2GainSplit d γ φ (qM d) (qM d) wg v +
          (2 * C₁ * C'₂) * guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2 ≤
        8 * (C₁ * C₂) ^ 2 * (guoK2GainSplit d γ φ (qM d) (qM d) wg v) ^ 2 +
          8 * (C₁ * C'₂) ^ 2 * (guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2 := by
      nlinarith [sq_nonneg ((2 * C₁ * C₂) * guoK2GainSplit d γ φ (qM d) (qM d) wg v -
        (2 * C₁ * C'₂) * guoK2GainSplit d γ φ (qM d) (qM d) ag v)]
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ *
            (8 * (C₁ * C₂) ^ 2 * (guoK2GainSplit d γ φ (qM d) (qM d) wg v) ^ 2 +
              8 * (C₁ * C'₂) ^ 2 * (guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq.trans hsq2) hν_nn
      _ = _ := by ring
  have hRHS_int : Integrable (fun v ↦
      8 * (C₁ * C₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
        8 * (C₁ * C'₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2)) volume :=
    (hInt_wg.const_mul _).add (hInt_ag.const_mul _)
  have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) volume :=
    integrable_inv_nu_mul_sq_of_dom hd hγ₀ hγ₁ hb hRHS_int hm_lhs hdom
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2) ≤
      8 * (C₁ * C₂) ^ 2 * (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
        8 * (C₁ * C'₂) ^ 2 * (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2) := by
    calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2)
        ≤ ∫ v, 8 * (C₁ * C₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
            (guoK2GainSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
          8 * (C₁ * C'₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
            (guoK2GainSplit d γ φ (qM d) (qM d) ag v) ^ 2) :=
          integral_mono hInt hRHS_int hdom
      _ = _ := by
          rw [integral_add (hInt_wg.const_mul _) (hInt_ag.const_mul _),
            integral_const_mul, integral_const_mul]
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2GainSplit d γ φ f₁ f₂ g v) ^ 2)
      ≤ 8 * (C₁ * C₂) ^ 2 * (C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            guoNuNormSq d γ b wg) +
          8 * (C₁ * C'₂) ^ 2 * (C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            guoNuNormSq d γ b ag) :=
        hmono.trans (add_le_add
          (mul_le_mul_of_nonneg_left hBd_wg (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hBd_ag (mul_nonneg (by norm_num) (sq_nonneg _))))
    _ = 8 * C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          ((C₁ * C₂) ^ 2 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            (C₁ * C'₂) ^ 2 * guoNuNormSq d γ b g) := by
        rw [hwg_nu_res.2, hag_norm]; ring

lemma velTruncWeight_guoK2StarSplit_tail_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧
      ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ s, 0 ≤ φ s) →
        IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume →
        ∀ {K : ℝ}, 1 ≤ K →
          ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ C'₂ Mg : ℝ},
            0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C'₂ → 0 ≤ Mg →
            Measurable f₁ → Measurable f₂ → Measurable g →
            (∀ w, |f₁ w| ≤ C₁ * qM d w) → (∀ w, |f₂ w| ≤ C₂ * qM d w) →
            (∀ w, ‖w‖ ^ 2 * |f₂ w| ≤ C'₂ * qM d w) →
            (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
            Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) volume ∧
            (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) ≤
              C_tail * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
                ((C₁ * C₂) ^ 2 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
                  (C₁ * C'₂) ^ 2 * guoNuNormSq d γ b g) := by
  obtain ⟨C_op, hC_op, hqM⟩ :=
    integrable_inv_nu_sq_guoK2StarSplit_qM_le hd hγ₀ hγ₁ hb
  refine ⟨8 * C_op, by positivity,
    fun {φ} hφ_m hφ_nn hφ_int {K} hK {f₁ f₂ g} {C₁ C₂ C'₂ Mg}
      hC₁ hC₂ hC'₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hf₂_n2 hg_bd hg_nu ↦ ?_⟩
  have hK_nn : 0 ≤ K := by linarith
  have hw_m : Measurable (velTruncWeight (d := d) K) := measurable_velTruncWeight (d := d) K
  have hw_le : ∀ u : EuclideanSpace ℝ (Fin d), velTruncWeight K u ≤ K ^ 2 := fun u ↦
    velTruncWeight_le_sq hK_nn u
  let wg : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ velTruncWeight K u * |g u|
  let ag : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ |g u|
  have hwg_m : Measurable wg := hw_m.mul (continuous_abs.measurable.comp hg_m)
  have hag_m : Measurable ag := continuous_abs.measurable.comp hg_m
  have hwg_bd : ∀ w, |wg w| ≤ K ^ 2 * Mg := fun w ↦ by
    rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K w), abs_abs]
    exact mul_le_mul (hw_le w) (hg_bd w) (abs_nonneg _) (sq_nonneg K)
  have hag_bd : ∀ w, |ag w| ≤ Mg := fun w ↦ by dsimp [ag]; rw [abs_abs]; exact hg_bd w
  have hwg_nu_res := guoNuMem_velTruncWeight_mul_abs hd hγ₀ hγ₁ hb hK hg_m hg_nu
  have hag_nu : guoNuMem d γ b ag :=
    ⟨hag_m.aestronglyMeasurable,
      (hg_nu.2).congr (.of_forall fun u ↦ by dsimp [ag]; rw [sq_abs])⟩
  have hag_norm : guoNuNormSq d γ b ag = guoNuNormSq d γ b g := by
    simp only [guoNuNormSq_def]
    exact integral_congr_ae (.of_forall fun u ↦ by dsimp [ag]; rw [sq_abs])
  obtain ⟨hInt_wg, hBd_wg⟩ := hqM hφ_m hφ_int hwg_m hwg_nu_res.1
  obtain ⟨hInt_ag, hBd_ag⟩ := hqM hφ_m hφ_int hag_m hag_nu
  have hcontF : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hcontG : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hpt : ∀ v, |velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v| ≤
      (2 * C₁ * C₂) * guoK2StarSplit d γ φ (qM d) (qM d) wg v +
        (2 * C₁ * C'₂) * guoK2StarSplit d γ φ (qM d) (qM d) ag v := fun v ↦ by
    have hi := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
      hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
    have hiw := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
      zero_le_one zero_le_one (by positivity : 0 ≤ K ^ 2 * Mg)
      (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hwg_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hwg_bd v
    have hia := integrable_postSplit_prod_of_bdd hd hγ₀ hγ₁ hφ_m hφ_int hcontF hcontG
      zero_le_one zero_le_one hMg
      (contDiff_qM d).continuous.measurable (contDiff_qM d).continuous.measurable hag_m
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul])
      (fun w ↦ by rw [abs_of_pos (qM_pos w), one_mul]) hag_bd v
    rw [guoK2StarSplit_def, guoK2StarSplit_def, guoK2StarSplit_def,
      abs_mul, abs_of_nonneg (velTruncWeight_nonneg K v),
      ← integral_prod _ hi, ← integral_prod _ hiw, ← integral_prod _ hia,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hiw.const_mul (2 * C₁ * C₂)) (hia.const_mul (2 * C₁ * C'₂))]
    have hnorm_le : velTruncWeight K v *
        |∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            f₁ p.1 * f₂ (elasticPostVel v p.1 p.2) *
            g (elasticPostVelStar v p.1 p.2)
          ∂(volume.prod (sphereSurfaceMeasure d))| ≤
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          velTruncWeight K v *
            ‖‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
              f₁ p.1 * f₂ (elasticPostVel v p.1 p.2) *
              g (elasticPostVelStar v p.1 p.2)‖
          ∂(volume.prod (sphereSurfaceMeasure d)) := by
      rw [integral_const_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (velTruncWeight_nonneg K v)
    refine hnorm_le.trans (integral_mono_ae (hi.norm.const_mul (velTruncWeight K v))
      ((hiw.const_mul (2 * C₁ * C₂)).add (hia.const_mul (2 * C₁ * C'₂))) ?_)
    filter_upwards [ae_norm_eq_one_prod_sphere (d := d)] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), abs_of_nonneg (hφ_nn _)]
    have hw_split := velTruncWeight_le_elasticPostVelStar_norm hK_nn v p.1 p.2 hp
    have hker_nn : 0 ≤ ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) :=
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hφ_nn _)
    have h1 : |f₁ p.1| ≤ C₁ * qM d p.1 := hf₁_bd p.1
    have h2 : |f₂ (elasticPostVel v p.1 p.2)| ≤ C₂ * qM d (elasticPostVel v p.1 p.2) :=
      hf₂_bd _
    have h2n : ‖elasticPostVel v p.1 p.2‖ ^ 2 * |f₂ (elasticPostVel v p.1 p.2)| ≤
        C'₂ * qM d (elasticPostVel v p.1 p.2) := hf₂_n2 _
    have hmain : velTruncWeight K v *
        (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|) ≤
        (2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
            wg (elasticPostVelStar v p.1 p.2)) +
          (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
            ag (elasticPostVelStar v p.1 p.2)) := by
      have hw1 : velTruncWeight K v *
          (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|) ≤
          (2 * velTruncWeight K (elasticPostVelStar v p.1 p.2) +
            2 * ‖elasticPostVel v p.1 p.2‖ ^ 2) *
            (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|) :=
        mul_le_mul_of_nonneg_right hw_split (by positivity)
      have ha_t : 2 * velTruncWeight K (elasticPostVelStar v p.1 p.2) *
          (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|) ≤
          (2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
            wg (elasticPostVelStar v p.1 p.2)) := by
        have hmul := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hC₁ (qM_pos _).le)
        have hwg_nn : 0 ≤ velTruncWeight K (elasticPostVelStar v p.1 p.2) *
            |g (elasticPostVelStar v p.1 p.2)| :=
          mul_nonneg (velTruncWeight_nonneg K _) (abs_nonneg _)
        calc 2 * velTruncWeight K (elasticPostVelStar v p.1 p.2) *
              (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|)
            = 2 * ((|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)|) *
                (velTruncWeight K (elasticPostVelStar v p.1 p.2) *
                  |g (elasticPostVelStar v p.1 p.2)|)) := by ring
          _ ≤ 2 * (((C₁ * qM d p.1) * (C₂ * qM d (elasticPostVel v p.1 p.2))) *
                (velTruncWeight K (elasticPostVelStar v p.1 p.2) *
                  |g (elasticPostVelStar v p.1 p.2)|)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul hwg_nn) zero_le_two
          _ = (2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
                wg (elasticPostVelStar v p.1 p.2)) := by dsimp [wg]; ring
      have hb_t : 2 * ‖elasticPostVel v p.1 p.2‖ ^ 2 *
          (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|) ≤
          (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
            ag (elasticPostVelStar v p.1 p.2)) := by
        have hmul := mul_le_mul h1 h2n (by positivity) (mul_nonneg hC₁ (qM_pos _).le)
        calc 2 * ‖elasticPostVel v p.1 p.2‖ ^ 2 *
              (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|)
            = 2 * (|f₁ p.1| * (‖elasticPostVel v p.1 p.2‖ ^ 2 *
                |f₂ (elasticPostVel v p.1 p.2)|) * |g (elasticPostVelStar v p.1 p.2)|) := by ring
          _ ≤ 2 * ((C₁ * qM d p.1) * (C'₂ * qM d (elasticPostVel v p.1 p.2)) *
                |g (elasticPostVelStar v p.1 p.2)|) := by gcongr
          _ = (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
                ag (elasticPostVelStar v p.1 p.2)) := by dsimp [ag]; ring
      calc velTruncWeight K v *
            (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|)
          ≤ (2 * velTruncWeight K (elasticPostVelStar v p.1 p.2) +
              2 * ‖elasticPostVel v p.1 p.2‖ ^ 2) *
              (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| *
                |g (elasticPostVelStar v p.1 p.2)|) := hw1
        _ = 2 * velTruncWeight K (elasticPostVelStar v p.1 p.2) *
              (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| *
                |g (elasticPostVelStar v p.1 p.2)|) +
            2 * ‖elasticPostVel v p.1 p.2‖ ^ 2 *
              (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| *
                |g (elasticPostVelStar v p.1 p.2)|) := by ring
        _ ≤ _ := add_le_add ha_t hb_t
    calc velTruncWeight K v * (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
          |f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| * |g (elasticPostVelStar v p.1 p.2)|)
        = (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) *
            (velTruncWeight K v * (|f₁ p.1| * |f₂ (elasticPostVel v p.1 p.2)| *
              |g (elasticPostVelStar v p.1 p.2)|)) := by ring
      _ ≤ (‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) *
            ((2 * C₁ * C₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
                wg (elasticPostVelStar v p.1 p.2)) +
              (2 * C₁ * C'₂) * (qM d p.1 * qM d (elasticPostVel v p.1 p.2) *
                ag (elasticPostVelStar v p.1 p.2))) :=
          mul_le_mul_of_nonneg_left hmain hker_nn
      _ = _ := by ring
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) volume := by
    have hνm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    obtain ⟨_, _, hK_split⟩ :=
      integrable_inv_nu_sq_guoK2StarSplit_le hd hγ₀ hγ₁ hb hφ_m hφ_int
    exact hνm.mul (((hw_m.aestronglyMeasurable).mul
      (hK_split hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu).1).pow 2)
  have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2 ≤
      8 * (C₁ * C₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
        8 * (C₁ * C'₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2) := fun v ↦ by
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    have hsq : (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2 ≤
        ((2 * C₁ * C₂) * guoK2StarSplit d γ φ (qM d) (qM d) wg v +
          (2 * C₁ * C'₂) * guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2 := by
      rw [← sq_abs (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
    have hsq2 : ((2 * C₁ * C₂) * guoK2StarSplit d γ φ (qM d) (qM d) wg v +
          (2 * C₁ * C'₂) * guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2 ≤
        8 * (C₁ * C₂) ^ 2 * (guoK2StarSplit d γ φ (qM d) (qM d) wg v) ^ 2 +
          8 * (C₁ * C'₂) ^ 2 * (guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2 := by
      nlinarith [sq_nonneg ((2 * C₁ * C₂) * guoK2StarSplit d γ φ (qM d) (qM d) wg v -
        (2 * C₁ * C'₂) * guoK2StarSplit d γ φ (qM d) (qM d) ag v)]
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ *
            (8 * (C₁ * C₂) ^ 2 * (guoK2StarSplit d γ φ (qM d) (qM d) wg v) ^ 2 +
              8 * (C₁ * C'₂) ^ 2 * (guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2) :=
          mul_le_mul_of_nonneg_left (hsq.trans hsq2) hν_nn
      _ = _ := by ring
  have hRHS_int : Integrable (fun v ↦
      8 * (C₁ * C₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
        8 * (C₁ * C'₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2)) volume :=
    (hInt_wg.const_mul _).add (hInt_ag.const_mul _)
  have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) volume :=
    integrable_inv_nu_mul_sq_of_dom hd hγ₀ hγ₁ hb hRHS_int hm_lhs hdom
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2) ≤
      8 * (C₁ * C₂) ^ 2 * (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
        8 * (C₁ * C'₂) ^ 2 * (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2) := by
    calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2)
        ≤ ∫ v, 8 * (C₁ * C₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
            (guoK2StarSplit d γ φ (qM d) (qM d) wg v) ^ 2) +
          8 * (C₁ * C'₂) ^ 2 * ((guoCollisionFreq d γ b v)⁻¹ *
            (guoK2StarSplit d γ φ (qM d) (qM d) ag v) ^ 2) :=
          integral_mono hInt hRHS_int hdom
      _ = _ := by
          rw [integral_add (hInt_wg.const_mul _) (hInt_ag.const_mul _),
            integral_const_mul, integral_const_mul]
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2StarSplit d γ φ f₁ f₂ g v) ^ 2)
      ≤ 8 * (C₁ * C₂) ^ 2 * (C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            guoNuNormSq d γ b wg) +
          8 * (C₁ * C'₂) ^ 2 * (C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
            guoNuNormSq d γ b ag) :=
        hmono.trans (add_le_add
          (mul_le_mul_of_nonneg_left hBd_wg (mul_nonneg (by norm_num) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hBd_ag (mul_nonneg (by norm_num) (sq_nonneg _))))
    _ = 8 * C_op * (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 *
          ((C₁ * C₂) ^ 2 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            (C₁ * C'₂) ^ 2 * guoNuNormSq d γ b g) := by
        rw [hwg_nu_res.2, hag_norm]; ring

lemma velTruncWeight_guoK1Split_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_k1 : ℝ, 0 ≤ C_k1 ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ : ℝ},
          0 ≤ C₁ → 0 ≤ C₂ → Measurable f₁ → Measurable f₂ →
          (∀ w, |f₁ w| ≤ C₁ * qM d w) → (∀ w, |f₂ w| ≤ C₂ * qM d w) →
          guoNuMem d γ b g → Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) ≤
            C_k1 * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2 := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hI_v : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2) volume := by
    have hν_m : Measurable (guoCollisionFreq d γ b) :=
      (contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable
    have hm : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
        (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2) volume :=
      (hν_m.inv.mul ((((continuous_const.add
        (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).rpow_const
          (fun _ ↦ Or.inr (by linarith))).mul
        (contDiff_qM d).continuous).measurable.pow_const 2)).aestronglyMeasurable
    refine ((integrable_poly_mul_qM d 6).const_mul ν₀⁻¹).mono' hm (.of_forall fun v ↦ ?_)
    have hν_pos := guoNu_pos hd hγ₀ hγ₁ hb v
    have hν_inv : (guoCollisionFreq d γ b v)⁻¹ ≤ ν₀⁻¹ := by
      rw [inv_le_inv₀ hν_pos hν₀]
      have h1 : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ :=
        Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
      exact le_trans (le_mul_of_one_le_right hν₀.le h1) (hbd v).1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))]
    have hpow : ((1 + ‖v‖) ^ (2 + γ)) ^ 2 ≤ (1 + ‖v‖) ^ 6 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
      calc (1 + ‖v‖) ^ ((2 + γ) * 2) ≤ (1 + ‖v‖) ^ (6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) (by linarith)
        _ = (1 + ‖v‖) ^ 6 := Real.rpow_natCast _ 6
    have hqm_sq : (qM d v) ^ 2 ≤ qM d v := by
      calc (qM d v) ^ 2 = qM d v * qM d v := sq _
        _ ≤ 1 * qM d v := mul_le_mul_of_nonneg_right (qM_le_one v) (qM_pos v).le
        _ = qM d v := one_mul _
    calc (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2
        ≤ ν₀⁻¹ * (((1 + ‖v‖) ^ (2 + γ)) ^ 2 * (qM d v) ^ 2) := by
          rw [mul_pow]
          exact mul_le_mul hν_inv (le_refl _) (by positivity) (inv_nonneg.mpr hν₀.le)
      _ ≤ ν₀⁻¹ * ((1 + ‖v‖) ^ 6 * qM d v) := by gcongr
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
      calc (qM d u) ^ 2 = qM d u * qM d u := sq _
        _ ≤ 1 * qM d u := mul_le_mul_of_nonneg_right (qM_le_one u) (qM_pos u).le
        _ = qM d u := one_mul _
    exact mul_le_mul hpow hqm_sq (sq_nonneg _) (by positivity)
  let I_v : ℝ := ∫ v, (guoCollisionFreq d γ b v)⁻¹ * ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2
  let I_s : ℝ := ∫ u, ((1 + ‖u‖) ^ γ * qM d u) ^ 2
  have hI_v_nn : 0 ≤ I_v := integral_nonneg fun v ↦
    mul_nonneg (inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le) (sq_nonneg _)
  have hI_s_nn : 0 ≤ I_s := integral_nonneg fun _ ↦ sq_nonneg _
  let C_k1 : ℝ := (gradCutoffConst d b) ^ 2 * I_s * I_v
  refine ⟨C_k1, by positivity, fun {K} hK {f₁ f₂ g} {C₁ C₂} hC₁ hC₂
      hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu hg_l2 ↦ ?_⟩
  have hK_nn : 0 ≤ K := by linarith
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have hgs_int : Integrable (fun u ↦ ((1 + ‖u‖) ^ γ * qM d u) * |g u|) volume := by
    have hm : AEStronglyMeasurable (fun u ↦ ((1 + ‖u‖) ^ γ * qM d u) * |g u|) volume :=
      ((((continuous_const.add
        (continuous_norm (E := EuclideanSpace ℝ (Fin d)))).rpow_const
          (fun _ ↦ Or.inr hγ₀)).mul
        (contDiff_qM d).continuous).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable hg_nu.1))
    have hg_abs_sq : Integrable (fun u ↦ (|g u|) ^ 2) volume :=
      hg_l2.congr (.of_forall fun u ↦ (sq_abs _).symm)
    refine (hI_s.add hg_abs_sq).mono' hm (.of_forall fun u ↦ ?_)
    have hrp_nn : 0 ≤ (1 + ‖u‖) ^ γ * qM d u :=
      mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _) (qM_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg hrp_nn (abs_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg ((1 + ‖u‖) ^ γ * qM d u - |g u|)]
  have hCS : (∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) ^ 2 ≤
      I_s * ∫ u, (g u) ^ 2 := by
    have hg_abs_sq : Integrable (fun u ↦ (|g u|) ^ 2) volume :=
      hg_l2.congr (.of_forall fun u ↦ (sq_abs _).symm)
    have hcs := integral_sq_mul_le hI_s hg_abs_sq hgs_int
    simpa only [sq_abs] using hcs
  have hpt : ∀ v, |velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v| ≤
      (gradCutoffConst d b * C₁ * C₂ * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) *
        ((1 + ‖v‖) ^ (2 + γ) * qM d v) := fun v ↦ by
    have hint_k1 :
        Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * g vStar) volume := by
      have hm_s : AEStronglyMeasurable
          (fun vStar ↦ ‖v - vStar‖ ^ γ * f₂ vStar * g vStar) volume :=
        ((((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
          (fun _ ↦ Or.inr hγ₀)).measurable.mul hf₂_m).aestronglyMeasurable.mul hg_nu.1)
      refine (hgs_int.const_mul (C₂ * (1 + ‖v‖) ^ γ)).mono'
        hm_s (.of_forall fun vStar ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hsub : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
        have h1 : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
          have := norm_sub_le v vStar
          nlinarith [norm_nonneg v, norm_nonneg vStar]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) h1 hγ₀
      have hrp_nn : 0 ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ :=
        mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
          (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
      calc ‖v - vStar‖ ^ γ * |f₂ vStar| * |g vStar|
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * (C₂ * qM d vStar) * |g vStar| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsub (hf₂_bd vStar) (abs_nonneg _) hrp_nn) (abs_nonneg _)
        _ = (C₂ * (1 + ‖v‖) ^ γ) *
              (((1 + ‖vStar‖) ^ γ * qM d vStar) * |g vStar|) := by ring
    rw [guoK1Split_def, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (velTruncWeight_nonneg K v), abs_of_nonneg hcb_nn]
    have hnorm_int : |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar| ≤
        (C₂ * (1 + ‖v‖) ^ γ) *
          ∫ vStar, ((1 + ‖vStar‖) ^ γ * qM d vStar) * |g vStar| := by
      rw [← integral_const_mul, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hint_k1.norm (hgs_int.const_mul _) fun vStar ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      have hsub : ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
        have h1 : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
          have := norm_sub_le v vStar
          nlinarith [norm_nonneg v, norm_nonneg vStar]
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (norm_nonneg _) h1 hγ₀
      have hrp_nn : 0 ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ :=
        mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
          (Real.rpow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _)
      calc ‖v - vStar‖ ^ γ * |f₂ vStar| * |g vStar|
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * (C₂ * qM d vStar) * |g vStar| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsub (hf₂_bd vStar) (abs_nonneg _) hrp_nn) (abs_nonneg _)
        _ = (C₂ * (1 + ‖v‖) ^ γ) *
              (((1 + ‖vStar‖) ^ γ * qM d vStar) * |g vStar|) := by ring
    have hwv := velTruncWeight_le_one_add_norm_sq hK_nn v
    have h12 : velTruncWeight K v * (gradCutoffConst d b * |f₁ v|) ≤
        gradCutoffConst d b * C₁ * ((1 + ‖v‖) ^ 2 * qM d v) := by
      calc velTruncWeight K v * (gradCutoffConst d b * |f₁ v|)
          ≤ (1 + ‖v‖) ^ 2 * (gradCutoffConst d b * (C₁ * qM d v)) :=
            mul_le_mul hwv (mul_le_mul_of_nonneg_left (hf₁_bd v) hcb_nn)
              (mul_nonneg hcb_nn (abs_nonneg _)) (sq_nonneg _)
        _ = gradCutoffConst d b * C₁ * ((1 + ‖v‖) ^ 2 * qM d v) := by ring
    have h12_nn : 0 ≤ gradCutoffConst d b * C₁ * ((1 + ‖v‖) ^ 2 * qM d v) :=
      mul_nonneg (mul_nonneg hcb_nn hC₁) (mul_nonneg (sq_nonneg _) (qM_pos v).le)
    have hprod := mul_le_mul h12 hnorm_int (abs_nonneg _) h12_nn
    have hpow_add : (1 + ‖v‖) ^ 2 * (1 + ‖v‖) ^ γ = (1 + ‖v‖) ^ (2 + γ) := by
      rw [← Real.rpow_natCast (1 + ‖v‖) 2, ← Real.rpow_add (by positivity)]
      congr 1
    calc velTruncWeight K v * (gradCutoffConst d b * |f₁ v| *
          |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar|)
        = (velTruncWeight K v * (gradCutoffConst d b * |f₁ v|)) *
            |∫ vStar, ‖v - vStar‖ ^ γ * f₂ vStar * g vStar| := by ring
      _ ≤ (gradCutoffConst d b * C₁ * ((1 + ‖v‖) ^ 2 * qM d v)) *
            ((C₂ * (1 + ‖v‖) ^ γ) * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) := hprod
      _ = (gradCutoffConst d b * C₁ * C₂ * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) *
            (((1 + ‖v‖) ^ 2 * (1 + ‖v‖) ^ γ) * qM d v) := by ring
      _ = (gradCutoffConst d b * C₁ * C₂ * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) *
            ((1 + ‖v‖) ^ (2 + γ) * qM d v) := by rw [hpow_add]
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) volume := by
    have hνm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    obtain ⟨_, _, hK1_le⟩ := integrable_inv_nu_sq_guoK1Split_le hd hγ₀ hγ₁ hb
    have hK1_aem := (hK1_le hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu).1
    exact hνm.mul
      (((measurable_velTruncWeight (d := d) K).aestronglyMeasurable.mul hK1_aem).pow 2)
  let C_lhs : ℝ :=
    (gradCutoffConst d b * C₁ * C₂ * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) ^ 2
  have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2 ≤
      C_lhs * ((guoCollisionFreq d γ b v)⁻¹ *
        ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2) := fun v ↦ by
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    have hsq : (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2 ≤
        C_lhs * ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2 := by
      rw [← sq_abs (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v)]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
      rw [mul_pow] at h1
      exact h1
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * (C_lhs * ((1 + ‖v‖) ^ (2 + γ) * qM d v) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hν_nn
      _ = _ := by ring
  have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) volume :=
    integrable_inv_nu_mul_sq_of_dom hd hγ₀ hγ₁ hb (hI_v.const_mul C_lhs) hm_lhs hdom
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) ≤ C_lhs * I_v := by
    rw [← integral_const_mul]
    exact integral_mono hInt (hI_v.const_mul C_lhs) hdom
  have hClhs_le : C_lhs ≤
      (gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2 * (I_s * ∫ u, (g u) ^ 2) := by
    dsimp only [C_lhs]
    calc (gradCutoffConst d b * C₁ * C₂ * ∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) ^ 2
        = (gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2 *
            (∫ u, ((1 + ‖u‖) ^ γ * qM d u) * |g u|) ^ 2 := by ring
      _ ≤ (gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2 * (I_s * ∫ u, (g u) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (by positivity)
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2)
      ≤ C_lhs * I_v := hmono
    _ ≤ ((gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2 * (I_s * ∫ u, (g u) ^ 2)) * I_v :=
        mul_le_mul_of_nonneg_right hClhs_le hI_v_nn
    _ = C_k1 * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2 := by dsimp [C_k1]; ring

lemma exists_velTruncWeight_guoKSplit_absorb {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {C₁ C₂ C'₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC'₂ : 0 ≤ C'₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_abs : ℝ, 0 ≤ C_abs ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {f₁ f₂ g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg : ℝ}, 0 ≤ Mg →
          Measurable f₁ → Measurable f₂ → Measurable g →
          (∀ w, |f₁ w| ≤ C₁ * qM d w) →
          (∀ w, |f₂ w| ≤ C₂ * qM d w) →
          (∀ w, ‖w‖ ^ 2 * |f₂ w| ≤ C'₂ * qM d w) →
          (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
          Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2) ≤
            ε * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
              C_abs * (guoNuNormSq d γ b g + ∫ u, (g u) ^ 2) := by
  obtain ⟨C_tg, hC_tg, hTailG⟩ := velTruncWeight_guoK2GainSplit_tail_le hd hγ₀ hγ₁ hb
  obtain ⟨C_ts, hC_ts, hTailS⟩ := velTruncWeight_guoK2StarSplit_tail_le hd hγ₀ hγ₁ hb
  obtain ⟨C_k1, hC_k1, hK1⟩ := velTruncWeight_guoK1Split_le hd hγ₀ hγ₁ hb
  have hcb_pos : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
  have h_tend : Tendsto (fun n : ℕ ↦
      5 * (C_tg + C_ts) *
        (gradProfileL1Norm d (fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s) /
          gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2) atTop (𝓝 0) := by
    have h1 := ((tendsto_gradProfileL1Norm_sub_symCutoffTrunc hb).div_const
      (gradCutoffConst d b)).pow 2
    have h2 := (h1.const_mul (5 * (C_tg + C_ts))).mul_const ((C₁ * C₂) ^ 2)
    simpa only [zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_mul] using h2
  obtain ⟨n, hn⟩ := (h_tend.eventually (gt_mem_nhds hε)).exists
  let ψ : ℝ → ℝ := symCutoffTrunc b n
  let δ : ℝ → ℝ := fun s ↦ symCutoffProfile b s - symCutoffTrunc b n s
  have hψ_m : Measurable ψ := measurable_symCutoffTrunc b n
  have hψ_int := integrableOn_symCutoffTrunc hb n
  have hδ_m : Measurable δ := (measurable_symCutoffProfile b).sub hψ_m
  have hδ_nn : ∀ s, 0 ≤ δ s := fun s ↦ sub_nonneg.mpr (symCutoffTrunc_le_profile b n s)
  have hδ_even : ∀ s, δ (-s) = δ s := fun s ↦ by
    dsimp only [δ]; rw [symCutoffProfile_neg b s, symCutoffTrunc_neg b n s]
  have hδ_int : IntegrableOn (fun s ↦ |δ s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
    refine ((symCutoffProfile_integrableOn hb).add hψ_int).mono' ?_ ?_
    · exact ((continuous_abs.measurable.comp hδ_m).mul
        (measurable_gradProfileWeight d)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s hs ↦ ?_)
      have hw : 0 ≤ gradProfileWeight d s := gradProfileWeight_nonneg hs
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hw)]
      dsimp only [Pi.add_apply, δ]
      nlinarith [abs_sub (symCutoffProfile b s) (symCutoffTrunc b n s)]
  obtain ⟨C_trg, hC_trg, hTruncG⟩ :=
    velTruncWeight_guoK2GainSplit_trunc_le hd hγ₀ hγ₁ hb n
  obtain ⟨C_trs, hC_trs, hTruncS⟩ :=
    velTruncWeight_guoK2StarSplit_trunc_le hd hγ₀ hγ₁ hb n
  let C_tail : ℝ := 5 * (C_tg + C_ts) *
    (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 * (C₁ * C'₂) ^ 2
  let C_tr : ℝ := 5 * (C_trg + C_trs + C_k1) * (C₁ * C₂) ^ 2
  let C_abs : ℝ := max C_tail C_tr
  have hC_tail_nn : 0 ≤ C_tail := by positivity
  have hC_tr_nn : 0 ≤ C_tr := by positivity
  refine ⟨C_abs, le_trans hC_tail_nn (le_max_left _ _),
    fun {K} hK {f₁ f₂ g} {Mg} hMg hf₁_m hf₂_m hg_m
      hf₁_bd hf₂_bd hf₂_n2 hg_bd hg_nu hg_l2 ↦ ?_⟩
  obtain ⟨hInt_tg, hBd_tg⟩ := hTruncG hK hC₁ hC₂ hMg hf₁_m hf₂_m hg_m
    hf₁_bd hf₂_bd hg_bd hg_nu hg_l2
  obtain ⟨hInt_ts, hBd_ts⟩ := hTruncS hK hC₁ hC₂ hMg hf₁_m hf₂_m hg_m
    hf₁_bd hf₂_bd hg_bd hg_nu hg_l2
  obtain ⟨hInt_dg, hBd_dg⟩ := hTailG hδ_m hδ_nn hδ_even hδ_int hK hC₁ hC₂ hC'₂ hMg
    hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hf₂_n2 hg_bd hg_nu
  obtain ⟨hInt_ds, hBd_ds⟩ := hTailS hδ_m hδ_nn hδ_int hK hC₁ hC₂ hC'₂ hMg
    hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hf₂_n2 hg_bd hg_nu
  obtain ⟨hInt_k1, hBd_k1⟩ := hK1 hK hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu hg_l2
  have hcont_star : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVelStar r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVelStar_apply]; fun_prop
  have hcont_vel : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      elasticPostVel r.1 r.2.1 r.2.2) := by
    simp only [elasticPostVel_apply]; fun_prop
  have hsplit_eq : ∀ v, guoKSplit d γ b f₁ f₂ g v =
      guoK2GainSplit d γ ψ f₁ f₂ g v + guoK2GainSplit d γ δ f₁ f₂ g v +
        guoK2StarSplit d γ ψ f₁ f₂ g v + guoK2StarSplit d γ δ f₁ f₂ g v -
        guoK1Split d γ b f₁ f₂ g v := fun v ↦ by
    have hprof : ∀ s, symCutoffProfile b s = ψ s + δ s := fun s ↦ by
      dsimp only [ψ, δ]; ring
    have hg_add : guoK2GainSplit d γ (symCutoffProfile b) f₁ f₂ g v =
        guoK2GainSplit d γ ψ f₁ f₂ g v + guoK2GainSplit d γ δ f₁ f₂ g v := by
      rw [guoK2GainSplit_def, guoK2GainSplit_def, guoK2GainSplit_def]
      simp_rw [hprof]
      exact postSplit_add_prof_of_bdd hd hγ₀ hγ₁ hψ_m hδ_m hψ_int hδ_int
        hcont_star hcont_vel hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
    have hs_add : guoK2StarSplit d γ (symCutoffProfile b) f₁ f₂ g v =
        guoK2StarSplit d γ ψ f₁ f₂ g v + guoK2StarSplit d γ δ f₁ f₂ g v := by
      rw [guoK2StarSplit_def, guoK2StarSplit_def, guoK2StarSplit_def]
      simp_rw [hprof]
      exact postSplit_add_prof_of_bdd hd hγ₀ hγ₁ hψ_m hδ_m hψ_int hδ_int
        hcont_vel hcont_star hC₁ hC₂ hMg hf₁_m hf₂_m hg_m hf₁_bd hf₂_bd hg_bd v
    rw [guoKSplit_def, hg_add, hs_add]; ring
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2) volume := by
    have hνm : AEStronglyMeasurable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹) volume :=
      ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.inv₀
        (fun v ↦ (guoNu_pos hd hγ₀ hγ₁ hb v).ne')).measurable.aestronglyMeasurable
    obtain ⟨_, _, hKS⟩ := integrable_inv_nu_sq_guoKSplit_le hd hγ₀ hγ₁ hb
    have hKS_aem := (hKS hC₁ hC₂ hf₁_m hf₂_m hf₁_bd hf₂_bd hg_nu).1
    exact hνm.mul
      (((measurable_velTruncWeight (d := d) K).aestronglyMeasurable.mul hKS_aem).pow 2)
  have hRHS_int : Integrable (fun v ↦ 5 * (
      (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 +
      (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v) ^ 2 +
      (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 +
      (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v) ^ 2 +
      (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2)) volume :=
    ((((hInt_tg.add hInt_dg).add hInt_ts).add hInt_ds).add hInt_k1).const_mul 5
  have hdom : ∀ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2 ≤ 5 * (
        (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) := fun v ↦ by
    have hν_nn : 0 ≤ (guoCollisionFreq d γ b v)⁻¹ :=
      inv_nonneg.mpr (guoNu_pos hd hγ₀ hγ₁ hb v).le
    have h5 : ∀ x₁ x₂ x₃ x₄ x₅ : ℝ, (x₁ + x₂ + x₃ + x₄ - x₅) ^ 2 ≤
        5 * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 + x₅ ^ 2) :=
      fun x₁ x₂ x₃ x₄ x₅ ↦ by
        nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (x₁ - x₃), sq_nonneg (x₁ - x₄),
          sq_nonneg (x₁ + x₅), sq_nonneg (x₂ - x₃), sq_nonneg (x₂ - x₄),
          sq_nonneg (x₂ + x₅), sq_nonneg (x₃ - x₄),
          sq_nonneg (x₃ + x₅), sq_nonneg (x₄ + x₅)]
    have hsq : (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2 ≤ 5 * (
        (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 +
        (velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v) ^ 2 +
        (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 +
        (velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v) ^ 2 +
        (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) := by
      rw [hsplit_eq v]
      have h1 : velTruncWeight K v * (guoK2GainSplit d γ ψ f₁ f₂ g v +
          guoK2GainSplit d γ δ f₁ f₂ g v + guoK2StarSplit d γ ψ f₁ f₂ g v +
          guoK2StarSplit d γ δ f₁ f₂ g v - guoK1Split d γ b f₁ f₂ g v) =
          velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v +
          velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v +
          velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v +
          velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v -
          velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v := by ring
      rw [h1]
      exact h5 _ _ _ _ _
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ * (5 * (
            (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 +
            (velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v) ^ 2 +
            (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 +
            (velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v) ^ 2 +
            (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq hν_nn
      _ = _ := by ring
  have hInt : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2) volume :=
    integrable_inv_nu_mul_sq_of_dom hd hγ₀ hγ₁ hb hRHS_int hm_lhs hdom
  refine ⟨hInt, ?_⟩
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2) ≤
      5 * ((∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2) +
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v) ^ 2) +
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2) +
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v) ^ 2) +
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2)) := by
    calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
          (velTruncWeight K v * guoKSplit d γ b f₁ f₂ g v) ^ 2)
        ≤ ∫ v, 5 * (
            (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2GainSplit d γ ψ f₁ f₂ g v) ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2GainSplit d γ δ f₁ f₂ g v) ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2StarSplit d γ ψ f₁ f₂ g v) ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK2StarSplit d γ δ f₁ f₂ g v) ^ 2 +
            (guoCollisionFreq d γ b v)⁻¹ *
              (velTruncWeight K v * guoK1Split d γ b f₁ f₂ g v) ^ 2) :=
          integral_mono hInt hRHS_int hdom
      _ = _ := by
          rw [integral_const_mul]
          congr 1
          refine (integral_add
            (((hInt_tg.add hInt_dg).add hInt_ts).add hInt_ds) hInt_k1).trans ?_
          refine congrArg (· + _)
            ((integral_add ((hInt_tg.add hInt_dg).add hInt_ts) hInt_ds).trans ?_)
          refine congrArg (· + _) ((integral_add (hInt_tg.add hInt_dg) hInt_ts).trans ?_)
          exact congrArg (· + _) (integral_add hInt_tg hInt_dg)
  have hwg_nn : 0 ≤ guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) :=
    guoNuNormSq_nonneg hd hγ₀ hγ₁ hb _
  have hg_nn : 0 ≤ guoNuNormSq d γ b g := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb g
  have hgl2_nn : 0 ≤ ∫ u, (g u) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le :
      5 * ((C_trg * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2) +
        (C_tg * (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 *
          ((C₁ * C₂) ^ 2 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            (C₁ * C'₂) ^ 2 * guoNuNormSq d γ b g)) +
        (C_trs * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2) +
        (C_ts * (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 *
          ((C₁ * C₂) ^ 2 * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            (C₁ * C'₂) ^ 2 * guoNuNormSq d γ b g)) +
        (C_k1 * (C₁ * C₂) ^ 2 * ∫ u, (g u) ^ 2)) =
      (5 * (C_tg + C_ts) * (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2) *
          guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
        C_tail * guoNuNormSq d γ b g + C_tr * ∫ u, (g u) ^ 2 := by
    dsimp only [C_tail, C_tr]; ring
  have h5_comb := hmono.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add hBd_tg hBd_dg) hBd_ts) hBd_ds) hBd_k1)
    (by norm_num))
  rw [hsum_le] at h5_comb
  have heps_term :
      (5 * (C_tg + C_ts) * (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 * (C₁ * C₂) ^ 2) *
          guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) ≤
        ε * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) :=
    mul_le_mul_of_nonneg_right hn.le hwg_nn
  have hc_term : C_tail * guoNuNormSq d γ b g + C_tr * ∫ u, (g u) ^ 2 ≤
      C_abs * (guoNuNormSq d γ b g + ∫ u, (g u) ^ 2) := by
    dsimp only [C_abs]
    calc C_tail * guoNuNormSq d γ b g + C_tr * ∫ u, (g u) ^ 2
        ≤ max C_tail C_tr * guoNuNormSq d γ b g + max C_tail C_tr * ∫ u, (g u) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hg_nn)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hgl2_nn)
      _ = _ := by ring
  exact h5_comb.trans (by
    calc (5 * (C_tg + C_ts) * (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 *
            (C₁ * C₂) ^ 2) * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
          C_tail * guoNuNormSq d γ b g + C_tr * ∫ u, (g u) ^ 2
        = (5 * (C_tg + C_ts) * (gradProfileL1Norm d δ / gradCutoffConst d b) ^ 2 *
            (C₁ * C₂) ^ 2) * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
          (C_tail * guoNuNormSq d γ b g + C_tr * ∫ u, (g u) ^ 2) := by ring
      _ ≤ ε * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
            C_abs * (guoNuNormSq d γ b g + ∫ u, (g u) ^ 2) :=
          add_le_add heps_term hc_term)

lemma exists_velTruncWeight_guoLinearK_absorb {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C_abs : ℝ, 0 ≤ C_abs ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg : ℝ}, 0 ≤ Mg →
          Measurable g → (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
          Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoLinearK d γ b g v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoLinearK d γ b g v) ^ 2) ≤
            ε * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
              C_abs * (guoNuNormSq d γ b g + ∫ u, (g u) ^ 2) := by
  obtain ⟨C'₂, hC'₂, hpoly⟩ := exists_poly_mul_qM_le d 2
  obtain ⟨C_abs, hC_abs, hAbs⟩ := exists_velTruncWeight_guoKSplit_absorb
    hd hγ₀ hγ₁ hb zero_le_one zero_le_one hC'₂ hε
  refine ⟨C_abs, hC_abs, fun {K} hK {g} {Mg} hMg hg_m hg_bd hg_nu hg_l2 ↦ ?_⟩
  have hM_m : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (standardMaxwellian d w)) :=
    (contDiff_sqrt_standardMaxwellian d).continuous.measurable
  have hM_bd : ∀ w : EuclideanSpace ℝ (Fin d),
      |Real.sqrt (standardMaxwellian d w)| ≤ 1 * qM d w := fun w ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← qM_sq w, sq, one_mul]
    exact (mul_le_mul_of_nonneg_right (qM_le_one w) (qM_pos w).le).trans_eq (one_mul _)
  have hM_n2 : ∀ w : EuclideanSpace ℝ (Fin d),
      ‖w‖ ^ 2 * |Real.sqrt (standardMaxwellian d w)| ≤ C'₂ * qM d w := fun w ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← qM_sq w]
    have hw2 : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg w) (by linarith [norm_nonneg w]) 2
    calc ‖w‖ ^ 2 * qM d w ^ 2
        = (‖w‖ ^ 2 * qM d w) * qM d w := by ring
      _ ≤ ((1 + ‖w‖) ^ 2 * qM d w) * qM d w :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hw2 (qM_pos w).le) (qM_pos w).le
      _ ≤ C'₂ * qM d w := mul_le_mul_of_nonneg_right (hpoly w) (qM_pos w).le
  have heq : (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (velTruncWeight K v * guoLinearK d γ b g v) ^ 2) =
      fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
        (velTruncWeight K v * guoKSplit d γ b
          (fun w ↦ Real.sqrt (standardMaxwellian d w))
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) g v) ^ 2 := by
    ext v; rw [guoKSplit_sqrt_maxwellian]
  rw [heq]
  exact hAbs hK hMg hM_m hM_m hg_m hM_bd hM_bd hM_n2 hg_bd hg_nu hg_l2

lemma exists_velTruncWeight_guoKSplit_sqrtM_deriv_absorb {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (p q : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_abs : ℝ, 0 ≤ C_abs ∧
      ∀ {K : ℝ}, 1 ≤ K →
        ∀ {g : EuclideanSpace ℝ (Fin d) → ℝ} {Mg : ℝ}, 0 ≤ Mg →
          Measurable g → (∀ w, |g w| ≤ Mg) → guoNuMem d γ b g →
          Integrable (fun u ↦ (g u) ^ 2) volume →
          Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoKSplit d γ b
              (velOnlyMultiDeriv p (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              g v) ^ 2) volume ∧
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (velTruncWeight K v * guoKSplit d γ b
              (velOnlyMultiDeriv p (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              (velOnlyMultiDeriv q (fun w ↦ Real.sqrt (standardMaxwellian d w)))
              g v) ^ 2) ≤
            ε * guoNuNormSq d γ b (fun u ↦ velTruncWeight K u * g u) +
              C_abs * (guoNuNormSq d γ b g + ∫ u, (g u) ^ 2) := by
  have hp_dec := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv p
  have hq_dec := (hasQMDecay_sqrt_standardMaxwellian d).velOnlyMultiDeriv q
  obtain ⟨C₁, hC₁, hp_bd0⟩ := hp_dec.2 0
  obtain ⟨C₂, hC₂, hq_bd0⟩ := hq_dec.2 0
  obtain ⟨Cq_w, hCq_w, hq_w_bd⟩ := exists_velOnlyMultiDeriv_sqrt_maxwellian_bound (d := d) q
  obtain ⟨Cm_q, hCm_q, hpoly_q⟩ := exists_poly_mul_qM_le d (∑ i, q i + 2)
  let C'₂ : ℝ := Cq_w * Cm_q
  have hC'₂ : 0 ≤ C'₂ := mul_nonneg hCq_w hCm_q
  obtain ⟨C_abs, hC_abs, hAbs⟩ :=
    exists_velTruncWeight_guoKSplit_absorb hd hγ₀ hγ₁ hb hC₁ hC₂ hC'₂ hε
  refine ⟨C_abs, hC_abs, fun {K} hK {g} {Mg} hMg hg_m hg_bd hg_nu hg_l2 ↦ ?_⟩
  have hp_bd : ∀ w, |velOnlyMultiDeriv p (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
      C₁ * qM d w := fun w ↦ by
    simpa only [velOnlyMultiDeriv_zero] using hp_bd0 w
  have hq_bd : ∀ w, |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤
      C₂ * qM d w := fun w ↦ by
    simpa only [velOnlyMultiDeriv_zero] using hq_bd0 w
  have hq_n2 : ∀ w, ‖w‖ ^ 2 *
      |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w| ≤ C'₂ * qM d w :=
    fun w ↦ by
      have hw2 : ‖w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg w) (by linarith [norm_nonneg w]) 2
      calc ‖w‖ ^ 2 * |velOnlyMultiDeriv q (fun u ↦ Real.sqrt (standardMaxwellian d u)) w|
          ≤ (1 + ‖w‖) ^ 2 * (Cq_w * (1 + ‖w‖) ^ (∑ i, q i) *
              Real.sqrt (standardMaxwellian d w)) :=
            mul_le_mul hw2 (hq_w_bd w) (abs_nonneg _) (sq_nonneg _)
        _ = Cq_w * (((1 + ‖w‖) ^ (∑ i, q i + 2) * qM d w) * qM d w) := by
            rw [← qM_sq w, sq, pow_add]; ring
        _ ≤ Cq_w * (Cm_q * qM d w) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hpoly_q w) (qM_pos w).le) hCq_w
        _ = C'₂ * qM d w := by dsimp [C'₂]; ring
  exact hAbs hK hMg hp_dec.1.continuous.measurable
    hq_dec.1.continuous.measurable hg_m hp_bd hq_bd hq_n2 hg_bd hg_nu hg_l2

end WeightedGuoKSplitAbsorb

end MeasureTheory
