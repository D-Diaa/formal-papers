/-
Copyright (c) 2026 The PaperLib Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib Authors
-/
module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelOp

/-!
# Uniform-in-`K` `Γ_{θ_R}` `L²` Bounds with `velTruncWeight`

1. Uniform-in-`K` `L²_v` bounds for `velTruncWeight K * guoGammaPhaseShiftOp` (gain and loss).
2. `velTruncWeight K`-weighted torus Sobolev embedding `integral_velTruncWeight_mul_sq_le_torus`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace Topology BigOperators

namespace MeasureTheory

section WeightedGuoGamma

lemma integrable_sq_of_velTruncWeight_mul_sq {d : ℕ} {K : ℝ} (hK : 1 ≤ K)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g)
    (hwg : Integrable (fun v ↦ (velTruncWeight K v * g v) ^ 2) volume) :
    Integrable (fun v ↦ (g v) ^ 2) volume ∧
      (∫ v, (g v) ^ 2) ≤ ∫ v, (velTruncWeight K v * g v) ^ 2 := by
  have hle : ∀ v, (g v) ^ 2 ≤ (velTruncWeight K v * g v) ^ 2 := fun v ↦ by
    have hw1 : 1 ≤ (velTruncWeight K v) ^ 2 :=
      one_le_pow₀ (one_le_velTruncWeight hK v)
    calc (g v) ^ 2 = 1 * (g v) ^ 2 := (one_mul _).symm
      _ ≤ (velTruncWeight K v) ^ 2 * (g v) ^ 2 :=
          mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
      _ = (velTruncWeight K v * g v) ^ 2 := (mul_pow _ _ _).symm
  have hint : Integrable (fun v ↦ (g v) ^ 2) volume := by
    refine hwg.mono' (hg_m.pow_const 2).aestronglyMeasurable (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle v
  exact ⟨hint, integral_mono hint hwg hle⟩

private lemma integrable_guoGammaGain_integrand_of_bdd {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (R : ℝ)
    {f₁ A₀ B₀ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ MA MB : ℝ}
    (hC₁ : 0 ≤ C₁) (_hMA : 0 ≤ MA) (_hMB : 0 ≤ MB)
    (hf₁_m : Measurable f₁) (hA_m : Measurable A₀) (hB_m : Measurable B₀)
    (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    (hA_bd : ∀ w, |A₀ w| ≤ MA) (hB_bd : ∀ w, |B₀ w| ≤ MB)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
        thetaR γ R p.1 * (f₁ (v - p.1) * A₀ (v - gainShiftA d p.1 p.2) *
          B₀ (v - gainShiftB d p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
  let C_exp : ℝ := Real.exp (1 / 8) * (2 * Real.pi) ^ (-(d : ℝ) / 8)
  have hbase := integrable_prod_kernel_exp_div_16 hd hγ₀ hγ₁
    (measurable_symCutoffProfile b) (symCutoffProfile_integrableOn hb) v
  have hm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
          thetaR γ R p.1 * (f₁ (v - p.1) * A₀ (v - gainShiftA d p.1 p.2) *
            B₀ (v - gainShiftB d p.1 p.2)))
      (volume.prod (sphereSurfaceMeasure d)) := by
    have hm1 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1‖ ^ γ) :=
      (continuous_norm.comp continuous_fst).measurable.pow_const γ
    have hm2 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)) :=
      (measurable_symCutoffProfile b).comp (continuous_inner.measurable.div
        (continuous_norm.comp continuous_fst).measurable)
    have hm3 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          thetaR γ R p.1) :=
      (measurable_thetaR γ R).comp measurable_fst
    have hm4 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          f₁ (v - p.1)) :=
      hf₁_m.comp (continuous_const.sub continuous_fst).measurable
    have hm5 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          A₀ (v - gainShiftA d p.1 p.2)) :=
      hA_m.comp (continuous_const.sub (continuous_gainShiftA d)).measurable
    have hm6 : Measurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B₀ (v - gainShiftB d p.1 p.2)) :=
      hB_m.comp (continuous_const.sub (continuous_gainShiftB d)).measurable
    exact (((hm1.mul hm2).mul hm3).mul ((hm4.mul hm5).mul hm6)).aestronglyMeasurable
  refine (hbase.const_mul (C₁ * C_exp * MA * MB)).mono' hm (.of_forall fun p ↦ ?_)
  have hqM := qM_ball_le v (w := p.1) (Metric.mem_ball_self zero_lt_one)
  have hf1 : |f₁ (v - p.1)| ≤ C₁ * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16)) :=
    (hf₁_bd _).trans (mul_le_mul_of_nonneg_left hqM hC₁)
  have hth : |thetaR γ R p.1| ≤ 1 := by
    rw [abs_of_nonneg (thetaR_nonneg γ R p.1)]
    exact thetaR_le_one hγ₀ R p.1
  have hCexp_nn : 0 ≤ C_exp := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p.1) γ)]
  have hprod : |f₁ (v - p.1)| * |A₀ (v - gainShiftA d p.1 p.2)| *
      |B₀ (v - gainShiftB d p.1 p.2)| ≤
      (C₁ * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16))) * MA * MB := by
    have h12 : |f₁ (v - p.1)| * |A₀ (v - gainShiftA d p.1 p.2)| ≤
        (C₁ * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16))) * MA :=
      mul_le_mul hf1 (hA_bd _) (abs_nonneg _) (by positivity)
    exact mul_le_mul h12 (hB_bd _) (abs_nonneg _) (by positivity)
  have hker : ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
      |thetaR γ R p.1| ≤
      ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| * 1 :=
    mul_le_mul_of_nonneg_left hth
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg p.1) γ) (abs_nonneg _))
  calc ‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
        |thetaR γ R p.1| * (|f₁ (v - p.1)| *
        |A₀ (v - gainShiftA d p.1 p.2)| * |B₀ (v - gainShiftB d p.1 p.2)|)
      ≤ (‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| * 1) *
          ((C₁ * (C_exp * Real.exp (-‖v - p.1‖ ^ 2 / 16))) * MA * MB) :=
        mul_le_mul hker hprod (by positivity) (by positivity)
    _ = C₁ * C_exp * MA * MB *
          (‖p.1‖ ^ γ * |symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖)| *
            Real.exp (-‖v - p.1‖ ^ 2 / 16)) := by ring

lemma velTruncWeight_guoGammaPhaseShiftOp_gain_l2_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_gain : ℝ, 0 ≤ C_gain ∧
      ∀ {R : ℝ}, 0 < R →
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ},
        0 ≤ C₁ → Measurable f₁ → (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        {MA MB : ℝ}, 0 ≤ MA → 0 ≤ MB →
        ∀ (x : UnitAddTorus (Fin d)),
        Measurable (A x) → Measurable (B x) →
        (∀ w, |A x w| ≤ MA) → (∀ w, |B x w| ≤ MB) →
        Integrable (fun v ↦ (velTruncWeight K v * A x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v * B x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) volume ∧
        (∫ v, (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) ≤
          C_gain * R ^ (2 * γ) * C₁ ^ 2 *
            ((∫ v, (velTruncWeight K v * A x v) ^ 2) * (∫ v, (B x v) ^ 2) +
              (∫ v, (A x v) ^ 2) * (∫ v, (velTruncWeight K v * B x v) ^ 2)) := by
  obtain ⟨C_r, hC_r, hGain⟩ := exists_vel_gain_thetaR_l2_const hd hγ₀ hb
  refine ⟨8 * C_r, by positivity, fun {R} hR {K} hK {f₁} {C₁} hC₁ hf₁_m hf₁_bd
      {A B} {MA MB} hMA hMB x hAm hBm hMA_bd hMB_bd hwA_l2 hwB_l2 ↦ ?_⟩
  obtain ⟨hA_l2, _⟩ := integrable_sq_of_velTruncWeight_mul_sq hK hAm hwA_l2
  obtain ⟨hB_l2, _⟩ := integrable_sq_of_velTruncWeight_mul_sq hK hBm hwB_l2
  let af₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ |f₁ w|
  let aA : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y w ↦ |A y w|
  let aB : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y w ↦ |B y w|
  let wA : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y w ↦ velTruncWeight K w * |A y w|
  let wB : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y w ↦ velTruncWeight K w * |B y w|
  have hw_m : Measurable (velTruncWeight (d := d) K) :=
    measurable_velTruncWeight (d := d) K
  have hw_bd : ∀ w : EuclideanSpace ℝ (Fin d), velTruncWeight K w ≤ K ^ 2 := fun w ↦
    velTruncWeight_le_sq (by linarith) w
  have haf₁_m : Measurable af₁ := continuous_abs.measurable.comp hf₁_m
  have haA_m : Measurable (aA x) := continuous_abs.measurable.comp hAm
  have haB_m : Measurable (aB x) := continuous_abs.measurable.comp hBm
  have hwA_m : Measurable (wA x) := hw_m.mul haA_m
  have hwB_m : Measurable (wB x) := hw_m.mul haB_m
  have haf₁_bd : ∀ w, |af₁ w| ≤ C₁ * qM d w := fun w ↦ by
    dsimp only [af₁]; rw [abs_abs]; exact hf₁_bd w
  have haA_bd : ∀ w, |aA x w| ≤ MA := fun w ↦ by
    dsimp only [aA]; rw [abs_abs]; exact hMA_bd w
  have haB_bd : ∀ w, |aB x w| ≤ MB := fun w ↦ by
    dsimp only [aB]; rw [abs_abs]; exact hMB_bd w
  have hwA_bd : ∀ w, |wA x w| ≤ K ^ 2 * MA := fun w ↦ by
    dsimp only [wA]; rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K w), abs_abs]
    exact mul_le_mul (hw_bd w) (hMA_bd w) (abs_nonneg _) (by positivity)
  have hwB_bd : ∀ w, |wB x w| ≤ K ^ 2 * MB := fun w ↦ by
    dsimp only [wB]; rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K w), abs_abs]
    exact mul_le_mul (hw_bd w) (hMB_bd w) (abs_nonneg _) (by positivity)
  have haA_sq : (fun v ↦ (aA x v) ^ 2) = fun v ↦ (A x v) ^ 2 :=
    funext fun v ↦ sq_abs _
  have haB_sq : (fun v ↦ (aB x v) ^ 2) = fun v ↦ (B x v) ^ 2 :=
    funext fun v ↦ sq_abs _
  have hwA_sq : (fun v ↦ (wA x v) ^ 2) = fun v ↦ (velTruncWeight K v * A x v) ^ 2 :=
    funext fun v ↦ by dsimp only [wA]; rw [mul_pow, sq_abs, ← mul_pow]
  have hwB_sq : (fun v ↦ (wB x v) ^ 2) = fun v ↦ (velTruncWeight K v * B x v) ^ 2 :=
    funext fun v ↦ by dsimp only [wB]; rw [mul_pow, sq_abs, ← mul_pow]
  obtain ⟨hInt0, _⟩ := hGain hR hf₁_m hf₁_bd x hAm hBm hA_l2 hB_l2
  obtain ⟨hInt1, hBd1⟩ := hGain hR haf₁_m haf₁_bd x hwA_m haB_m
    (by simpa only [hwA_sq] using hwA_l2) (by simpa only [haB_sq] using hB_l2)
  obtain ⟨hInt2, hBd2⟩ := hGain hR haf₁_m haf₁_bd x haA_m hwB_m
    (by simpa only [haA_sq] using hA_l2) (by simpa only [hwB_sq] using hwB_l2)
  have hpt : ∀ v, (velTruncWeight K v *
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2 ≤
      8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) af₁ wA aB x v) ^ 2 +
      8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) af₁ aA wB x v) ^ 2 := fun v ↦ by
    have hI_1 := integrable_guoGammaGain_integrand_of_bdd hd hγ₀ hγ₁ hb R
      hC₁ (mul_nonneg (sq_nonneg K) hMA) hMB haf₁_m hwA_m haB_m haf₁_bd hwA_bd haB_bd v
    have hI_2 := integrable_guoGammaGain_integrand_of_bdd hd hγ₀ hγ₁ hb R
      hC₁ hMA (mul_nonneg (sq_nonneg K) hMB) haf₁_m haA_m hwB_m haf₁_bd haA_bd hwB_bd v
    have h_abs : |velTruncWeight K v *
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) f₁ A B x v| ≤
        2 * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) af₁ wA aB x v +
        2 * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) af₁ aA wB x v := by
      rw [abs_mul, abs_of_nonneg (velTruncWeight_nonneg K v),
        guoGammaPhaseShiftOp_def, guoGammaPhaseShiftOp_def, guoGammaPhaseShiftOp_def]
      have h1 : velTruncWeight K v * |∫ p : EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d),
          ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
            (f₁ (v - p.1) * A x (v - gainShiftA d p.1 p.2) *
              B x (v - gainShiftB d p.1 p.2))
          ∂(volume.prod (sphereSurfaceMeasure d))| ≤
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            velTruncWeight K v * |‖p.1‖ ^ γ * symCutoffProfile b
              (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
              (f₁ (v - p.1) * A x (v - gainShiftA d p.1 p.2) *
                B x (v - gainShiftB d p.1 p.2))|
            ∂(volume.prod (sphereSurfaceMeasure d)) :=
        (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
          (velTruncWeight_nonneg K v)).trans_eq (integral_const_mul _ _).symm
      have hI_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          velTruncWeight K v * |‖p.1‖ ^ γ * symCutoffProfile b
            (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
            (f₁ (v - p.1) * A x (v - gainShiftA d p.1 p.2) *
              B x (v - gainShiftB d p.1 p.2))|)
          (volume.prod (sphereSurfaceMeasure d)) :=
        (integrable_guoGammaGain_integrand_of_bdd hd hγ₀ hγ₁ hb R hC₁ hMA hMB
          hf₁_m hAm hBm hf₁_bd hMA_bd hMB_bd v).abs.const_mul _
      have hae : ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
          ∂(volume.prod (sphereSurfaceMeasure d)),
          velTruncWeight K v * |‖p.1‖ ^ γ * symCutoffProfile b
            (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
            (f₁ (v - p.1) * A x (v - gainShiftA d p.1 p.2) *
              B x (v - gainShiftB d p.1 p.2))| ≤
          2 * (‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
            thetaR γ R p.1 * (af₁ (v - p.1) * wA x (v - gainShiftA d p.1 p.2) *
              aB x (v - gainShiftB d p.1 p.2))) +
          2 * (‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
            thetaR γ R p.1 * (af₁ (v - p.1) * aA x (v - gainShiftA d p.1 p.2) *
              wB x (v - gainShiftB d p.1 p.2))) := by
        filter_upwards [ae_norm_eq_one_prod_sphere] with p hp2
        have hker_nn : 0 ≤ ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
            thetaR γ R p.1 * |f₁ (v - p.1)| :=
          mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (symCutoffProfile_nonneg b _)) (thetaR_nonneg γ R p.1)) (abs_nonneg _)
        have hwt := velTruncWeight_le_gainShifts (by linarith : (0 : ℝ) ≤ K) v p.1 p.2 hp2
        have habs_p : |‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
            thetaR γ R p.1 * (f₁ (v - p.1) * A x (v - gainShiftA d p.1 p.2) *
              B x (v - gainShiftB d p.1 p.2))| =
            (‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
              thetaR γ R p.1 * |f₁ (v - p.1)|) *
            (|A x (v - gainShiftA d p.1 p.2)| * |B x (v - gainShiftB d p.1 p.2)|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (norm_nonneg p.1) γ),
            abs_of_nonneg (symCutoffProfile_nonneg b _),
            abs_of_nonneg (thetaR_nonneg γ R p.1)]
          ring
        rw [habs_p]
        dsimp only [af₁, wA, wB, aA, aB]
        calc velTruncWeight K v *
              ((‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
                thetaR γ R p.1 * |f₁ (v - p.1)|) *
              (|A x (v - gainShiftA d p.1 p.2)| * |B x (v - gainShiftB d p.1 p.2)|))
            ≤ (2 * velTruncWeight K (v - gainShiftA d p.1 p.2) +
                2 * velTruncWeight K (v - gainShiftB d p.1 p.2)) *
              ((‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
                thetaR γ R p.1 * |f₁ (v - p.1)|) *
              (|A x (v - gainShiftA d p.1 p.2)| * |B x (v - gainShiftB d p.1 p.2)|)) :=
              mul_le_mul_of_nonneg_right hwt
                (mul_nonneg hker_nn (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          _ = _ := by ring
      have h2 := integral_mono_ae hI_lhs ((hI_1.const_mul 2).add (hI_2.const_mul 2)) hae
      have h3 : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          2 * (‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
            thetaR γ R p.1 * (af₁ (v - p.1) * wA x (v - gainShiftA d p.1 p.2) *
              aB x (v - gainShiftB d p.1 p.2))) +
          2 * (‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) *
            thetaR γ R p.1 * (af₁ (v - p.1) * aA x (v - gainShiftA d p.1 p.2) *
              wB x (v - gainShiftB d p.1 p.2)))
          ∂(volume.prod (sphereSurfaceMeasure d))) =
          2 * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
              (af₁ (v - p.1) * wA x (v - gainShiftA d p.1 p.2) *
                aB x (v - gainShiftB d p.1 p.2))
            ∂(volume.prod (sphereSurfaceMeasure d))) +
          2 * (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * thetaR γ R p.1 *
              (af₁ (v - p.1) * aA x (v - gainShiftA d p.1 p.2) *
                wB x (v - gainShiftB d p.1 p.2))
            ∂(volume.prod (sphereSurfaceMeasure d))) := by
        rw [integral_add (hI_1.const_mul 2) (hI_2.const_mul 2),
          integral_const_mul, integral_const_mul]
      exact h1.trans (h2.trans_eq h3)
    calc (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2
        = |velTruncWeight K v *
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) f₁ A B x v| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) af₁ wA aB x v +
            2 * guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) af₁ aA wB x v) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h_abs 2
      _ ≤ 8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) af₁ wA aB x v) ^ 2 +
            8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) af₁ aA wB x v) ^ 2 := by
          nlinarith [sq_nonneg
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) af₁ wA aB x v -
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) af₁ aA wB x v)]
  have hm_lhs : AEStronglyMeasurable (fun v ↦ (velTruncWeight K v *
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) volume := by
    have heq : (fun v ↦ (velTruncWeight K v *
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) =
        fun v ↦ (velTruncWeight K v) ^ 2 *
          (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2 :=
      funext fun v ↦ mul_pow _ _ _
    rw [heq]
    exact (hw_m.pow_const 2).aestronglyMeasurable.mul hInt0.aestronglyMeasurable
  have hRHS_int : Integrable (fun v ↦
      8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) af₁ wA aB x v) ^ 2 +
      8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) af₁ aA wB x v) ^ 2) volume :=
    (hInt1.const_mul 8).add (hInt2.const_mul 8)
  have hInt : Integrable (fun v ↦ (velTruncWeight K v *
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) volume := by
    refine hRHS_int.mono' hm_lhs (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt v
  refine ⟨hInt, ?_⟩
  rw [max_eq_left hC₁] at hBd1 hBd2
  rw [hwA_sq, haB_sq] at hBd1
  rw [haA_sq, hwB_sq] at hBd2
  calc (∫ v, (velTruncWeight K v *
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
          (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2)
      ≤ ∫ v, (8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) af₁ wA aB x v) ^ 2 +
          8 * (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) af₁ aA wB x v) ^ 2) :=
        integral_mono hInt hRHS_int hpt
    _ = 8 * (∫ v, (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) af₁ wA aB x v) ^ 2) +
          8 * (∫ v, (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (gainShiftA d) (gainShiftB d) af₁ aA wB x v) ^ 2) := by
        rw [integral_add (hInt1.const_mul 8) (hInt2.const_mul 8),
          integral_const_mul, integral_const_mul]
    _ ≤ 8 * (C_r * R ^ (2 * γ) * C₁ ^ 2 *
            (∫ v, (velTruncWeight K v * A x v) ^ 2) * (∫ v, (B x v) ^ 2)) +
          8 * (C_r * R ^ (2 * γ) * C₁ ^ 2 *
            (∫ v, (A x v) ^ 2) * (∫ v, (velTruncWeight K v * B x v) ^ 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hBd1 (by norm_num))
          (mul_le_mul_of_nonneg_left hBd2 (by norm_num))
    _ = _ := by ring

lemma velTruncWeight_guoGammaPhaseShiftOp_loss_l2_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C_loss : ℝ, 0 ≤ C_loss ∧
      ∀ {R : ℝ}, 0 < R →
      ∀ {K : ℝ}, 1 ≤ K →
      ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ : ℝ},
        0 ≤ C₁ → Measurable f₁ → (∀ w, |f₁ w| ≤ C₁ * qM d w) →
      ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
        (x : UnitAddTorus (Fin d)),
        Measurable (A x) → Measurable (B x) →
        Integrable (fun v ↦ (velTruncWeight K v * A x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v * B x v) ^ 2) volume →
        Integrable (fun v ↦ (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) volume ∧
        (∫ v, (velTruncWeight K v *
          guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
            (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) ≤
          C_loss * R ^ (2 * γ) * C₁ ^ 2 *
            (∫ v, (velTruncWeight K v * A x v) ^ 2) * (∫ v, (B x v) ^ 2) := by
  obtain ⟨C_loss, hC_loss, hLoss⟩ := exists_vel_loss_thetaR_l2_const hd hγ₀ hb
  refine ⟨C_loss, hC_loss, fun {R} hR {K} hK {f₁} {C₁} hC₁ hf₁_m hf₁_bd
      {A B} x hAm hBm hwA_l2 hwB_l2 ↦ ?_⟩
  obtain ⟨hB_l2, _⟩ := integrable_sq_of_velTruncWeight_mul_sq hK hBm hwB_l2
  let wA : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y w ↦ velTruncWeight K w * A y w
  have hwA_m : Measurable (wA x) := (measurable_velTruncWeight (d := d) K).mul hAm
  have heq : (fun v ↦ velTruncWeight K v *
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (lossShiftA d) (lossShiftB d) f₁ A B x v) =
      fun v ↦ guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (lossShiftA d) (lossShiftB d) f₁ wA B x v := by
    ext v
    rw [guoGammaPhaseShiftOp_def, guoGammaPhaseShiftOp_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp only [wA]
    have hsa : lossShiftA d p.1 p.2 = 0 := rfl
    rw [hsa, sub_zero]
    ring
  have heq_sq : (fun v ↦ (velTruncWeight K v *
      guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) =
      fun v ↦ (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
        (lossShiftA d) (lossShiftB d) f₁ wA B x v) ^ 2 := by
    ext v; rw [congrFun heq v]
  rw [heq_sq]
  obtain ⟨hInt, hBd⟩ := hLoss hR hf₁_m hf₁_bd x hwA_m hBm hwA_l2 hB_l2
  rw [max_eq_left hC₁] at hBd
  exact ⟨hInt, hBd⟩

private lemma integrable_finset_sum_vel {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_vel {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset β) (f : β → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
        integrable_finset_sum_vel s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      rw [integral_add hfa hfs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

lemma integral_velTruncWeight_mul_sq_le_torus {d : ℕ}
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : IsPhaseSmooth d (d / 2 + 1 : ℕ) h) (K : ℝ)
    (hint0 : Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (velTruncWeight K p.2 * h p.1 p.2) ^ 2) (volume.prod volume))
    (hintj : ∀ j : Fin d,
      Integrable (fun p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K p.2 * (torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2)
        (volume.prod volume))
    (x : UnitAddTorus (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (velTruncWeight K v * h x v) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d), (velTruncWeight K v * h x v) ^ 2) ≤
      torusSobolevConst d *
        ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K p.2 * h p.1 p.2) ^ 2) +
          ∑ j : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
            (velTruncWeight K p.2 * (torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) := by
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    torusSobolevConst d *
      ((∫ y : UnitAddTorus (Fin d), (velTruncWeight K v * h y v) ^ 2) +
        ∑ j : Fin d, ∫ y : UnitAddTorus (Fin d),
          (velTruncWeight K v * (torusDeriv j)^[d / 2 + 1] h y v) ^ 2)
  have hI0 : Integrable
      (fun v ↦ ∫ y : UnitAddTorus (Fin d), (velTruncWeight K v * h y v) ^ 2) volume :=
    hint0.integral_prod_right
  have hIj : ∀ j : Fin d, Integrable (fun v ↦ ∫ y : UnitAddTorus (Fin d),
      (velTruncWeight K v * (torusDeriv j)^[d / 2 + 1] h y v) ^ 2) volume :=
    fun j ↦ (hintj j).integral_prod_right
  have hG_int : Integrable G volume :=
    (hI0.add (integrable_finset_sum_vel Finset.univ _ fun j _ ↦ hIj j)).const_mul
      (torusSobolevConst d)
  have hpt : ∀ v, (velTruncWeight K v * h x v) ^ 2 ≤ G v := fun v ↦ by
    have hsq := sq_apply_le_torus_integral hh x v
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg (velTruncWeight K v))
    have hI_y : ∀ (φ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        (velTruncWeight K v) ^ 2 * (∫ y : UnitAddTorus (Fin d), (φ y v) ^ 2) =
          ∫ y : UnitAddTorus (Fin d), (velTruncWeight K v * φ y v) ^ 2 := fun φ ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      rw [mul_pow]
    have hS : (velTruncWeight K v) ^ 2 *
        ∑ j : Fin d, ∫ y, ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2 =
        ∑ j : Fin d, (velTruncWeight K v) ^ 2 *
          ∫ y, ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2 :=
      Finset.mul_sum _ _ _
    calc (velTruncWeight K v * h x v) ^ 2
        = (velTruncWeight K v) ^ 2 * (h x v) ^ 2 := mul_pow _ _ _
      _ ≤ (velTruncWeight K v) ^ 2 * (torusSobolevConst d *
            ((∫ y, (h y v) ^ 2) +
              ∑ j : Fin d, ∫ y, ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2)) := hmul
      _ = torusSobolevConst d *
            ((velTruncWeight K v) ^ 2 * (∫ y, (h y v) ^ 2) +
              ∑ j : Fin d, (velTruncWeight K v) ^ 2 *
                (∫ y, ((torusDeriv j)^[d / 2 + 1] h y v) ^ 2)) := by
          rw [← hS]; ring
      _ = G v := by
          dsimp only [G]
          rw [hI_y h]
          congr 2
          exact Finset.sum_congr rfl fun j _ ↦ hI_y _
  have hx_aem : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (velTruncWeight K v * h x v) ^ 2) volume :=
    (((measurable_velTruncWeight (d := d) K).mul
      (hh.continuous.comp (continuous_const.prodMk continuous_id)).measurable).pow_const
        2).aestronglyMeasurable
  have hx_int : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ (velTruncWeight K v * h x v) ^ 2) volume := by
    refine hG_int.mono' hx_aem (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt v
  refine ⟨hx_int, ?_⟩
  have hmono : (∫ v, (velTruncWeight K v * h x v) ^ 2) ≤ ∫ v, G v :=
    integral_mono hx_int hG_int hpt
  have hG_eq : (∫ v, G v) = torusSobolevConst d *
      ((∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velTruncWeight K p.2 * h p.1 p.2) ^ 2) +
        ∑ j : Fin d, ∫ p : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velTruncWeight K p.2 * (torusDeriv j)^[d / 2 + 1] h p.1 p.2) ^ 2) := by
    dsimp only [G]
    rw [integral_const_mul,
      integral_add hI0 (integrable_finset_sum_vel Finset.univ _ fun j _ ↦ hIj j),
      integral_finset_sum_vel Finset.univ _ fun j _ ↦ hIj j,
      ← integral_prod_symm _ hint0]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ (integral_prod_symm _ (hintj j)).symm
  exact hmono.trans_eq hG_eq

end WeightedGuoGamma

section PhaseVelGamma

/-- `velTruncWeight K`-weighted `H^M` phase-space squared norm. -/
noncomputable def velTruncPhaseNormSq (d M : ℕ) (K : ℝ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∑ p ∈ phaseMultiIndices d M,
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2

lemma velTruncPhaseNormSq_def (d M : ℕ) (K : ℝ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    velTruncPhaseNormSq d M K h =
      ∑ p ∈ phaseMultiIndices d M,
        ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2 := rfl

lemma velTruncPhaseNormSq_nonneg (d M : ℕ) (K : ℝ)
    (h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ velTruncPhaseNormSq d M K h :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

lemma integrable_velTruncWeight_mul_sq_phasePartialDeriv_of_enorm {d M : ℕ}
    {K : ℝ} (hK : 1 ≤ K)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d ∞ h) (hh_fin : ∀ k : ℕ, phaseSobolevENorm k h < ⊤)
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ M) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (velTruncWeight K q.2 * phasePartialDeriv α β h q.1 q.2) ^ 2)
      (volume.prod volume) := by
  have hsq : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (phasePartialDeriv α β h q.1 q.2) ^ 2) (volume.prod volume) :=
    integrable_sq_phasePartialDeriv_of_enorm hh_sm.of_infty (hh_fin M) hord
  have hsm_p : IsPhaseSmooth d 0 (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β hh_sm.of_infty
  have hm : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv α β h q.1 q.2) ^ 2)
      (volume.prod volume) :=
    (((measurable_velTruncWeight (d := d) K).comp measurable_snd).mul
      hsm_p.continuous.measurable).pow_const 2 |>.aestronglyMeasurable
  refine (hsq.const_mul (K ^ 4)).mono' hm (.of_forall fun q ↦ ?_)
  have hw := velTruncWeight_le_sq (by linarith : (0 : ℝ) ≤ K) q.2
  have hwnn := velTruncWeight_nonneg K q.2
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow]
  calc (velTruncWeight K q.2) ^ 2 * (phasePartialDeriv α β h q.1 q.2) ^ 2
      ≤ (K ^ 2) ^ 2 * (phasePartialDeriv α β h q.1 q.2) ^ 2 := by gcongr
    _ = K ^ 4 * (phasePartialDeriv α β h q.1 q.2) ^ 2 := by ring

lemma integral_velTruncWeight_mul_sq_le_phase {d M : ℕ} (K : ℝ)
    {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {α β : Fin d → ℕ} (hord : ∑ i, α i + ∑ i, β i ≤ M) :
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velTruncWeight K q.2 * phasePartialDeriv α β h q.1 q.2) ^ 2) ≤
      velTruncPhaseNormSq d M K h := by
  rw [velTruncPhaseNormSq_def]
  exact Finset.single_le_sum (s := phaseMultiIndices d M) (a := (α, β))
    (f := fun p ↦ ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
    (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (mem_phaseMultiIndices.mpr hord)

lemma integral_velTruncWeight_mul_sq_phasePartialDeriv_le_of_add {d M : ℕ} (hd : 2 ≤ d)
    (K : ℝ) {h : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hh_sm : IsPhaseSmooth d M h)
    (hh_l2 : ∀ p ∈ phaseMultiIndices d M,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2)
        (volume.prod volume))
    {α β : Fin d → ℕ} (hord : d / 2 + 1 + ∑ i, α i + ∑ i, β i ≤ M)
    (x : UnitAddTorus (Fin d)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (velTruncWeight K v * phasePartialDeriv α β h x v) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d),
      (velTruncWeight K v * phasePartialDeriv α β h x v) ^ 2) ≤
      torusSobolevConst d * velTruncPhaseNormSq d M K h := by
  have _ := hd
  have hsm_ab : IsPhaseSmooth d (d / 2 + 1 : ℕ) (phasePartialDeriv α β h) :=
    IsPhaseSmooth.phasePartialDeriv_smooth α β (hh_sm.of_le (by exact_mod_cast hord))
  have hint0 := hh_l2 (α, β) (mem_phaseMultiIndices.mpr (by dsimp; omega))
  have hder_eq : ∀ j : Fin d,
      (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) =
        phasePartialDeriv (α + (d / 2 + 1) • Pi.single j 1) β h := fun j ↦
    iterate_torusDeriv_phasePartialDeriv α β j (d / 2 + 1)
      (hh_sm.of_le (by exact_mod_cast (by omega : ∑ i, α i + ∑ i, β i + (d / 2 + 1) ≤ M)))
  have hmem_j : ∀ j : Fin d,
      (α + (d / 2 + 1) • Pi.single j 1, β) ∈ phaseMultiIndices d M := fun j ↦ by
    rw [mem_phaseMultiIndices]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte, mul_one]
    omega
  have hintj : ∀ j : Fin d,
      Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (velTruncWeight K q.2 *
          (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2)
        (volume.prod volume) := fun j ↦ by
    simpa only [hder_eq j] using hh_l2 _ (hmem_j j)
  obtain ⟨hx_int, hx_le⟩ := integral_velTruncWeight_mul_sq_le_torus hsm_ab K hint0 hintj x
  refine ⟨hx_int, hx_le.trans ?_⟩
  let g : (Fin d → ℕ) × (Fin d → ℕ) → ℝ := fun p ↦
    ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
      (velTruncWeight K q.2 * phasePartialDeriv p.1 p.2 h q.1 q.2) ^ 2
  have hsum_eq : (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 * phasePartialDeriv α β h q.1 q.2) ^ 2) +
      ∑ j : Fin d, ∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
        (velTruncWeight K q.2 *
          (torusDeriv j)^[d / 2 + 1] (phasePartialDeriv α β h) q.1 q.2) ^ 2 =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by simp only [g, hder_eq j]
  let S : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
    insert (α, β) (Finset.univ.image fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β))
  have hinj : Function.Injective (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    intro j₁ j₂ heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j₁
    by_contra hne
    have hne' : j₁ ≠ j₂ := hne
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte, mul_one,
      hne'] at hfst
    omega
  have hnot : (α, β) ∉
      Finset.univ.image (fun j : Fin d ↦ (α + (d / 2 + 1) • Pi.single j 1, β)) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro j heq
    have hfst := congrFun (Prod.ext_iff.mp heq).1 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      mul_one] at hfst
    omega
  have hsub : S ⊆ phaseMultiIndices d M := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, rfl⟩
    · exact mem_phaseMultiIndices.mpr (by dsimp; omega)
    · exact hmem_j j
  have hS_eq : ∑ p ∈ S, g p =
      g (α, β) + ∑ j : Fin d, g (α + (d / 2 + 1) • Pi.single j 1, β) := by
    rw [Finset.sum_insert hnot, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ hinj heq)]
  rw [hsum_eq, ← hS_eq, velTruncPhaseNormSq_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (torusSobolevConst_pos d).le

lemma phase_l2_lift_add_vel {d : ℕ}
    {op B₁ B₂ : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hop_m : Measurable (Function.uncurry op))
    (hB₁_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B₁ q.1 q.2) ^ 2) (volume.prod volume))
    (hB₂_l2 : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (B₂ q.1 q.2) ^ 2) (volume.prod volume))
    {M₁ M₂ : ℝ} (hvel : ∀ᵐ x : UnitAddTorus (Fin d) ∂volume,
      Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (op x v) ^ 2) volume ∧
      (∫ v, (op x v) ^ 2) ≤ M₁ * (∫ v, (B₁ x v) ^ 2) + M₂ * (∫ v, (B₂ x v) ^ 2)) :
    Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) ∧
    (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (op q.1 q.2) ^ 2) ≤
      M₁ * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d), (B₁ q.1 q.2) ^ 2) +
        M₂ * (∫ q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d),
          (B₂ q.1 q.2) ^ 2) := by
  have hsq_aem : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (op q.1 q.2) ^ 2)
      (volume.prod volume) := (hop_m.pow_const 2).aestronglyMeasurable
  have hop_x_aem : AEStronglyMeasurable
      (fun x : UnitAddTorus (Fin d) ↦ ∫ v : EuclideanSpace ℝ (Fin d), (op x v) ^ 2) volume :=
    hsq_aem.integral_prod_right'
  have hI1 : Integrable (fun x : UnitAddTorus (Fin d) ↦
      M₁ * ∫ v : EuclideanSpace ℝ (Fin d), (B₁ x v) ^ 2) volume :=
    hB₁_l2.integral_prod_left.const_mul M₁
  have hI2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
      M₂ * ∫ v : EuclideanSpace ℝ (Fin d), (B₂ x v) ^ 2) volume :=
    hB₂_l2.integral_prod_left.const_mul M₂
  have houter_int := hI1.add hI2
  have hnorm_int : Integrable
      (fun x : UnitAddTorus (Fin d) ↦ ∫ v : EuclideanSpace ℝ (Fin d), ‖(op x v) ^ 2‖)
      volume := by
    have heq : (fun x : UnitAddTorus (Fin d) ↦
        ∫ v : EuclideanSpace ℝ (Fin d), ‖(op x v) ^ 2‖) =
        fun x ↦ ∫ v : EuclideanSpace ℝ (Fin d), (op x v) ^ 2 := by
      ext x
      refine integral_congr_ae (.of_forall fun v ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [heq]
    refine houter_int.mono' hop_x_aem ?_
    filter_upwards [hvel] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hx.2
  have hInt : Integrable (fun q : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (op q.1 q.2) ^ 2) (volume.prod volume) :=
    (integrable_prod_iff hsq_aem).mpr ⟨hvel.mono fun _ hx ↦ hx.1, hnorm_int⟩
  refine ⟨hInt, ?_⟩
  have hlhs_x_int : Integrable (fun x : UnitAddTorus (Fin d) ↦
      ∫ v : EuclideanSpace ℝ (Fin d), (op x v) ^ 2) volume := hInt.integral_prod_left
  have hmono := integral_mono_ae hlhs_x_int houter_int (hvel.mono fun _ hx ↦ hx.2)
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul] at hmono
  rw [Measure.volume_eq_prod, integral_prod _ hInt, integral_prod _ hB₁_l2,
    integral_prod _ hB₂_l2]
  exact hmono


end PhaseVelGamma

end MeasureTheory
