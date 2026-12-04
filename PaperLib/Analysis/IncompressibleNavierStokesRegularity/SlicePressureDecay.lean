module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressureDecay

import PaperLib.Analysis.IncompressibleNavierStokesRegularity.InvadingCompactness.PressurePoissonBall
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ParabolicScaling
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
import PaperLib.Analysis.IncompressibleNavierStokesRegularity.SuitabilityScaling
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Slicewise Mean-Free Pressure Decay

Proves `meanFreePressure_decay_sliceMean`, generalizing `meanFreePressure_decay` by replacing the
constant spatial drift with the time-slice spatial ball average `⨍ x in ball z₀.1 ρ, u (x, z.2)`.
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open MeasureTheory Metric Set Filter
open scoped ENNReal

private lemma norm_sub_pow_three_le_local (a b : Vec3) :
    ‖a - b‖ ^ 3 ≤ 8 * ‖a‖ ^ 3 + 8 * ‖b‖ ^ 3 := by
  have ha : 0 ≤ ‖a‖ := norm_nonneg _
  have hb : 0 ≤ ‖b‖ := norm_nonneg _
  calc ‖a - b‖ ^ 3 ≤ (‖a‖ + ‖b‖) ^ 3 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 3
    _ ≤ 4 * ‖a‖ ^ 3 + 4 * ‖b‖ ^ 3 := by
        nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (‖a‖ - ‖b‖))]
    _ ≤ 8 * ‖a‖ ^ 3 + 8 * ‖b‖ ^ 3 := by
        linarith [pow_nonneg ha 3, pow_nonneg hb 3]

private lemma meanFreePressure_decay_sliceMean_unitBall {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ}
    (hsw : IsSuitableWeakSolutionOn (euclidBall 0 1) (-1) 0 u π)
    {s : ℝ} (hs : 0 < s) (hs_half : s ≤ 1 / 2) :
    meanFreePressureD π (0, 0) s ≤
      meanFreePressureConst₁ * s ^ (5 / 2 : ℝ) * meanFreePressureD π (0, 0) 1 +
        meanFreePressureConst₂ * (s ^ 2)⁻¹ *
          ∫ z in unitParabolicCyl 1, ‖u z - ⨍ x in ball (0 : Vec3) 1, u (x, z.2)‖ ^ 3 := by
  have hs1 : s ≤ 1 := by linarith
  have hsubI : Ioo (-(s ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (neg_le_neg (by nlinarith)) le_rfl
  obtain ⟨_, _, hu_m, hπ_m, hπ_int, _, _, hdiv, _, _, _, _, _, _, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hu3_int := integrableOn_unitParabolicCyl_norm_pow_three_unitBall hsw
  have hprod_cyl : ∀ r : ℝ,
      (volume : Measure Spacetime3).restrict (unitParabolicCyl r) =
        (volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0)) :=
    fun r ↦ by
      rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
        ← Measure.prod_restrict]
  have hQ1_eq : unitParabolicCyl 1 = euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    rw [unitParabolicCyl_def, parabolicCyl_def, euclidBall_def, zero_sub, one_pow]
  have hsubQ_s : unitParabolicCyl s ⊆ euclidBall (0 : Vec3) 1 ×ˢ Ioo (-1 : ℝ) 0 := by
    rw [← hQ1_eq, unitParabolicCyl_def, unitParabolicCyl_def]
    exact parabolicCyl_mono (0, 0) hs.le hs1
  have hπ_mf_1 := integrable_meanFree_slice zero_lt_one (hQ1_eq ▸ hπ_m) (hQ1_eq ▸ hπ_int)
  rw [one_pow] at hπ_mf_1
  have hπ_mf_s := integrable_meanFree_slice hs
    (hπ_m.mono_measure (Measure.restrict_mono hsubQ_s le_rfl)) (hπ_int.mono_set hsubQ_s)
  have hπ_prod_1 : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    have := hQ1_eq ▸ hπ_int; rwa [IntegrableOn, hprod_cyl 1, one_pow] at this
  have hu3_prod_1 : Integrable (fun z ↦ ‖u z‖ ^ 3)
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    rwa [IntegrableOn, hprod_cyl 1, one_pow] at hu3_int
  let a : ℝ → Vec3 := fun t ↦ ⨍ x in ball (0 : Vec3) 1, u (x, t)
  have hvol_pos : 0 < volume.real (ball (0 : Vec3) 1) := volume_real_unitBall_pos
  have hu_prod_m : AEStronglyMeasurable u
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    have := hprod_cyl 1 ▸ (hQ1_eq ▸ hu_m); rwa [one_pow] at this
  have ha_m : AEStronglyMeasurable a (volume.restrict (Ioo (-1 : ℝ) 0)) := by
    have heq : a = (volume.real (ball (0 : Vec3) 1))⁻¹ •
        fun t ↦ ∫ x in ball (0 : Vec3) 1, u (x, t) := by
      funext t; exact setAverage_eq (μ := volume) (f := fun x ↦ u (x, t)) (ball (0 : Vec3) 1)
    rw [heq]
    exact hu_prod_m.prod_swap.integral_prod_right'.const_smul _
  have hua_m : AEStronglyMeasurable (fun z : Spacetime3 ↦ u z - a z.2)
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) :=
    hu_prod_m.sub ha_m.comp_snd
  have hu3_sl := ((integrable_prod_iff' hu3_prod_1.aestronglyMeasurable).mp hu3_prod_1).1
  have hu_msl : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      AEStronglyMeasurable (fun x ↦ u (x, t)) (volume.restrict (ball (0 : Vec3) 1)) :=
    hu_prod_m.prod_swap.prodMk_left
  have hua3_prod_1 : Integrable (fun z ↦ ‖u z - a z.2‖ ^ 3)
      ((volume.restrict (ball (0 : Vec3) 1)).prod (volume.restrict (Ioo (-1 : ℝ) 0))) := by
    have ha3_le : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        (∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3) ≤
          16 * ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3 := by
      filter_upwards [hu_msl, hu3_sl] with t hmt hu3t
      let μB := (volume : Measure Vec3).restrict (ball (0 : Vec3) 1)
      have : IsFiniteMeasure μB := ⟨by simp [μB, measure_ball_lt_top]⟩
      have hum3 : MemLp (fun x ↦ ‖u (x, t)‖) (ENNReal.ofReal 3) μB :=
        (integrable_norm_rpow_iff hmt.norm (by norm_num) ENNReal.ofReal_ne_top).1 (by
          simp_rw [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3),
            show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast, norm_norm]
          exact hu3t)
      have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) :=
        Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
      have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ ↦ zero_le_one) hum3 (memLp_const 1)
      have hvol_eq : (∫ _ : Vec3, (1 : ℝ) ^ (3 / 2 : ℝ) ∂μB) = volume.real (ball (0 : Vec3) 1) := by
        simp [μB, Measure.real_def]
      rw [hvol_eq] at hhold
      have hhold' : (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖) ≤
          (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) ^ (1 / 3 : ℝ) *
            volume.real (ball (0 : Vec3) 1) ^ (2 / 3 : ℝ) := by
        simp only [μB, mul_one, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast] at hhold
        refine hhold.trans_eq ?_
        norm_num
      have ha_norm : ‖a t‖ ≤ (volume.real (ball (0 : Vec3) 1))⁻¹ *
          ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ := by
        dsimp only [a]
        rw [setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
        exact mul_le_mul_of_nonneg_left
          (norm_integral_le_integral_norm (fun x ↦ u (x, t))) (inv_nonneg.mpr hvol_pos.le)
      have ha3_bd : ‖a t‖ ^ 3 ≤ (volume.real (ball (0 : Vec3) 1))⁻¹ *
          ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3 := by
        have ha_nn : 0 ≤ ‖a t‖ := norm_nonneg _
        have h1 : ‖a t‖ ^ 3 ≤ ((volume.real (ball (0 : Vec3) 1))⁻¹ *
            ((∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) ^ (1 / 3 : ℝ) *
              volume.real (ball (0 : Vec3) 1) ^ (2 / 3 : ℝ))) ^ 3 :=
          pow_le_pow_left₀ ha_nn (ha_norm.trans (mul_le_mul_of_nonneg_left hhold'
            (inv_nonneg.mpr hvol_pos.le))) 3
        refine h1.trans_eq ?_
        have hI_nn : 0 ≤ ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3 :=
          integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) ^
            (1 / 3 : ℝ)) 3, ← Real.rpow_mul hI_nn,
          ← Real.rpow_natCast (volume.real (ball (0 : Vec3) 1) ^ (2 / 3 : ℝ)) 3,
          ← Real.rpow_mul hvol_pos.le]
        norm_num
        field_simp [hvol_pos.ne']
      have ha_const_int : IntegrableOn (fun _ : Vec3 ↦ ‖a t‖ ^ 3) (ball (0 : Vec3) 1) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hsub_int : IntegrableOn (fun x ↦ ‖u (x, t) - a t‖ ^ 3) (ball (0 : Vec3) 1) volume :=
        ((hu3t.const_mul 8).add (ha_const_int.const_mul 8)).mono'
          ((hmt.sub aestronglyMeasurable_const).norm.pow 3)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
            exact norm_sub_pow_three_le_local (u (x, t)) (a t))
      calc ∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3
          ≤ ∫ x in ball (0 : Vec3) 1, (8 * ‖u (x, t)‖ ^ 3 + 8 * ‖a t‖ ^ 3) := by
            refine setIntegral_mono hsub_int ((hu3t.const_mul 8).add (ha_const_int.const_mul 8))
              fun x ↦ ?_
            exact norm_sub_pow_three_le_local (u (x, t)) (a t)
        _ = 8 * (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) +
              8 * (volume.real (ball (0 : Vec3) 1) * ‖a t‖ ^ 3) := by
            rw [integral_add (hu3t.const_mul 8) (ha_const_int.const_mul 8), integral_const_mul,
              integral_const_mul, integral_const, smul_eq_mul, Measure.real_def,
              Measure.restrict_apply_univ, ← Measure.real_def]
        _ ≤ 8 * (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) +
              8 * (∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3) := by
            have hmul : volume.real (ball (0 : Vec3) 1) * ‖a t‖ ^ 3 ≤
                ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3 :=
              (mul_le_mul_of_nonneg_left ha3_bd hvol_pos.le).trans_eq (by
                field_simp [hvol_pos.ne'])
            linarith
        _ = 16 * ∫ x in ball (0 : Vec3) 1, ‖u (x, t)‖ ^ 3 := by ring
    rw [integrable_prod_iff' (f := fun z ↦ ‖u z - a z.2‖ ^ 3) (hua_m.norm.pow 3)]
    refine ⟨?_, ?_⟩
    · filter_upwards [hu_msl, hu3_sl] with t hmt hu3t
      have hconst : IntegrableOn (fun _ : Vec3 ↦ ‖a t‖ ^ 3) (ball (0 : Vec3) 1) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      exact ((hu3t.const_mul 8).add (hconst.const_mul 8)).mono'
        ((hmt.sub aestronglyMeasurable_const).norm.pow 3)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
          exact norm_sub_pow_three_le_local (u (x, t)) (a t))
    · refine (hu3_prod_1.integral_prod_right.const_mul 16).mono' ?_ ?_
      · exact ((hua_m.norm.pow 3).norm).prod_swap.integral_prod_right'
      · filter_upwards [ha3_le] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have heq : (∫ x in ball (0 : Vec3) 1, ‖‖u (x, t) - a t‖ ^ 3‖) =
            ∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3 :=
          integral_congr_ae (Eventually.of_forall fun _ ↦
            Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3))
        rw [heq]; exact ht
  have hπ_sl := ae_restrict_of_ae_restrict_of_subset hsubI
    (((integrable_prod_iff' hπ_prod_1.aestronglyMeasurable).mp hπ_prod_1).1)
  have hu3_sl_s := ae_restrict_of_ae_restrict_of_subset hsubI hu3_sl
  have hpois := ae_restrict_of_ae_restrict_of_subset hsubI
    (ae_slice_pressure_poisson_unitBall hsw zero_lt_one le_rfl)
  have hdiv_s := ae_restrict_of_ae_restrict_of_subset hsubI hdiv
  have hslice_ineq : ∀ᵐ t ∂volume.restrict (Ioo (-(s ^ 2)) 0),
      (∫ x in ball (0 : Vec3) s, |π (x, t) - ⨍ y in ball (0 : Vec3) s, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
          (∫ x in ball (0 : Vec3) 1,
            |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ)) +
        meanFreePressureConst₂ * (∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3) := by
    filter_upwards [hdiv_s, hπ_sl, hu3_sl_s, hpois] with t hdt hπt hu3t hpt
    exact slice_meanFree_pressure_decay hs hs_half (a t)
      (by rwa [← euclidBall_def]) hu3t hpt.1 hπt hpt.2
  have hπ_mf_t : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) 1,
        |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ))
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    IntegrableOn.mono_set hπ_mf_1.integral_prod_right hsubI
  have hua_t : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3)
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    IntegrableOn.mono_set hua3_prod_1.integral_prod_right hsubI
  have hrhs_int : Integrable (fun t ↦
      meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
        (∫ x in ball (0 : Vec3) 1,
          |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ)) +
      meanFreePressureConst₂ * (∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3))
      (volume.restrict (Ioo (-(s ^ 2)) 0)) :=
    (hπ_mf_t.const_mul _).add (hua_t.const_mul _)
  have hint_t := integral_mono_ae hπ_mf_s.integral_prod_right hrhs_int hslice_ineq
  rw [integral_add (hπ_mf_t.const_mul _) (hua_t.const_mul _),
    integral_const_mul, integral_const_mul] at hint_t
  have hQs_eq : (∫ z in unitParabolicCyl s,
        |π z - ⨍ x in ball (0 : Vec3) s, π (x, z.2)| ^ (3 / 2 : ℝ)) =
      ∫ t in Ioo (-(s ^ 2)) 0,
        ∫ x in ball (0 : Vec3) s,
          |π (x, t) - ⨍ y in ball (0 : Vec3) s, π (y, t)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl s, integral_prod_symm _ hπ_mf_s]
  have hπ_mono :
      (∫ t in Ioo (-(s ^ 2)) 0,
        ∫ x in ball (0 : Vec3) 1, |π (x, t) - ⨍ y in ball (0 : Vec3) 1, π (y, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ z in unitParabolicCyl 1,
          |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl 1, one_pow, integral_prod_symm _ hπ_mf_1]
    exact setIntegral_mono_set hπ_mf_1.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsubI.eventuallySubset
  have hua_mono :
      (∫ t in Ioo (-(s ^ 2)) 0, ∫ x in ball (0 : Vec3) 1, ‖u (x, t) - a t‖ ^ 3) ≤
        ∫ z in unitParabolicCyl 1, ‖u z - a z.2‖ ^ 3 := by
    rw [hprod_cyl 1, one_pow, integral_prod_symm _ hua3_prod_1]
    exact setIntegral_mono_set hua3_prod_1.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ pow_nonneg (norm_nonneg _) 3) hsubI.eventuallySubset
  have hcomb : (∫ z in unitParabolicCyl s,
        |π z - ⨍ x in ball (0 : Vec3) s, π (x, z.2)| ^ (3 / 2 : ℝ)) ≤
      meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
        (∫ z in unitParabolicCyl 1,
          |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ)) +
      meanFreePressureConst₂ * ∫ z in unitParabolicCyl 1, ‖u z - a z.2‖ ^ 3 := by
    rw [hQs_eq]
    exact hint_t.trans (add_le_add
      (mul_le_mul_of_nonneg_left hπ_mono
        (mul_nonneg meanFreePressureConst₁_pos.le (Real.rpow_nonneg hs.le _)))
      (mul_le_mul_of_nonneg_left hua_mono meanFreePressureConst₂_pos.le))
  rw [meanFreePressureD_apply, meanFreePressureD_apply]
  simp only [← unitParabolicCyl_def, euclidBall_def, one_pow, inv_one, one_mul]
  refine (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sq_nonneg s))).trans_eq ?_
  have hs_exp : (s ^ 2)⁻¹ * s ^ (9 / 2 : ℝ) = s ^ (5 / 2 : ℝ) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]; norm_num
  rw [mul_add]
  congr 1
  · calc (s ^ 2)⁻¹ * (meanFreePressureConst₁ * s ^ (9 / 2 : ℝ) *
            ∫ z in unitParabolicCyl 1,
              |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ))
        = meanFreePressureConst₁ * ((s ^ 2)⁻¹ * s ^ (9 / 2 : ℝ)) *
            ∫ z in unitParabolicCyl 1,
              |π z - ⨍ x in ball (0 : Vec3) 1, π (x, z.2)| ^ (3 / 2 : ℝ) := by ring
      _ = _ := by rw [hs_exp]
  · ring

private lemma setAverage_euclidBall_translate_vec3 (x₀ y₀ : Vec3) (r : ℝ) (f : Vec3 → Vec3) :
    (⨍ x in euclidBall y₀ r, f (x + x₀)) = ⨍ y in euclidBall (y₀ + x₀) r, f y := by
  rw [setAverage_eq, setAverage_eq]
  have hvol : volume.real (euclidBall y₀ r) = volume.real (euclidBall (y₀ + x₀) r) := by
    rw [euclidBall_def, euclidBall_def, Measure.addHaar_real_ball_center volume y₀ r,
      Measure.addHaar_real_ball_center volume (y₀ + x₀) r]
  have hint : (∫ x in euclidBall y₀ r, f (x + x₀)) = ∫ y in euclidBall (y₀ + x₀) r, f y := by
    let e := (Homeomorph.addRight x₀).toMeasurableEquiv
    have hmap : Measure.map e volume = volume := map_add_right_eq_self volume x₀
    have hpre : e ⁻¹' euclidBall (y₀ + x₀) r = euclidBall y₀ r := by
      ext x; simp [e, mem_euclidBall_iff]
    have heq := setIntegral_map_equiv (μ := volume) e f (euclidBall (y₀ + x₀) r)
    rw [hmap, hpre] at heq
    exact heq.symm
  rw [hvol, hint]

private lemma setAverage_euclidBall_smul_vec3 {lam : ℝ} (hlam : 0 < lam) (x₀ : Vec3) (r : ℝ)
    (f : Vec3 → Vec3) :
    (⨍ x in euclidBall x₀ r, f (lam • x)) =
      ⨍ y in euclidBall (lam • x₀) (lam * r), f y := by
  by_cases hr : 0 < r
  · rw [setAverage_eq, setAverage_eq]
    have hvol : volume.real (euclidBall (lam • x₀) (lam * r)) =
        lam ^ 3 * volume.real (euclidBall x₀ r) := by
      rw [euclidBall_def, euclidBall_def, Measure.addHaar_real_ball_center volume (lam • x₀),
        Measure.addHaar_real_ball_center volume x₀,
        volume_real_ball_vec3 (mul_pos hlam hr).le, volume_real_ball_vec3 hr.le]
      ring
    have hint : (∫ x in euclidBall x₀ r, f (lam • x)) =
        (lam ^ 3)⁻¹ • ∫ y in euclidBall (lam • x₀) (lam * r), f y := by
      let ex : Vec3 ≃ᵐ Vec3 := (Homeomorph.smul (Units.mk0 lam hlam.ne')).toMeasurableEquiv
      have hex : ∀ x : Vec3, ex x = lam • x := fun _ ↦ rfl
      have hpre : ex ⁻¹' euclidBall (lam • x₀) (lam * r) = euclidBall x₀ r := by
        ext x
        rw [mem_preimage, hex, mem_euclidBall_iff, mem_euclidBall_iff, dist_eq_norm, dist_eq_norm,
          ← smul_sub, norm_smul, Real.norm_of_nonneg hlam.le]
        exact ⟨fun h1 ↦ lt_of_mul_lt_mul_left h1 hlam.le, fun h1 ↦ mul_lt_mul_of_pos_left h1 hlam⟩
      have heq := setIntegral_map_equiv (μ := volume) ex f (euclidBall (lam • x₀) (lam * r))
      rw [map_smul_vec3_volume hlam, hpre, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (by positivity)] at heq
      exact heq.symm
    have hv_pos : 0 < volume.real (euclidBall x₀ r) := by
      rw [euclidBall_def, Measure.addHaar_real_ball_center volume x₀ r,
        volume_real_ball_vec3 hr.le]
      exact mul_pos (pow_pos hr 3) volume_real_unitBall_pos
    rw [hvol, hint, smul_smul]
    congr 1
    field_simp [hlam.ne', hv_pos.ne']
  · have hle : r ≤ 0 := not_lt.mp hr
    have hemp1 : euclidBall x₀ r = ∅ := by rw [euclidBall_def]; exact ball_eq_empty.mpr hle
    have hemp2 : euclidBall (lam • x₀) (lam * r) = ∅ := by
      rw [euclidBall_def]; exact ball_eq_empty.mpr (mul_nonpos_of_nonneg_of_nonpos hlam.le hle)
    simp [hemp1, hemp2]

/-- **Slice-mean-free pressure decay**: replaces the constant drift `a` in `meanFreePressure_decay`
by the time-dependent spatial ball average `⨍ x in ball z₀.1 ρ, u (x, z.2)`. -/
theorem meanFreePressure_decay_sliceMean {Ω : Set Vec3} {t₁ t₂ : ℝ}
    {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {z₀ : Spacetime3} {ρ r : ℝ}
    (hsw : IsSuitableWeakSolutionOn Ω t₁ t₂ u π)
    (hsub : parabolicCyl z₀ ρ ⊆ Ω ×ˢ Ioo t₁ t₂) (hr : 0 < r) (hrρ : r ≤ ρ / 2) :
    meanFreePressureD π z₀ r ≤
      meanFreePressureConst₁ * (r / ρ) ^ (5 / 2 : ℝ) * meanFreePressureD π z₀ ρ +
        meanFreePressureConst₂ * (r ^ 2)⁻¹ *
          ∫ z in parabolicCyl z₀ ρ, ‖u z - ⨍ x in ball z₀.1 ρ, u (x, z.2)‖ ^ 3 := by
  have hρ : 0 < ρ := by linarith
  have hs : 0 < r / ρ := div_pos hr hρ
  have hs_half : r / ρ ≤ 1 / 2 := (div_le_iff₀ hρ).mpr (by linarith)
  let u' := rescaleVel ρ (fun z ↦ u (translateSpacetime z₀ z))
  let π' := rescalePress ρ (fun z ↦ π (translateSpacetime z₀ z))
  have hsw' := suitable_unitBall_of_parabolicCyl_subset hsw hρ hsub
  have h0_sc : parabolicPointScale ρ (0, 0) = (0, 0) := by ext <;> simp [parabolicPointScale_def]
  have h0_tr : translateSpacetime z₀ (0, 0) = z₀ := by ext <;> simp [translateSpacetime_def]
  have hDr : meanFreePressureD π' (0, 0) (r / ρ) = meanFreePressureD π z₀ r := by
    rw [meanFreePressureD_rescalePress hρ, h0_sc, mul_div_cancel₀ r hρ.ne',
      meanFreePressureD_translate, h0_tr]
  have hDρ : meanFreePressureD π' (0, 0) 1 = meanFreePressureD π z₀ ρ := by
    rw [meanFreePressureD_rescalePress hρ, h0_sc, mul_one, meanFreePressureD_translate, h0_tr]
  have havg_eq : ∀ w : Spacetime3,
      (⨍ x in ball (0 : Vec3) 1, u' (x, w.2)) =
        ρ • ⨍ y in ball z₀.1 ρ, u (y, (translateSpacetime z₀ (parabolicPointScale ρ w)).2) :=
    fun w ↦ by
      simp only [u', rescaleVel_apply, parabolicPointScale_def, translateSpacetime_def]
      rw [← euclidBall_def, setAverage_eq, integral_smul,
        smul_comm (volume.real (euclidBall (0 : Vec3) 1))⁻¹ ρ, ← setAverage_eq,
        setAverage_euclidBall_smul_vec3 hρ (0 : Vec3) 1
          (fun y ↦ u (y + z₀.1, ρ ^ 2 * w.2 + z₀.2)),
        smul_zero, mul_one, setAverage_euclidBall_translate_vec3 z₀.1 0 ρ
          (fun y ↦ u (y, ρ ^ 2 * w.2 + z₀.2)),
        zero_add, euclidBall_def]
  have hpt : (fun w : Spacetime3 ↦ ‖u' w - ⨍ x in ball (0 : Vec3) 1, u' (x, w.2)‖ ^ 3) =
      fun w ↦ ρ ^ 3 * ‖u (translateSpacetime z₀ (parabolicPointScale ρ w)) -
        ⨍ y in ball z₀.1 ρ, u (y, (translateSpacetime z₀ (parabolicPointScale ρ w)).2)‖ ^ 3 :=
    funext fun w ↦ by
      rw [havg_eq w]
      simp only [u', rescaleVel_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow]
  have hosc_eq : (∫ w in unitParabolicCyl 1, ‖u' w - ⨍ x in ball (0 : Vec3) 1, u' (x, w.2)‖ ^ 3) =
      (ρ ^ 2)⁻¹ * ∫ z in parabolicCyl z₀ ρ, ‖u z - ⨍ x in ball z₀.1 ρ, u (x, z.2)‖ ^ 3 := by
    rw [hpt, integral_const_mul, unitParabolicCyl_def,
      ← preimage_parabolicPointScale_parabolicCyl hρ (0, 0) 1]
    simp only [h0_sc, mul_one]
    rw [setIntegral_parabolicPointScale hρ (parabolicCyl (0, 0) ρ)
        (fun z ↦ ‖u (translateSpacetime z₀ z) -
          ⨍ x in ball z₀.1 ρ, u (x, (translateSpacetime z₀ z).2)‖ ^ 3),
      ← preimage_translateSpacetime_parabolicCyl z₀ (0, 0) ρ, h0_tr,
      setIntegral_translateSpacetime z₀ (parabolicCyl z₀ ρ)
        (fun z ↦ ‖u z - ⨍ x in ball z₀.1 ρ, u (x, z.2)‖ ^ 3),
      smul_eq_mul]
    field_simp [hρ.ne']
  have hdec := meanFreePressure_decay_sliceMean_unitBall hsw' hs hs_half
  rw [hDr, hDρ, hosc_eq] at hdec
  refine hdec.trans_eq ?_
  congr 1
  field_simp [hρ.ne', hr.ne']

end IncompressibleNavierStokes
end
