module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.BallSobolev
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.Defs

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Parabolic Cylinder Interpolation and Strong $L^3$ Upgrade

Parabolic Sobolev $L^{10/3}(Q_a(z_0))$ and mixed-norm $L^6_t L^{18/7}_x(Q_a(z_0))$ interpolation
bounds controlled by the scaled functionals $A(u; z_0, a)$ and $E(u; z_0, a)$, together with the
Hölder upgrade from uniform-in-time $L^{9/8}(B_a(x_0))$ convergence and a uniform
$L^{10/3}(Q_a(z_0))$ bound to strong $L^3(Q_a(z_0))$ and coordinatewise cube-integral convergence.

## Main declarations
* `IncompressibleNavierStokes.integrableOn_parabolicCyl_norm_rpow_ten_div_three`
* `IncompressibleNavierStokes.setIntegral_parabolicCyl_norm_rpow_ten_div_three_le`
* `IncompressibleNavierStokes.ae_integrableOn_ball_norm_rpow_eighteen_div_seven`
* `IncompressibleNavierStokes.setIntegral_Ioo_setIntegral_ball_norm_rpow_eighteen_div_seven_le`
* `IncompressibleNavierStokes.tendsto_setIntegral_parabolicCyl_norm_pow_three_of_uniform_l98`
* `IncompressibleNavierStokes.tendsto_setIntegral_parabolicCyl_abs_coord_pow_three`
-/

@[expose] public section

noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private lemma ae_w1p_slice_of_scaledEnergy {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      (∃ v : Fin 3 → TauCeti.W1p volume ⟨ball z₀.1 a, isOpen_ball⟩ 2,
        (∀ i : Fin 3,
          TauCeti.W1p.value (v i) =ᵐ[volume.restrict (ball z₀.1 a)] fun x ↦ u (x, t) i) ∧
        (∀ i : Fin 3,
          TauCeti.W1p.gradient (v i) =ᵐ[volume.restrict (ball z₀.1 a)]
            fun x ↦ WithLp.toLp 2 (G (x, t) i))) ∧
      ∫ x in ball z₀.1 a, ‖u (x, t)‖ ^ 2 ≤ a * scaledEnergyA u z₀ a := by
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) =
      (volume.restrict (ball z₀.1 a)).prod (volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)) := by
    rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z))
      ((volume.restrict (ball z₀.1 a)).prod (volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2))) := by
    rwa [IntegrableOn, hprod] at hG_int
  have hslice_G := ((integrable_prod_iff' hG_prod.aestronglyMeasurable).mp hG_prod).1
  refine ((hw.and hslice_G).and (ae_setIntegral_ball_norm_sq_le_scaledEnergyA ha hbddA)).mono
    fun t ⟨⟨hwt, hint_t⟩, ⟨hlp_u, hle_u⟩⟩ ↦ ?_
  rw [euclidBall_def] at hwt hlp_u hle_u
  have hex (i : Fin 3) := exists_w1p_of_hasWeakVelGradOn isOpen_ball hwt hlp_u
    (memLp_velGrad_of_hasWeakVelGradOn hwt hint_t) i
  exact ⟨⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1,
    fun i ↦ (hex i).choose_spec.2⟩, hle_u⟩

private lemma integrableOn_and_setIntegral_parabolicCyl_norm_rpow_ten_div_three_le
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ (10 / 3 : ℝ)) (parabolicCyl z₀ a) volume ∧
      ∫ z in parabolicCyl z₀ a, ‖u z‖ ^ (10 / 3 : ℝ) ≤
        ballH1L6Const * (a ^ (5 / 3 : ℝ)) * (scaledEnergyA u z₀ a ^ (2 / 3 : ℝ)) *
          (scaledDirichletE u z₀ a + scaledEnergyA u z₀ a) := by
  let A₀ := scaledEnergyA u z₀ a
  have hA₀_nn : 0 ≤ A₀ := scaledEnergyA_nonneg u z₀ ha.le
  let μB := volume.restrict (ball z₀.1 a)
  let νI := volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) = μB.prod νI := by
    dsimp only [μB, νI]; rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z)) (μB.prod νI) := by
    rwa [IntegrableOn, hprod] at hG_int
  have hf_meas : AEStronglyMeasurable (fun z ↦ ‖u z‖ ^ (10 / 3 : ℝ)) (μB.prod νI) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
      (hprod ▸ hu_meas.norm)
  let maj : ℝ → ℝ := fun t ↦ ballH1L6Const * (a * A₀) ^ (2 / 3 : ℝ) *
    ((∫ x, velGradNormSq (G (x, t)) ∂μB) + a⁻¹ ^ 2 * (a * A₀))
  have hmaj_int : Integrable maj νI :=
    (hG_prod.integral_prod_right.add (integrable_const _)).const_mul _
  have hae_slice_le : ∀ᵐ t ∂νI,
      Integrable (fun x ↦ ‖u (x, t)‖ ^ (10 / 3 : ℝ)) μB ∧
        (∫ x, ‖u (x, t)‖ ^ (10 / 3 : ℝ) ∂μB) ≤ maj t := by
    refine (ae_w1p_slice_of_scaledEnergy ha hbddA hG_int hw).mono fun t ⟨⟨v, hv, hG⟩, hA_t⟩ ↦ ?_
    refine ⟨integrableOn_ball_norm_rpow_of_w1p_coords ha ⟨by norm_num, by norm_num⟩ v hv, ?_⟩
    have h10 := setIntegral_ball_norm_rpow_ten_div_three_le_of_w1p_coords ha v hv hG
    have hI2_nn : 0 ≤ ∫ x in ball z₀.1 a, ‖u (x, t)‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hG_nn : 0 ≤ ∫ x, velGradNormSq (G (x, t)) ∂μB :=
      integral_nonneg fun _ ↦ velGradNormSq_nonneg _
    rw [show (∫ x in ball z₀.1 a, ∑ i : Fin 3, ∑ j : Fin 3, G (x, t) i j ^ 2) =
      ∫ x, velGradNormSq (G (x, t)) ∂μB from
        integral_congr_ae (Eventually.of_forall fun _ ↦ (velGradNormSq_apply _).symm)] at h10
    exact h10.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hI2_nn hA_t (by norm_num)) ballH1L6Const_pos.le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA_t (sq_nonneg _)))
      (add_nonneg hG_nn (mul_nonneg (sq_nonneg _) hI2_nn))
      (mul_nonneg ballH1L6Const_pos.le (Real.rpow_nonneg (mul_nonneg ha.le hA₀_nn) _)))
  have hf_int : Integrable (fun z ↦ ‖u z‖ ^ (10 / 3 : ℝ)) (μB.prod νI) := by
    rw [integrable_prod_iff' hf_meas]
    refine ⟨hae_slice_le.mono fun _ ht ↦ ht.1, hmaj_int.mono'
      hf_meas.prod_swap.norm.integral_prod_right' (hae_slice_le.mono fun t ht ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (∫ x, ‖‖u (x, t)‖ ^ (10 / 3 : ℝ)‖ ∂μB) = ∫ x, ‖u (x, t)‖ ^ (10 / 3 : ℝ) ∂μB from
        integral_congr_ae (Eventually.of_forall fun _ ↦
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))]
    exact ht.2
  refine ⟨by rwa [IntegrableOn, hprod], ?_⟩
  have hfub_G : ∫ t, (∫ x, velGradNormSq (G (x, t)) ∂μB) ∂νI = a * scaledDirichletE u z₀ a := by
    rw [show ∫ t, (∫ x, velGradNormSq (G (x, t)) ∂μB) ∂νI =
        ∫ z in parabolicCyl z₀ a, velGradNormSq (G z) by
      rw [hprod]; exact (integral_prod_symm _ hG_prod).symm,
      scaledDirichletE_eq_of_hasWeakVelGradOn hG_int hw, mul_inv_cancel_left₀ ha.ne']
  have hvol_I : νI.real univ = a ^ 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_sub_cancel,
      ENNReal.toReal_ofReal (sq_nonneg a)]
  have ha_exp : a ^ (2 / 3 : ℝ) * a = a ^ (5 / 3 : ℝ) := by
    conv_lhs => rhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]; norm_num
  have ha2_id : a ^ 2 * a⁻¹ ^ 2 = 1 := by field_simp [ha.ne']
  calc ∫ z in parabolicCyl z₀ a, ‖u z‖ ^ (10 / 3 : ℝ)
      = ∫ t, (∫ x, ‖u (x, t)‖ ^ (10 / 3 : ℝ) ∂μB) ∂νI := by
        rw [hprod]; exact integral_prod_symm _ hf_int
    _ ≤ ∫ t, maj t ∂νI :=
        integral_mono_ae hf_int.integral_prod_right hmaj_int (hae_slice_le.mono fun _ ht ↦ ht.2)
    _ = ballH1L6Const * (a * A₀) ^ (2 / 3 : ℝ) *
          (a * scaledDirichletE u z₀ a + a ^ 2 * (a⁻¹ ^ 2 * (a * A₀))) := by
        dsimp only [maj]
        rw [integral_const_mul, integral_add hG_prod.integral_prod_right (integrable_const _),
          hfub_G, integral_const, hvol_I, smul_eq_mul]
    _ = ballH1L6Const * (a ^ (5 / 3 : ℝ)) * (A₀ ^ (2 / 3 : ℝ)) *
          (scaledDirichletE u z₀ a + A₀) := by
        rw [Real.mul_rpow ha.le hA₀_nn, ← mul_assoc (a ^ 2), ha2_id, one_mul, ← ha_exp]; ring

/-- Parabolic Sobolev $L^{10/3}(Q_a(z_0))$ integrability from bounded scaled energy $A$ and finite
weak-gradient Dirichlet integral on $Q_a(z_0)$ ($a > 0$). -/
theorem integrableOn_parabolicCyl_norm_rpow_ten_div_three {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    IntegrableOn (fun z ↦ ‖u z‖ ^ (10 / 3 : ℝ)) (parabolicCyl z₀ a) volume :=
  (integrableOn_and_setIntegral_parabolicCyl_norm_rpow_ten_div_three_le ha hu_meas hbddA hG_int
    hw).1

/-- Quantitative parabolic Sobolev $L^{10/3}(Q_a(z_0))$ bound controlled by $A(u; z_0, a)$ and
$E(u; z_0, a)$ ($a > 0$):
$\iint_{Q_a(z_0)} \|u\|^{10/3} \le C_{\mathrm{S}} a^{5/3} A(u; z_0, a)^{2/3} (E(u; z_0, a) +
A(u; z_0, a))$. -/
theorem setIntegral_parabolicCyl_norm_rpow_ten_div_three_le {u : Spacetime3 → Vec3}
    {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    ∫ z in parabolicCyl z₀ a, ‖u z‖ ^ (10 / 3 : ℝ) ≤
      ballH1L6Const * (a ^ (5 / 3 : ℝ)) * (scaledEnergyA u z₀ a ^ (2 / 3 : ℝ)) *
        (scaledDirichletE u z₀ a + scaledEnergyA u z₀ a) :=
  (integrableOn_and_setIntegral_parabolicCyl_norm_rpow_ten_div_three_le ha hu_meas hbddA hG_int
    hw).2

/-- Almost-everywhere spatial $L^{18/7}(B_a(x_0))$ slice integrability from bounded scaled energy
$A$ and square-integrable weak velocity gradient on $Q_a(z_0)$ ($a > 0$). -/
theorem ae_integrableOn_ball_norm_rpow_eighteen_div_seven
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      IntegrableOn (fun x ↦ ‖u (x, t)‖ ^ (18 / 7 : ℝ)) (euclidBall z₀.1 a) volume :=
  (ae_w1p_slice_of_scaledEnergy ha hbddA hG_int hw).mono fun _ ⟨⟨v, hv, _⟩, _⟩ ↦ by
    rw [euclidBall_def]
    exact integrableOn_ball_norm_rpow_of_w1p_coords ha ⟨by norm_num, by norm_num⟩ v hv

/-- Quantitative mixed-norm $L^6_t L^{18/7}_x(Q_a(z_0))$ bound controlled by $A(u; z_0, a)$ and
$E(u; z_0, a)$ ($a > 0$):
$\int_{t_0 - a^2}^{t_0} (\int_{B_a(x_0)} \|u(x, t)\|^{18/7}\,dx)^{7/3}\,dt \le C_{\mathrm{S}} \,
a^3 A(u; z_0, a)^2 (E(u; z_0, a) + A(u; z_0, a))$. -/
theorem setIntegral_Ioo_setIntegral_ball_norm_rpow_eighteen_div_seven_le
    {u : Spacetime3 → Vec3} {G : Spacetime3 → VelGrad3} {z₀ : Spacetime3} {a : ℝ} (ha : 0 < a)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (parabolicCyl z₀ a)))
    (hbddA : HasSliceL2BoundOn u z₀ a)
    (hG_int : IntegrableOn (fun z ↦ velGradNormSq (G z)) (parabolicCyl z₀ a) volume)
    (hw : ∀ᵐ t ∂volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2),
      HasWeakVelGradOn (euclidBall z₀.1 a) (fun x ↦ u (x, t)) (fun x ↦ G (x, t))) :
    ∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
        (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ) ≤
      ballH1L6Const * a ^ 3 * scaledEnergyA u z₀ a ^ 2 *
        (scaledDirichletE u z₀ a + scaledEnergyA u z₀ a) := by
  let A₀ := scaledEnergyA u z₀ a
  let μB := volume.restrict (ball z₀.1 a)
  let νI := volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) = μB.prod νI := by
    dsimp only [μB, νI]; rw [parabolicCyl_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hf_meas : AEStronglyMeasurable (fun z ↦ ‖u z‖ ^ (18 / 7 : ℝ)) (μB.prod νI) :=
    (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 18 / 7)).comp_aestronglyMeasurable
      (hprod ▸ hu_meas.norm)
  have hg_slice_meas : AEStronglyMeasurable
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ)) νI := by
    rw [euclidBall_def]
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 7 / 3)).comp_aestronglyMeasurable
      hf_meas.prod_swap.integral_prod_right'
  have hG_prod : Integrable (fun z ↦ velGradNormSq (G z)) (μB.prod νI) := by
    rwa [IntegrableOn, hprod] at hG_int
  let maj : ℝ → ℝ := fun t ↦ ballH1L6Const * (a * A₀) ^ 2 *
    ((∫ x, velGradNormSq (G (x, t)) ∂μB) + a⁻¹ ^ 2 * (a * A₀))
  have hmaj_int : Integrable maj νI :=
    (hG_prod.integral_prod_right.add (integrable_const _)).const_mul _
  have hae_bound : ∀ᵐ t ∂νI,
      (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ) ≤ maj t := by
    refine (ae_w1p_slice_of_scaledEnergy ha hbddA hG_int hw).mono fun t ⟨⟨v, hv, hG⟩, hA_t⟩ ↦ ?_
    rw [euclidBall_def]
    have h18 := setIntegral_ball_norm_rpow_eighteen_div_seven_le_of_w1p_coords ha v hv hG
    have hI2_nn : 0 ≤ ∫ x in ball z₀.1 a, ‖u (x, t)‖ ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _
    have hG_nn : 0 ≤ ∫ x, velGradNormSq (G (x, t)) ∂μB :=
      integral_nonneg fun _ ↦ velGradNormSq_nonneg _
    rw [show (∫ x in ball z₀.1 a, ∑ i : Fin 3, ∑ j : Fin 3, G (x, t) i j ^ 2) =
      ∫ x, velGradNormSq (G (x, t)) ∂μB from
        integral_congr_ae (Eventually.of_forall fun _ ↦ (velGradNormSq_apply _).symm)] at h18
    exact h18.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hI2_nn hA_t 2) ballH1L6Const_pos.le)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hA_t (sq_nonneg _)))
      (add_nonneg hG_nn (mul_nonneg (sq_nonneg _) hI2_nn))
      (mul_nonneg ballH1L6Const_pos.le (sq_nonneg _)))
  have hg_int : Integrable
      (fun t ↦ (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ)) νI :=
    hmaj_int.mono' hg_slice_meas (hae_bound.mono fun t ht ↦ by
      rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (setIntegral_nonneg
        (isOpen_euclidBall _ _).measurableSet fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)])
  have hfub_G : ∫ t, (∫ x, velGradNormSq (G (x, t)) ∂μB) ∂νI = a * scaledDirichletE u z₀ a := by
    rw [show ∫ t, (∫ x, velGradNormSq (G (x, t)) ∂μB) ∂νI =
        ∫ z in parabolicCyl z₀ a, velGradNormSq (G z) by
      rw [hprod]; exact (integral_prod_symm _ hG_prod).symm,
      scaledDirichletE_eq_of_hasWeakVelGradOn hG_int hw, mul_inv_cancel_left₀ ha.ne']
  have hvol_I : νI.real univ = a ^ 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_sub_cancel,
      ENNReal.toReal_ofReal (sq_nonneg a)]
  have ha2_id : a ^ 2 * a⁻¹ ^ 2 = 1 := by field_simp [ha.ne']
  calc ∫ t in Ioo (z₀.2 - a ^ 2) z₀.2,
        (∫ x in euclidBall z₀.1 a, ‖u (x, t)‖ ^ (18 / 7 : ℝ)) ^ (7 / 3 : ℝ)
      ≤ ∫ t, maj t ∂νI := integral_mono_ae hg_int hmaj_int hae_bound
    _ = ballH1L6Const * (a * A₀) ^ 2 *
          (a * scaledDirichletE u z₀ a + a ^ 2 * (a⁻¹ ^ 2 * (a * A₀))) := by
        dsimp only [maj]
        rw [integral_const_mul, integral_add hG_prod.integral_prod_right (integrable_const _),
          hfub_G, integral_const, hvol_I, smul_eq_mul]
    _ = ballH1L6Const * a ^ 3 * A₀ ^ 2 * (scaledDirichletE u z₀ a + A₀) := by
        rw [← mul_assoc (a ^ 2), ha2_id, one_mul]; ring

private lemma integrableOn_parabolicCyl_rpow_of_uniform_slice {f : Spacetime3 → Vec3}
    {z₀ : Spacetime3} {a p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (parabolicCyl z₀ a)))
    (hslice : ∀ t ∈ Ioo (z₀.2 - a ^ 2) z₀.2,
      IntegrableOn (fun x ↦ ‖f (x, t)‖ ^ p) (euclidBall z₀.1 a) volume ∧
        (∫ x in euclidBall z₀.1 a, ‖f (x, t)‖ ^ p) ≤ C) :
    IntegrableOn (fun z ↦ ‖f z‖ ^ p) (parabolicCyl z₀ a) volume ∧
      ∫ z in parabolicCyl z₀ a, ‖f z‖ ^ p ≤ a ^ 2 * C := by
  let μB := volume.restrict (euclidBall z₀.1 a)
  let νI := volume.restrict (Ioo (z₀.2 - a ^ 2) z₀.2)
  have : IsFiniteMeasure νI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hprod : (volume : Measure Spacetime3).restrict (parabolicCyl z₀ a) = μB.prod νI := by
    dsimp only [μB, νI]
    rw [parabolicCyl_def, euclidBall_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hf_p : AEStronglyMeasurable (fun z ↦ ‖f z‖ ^ p) (μB.prod νI) :=
    (Real.continuous_rpow_const hp).comp_aestronglyMeasurable (hprod ▸ hf_meas.norm)
  have hint : Integrable (fun z ↦ ‖f z‖ ^ p) (μB.prod νI) := by
    rw [integrable_prod_iff' hf_p]
    refine ⟨(ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hslice t ht).1,
      (integrable_const C).mono hf_p.prod_swap.norm.integral_prod_right'
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Real.norm_of_nonneg hC,
      show (∫ x, ‖‖f (x, t)‖ ^ p‖ ∂μB) = ∫ x in euclidBall z₀.1 a, ‖f (x, t)‖ ^ p from
        integral_congr_ae (Eventually.of_forall fun _ ↦
          Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _))]
    exact (hslice t ht).2
  refine ⟨by rwa [IntegrableOn, hprod], ?_⟩
  have hvol : νI.real univ = a ^ 2 := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo, sub_sub_cancel,
      ENNReal.toReal_ofReal (sq_nonneg a)]
  calc ∫ z in parabolicCyl z₀ a, ‖f z‖ ^ p
      = ∫ t, (∫ x, ‖f (x, t)‖ ^ p ∂μB) ∂νI := by rw [hprod]; exact integral_prod_symm _ hint
    _ ≤ ∫ _, C ∂νI := integral_mono_ae hint.integral_prod_right (integrable_const C)
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hslice t ht).2)
    _ = a ^ 2 * C := by rw [integral_const, hvol, smul_eq_mul]

private lemma norm_sub_rpow_le {p : ℝ} (hp : 0 ≤ p) (x y : Vec3) :
    ‖x - y‖ ^ p ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
  have htri : ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ :=
    (norm_sub_le _ _).trans ((add_le_add (le_max_left _ _) (le_max_right _ _)).trans_eq (by ring))
  calc ‖x - y‖ ^ p ≤ (2 * max ‖x‖ ‖y‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) htri hp
    _ = (2 : ℝ) ^ p * (max ‖x‖ ‖y‖) ^ p :=
        Real.mul_rpow zero_le_two (le_trans (norm_nonneg _) (le_max_left _ _))
    _ ≤ (2 : ℝ) ^ p * (‖x‖ ^ p + ‖y‖ ^ p) := by
        gcongr; rcases max_cases ‖x‖ ‖y‖ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
        · exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        · exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)

/-- Hölder upgrade from uniform-in-$t$ $L^{9/8}(B_a(x_0))$ convergence and a uniform
$L^{10/3}(Q_a(z_0))$ bound to strong $L^3(Q_a(z_0))$ convergence ($1/3 = (8/53)/(9/8) +
(45/53)/(10/3)$). -/
theorem tendsto_setIntegral_parabolicCyl_norm_pow_three_of_uniform_l98
    {w : ℕ → Spacetime3 → Vec3} {v : Spacetime3 → Vec3} {z₀ : Spacetime3} {a K : ℝ}
    (ha : 0 < a)
    (hw_meas : ∀ k, AEStronglyMeasurable (w k) (volume.restrict (parabolicCyl z₀ a)))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (parabolicCyl z₀ a)))
    (hw_103 : ∀ᶠ k in atTop, IntegrableOn (fun z ↦ ‖w k z‖ ^ (10 / 3 : ℝ)) (parabolicCyl z₀ a)
      volume ∧ (∫ z in parabolicCyl z₀ a, ‖w k z‖ ^ (10 / 3 : ℝ)) ≤ K)
    (hv_103 : IntegrableOn (fun z ↦ ‖v z‖ ^ (10 / 3 : ℝ)) (parabolicCyl z₀ a) volume)
    (hl98 : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ t ∈ Ioo (z₀.2 - a ^ 2) z₀.2,
      IntegrableOn (fun x ↦ ‖w k (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) (euclidBall z₀.1 a) volume ∧
        (∫ x in euclidBall z₀.1 a, ‖w k (x, t) - v (x, t)‖ ^ (9 / 8 : ℝ)) < ε) :
    Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ a, ‖w k z - v z‖ ^ 3) atTop (𝓝 0) := by
  let Q := parabolicCyl z₀ a; let μQ := volume.restrict Q
  let M₁₀ : ℝ := max ((2 : ℝ) ^ (10 / 3 : ℝ) * (max K 0 + ∫ z in Q, ‖v z‖ ^ (10 / 3 : ℝ))) 0 + 1
  have hl98_Q : Tendsto (fun k ↦ ∫ z in Q, ‖w k z - v z‖ ^ (9 / 8 : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    refine (hl98 (ε / (2 * a ^ 2)) (div_pos hε (by positivity))).mono fun k hk ↦ ?_
    have hbd := (integrableOn_parabolicCyl_rpow_of_uniform_slice (p := 9 / 8) (by norm_num)
      (by positivity) ((hw_meas k).sub hv_meas) fun t ht ↦ ⟨(hk t ht).1, (hk t ht).2.le⟩).2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_parabolicCyl z₀ a)
      fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    calc ∫ z in Q, ‖w k z - v z‖ ^ (9 / 8 : ℝ) ≤ a ^ 2 * (ε / (2 * a ^ 2)) := hbd
      _ = ε / 2 := by field_simp [ha2.ne']
      _ < ε := half_lt_self hε
  have h_upper : ∀ᶠ k in atTop, (∫ z in Q, ‖w k z - v z‖ ^ 3) ≤
      ((∫ z in Q, ‖w k z - v z‖ ^ (9 / 8 : ℝ)) ^ (8 / 53 : ℝ)) * (M₁₀ ^ (45 / 53 : ℝ)) := by
    refine (hw_103.and (hl98 1 zero_lt_one)).mono fun k ⟨⟨hw_int, hw_le⟩, hk98⟩ ↦ ?_
    have hdiff_m : AEStronglyMeasurable (fun z ↦ w k z - v z) μQ := (hw_meas k).sub hv_meas
    have hmaj_103 : Integrable
        (fun z ↦ (2 : ℝ) ^ (10 / 3 : ℝ) * (‖w k z‖ ^ (10 / 3 : ℝ) + ‖v z‖ ^ (10 / 3 : ℝ))) μQ :=
      (hw_int.add hv_103).const_mul ((2 : ℝ) ^ (10 / 3 : ℝ))
    have hdiff_103_int : Integrable (fun z ↦ ‖w k z - v z‖ ^ (10 / 3 : ℝ)) μQ :=
      hmaj_103.mono'
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
          hdiff_m.norm)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact norm_sub_rpow_le (by norm_num) (w k z) (v z))
    have hdiff_103_bound : (∫ z in Q, ‖w k z - v z‖ ^ (10 / 3 : ℝ)) ≤ M₁₀ := by
      have h1 : (∫ z in Q, ‖w k z - v z‖ ^ (10 / 3 : ℝ)) ≤
          (2 : ℝ) ^ (10 / 3 : ℝ) * (max K 0 + ∫ z in Q, ‖v z‖ ^ (10 / 3 : ℝ)) :=
        ((integral_mono hdiff_103_int hmaj_103
          fun z ↦ norm_sub_rpow_le (by norm_num) (w k z) (v z)).trans_eq
          (by rw [integral_const_mul, integral_add hw_int hv_103])).trans (by
            gcongr; exact hw_le.trans (le_max_left K 0))
      exact (h1.trans (le_max_left _ 0)).trans (by dsimp [M₁₀]; linarith)
    have hdiff_98_int : Integrable (fun z ↦ ‖w k z - v z‖ ^ (9 / 8 : ℝ)) μQ :=
      (integrableOn_parabolicCyl_rpow_of_uniform_slice (p := 9 / 8) (by norm_num) zero_le_one
        hdiff_m fun t ht ↦ ⟨(hk98 t ht).1, (hk98 t ht).2.le⟩).1
    have hpq : Real.HolderConjugate (53 / 8 : ℝ) (53 / 45 : ℝ) :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have hmem1 : MemLp (fun z ↦ ‖w k z - v z‖ ^ (9 / 53 : ℝ)) (ENNReal.ofReal (53 / 8)) μQ :=
      (integrable_norm_rpow_iff
        ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hdiff_m.norm)
        (by norm_num) ENNReal.ofReal_ne_top).1 (by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 53 / 8),
          ← Real.rpow_mul (norm_nonneg _),
          show (9 / 53 : ℝ) * (53 / 8) = 9 / 8 by norm_num] using hdiff_98_int)
    have hmem2 : MemLp (fun z ↦ ‖w k z - v z‖ ^ (150 / 53 : ℝ)) (ENNReal.ofReal (53 / 45)) μQ :=
      (integrable_norm_rpow_iff
        ((Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable hdiff_m.norm)
        (by norm_num) ENNReal.ofReal_ne_top).1 (by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 53 / 45),
          ← Real.rpow_mul (norm_nonneg _),
          show (150 / 53 : ℝ) * (53 / 45) = 10 / 3 by norm_num] using hdiff_103_int)
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hmem1 hmem2
    rw [show (fun z ↦ ‖w k z - v z‖ ^ (9 / 53 : ℝ) * ‖w k z - v z‖ ^ (150 / 53 : ℝ)) =
          fun z ↦ ‖w k z - v z‖ ^ 3 from funext fun z ↦ by
        rw [← Real.rpow_add' (norm_nonneg _) (by norm_num),
          show (9 / 53 : ℝ) + 150 / 53 = (3 : ℕ) by norm_num, Real.rpow_natCast],
      show (fun z ↦ (‖w k z - v z‖ ^ (9 / 53 : ℝ)) ^ (53 / 8 : ℝ)) =
          fun z ↦ ‖w k z - v z‖ ^ (9 / 8 : ℝ) from funext fun z ↦ by
        rw [← Real.rpow_mul (norm_nonneg _)]; norm_num,
      show (fun z ↦ (‖w k z - v z‖ ^ (150 / 53 : ℝ)) ^ (53 / 45 : ℝ)) =
          fun z ↦ ‖w k z - v z‖ ^ (10 / 3 : ℝ) from funext fun z ↦ by
        rw [← Real.rpow_mul (norm_nonneg _)]; norm_num,
      show (1 : ℝ) / (53 / 8) = 8 / 53 by norm_num,
      show (1 : ℝ) / (53 / 45) = 45 / 53 by norm_num] at hhold
    exact hhold.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_parabolicCyl z₀ a)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hdiff_103_bound (by norm_num))
      (Real.rpow_nonneg (setIntegral_nonneg (measurableSet_parabolicCyl z₀ a)
        fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _))
  exact squeeze_zero' (Eventually.of_forall fun k ↦
      setIntegral_nonneg (measurableSet_parabolicCyl z₀ a) fun _ _ ↦ pow_nonneg (norm_nonneg _) 3)
    h_upper (by
      rw [show (0 : ℝ) = (0 : ℝ) ^ (8 / 53 : ℝ) * M₁₀ ^ (45 / 53 : ℝ) by norm_num]
      exact ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 8 / 53)).continuousAt.tendsto.comp
        hl98_Q).mul_const _)

/-- Coordinatewise cube-integral convergence $\iint_{Q_a(z_0)} |w_{k,i}|^3 \to \iint_{Q_a(z_0)}
|v_i|^3$ from strong $L^3(Q_a(z_0))$ convergence. -/
theorem tendsto_setIntegral_parabolicCyl_abs_coord_pow_three
    {w : ℕ → Spacetime3 → Vec3} {v : Spacetime3 → Vec3} {z₀ : Spacetime3} {a : ℝ}
    (hw_meas : ∀ k, AEStronglyMeasurable (w k) (volume.restrict (parabolicCyl z₀ a)))
    (hv_meas : AEStronglyMeasurable v (volume.restrict (parabolicCyl z₀ a)))
    (hw_l3 : ∀ᶠ k in atTop, IntegrableOn (fun z ↦ ‖w k z‖ ^ 3) (parabolicCyl z₀ a) volume)
    (hv_l3 : IntegrableOn (fun z ↦ ‖v z‖ ^ 3) (parabolicCyl z₀ a) volume)
    (hl3 : Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ a, ‖w k z - v z‖ ^ 3) atTop (𝓝 0))
    (i : Fin 3) :
    Tendsto (fun k ↦ ∫ z in parabolicCyl z₀ a, |w k z i| ^ 3) atTop
      (𝓝 (∫ z in parabolicCyl z₀ a, |v z i| ^ 3)) := by
  let Q := parabolicCyl z₀ a; let μQ := volume.restrict Q
  have hcoord_mem : ∀ {f : Spacetime3 → Vec3}, AEStronglyMeasurable f μQ →
      IntegrableOn (fun z ↦ ‖f z‖ ^ 3) Q volume → MemLp (fun z ↦ |f z i|) 3 μQ :=
    fun {f} hf_m hf_l3 ↦ by
      have hm : AEStronglyMeasurable (fun z ↦ |f z i|) μQ :=
        continuous_abs.comp_aestronglyMeasurable
          ((proj i : Vec3 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf_m)
      refine (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp <| hf_l3.mono'
        ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 3)).comp_aestronglyMeasurable
          hm.norm) (Eventually.of_forall fun z ↦ ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_abs,
        abs_of_nonneg (pow_nonneg (abs_nonneg (f z i)) 3)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (f z) i) 3
  have heLp_cube : ∀ {f : Spacetime3 → Vec3}, MemLp (fun z ↦ |f z i|) 3 μQ →
      (eLpNorm (fun z ↦ |f z i|) 3 μQ).toReal ^ 3 = ∫ z in Q, |f z i| ^ 3 := fun {f} hf_mem ↦ by
    rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hf_mem.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, abs_abs]
    rw [← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (setIntegral_nonneg (measurableSet_parabolicCyl z₀ a)
        fun _ _ ↦ pow_nonneg (abs_nonneg _) 3)]
    norm_num; rfl
  have hv_mem := hcoord_mem hv_meas hv_l3
  have hnorm_lim : Tendsto (fun k ↦ (eLpNorm (fun z ↦ |w k z i|) 3 μQ).toReal) atTop
      (𝓝 (eLpNorm (fun z ↦ |v z i|) 3 μQ).toReal) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
        rw [show (0 : ℝ) = (0 : ℝ) ^ (1 / 3 : ℝ) by norm_num]
        exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)).continuousAt.tendsto.comp
          hl3)
    refine hw_l3.mono fun k hwk_l3 ↦ ?_
    have hwk_mem := hcoord_mem (hw_meas k) hwk_l3
    have hdiff_l3 : Integrable (fun z ↦ ‖w k z - v z‖ ^ 3) μQ :=
      ((hwk_l3.add hv_l3).const_mul 8).mono' (((hw_meas k).sub hv_meas).norm.pow 3)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
          simpa [Real.rpow_ofNat, show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num] using
            norm_sub_rpow_le (p := 3) (by norm_num) (w k z) (v z))
    have hdiff_mem : MemLp (fun z ↦ w k z - v z) 3 μQ :=
      (integrable_norm_rpow_iff ((hw_meas k).sub hv_meas) (by norm_num) (by norm_num)).mp
        (by simpa [Real.rpow_ofNat] using hdiff_l3)
    have hsub_le : eLpNorm (fun z ↦ |w k z i| - |v z i|) 3 μQ ≤
        eLpNorm (fun z ↦ w k z - v z) 3 μQ :=
      eLpNorm_mono_ae (hwk_mem.aestronglyMeasurable.sub hv_mem.aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_abs_sub_abs_le_abs_sub _ _).trans (PiLp.norm_apply_le (w k z - v z) i))
    have htoReal : (eLpNorm (fun z ↦ w k z - v z) 3 μQ).toReal =
        (∫ z in Q, ‖w k z - v z‖ ^ 3) ^ (1 / 3 : ℝ) := by
      rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
        hdiff_mem.aestronglyMeasurable]
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, one_div]; rfl
    have htri : ‖(eLpNorm (fun z ↦ |w k z i|) 3 μQ).toReal -
        (eLpNorm (fun z ↦ |v z i|) 3 μQ).toReal‖ ≤
        (eLpNorm (fun z ↦ |w k z i| - |v z i|) 3 μQ).toReal := by
      have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
      let fk : Lp ℝ 3 μQ := hwk_mem.toLp _
      let fv : Lp ℝ 3 μQ := hv_mem.toLp _
      have h1 : ‖fk‖ = (eLpNorm (fun z ↦ |w k z i|) 3 μQ).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hwk_mem.coeFn_toLp]
      have h2 : ‖fv‖ = (eLpNorm (fun z ↦ |v z i|) 3 μQ).toReal := by
        rw [Lp.norm_def, eLpNorm_congr_ae hv_mem.coeFn_toLp]
      have h3 : ‖fk - fv‖ = (eLpNorm (fun z ↦ |w k z i| - |v z i|) 3 μQ).toReal := by
        rw [Lp.norm_def]
        exact congrArg ENNReal.toReal <| eLpNorm_congr_ae <|
          (Lp.coeFn_sub _ _).trans <| hwk_mem.coeFn_toLp.sub hv_mem.coeFn_toLp
      rw [← h1, ← h2, ← h3, Real.norm_eq_abs]
      exact abs_norm_sub_norm_le fk fv
    exact htri.trans ((ENNReal.toReal_mono hdiff_mem.eLpNorm_ne_top hsub_le).trans_eq htoReal)
  rw [← heLp_cube hv_mem]
  exact (hnorm_lim.pow 3).congr'
    (hw_l3.mono fun k hwk_l3 ↦ heLp_cube (hcoord_mem (hw_meas k) hwk_l3))

end IncompressibleNavierStokes

end
