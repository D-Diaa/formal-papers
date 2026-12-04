module

public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.LocalEnergy
public import PaperLib.Analysis.IncompressibleNavierStokesRegularity.ScaledEnergy.PressurePoisson

import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Harmonic Ball Decay and Scaled Pressure Decay Estimate

This module derives the Seregin–Zhou two-radius decay estimate for the scaled $L^{3/2}$ pressure
functional $D(\pi; (0, 0), r)$ of a global suitable weak solution on $\mathbb{R}^3 \times (-1, 0)$
satisfying `HasLocalL4GagliardoBoundOn (-1) 0 B u`.

1. **Harmonic $L^{3/2}$ ball decay**: via Weyl's lemma
   (`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`), the mean-value identity on balls
   (`InnerProductSpace.HarmonicOnNhd.setIntegral_ball_eq`), and Hölder's inequality, every weakly
   harmonic function $h \in L^{3/2}(B_\rho)$ satisfies
   $\int_{B_r} |h|^{3/2} \le 8 (r/\rho)^3 \int_{B_\rho} |h|^{3/2}$ for $0 < r \le \rho/2$.
2. **Slicewise pressure decay**: splitting $\pi(\cdot, t) = \pi_1 + h$ on $B_\rho(0)$ via
   `exists_pressure_decomp_ball` and controlling $\|\pi_1\|_{L^{3/2}(B_s)}$ by Hölder's
   inequality from $\|\pi_1\|_{L^2(\mathbb{R}^3)} \le 9 \|u(\cdot, t)\|_{L^4(B_\rho)}^2$.
3. **Parabolic integration**: integrating over $t \in (-r^2, 0)$ with
   `integral_rpow_three_fourths_le` and `setIntegral_gagliardoSliceBound_le` yields
   $D(\pi; r) \le 64 (r/\rho) D(\pi; \rho) +
     c_D (\rho/r)^{3/4} B^{3/2} (A(2\rho) + E(2\rho))^{3/4}$.

## Main declarations
* `IncompressibleNavierStokes.setIntegral_ball_rpow_three_halves_le_of_weaklyHarmonicOn`
* `IncompressibleNavierStokes.pressureDecayConst`
* `IncompressibleNavierStokes.pressureDecayConst_pos`
* `IncompressibleNavierStokes.scaledPressureD_decay`
-/

public section
noncomputable section

namespace IncompressibleNavierStokes

open EuclideanSpace MeasureTheory Metric Set Filter InnerProductSpace
open scoped ContDiff Distributions ENNReal Laplacian LineDeriv RealInnerProductSpace

/-! ### Elementary $L^{3/2}$ inequalities and harmonic ball decay -/

private lemma abs_add_rpow_three_halves_le (a b : ℝ) :
    |a + b| ^ (3 / 2 : ℝ) ≤
      2 ^ (3 / 2 : ℝ) * (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := by ring
  have hmax_nn : 0 ≤ max |a| |b| := le_trans (abs_nonneg a) (le_max_left _ _)
  have h2 : |a + b| ^ (3 / 2 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) * (max |a| |b|) ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow (by norm_num) hmax_nn]
    exact Real.rpow_le_rpow (abs_nonneg _) h1 (by norm_num)
  have h3 : (max |a| |b|) ^ (3 / 2 : ℝ) ≤ |a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ) := by
    rcases le_total |a| |b| with hle | hle
    · rw [max_eq_right hle]
      linarith [Real.rpow_nonneg (abs_nonneg a) (3 / 2 : ℝ)]
    · rw [max_eq_left hle]
      linarith [Real.rpow_nonneg (abs_nonneg b) (3 / 2 : ℝ)]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

private lemma setIntegral_ball_rpow_three_halves_le_l2 (s : ℝ) {f : Vec3 → ℝ}
    (hf : MemLp f 2 volume) :
    IntegrableOn (fun x ↦ |f x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) s) volume ∧
      (∫ x in ball (0 : Vec3) s, |f x| ^ (3 / 2 : ℝ)) ≤
        (volume.real (ball (0 : Vec3) s)) ^ (1 / 4 : ℝ) * (∫ x, |f x| ^ 2) ^ (3 / 4 : ℝ) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec3) s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hf2_glob : Integrable (fun x ↦ |f x| ^ 2) volume := by
    simpa only [Real.norm_eq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hpow : ∀ x, (|f x| ^ 2) ^ (3 / 4 : ℝ) = |f x| ^ (3 / 2 : ℝ) := fun x ↦ by
    rw [← Real.rpow_natCast |f x| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  obtain ⟨hint, hle⟩ := integral_rpow_three_fourths_le
    (μ := volume.restrict (ball (0 : Vec3) s))
    (fun x ↦ sq_nonneg |f x|) hf2_glob.integrableOn
  simp_rw [hpow] at hint hle
  refine ⟨hint, hle.trans ?_⟩
  rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg measureReal_nonneg _)
  refine Real.rpow_le_rpow
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
    (setIntegral_le_integral hf2_glob (Eventually.of_forall fun _ ↦ sq_nonneg _))
    (by norm_num)

/-- $L^{3/2}$ ball decay for weakly harmonic functions: if $h$ is weakly harmonic on $B_\rho(0)$
with $|h|^{3/2} \in L^1(B_\rho(0))$, then for every $0 < r \le \rho/2$,
$\int_{B_r(0)} |h|^{3/2} \le 8 (r / \rho)^3 \int_{B_\rho(0)} |h|^{3/2}$. -/
theorem setIntegral_ball_rpow_three_halves_le_of_weaklyHarmonicOn {ρ r : ℝ} (hr : 0 < r)
    (hrρ : r ≤ ρ / 2) {h : Vec3 → ℝ}
    (hh : TauCeti.WeaklyHarmonicOn volume ⟨ball (0 : Vec3) ρ, isOpen_ball⟩ h)
    (hh_int : IntegrableOn (fun x ↦ |h x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) ρ) volume) :
    (∫ x in ball (0 : Vec3) r, |h x| ^ (3 / 2 : ℝ)) ≤
      8 * (r / ρ) ^ 3 * ∫ x in ball (0 : Vec3) ρ, |h x| ^ (3 / 2 : ℝ) := by
  have hρ : 0 < ρ := by linarith
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hrlt : r < ρ := by linarith
  obtain ⟨v, hv_harm, hhv⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hv_int : IntegrableOn (fun x ↦ |v x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) ρ) volume :=
    hh_int.congr_fun_ae (hhv.mono fun x hx ↦ by dsimp only; rw [hx])
  have hhv_r : h =ᵐ[volume.restrict (ball (0 : Vec3) r)] v :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrlt.le) hhv
  have hlhs : (∫ x in ball (0 : Vec3) r, |h x| ^ (3 / 2 : ℝ)) =
      ∫ x in ball (0 : Vec3) r, |v x| ^ (3 / 2 : ℝ) :=
    setIntegral_congr_ae measurableSet_ball
      ((ae_restrict_iff' measurableSet_ball).mp hhv_r |>.mono fun x hx hmem ↦ by rw [hx hmem])
  have hrhs : (∫ x in ball (0 : Vec3) ρ, |h x| ^ (3 / 2 : ℝ)) =
      ∫ x in ball (0 : Vec3) ρ, |v x| ^ (3 / 2 : ℝ) :=
    setIntegral_congr_ae measurableSet_ball
      ((ae_restrict_iff' measurableSet_ball).mp hhv |>.mono fun x hx hmem ↦ by rw [hx hmem])
  rw [hlhs, hrhs]
  have hvol_ρ : 0 < volume.real (ball (0 : Vec3) ρ) := by
    rw [volume_real_ball_vec3 hρ.le]
    exact mul_pos (pow_pos hρ 3) volume_real_unitBall_pos
  have hvol_half : volume.real (ball (0 : Vec3) (ρ / 2)) =
      (1 / 8 : ℝ) * volume.real (ball (0 : Vec3) ρ) := by
    rw [volume_real_ball_vec3 hρ2.le, volume_real_ball_vec3 hρ.le]
    ring
  have hpt : ∀ x ∈ ball (0 : Vec3) r,
      |v x| ^ (3 / 2 : ℝ) ≤
        8 * (volume.real (ball (0 : Vec3) ρ))⁻¹ *
          ∫ y in ball (0 : Vec3) ρ, |v y| ^ (3 / 2 : ℝ) := by
    intro x hx
    have hx_sub : closedBall x (ρ / 2) ⊆ ball (0 : Vec3) ρ := by
      intro y hy
      rw [mem_ball]
      have hx_dist : dist x (0 : Vec3) < r := mem_ball.mp hx
      have hy_dist : dist y x ≤ ρ / 2 := mem_closedBall.mp hy
      linarith [dist_triangle y x (0 : Vec3)]
    have hx_ball_sub : ball x (ρ / 2) ⊆ ball (0 : Vec3) ρ :=
      ball_subset_closedBall.trans hx_sub
    have hmean := (hv_harm.mono hx_sub).setIntegral_ball_eq (μ := volume)
    rw [smul_eq_mul, Measure.addHaar_real_ball_center volume x (ρ / 2)] at hmean
    set V : ℝ := volume.real (ball (0 : Vec3) (ρ / 2))
    have hV_pos : 0 < V := by
      rw [hvol_half]
      positivity
    have : IsFiniteMeasure (volume.restrict (ball x (ρ / 2))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hv_sub_int : IntegrableOn (fun y ↦ |v y| ^ (3 / 2 : ℝ)) (ball x (ρ / 2)) volume :=
      hv_int.mono_set hx_ball_sub
    have hv_abs_m : AEStronglyMeasurable (fun y ↦ |v y|)
        (volume.restrict (ball x (ρ / 2))) :=
      ((hv_harm.contDiffOn.continuousOn.mono hx_ball_sub).abs).aestronglyMeasurable
        measurableSet_ball
    have hv_mem : MemLp (fun y ↦ |v y|) (ENNReal.ofReal (3 / 2))
        (volume.restrict (ball x (ρ / 2))) := by
      rw [← integrable_norm_rpow_iff hv_abs_m (by norm_num) ENNReal.ofReal_ne_top]
      refine hv_sub_int.congr (Eventually.of_forall fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_abs,
        ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
    have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall fun _ ↦ zero_le_one)
      hv_mem (memLp_const 1)
    have hmeas_ball : (volume.restrict (ball x (ρ / 2))).real Set.univ = V := by
      rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def,
        Measure.addHaar_real_ball_center volume x (ρ / 2)]
    simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hmeas_ball,
      show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at hhold
    set I : ℝ := ∫ y in ball x (ρ / 2), |v y| ^ (3 / 2 : ℝ)
    have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_ball
      fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hV_mul : V * |v x| ≤ I ^ (2 / 3 : ℝ) * V ^ (1 / 3 : ℝ) := by
      calc V * |v x| = |V * v x| := by rw [abs_mul, abs_of_pos hV_pos]
        _ = |∫ y in ball x (ρ / 2), v y| := by rw [← hmean]
        _ ≤ ∫ y in ball x (ρ / 2), |v y| := abs_integral_le_integral_abs
        _ ≤ I ^ (2 / 3 : ℝ) * V ^ (1 / 3 : ℝ) := hhold
    have hrpow := Real.rpow_le_rpow (mul_nonneg hV_pos.le (abs_nonneg _)) hV_mul
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow hV_pos.le (abs_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hI_nn _) (Real.rpow_nonneg hV_pos.le _),
      ← Real.rpow_mul hI_nn, ← Real.rpow_mul hV_pos.le,
      show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      show (1 / 3 : ℝ) * (3 / 2) = 1 / 2 by norm_num,
      Real.rpow_one] at hrpow
    have hV_split : V ^ (3 / 2 : ℝ) = V * V ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hV_pos, Real.rpow_one]
    rw [hV_split, mul_assoc, mul_comm (V ^ (1 / 2 : ℝ))] at hrpow
    have hV_vx : V * |v x| ^ (3 / 2 : ℝ) ≤ I := by
      have hpos_half : 0 < V ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hV_pos _
      nlinarith
    have hI_le : I ≤ ∫ y in ball (0 : Vec3) ρ, |v y| ^ (3 / 2 : ℝ) :=
      setIntegral_mono_set hv_int (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hx_ball_sub.eventuallySubset
    have hinv_eq : V⁻¹ = 8 * (volume.real (ball (0 : Vec3) ρ))⁻¹ := by
      rw [hvol_half]
      field_simp [hvol_ρ.ne']
    calc |v x| ^ (3 / 2 : ℝ)
        = V⁻¹ * (V * |v x| ^ (3 / 2 : ℝ)) := by rw [inv_mul_cancel_left₀ hV_pos.ne']
      _ ≤ V⁻¹ * I := mul_le_mul_of_nonneg_left hV_vx (inv_nonneg.mpr hV_pos.le)
      _ ≤ V⁻¹ * ∫ y in ball (0 : Vec3) ρ, |v y| ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hI_le (inv_nonneg.mpr hV_pos.le)
      _ = 8 * (volume.real (ball (0 : Vec3) ρ))⁻¹ *
            ∫ y in ball (0 : Vec3) ρ, |v y| ^ (3 / 2 : ℝ) := by rw [hinv_eq]
  have hconst_int : IntegrableOn
      (fun _ : Vec3 ↦ 8 * (volume.real (ball (0 : Vec3) ρ))⁻¹ *
        ∫ y in ball (0 : Vec3) ρ, |v y| ^ (3 / 2 : ℝ))
      (ball (0 : Vec3) r) volume :=
    integrableOn_const (hs := measure_ball_lt_top.ne)
  have hint_le : (∫ x in ball (0 : Vec3) r, |v x| ^ (3 / 2 : ℝ)) ≤
      ∫ _ in ball (0 : Vec3) r,
        (8 * (volume.real (ball (0 : Vec3) ρ))⁻¹ *
          ∫ y in ball (0 : Vec3) ρ, |v y| ^ (3 / 2 : ℝ)) :=
    setIntegral_mono_on (hv_int.mono_set (ball_subset_ball hrlt.le)) hconst_int
      measurableSet_ball hpt
  rw [setIntegral_const, smul_eq_mul] at hint_le
  refine hint_le.trans_eq ?_
  rw [volume_real_ball_vec3 hr.le, volume_real_ball_vec3 hρ.le]
  have hv1 : volume.real (ball (0 : Vec3) 1) ≠ 0 := volume_real_unitBall_pos.ne'
  field_simp [hρ.ne', hv1]

/-! ### Slicewise pressure decay and parabolic integration -/

private lemma slice_pressure_rpow_three_halves_decay {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ / 2)
    {w : Vec3 → Vec3} {p : Vec3 → ℝ}
    (hw_m : AEStronglyMeasurable w (volume.restrict (ball (0 : Vec3) ρ)))
    (hw4 : IntegrableOn (fun x ↦ ‖w x‖ ^ 4) (ball (0 : Vec3) ρ) volume)
    (hp_loc : LocallyIntegrableOn p (ball (0 : Vec3) ρ) volume)
    (hp_int : IntegrableOn (fun x ↦ |p x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) ρ) volume)
    (hpois : ∀ φ : 𝓓(⟨ball (0 : Vec3) ρ, isOpen_ball⟩, ℝ),
      (∫ x, Δ (φ : Vec3 → ℝ) x * p x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x, ∂_{(single i (1 : ℝ) : Vec3)} (∂_{(single j (1 : ℝ) : Vec3)} φ) x *
            (w x i * w x j) = 0) :
    (∫ x in ball (0 : Vec3) r, |p x| ^ (3 / 2 : ℝ)) ≤
      64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
        1836 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) *
          (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) := by
  have hρ : 0 < ρ := by linarith
  have hrlt : r < ρ := by linarith
  obtain ⟨π₁, hπ₁_lp, hπ₁_l2, hh_harm⟩ :=
    PaperLib.IncompressibleNavierStokes.exists_pressure_decomp_ball hw_m hw4 hp_loc hpois
  obtain ⟨hπ₁_int_ρ, hπ₁_le_ρ⟩ := setIntegral_ball_rpow_three_halves_le_l2 ρ hπ₁_lp
  obtain ⟨hπ₁_int_r, hπ₁_le_r⟩ := setIntegral_ball_rpow_three_halves_le_l2 r hπ₁_lp
  let h : Vec3 → ℝ := fun x ↦ p x - π₁ x
  have hh_int_ρ : IntegrableOn (fun x ↦ |h x| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) ρ) volume := by
    have hm : AEStronglyMeasurable (fun x ↦ |h x| ^ (3 / 2 : ℝ))
        (volume.restrict (ball (0 : Vec3) ρ)) := by
      have hm_h : AEStronglyMeasurable h (volume.restrict (ball (0 : Vec3) ρ)) :=
        hp_loc.aestronglyMeasurable.sub
          (hπ₁_lp.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      exact (Real.continuous_rpow_const
        (by norm_num : (0 : ℝ) ≤ 3 / 2)).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hm_h)
    refine ((hp_int.add hπ₁_int_ρ).const_mul (2 ^ (3 / 2 : ℝ))).mono' hm
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have hsub : |h x| ^ (3 / 2 : ℝ) = |p x + (-π₁ x)| ^ (3 / 2 : ℝ) := by
      simp only [h, sub_eq_add_neg]
    rw [hsub]
    simpa only [abs_neg, Pi.add_apply] using abs_add_rpow_three_halves_le (p x) (-π₁ x)
  have hh_le_ρ : (∫ x in ball (0 : Vec3) ρ, |h x| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) *
        ((∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
          ∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ)) := by
    calc ∫ x in ball (0 : Vec3) ρ, |h x| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) ρ,
            2 ^ (3 / 2 : ℝ) * (|p x| ^ (3 / 2 : ℝ) + |π₁ x| ^ (3 / 2 : ℝ)) := by
          refine setIntegral_mono hh_int_ρ ((hp_int.add hπ₁_int_ρ).const_mul _) fun x ↦ ?_
          have hsub : |h x| ^ (3 / 2 : ℝ) = |p x + (-π₁ x)| ^ (3 / 2 : ℝ) := by
            simp only [h, sub_eq_add_neg]
          rw [hsub]
          simpa only [abs_neg] using abs_add_rpow_three_halves_le (p x) (-π₁ x)
      _ = 2 ^ (3 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hp_int hπ₁_int_ρ]
  have hh_decay :=
    setIntegral_ball_rpow_three_halves_le_of_weaklyHarmonicOn hr hrρ hh_harm hh_int_ρ
  have hp_le_r : (∫ x in ball (0 : Vec3) r, |p x| ^ (3 / 2 : ℝ)) ≤
      2 ^ (3 / 2 : ℝ) *
        ((∫ x in ball (0 : Vec3) r, |h x| ^ (3 / 2 : ℝ)) +
          ∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ)) := by
    have hh_int_r := hh_int_ρ.mono_set (ball_subset_ball hrlt.le)
    calc ∫ x in ball (0 : Vec3) r, |p x| ^ (3 / 2 : ℝ)
        ≤ ∫ x in ball (0 : Vec3) r,
            2 ^ (3 / 2 : ℝ) * (|h x| ^ (3 / 2 : ℝ) + |π₁ x| ^ (3 / 2 : ℝ)) := by
          refine setIntegral_mono (hp_int.mono_set (ball_subset_ball hrlt.le))
            ((hh_int_r.add hπ₁_int_r).const_mul _) fun x ↦ ?_
          have hadd : p x = h x + π₁ x := by simp [h]
          conv_lhs => rw [hadd]
          exact abs_add_rpow_three_halves_le (h x) (π₁ x)
      _ = 2 ^ (3 / 2 : ℝ) *
            ((∫ x in ball (0 : Vec3) r, |h x| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ)) := by
          rw [integral_const_mul, integral_add hh_int_r hπ₁_int_r]
  have hvol_pow : ∀ {s : ℝ}, 0 < s →
      (volume.real (ball (0 : Vec3) s)) ^ (1 / 4 : ℝ) =
        volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) := fun {s} hs ↦ by
    rw [volume_real_ball_vec3 hs.le,
      Real.mul_rpow (pow_nonneg hs.le 3) volume_real_unitBall_pos.le,
      ← Real.rpow_natCast s 3, ← Real.rpow_mul hs.le, mul_comm]
    norm_num
  have h81_pow : (∫ x, |π₁ x| ^ 2) ^ (3 / 4 : ℝ) ≤
      27 * (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) := by
    have hw4_nn : 0 ≤ ∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4 :=
      setIntegral_nonneg measurableSet_ball fun _ _ ↦ pow_nonneg (norm_nonneg _) 4
    have h81 : (81 : ℝ) ^ (3 / 4 : ℝ) = 27 := by
      rw [show (81 : ℝ) = (3 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (∫ x, |π₁ x| ^ 2) ^ (3 / 4 : ℝ)
        ≤ (81 * ∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hπ₁_l2 (by norm_num)
      _ = 27 * (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hw4_nn, h81]
  have hπ₁_bound : ∀ {s : ℝ}, 0 < s →
      (∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)) ≤
        27 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) *
          (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) := fun {s} hs ↦ by
    obtain ⟨_, hle⟩ := setIntegral_ball_rpow_three_halves_le_l2 s hπ₁_lp
    calc ∫ x in ball (0 : Vec3) s, |π₁ x| ^ (3 / 2 : ℝ)
        ≤ (volume.real (ball (0 : Vec3) s)) ^ (1 / 4 : ℝ) *
            (∫ x, |π₁ x| ^ 2) ^ (3 / 4 : ℝ) := hle
      _ ≤ (volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ)) *
            (27 * (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ)) := by
          rw [hvol_pow hs]
          exact mul_le_mul_of_nonneg_left h81_pow (by positivity)
      _ = 27 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * s ^ (3 / 4 : ℝ) *
            (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) := by ring
  have hpow2 : (2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  have hpow2_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by norm_num : (3 / 2 : ℝ) ≤ 2)
    norm_num at h
    exact h
  have hratio : (r / ρ) ^ 3 * ρ ^ (3 / 4 : ℝ) ≤ r ^ (3 / 4 : ℝ) := by
    have hq_pos : 0 < r / ρ := div_pos hr hρ
    have hq_le1 : r / ρ ≤ 1 := (div_le_one hρ).mpr hrlt.le
    have hq_pow : (r / ρ) ^ 3 ≤ (r / ρ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_natCast (r / ρ) 3]
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 (by norm_num)
    calc (r / ρ) ^ 3 * ρ ^ (3 / 4 : ℝ)
        ≤ (r / ρ) ^ (3 / 4 : ℝ) * ρ ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hq_pow (Real.rpow_nonneg hρ.le _)
      _ = r ^ (3 / 4 : ℝ) := by
          rw [Real.div_rpow hr.le hρ.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne']
  set M := volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) *
    (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ)
  have hM_nn : 0 ≤ M := by
    dsimp only [M]
    exact mul_nonneg (Real.rpow_nonneg volume_real_unitBall_pos.le _)
      (Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) _)
  have h1 := hπ₁_bound hρ
  have h2 := hπ₁_bound hr
  have hcomb : (∫ x in ball (0 : Vec3) r, |p x| ^ (3 / 2 : ℝ)) ≤
      64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
        64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ)) +
        2 ^ (3 / 2 : ℝ) * (∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ)) := by
    have hstep1 : (∫ x in ball (0 : Vec3) r, |h x| ^ (3 / 2 : ℝ)) ≤
        8 * (r / ρ) ^ 3 * (2 ^ (3 / 2 : ℝ) *
          ((∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
            ∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ))) :=
      hh_decay.trans (mul_le_mul_of_nonneg_left hh_le_ρ (by positivity))
    have hstep2 := hp_le_r.trans (mul_le_mul_of_nonneg_left
      (add_le_add hstep1 le_rfl) (by positivity))
    refine hstep2.trans_eq ?_
    calc (2 : ℝ) ^ (3 / 2 : ℝ) *
            (8 * (r / ρ) ^ 3 * ((2 : ℝ) ^ (3 / 2 : ℝ) *
              ((∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
                ∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ))) +
              ∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ))
        = 8 * ((2 : ℝ) ^ (3 / 2 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ)) * (r / ρ) ^ 3 *
            ((∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
              ∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ)) +
            (2 : ℝ) ^ (3 / 2 : ℝ) *
              ∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ) := by ring
      _ = 64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |p x| ^ (3 / 2 : ℝ)) +
            64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ)) +
            (2 : ℝ) ^ (3 / 2 : ℝ) *
              ∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ) := by
          rw [hpow2]; ring
  have hterm1 : 64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      64 * 27 * M * r ^ (3 / 4 : ℝ) := by
    calc 64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |π₁ x| ^ (3 / 2 : ℝ))
        ≤ 64 * (r / ρ) ^ 3 * (27 * M * ρ ^ (3 / 4 : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          dsimp only [M]; linarith [h1]
      _ = 64 * 27 * M * ((r / ρ) ^ 3 * ρ ^ (3 / 4 : ℝ)) := by ring
      _ ≤ 64 * 27 * M * r ^ (3 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_left hratio (by positivity)
  have hterm2 : 2 ^ (3 / 2 : ℝ) * (∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ)) ≤
      4 * 27 * M * r ^ (3 / 4 : ℝ) := by
    calc 2 ^ (3 / 2 : ℝ) * (∫ x in ball (0 : Vec3) r, |π₁ x| ^ (3 / 2 : ℝ))
        ≤ 4 * (27 * M * r ^ (3 / 4 : ℝ)) := by
          refine mul_le_mul hpow2_le (by dsimp only [M]; linarith [h2])
            (setIntegral_nonneg measurableSet_ball
              fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by norm_num)
      _ = 4 * 27 * M * r ^ (3 / 4 : ℝ) := by ring
  have hfin : 64 * 27 * M * r ^ (3 / 4 : ℝ) + 4 * 27 * M * r ^ (3 / 4 : ℝ) =
      1836 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) *
        (∫ x in ball (0 : Vec3) ρ, ‖w x‖ ^ 4) ^ (3 / 4 : ℝ) := by
    dsimp only [M]; ring
  linarith

/-- Universal constant in the scaled pressure decay inequality `scaledPressureD_decay`. -/
@[expose] def pressureDecayConst : ℝ :=
  1836 * (4 : ℝ) ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ)

/-- Formula for `pressureDecayConst`. -/
@[simp] theorem pressureDecayConst_eq :
    pressureDecayConst =
      1836 * (4 : ℝ) ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) := rfl

/-- Positivity of `pressureDecayConst`. -/
theorem pressureDecayConst_pos : 0 < pressureDecayConst := by
  rw [pressureDecayConst_eq]
  have hvol := volume_real_unitBall_pos
  positivity

/-- Two-radius decay estimate for the scaled $L^{3/2}$ pressure functional $D(\pi; (0, 0), r)$:
for any global suitable weak solution $(u, \pi)$ on $\mathbb{R}^3 \times (-1, 0)$ satisfying
`HasLocalL4GagliardoBoundOn (-1) 0 B u` and any $0 < r \le \rho / 2$ with $2\rho \le 1$,
$D(\pi; r) \le 64 (r / \rho) D(\pi; \rho) + c_D (\rho / r)^{3/4} B^{3/2}
(A(u; 2\rho) + E(u; 2\rho))^{3/4}$. -/
theorem scaledPressureD_decay {u : Spacetime3 → Vec3} {π : Spacetime3 → ℝ} {B ρ r : ℝ}
    (hsw : IsSuitableWeakSolutionOn Set.univ (-1) 0 u π)
    (hB : HasLocalL4GagliardoBoundOn (-1) 0 B u)
    (hr : 0 < r) (hrρ : r ≤ ρ / 2) (h2ρ1 : 2 * ρ ≤ 1) :
    scaledPressureD π (0, 0) r ≤
      64 * (r / ρ) * scaledPressureD π (0, 0) ρ +
        pressureDecayConst * (ρ / r) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) *
          (scaledEnergyA u (0, 0) (2 * ρ) +
            scaledDirichletE u (0, 0) (2 * ρ)) ^ (3 / 4 : ℝ) := by
  have hρ : 0 < ρ := by linarith
  have h2ρ : 0 < 2 * ρ := by positivity
  have hrlt : r < ρ := by linarith
  have hB_nn : 0 ≤ B := (hasLocalL4GagliardoBoundOn_iff.mp hB).1
  obtain ⟨_, _, _, _, hπ_int, _, _, _, _, H, _, hslice, _, hH_int, _, _⟩ :=
    isSuitableWeakSolutionOn_iff.mp hsw
  have hsubQ_ρ : unitParabolicCyl ρ ⊆ Set.univ ×ˢ Ioo (-1 : ℝ) 0 := by
    intro z hz
    rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub] at hz
    exact ⟨trivial, by nlinarith [hz.2.1], hz.2.2⟩
  have hsubQ_2ρ : unitParabolicCyl (2 * ρ) ⊆ Set.univ ×ˢ Ioo (-1 : ℝ) 0 := by
    intro z hz
    rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub] at hz
    exact ⟨trivial, by nlinarith [hz.2.1], hz.2.2⟩
  have hsubQ_r : unitParabolicCyl r ⊆ unitParabolicCyl ρ := by
    intro z hz
    rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub] at hz ⊢
    exact ⟨ball_subset_ball hrlt.le hz.1, by nlinarith [hz.2.1], hz.2.2⟩
  have hsubI_rρ : Ioo (-(r ^ 2)) 0 ⊆ Ioo (-(ρ ^ 2)) 0 :=
    Ioo_subset_Ioo (neg_le_neg (pow_le_pow_left₀ hr.le hrlt.le 2)) le_rfl
  have hsubI_ρ2ρ : Ioo (-(ρ ^ 2)) 0 ⊆ Ioo (-((2 * ρ) ^ 2)) 0 :=
    Ioo_subset_Ioo (by nlinarith) le_rfl
  have hsubI_2ρ1 : Ioo (-((2 * ρ) ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (by nlinarith) le_rfl
  have hsubI_r1 : Ioo (-(r ^ 2)) 0 ⊆ Ioo (-1 : ℝ) 0 :=
    hsubI_rρ.trans (hsubI_ρ2ρ.trans hsubI_2ρ1)
  have hprod_cyl : ∀ s : ℝ,
      (volume : Measure Spacetime3).restrict (unitParabolicCyl s) =
        (volume.restrict (ball (0 : Vec3) s)).prod (volume.restrict (Ioo (-(s ^ 2)) 0)) := by
    intro s
    rw [unitParabolicCyl_def, parabolicCyl_def, zero_sub, Measure.volume_eq_prod,
      ← Measure.prod_restrict]
  have hπ_prod_ρ : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) ρ)).prod (volume.restrict (Ioo (-(ρ ^ 2)) 0))) := by
    have := hπ_int.mono_set hsubQ_ρ
    rwa [IntegrableOn, hprod_cyl ρ] at this
  have hπ_prod_r : Integrable (fun z ↦ |π z| ^ (3 / 2 : ℝ))
      ((volume.restrict (ball (0 : Vec3) r)).prod (volume.restrict (Ioo (-(r ^ 2)) 0))) := by
    have := (hπ_int.mono_set hsubQ_ρ).mono_set hsubQ_r
    rwa [IntegrableOn, hprod_cyl r] at this
  have hπ_slice_ρ : ∀ᵐ t ∂volume.restrict (Ioo (-(r ^ 2)) 0),
      IntegrableOn (fun x ↦ |π (x, t)| ^ (3 / 2 : ℝ)) (ball (0 : Vec3) ρ) volume :=
    ae_restrict_of_ae_restrict_of_subset hsubI_rρ
      (((integrable_prod_iff' hπ_prod_ρ.aestronglyMeasurable).mp hπ_prod_ρ).1)
  have hH_int2 : IntegrableOn (fun z ↦ velGradNormSq (H z)) (unitParabolicCyl (2 * ρ)) volume :=
    hH_int.mono_set hsubQ_2ρ
  have hw2 : ∀ᵐ t ∂volume.restrict (Ioo (-((2 * ρ) ^ 2)) 0),
      HasWeakVelGradOn (euclidBall 0 (2 * ρ)) (fun x ↦ u (x, t)) (fun x ↦ H (x, t)) :=
    (ae_restrict_of_ae_restrict_of_subset hsubI_2ρ1 hslice).mono
      fun _ ht ↦ ht.2.2.mono (subset_univ _)
  have hae4 := ae_restrict_of_ae_restrict_of_subset (hsubI_rρ.trans hsubI_ρ2ρ)
    (ae_setIntegral_ball_norm_pow_four_le_gagliardoSliceBound hρ h2ρ1 hB
      (hasSliceL2BoundOn_origin_of_suitable hsw h2ρ h2ρ1) hH_int2 hw2)
  have hpois_ae := ae_restrict_of_ae_restrict_of_subset hsubI_r1
    (PaperLib.IncompressibleNavierStokes.ae_slice_pressure_poisson_ball hsw hρ
      (subset_univ (ball (0 : Vec3) ρ)))
  have hslice_r := ae_restrict_of_ae_restrict_of_subset hsubI_r1 hslice
  have : IsFiniteMeasure (volume.restrict (Ioo (-(r ^ 2)) 0)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have hg_int_r : IntegrableOn (gagliardoSliceBound u H B ρ) (Ioo (-(r ^ 2)) 0) volume :=
    (integrableOn_gagliardoSliceBound u B hH_int2).mono_set (hsubI_rρ.trans hsubI_ρ2ρ)
  obtain ⟨hg34_int, hg34_le⟩ := integral_rpow_three_fourths_le
    (gagliardoSliceBound_nonneg u H B hρ) hg_int_r
  have hslice_ineq : ∀ᵐ t ∂volume.restrict (Ioo (-(r ^ 2)) 0),
      (∫ x in ball (0 : Vec3) r, |π (x, t)| ^ (3 / 2 : ℝ)) ≤
        64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |π (x, t)| ^ (3 / 2 : ℝ)) +
          1836 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) *
            (gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ) := by
    filter_upwards [hslice_r, hπ_slice_ρ, hae4, hpois_ae] with t hst hπt h4t hpt
    have hu_m_ρ : AEStronglyMeasurable (fun x ↦ u (x, t))
        (volume.restrict (ball (0 : Vec3) ρ)) :=
      hst.1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono (s := ball (0 : Vec3) ρ) (s' := Set.univ) (subset_univ _) le_rfl)
    have hdec := slice_pressure_rpow_three_halves_decay hr hrρ hu_m_ρ h4t.1 hpt.1 hπt hpt.2
    refine hdec.trans ?_
    have hpow4 : (∫ x in ball (0 : Vec3) ρ, ‖u (x, t)‖ ^ 4) ^ (3 / 4 : ℝ) ≤
        (gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
        h4t.2 (by norm_num)
    gcongr
  have hπ_t_ρ_r : Integrable (fun t ↦ ∫ x in ball (0 : Vec3) ρ, |π (x, t)| ^ (3 / 2 : ℝ))
      (volume.restrict (Ioo (-(r ^ 2)) 0)) :=
    IntegrableOn.mono_set hπ_prod_ρ.integral_prod_right hsubI_rρ
  have hrhs_int : Integrable (fun t ↦
      64 * (r / ρ) ^ 3 * (∫ x in ball (0 : Vec3) ρ, |π (x, t)| ^ (3 / 2 : ℝ)) +
        1836 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) *
          (gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ))
      (volume.restrict (Ioo (-(r ^ 2)) 0)) :=
    (hπ_t_ρ_r.const_mul _).add (hg34_int.const_mul _)
  have hint_t := integral_mono_ae hπ_prod_r.integral_prod_right hrhs_int hslice_ineq
  rw [integral_add (hπ_t_ρ_r.const_mul _) (hg34_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_t
  have hQr_eq : (∫ z in unitParabolicCyl r, |π z| ^ (3 / 2 : ℝ)) =
      ∫ t in Ioo (-(r ^ 2)) 0, ∫ x in ball (0 : Vec3) r, |π (x, t)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl r, integral_prod_symm _ hπ_prod_r]
  have hQρ_eq : (∫ z in unitParabolicCyl ρ, |π z| ^ (3 / 2 : ℝ)) =
      ∫ t in Ioo (-(ρ ^ 2)) 0, ∫ x in ball (0 : Vec3) ρ, |π (x, t)| ^ (3 / 2 : ℝ) := by
    rw [hprod_cyl ρ, integral_prod_symm _ hπ_prod_ρ]
  have hπ_mono :
      (∫ t in Ioo (-(r ^ 2)) 0, ∫ x in ball (0 : Vec3) ρ, |π (x, t)| ^ (3 / 2 : ℝ)) ≤
        ∫ z in unitParabolicCyl ρ, |π z| ^ (3 / 2 : ℝ) := by
    rw [hQρ_eq]
    exact setIntegral_mono_set hπ_prod_ρ.integral_prod_right
      (Eventually.of_forall fun _ ↦ setIntegral_nonneg measurableSet_ball
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsubI_rρ.eventuallySubset
  have hvol_Ir : volume.real (Ioo (-(r ^ 2)) 0) = r ^ 2 := by
    rw [Measure.real, Real.volume_Ioo, sub_neg_eq_add, zero_add,
      ENNReal.toReal_ofReal (sq_nonneg r)]
  have hg_set := setIntegral_gagliardoSliceBound_le B hρ hr hrlt.le hH_int2 hw2
  set AE : ℝ := scaledEnergyA u (0, 0) (2 * ρ) + scaledDirichletE u (0, 0) (2 * ρ)
  have hAE_nn : 0 ≤ AE :=
    add_nonneg (scaledEnergyA_nonneg u (0, 0) h2ρ.le) (scaledDirichletE_nonneg u (0, 0) h2ρ.le)
  have hg34_bound :
      (∫ t in Ioo (-(r ^ 2)) 0, (gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ)) ≤
        (4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) * ρ ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ) *
          AE ^ (3 / 4 : ℝ) := by
    rw [Measure.real_def, Measure.restrict_apply_univ, ← Measure.real_def, hvol_Ir] at hg34_le
    have hr2_pow : (r ^ 2) ^ (1 / 4 : ℝ) = r ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      norm_num
    rw [hr2_pow] at hg34_le
    have hpow_g := Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ gagliardoSliceBound_nonneg u H B hρ _)
      hg_set (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hrhs_expand :
        (4 * B ^ 2 * ρ * AE) ^ (3 / 4 : ℝ) =
          (4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) * ρ ^ (3 / 4 : ℝ) *
            AE ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by positivity) hAE_nn,
        Real.mul_rpow (by positivity) hρ.le,
        Real.mul_rpow (by norm_num) (sq_nonneg B),
        ← Real.rpow_natCast B 2, ← Real.rpow_mul hB_nn]
      norm_num
    rw [hrhs_expand] at hpow_g
    calc ∫ t in Ioo (-(r ^ 2)) 0, (gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ)
        ≤ (∫ t in Ioo (-(r ^ 2)) 0, gagliardoSliceBound u H B ρ t) ^ (3 / 4 : ℝ) *
            r ^ (1 / 2 : ℝ) := hg34_le
      _ ≤ ((4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) * ρ ^ (3 / 4 : ℝ) *
              AE ^ (3 / 4 : ℝ)) * r ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_g (Real.rpow_nonneg hr.le _)
      _ = (4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) * ρ ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ) *
            AE ^ (3 / 4 : ℝ) := by ring
  rw [scaledPressureD_apply, scaledPressureD_apply, ← unitParabolicCyl_def,
    ← unitParabolicCyl_def, hQr_eq]
  have hcomb :
      (∫ t in Ioo (-(r ^ 2)) 0, ∫ x in ball (0 : Vec3) r, |π (x, t)| ^ (3 / 2 : ℝ)) ≤
        64 * (r / ρ) ^ 3 * (∫ z in unitParabolicCyl ρ, |π z| ^ (3 / 2 : ℝ)) +
          1836 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) *
            ((4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) * ρ ^ (3 / 4 : ℝ) *
              r ^ (1 / 2 : ℝ) * AE ^ (3 / 4 : ℝ)) := by
    refine hint_t.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left hπ_mono (by positivity)
    · exact mul_le_mul_of_nonneg_left hg34_bound (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr (sq_nonneg r))
  refine hmul.trans_eq ?_
  rw [mul_add, pressureDecayConst_eq]
  congr 1
  · field_simp [hr.ne', hρ.ne']
  · have hr_pow :
        (r ^ 2)⁻¹ * r ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ) = (r ^ (3 / 4 : ℝ))⁻¹ := by
      have h1 : (r ^ 2)⁻¹ = r ^ (-2 : ℝ) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_neg hr.le]
        norm_num
      rw [h1, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_neg hr.le]
      norm_num
    rw [Real.div_rpow hρ.le hr.le, div_eq_mul_inv]
    calc (r ^ 2)⁻¹ *
            (1836 * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) * r ^ (3 / 4 : ℝ) *
              ((4 : ℝ) ^ (3 / 4 : ℝ) * B ^ (3 / 2 : ℝ) * ρ ^ (3 / 4 : ℝ) *
                r ^ (1 / 2 : ℝ) * AE ^ (3 / 4 : ℝ)))
        = 1836 * (4 : ℝ) ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) *
            (ρ ^ (3 / 4 : ℝ) * ((r ^ 2)⁻¹ * r ^ (3 / 4 : ℝ) * r ^ (1 / 2 : ℝ))) *
            B ^ (3 / 2 : ℝ) * AE ^ (3 / 4 : ℝ) := by ring
      _ = 1836 * (4 : ℝ) ^ (3 / 4 : ℝ) * volume.real (ball (0 : Vec3) 1) ^ (1 / 4 : ℝ) *
            (ρ ^ (3 / 4 : ℝ) * (r ^ (3 / 4 : ℝ))⁻¹) * B ^ (3 / 2 : ℝ) *
            AE ^ (3 / 4 : ℝ) := by rw [hr_pow]

end IncompressibleNavierStokes
end
