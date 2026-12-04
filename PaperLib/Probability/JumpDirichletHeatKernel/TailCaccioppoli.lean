module

public import PaperLib.Probability.JumpDirichletHeatKernel.CaccioppoliTools

/-!
# Backward Integrated Tail Bound and Logarithmic Caccioppoli Inequality

Proves the backward $q = 1/2$ integrated UJS tail estimate controlling
$\int_{t_0}^{t_2} \mathrm{Tail}(x_0, R_{\mathrm{mid}}, R; u_h(t) + \varepsilon)\,dt$ and the
weighted logarithmic Caccioppoli inequality for $-\log(u_h(t, x) + \varepsilon)$.

## Main declarations

* `ProbabilityTheory.caccioppoli_tail_l1_bound`: backward $q = 1/2$ integrated tail bound.
* `ProbabilityTheory.caccioppoli_log_weighted`: weighted logarithmic Caccioppoli inequality and
  time-derivative identity for $-\log(u_h + \varepsilon)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma pointwise_tail_l1_space_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {C_cut : ℝ}
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψp κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψp κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R_mid R : ℝ}
    (hRmid : 0 < R_mid) (hRmidR : R_mid < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t ε M_glob : ℝ} (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht_pos : 0 < t)
    (hε : 0 < ε)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    (hu_le : ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob) :
    let R_cut : ℝ := (R_mid + R) / 2
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ R_mid R_cut
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      steklovHeatKernel pD D s₀ x_star h t x + ε
    (∫ x in Metric.ball x₀ R_cut,
        η x ^ 2 * (-(Real.sqrt (w x))⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x) +
      (∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
        (w q.2 / Real.sqrt (w q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) ≤
      (16 * C_cut / stableLikeScale β α ((R - R_mid) / 2)) *
        ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w x) := by
  intro R_cut η w
  have hadm := hsys.admissible
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hRm_Rc : R_mid < R_cut := by dsimp only [R_cut]; linarith
  have hRc_R : R_cut < R := by dsimp only [R_cut]; linarith
  have hstep_pos : 0 < (R - R_mid) / 2 := by linarith
  have hRc_sub : R_cut - R_mid = (R - R_mid) / 2 := by dsimp only [R_cut]; ring
  have hη_lip := lipschitzWith_radialCutoff x₀ hRm_Rc
  have hη_bd := radialCutoff_bounds x₀ R_mid R_cut
  have hη_zero : ∀ x, x ∉ Metric.ball x₀ R_cut → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hRm_Rc hx
  have hη_one : ∀ x ∈ Metric.ball x₀ R_mid, η x = 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact radialCutoff_eq_one hRm_Rc hx.le
  have hη2_lip := lipschitzWith_radialCutoff_sq x₀ hRm_Rc
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦
    ⟨sq_nonneg _, by nlinarith [(hη_bd x).1, (hη_bd x).2]⟩
  have hη2_zero : ∀ x, x ∉ Metric.ball x₀ R_cut → η x ^ 2 = 0 := fun x hx ↦ by
    rw [hη_zero x hx, zero_pow two_ne_zero]
  let E_tail : ℝ := ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
    (w q.2 / Real.sqrt (w q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)
  have hw_ge : ∀ x, ε ≤ w x := fun x ↦ by
    dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star x]
  have hw_pos : ∀ x, 0 < w x := fun x ↦ lt_of_lt_of_le hε (hw_ge x)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x ^ 2 * (-(Real.sqrt (w x))⁻¹)
  have hf_lip : ∀ a ∈ Icc 0 M_glob, ∀ b ∈ Icc 0 M_glob,
      |-(Real.sqrt (a + ε))⁻¹ - -(Real.sqrt (b + ε))⁻¹| ≤
        (ε * Real.sqrt ε)⁻¹ * |a - b| := fun a ha b hb ↦ by
    have hae : 0 < a + ε := by linarith [ha.1]
    have hbe : 0 < b + ε := by linarith [hb.1]
    have hsa : Real.sqrt ε ≤ Real.sqrt (a + ε) := Real.sqrt_le_sqrt (by linarith [ha.1])
    have hsb : Real.sqrt ε ≤ Real.sqrt (b + ε) := Real.sqrt_le_sqrt (by linarith [hb.1])
    have hsa_p : 0 < Real.sqrt (a + ε) := Real.sqrt_pos.mpr hae
    have hsb_p : 0 < Real.sqrt (b + ε) := Real.sqrt_pos.mpr hbe
    have hdiff_eq : -(Real.sqrt (a + ε))⁻¹ - -(Real.sqrt (b + ε))⁻¹ =
        (a - b) / (Real.sqrt (a + ε) * Real.sqrt (b + ε) *
          (Real.sqrt (a + ε) + Real.sqrt (b + ε))) := by
      have hsq : Real.sqrt (a + ε) ^ 2 - Real.sqrt (b + ε) ^ 2 = a - b := by
        rw [Real.sq_sqrt hae.le, Real.sq_sqrt hbe.le]; ring
      field_simp [hsa_p.ne', hsb_p.ne', (add_pos hsa_p hsb_p).ne']
      nlinarith [hsq]
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos (mul_pos hsa_p hsb_p) (add_pos hsa_p hsb_p)),
      div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [inv_le_inv₀ (mul_pos (mul_pos hsa_p hsb_p) (add_pos hsa_p hsb_p))
      (mul_pos hε (Real.sqrt_pos.mpr hε))]
    have hprod : ε ≤ Real.sqrt (a + ε) * Real.sqrt (b + ε) := by
      calc ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt hε.le).symm
        _ ≤ Real.sqrt (a + ε) * Real.sqrt (b + ε) :=
          mul_le_mul hsa hsb (Real.sqrt_nonneg _) hsa_p.le
    have hsum : Real.sqrt ε ≤ Real.sqrt (a + ε) + Real.sqrt (b + ε) := by
      linarith [Real.sqrt_nonneg (b + ε)]
    exact mul_le_mul hprod hsum (Real.sqrt_nonneg _) (mul_nonneg hsa_p.le hsb_p.le)
  have hregφ := cutoff_comp_regularity hsys hD (hRmid.trans hRm_Rc) hRc_R hball
    hs₀ hh ht_pos (Lf := (ε * Real.sqrt ε)⁻¹) (Mf := (Real.sqrt ε)⁻¹)
    (by positivity) (by positivity) hx_star (hu_le)
    hη2_lip hη2_bd hη2_zero (f := fun a ↦ -(Real.sqrt (a + ε))⁻¹) hf_lip
    (fun a ha ↦ by
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith [ha.1])))
  obtain ⟨hpair_int, hweak⟩ := steklovHeatKernel_weak_caloric_eq hsys hD
    (by linarith : 0 < (R_cut + R) / 2) (by linarith : (R_cut + R) / 2 < R) hball
    hs₀ hh ht_pos hx_star hregφ.1 hregφ.2.1 hregφ.2.2
  have htime_eq : ∫ x in D, steklovTimeDeriv pD D s₀ x_star h t x * φ x =
      ∫ x in Metric.ball x₀ R_cut,
        η x ^ 2 * (-(Real.sqrt (w x))⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
      ((Metric.ball_subset_ball hRc_R.le).trans hball) fun x hx ↦ by
        dsimp only [φ]; rw [hη2_zero x hx.2, zero_mul, mul_zero]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [φ, w]; ring
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (steklovHeatKernel pD D s₀ x_star h t q.1 - steklovHeatKernel pD D s₀ x_star h t q.2) *
      (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
  have hF_split : ∫ q, F q ∂(volume.prod volume) =
      (∫ q in Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut, F q ∂(volume.prod volume)) +
      2 * ∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
        F q ∂(volume.prod volume) :=
    integral_ball_split_symm Metric.isOpen_ball.measurableSet hpair_int
      (fun x y ↦ by dsimp only [F]; rw [hJ_symm y x]; ring)
      (fun x hx y hy ↦ by
        dsimp only [F, φ]; rw [hη2_zero x hx, hη2_zero y hy, zero_mul, zero_mul, sub_self,
          mul_zero, zero_mul])
  have hsqw_m : Measurable (fun x ↦ Real.sqrt (w x)) :=
    Real.continuous_sqrt.measurable.comp
      ((measurable_steklovHeatKernel hpD hh x_star).add measurable_const)
  obtain ⟨hcut_int, hcut_le⟩ := integral_ball_cutoff_sq_bound hadm hcut_e hη_lip hη_bd
    (x₀ := x₀) (ρ := R_cut) hstep_pos (f := fun x ↦ Real.sqrt (w x))
    (Mf := Real.sqrt (M_glob + ε)) hsqw_m (fun x _ ↦ Real.sqrt_nonneg _)
    (fun x _ ↦ Real.sqrt_le_sqrt (by dsimp only [w]; linarith [hu_le x]))
  have hdiag_lb : -8 * (∫ q in Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut,
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) ≤
      (1 / 2 : ℝ) * ∫ q in Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut, F q
        ∂(volume.prod volume) := by
    have h1_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut) (volume.prod volume) :=
      hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
    obtain ⟨h2_int, h2_eq⟩ := integral_ball_cutoff_sq_swap hadm
      (f := fun x ↦ Real.sqrt (w x)) (η := η) h1_int
    have hB2_meas : MeasurableSet (Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut) :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    have hneg_sum : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (-8 : ℝ) * (Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2 +
          Real.sqrt (w q.2) * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut) (volume.prod volume) :=
      (h1_int.add h2_int).const_mul (-8 : ℝ)
    have hmono := setIntegral_mono_on hneg_sum hpair_int.integrableOn hB2_meas
      fun q _ ↦ by
        have hp := tail_half_pair_lower (u := η q.1) (v := η q.2) (hw_pos q.1) (hw_pos q.2)
        have hF_eq : F q = (w q.1 - w q.2) *
            (η q.2 ^ 2 / Real.sqrt (w q.2) - η q.1 ^ 2 / Real.sqrt (w q.1)) *
            stableLikeJumpKernel β α ψp κ q.1 q.2 := by
          dsimp only [F, φ, w]; simp_rw [div_eq_mul_inv]; ring
        change _ ≤ F q
        rw [hF_eq]
        exact (mul_le_mul_of_nonneg_right hp (hJ_nn q.1 q.2)).trans_eq' (by ring)
    rw [integral_const_mul, integral_add h1_int h2_int, h2_eq] at hmono
    linarith
  have hext_lb : E_tail -
      8 * (∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) ≤
      ∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ, F q ∂(volume.prod volume) := by
    have hneg_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ) (volume.prod volume) :=
      hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
    have hpos_eq : ∀ q ∈ Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
        F q + Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2 =
        (η q.1 ^ 2 * w q.2 / Real.sqrt (w q.1)) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 := by
      intro q hq
      have hηy : η q.2 = 0 := hη_zero q.2 hq.2
      have hsq : w q.1 * (Real.sqrt (w q.1))⁻¹ = Real.sqrt (w q.1) := by
        have hs := Real.mul_self_sqrt (hw_pos q.1).le
        have hne := (Real.sqrt_pos.mpr (hw_pos q.1)).ne'
        field_simp [hne]; linarith
      dsimp only [F, φ, w]
      rw [hηy, zero_pow two_ne_zero, zero_mul, sub_zero, sub_zero]
      have hrew : (steklovHeatKernel pD D s₀ x_star h t q.1 -
            steklovHeatKernel pD D s₀ x_star h t q.2) *
          (η q.1 ^ 2 * -(Real.sqrt (steklovHeatKernel pD D s₀ x_star h t q.1 + ε))⁻¹) =
          (η q.1 ^ 2 * (steklovHeatKernel pD D s₀ x_star h t q.2 + ε) /
            Real.sqrt (steklovHeatKernel pD D s₀ x_star h t q.1 + ε)) -
          η q.1 ^ 2 * ((steklovHeatKernel pD D s₀ x_star h t q.1 + ε) *
            (Real.sqrt (steklovHeatKernel pD D s₀ x_star h t q.1 + ε))⁻¹) := by
        simp_rw [div_eq_mul_inv]; ring
      rw [hrew, show (steklovHeatKernel pD D s₀ x_star h t q.1 + ε) *
          (Real.sqrt (steklovHeatKernel pD D s₀ x_star h t q.1 + ε))⁻¹ =
          Real.sqrt (steklovHeatKernel pD D s₀ x_star h t q.1 + ε) from hsq]
      ring
    have hpos_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (η q.1 ^ 2 * w q.2 / Real.sqrt (w q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ) (volume.prod volume) :=
      (hpair_int.integrableOn.add hneg_int).congr_fun hpos_eq
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
    have hsub_prod : Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ ⊆
        Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ :=
      Set.prod_mono (Metric.ball_subset_ball hRm_Rc.le) fun y hy hm ↦
        hy (Metric.ball_subset_ball hRc_R.le hm)
    have hE_le : E_tail ≤ ∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
        (η q.1 ^ 2 * w q.2 / Real.sqrt (w q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) := by
      calc E_tail
          = ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
              (η q.1 ^ 2 * w q.2 / Real.sqrt (w q.1)) *
                stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) :=
            setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
              Metric.isOpen_ball.measurableSet.compl) fun q hq ↦ by
              rw [hη_one q.1 hq.1, one_pow, one_mul]
        _ ≤ ∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
              (η q.1 ^ 2 * w q.2 / Real.sqrt (w q.1)) *
                stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) :=
            setIntegral_mono_set hpos_int
              (ae_of_all _ fun q ↦ mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _)
                (hw_pos q.2).le) (Real.sqrt_nonneg _)) (hJ_nn q.1 q.2))
              hsub_prod.eventuallySubset
    have hsum_eq : (∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ, F q
          ∂(volume.prod volume)) +
        (∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
          Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) =
        ∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
          (η q.1 ^ 2 * w q.2 / Real.sqrt (w q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [← integral_add hpair_int.integrableOn hneg_int]
      exact setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl) hpos_eq
    have hneg_nn : 0 ≤ ∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl) fun q _ ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (hJ_nn q.1 q.2)
    linarith
  have hunion_cut : (∫ q in Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut,
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) +
      (∫ q in Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ,
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) =
      ∫ q in Metric.ball x₀ R_cut ×ˢ Set.univ,
        Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) := by
    have hdisj : Disjoint (Metric.ball x₀ R_cut ×ˢ Metric.ball x₀ R_cut)
        (Metric.ball x₀ R_cut ×ˢ (Metric.ball x₀ R_cut)ᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← setIntegral_union hdisj
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
      (hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _)))
      (hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))),
      ← Set.prod_union, Set.union_compl_self]
  have hLr : ((R_cut - R_mid)⁻¹ * ((R - R_mid) / 2)) ^ 2 = 1 := by
    rw [hRc_sub, inv_mul_cancel₀ hstep_pos.ne', one_pow]
  have hK_eq : C_cut * (1 + ((R_cut - R_mid)⁻¹ * ((R - R_mid) / 2)) ^ 2) /
      stableLikeScale β α ((R - R_mid) / 2) =
      2 * C_cut / stableLikeScale β α ((R - R_mid) / 2) := by
    rw [hLr]; ring
  change ∫ q in Metric.ball x₀ R_cut ×ˢ Set.univ,
      Real.sqrt (w q.1) * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
      ∂(volume.prod volume) ≤
      C_cut * (1 + ((R_cut - R_mid)⁻¹ * ((R - R_mid) / 2)) ^ 2) /
      stableLikeScale β α ((R - R_mid) / 2) *
      ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w x) at hcut_le
  rw [hK_eq] at hcut_le
  have hweak' : (∫ x in Metric.ball x₀ R_cut,
        η x ^ 2 * (-(Real.sqrt (w x))⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x) +
      (1 / 2 : ℝ) * ∫ q, F q ∂(volume.prod volume) = 0 := by
    rwa [htime_eq] at hweak
  have h16c : 16 * C_cut / stableLikeScale β α ((R - R_mid) / 2) =
      8 * (2 * C_cut / stableLikeScale β α ((R - R_mid) / 2)) := by ring
  rw [h16c]
  linarith [hweak', hF_split, hdiag_lb, hext_lb, hunion_cut, hcut_le]

/-- **Backward $q = 1/2$ integrated tail bound**: controls $\int_{t_0}^{t_2}
\mathrm{Tail}(x_0, R_{\mathrm{mid}}, R; u_h(t) + \varepsilon)\,dt$ in terms of $\sqrt{M}$ and
the spacetime $L^{1/2}$ average of $u_h + \varepsilon$ on $[t_0, t_2'] \times B(x_0, R)$. -/
theorem caccioppoli_tail_l1_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) :
    ∃ C_T > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
        {x₀ : EuclideanSpace ℝ (Fin d)} {R_mid R : ℝ}
        (_hRmid : 0 < R_mid) (_hRmidR : R_mid < R) (_hball : Metric.ball x₀ R ⊆ D)
        {s₀ h t₀ t₂ t₂' ε M : ℝ}
        (_hs₀ : 0 ≤ s₀) (_hh : 0 < h) (_ht₀ : 0 < t₀) (_ht₀₂ : t₀ ≤ t₂) (_ht₂₂' : t₂ < t₂')
        (_hε : 0 < ε) (_hM : 0 < M)
        {x_star : EuclideanSpace ℝ (Fin d)} (_hx_star : x_star ∈ D)
        (_hw_le : ∀ t ∈ Icc t₀ t₂, ∀ x ∈ Metric.ball x₀ R_mid,
          steklovHeatKernel pD D s₀ x_star h t x + ε ≤ M),
        ∫ t in Icc t₀ t₂, ujsTail β α ψp κ x₀ R_mid R
            (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε) ≤
          C_T * Real.sqrt M * (R / R_mid) ^ d *
            ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((R - R_mid) / 2))⁻¹) *
            ∫ t in Icc t₀ t₂', (volume.real (Metric.ball x₀ R))⁻¹ *
              ∫ x in Metric.ball x₀ R,
                Real.sqrt (steklovHeatKernel pD D s₀ x_star h t x + ε) := by
  have hadm := hsys.admissible
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  refine ⟨max 2 (16 * C_cut), lt_of_lt_of_le zero_lt_two (le_max_left _ _),
    fun {D} hD {x₀} {R_mid R} hRmid hRmidR hball {s₀ h t₀ t₂ t₂' ε M}
      hs₀ hh ht₀ ht₀₂ ht₂₂' hε hM {x_star} hx_star hw_le ↦ ?_⟩
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  let R_cut : ℝ := (R_mid + R) / 2
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ R_mid R_cut
  have hR_pos : 0 < R := hRmid.trans hRmidR
  have hRm_Rc : R_mid < R_cut := by dsimp only [R_cut]; linarith
  have hRc_R : R_cut < R := by dsimp only [R_cut]; linarith
  have hstep_pos : 0 < (R - R_mid) / 2 := by linarith
  have hRc_sub : R_cut - R_mid = (R - R_mid) / 2 := by dsimp only [R_cut]; ring
  have hη_lip := lipschitzWith_radialCutoff x₀ hRm_Rc
  have hη_bd := radialCutoff_bounds x₀ R_mid R_cut
  have hη_zero : ∀ x, x ∉ Metric.ball x₀ R_cut → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hRm_Rc hx
  have hη_one : ∀ x ∈ Metric.ball x₀ R_mid, η x = 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hx
    exact radialCutoff_eq_one hRm_Rc hx.le
  have hη2_lip := lipschitzWith_radialCutoff_sq x₀ hRm_Rc
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦
    ⟨sq_nonneg _, by nlinarith [(hη_bd x).1, (hη_bd x).2]⟩
  have hη2_zero : ∀ x, x ∉ Metric.ball x₀ R_cut → η x ^ 2 = 0 := fun x hx ↦ by
    rw [hη_zero x hx, zero_pow two_ne_zero]
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M_glob : ℝ := C_diag * (min (s₀ + t₀) 1) ^ (-(d : ℝ) / α)
  have hM_glob_pos : 0 < M_glob :=
    mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have hu_le_glob : ∀ t ∈ Icc t₀ t₂', ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob :=
    fun t ht x ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
      refine (steklovHeatKernel_le_global hsys hD hC_diag (fun hu y z ↦ (hglob hu y z).2 hD)
        hs₀ hh ht_pos x_star x).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith [ht.1]))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hadm.alpha_pos.le))
        hC_diag.le
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let E_tail : ℝ → ℝ := fun t ↦
    ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
      (w t q.2 / Real.sqrt (w t q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2
      ∂(volume.prod volume)
  have hpt_tail : ∀ t ∈ Icc t₀ t₂',
      (∫ x in Metric.ball x₀ R_cut,
          η x ^ 2 * (-(Real.sqrt (w t x))⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x) +
        E_tail t ≤
        (16 * C_cut / stableLikeScale β α ((R - R_mid) / 2)) *
          ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w t x) := fun t ht ↦
    pointwise_tail_l1_space_bound hsys hcut_e hD hRmid hRmidR hball hs₀ hh
      (lt_of_lt_of_le ht₀ ht.1) hε hx_star (hu_le_glob t ht)
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc t₀ t₂' ×ˢ Metric.closedBall x₀ R_cut
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall x₀ R_cut)
  have hK_sub : K_box ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ht₀ hq.1.1, hball (Metric.closedBall_subset_ball hRc_R hq.2)⟩
  have hw_cont_K : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2) K_box :=
    ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add continuousOn_const
  have hw_pos_K : ∀ q ∈ K_box, 0 < w q.1 q.2 := fun q hq ↦ by
    dsimp only [w]
    linarith [steklovHeatKernel_nonneg hpD hs₀ hh (lt_of_lt_of_le ht₀ hq.1.1) x_star q.2]
  have hL_int : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ R_cut,
      η x ^ 2 * (-(Real.sqrt (w t x))⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x)
      (Icc t₀ t₂') volume := by
    have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.2 ^ 2 * (-(Real.sqrt (w q.1 q.2))⁻¹) * steklovTimeDeriv pD D s₀ x_star h q.1 q.2)
        K_box :=
      ((((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul
        ((Real.continuous_sqrt.comp_continuousOn hw_cont_K).inv₀
          (fun q hq ↦ (Real.sqrt_pos.mpr (hw_pos_K q hq)).ne')).neg).mul
        ((continuousOn_steklovTimeDeriv hsys hD hs₀ hh hx_star).mono hK_sub))
    have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.2 ^ 2 * (-(Real.sqrt (w q.1 q.2))⁻¹) * steklovTimeDeriv pD D s₀ x_star h q.1 q.2)
        ((volume.restrict (Icc t₀ t₂')).prod (volume.restrict (Metric.ball x₀ R_cut))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact hK_comp).mono_set
        (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
    exact hint_p.integral_prod_left
  have hR_sq_int : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w t x))
      (Icc t₀ t₂') volume := by
    have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (w q.1 q.2))
        ((volume.restrict (Icc t₀ t₂')).prod (volume.restrict (Metric.ball x₀ R_cut))) := by
      rw [Measure.prod_restrict]
      exact ((Real.continuous_sqrt.comp_continuousOn hw_cont_K).integrableOn_compact
        hK_comp).mono_set (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
    exact hint_p.integral_prod_left
  have hsep_const : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((Metric.ball x₀ R_mid).indicator (fun _ ↦ (Real.sqrt ε)⁻¹) q.1) *
      ((Metric.ball x₀ R)ᶜ.indicator (fun _ ↦ M_glob + ε) q.2) *
      stableLikeJumpKernel β α ψp κ q.1 q.2) (volume.prod volume) :=
    integrable_separated_mul_jumpKernel hadm hRmidR
      (by positivity : 0 ≤ (Real.sqrt ε)⁻¹) (by linarith : 0 ≤ M_glob + ε)
      (measurable_const.indicator Metric.isOpen_ball.measurableSet)
      (measurable_const.indicator Metric.isOpen_ball.measurableSet.compl)
      (fun x ↦ by
        by_cases hx : x ∈ Metric.ball x₀ R_mid
        · rw [Set.indicator_of_mem hx, abs_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hx, abs_zero]; positivity)
      (fun y ↦ by
        by_cases hy : y ∈ (Metric.ball x₀ R)ᶜ
        · rw [Set.indicator_of_mem hy, abs_of_nonneg (by linarith)]
        · rw [Set.indicator_of_notMem hy, abs_zero]; linarith)
      (fun x hx ↦ Set.indicator_of_notMem hx _)
      (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
  have hdom_q : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ((M_glob + ε) / Real.sqrt ε) * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ) (volume.prod volume) :=
    hsep_const.integrableOn.congr_fun (fun q hq ↦ by
      dsimp only
      rw [Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2]; ring)
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
  have hE_int : IntegrableOn E_tail (Icc t₀ t₂') volume := by
    have hw_m := measurable_joint_steklovHeatKernel hsys hD hs₀ hh hx_star
    let f_m : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ := fun p ↦
      (((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          steklovHeatKernel pD D s₀ x_star h q.1 q.2) (p.1, p.2.2) + ε) /
        Real.sqrt (((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          steklovHeatKernel pD D s₀ x_star h q.1 q.2) (p.1, p.2.1) + ε) *
        stableLikeJumpKernel β α ψp κ p.2.1 p.2.2
    have hfm : Measurable f_m :=
      (((hw_m.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).add
        measurable_const).div (Real.continuous_sqrt.measurable.comp
          ((hw_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).add
            measurable_const))).mul (hJ_meas.comp measurable_snd)
    have hsm : StronglyMeasurable (fun t ↦
        ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ, f_m (t, q) ∂(volume.prod volume)) :=
      hfm.stronglyMeasurable.integral_prod_right'
    have heq_E : EqOn E_tail (fun t ↦ ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
        f_m (t, q) ∂(volume.prod volume)) (Icc t₀ t₂') := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
      refine setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl) fun q hq ↦ ?_
      have hxD : q.1 ∈ D := hball (Metric.ball_subset_ball hRmidR.le hq.1)
      have h1_mem : (t, q.1) ∈ Ioi (0 : ℝ) ×ˢ D := ⟨ht_pos, hxD⟩
      dsimp only [f_m, w]
      by_cases hyD : q.2 ∈ D
      · have h2_mem : (t, q.2) ∈ Ioi (0 : ℝ) ×ˢ D := ⟨ht_pos, hyD⟩
        rw [Set.indicator_of_mem h2_mem, Set.indicator_of_mem h1_mem]
      · have h2_not : (t, q.2) ∉ Ioi (0 : ℝ) ×ˢ D := fun hm ↦ hyD hm.2
        rw [Set.indicator_of_notMem h2_not, Set.indicator_of_mem h1_mem,
          steklovHeatKernel_eq_zero_of_notMem hpD hs₀ hh ht_pos hyD]
    obtain ⟨C_tail, _, htail⟩ := exists_jump_tail_integral_bound hadm
    let M_E : ℝ := ((M_glob + ε) / Real.sqrt ε) *
      (C_tail / stableLikeScale β α (R - R_mid)) * volume.real (Metric.ball x₀ R_mid)
    refine (integrableOn_const (C := M_E) measure_Icc_lt_top.ne).mono'
      (hsm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc
        fun _ ht ↦ (heq_E ht).symm)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
    have hE_nn : 0 ≤ E_tail t :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl) fun q _ ↦
        mul_nonneg (div_nonneg (add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2)
          hε.le) (Real.sqrt_nonneg _)) (hJ_nn q.1 q.2)
    rw [Real.norm_of_nonneg hE_nn]
    have hsep_on : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((M_glob + ε) / Real.sqrt ε) * stableLikeJumpKernel β α ψp κ q.1 q.2)
        ((volume.restrict (Metric.ball x₀ R_mid)).prod (volume.restrict (Metric.ball x₀ R)ᶜ)) := by
      rw [Measure.prod_restrict]; exact hdom_q
    have hE_le_sep : E_tail t ≤ ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
        ((M_glob + ε) / Real.sqrt ε) * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) := by
      refine setIntegral_mono_on (hdom_q.mono'
          ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).comp
            measurable_snd |>.div (Real.continuous_sqrt.measurable.comp
              (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).comp
                measurable_fst))).mul hJ_meas).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            have hw1 : ε ≤ w t q.1 := by
              dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.1]
            have hw2_nn : 0 ≤ w t q.2 := by
              dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2]
            rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hw2_nn (Real.sqrt_nonneg _))
              (hJ_nn q.1 q.2))]
            refine mul_le_mul_of_nonneg_right ?_ (hJ_nn q.1 q.2)
            exact div_le_div₀ (by linarith) (by dsimp only [w]; linarith [hu_le_glob t ht q.2])
              (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hw1)))
        hdom_q
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl) fun q _ ↦ by
        have hw1 : ε ≤ w t q.1 := by
          dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.1]
        refine mul_le_mul_of_nonneg_right ?_ (hJ_nn q.1 q.2)
        exact div_le_div₀ (by linarith) (by dsimp only [w]; linarith [hu_le_glob t ht q.2])
          (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hw1)
    refine hE_le_sep.trans ?_
    rw [← Measure.prod_restrict, integral_prod _ hsep_on]
    have hrow : ∀ x ∈ Metric.ball x₀ R_mid,
        ∫ y in (Metric.ball x₀ R)ᶜ,
            ((M_glob + ε) / Real.sqrt ε) * stableLikeJumpKernel β α ψp κ x y ≤
          ((M_glob + ε) / Real.sqrt ε) * (C_tail / stableLikeScale β α (R - R_mid)) :=
      fun x hx ↦ by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨ht_int, ht_le⟩ := htail x (sub_pos.mpr hRmidR)
        have hsub : (Metric.ball x₀ R)ᶜ ⊆ (Metric.ball x (R - R_mid))ᶜ := fun y hy hm ↦ by
          apply hy; rw [Metric.mem_ball] at hx hm ⊢; linarith [dist_triangle y x x₀]
        exact (setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
          hsub.eventuallySubset).trans ht_le
    have hle := setIntegral_mono_on hsep_on.integral_prod_left
      (integrableOn_const measure_ball_lt_top.ne) Metric.isOpen_ball.measurableSet hrow
    rw [setIntegral_const, smul_eq_mul] at hle
    dsimp only [M_E]; linarith
  have hsc_pos := stableLikeScale_pos β α hstep_pos
  have hcomb := backward_ramp_combine ht₀₂ ht₂₂'
    (L := fun t ↦ ∫ x in Metric.ball x₀ R_cut,
      η x ^ 2 * (-(Real.sqrt (w t x))⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x)
    (E := E_tail)
    (R := fun t ↦ (16 * C_cut / stableLikeScale β α ((R - R_mid) / 2)) *
      ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w t x))
    hpt_tail
    (fun t ht ↦ setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod
      Metric.isOpen_ball.measurableSet.compl) fun q _ ↦
      mul_nonneg (div_nonneg (add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh
        (lt_of_lt_of_le ht₀ ht.1) x_star q.2) hε.le) (Real.sqrt_nonneg _)) (hJ_nn q.1 q.2))
    (fun _ _ ↦ mul_nonneg (div_nonneg (by positivity) hsc_pos.le)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ Real.sqrt_nonneg _))
    hL_int hE_int (hR_sq_int.const_mul _)
  have hG_deriv : ∀ y > (0 : ℝ), HasDerivAt (fun s : ℝ ↦ -2 * Real.sqrt s) (-(Real.sqrt y)⁻¹) y :=
    fun y hy ↦ by
      have h1 := (Real.hasDerivAt_sqrt hy.ne').const_mul (-2 : ℝ)
      convert h1 using 1; field_simp [(Real.sqrt_pos.mpr hy).ne']
  have hG'_cont : ContinuousOn (fun y : ℝ ↦ -(Real.sqrt y)⁻¹) (Ioi 0) :=
    ((Real.continuous_sqrt.continuousOn.inv₀ fun y hy ↦
      (Real.sqrt_pos.mpr (Set.mem_Ioi.mp hy)).ne')).neg
  have hibp1 := steklov_spacetime_ibp hsys hD hRc_R hball hs₀ hh ht₀ ht₀₂ hε hx_star
    hη_lip.continuous (χ := fun _ ↦ 1) (χ' := fun _ ↦ 0)
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) continuousOn_const hG_deriv hG'_cont
  have hibp2 := steklov_spacetime_ibp hsys hD hRc_R hball hs₀ hh (lt_of_lt_of_le ht₀ ht₀₂) ht₂₂'.le
    hε hx_star hη_lip.continuous
    (χ := fun t ↦ (t₂' - t) / (t₂' - t₂)) (χ' := fun _ ↦ -((t₂' - t₂)⁻¹))
    (fun t _ ↦ by
      convert ((hasDerivAt_id' t).const_sub t₂').div_const (t₂' - t₂) using 1
      ring)
    continuousOn_const hG_deriv hG'_cont
  simp only [sub_self, zero_div, zero_mul, div_self (sub_pos.mpr ht₂₂').ne', one_mul,
    zero_sub, integral_zero, sub_zero] at hibp1 hibp2
  have h0_nn : 0 ≤ -(∫ x in Metric.ball x₀ R_cut, η x ^ 2 * (-2 * Real.sqrt (w t₀ x))) := by
    rw [← integral_neg]
    exact setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦ by
      have : -(η x ^ 2 * (-2 * Real.sqrt (w t₀ x))) = 2 * η x ^ 2 * Real.sqrt (w t₀ x) := by ring
      rw [this]; positivity
  have hramp_neg : -(∫ t in Icc t₂ t₂', -((t₂' - t₂)⁻¹) *
        (∫ x in Metric.ball x₀ R_cut, η x ^ 2 * (-2 * Real.sqrt (w t x)))) =
      -(2 * (t₂' - t₂)⁻¹ * ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ R_cut,
        η x ^ 2 * Real.sqrt (w t x)) := by
    rw [integral_const_mul]
    have hrew : ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ R_cut, η x ^ 2 * (-2 * Real.sqrt (w t x)) =
        (-2 : ℝ) * ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ R_cut, η x ^ 2 * Real.sqrt (w t x) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      rw [← integral_const_mul]
      exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by ring
    rw [hrew]; ring
  have hsq_x_int : ∀ {r' : ℝ}, ∀ t ∈ Icc t₀ t₂',
      IntegrableOn (fun x ↦ Real.sqrt (w t x)) (Metric.ball x₀ r') volume := fun {r'} t ht ↦
    (integrableOn_const (C := Real.sqrt (M_glob + ε)) measure_ball_lt_top.ne).mono'
      (Real.continuous_sqrt.measurable.comp
        ((measurable_steklovHeatKernel hpD hh x_star).add measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply, w]
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (by linarith [hu_le_glob t ht x]))
  have hsq_R_int : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ R, Real.sqrt (w t x))
      (Icc t₀ t₂') volume := by
    have hw_m := measurable_joint_steklovHeatKernel hsys hD hs₀ hh hx_star
    have hsm : StronglyMeasurable (fun t ↦ ∫ x in Metric.ball x₀ R,
        Real.sqrt (((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          steklovHeatKernel pD D s₀ x_star h q.1 q.2) (t, x) + ε)) :=
      (Real.continuous_sqrt.measurable.comp
        (hw_m.add measurable_const)).stronglyMeasurable.integral_prod_right'
    refine (integrableOn_const (C := Real.sqrt (M_glob + ε) * volume.real (Metric.ball x₀ R))
      measure_Icc_lt_top.ne).mono'
      (hsm.aestronglyMeasurable.congr (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ by
        refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x hx ↦ ?_
        dsimp only [w]
        rw [Set.indicator_of_mem (⟨lt_of_lt_of_le ht₀ ht.1, hball hx⟩ :
          (t, x) ∈ Ioi (0 : ℝ) ×ˢ D)])) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
      Real.sqrt_nonneg _)]
    have hle := setIntegral_mono_on (hsq_x_int (r' := R) t ht)
      (integrableOn_const (C := Real.sqrt (M_glob + ε)) measure_ball_lt_top.ne)
      Metric.isOpen_ball.measurableSet fun x _ ↦
      Real.sqrt_le_sqrt (by dsimp only [w]; linarith [hu_le_glob t ht x])
    rw [setIntegral_const, smul_eq_mul] at hle; linarith
  have hcut_le_R : ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w t x) ≤
      ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) :=
    setIntegral_mono_on hR_sq_int hsq_R_int measurableSet_Icc fun t ht ↦
      setIntegral_mono_set (hsq_x_int (r' := R) t ht) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _)
        (Eventually.of_forall (Metric.ball_subset_ball hRc_R.le))
  have hη_sq_le : ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ R_cut, η x ^ 2 * Real.sqrt (w t x) ≤
      ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) := by
    have hint_η : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ R_cut, η x ^ 2 * Real.sqrt (w t x))
        (Icc t₂ t₂') volume := by
      have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
          η q.2 ^ 2 * Real.sqrt (w q.1 q.2))
          ((volume.restrict (Icc t₂ t₂')).prod (volume.restrict (Metric.ball x₀ R_cut))) := by
        rw [Measure.prod_restrict]
        exact ((((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul
          (Real.continuous_sqrt.comp_continuousOn hw_cont_K)).integrableOn_compact
          hK_comp).mono_set (Set.prod_mono (Icc_subset_Icc_left ht₀₂) Metric.ball_subset_closedBall)
      exact hint_p.integral_prod_left
    calc ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ R_cut, η x ^ 2 * Real.sqrt (w t x)
        ≤ ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w t x) := by
          refine setIntegral_mono_on hint_η (hR_sq_int.mono_set (Icc_subset_Icc_left ht₀₂))
            measurableSet_Icc fun t ht ↦ ?_
          have hsq_x := hsq_x_int (r' := R_cut) t ⟨ht₀₂.trans ht.1, ht.2⟩
          refine setIntegral_mono_on (hsq_x.mono'
            (hη2_lip.continuous.measurable.mul (Real.continuous_sqrt.measurable.comp
              ((measurable_steklovHeatKernel hpD hh x_star).add
                measurable_const))).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              dsimp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, w]
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))]
              exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (hη2_bd x).2))
            hsq_x Metric.isOpen_ball.measurableSet fun x _ ↦
            mul_le_of_le_one_left (Real.sqrt_nonneg _) (hη2_bd x).2
      _ ≤ ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R_cut, Real.sqrt (w t x) :=
          setIntegral_mono_set hR_sq_int
            (ae_of_all _ fun _ ↦ setIntegral_nonneg Metric.isOpen_ball.measurableSet
              fun _ _ ↦ Real.sqrt_nonneg _)
            (Eventually.of_forall (Icc_subset_Icc_left ht₀₂))
      _ ≤ ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) := hcut_le_R
  rw [integral_const_mul] at hcomb
  have hE_tot : ∫ t in Icc t₀ t₂, E_tail t ≤
      (2 * (t₂' - t₂)⁻¹ + 16 * C_cut / stableLikeScale β α ((R - R_mid) / 2)) *
        ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) := by
    have h1 := mul_le_mul_of_nonneg_left hη_sq_le (by positivity : 0 ≤ 2 * (t₂' - t₂)⁻¹)
    have h2 := mul_le_mul_of_nonneg_left hcut_le_R
      (div_nonneg (by positivity) hsc_pos.le :
        0 ≤ 16 * C_cut / stableLikeScale β α ((R - R_mid) / 2))
    linarith [hcomb, hibp1, hibp2, h0_nn, hramp_neg]
  have hvol_mid_pos : 0 < volume.real (Metric.ball x₀ R_mid) := by
    rw [volume_real_ball_eq d x₀ hRmid]
    exact mul_pos (pow_pos hRmid d) (volume_real_unitBall_pos d)
  have hvol_R_pos : 0 < volume.real (Metric.ball x₀ R) := by
    rw [volume_real_ball_eq d x₀ hR_pos]
    exact mul_pos (pow_pos hR_pos d) (volume_real_unitBall_pos d)
  have hvol_ratio : volume.real (Metric.ball x₀ R) / volume.real (Metric.ball x₀ R_mid) =
      (R / R_mid) ^ d := by
    rw [volume_real_ball_eq d x₀ hR_pos, volume_real_ball_eq d x₀ hRmid,
      mul_div_mul_right _ _ (volume_real_unitBall_pos d).ne', div_pow]
  obtain ⟨hTail_cont, _⟩ := ujsTail_continuousOn_and_bounds hsys hD hRmid hRmidR hs₀ hh ht₀ hε.le
    hx_star
  have hTail_int : IntegrableOn (fun t ↦ ujsTail β α ψp κ x₀ R_mid R (w t)) (Icc t₀ t₂) volume :=
    (hTail_cont.mono Icc_subset_Ici_self).integrableOn_Icc
  have hM_lb : ((Real.sqrt M)⁻¹ * volume.real (Metric.ball x₀ R_mid)) *
        (∫ t in Icc t₀ t₂, ujsTail β α ψp κ x₀ R_mid R (w t)) ≤
      ∫ t in Icc t₀ t₂, E_tail t := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hTail_int.const_mul _)
      (hE_int.mono_set (Icc_subset_Icc_right ht₂₂'.le)) measurableSet_Icc fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
    have hsimp : ((Real.sqrt M)⁻¹ * volume.real (Metric.ball x₀ R_mid)) *
        ujsTail β α ψp κ x₀ R_mid R (w t) =
        ∫ q in Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ,
          ((Real.sqrt M)⁻¹ * w t q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [ujsTail_def, ← mul_assoc, mul_assoc (Real.sqrt M)⁻¹, mul_inv_cancel₀ hvol_mid_pos.ne',
        mul_one, ← integral_const_mul]
      exact setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl) fun q _ ↦ by ring
    rw [hsimp]
    have hRHS_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (w t q.2 / Real.sqrt (w t q.1)) * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ) (volume.prod volume) :=
      hdom_q.mono' ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).comp
        measurable_snd |>.div (Real.continuous_sqrt.measurable.comp
          (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).comp
            measurable_fst))).mul hJ_meas).aestronglyMeasurable
        (ae_of_all _ fun q ↦ by
          have hw1 : ε ≤ w t q.1 := by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.1]
          have hw2_nn : 0 ≤ w t q.2 := by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2]
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hw2_nn (Real.sqrt_nonneg _))
            (hJ_nn q.1 q.2))]
          exact mul_le_mul_of_nonneg_right
            (div_le_div₀ (by linarith)
              (by dsimp only [w]; linarith [hu_le_glob t ⟨ht.1, ht.2.trans ht₂₂'.le⟩ q.2])
              (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt hw1)) (hJ_nn q.1 q.2))
    have hLHS_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ((Real.sqrt M)⁻¹ * w t q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ R_mid ×ˢ (Metric.ball x₀ R)ᶜ) (volume.prod volume) :=
      hRHS_int.mono' ((measurable_const.mul
        (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).comp
          measurable_snd)).mul hJ_meas).aestronglyMeasurable
        (ae_restrict_of_forall_mem (Metric.isOpen_ball.measurableSet.prod
          Metric.isOpen_ball.measurableSet.compl) fun q hq ↦ by
          have hw2_nn : 0 ≤ w t q.2 := by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2]
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
            hw2_nn) (hJ_nn q.1 q.2)), div_eq_mul_inv, mul_comm (w t q.2)]
          have hw1_pos : 0 < w t q.1 := by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.1]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hw2_nn) (hJ_nn q.1 q.2)
          exact inv_anti₀ (Real.sqrt_pos.mpr hw1_pos) (Real.sqrt_le_sqrt (hw_le t ht q.1 hq.1)))
    refine setIntegral_mono_on hLHS_int hRHS_int
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl) fun q hq ↦ ?_
    have hw1_pos : 0 < w t q.1 := by
      dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.1]
    have hw2_nn : 0 ≤ w t q.2 := by
      dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.2]
    rw [div_eq_mul_inv, mul_comm (w t q.2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inv_anti₀ (Real.sqrt_pos.mpr hw1_pos)
        (Real.sqrt_le_sqrt (hw_le t ht q.1 hq.1))) hw2_nn) (hJ_nn q.1 q.2)
  have hmul_back := mul_le_mul_of_nonneg_left (hM_lb.trans hE_tot)
    (mul_nonneg (Real.sqrt_nonneg M) (inv_nonneg.mpr hvol_mid_pos.le))
  have hcancel : Real.sqrt M * (volume.real (Metric.ball x₀ R_mid))⁻¹ *
      ((Real.sqrt M)⁻¹ * volume.real (Metric.ball x₀ R_mid) *
        ∫ t in Icc t₀ t₂, ujsTail β α ψp κ x₀ R_mid R (w t)) =
      ∫ t in Icc t₀ t₂, ujsTail β α ψp κ x₀ R_mid R (w t) := by
    field_simp [(Real.sqrt_pos.mpr hM).ne', hvol_mid_pos.ne']
  rw [hcancel] at hmul_back
  have havg_pull : ∫ t in Icc t₀ t₂', (volume.real (Metric.ball x₀ R))⁻¹ *
        ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) =
      (volume.real (Metric.ball x₀ R))⁻¹ *
        ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) :=
    integral_const_mul _ _
  have hsq_nn : 0 ≤ ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ Real.sqrt_nonneg _
  have hc_le : 2 * (t₂' - t₂)⁻¹ + 16 * C_cut / stableLikeScale β α ((R - R_mid) / 2) ≤
      max 2 (16 * C_cut) * ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((R - R_mid) / 2))⁻¹) := by
    have h1 : (2 : ℝ) ≤ max 2 (16 * C_cut) := le_max_left _ _
    have h2 : 16 * C_cut ≤ max 2 (16 * C_cut) := le_max_right _ _
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr (sub_pos.mpr ht₂₂').le, inv_nonneg.mpr hsc_pos.le]
  refine hmul_back.trans ?_
  rw [havg_pull]
  have hrhs_rew : max 2 (16 * C_cut) * Real.sqrt M * (R / R_mid) ^ d *
      ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((R - R_mid) / 2))⁻¹) *
      ((volume.real (Metric.ball x₀ R))⁻¹ *
        ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x)) =
      Real.sqrt M * (volume.real (Metric.ball x₀ R_mid))⁻¹ *
      (max 2 (16 * C_cut) * ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((R - R_mid) / 2))⁻¹) *
        ∫ t in Icc t₀ t₂', ∫ x in Metric.ball x₀ R, Real.sqrt (w t x)) := by
    rw [← hvol_ratio]
    field_simp [hvol_R_pos.ne', hvol_mid_pos.ne']
  rw [hrhs_rew]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc_le hsq_nn)
    (mul_nonneg (Real.sqrt_nonneg M) (inv_nonneg.mpr hvol_mid_pos.le))

/-- **Weighted logarithmic Caccioppoli inequality**: for
$\eta = \mathrm{jphRadialCut}(x_0, r, \rho)$ with $0 < r < \rho < R$ and $B(x_0, R) \subseteq D$,
let $w(t, x) = u_h(t, x) + \varepsilon$ and
$L(t) = \int_{B_\rho} \eta^2 (-w^{-1}) \partial_t u_h$. Then $L$ is continuous on $[t_0, t_1]$,
$\frac{d}{dt} \int_{B_\rho} \eta^2 (-\log w(t)) = L(t)$, the weighted logarithmic Dirichlet
integral is integrable on $B_\rho \times B_\rho$, and
$L(t) + \frac{1}{32} \iint_{B_\rho \times B_\rho} \min(\eta_x^2, \eta_y^2)
(\log w_x - \log w_y)^2 J \le \frac{C_{\log}}{\Phi(\rho - r)} |B_\rho|$. -/
theorem caccioppoli_log_weighted {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) :
    ∃ C_log > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
        {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R : ℝ}
        (_hr : 0 < r) (_hrρ : r < ρ) (_hρR : ρ < R) (_hball : Metric.ball x₀ R ⊆ D)
        {s₀ h t₀ t₁ ε : ℝ}
        (_hs₀ : 0 ≤ s₀) (_hh : 0 < h) (_ht₀ : 0 < t₀) (_ht₀₁ : t₀ ≤ t₁) (_hε : 0 < ε)
        {x_star : EuclideanSpace ℝ (Fin d)} (_hx_star : x_star ∈ D),
        let η := jphRadialCut x₀ r ρ
        let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
          fun t x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε
        let L : ℝ → ℝ := fun t ↦ ∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * (-(w t x)⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x
        ContinuousOn L (Icc t₀ t₁) ∧
        ∀ t ∈ Icc t₀ t₁,
          HasDerivAt (fun τ ↦ ∫ x in Metric.ball x₀ ρ, η x ^ 2 * (-Real.log (w τ x))) (L t) t ∧
          IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
                stableLikeJumpKernel β α ψp κ q.1 q.2)
            (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) ∧
          L t + (1 / 32 : ℝ) *
              (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
                min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
                  stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) ≤
            (C_log / stableLikeScale β α (ρ - r)) * volume.real (Metric.ball x₀ ρ) := by
  have hadm := hsys.admissible
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  refine ⟨2 * C_cut, by positivity,
    fun {D} hD {x₀} {r ρ R} hr hrρ hρR hball {s₀ h t₀ t₁ ε} hs₀ hh ht₀ ht₀₁ hε {x_star} hx_star ↦
      ?_⟩
  dsimp only
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r ρ
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let L : ℝ → ℝ := fun t ↦ ∫ x in Metric.ball x₀ ρ,
    η x ^ 2 * (-(w t x)⁻¹) * steklovTimeDeriv pD D s₀ x_star h t x
  have hρ_pos : 0 < ρ := hr.trans hrρ
  have hstep_pos : 0 < ρ - r := sub_pos.mpr hrρ
  have hη_lip := lipschitzWith_radialCutoff x₀ hrρ
  have hη_bd := radialCutoff_bounds x₀ r ρ
  have hη_zero : ∀ x, x ∉ Metric.ball x₀ ρ → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hrρ hx
  have hη2_lip := lipschitzWith_radialCutoff_sq x₀ hrρ
  have hη2_bd : ∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1 := fun x ↦
    ⟨sq_nonneg _, by nlinarith [(hη_bd x).1, (hη_bd x).2]⟩
  have hη2_zero : ∀ x, x ∉ Metric.ball x₀ ρ → η x ^ 2 = 0 := fun x hx ↦ by
    rw [hη_zero x hx, zero_pow two_ne_zero]
  let a₀ : ℝ := t₀ / 2
  let b₀ : ℝ := t₁ + 1
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; linarith
  have ha₀_lt : a₀ < t₀ := by dsimp only [a₀]; linarith
  have hb₀_gt : t₁ < b₀ := by dsimp only [b₀]; linarith
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc a₀ b₀ ×ˢ Metric.closedBall x₀ ρ
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hK_sub : K_box ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ha₀_pos hq.1.1, hball (Metric.closedBall_subset_ball hρR hq.2)⟩
  have hw_cont_K : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2) K_box :=
    ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add continuousOn_const
  have hw_pos_K : ∀ q ∈ K_box, 0 < w q.1 q.2 := fun q hq ↦ by
    dsimp only [w]
    linarith [steklovHeatKernel_nonneg hpD hs₀ hh (lt_of_lt_of_le ha₀_pos hq.1.1) x_star q.2]
  let H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    η q.2 ^ 2 * (-(w q.1 q.2)⁻¹) * steklovTimeDeriv pD D s₀ x_star h q.1 q.2
  have hH_cont : ContinuousOn H K_box :=
    ((((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul
      ((hw_cont_K.inv₀ fun q hq ↦ (hw_pos_K q hq).ne').neg)).mul
      ((continuousOn_steklovTimeDeriv hsys hD hs₀ hh hx_star).mono hK_sub))
  obtain ⟨M_H, hM_H⟩ := hK_comp.exists_bound_of_continuousOn hH_cont
  have hL_cont_big : ContinuousOn L (Icc a₀ b₀) := by
    change ContinuousOn (fun τ ↦ ∫ x in Metric.ball x₀ ρ, H (τ, x)) (Icc a₀ b₀)
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun _ : EuclideanSpace ℝ (Fin d) ↦ M_H) ?_ ?_
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · intro τ hτ
      have hslice : ContinuousOn (fun x ↦ H (τ, x)) (Metric.ball x₀ ρ) :=
        hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨hτ, Metric.ball_subset_closedBall hx⟩
      exact hslice.aestronglyMeasurable Metric.isOpen_ball.measurableSet
    · intro τ hτ
      filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hM_H (τ, x) ⟨hτ, Metric.ball_subset_closedBall hx⟩
    · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
      exact hH_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hτ, Metric.ball_subset_closedBall hx⟩
  have hL_cont : ContinuousOn L (Icc t₀ t₁) :=
    hL_cont_big.mono (Icc_subset_Icc ha₀_lt.le hb₀_gt.le)
  have hG_deriv : ∀ y > (0 : ℝ), HasDerivAt (fun z : ℝ ↦ -Real.log z) (-y⁻¹) y := fun y hy ↦
    (Real.hasDerivAt_log hy.ne').neg
  have hG'_cont : ContinuousOn (fun y : ℝ ↦ -y⁻¹) (Ioi 0) :=
    (continuousOn_id.inv₀ fun y hy ↦ (Set.mem_Ioi.mp hy).ne').neg
  have hΦ_eq : ∀ τ ∈ Icc a₀ b₀,
      (∫ x in Metric.ball x₀ ρ, η x ^ 2 * (-Real.log (w τ x))) =
        (∫ x in Metric.ball x₀ ρ, η x ^ 2 * (-Real.log (w a₀ x))) +
        ∫ s in a₀..τ, L s := fun τ hτ ↦ by
    have hibp := steklov_spacetime_ibp hsys hD hρR hball hs₀ hh ha₀_pos hτ.1 hε hx_star
      hη_lip.continuous (χ := fun _ ↦ 1) (χ' := fun _ ↦ 0)
      (fun s _ ↦ hasDerivAt_const s (1 : ℝ)) continuousOn_const hG_deriv hG'_cont
    simp only [one_mul, zero_mul, integral_zero, sub_zero] at hibp
    rw [intervalIntegral.integral_of_le hτ.1, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    change _ = _ + ∫ s in Icc a₀ τ, L s
    linarith [hibp]
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M_glob : ℝ := C_diag * (min (s₀ + t₀) 1) ^ (-(d : ℝ) / α)
  have hM_glob_pos : 0 < M_glob :=
    mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have hu_le_glob : ∀ t ∈ Icc t₀ t₁, ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob :=
    fun t ht x ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
      refine (steklovHeatKernel_le_global hsys hD hC_diag (fun hu y z ↦ (hglob hu y z).2 hD)
        hs₀ hh ht_pos x_star x).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith [ht.1]))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hadm.alpha_pos.le))
        hC_diag.le
  refine ⟨hL_cont, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have ht_open : t ∈ Ioo a₀ b₀ := ⟨lt_of_lt_of_le ha₀_lt ht.1, lt_of_le_of_lt ht.2 hb₀_gt⟩
  have hderiv : HasDerivAt (fun τ ↦ ∫ x in Metric.ball x₀ ρ, η x ^ 2 * (-Real.log (w τ x)))
      (L t) t := by
    have hL_open : ContinuousOn L (Ioo a₀ b₀) := hL_cont_big.mono Ioo_subset_Icc_self
    have hsub : uIcc a₀ t ⊆ Icc a₀ b₀ := by
      rw [uIcc_of_le (ha₀_lt.le.trans ht.1)]
      exact Icc_subset_Icc_right (ht.2.trans hb₀_gt.le)
    have hL_ii : IntervalIntegrable L volume a₀ t :=
      (hL_cont_big.mono hsub).intervalIntegrable
    have hprim := intervalIntegral.integral_hasDerivAt_right hL_ii
      (hL_open.stronglyMeasurableAtFilter isOpen_Ioo t ht_open)
      (hL_open.continuousAt (isOpen_Ioo.mem_nhds ht_open))
    have hadd := (hasDerivAt_const t
      (∫ x in Metric.ball x₀ ρ, η x ^ 2 * (-Real.log (w a₀ x)))).add hprim
    rw [zero_add] at hadd
    exact hadd.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_open)
      fun τ hτ ↦ hΦ_eq τ (Ioo_subset_Icc_self hτ))
  have hw_ge : ∀ x, ε ≤ w t x := fun x ↦ by
    dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star x]
  have hw_pos : ∀ x, 0 < w t x := fun x ↦ lt_of_lt_of_le hε (hw_ge x)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x ^ 2 * (-(w t x)⁻¹)
  have hf_lip : ∀ a ∈ Icc 0 M_glob, ∀ b ∈ Icc 0 M_glob,
      |-(a + ε)⁻¹ - -(b + ε)⁻¹| ≤ (ε ^ 2)⁻¹ * |a - b| := fun a ha b hb ↦ by
    have hae : 0 < a + ε := by linarith [ha.1]
    have hbe : 0 < b + ε := by linarith [hb.1]
    have hdiff : -(a + ε)⁻¹ - -(b + ε)⁻¹ = (a - b) / ((a + ε) * (b + ε)) := by
      field_simp [hae.ne', hbe.ne']; ring
    rw [hdiff, abs_div, abs_of_pos (mul_pos hae hbe), div_eq_mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [inv_le_inv₀ (mul_pos hae hbe) (sq_pos_of_pos hε)]
    nlinarith [ha.1, hb.1]
  have hregφ := cutoff_comp_regularity hsys hD hρ_pos hρR hball hs₀ hh ht_pos
    (Lf := (ε ^ 2)⁻¹) (Mf := ε⁻¹) (by positivity) (by positivity) hx_star (hu_le_glob t ht)
    hη2_lip hη2_bd hη2_zero (f := fun a ↦ -(a + ε)⁻¹) hf_lip
    (fun a ha ↦ by
      rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (by linarith [ha.1]))]
      exact inv_anti₀ hε (by linarith [ha.1]))
  obtain ⟨hpair_int, hweak⟩ := steklovHeatKernel_weak_caloric_eq hsys hD
    (by linarith : 0 < (ρ + R) / 2) (by linarith : (ρ + R) / 2 < R) hball
    hs₀ hh ht_pos hx_star hregφ.1 hregφ.2.1 hregφ.2.2
  have htime_eq : ∫ x in D, steklovTimeDeriv pD D s₀ x_star h t x * φ x = L t := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
      ((Metric.ball_subset_ball hρR.le).trans hball) fun x hx ↦ by
        dsimp only [φ]; rw [hη2_zero x hx.2, zero_mul, mul_zero]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [φ, w]; ring
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (steklovHeatKernel pD D s₀ x_star h t q.1 - steklovHeatKernel pD D s₀ x_star h t q.2) *
      (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
  have hF_split : ∫ q, F q ∂(volume.prod volume) =
      (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume)) +
      2 * ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) :=
    integral_ball_split_symm Metric.isOpen_ball.measurableSet hpair_int
      (fun x y ↦ by dsimp only [F]; rw [hJ_symm y x]; ring)
      (fun x hx y hy ↦ by
        dsimp only [F, φ]; rw [hη2_zero x hx, hη2_zero y hy, zero_mul, zero_mul, sub_self,
          mul_zero, zero_mul])
  obtain ⟨hcut_int, hcut_le⟩ := integral_ball_cutoff_sq_bound hadm hcut_e hη_lip hη_bd
    (x₀ := x₀) (ρ := ρ) hstep_pos (f := fun _ ↦ (1 : ℝ)) (Mf := 1) measurable_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one] at hcut_int hcut_le
  have hB2_meas : MeasurableSet (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hBc_meas : MeasurableSet (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) :=
    Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl
  have hcut_in : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
    hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
  have hcut_out : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) (volume.prod volume) :=
    hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
  have hlog_pw : ∀ q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (1 / 16 : ℝ) * min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
        stableLikeJumpKernel β α ψp κ q.1 q.2 ≤
      F q + 2 * ((η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) := fun q ↦ by
    have hp := log_pair_lower (hw_pos q.1) (hw_pos q.2) (hη_bd q.1).1 (hη_bd q.2).1
    have hF_eq : F q = (w t q.1 - w t q.2) * (η q.2 ^ 2 / w t q.2 - η q.1 ^ 2 / w t q.1) *
        stableLikeJumpKernel β α ψp κ q.1 q.2 := by
      dsimp only [F, φ, w]; simp_rw [div_eq_mul_inv]; ring
    rw [hF_eq]
    have hmul := mul_le_mul_of_nonneg_right hp (hJ_nn q.1 q.2)
    linarith
  have hlog_m : Measurable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
        stableLikeJumpKernel β α ψp κ q.1 q.2) :=
    (((((hη2_lip.continuous.measurable.comp measurable_fst).min
      (hη2_lip.continuous.measurable.comp measurable_snd)).mul
      (((Real.measurable_log.comp (((measurable_steklovHeatKernel hpD hh x_star).add
          measurable_const).comp measurable_fst)).sub
        (Real.measurable_log.comp (((measurable_steklovHeatKernel hpD hh x_star).add
          measurable_const).comp measurable_snd))).pow_const 2)).mul hJ_meas))
  have hlog_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
        stableLikeJumpKernel β α ψp κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) := by
    have h16 : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 16 : ℝ) * (min (η q.1 ^ 2) (η q.2 ^ 2) *
          (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      (hpair_int.integrableOn.add (hcut_in.const_mul 2)).mono'
        (measurable_const.mul hlog_m).aestronglyMeasurable
        (ae_of_all _ fun q ↦ by
          have hnn : 0 ≤ (1 / 16 : ℝ) * (min (η q.1 ^ 2) (η q.2 ^ 2) *
              (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
              stableLikeJumpKernel β α ψp κ q.1 q.2) :=
            mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
              (le_min (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) (hJ_nn q.1 q.2))
          rw [Real.norm_of_nonneg hnn]
          exact (hlog_pw q).trans_eq' (by ring))
    have hres : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (16 : ℝ) * ((1 / 16 : ℝ) * (min (η q.1 ^ 2) (η q.2 ^ 2) *
          (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2)))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      h16.const_mul (16 : ℝ)
    exact hres.congr_fun (fun q _ ↦ by ring) hB2_meas
  have hdiag_lb : (1 / 32 : ℝ) * (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        min (η q.1 ^ 2) (η q.2 ^ 2) * (Real.log (w t q.1) - Real.log (w t q.2)) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) -
      (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) ≤
      (1 / 2 : ℝ) * ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume) := by
    have hrhs_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F q + 2 * ((η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      hpair_int.integrableOn.add (hcut_in.const_mul 2)
    have hmono := setIntegral_mono_on (hlog_int.const_mul (1 / 16 : ℝ)) hrhs_int hB2_meas
      fun q _ ↦ (hlog_pw q).trans_eq' (by ring)
    rw [integral_const_mul, integral_add hpair_int.integrableOn (hcut_in.const_mul 2),
      integral_const_mul] at hmono
    linarith
  have hext_lb : -(∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) ≤
      ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) := by
    have hneg_cut : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        -((η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) (volume.prod volume) :=
      hcut_out.neg
    have hmono := setIntegral_mono_on hneg_cut hpair_int.integrableOn hBc_meas fun q hq ↦ by
      have hηy : η q.2 = 0 := hη_zero q.2 hq.2
      have hF_eq : F q = (η q.1 ^ 2 * w t q.2 * (w t q.1)⁻¹ - η q.1 ^ 2) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 := by
        dsimp only [F, φ, w]
        rw [hηy, zero_pow two_ne_zero, zero_mul, sub_zero]
        have h1 : (steklovHeatKernel pD D s₀ x_star h t q.1 + ε) *
            (steklovHeatKernel pD D s₀ x_star h t q.1 + ε)⁻¹ = 1 :=
          mul_inv_cancel₀ (hw_pos q.1).ne'
        have h2 : (steklovHeatKernel pD D s₀ x_star h t q.1 -
              steklovHeatKernel pD D s₀ x_star h t q.2) *
            (η q.1 ^ 2 * -(steklovHeatKernel pD D s₀ x_star h t q.1 + ε)⁻¹) =
            η q.1 ^ 2 * (steklovHeatKernel pD D s₀ x_star h t q.2 + ε) *
              (steklovHeatKernel pD D s₀ x_star h t q.1 + ε)⁻¹ -
            η q.1 ^ 2 * ((steklovHeatKernel pD D s₀ x_star h t q.1 + ε) *
              (steklovHeatKernel pD D s₀ x_star h t q.1 + ε)⁻¹) := by ring
        rw [h2, h1, mul_one]
      change -((η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) ≤ F q
      rw [hF_eq, hηy, sub_zero]
      have hpos : 0 ≤ η q.1 ^ 2 * w t q.2 * (w t q.1)⁻¹ *
          stableLikeJumpKernel β α ψp κ q.1 q.2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hw_pos q.2).le)
          (inv_nonneg.mpr (hw_pos q.1).le)) (hJ_nn q.1 q.2)
      linarith
    rw [integral_neg] at hmono
    exact hmono
  have hunion_cut : (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) +
      (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) =
      ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
        (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) := by
    have hdisj : Disjoint (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ)
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← setIntegral_union hdisj hBc_meas hcut_in hcut_out, ← Set.prod_union, Set.union_compl_self]
  have hLr : ((ρ - r)⁻¹ * (ρ - r)) ^ 2 = 1 := by
    rw [inv_mul_cancel₀ hstep_pos.ne', one_pow]
  have hK_eq : C_cut * (1 + ((ρ - r)⁻¹ * (ρ - r)) ^ 2) / stableLikeScale β α (ρ - r) =
      2 * C_cut / stableLikeScale β α (ρ - r) := by
    rw [hLr]; ring
  change ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
      (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume) ≤
      C_cut * (1 + ((ρ - r)⁻¹ * (ρ - r)) ^ 2) / stableLikeScale β α (ρ - r) *
      volume.real (Metric.ball x₀ ρ) at hcut_le
  rw [hK_eq] at hcut_le
  have hweak' : L t + (1 / 2 : ℝ) * ∫ q, F q ∂(volume.prod volume) = 0 := by
    rwa [htime_eq] at hweak
  exact ⟨hderiv, hlog_int, by linarith [hweak', hF_split, hdiag_lb, hext_lb, hunion_cut, hcut_le]⟩

end ProbabilityTheory
