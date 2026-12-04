module

public import PaperLib.Probability.JumpDirichletHeatKernel.CaccioppoliTools

/-!
# Forward Tail-Shifted De Giorgi Caccioppoli Inequality

Proves the forward nonlocal parabolic Caccioppoli inequality for tail-shifted De Giorgi
truncations $(u_h(t, x) + \varepsilon - H(t) - k)_+$ where the UJS tail integral $H'(t)$
cancels the exterior $B(x_0, R)^c$ jump contribution identically.

## Main declarations

* `ProbabilityTheory.caccioppoli_shifted_degiorgi`: forward tail-shifted De Giorgi Caccioppoli
  energy inequality on nested cylinders $[t_1, t_2] \times B(x_0, r) \subset [t_0, t_2] \times
  B(x_0, \rho) \subset [t_0, t_2] \times B(x_0, R)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

private lemma radialCutoff_sq_props {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r r' : ℝ}
    (hr : r < r') :
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    LipschitzWith ⟨(r' - r)⁻¹, inv_nonneg.mpr (sub_pos.mpr hr).le⟩ η ∧
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → η x = 0) ∧
    LipschitzWith ⟨2 * (r' - r)⁻¹, mul_nonneg zero_le_two (inv_nonneg.mpr (sub_pos.mpr hr).le)⟩
      (fun x ↦ η x ^ 2) ∧
    (∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → η x ^ 2 = 0) := by
  intro η
  have hbd := radialCutoff_bounds x₀ r r'
  have hzero : ∀ x, x ∉ Metric.ball x₀ r' → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hr hx
  exact ⟨lipschitzWith_radialCutoff x₀ hr, hbd, hzero, lipschitzWith_radialCutoff_sq x₀ hr,
    fun x ↦ ⟨sq_nonneg _, by nlinarith [(hbd x).1, (hbd x).2]⟩,
    fun x hx ↦ by rw [hzero x hx, zero_pow two_ne_zero]⟩

private lemma pointwise_degiorgi_space_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {C_ujs C_tail C_cut C_diag : ℝ}
    (hUJS : ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {r R : ℝ}, 0 < r → r < R →
      ∀ z ∈ Metric.ball x₀ r, ∀ y ∈ (Metric.ball x₀ R)ᶜ,
        stableLikeJumpKernel β α ψp κ z y ≤
          C_ujs * (R / (R - r)) ^ d / volume.real (Metric.ball x₀ ((R + r) / 2)) *
            ∫ x in Metric.ball x₀ ((R + r) / 2), stableLikeJumpKernel β α ψp κ x y)
    (hC_tail : 0 < C_tail)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψp κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψp κ x y ≤
        C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψp κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψp κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    (hC_diag : 0 < C_diag)
    (hglob : ∀ {t : ℝ}, 0 < t → ∀ x y,
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        pD D t x y ≤ C_diag * (min t 1) ^ (-(d : ℝ) / α))
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R_in R : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρRin : ρ ≤ R_in) (hRinR : R_in < R)
    (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t₀ t ε k M_R Ht : ℝ}
    (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht₀ : 0 < t₀) (ht₀t : t₀ ≤ t)
    (hε : 0 < ε) (hk : 0 ≤ k) (hMR : 0 ≤ M_R) (hHt : 0 ≤ Ht)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    (hw_le : ∀ y ∈ Metric.ball x₀ R, steklovHeatKernel pD D s₀ x_star h t y + ε ≤ M_R) :
    let R_mid : ℝ := (R_in + R) / 2
    let r' : ℝ := (r + ρ) / 2
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    let Tt : ℝ := C_ujs * (R / (R - R_in)) ^ d *
      ujsTail β α ψp κ x₀ R_mid R (fun x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε)
    let vt : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      max (steklovHeatKernel pD D s₀ x_star h t x + ε - Ht - k) 0
    let gt : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * vt x
    (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * vt x * (steklovTimeDeriv pD D s₀ x_star h t x - Tt)) +
      (1 / 2 : ℝ) *
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) gt gt ≤
      ((C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Metric.ball x₀ ρ, vt x ^ 2) +
        (M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Metric.ball x₀ ρ, vt x) := by
  intro R_mid r' η Tt vt gt
  have hadm := hsys.admissible
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hR_in_pos : 0 < R_in := hr.trans (hrρ.trans_le hρRin)
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt : R_mid < R := by dsimp only [R_mid]; linarith
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hρR : ρ < R := lt_of_le_of_lt hρRin hRinR
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  have hr'_sub : r' - r = (ρ - r) / 2 := by dsimp only [r']; ring
  have hρ_sub : ρ - r' = (ρ - r) / 2 := by dsimp only [r']; ring
  obtain ⟨hη_lip, hη_bd, hη_zero, hη2_lip, hη2_bd, hη2_zero⟩ := radialCutoff_sq_props x₀ hr_r'
  let M_glob : ℝ := C_diag * (min (s₀ + t₀) 1) ^ (-(d : ℝ) / α)
  have hM_glob_pos : 0 < M_glob :=
    mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht₀t
  have hu_le : ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob := fun x ↦ by
    refine (steklovHeatKernel_le_global hsys hD hC_diag (fun hu y z ↦ hglob hu y z hD)
      hs₀ hh ht_pos x_star x).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
        (min_le_min_right 1 (by linarith))
        (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
          hadm.alpha_pos.le))
      hC_diag.le
  have hv_le : ∀ x, 0 ≤ vt x ∧ vt x ≤ M_glob + ε := fun x ↦ by
    dsimp only [vt]
    refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
    linarith [hu_le x]
  have hg_dom : gt ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ := by
    have hreg := cutoff_comp_regularity hsys hD (hr.trans hr_r') (hr'_ρ.trans hρR) hball
      hs₀ hh ht_pos zero_le_one (by linarith : 0 ≤ M_glob + ε) hx_star hu_le
      hη_lip hη_bd hη_zero (f := fun a ↦ max (a + ε - Ht - k) 0)
      (fun a _ b _ ↦ by
        calc |max (a + ε - Ht - k) 0 - max (b + ε - Ht - k) 0|
            ≤ |(a + ε - Ht - k) - (b + ε - Ht - k)| :=
              (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
          _ = 1 * |a - b| := by rw [one_mul]; congr 1; ring)
      (fun a ha ↦ by
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [ha.2]) (by linarith))
    exact hreg.2.1
  let u : EuclideanSpace ℝ (Fin d) → ℝ := steklovHeatKernel pD D s₀ x_star h t
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ u x + ε
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x ^ 2 * vt x
  have hregφ := cutoff_comp_regularity hsys hD (hr.trans hr_r') (hr'_ρ.trans hρR) hball
    hs₀ hh ht_pos zero_le_one (by linarith : 0 ≤ M_glob + ε) hx_star (hu_le)
    hη2_lip hη2_bd hη2_zero (f := fun a ↦ max (a + ε - Ht - k) 0)
    (fun a _ b _ ↦ by
      calc |max (a + ε - Ht - k) 0 - max (b + ε - Ht - k) 0|
          ≤ |(a + ε - Ht - k) - (b + ε - Ht - k)| :=
            (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
        _ = 1 * |a - b| := by rw [one_mul]; congr 1; ring)
    (fun a ha ↦ by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [ha.2, hHt]) (by linarith))
  obtain ⟨hpair_int, hweak⟩ := steklovHeatKernel_weak_caloric_eq hsys hD
    (by linarith : 0 < (r' + R) / 2) (by linarith : (r' + R) / 2 < R) hball
    hs₀ hh ht_pos hx_star hregφ.1 hregφ.2.1 hregφ.2.2
  have htime_eq : ∫ x in D, steklovTimeDeriv pD D s₀ x_star h t x * φ x =
      ∫ x in Metric.ball x₀ ρ, η x ^ 2 * vt x * steklovTimeDeriv pD D s₀ x_star h t x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
      ((Metric.ball_subset_ball hρR.le).trans hball) fun x hx ↦ by
        have hx' : x ∉ Metric.ball x₀ r' := fun hm ↦ hx.2 (Metric.ball_subset_ball hr'_ρ.le hm)
        dsimp only [φ]; rw [hη2_zero x hx', zero_mul, mul_zero]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [φ]; ring
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (u q.1 - u q.2) * (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
  have hF_split : ∫ q, F q ∂(volume.prod volume) =
      (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume)) +
      2 * ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) :=
    integral_ball_split_symm Metric.isOpen_ball.measurableSet hpair_int
      (fun x y ↦ by dsimp only [F]; rw [hJ_symm y x]; ring)
      (fun x hx y hy ↦ by
        have hx' : x ∉ Metric.ball x₀ r' := fun hm ↦ hx (Metric.ball_subset_ball hr'_ρ.le hm)
        have hy' : y ∉ Metric.ball x₀ r' := fun hm ↦ hy (Metric.ball_subset_ball hr'_ρ.le hm)
        dsimp only [F, φ]; rw [hη2_zero x hx', hη2_zero y hy', zero_mul, zero_mul, sub_self,
          mul_zero, zero_mul])
  have hv_m : Measurable (vt) :=
    ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).sub
      measurable_const).sub measurable_const).max measurable_const
  obtain ⟨hcut_int, hcut_le⟩ := integral_ball_cutoff_sq_bound hadm hcut_e hη_lip hη_bd
    (x₀ := x₀) (ρ := ρ) hstep_pos (f := fun x ↦ vt x ^ 2) (Mf := (M_glob + ε) ^ 2)
    (hv_m.pow_const 2) (fun x _ ↦ sq_nonneg _)
    (fun x _ ↦ pow_le_pow_left₀ (hv_le x).1 (hv_le x).2 2)
  have h1_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
    hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
  obtain ⟨h2_int, h2_eq⟩ := integral_ball_cutoff_sq_swap hadm
    (f := fun x ↦ vt x ^ 2) (η := η) h1_int
  have hcut_symm : ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        (vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 +
          vt q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        ∂(volume.prod volume) ≤
      (4 * C_cut / stableLikeScale β α ((ρ - r) / 2)) * ∫ x in Metric.ball x₀ ρ, vt x ^ 2 := by
    rw [integral_add h1_int h2_int, h2_eq]
    have hmono : ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
          vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) ≤
        ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
          vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) :=
      setIntegral_mono_set hcut_int
        (ae_of_all _ fun q ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hJ_nn q.1 q.2))
        (Set.prod_mono Subset.rfl (subset_univ _)).eventuallySubset
    have hLr : ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2 = 1 := by
      rw [hr'_sub, inv_mul_cancel₀ hstep_pos.ne', one_pow]
    have hK_eq : C_cut * (1 + ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2) /
        stableLikeScale β α ((ρ - r) / 2) = 2 * C_cut / stableLikeScale β α ((ρ - r) / 2) := by
      rw [hLr]; ring
    change ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
        vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) ≤
        C_cut * (1 + ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2) /
        stableLikeScale β α ((ρ - r) / 2) * ∫ x in Metric.ball x₀ ρ, vt x ^ 2 at hcut_le
    rw [hK_eq] at hcut_le
    have h4c : 4 * C_cut / stableLikeScale β α ((ρ - r) / 2) =
        2 * (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) := by ring
    rw [h4c]
    linarith
  have hdiag_lb : (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        (gt q.1 - gt q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) -
      (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) * (∫ x in Metric.ball x₀ ρ, vt x ^ 2) ≤
      ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume) := by
    have hg_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (gt q.1 - gt q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      (hg_dom).2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))
    have hsum_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * (vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2 +
          vt q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      (h1_int.add h2_int).const_mul (1 / 2 : ℝ)
    have hdiff_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (gt q.1 - gt q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 -
        (1 / 2 : ℝ) * (vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2 +
          vt q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      hg_int.sub hsum_int
    have hmono := setIntegral_mono_on hdiff_int hpair_int.integrableOn
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet) fun q _ ↦ by
      have hdg := degiorgi_pair_lower (w q.1 - Ht) (w q.2 - Ht) k (η q.1) (η q.2)
      have hdiff : (w q.1 - Ht) - (w q.2 - Ht) = u q.1 - u q.2 := by dsimp only [w]; ring
      rw [hdiff] at hdg
      have hmul := mul_le_mul_of_nonneg_right hdg (hJ_nn q.1 q.2)
      change _ ≤ F q
      dsimp only [F, gt, vt, φ, u, w] at hmul ⊢
      linarith
    change ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        ((gt q.1 - gt q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 -
        (1 / 2 : ℝ) * (vt q.1 ^ 2 * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2 +
          vt q.2 ^ 2 * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        ∂(volume.prod volume) ≤
      ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume) at hmono
    rw [integral_sub hg_int hsum_int, integral_const_mul] at hmono
    have h4c : 4 * C_cut / stableLikeScale β α ((ρ - r) / 2) =
        2 * (2 * C_cut / stableLikeScale β α ((ρ - r) / 2)) := by ring
    rw [h4c] at hcut_symm
    linarith
  have hext_lb : -((M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
        (∫ x in Metric.ball x₀ ρ, vt x) +
        Tt * ∫ x in Metric.ball x₀ ρ, η x ^ 2 * vt x) ≤
      ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) := by
    have hdom_w : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) (volume.prod volume) := by
      have hsep := integrable_separated_mul_jumpKernel hadm hr'_ρ
        (by linarith : 0 ≤ M_glob + ε) (by linarith : 0 ≤ M_glob + ε)
        ((hη2_lip.continuous.measurable.mul hv_m))
        (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).indicator
          Metric.isOpen_ball.measurableSet.compl)
        (fun x ↦ by
          dsimp only [Pi.mul_apply]
          rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv_le x).1)]
          exact (mul_le_of_le_one_left (hv_le x).1 (hη2_bd x).2).trans (hv_le x).2)
        (fun y ↦ by
          by_cases hy : y ∈ (Metric.ball x₀ ρ)ᶜ
          · rw [Set.indicator_of_mem hy]
            dsimp only [Pi.add_apply]
            rw [abs_of_nonneg (add_nonneg
              (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star y) hε.le)]
            linarith [hu_le y]
          · rw [Set.indicator_of_notMem hy, abs_zero]; linarith)
        (fun x hx ↦ by dsimp only [Pi.mul_apply]; rw [hη2_zero x hx, zero_mul])
        (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
      refine hsep.integrableOn.congr_fun (fun q hq ↦ ?_)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
      dsimp only [w, u, Pi.mul_apply]
      rw [Set.indicator_of_mem hq.2]; dsimp only [Pi.add_apply]; ring
    have hpt_ext : ∀ q ∈ Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        -(w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2) ≤ F q := by
      intro q hq
      have hy' : q.2 ∉ Metric.ball x₀ r' := fun hm ↦ hq.2 (Metric.ball_subset_ball hr'_ρ.le hm)
      have hF_eq : F q = (w q.1 - w q.2) * (η q.1 ^ 2 * vt q.1) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 := by
        dsimp only [F, φ, w, u]; rw [hη2_zero q.2 hy', zero_mul, sub_zero]; ring
      rw [hF_eq]
      have hw1_nn : 0 ≤ w q.1 :=
        add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star q.1) hε.le
      have hnonneg : 0 ≤ w q.1 * (η q.1 ^ 2 * vt q.1) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 :=
        mul_nonneg (mul_nonneg hw1_nn (mul_nonneg (sq_nonneg _) (hv_le q.1).1))
          (hJ_nn q.1 q.2)
      linarith
    have hneg_le : -(∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) ≤
        ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) := by
      rw [← integral_neg]
      exact setIntegral_mono_on hdom_w.neg hpair_int.integrableOn
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl) hpt_ext
    have hsplit_c : (Metric.ball x₀ ρ)ᶜ =
        (Metric.ball x₀ R \ Metric.ball x₀ ρ) ∪ (Metric.ball x₀ R)ᶜ := by
      ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
      by_cases hR : y ∈ Metric.ball x₀ R <;> by_cases hρ : y ∈ Metric.ball x₀ ρ
      · simp [hR, hρ]
      · simp [hR, hρ]
      · exact absurd (Metric.ball_subset_ball hρR.le hρ) hR
      · simp [hR, hρ]
    have hprod_split : Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ =
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R \ Metric.ball x₀ ρ)) ∪
          (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R)ᶜ) := by
      rw [hsplit_c, Set.prod_union]
    have hdisj_c : Disjoint (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R \ Metric.ball x₀ ρ))
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R)ᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2.1
    have hpart1 : ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R \ Metric.ball x₀ ρ),
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) ≤
        (M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
          ∫ x in Metric.ball x₀ ρ, vt x := by
      have hdom1 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2)
          ((volume.restrict (Metric.ball x₀ ρ)).prod
            (volume.restrict (Metric.ball x₀ R \ Metric.ball x₀ ρ))) := by
        rw [Measure.prod_restrict]
        exact hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy ↦ hy.2)
      rw [← Measure.prod_restrict, integral_prod _ hdom1]
      have hv_int : IntegrableOn (vt) (Metric.ball x₀ ρ) volume :=
        (integrableOn_const (C := M_glob + ε) measure_ball_lt_top.ne).mono'
          hv_m.aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (hv_le x).1]; exact (hv_le x).2)
      rw [← integral_const_mul]
      refine setIntegral_mono_on hdom1.integral_prod_left (hv_int.const_mul _)
        Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      by_cases hx' : x ∈ Metric.ball x₀ r'
      · obtain ⟨ht_int, ht_le⟩ := htail x hstep_pos
        have hsub_y : Metric.ball x₀ R \ Metric.ball x₀ ρ ⊆ (Metric.ball x ((ρ - r) / 2))ᶜ :=
          fun y hy hmem ↦ by
            apply hy.2; rw [Metric.mem_ball] at hx' hmem ⊢
            linarith [dist_triangle y x x₀]
        have hinner : ∫ y in Metric.ball x₀ R \ Metric.ball x₀ ρ,
              w y * (η x ^ 2 * vt x) * stableLikeJumpKernel β α ψp κ x y ≤
            M_R * vt x * (C_tail / stableLikeScale β α ((ρ - r) / 2)) := by
          have hmeas_y : Measurable (fun y ↦
              w y * (η x ^ 2 * vt x) * stableLikeJumpKernel β α ψp κ x y) :=
            ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).mul
              measurable_const).mul (hJ_meas.comp (measurable_const.prodMk measurable_id)))
          have hstep1 : ∫ y in Metric.ball x₀ R \ Metric.ball x₀ ρ,
                w y * (η x ^ 2 * vt x) * stableLikeJumpKernel β α ψp κ x y ≤
              ∫ y in Metric.ball x₀ R \ Metric.ball x₀ ρ,
                (M_R * vt x) * stableLikeJumpKernel β α ψp κ x y := by
            refine setIntegral_mono_on
              (((ht_int.mono_set hsub_y).const_mul ((M_glob + ε) * (M_glob + ε))).mono'
                hmeas_y.aestronglyMeasurable
                (ae_of_all _ fun y ↦ by
                  have hwn := add_nonneg
                    (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star y) hε.le
                  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hwn
                    (mul_nonneg (sq_nonneg _) (hv_le x).1)) (hJ_nn x y))]
                  have hle1 : w y * (η x ^ 2 * vt x) ≤ (M_glob + ε) * (M_glob + ε) :=
                    mul_le_mul (by linarith [hu_le y])
                      ((mul_le_of_le_one_left (hv_le x).1 (hη2_bd x).2).trans
                        (hv_le x).2)
                      (mul_nonneg (sq_nonneg _) (hv_le x).1) (by linarith)
                  exact mul_le_mul_of_nonneg_right hle1 (hJ_nn x y)))
              ((ht_int.mono_set hsub_y).const_mul (M_R * vt x))
              (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet)
              fun y hy ↦ ?_
            have hwn := add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star y) hε.le
            have hle1 : w y * (η x ^ 2 * vt x) ≤ M_R * vt x :=
              mul_le_mul (hw_le y hy.1)
                (mul_le_of_le_one_left (hv_le x).1 (hη2_bd x).2)
                (mul_nonneg (sq_nonneg _) (hv_le x).1) hMR
            exact mul_le_mul_of_nonneg_right hle1 (hJ_nn x y)
          rw [integral_const_mul] at hstep1
          exact hstep1.trans (mul_le_mul_of_nonneg_left
            ((setIntegral_mono_set ht_int (ae_of_all _ fun y ↦ hJ_nn x y)
              hsub_y.eventuallySubset).trans ht_le)
            (mul_nonneg hMR (hv_le x).1))
        exact hinner.trans_eq (by ring)
      · have hzero : ∫ y in Metric.ball x₀ R \ Metric.ball x₀ ρ,
            w y * (η x ^ 2 * vt x) * stableLikeJumpKernel β α ψp κ x y = 0 :=
          setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y _ ↦ by
            rw [hη2_zero x hx', zero_mul, mul_zero, zero_mul])
        rw [hzero]
        exact mul_nonneg (div_nonneg (mul_nonneg hMR hC_tail.le)
          (stableLikeScale_nonneg β α _)) (hv_le x).1
    have hpart2 : ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R)ᶜ,
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) ≤
        Tt * ∫ x in Metric.ball x₀ ρ, η x ^ 2 * vt x := by
      have hdom2 : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2)
          ((volume.restrict (Metric.ball x₀ ρ)).prod (volume.restrict (Metric.ball x₀ R)ᶜ)) := by
        rw [Measure.prod_restrict]
        exact hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy hm ↦
          hy (Metric.ball_subset_ball hρR.le hm))
      rw [← Measure.prod_restrict, integral_prod _ hdom2]
      have hηv_int : IntegrableOn (fun x ↦ η x ^ 2 * vt x) (Metric.ball x₀ ρ) volume :=
        (integrableOn_const (C := M_glob + ε) measure_ball_lt_top.ne).mono'
          (hη2_lip.continuous.measurable.mul hv_m).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hv_le x).1)]
            exact (mul_le_of_le_one_left (hv_le x).1 (hη2_bd x).2).trans (hv_le x).2)
      rw [← integral_const_mul]
      refine setIntegral_mono_on hdom2.integral_prod_left (hηv_int.const_mul (Tt))
        Metric.isOpen_ball.measurableSet fun x _ ↦ ?_
      by_cases hx' : x ∈ Metric.ball x₀ r'
      · have hx_in : x ∈ Metric.ball x₀ R_in :=
          Metric.ball_subset_ball (hr'_ρ.le.trans hρRin) hx'
        have hwJ_int : Integrable (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            w q.2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
            ((volume.restrict (Metric.ball x₀ R_mid)).prod
              (volume.restrict (Metric.ball x₀ R)ᶜ)) := by
          rw [Measure.prod_restrict]
          have hsep := integrable_separated_mul_jumpKernel hadm hR_mid_lt
            (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ M_glob + ε)
            (measurable_const.indicator Metric.isOpen_ball.measurableSet)
            (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).indicator
              Metric.isOpen_ball.measurableSet.compl)
            (fun z ↦ by
              by_cases hz : z ∈ Metric.ball x₀ R_mid
              · rw [Set.indicator_of_mem hz, abs_one]
              · rw [Set.indicator_of_notMem hz, abs_zero]; norm_num)
            (fun y ↦ by
              by_cases hy : y ∈ (Metric.ball x₀ R)ᶜ
              · rw [Set.indicator_of_mem hy]
                dsimp only [Pi.add_apply]
                rw [abs_of_nonneg (add_nonneg
                  (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star y) hε.le)]
                linarith [hu_le y]
              · rw [Set.indicator_of_notMem hy, abs_zero]; linarith)
            (fun z hz ↦ Set.indicator_of_notMem hz _)
            (fun y hy ↦ Set.indicator_of_notMem (by simpa using hy) _)
          refine hsep.integrableOn.congr_fun (fun q hq ↦ ?_)
            (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
          dsimp only [w, u]
          rw [Set.indicator_of_mem hq.1, Set.indicator_of_mem hq.2, one_mul]
          dsimp only [Pi.add_apply]
        have hrow_le : ∫ y in (Metric.ball x₀ R)ᶜ, w y * stableLikeJumpKernel β α ψp κ x y ≤
            Tt := by
          obtain ⟨ht_int, _⟩ := htail x (sub_pos.mpr hRinR)
          have hsub_x : (Metric.ball x₀ R)ᶜ ⊆ (Metric.ball x (R - R_in))ᶜ := fun y hy hm ↦ by
            apply hy; rw [Metric.mem_ball] at hx_in hm ⊢; linarith [dist_triangle y x x₀]
          have hLHS_int : IntegrableOn (fun y ↦ w y * stableLikeJumpKernel β α ψp κ x y)
              (Metric.ball x₀ R)ᶜ volume :=
            ((ht_int.mono_set hsub_x).const_mul (M_glob + ε)).mono'
              (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).mul
                (hJ_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
              (ae_of_all _ fun y ↦ by
                have hwn := add_nonneg
                  (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star y) hε.le
                rw [Real.norm_of_nonneg (mul_nonneg hwn (hJ_nn x y))]
                exact mul_le_mul_of_nonneg_right (by linarith [hu_le y]) (hJ_nn x y))
          have hT_eq : Tt =
              (C_ujs * (R / (R - R_in)) ^ d / volume.real (Metric.ball x₀ R_mid)) *
              ∫ y in (Metric.ball x₀ R)ᶜ,
                ∫ z in Metric.ball x₀ R_mid, w y * stableLikeJumpKernel β α ψp κ z y := by
            rw [← integral_prod_symm _ hwJ_int, Measure.prod_restrict]
            dsimp only [Tt, w, u]; rw [ujsTail_def]; ring
          rw [hT_eq, ← integral_const_mul]
          refine setIntegral_mono_on hLHS_int (hwJ_int.integral_prod_right.const_mul _)
            Metric.isOpen_ball.measurableSet.compl fun y hy ↦ ?_
          have hwn := add_nonneg (steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star y) hε.le
          have hujs_pt := hUJS x₀ hR_in_pos hRinR x hx_in y hy
          rw [show (R + R_in) / 2 = R_mid by dsimp only [R_mid]; ring] at hujs_pt
          have hpull_w : ∫ z in Metric.ball x₀ R_mid, w y * stableLikeJumpKernel β α ψp κ z y =
              w y * ∫ z in Metric.ball x₀ R_mid, stableLikeJumpKernel β α ψp κ z y :=
            integral_const_mul _ _
          rw [hpull_w]
          calc w y * stableLikeJumpKernel β α ψp κ x y
              ≤ w y * (C_ujs * (R / (R - R_in)) ^ d / volume.real (Metric.ball x₀ R_mid) *
                  ∫ z in Metric.ball x₀ R_mid, stableLikeJumpKernel β α ψp κ z y) :=
                mul_le_mul_of_nonneg_left hujs_pt hwn
            _ = C_ujs * (R / (R - R_in)) ^ d / volume.real (Metric.ball x₀ R_mid) *
                  (w y * ∫ z in Metric.ball x₀ R_mid, stableLikeJumpKernel β α ψp κ z y) := by
                ring
        have hpull_x : ∫ y in (Metric.ball x₀ R)ᶜ,
              w y * (η x ^ 2 * vt x) * stableLikeJumpKernel β α ψp κ x y =
            (η x ^ 2 * vt x) *
              ∫ y in (Metric.ball x₀ R)ᶜ, w y * stableLikeJumpKernel β α ψp κ x y := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet.compl fun y _ ↦ by ring
        rw [hpull_x, mul_comm (Tt)]
        exact mul_le_mul_of_nonneg_left hrow_le (mul_nonneg (sq_nonneg _) (hv_le x).1)
      · have hzero : ∫ y in (Metric.ball x₀ R)ᶜ,
            w y * (η x ^ 2 * vt x) * stableLikeJumpKernel β α ψp κ x y = 0 :=
          setIntegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y _ ↦ by
            rw [hη2_zero x hx', zero_mul, mul_zero, zero_mul])
        rw [hzero, hη2_zero x hx', zero_mul, mul_zero]
    have hsum_w : ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) =
        (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R \ Metric.ball x₀ ρ),
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) +
        ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ R)ᶜ,
          w q.2 * (η q.1 ^ 2 * vt q.1) * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) := by
      rw [hprod_split, setIntegral_union hdisj_c
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
        (hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy ↦ hy.2))
        (hdom_w.mono_set (Set.prod_mono Subset.rfl fun y hy hm ↦
          hy (Metric.ball_subset_ball hρR.le hm)))]
    linarith [hneg_le, hsum_w, hpart1, hpart2]
  have hdb := dirichletForm_doubleBall_le_split hadm htail hr'_ρ (hg_dom)
    (fun x hx ↦ by dsimp only [gt, η]; rw [hη_zero x hx, zero_mul])
    (fun x ↦ by
      dsimp only [gt]
      rw [abs_of_nonneg (mul_nonneg (hη_bd x).1 (hv_le x).1)]
      exact (mul_le_of_le_one_left (hv_le x).1 (hη_bd x).2).trans (hv_le x).2)
  rw [hρ_sub] at hdb
  have hg2_le_v2 : ∫ x in Metric.ball x₀ r', gt x ^ 2 ≤ ∫ x in Metric.ball x₀ ρ, vt x ^ 2 := by
    have hv2_int : IntegrableOn (fun x ↦ vt x ^ 2) (Metric.ball x₀ ρ) volume :=
      (integrableOn_const (C := (M_glob + ε) ^ 2) measure_ball_lt_top.ne).mono'
        (hv_m.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hv_le x).1 (hv_le x).2 2)
    calc ∫ x in Metric.ball x₀ r', gt x ^ 2
        ≤ ∫ x in Metric.ball x₀ r', vt x ^ 2 := by
          refine setIntegral_mono_on (hv2_int.mono_set (Metric.ball_subset_ball hr'_ρ.le) |>.mono'
            ((hη_lip.continuous.measurable.mul hv_m).pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              dsimp only [gt]; rw [mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2))
            (hv2_int.mono_set (Metric.ball_subset_ball hr'_ρ.le))
            Metric.isOpen_ball.measurableSet fun x _ ↦ by
              dsimp only [gt]; rw [mul_pow]
              exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2
      _ ≤ ∫ x in Metric.ball x₀ ρ, vt x ^ 2 :=
          setIntegral_mono_set hv2_int (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Metric.ball_subset_ball hr'_ρ.le).eventuallySubset
  have htime_split : ∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * vt x * (steklovTimeDeriv pD D s₀ x_star h t x - Tt) =
      (∫ x in Metric.ball x₀ ρ, η x ^ 2 * vt x * steklovTimeDeriv pD D s₀ x_star h t x) -
        Tt * ∫ x in Metric.ball x₀ ρ, η x ^ 2 * vt x := by
    have h1_int : IntegrableOn (fun x ↦ η x ^ 2 * vt x * steklovTimeDeriv pD D s₀ x_star h t x)
        (Metric.ball x₀ ρ) volume :=
      (integrableOn_const (C := (M_glob + ε) * (h⁻¹ * M_glob)) measure_ball_lt_top.ne).mono'
        ((hη2_lip.continuous.measurable.mul hv_m).mul
          (measurable_steklovTimeDeriv hpD s₀ h t x_star)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv_le x).1)]
          refine mul_le_mul ((mul_le_of_le_one_left (hv_le x).1 (hη2_bd x).2).trans
            (hv_le x).2) ?_ (abs_nonneg _) (by linarith)
          refine (abs_steklovTimeDeriv_le_global hsys hD hC_diag
            (fun hu y z ↦ hglob hu y z hD) hs₀ hh ht_pos x_star x).trans ?_
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
              (min_le_min_right 1 (by linarith))
              (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
                hadm.alpha_pos.le))
            hC_diag.le) (inv_nonneg.mpr hh.le))
    have h2_int : IntegrableOn (fun x ↦ Tt * (η x ^ 2 * vt x)) (Metric.ball x₀ ρ) volume :=
      ((integrableOn_const (C := M_glob + ε) measure_ball_lt_top.ne).mono'
        (hη2_lip.continuous.measurable.mul hv_m).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          dsimp only [Pi.mul_apply]
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hv_le x).1)]
          exact (mul_le_of_le_one_left (hv_le x).1 (hη2_bd x).2).trans
            (hv_le x).2)).const_mul (Tt)
    rw [← integral_const_mul, ← integral_sub h1_int h2_int]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by ring
  have hweak' : (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * vt x * steklovTimeDeriv pD D s₀ x_star h t x) +
      (1 / 2 : ℝ) * ∫ q, F q ∂(volume.prod volume) = 0 := by
    rwa [htime_eq] at hweak
  have hsc_pos : 0 < stableLikeScale β α ((ρ - r) / 2) := stableLikeScale_pos β α hstep_pos
  have htail_mul := mul_le_mul_of_nonneg_left hg2_le_v2
    (div_nonneg hC_tail.le hsc_pos.le)
  have h2Ct : 2 * C_tail / stableLikeScale β α ((ρ - r) / 2) =
      2 * (C_tail / stableLikeScale β α ((ρ - r) / 2)) := by ring
  have h2Cc : 2 * C_cut / stableLikeScale β α ((ρ - r) / 2) =
      2 * (C_cut / stableLikeScale β α ((ρ - r) / 2)) := by ring
  rw [h2Ct] at hdb
  rw [h2Cc] at hdiag_lb
  have hrew_c : (C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2) =
      C_tail / stableLikeScale β α ((ρ - r) / 2) + C_cut / stableLikeScale β α ((ρ - r) / 2) := by
    ring
  rw [hrew_c]
  linarith [hweak', hF_split, hdiag_lb, hext_lb, hdb, htime_split, htail_mul]

private lemma degiorgi_time_ibp_step {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {C_tail C_cut : ℝ} (hC_tail : 0 < C_tail) (hC_cut : 0 < C_cut)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R : ℝ}
    (hrρ : r < ρ) (hρR : ρ < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t₀ t₁ t₂ ε k M_R : ℝ}
    (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    (hMR : 0 ≤ M_R)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    {T H : ℝ → ℝ}
    (hT_cont : ContinuousOn T (Icc t₀ t₂))
    (hH_deriv : ∀ t ∈ Icc t₀ t₂, HasDerivAt H (T t) t)
    (hpt_main :
      let r' : ℝ := (r + ρ) / 2
      let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
      let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
        max (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k) 0
      let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * v t x
      ∀ t ∈ Icc t₀ t₂,
        (∫ x in Metric.ball x₀ ρ,
            η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t)) +
          (1 / 2 : ℝ) *
            nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
          ((C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
              (∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
            (M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
              (∫ x in Metric.ball x₀ ρ, v t x))
    (hE_int_all :
      let r' : ℝ := (r + ρ) / 2
      let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
      let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
        max (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k) 0
      let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * v t x
      IntegrableOn (fun t ↦
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
        (Icc t₀ t₂) volume)
    {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    let r' : ℝ := (r + ρ) / 2
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      max (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k) 0
    let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * v t x
    (∫ x in Metric.ball x₀ r', g s x ^ 2) +
      ∫ t in Icc t₁ s,
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
      max 1 (2 * (C_tail + C_cut)) *
        (((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
            (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
          (M_R / stableLikeScale β α ((ρ - r) / 2)) *
            (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x)) := by
  intro r' η v g
  have hadm := hsys.admissible
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  obtain ⟨hη_lip, hη_bd, hη_zero, hη2_lip, hη2_bd, hη2_zero⟩ := radialCutoff_sq_props x₀ hr_r'
  have hv_nn : ∀ t x, 0 ≤ v t x := fun _ _ ↦ le_max_right _ _
  let K_box : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc t₀ t₂ ×ˢ Metric.closedBall x₀ ρ
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hK_sub : K_box ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ht₀ hq.1.1, hball (Metric.closedBall_subset_ball hρR hq.2)⟩
  have hH_cont_Icc : ContinuousOn H (Icc t₀ t₂) := fun t ht ↦
    (hH_deriv t ht).continuousAt.continuousWithinAt
  have hv_cont_K : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2) K_box :=
    (continuous_id.max continuous_const).comp_continuousOn
      (((((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add
        continuousOn_const).sub (hH_cont_Icc.comp continuousOn_fst fun _ hq ↦ hq.1)).sub
        continuousOn_const)
  have hL_int : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ,
      η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t)) (Icc t₀ t₂) volume := by
    have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.2 ^ 2 * v q.1 q.2 * (steklovTimeDeriv pD D s₀ x_star h q.1 q.2 - T q.1)) K_box :=
      ((((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul hv_cont_K).mul
        (((continuousOn_steklovTimeDeriv hsys hD hs₀ hh hx_star).mono hK_sub).sub
          (hT_cont.comp continuousOn_fst fun _ hq ↦ hq.1)))
    have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
        η q.2 ^ 2 * v q.1 q.2 * (steklovTimeDeriv pD D s₀ x_star h q.1 q.2 - T q.1))
        ((volume.restrict (Icc t₀ t₂)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
      rw [Measure.prod_restrict]
      exact (hcont.integrableOn_compact hK_comp).mono_set
        (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
    exact hint_p.integral_prod_left
  have hv1_int : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ, v t x) (Icc t₀ t₂) volume := by
    have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2)
        ((volume.restrict (Icc t₀ t₂)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
      rw [Measure.prod_restrict]
      exact (hv_cont_K.integrableOn_compact hK_comp).mono_set
        (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
    exact hint_p.integral_prod_left
  have hv2_int : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ, v t x ^ 2) (Icc t₀ t₂) volume := by
    have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ v q.1 q.2 ^ 2)
        ((volume.restrict (Icc t₀ t₂)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
      rw [Measure.prod_restrict]
      exact ((hv_cont_K.pow 2).integrableOn_compact hK_comp).mono_set
        (Set.prod_mono Subset.rfl Metric.ball_subset_closedBall)
    exact hint_p.integral_prod_left
  let c2 : ℝ := (C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)
  let c1 : ℝ := M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)
  have hR_int : IntegrableOn (fun t ↦
      c2 * (∫ x in Metric.ball x₀ ρ, v t x ^ 2) + c1 * (∫ x in Metric.ball x₀ ρ, v t x))
      (Icc t₀ t₂) volume :=
    (hv2_int.const_mul c2).add (hv1_int.const_mul c1)
  have hsc_pos := stableLikeScale_pos β α hstep_pos
  have hc2_nn : 0 ≤ c2 := div_nonneg (by positivity) hsc_pos.le
  have hc1_nn : 0 ≤ c1 := div_nonneg (by positivity) hsc_pos.le
  have hcomb := forward_ramp_combine ht₀₁ hs.1
    (L := fun t ↦ ∫ x in Metric.ball x₀ ρ,
      η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t))
    (E := fun t ↦ (1 / 2 : ℝ) *
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
    (R := fun t ↦ c2 * (∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
      c1 * (∫ x in Metric.ball x₀ ρ, v t x))
    (fun t ht ↦ hpt_main t ⟨ht.1, ht.2.trans hs.2⟩)
    (fun _ _ ↦ mul_nonneg (by norm_num) (nonlocalEuclideanDirichletForm_self_nonneg
      hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff _ _))
    (fun t _ ↦ add_nonneg
      (mul_nonneg hc2_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
        sq_nonneg _))
      (mul_nonneg hc1_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
        hv_nn t x)))
    (hL_int.mono_set (Icc_subset_Icc_right hs.2))
    ((hE_int_all.mono_set (Icc_subset_Icc_right hs.2)).const_mul (1 / 2 : ℝ))
    (hR_int.mono_set (Icc_subset_Icc_right hs.2))
  have hibp1 := steklov_shifted_degiorgi_ibp hsys hD hρR hball hs₀ hh ht₀ ht₀₁.le hx_star
    hη_lip.continuous (ε := ε) (k := k)
    (χ := fun t ↦ (t - t₀) / (t₁ - t₀)) (χ' := fun _ ↦ (t₁ - t₀)⁻¹)
    (fun t _ ↦ by
      convert ((hasDerivAt_id' t).sub_const t₀).div_const (t₁ - t₀) using 1
      ring)
    continuousOn_const
    (fun t ht ↦ hH_deriv t ⟨ht.1, ht.2.trans ht₁₂.le⟩)
    (hT_cont.mono (Icc_subset_Icc_right ht₁₂.le))
  have hibp2 := steklov_shifted_degiorgi_ibp hsys hD hρR hball hs₀ hh (ht₀.trans ht₀₁) hs.1 hx_star
    hη_lip.continuous (ε := ε) (k := k)
    (χ := fun _ ↦ 1) (χ' := fun _ ↦ 0)
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) continuousOn_const
    (fun t ht ↦ hH_deriv t ⟨ht₀₁.le.trans ht.1, ht.2.trans hs.2⟩)
    (hT_cont.mono (Icc_subset_Icc ht₀₁.le hs.2))
  simp only [sub_self, zero_div, zero_mul, div_self (sub_pos.mpr ht₀₁).ne', one_mul,
    integral_zero] at hibp1 hibp2
  have hgs_eq : ∫ x in Metric.ball x₀ ρ, η x ^ 2 * v s x ^ 2 =
      ∫ x in Metric.ball x₀ r', g s x ^ 2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet
      (Metric.ball_subset_ball hr'_ρ.le) fun x hx ↦ by
        rw [hη2_zero x hx.2, zero_mul]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [g]; ring
  have hramp_le : ∫ t in Icc t₀ t₁, (t₁ - t₀)⁻¹ * (∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t x ^ 2) ≤
      (t₁ - t₀)⁻¹ * ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2 := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr ht₀₁).le)
    calc ∫ t in Icc t₀ t₁, ∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t x ^ 2
        ≤ ∫ t in Icc t₀ t₁, ∫ x in Metric.ball x₀ ρ, v t x ^ 2 := by
          have hint_ηv2 : IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ, η x ^ 2 * v t x ^ 2)
              (Icc t₀ t₁) volume := by
            have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                η q.2 ^ 2 * v q.1 q.2 ^ 2) K_box :=
              ((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul (hv_cont_K.pow 2)
            have hint_p : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
                η q.2 ^ 2 * v q.1 q.2 ^ 2)
                ((volume.restrict (Icc t₀ t₁)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
              rw [Measure.prod_restrict]
              exact (hcont.integrableOn_compact hK_comp).mono_set
                (Set.prod_mono (Icc_subset_Icc_right ht₁₂.le) Metric.ball_subset_closedBall)
            exact hint_p.integral_prod_left
          refine setIntegral_mono_on hint_ηv2 (hv2_int.mono_set (Icc_subset_Icc_right ht₁₂.le))
            measurableSet_Icc fun t ht ↦ ?_
          have hv_m : Measurable (v t) :=
            ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).sub
              measurable_const).sub measurable_const).max measurable_const
          have hv2_x : IntegrableOn (fun x ↦ v t x ^ 2) (Metric.ball x₀ ρ) volume :=
            ((hv_cont_K.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn
              fun x hx ↦ ⟨⟨ht.1, ht.2.trans ht₁₂.le⟩, hx⟩).integrableOn_compact
              (isCompact_closedBall x₀ ρ) |>.mono_set Metric.ball_subset_closedBall
          refine setIntegral_mono_on (hv2_x.mono'
            (hη2_lip.continuous.measurable.mul (hv_m.pow_const 2)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
              exact mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2))
            hv2_x Metric.isOpen_ball.measurableSet fun x _ ↦
            mul_le_of_le_one_left (sq_nonneg _) (hη2_bd x).2
      _ ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2 :=
          setIntegral_mono_set hv2_int
            (ae_of_all _ fun _ ↦ setIntegral_nonneg Metric.isOpen_ball.measurableSet
              fun _ _ ↦ sq_nonneg _)
            (Icc_subset_Icc_right ht₁₂.le).eventuallySubset
  have hR_le_full : ∫ t in Icc t₀ s,
        (c2 * (∫ x in Metric.ball x₀ ρ, v t x ^ 2) + c1 * (∫ x in Metric.ball x₀ ρ, v t x)) ≤
      c2 * (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
        c1 * (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x) := by
    have h1 := setIntegral_mono_set hR_int
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ ↦ add_nonneg
        (mul_nonneg hc2_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦
          sq_nonneg _))
        (mul_nonneg hc1_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
          hv_nn t x)))
      (Icc_subset_Icc_right hs.2).eventuallySubset
    have h2 : ∫ t in Icc t₀ t₂,
          (c2 * (∫ x in Metric.ball x₀ ρ, v t x ^ 2) + c1 * (∫ x in Metric.ball x₀ ρ, v t x)) =
        c2 * (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
          c1 * (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x) := by
      rw [integral_add (hv2_int.const_mul c2) (hv1_int.const_mul c1),
        integral_const_mul, integral_const_mul]
    exact h1.trans_eq h2
  rw [integral_const_mul] at hcomb
  have hsum_final : (∫ x in Metric.ball x₀ r', g s x ^ 2) +
      ∫ t in Icc t₁ s,
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
      ((t₁ - t₀)⁻¹ + 2 * (C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
        (2 * M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x) := by
    have h2c2 : 2 * c2 = 2 * (C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2) := by
      dsimp only [c2]; ring
    have h2c1 : 2 * c1 = 2 * M_R * C_tail / stableLikeScale β α ((ρ - r) / 2) := by
      dsimp only [c1]; ring
    rw [← h2c2, ← h2c1]
    linarith [hcomb, hibp1, hibp2, hgs_eq, hramp_le, hR_le_full]
  have hV2_nn : 0 ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2 :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
  have hV1_nn : 0 ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x :=
    setIntegral_nonneg measurableSet_Icc fun t _ ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦ hv_nn t x
  have hcA : (t₁ - t₀)⁻¹ + 2 * (C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2) ≤
      max 1 (2 * (C_tail + C_cut)) *
        ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) := by
    have h1 : (1 : ℝ) ≤ max 1 (2 * (C_tail + C_cut)) := le_max_left _ _
    have h2 : 2 * (C_tail + C_cut) ≤ max 1 (2 * (C_tail + C_cut)) := le_max_right _ _
    rw [div_eq_mul_inv]
    nlinarith [inv_nonneg.mpr (sub_pos.mpr ht₀₁).le, inv_nonneg.mpr hsc_pos.le]
  have hcB : 2 * M_R * C_tail / stableLikeScale β α ((ρ - r) / 2) ≤
      max 1 (2 * (C_tail + C_cut)) * (M_R / stableLikeScale β α ((ρ - r) / 2)) := by
    have h2 : 2 * C_tail ≤ max 1 (2 * (C_tail + C_cut)) := by
      have := le_max_right (1 : ℝ) (2 * (C_tail + C_cut)); linarith
    rw [show 2 * M_R * C_tail / stableLikeScale β α ((ρ - r) / 2) =
      (2 * C_tail) * (M_R / stableLikeScale β α ((ρ - r) / 2)) by ring]
    exact mul_le_mul_of_nonneg_right h2 (div_nonneg hMR hsc_pos.le)
  have hmul1 := mul_le_mul_of_nonneg_right hcA hV2_nn
  have hmul2 := mul_le_mul_of_nonneg_right hcB hV1_nn
  linarith

/-- **Forward shifted De Giorgi Caccioppoli inequality**: for nested radii $0 < r < \rho \le
R_{\mathrm{in}} < R$ with $B(x_0, R) \subseteq D$, time window $0 < t_0 < t_1 < t_2$, and
UJS tail shift $H(t) = \int_{t_0}^t C_{\mathrm{UJS}}(R/(R - R_{\mathrm{in}}))^d\,
\mathrm{Tail}(x_0, (R_{\mathrm{in}} + R)/2, R; u_h(\tau) + \varepsilon)\,d\tau$, the truncated
function $v(t, x) = (u_h(t, x) + \varepsilon - H(t) - k)_+$ ($k \ge 0$) satisfies a clean
energy estimate with the exterior $B(x_0, R)^c$ tail canceled identically by $H'(t)$. -/
theorem caccioppoli_shifted_degiorgi {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) :
    ∃ C_ujs ≥ (1 : ℝ), ∃ C_DG > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
        {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R_in R : ℝ}
        (_hr : 0 < r) (_hrρ : r < ρ) (_hρRin : ρ ≤ R_in) (_hRinR : R_in < R)
        (_hball : Metric.ball x₀ R ⊆ D)
        {s₀ h t₀ t₁ t₂ ε k M_R : ℝ}
        (_hs₀ : 0 ≤ s₀) (_hh : 0 < h) (_ht₀ : 0 < t₀) (_ht₀₁ : t₀ < t₁) (_ht₁₂ : t₁ < t₂)
        (_hε : 0 < ε) (_hk : 0 ≤ k) (_hMR : 0 ≤ M_R)
        {x_star : EuclideanSpace ℝ (Fin d)} (_hx_star : x_star ∈ D)
        (_hw_le : ∀ t ∈ Icc t₀ t₂, ∀ y ∈ Metric.ball x₀ R,
          steklovHeatKernel pD D s₀ x_star h t y + ε ≤ M_R),
        let R_mid : ℝ := (R_in + R) / 2
        let r' : ℝ := (r + ρ) / 2
        let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
        let T : ℝ → ℝ := fun τ ↦ C_ujs * (R / (R - R_in)) ^ d *
          ujsTail β α ψp κ x₀ R_mid R (fun x ↦ steklovHeatKernel pD D s₀ x_star h τ x + ε)
        let H : ℝ → ℝ := fun t ↦ ∫ τ in t₀..t, T τ
        let v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
          max (steklovHeatKernel pD D s₀ x_star h t x + ε - H t - k) 0
        let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * v t x
        (∀ t ∈ Icc t₁ t₂,
          g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r'))) ∧
        IntegrableOn (fun t ↦
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
          (Icc t₁ t₂) volume ∧
        ∀ s ∈ Icc t₁ t₂,
          (∫ x in Metric.ball x₀ r', g s x ^ 2) +
            ∫ t in Icc t₁ s,
              nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
            C_DG * (((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
                (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
              (M_R / stableLikeScale β α ((ρ - r) / 2)) *
                (∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, v t x)) := by
  have hadm := hsys.admissible
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  obtain ⟨C_ujs, hC_ujs, hUJS⟩ := exists_ujs_ball hadm
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hadm
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  refine ⟨C_ujs, hC_ujs, max 1 (2 * (C_tail + C_cut)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun {D} hD {x₀} {r ρ R_in R} hr hrρ hρRin hRinR hball
      {s₀ h t₀ t₁ t₂ ε k M_R} hs₀ hh ht₀ ht₀₁ ht₁₂ hε hk hMR {x_star} hx_star hw_le ↦ ?_⟩
  intro R_mid r' η T H v g
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hR_in_pos : 0 < R_in := hr.trans (hrρ.trans_le hρRin)
  have hR_mid_pos : 0 < R_mid := by dsimp only [R_mid]; linarith
  have hR_mid_lt : R_mid < R := by dsimp only [R_mid]; linarith
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hρR : ρ < R := lt_of_le_of_lt hρRin hRinR
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  obtain ⟨hη_lip, hη_bd, hη_zero, hη2_lip, hη2_bd, _⟩ := radialCutoff_sq_props x₀ hr_r'
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M_glob : ℝ := C_diag * (min (s₀ + t₀) 1) ^ (-(d : ℝ) / α)
  have hM_glob_pos : 0 < M_glob :=
    mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have hu_le_glob : ∀ t ∈ Icc t₀ t₂, ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob :=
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
  obtain ⟨hT_cont_half, hT_nn_half⟩ := ujsTail_continuousOn_and_bounds hsys hD hR_mid_pos hR_mid_lt
    hs₀ hh (half_pos ht₀) hε.le hx_star
  have hT_cont : ContinuousOn T (Ici (t₀ / 2)) := continuousOn_const.mul hT_cont_half
  have hT_nn : ∀ t ∈ Ici (t₀ / 2), 0 ≤ T t := fun t ht ↦
    mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (div_nonneg (by linarith) (by linarith)) d))
      (hT_nn_half t ht)
  have hH_deriv_all : ∀ t > t₀ / 2, HasDerivAt H (T t) t := fun t ht_gt ↦ by
    have hT_open : ContinuousOn T (Ioi (t₀ / 2)) := hT_cont.mono Ioi_subset_Ici_self
    have hT_at : ContinuousAt T t := hT_open.continuousAt (isOpen_Ioi.mem_nhds ht_gt)
    have hT_int : IntervalIntegrable T volume t₀ t :=
      (hT_cont.mono fun τ hτ ↦ by
        rw [Set.mem_uIcc] at hτ
        rcases hτ with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact Set.mem_Ici.mpr (by linarith)
        · exact Set.mem_Ici.mpr (by linarith)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hT_int
      (hT_open.stronglyMeasurableAtFilter isOpen_Ioi t ht_gt) hT_at
  have hH_deriv : ∀ t ∈ Icc t₀ t₂, HasDerivAt H (T t) t := fun t ht ↦
    hH_deriv_all t (by linarith [ht.1])
  have hH_nn : ∀ t ∈ Icc t₀ t₂, 0 ≤ H t := fun t ht ↦ by
    dsimp only [H]
    rw [intervalIntegral.integral_of_le ht.1]
    exact setIntegral_nonneg measurableSet_Ioc fun τ hτ ↦
      hT_nn τ (Set.mem_Ici.mpr (by linarith [hτ.1]))
  have hv_le : ∀ t ∈ Icc t₀ t₂, ∀ x, 0 ≤ v t x ∧ v t x ≤ M_glob + ε := fun t ht x ↦ by
    dsimp only [v]
    refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
    linarith [hu_le_glob t ht x, hH_nn t ht]
  have hg_dom_all : ∀ t ∈ Icc t₀ t₂, g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ :=
    fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
      have hreg := cutoff_comp_regularity hsys hD (hr.trans hr_r') (hr'_ρ.trans hρR) hball
        hs₀ hh ht_pos zero_le_one (by linarith : 0 ≤ M_glob + ε) hx_star (hu_le_glob t ht)
        hη_lip hη_bd hη_zero (f := fun a ↦ max (a + ε - H t - k) 0)
        (fun a _ b _ ↦ by
          calc |max (a + ε - H t - k) 0 - max (b + ε - H t - k) 0|
              ≤ |(a + ε - H t - k) - (b + ε - H t - k)| :=
                (abs_max_sub_max_le_max _ _ _ _).trans (by simp)
            _ = 1 * |a - b| := by rw [one_mul]; congr 1; ring)
        (fun a ha ↦ by
          rw [abs_of_nonneg (le_max_right _ _)]
          exact max_le (by linarith [ha.2, hH_nn t ht]) (by linarith))
      exact hreg.2.1
  have hpt_main : ∀ t ∈ Icc t₀ t₂,
      (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t)) +
        (1 / 2 : ℝ) *
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
        ((C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
            (∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
          (M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
            (∫ x in Metric.ball x₀ ρ, v t x) := fun t ht ↦
    pointwise_degiorgi_space_bound hsys hUJS hC_tail htail hcut_e hC_diag
      (fun {_} hu x y {_} hD' ↦ (hglob hu x y).2 hD') hD hr hrρ hρRin hRinR hball
      hs₀ hh ht₀ ht.1 hε hk hMR (hH_nn t ht) hx_star (hw_le t ht)
  have hT_bd : ∃ M_T ≥ 0, ∀ t ∈ Icc t₀ t₂, T t ≤ M_T := by
    obtain ⟨M_T, hM_T⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hT_cont.mono fun t (ht : t ∈ Icc t₀ t₂) ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
    exact ⟨max M_T 0, le_max_right _ _, fun t ht ↦
      (le_abs_self (T t)).trans ((hM_T t ht).trans (le_max_left _ _))⟩
  obtain ⟨M_T, hM_T_nn, hT_le_MT⟩ := hT_bd
  have hE_bd : ∃ K_E : ℝ, ∀ t ∈ Icc t₀ t₂,
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤ K_E := by
    let Vρ : ℝ := volume.real (Metric.ball x₀ ρ)
    let K_L : ℝ := (M_glob + ε) * (h⁻¹ * M_glob + M_T) * Vρ
    let K_R : ℝ := ((C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
        ((M_glob + ε) ^ 2 * Vρ) +
      (M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) * ((M_glob + ε) * Vρ)
    refine ⟨2 * (K_L + K_R), fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
    have h1 := hpt_main t ht
    have hdt_bd : ∀ x, |steklovTimeDeriv pD D s₀ x_star h t x| ≤ h⁻¹ * M_glob := fun x ↦ by
      refine (abs_steklovTimeDeriv_le_global hsys hD hC_diag
        (fun hu y z ↦ (hglob hu y z).2 hD) hs₀ hh ht_pos x_star x).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith [ht.1]))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hadm.alpha_pos.le))
        hC_diag.le) (inv_nonneg.mpr hh.le)
    have hL_lb : -K_L ≤ ∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t) := by
      have hbd_pt : ∀ x ∈ Metric.ball x₀ ρ,
          -((M_glob + ε) * (h⁻¹ * M_glob + M_T)) ≤
            η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t) := fun x _ ↦ by
        have hdt := hdt_bd x
        have h1_le : η x ^ 2 * v t x ≤ M_glob + ε :=
          (mul_le_of_le_one_left (hv_le t ht x).1 (hη2_bd x).2).trans (hv_le t ht x).2
        have h2_ge : -(h⁻¹ * M_glob + M_T) ≤ steklovTimeDeriv pD D s₀ x_star h t x - T t := by
          linarith [(abs_le.mp hdt).1, hT_le_MT t ht]
        nlinarith [mul_nonneg (sq_nonneg (η x)) (hv_le t ht x).1,
          add_nonneg (mul_nonneg (inv_nonneg.mpr hh.le) hM_glob_pos.le) hM_T_nn]
      have hint_L : IntegrableOn (fun x ↦
          η x ^ 2 * v t x * (steklovTimeDeriv pD D s₀ x_star h t x - T t))
          (Metric.ball x₀ ρ) volume := by
        have hv_m : Measurable (v t) :=
          ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).sub
            measurable_const).sub measurable_const).max measurable_const
        refine (integrableOn_const (C := (M_glob + ε) * (h⁻¹ * M_glob + M_T))
          measure_ball_lt_top.ne).mono'
          ((hη2_lip.continuous.measurable.mul hv_m).mul
            ((measurable_steklovTimeDeriv hpD s₀ h t x_star).sub
              measurable_const)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv_le t ht x).1)]
        have habs_sub : |steklovTimeDeriv pD D s₀ x_star h t x - T t| ≤ h⁻¹ * M_glob + M_T :=
          (abs_sub _ _).trans (add_le_add (hdt_bd x)
            (by rw [abs_of_nonneg (hT_nn t (Set.mem_Ici.mpr (by linarith [ht.1])))];
                exact hT_le_MT t ht))
        exact mul_le_mul
          ((mul_le_of_le_one_left (hv_le t ht x).1 (hη2_bd x).2).trans (hv_le t ht x).2)
          habs_sub (abs_nonneg _) (by linarith)
      have hle := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_L
        Metric.isOpen_ball.measurableSet hbd_pt
      rw [setIntegral_const, smul_eq_mul] at hle
      dsimp only [K_L, Vρ]; linarith
    have hR_ub : ((C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Metric.ball x₀ ρ, v t x ^ 2) +
        (M_R * C_tail / stableLikeScale β α ((ρ - r) / 2)) *
          (∫ x in Metric.ball x₀ ρ, v t x) ≤ K_R := by
      have hv_m : Measurable (v t) :=
        ((((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).sub
          measurable_const).sub measurable_const).max measurable_const
      have hv1 : ∫ x in Metric.ball x₀ ρ, v t x ≤ (M_glob + ε) * Vρ := by
        have hv1_int : IntegrableOn (v t) (Metric.ball x₀ ρ) volume :=
          (integrableOn_const (C := M_glob + ε) measure_ball_lt_top.ne).mono'
            hv_m.aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (hv_le t ht x).1]; exact (hv_le t ht x).2)
        have hle := setIntegral_mono_on hv1_int
          (integrableOn_const measure_ball_lt_top.ne) Metric.isOpen_ball.measurableSet
          fun x _ ↦ (hv_le t ht x).2
        rw [setIntegral_const, smul_eq_mul] at hle; dsimp only [Vρ]; linarith
      have hv2 : ∫ x in Metric.ball x₀ ρ, v t x ^ 2 ≤ (M_glob + ε) ^ 2 * Vρ := by
        have hv2_int : IntegrableOn (fun x ↦ v t x ^ 2) (Metric.ball x₀ ρ) volume :=
          (integrableOn_const (C := (M_glob + ε) ^ 2) measure_ball_lt_top.ne).mono'
            (hv_m.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              exact pow_le_pow_left₀ (hv_le t ht x).1 (hv_le t ht x).2 2)
        have hle := setIntegral_mono_on hv2_int
          (integrableOn_const measure_ball_lt_top.ne) Metric.isOpen_ball.measurableSet
          fun x _ ↦ pow_le_pow_left₀ (hv_le t ht x).1 (hv_le t ht x).2 2
        rw [setIntegral_const, smul_eq_mul] at hle; dsimp only [Vρ]; linarith
      have hsc_pos := stableLikeScale_pos β α hstep_pos
      have hc1 : 0 ≤ (C_tail + C_cut) / stableLikeScale β α ((ρ - r) / 2) :=
        div_nonneg (by positivity) hsc_pos.le
      have hc2 : 0 ≤ M_R * C_tail / stableLikeScale β α ((ρ - r) / 2) :=
        div_nonneg (by positivity) hsc_pos.le
      dsimp only [K_R]
      linarith [mul_le_mul_of_nonneg_left hv2 hc1, mul_le_mul_of_nonneg_left hv1 hc2]
    linarith
  obtain ⟨K_E, hK_E⟩ := hE_bd
  let g_m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    η x * max (((Ioi (0 : ℝ) ×ˢ D).indicator fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovHeatKernel pD D s₀ x_star h q.1 q.2) (t, x) + ε -
      ((Ioi (t₀ / 2)).indicator H) t - k) 0
  have hH_ind_m : Measurable ((Ioi (t₀ / 2)).indicator H) := by
    have hcont_H : ContinuousOn H (Ioi (t₀ / 2)) := fun t ht ↦
      (hH_deriv_all t ht).continuousAt.continuousWithinAt
    refine measurable_of_isOpen fun V hV ↦ ?_
    have h1 : IsOpen (Ioi (t₀ / 2) ∩ H ⁻¹' V) :=
      hcont_H.isOpen_inter_preimage isOpen_Ioi hV
    by_cases h0 : (0 : ℝ) ∈ V
    · have hpre : ((Ioi (t₀ / 2)).indicator H) ⁻¹' V =
          (Ioi (t₀ / 2) ∩ H ⁻¹' V) ∪ (Ioi (t₀ / 2))ᶜ := by
        ext t
        by_cases ht : t ∈ Ioi (t₀ / 2)
        · simp only [mem_preimage, Set.indicator_of_mem ht, mem_union, mem_inter_iff,
            mem_compl_iff, ht, true_and, not_true_eq_false, or_false]
        · simp only [mem_preimage, Set.indicator_of_notMem ht, mem_union, mem_inter_iff,
            mem_compl_iff, ht, false_and, not_false_eq_true, or_true, h0]
      rw [hpre]; exact h1.measurableSet.union isOpen_Ioi.measurableSet.compl
    · have hpre : ((Ioi (t₀ / 2)).indicator H) ⁻¹' V = Ioi (t₀ / 2) ∩ H ⁻¹' V := by
        ext t
        by_cases ht : t ∈ Ioi (t₀ / 2)
        · simp only [mem_preimage, Set.indicator_of_mem ht, mem_inter_iff, ht, true_and]
        · simp only [mem_preimage, Set.indicator_of_notMem ht, mem_inter_iff, ht, false_and, h0]
      rw [hpre]; exact h1.measurableSet
  have hgm_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g_m p.1 p.2) :=
    (hη_lip.continuous.measurable.comp measurable_snd).mul
      (((((measurable_joint_steklovHeatKernel hsys hD hs₀ hh hx_star).add measurable_const).sub
        (hH_ind_m.comp measurable_fst)).sub measurable_const).max measurable_const)
  have hgm_eq : ∀ t ∈ Icc t₀ t₂, g_m t = g t := fun t ht ↦ by
    ext x
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
    have ht_half : t ∈ Ioi (t₀ / 2) := Set.mem_Ioi.mpr (by linarith [ht.1])
    dsimp only [g_m, g, v]
    rw [Set.indicator_of_mem ht_half]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem (⟨ht_pos, hx⟩ : (t, x) ∈ Ioi (0 : ℝ) ×ˢ D)]
    · have hnot : (t, x) ∉ Ioi (0 : ℝ) ×ˢ D := fun hm ↦ hx hm.2
      rw [Set.indicator_of_notMem hnot,
        steklovHeatKernel_eq_zero_of_notMem hpD hs₀ hh ht_pos hx]
  have hE_int_all : IntegrableOn (fun t ↦
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
      (Icc t₀ t₂) volume := by
    have hgm_int := integrableOn_dirichletForm_of_meas_bound hadm hgm_meas
      (fun t ht ↦ by
        rw [hgm_eq t ht]
        exact ⟨(hg_dom_all t ht).1,
          (hg_dom_all t ht).2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))⟩)
      (fun t ht ↦ by rw [hgm_eq t ht]; exact hK_E t ht)
    exact hgm_int.congr_fun (fun t ht ↦ by dsimp only; rw [hgm_eq t ht]) measurableSet_Icc
  refine ⟨fun t ht ↦ ⟨(hg_dom_all t ⟨ht₀₁.le.trans ht.1, ht.2⟩).1,
      (hg_dom_all t ⟨ht₀₁.le.trans ht.1, ht.2⟩).2.mono_set
        (Set.prod_mono (subset_univ _) (subset_univ _))⟩,
    hE_int_all.mono_set (Icc_subset_Icc_left ht₀₁.le), fun s hs ↦
    degiorgi_time_ibp_step hsys hC_tail hC_cut hD hrρ hρR hball hs₀ hh ht₀ ht₀₁ ht₁₂ hMR hx_star
      (hT_cont.mono fun t (ht : t ∈ Icc t₀ t₂) ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
      hH_deriv hpt_main hE_int_all hs⟩

end ProbabilityTheory
