/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.RieszWeakCompactness
public import PaperLib.Analysis.QuantitativeRectifiability.RieszKernelCalculus

/-!
# Kernel Convergence Under Weak-* ADR Limits

This module establishes moving-point convergence of the off-set Riesz field gradient
`rieszFieldGrad` and Riesz difference potential `rieszDiff` along weak-* / local-Hausdorff
limits of `n`-ADR measures, together with the Fatou limit theorem showing that vanishing
rescaled wide-shell Carleson energy forces `rieszFieldGrad n μ_inf w = 0` everywhere on
`E_infᶜ`.
-/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

public section

variable {n : ℕ}

private lemma norm_le_sum_abs_inner (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖v‖ ≤ ∑ a : Fin (n + 1), |⟪v, EuclideanSpace.basisFun (Fin (n + 1)) ℝ a⟫| := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hsq : ‖v‖ ^ 2 = ∑ a : Fin (n + 1), |⟪v, e a⟫| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : ⟪v, e a⟫ = v.ofLp a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [e, dotProduct, EuclideanSpace.basisFun_apply]
    rw [hc, Real.norm_eq_abs]
  have hle : ∑ a : Fin (n + 1), |⟪v, e a⟫| ^ 2 ≤ (∑ a : Fin (n + 1), |⟪v, e a⟫|) ^ 2 := by
    have hsum : ∀ s : Finset (Fin (n + 1)),
        ∑ a ∈ s, |⟪v, e a⟫| ^ 2 ≤ (∑ a ∈ s, |⟪v, e a⟫|) ^ 2 := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have hnn : 0 ≤ ∑ b ∈ s, |⟪v, e b⟫| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [abs_nonneg ⟪v, e a⟫]
    exact hsum Finset.univ
  have hsum_nn : 0 ≤ ∑ a : Fin (n + 1), |⟪v, e a⟫| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  nlinarith [norm_nonneg v]

private lemma opNorm_le_sum_abs_inner
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ‖L‖ ≤ ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
      |⟪L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ a),
        EuclideanSpace.basisFun (Fin (n + 1)) ℝ b⟫| := by
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine ContinuousLinearMap.opNorm_le_bound L
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  have hv_eq : v = ∑ a : Fin (n + 1), ⟪v, e a⟫ • e a := by
    simpa [real_inner_comm] using (e.sum_repr' v).symm
  have hcoord : ∀ a : Fin (n + 1), |⟪v, e a⟫| ≤ ‖v‖ := fun a ↦ by
    have he : ‖e a‖ = 1 := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 a
    calc |⟪v, e a⟫| ≤ ‖v‖ * ‖e a‖ := abs_real_inner_le_norm v (e a)
      _ = ‖v‖ := by rw [he, mul_one]
  calc ‖L v‖ ≤ ∑ b : Fin (n + 1), |⟪L v, e b⟫| := norm_le_sum_abs_inner (L v)
    _ ≤ ∑ b : Fin (n + 1), (∑ a : Fin (n + 1), |⟪L (e a), e b⟫|) * ‖v‖ := by
        refine Finset.sum_le_sum fun b _ ↦ ?_
        have hlin : ⟪L v, e b⟫ = ∑ a : Fin (n + 1), ⟪v, e a⟫ * ⟪L (e a), e b⟫ := by
          conv_lhs => rw [hv_eq]
          rw [map_sum, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_smul, real_inner_smul_left]
        rw [hlin, Finset.sum_mul]
        calc |∑ a : Fin (n + 1), ⟪v, e a⟫ * ⟪L (e a), e b⟫|
            ≤ ∑ a : Fin (n + 1), |⟪v, e a⟫ * ⟪L (e a), e b⟫| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a : Fin (n + 1), |⟪v, e a⟫| * |⟪L (e a), e b⟫| := by
              simp_rw [abs_mul]
          _ ≤ ∑ a : Fin (n + 1), |⟪L (e a), e b⟫| * ‖v‖ := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [mul_comm |⟪L (e a), e b⟫| ‖v‖]
              exact mul_le_mul_of_nonneg_right (hcoord a) (abs_nonneg _)
    _ = (∑ b : Fin (n + 1), ∑ a : Fin (n + 1), |⟪L (e a), e b⟫|) * ‖v‖ := by
        rw [← Finset.sum_mul]

/-- Moving-point convergence of `rieszFieldGrad` on `E_infᶜ` under a weak-* ADR limit. -/
theorem tendsto_rieszFieldGrad_of_weak_adr_limit {A : ℝ}
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ j, HasUpperGrowth n A (μ j)) (hcompl : ∀ j, μ j (E j)ᶜ = 0)
    {μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_inf : HasUpperGrowth n A μ_inf) (hE_inf_closed : IsClosed E_inf)
    (hcompl_inf : μ_inf E_infᶜ = 0)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ y, f y ∂μ j) atTop (𝓝 (∫ y, f y ∂μ_inf)))
    (hhaus : ∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E j) ∧
      E j ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf)
    {z : ℕ → EuclideanSpace ℝ (Fin (n + 1))} {z₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hz₀ : z₀ ∈ E_infᶜ) (hz_lim : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun j ↦ rieszFieldGrad n (μ j) (z j)) atTop (𝓝 (rieszFieldGrad n μ_inf z₀)) := by
  have hA : 0 < A := hμ_inf.1
  obtain ⟨δ₀, hδ₀, hball_sub⟩ := Metric.isOpen_iff.mp hE_inf_closed.isOpen_compl z₀ hz₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_tail : ℝ := ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * (2 * (2 : ℝ) ^ n * A / 4)
  set R_cut : ℝ := max (‖z₀‖ + δ₀ + 4) (6 * C_tail / ε + 1)
  have hR_pos : 0 < R_cut := by positivity
  have hR_big : ‖z₀‖ + δ₀ + 4 ≤ R_cut := le_max_left _ _
  have hR_tail : C_tail * R_cut⁻¹ < ε / 6 := by
    have hge : 6 * C_tail / ε + 1 ≤ R_cut := le_max_right _ _
    have hgt : 6 * C_tail / ε < R_cut := by linarith
    rw [div_lt_iff₀ hε] at hgt
    rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hR_pos]
    linarith
  let χ_out := radialCutoff (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut) R_cut
  let χ_in : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun y ↦ 1 - radialCutoff z₀ (δ₀ / 4) (δ₀ / 4) y
  have hχ_out_cont : Continuous χ_out := continuous_radialCutoff 0 (4 * R_cut) R_cut
  have hχ_in_cont : Continuous χ_in :=
    continuous_const.sub (continuous_radialCutoff z₀ (δ₀ / 4) (δ₀ / 4))
  let K_loc : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :=
    fun w y ↦ (χ_out y * χ_in y) • rieszKernelDeriv n (w - y)
  -- Continuity of `K_loc` on `closedBall z₀ (δ₀ / 8) × ℝ^{n+1}`
  have hK_cont_at : ∀ w ∈ Metric.closedBall z₀ (δ₀ / 8), ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
      ContinuousAt (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1)) ↦ K_loc p.1 p.2) (w, y) := by
    intro w hw y
    by_cases hy_near : dist y z₀ < δ₀ / 4
    · have hev : ∀ᶠ p in 𝓝 (w, y), K_loc p.1 p.2 = 0 := by
        have hopen : IsOpen {p : EuclideanSpace ℝ (Fin (n + 1)) ×
            EuclideanSpace ℝ (Fin (n + 1)) | dist p.2 z₀ < δ₀ / 4} :=
          isOpen_lt (continuous_snd.dist continuous_const) continuous_const
        filter_upwards [hopen.mem_nhds hy_near] with p hp
        dsimp only [K_loc, χ_in]
        rw [radialCutoff_eq_one_of_mem_closedBall (by positivity)
          (Metric.ball_subset_closedBall hp), sub_self, mul_zero, zero_smul]
      exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
    · push Not at hy_near
      have hne : w - y ≠ 0 := by
        intro h0
        have heq : w = y := sub_eq_zero.mp h0
        rw [Metric.mem_closedBall] at hw
        linarith [show dist y z₀ ≤ δ₀ / 8 by rwa [← heq]]
      have hsub_cont : ContinuousAt (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ p.1 - p.2) (w, y) :=
        (continuous_fst.sub continuous_snd).continuousAt
      have hkd : ContinuousAt (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ rieszKernelDeriv n (p.1 - p.2)) (w, y) :=
        ContinuousAt.comp (g := rieszKernelDeriv n)
          (continuousOn_rieszKernelDeriv.continuousAt
            (isOpen_compl_singleton.mem_nhds hne))
          hsub_cont
      exact ((hχ_out_cont.mul hχ_in_cont).comp continuous_snd).continuousAt.smul hkd
  have hK_w_cont : ∀ w ∈ Metric.closedBall z₀ (δ₀ / 8), Continuous (fun y ↦ K_loc w y) :=
    fun w hw ↦ continuous_iff_continuousAt.mpr fun y ↦
      (hK_cont_at w hw y).comp (continuous_const.prodMk continuous_id).continuousAt
  have hK_w_cs : ∀ w, HasCompactSupport (fun y ↦ K_loc w y) := fun w ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5 * R_cut)) fun y hy ↦ by
      by_contra hnot
      have hnotB : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut + R_cut) := by
        intro hb
        have h5 : 4 * R_cut + R_cut = 5 * R_cut := by ring
        rw [h5] at hb
        exact hnot (Metric.ball_subset_closedBall hb)
      apply hy
      dsimp only [K_loc, χ_out]
      rw [radialCutoff_eq_zero_of_notMem_ball hR_pos hnotB, zero_mul, zero_smul]
  -- Tail bound for any measure `ν` with `HasUpperGrowth n A ν` and `ν (ball z₀ (3δ₀/4)) = 0`
  have htail_approx : ∀ (ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      HasUpperGrowth n A ν →
      ν (Metric.ball z₀ (3 * δ₀ / 4)) = 0 →
      ∀ w ∈ Metric.closedBall z₀ (δ₀ / 8),
        ‖rieszFieldGrad n ν w - ∫ y, K_loc w y ∂ν‖ < ε / 6 := by
    intro ν hν hν_ball w hw
    have hw_ball_R : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R_cut := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - z₀) z₀
      linarith
    have hν_w_ball : ν (Metric.ball w (δ₀ / 2)) = 0 :=
      measure_mono_null (fun y hy ↦ by
        rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hw
        linarith [dist_triangle y w z₀]) hν_ball
    have hint1 : Integrable (fun y ↦ rieszKernelDeriv n (w - y)) ν :=
      integrable_rieszKernelDeriv_of_measure_ball_zero hν (by positivity) hν_w_ball
    let _ := hν.isLocallyFiniteMeasure
    have hint2 : Integrable (fun y ↦ K_loc w y) ν :=
      (hK_w_cont w hw).integrable_of_hasCompactSupport (hK_w_cs w)
    rw [rieszFieldGrad_def, ← integral_sub hint1 hint2]
    have hsub_ae : ∀ᵐ y ∂ν, rieszKernelDeriv n (w - y) - K_loc w y =
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
          (fun y ↦ (1 - χ_out y) • rieszKernelDeriv n (w - y)) y := by
      have hae_out : ∀ᵐ y ∂ν, y ∉ Metric.ball z₀ (3 * δ₀ / 4) :=
        compl_mem_ae_iff.mpr hν_ball
      filter_upwards [hae_out] with y hy
      have hχin1 : χ_in y = 1 := by
        dsimp only [χ_in]
        have hnotB : y ∉ Metric.ball z₀ (δ₀ / 4 + δ₀ / 4) := fun hb ↦ hy (by
          rw [Metric.mem_ball] at hb ⊢; linarith)
        rw [radialCutoff_eq_zero_of_notMem_ball (by positivity) hnotB, sub_zero]
      by_cases hy4 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut)
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy4)]
        dsimp only [K_loc, χ_out]
        rw [radialCutoff_eq_one_of_mem_closedBall hR_pos (Metric.ball_subset_closedBall hy4),
          hχin1, mul_one, one_smul, sub_self]
      · rw [Set.indicator_of_mem hy4]
        dsimp only [K_loc]
        rw [hχin1, mul_one, sub_smul, one_smul]
    rw [integral_congr_ae hsub_ae]
    have hle_tail : ‖∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
          (fun y ↦ (1 - χ_out y) • rieszKernelDeriv n (w - y)) y ∂ν‖ ≤
        C_tail * R_cut⁻¹ := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      calc ENNReal.ofReal ‖∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
              (4 * R_cut))ᶜ.indicator
              (fun y ↦ (1 - χ_out y) • rieszKernelDeriv n (w - y)) y ∂ν‖
          = ‖∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
              (fun y ↦ (1 - χ_out y) • rieszKernelDeriv n (w - y)) y ∂ν‖ₑ := ofReal_norm _
        _ ≤ ∫⁻ y, ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
              (fun y ↦ (1 - χ_out y) • rieszKernelDeriv n (w - y)) y‖ₑ ∂ν :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ,
              ‖(1 - χ_out y) • rieszKernelDeriv n (w - y)‖ₑ ∂ν := by
            rw [← lintegral_indicator measurableSet_ball.compl]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ <;>
              simp [hy]
        _ ≤ ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ,
              ENNReal.ofReal ((((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1)) *
                ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) ∂ν := by
            refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : 4 * R_cut ≤ ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ := by
              rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
              exact hy
            have hwR : ‖w‖ < R_cut := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball_R
            have hsep : (3 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ≤ ‖w - y‖ := by
              have htri : ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ≤ ‖w‖ + ‖w - y‖ := by
                rw [zero_sub, norm_neg]
                have h1 : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by
                  simpa [sub_add_cancel] using norm_add_le (y - w) w
                rw [norm_sub_rev] at h1; linarith
              linarith
            have hy_pos : 0 < ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ :=
              lt_of_lt_of_le (by positivity) h4
            have hwy_pos : 0 < ‖w - y‖ := lt_of_lt_of_le (by positivity) hsep
            have hwy_ne : w - y ≠ 0 := norm_pos_iff.mp hwy_pos
            have h1χ : ‖1 - χ_out y‖ ≤ 1 := by
              rw [Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ _ _ _))]
              linarith [radialCutoff_nonneg (0 : EuclideanSpace ℝ (Fin (n + 1)))
                (4 * R_cut) R_cut y]
            have hpow : ‖w - y‖ ^ (-(n : ℝ) - 1) ≤
                (4 / 3 : ℝ) ^ (n + 1) *
                  ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1) := by
              refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsep
                (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_eq ?_
              rw [Real.mul_rpow (by positivity) hy_pos.le]
              congr 1
              rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.rpow_natCast, ← inv_pow]
              norm_num
            calc ‖(1 - χ_out y) • rieszKernelDeriv n (w - y)‖
                = ‖1 - χ_out y‖ * ‖rieszKernelDeriv n (w - y)‖ := norm_smul _ _
              _ ≤ 1 * ‖rieszKernelDeriv n (w - y)‖ :=
                  mul_le_mul_of_nonneg_right h1χ (norm_nonneg _)
              _ = ‖rieszKernelDeriv n (w - y)‖ := one_mul _
              _ ≤ ((n : ℝ) + 2) * ‖w - y‖ ^ (-(n : ℝ) - 1) := norm_rieszKernelDeriv_le hwy_ne
              _ ≤ ((n : ℝ) + 2) * ((4 / 3 : ℝ) ^ (n + 1) *
                    ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) := by gcongr
              _ = (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1)) *
                    ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1) := by ring
        _ ≤ ENNReal.ofReal (C_tail * R_cut⁻¹) := by
            simp_rw [ENNReal.ofReal_mul
              (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1))]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine (mul_le_mul_right
              (setLIntegral_rpow_neg_succ_le hν 0 (by positivity)) _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [C_tail]; ring
    exact hle_tail.trans_lt hR_tail
  -- Uniform continuity of `K_loc` on `closedBall z₀ (δ₀ / 8) × closedBall 0 (5 * R_cut)`
  have hK_unif : UniformContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1)) ↦ K_loc p.1 p.2)
      (Metric.closedBall z₀ (δ₀ / 8) ×ˢ Metric.closedBall 0 (5 * R_cut)) :=
    ((isCompact_closedBall z₀ (δ₀ / 8)).prod
      (isCompact_closedBall 0 (5 * R_cut))).uniformContinuousOn_of_continuous fun ⟨w, y⟩ ⟨hw, _⟩ ↦
        (hK_cont_at w hw y).continuousWithinAt
  set M_ball : ℝ := A * (6 * R_cut) ^ n + 1
  have hM_pos : 0 < M_ball := by positivity
  obtain ⟨η_u, hη_u_pos, hη_u⟩ := Metric.uniformContinuousOn_iff.mp hK_unif (ε / (6 * M_ball))
    (by positivity)
  -- Coordinate-wise weak-* convergence for `∫ y, K_loc z₀ y ∂μ j`
  have hweak_op : Tendsto (fun j ↦ ∫ y, K_loc z₀ y ∂μ j) atTop (𝓝 (∫ y, K_loc z₀ y ∂μ_inf)) := by
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have hcoord : ∀ a b : Fin (n + 1),
        Tendsto (fun j ↦ ⟪(∫ y, K_loc z₀ y ∂μ j) (e a), e b⟫) atTop
          (𝓝 ⟪(∫ y, K_loc z₀ y ∂μ_inf) (e a), e b⟫) := fun a b ↦ by
      let φ : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ℝ :=
        (innerSL ℝ (e b)).comp (ContinuousLinearMap.apply ℝ _ (e a))
      let f_ab : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ φ (K_loc z₀ y)
      have hf_cont : Continuous f_ab :=
        φ.continuous.comp (hK_w_cont z₀ (Metric.mem_closedBall_self (by positivity)))
      have hf_cs : HasCompactSupport f_ab :=
        (hK_w_cs z₀).comp_left (map_zero φ)
      have hlim := hweak f_ab hf_cont hf_cs
      have hcomm : ∀ (ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
          HasUpperGrowth n A ν →
          ⟪(∫ y, K_loc z₀ y ∂ν) (e a), e b⟫ = ∫ y, f_ab y ∂ν := fun ν hν ↦ by
        let _ := hν.isLocallyFiniteMeasure
        have hint : Integrable (fun y ↦ K_loc z₀ y) ν :=
          (hK_w_cont z₀
            (Metric.mem_closedBall_self (by positivity))).integrable_of_hasCompactSupport
            (hK_w_cs z₀)
        have h1 := φ.integral_comp_comm hint
        have hφ_eq : ∀ L, φ L = ⟪L (e a), e b⟫ := fun L ↦ by
          dsimp only [φ]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
            innerSL_apply_apply, real_inner_comm]
        simpa [hφ_eq, f_ab] using h1.symm
      simpa only [hcomm (μ _) (hμ _), hcomm μ_inf hμ_inf] using hlim
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hpos_div : 0 < δ / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by positivity
    have hev_all : ∀ᶠ j in atTop, ∀ (b a : Fin (n + 1)),
        |⟪(∫ y, K_loc z₀ y ∂μ j) (e a), e b⟫ - ⟪(∫ y, K_loc z₀ y ∂μ_inf) (e a), e b⟫| <
          δ / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      have h1 : ∀ b : Fin (n + 1), ∀ a : Fin (n + 1), ∀ᶠ j in atTop,
          |⟪(∫ y, K_loc z₀ y ∂μ j) (e a), e b⟫ - ⟪(∫ y, K_loc z₀ y ∂μ_inf) (e a), e b⟫| <
            δ / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := fun b a ↦ by
        simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp (hcoord a b) _ hpos_div)
      exact (Filter.eventually_all.mpr fun b ↦ Filter.eventually_all.mpr fun a ↦ h1 b a)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    have hop := opNorm_le_sum_abs_inner ((∫ y, K_loc z₀ y ∂μ j) - ∫ y, K_loc z₀ y ∂μ_inf)
    refine hop.trans_lt ?_
    have hlt : ∑ b : Fin (n + 1), ∑ a : Fin (n + 1),
          |⟪((∫ y, K_loc z₀ y ∂μ j) - ∫ y, K_loc z₀ y ∂μ_inf) (e a), e b⟫| <
        ∑ _b : Fin (n + 1), ∑ _a : Fin (n + 1),
          (δ / (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun b _ ↦
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ ?_
      rw [sub_apply, inner_sub_left]
      exact hN j hj b a
    refine hlt.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- Combine all four `ε / 6` bounds
  have hdisj_ev : ∀ᶠ j in atTop,
      z j ∈ Metric.ball z₀ (min (δ₀ / 8) η_u) ∧ Metric.ball z₀ (3 * δ₀ / 4) ∩ E j = ∅ := by
    have h1 := hz_lim.eventually
      (Metric.ball_mem_nhds z₀ (lt_min (by positivity : (0 : ℝ) < δ₀ / 8) hη_u_pos))
    have h2 := hhaus (‖z₀‖ + δ₀ + 1) (by positivity) (δ₀ / 4) (by positivity)
    filter_upwards [h1, h2] with j hj1 ⟨_, hj2⟩
    refine ⟨hj1, Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyB, hyE⟩ ↦ ?_⟩
    have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (‖z₀‖ + δ₀ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hd : dist y z₀ < 3 * δ₀ / 4 := Metric.mem_ball.mp hyB
      have htri : ‖y‖ ≤ ‖y - z₀‖ + ‖z₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (y - z₀) z₀
      rw [dist_eq_norm] at hd; linarith
    obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hj2 ⟨hyE, hy_cb⟩)
    have hw_in : w ∈ Metric.ball z₀ δ₀ := by
      rw [Metric.mem_ball] at hyB ⊢; linarith [dist_triangle_left w z₀ y]
    exact hball_sub hw_in hwE
  have hweak_ev : ∀ᶠ j in atTop, ‖(∫ y, K_loc z₀ y ∂μ j) - ∫ y, K_loc z₀ y ∂μ_inf‖ < ε / 3 := by
    simpa [dist_eq_norm] using Metric.tendsto_atTop.mp hweak_op (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdisj_ev.and hweak_ev)
  refine ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨⟨hzj_ball, hdisj_j⟩, hweak_j⟩ := hN j hj
  have hzj_cb : z j ∈ Metric.closedBall z₀ (δ₀ / 8) :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hzj_ball)
  have hμj_null : μ j (Metric.ball z₀ (3 * δ₀ / 4)) = 0 :=
    measure_mono_null (show Metric.ball z₀ (3 * δ₀ / 4) ⊆ (E j)ᶜ from
      fun y hy hyE ↦ Set.eq_empty_iff_forall_notMem.mp hdisj_j y ⟨hy, hyE⟩)
      (hcompl j)
  have hμinf_null : μ_inf (Metric.ball z₀ (3 * δ₀ / 4)) = 0 :=
    measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball_sub) hcompl_inf
  have htail_j := htail_approx (μ j) (hμ j) hμj_null (z j) hzj_cb
  have htail_inf := htail_approx μ_inf hμ_inf hμinf_null z₀
    (Metric.mem_closedBall_self (by positivity))
  -- Moving-point bound `‖∫ K_loc (z j) - ∫ K_loc z₀‖ ≤ ε / 6`
  have hmove_j : ‖(∫ y, K_loc (z j) y ∂μ j) - ∫ y, K_loc z₀ y ∂μ j‖ ≤ ε / 6 := by
    let _ := (hμ j).isLocallyFiniteMeasure
    have hi1 : Integrable (fun y ↦ K_loc (z j) y) (μ j) :=
      (hK_w_cont (z j) hzj_cb).integrable_of_hasCompactSupport (hK_w_cs (z j))
    have hi2 : Integrable (fun y ↦ K_loc z₀ y) (μ j) :=
      (hK_w_cont z₀ (Metric.mem_closedBall_self (by positivity))).integrable_of_hasCompactSupport
        (hK_w_cs z₀)
    rw [← integral_sub hi1 hi2]
    have hpt : ∀ y, ‖K_loc (z j) y - K_loc z₀ y‖ ≤
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (6 * R_cut)).indicator
          (fun _ ↦ ε / (6 * M_ball)) y := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (5 * R_cut)
      · have hy6 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (6 * R_cut) :=
          Metric.closedBall_subset_ball (by linarith) hy
        rw [Set.indicator_of_mem hy6]
        have hd_p : dist (z j, y) (z₀, y) < η_u := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact lt_of_lt_of_le (Metric.mem_ball.mp hzj_ball) (min_le_right _ _)
        rw [← dist_eq_norm]
        exact (hη_u (z j, y) ⟨hzj_cb, hy⟩ (z₀, y)
          ⟨Metric.mem_closedBall_self (by positivity), hy⟩ hd_p).le
      · have hnotB : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut + R_cut) := by
          intro hb
          have h5 : 4 * R_cut + R_cut = 5 * R_cut := by ring
          rw [h5] at hb
          exact hy (Metric.ball_subset_closedBall hb)
        have h0 : ∀ w, K_loc w y = 0 := fun w ↦ by
          dsimp only [K_loc, χ_out]
          rw [radialCutoff_eq_zero_of_notMem_ball hR_pos hnotB, zero_mul, zero_smul]
        rw [h0, h0, sub_self, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
    have hmeas_lt : μ j (Metric.ball 0 (6 * R_cut)) < ⊤ :=
      ((hμ j).2 0 (6 * R_cut) (by positivity)).trans_lt ENNReal.ofReal_lt_top
    have hint_dom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
        (6 * R_cut)).indicator (fun _ ↦ ε / (6 * M_ball))) (μ j) :=
      (integrableOn_const (hs := hmeas_lt.ne)).integrable_indicator measurableSet_ball
    calc ‖∫ y, (K_loc (z j) y - K_loc z₀ y) ∂μ j‖
        ≤ ∫ y, ‖K_loc (z j) y - K_loc z₀ y‖ ∂μ j := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (6 * R_cut)).indicator
            (fun _ ↦ ε / (6 * M_ball)) y ∂μ j :=
          integral_mono (hi1.sub hi2).norm hint_dom hpt
      _ = (μ j).real (Metric.ball 0 (6 * R_cut)) * (ε / (6 * M_ball)) := by
          rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
      _ ≤ M_ball * (ε / (6 * M_ball)) := by
          have hreal : (μ j).real (Metric.ball 0 (6 * R_cut)) ≤ A * (6 * R_cut) ^ n := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              ((hμ j).2 0 (6 * R_cut) (by positivity))
            rwa [ENNReal.toReal_ofReal (by positivity)] at h1
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 6 := by field_simp [hM_pos.ne']
  rw [dist_eq_norm]
  have hdecomp : rieszFieldGrad n (μ j) (z j) - rieszFieldGrad n μ_inf z₀ =
      (rieszFieldGrad n (μ j) (z j) - ∫ y, K_loc (z j) y ∂μ j) +
      ((∫ y, K_loc (z j) y ∂μ j) - ∫ y, K_loc z₀ y ∂μ j) +
      ((∫ y, K_loc z₀ y ∂μ j) - ∫ y, K_loc z₀ y ∂μ_inf) -
      (rieszFieldGrad n μ_inf z₀ - ∫ y, K_loc z₀ y ∂μ_inf) := by abel
  rw [hdecomp]
  have htri1 := norm_sub_le ((rieszFieldGrad n (μ j) (z j) - ∫ y, K_loc (z j) y ∂μ j) +
      ((∫ y, K_loc (z j) y ∂μ j) - ∫ y, K_loc z₀ y ∂μ j) +
      ((∫ y, K_loc z₀ y ∂μ j) - ∫ y, K_loc z₀ y ∂μ_inf))
    (rieszFieldGrad n μ_inf z₀ - ∫ y, K_loc z₀ y ∂μ_inf)
  have htri2 := norm_add_le ((rieszFieldGrad n (μ j) (z j) - ∫ y, K_loc (z j) y ∂μ j) +
      ((∫ y, K_loc (z j) y ∂μ j) - ∫ y, K_loc z₀ y ∂μ j))
    ((∫ y, K_loc z₀ y ∂μ j) - ∫ y, K_loc z₀ y ∂μ_inf)
  have htri3 := norm_add_le (rieszFieldGrad n (μ j) (z j) - ∫ y, K_loc (z j) y ∂μ j)
    ((∫ y, K_loc (z j) y ∂μ j) - ∫ y, K_loc z₀ y ∂μ j)
  linarith

/-- Moving-point convergence of `rieszDiff` on `E_infᶜ × E_infᶜ` under a weak-* ADR limit. -/
theorem tendsto_rieszDiff_of_weak_adr_limit {A : ℝ}
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ j, HasUpperGrowth n A (μ j)) (hcompl : ∀ j, μ j (E j)ᶜ = 0)
    {μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_inf : HasUpperGrowth n A μ_inf) (hE_inf_closed : IsClosed E_inf)
    (hcompl_inf : μ_inf E_infᶜ = 0)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ y, f y ∂μ j) atTop (𝓝 (∫ y, f y ∂μ_inf)))
    (hhaus : ∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E j) ∧
      E j ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf)
    {p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    {q₁ q₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hq₁ : q₁ ∈ E_infᶜ) (hq₂ : q₂ ∈ E_infᶜ)
    (hp₁_lim : Tendsto p₁ atTop (𝓝 q₁)) (hp₂_lim : Tendsto p₂ atTop (𝓝 q₂)) :
    Tendsto (fun j ↦ rieszDiff n (μ j) (p₁ j) (p₂ j)) atTop (𝓝 (rieszDiff n μ_inf q₁ q₂)) := by
  have hA : 0 < A := hμ_inf.1
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hE_inf_closed.isOpen_compl q₁ hq₁
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hE_inf_closed.isOpen_compl q₂ hq₂
  set δ₀ : ℝ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hball₁' : Metric.ball q₁ δ₀ ⊆ E_infᶜ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hball₂' : Metric.ball q₂ δ₀ ⊆ E_infᶜ :=
    (Metric.ball_subset_ball (min_le_right _ _)).trans hball₂
  rw [Metric.tendsto_atTop]
  intro ε hε
  set D_sep : ℝ := ‖q₁ - q₂‖ + δ₀
  have hD_pos : 0 < D_sep := by positivity
  set C_tail : ℝ := ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * D_sep * (2 * (2 : ℝ) ^ n * A / 4)
  set R_cut : ℝ := max (max ‖q₁‖ ‖q₂‖ + δ₀ + 4) (6 * C_tail / ε + 1)
  have hR_pos : 0 < R_cut := by positivity
  have hR_big : max ‖q₁‖ ‖q₂‖ + δ₀ + 4 ≤ R_cut := le_max_left _ _
  have hR_tail : C_tail * R_cut⁻¹ < ε / 6 := by
    have hgt : 6 * C_tail / ε < R_cut := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    rw [div_lt_iff₀ hε] at hgt
    rw [mul_comm, ← div_eq_inv_mul, div_lt_iff₀ hR_pos]
    linarith
  let χ_out := radialCutoff (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut) R_cut
  let χ_in : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦
    (1 - radialCutoff q₁ (δ₀ / 4) (δ₀ / 4) y) * (1 - radialCutoff q₂ (δ₀ / 4) (δ₀ / 4) y)
  have hχ_out_cont : Continuous χ_out := continuous_radialCutoff 0 (4 * R_cut) R_cut
  have hχ_in_cont : Continuous χ_in :=
    (continuous_const.sub (continuous_radialCutoff q₁ (δ₀ / 4) (δ₀ / 4))).mul
      (continuous_const.sub (continuous_radialCutoff q₂ (δ₀ / 4) (δ₀ / 4)))
  let D_loc : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) →
      EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun w y ↦ (χ_out y * χ_in y) • (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))
  have hcont_K : ContinuousOn (rieszLayerKernel n)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    (continuous_norm.continuousOn.rpow_const fun z hz ↦ Or.inl (norm_ne_zero_iff.mpr hz)).smul
      continuousOn_id
  have hD_cont_at : ∀ w ∈ Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8),
      ∀ y : EuclideanSpace ℝ (Fin (n + 1)),
        ContinuousAt (fun p : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
          EuclideanSpace ℝ (Fin (n + 1)) ↦ D_loc p.1 p.2) (w, y) := by
    intro w ⟨hw1, hw2⟩ y
    by_cases hy_near : dist y q₁ < δ₀ / 4 ∨ dist y q₂ < δ₀ / 4
    · have hev : ∀ᶠ p in 𝓝 (w, y), D_loc p.1 p.2 = 0 := by
        rcases hy_near with h1 | h2
        · have hopen : IsOpen {p : (EuclideanSpace ℝ (Fin (n + 1)) ×
              EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) |
              dist p.2 q₁ < δ₀ / 4} :=
            isOpen_lt (continuous_snd.dist continuous_const) continuous_const
          filter_upwards [hopen.mem_nhds h1] with p hp
          dsimp only [D_loc, χ_in]
          rw [radialCutoff_eq_one_of_mem_closedBall (by positivity)
            (Metric.ball_subset_closedBall hp), sub_self, zero_mul, mul_zero, zero_smul]
        · have hopen : IsOpen {p : (EuclideanSpace ℝ (Fin (n + 1)) ×
              EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) |
              dist p.2 q₂ < δ₀ / 4} :=
            isOpen_lt (continuous_snd.dist continuous_const) continuous_const
          filter_upwards [hopen.mem_nhds h2] with p hp
          dsimp only [D_loc, χ_in]
          rw [radialCutoff_eq_one_of_mem_closedBall (by positivity)
            (Metric.ball_subset_closedBall hp), sub_self, mul_zero, mul_zero, zero_smul]
      exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
    · push Not at hy_near
      have hne1 : w.1 - y ≠ 0 := by
        intro h0; have heq := sub_eq_zero.mp h0; rw [Metric.mem_closedBall] at hw1
        linarith [show dist y q₁ ≤ δ₀ / 8 by rwa [← heq]]
      have hne2 : w.2 - y ≠ 0 := by
        intro h0; have heq := sub_eq_zero.mp h0; rw [Metric.mem_closedBall] at hw2
        linarith [show dist y q₂ ≤ δ₀ / 8 by rwa [← heq]]
      have hsub1 : ContinuousAt (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          p.1.1 - p.2) (w, y) :=
        ((continuous_fst.comp continuous_fst).sub continuous_snd).continuousAt
      have hsub2 : ContinuousAt (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          p.1.2 - p.2) (w, y) :=
        ((continuous_snd.comp continuous_fst).sub continuous_snd).continuousAt
      have hk1 : ContinuousAt (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          rieszLayerKernel n (p.1.1 - p.2)) (w, y) :=
        ContinuousAt.comp (g := rieszLayerKernel n)
          (hcont_K.continuousAt (isOpen_compl_singleton.mem_nhds hne1)) hsub1
      have hk2 : ContinuousAt (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
          EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) ↦
          rieszLayerKernel n (p.1.2 - p.2)) (w, y) :=
        ContinuousAt.comp (g := rieszLayerKernel n)
          (hcont_K.continuousAt (isOpen_compl_singleton.mem_nhds hne2)) hsub2
      exact ((hχ_out_cont.mul hχ_in_cont).comp continuous_snd).continuousAt.smul (hk1.sub hk2)
  have hD_w_cont : ∀ w ∈ Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8),
      Continuous (fun y ↦ D_loc w y) := fun w hw ↦
    continuous_iff_continuousAt.mpr fun y ↦
      (hD_cont_at w hw y).comp (continuous_const.prodMk continuous_id).continuousAt
  have hD_w_cs : ∀ w, HasCompactSupport (fun y ↦ D_loc w y) := fun w ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5 * R_cut)) fun y hy ↦ by
      by_contra hnot
      have hnotB : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut + R_cut) := by
        intro hb
        have h5 : 4 * R_cut + R_cut = 5 * R_cut := by ring
        rw [h5] at hb
        exact hnot (Metric.ball_subset_closedBall hb)
      apply hy
      dsimp only [D_loc, χ_out]
      rw [radialCutoff_eq_zero_of_notMem_ball hR_pos hnotB, zero_mul, zero_smul]
  -- Tail approximation bound
  have htail_approx : ∀ (ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
      HasUpperGrowth n A ν →
      ν (Metric.ball q₁ (3 * δ₀ / 4)) = 0 →
      ν (Metric.ball q₂ (3 * δ₀ / 4)) = 0 →
      ∀ w ∈ Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8),
        ‖rieszDiff n ν w.1 w.2 - ∫ y, D_loc w y ∂ν‖ < ε / 6 := by
    intro ν hν hν1 hν2 w ⟨hw1, hw2⟩
    have hw1_R : ‖w.1‖ < R_cut := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw1
      have htri : ‖w.1‖ ≤ ‖w.1 - q₁‖ + ‖q₁‖ := by
        simpa [sub_add_cancel] using norm_add_le (w.1 - q₁) q₁
      linarith [le_max_left ‖q₁‖ ‖q₂‖]
    have hw2_R : ‖w.2‖ < R_cut := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw2
      have htri : ‖w.2‖ ≤ ‖w.2 - q₂‖ + ‖q₂‖ := by
        simpa [sub_add_cancel] using norm_add_le (w.2 - q₂) q₂
      linarith [le_max_right ‖q₁‖ ‖q₂‖]
    have hdiff_le : ‖w.1 - w.2‖ ≤ D_sep := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw1 hw2
      have h1 : w.1 - w.2 = (w.1 - q₁) + (q₁ - q₂) - (w.2 - q₂) := by abel
      rw [h1]
      have htri1 := norm_sub_le ((w.1 - q₁) + (q₁ - q₂)) (w.2 - q₂)
      have htri2 := norm_add_le (w.1 - q₁) (q₁ - q₂)
      dsimp only [D_sep]; linarith
    have hν_w1 : ν (Metric.ball w.1 (δ₀ / 2)) = 0 :=
      measure_mono_null (fun y hy ↦ by
        rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hw1
        linarith [dist_triangle y w.1 q₁]) hν1
    have hν_w2 : ν (Metric.ball w.2 (δ₀ / 2)) = 0 :=
      measure_mono_null (fun y hy ↦ by
        rw [Metric.mem_ball] at hy ⊢; rw [Metric.mem_closedBall] at hw2
        linarith [dist_triangle y w.2 q₂]) hν2
    have hint1 :
        Integrable (fun y ↦ rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y)) ν :=
      integrable_rieszDiff_of_measure_ball_zero hν (by positivity) hν_w1 hν_w2
    let _ := hν.isLocallyFiniteMeasure
    have hint2 : Integrable (fun y ↦ D_loc w y) ν :=
      (hD_w_cont w ⟨hw1, hw2⟩).integrable_of_hasCompactSupport (hD_w_cs w)
    rw [rieszDiff_def, ← integral_sub hint1 hint2]
    have hsub_ae : ∀ᵐ y ∂ν,
        (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y)) - D_loc w y =
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
            (fun y ↦ (1 - χ_out y) •
              (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))) y := by
      have hae1 : ∀ᵐ y ∂ν, y ∉ Metric.ball q₁ (3 * δ₀ / 4) := compl_mem_ae_iff.mpr hν1
      have hae2 : ∀ᵐ y ∂ν, y ∉ Metric.ball q₂ (3 * δ₀ / 4) := compl_mem_ae_iff.mpr hν2
      filter_upwards [hae1, hae2] with y hy1 hy2
      have hχin1 : χ_in y = 1 := by
        dsimp only [χ_in]
        have hn1 : y ∉ Metric.ball q₁ (δ₀ / 4 + δ₀ / 4) := fun hb ↦ hy1 (by
          rw [Metric.mem_ball] at hb ⊢; linarith)
        have hn2 : y ∉ Metric.ball q₂ (δ₀ / 4 + δ₀ / 4) := fun hb ↦ hy2 (by
          rw [Metric.mem_ball] at hb ⊢; linarith)
        rw [radialCutoff_eq_zero_of_notMem_ball (by positivity) hn1,
          radialCutoff_eq_zero_of_notMem_ball (by positivity) hn2]; ring
      by_cases hy4 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut)
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy4)]
        dsimp only [D_loc, χ_out]
        rw [radialCutoff_eq_one_of_mem_closedBall hR_pos (Metric.ball_subset_closedBall hy4),
          hχin1, mul_one, one_smul, sub_self]
      · rw [Set.indicator_of_mem hy4]
        dsimp only [D_loc]
        rw [hχin1, mul_one, sub_smul, one_smul]
    rw [integral_congr_ae hsub_ae]
    have hle_tail : ‖∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
          (fun y ↦ (1 - χ_out y) •
            (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))) y ∂ν‖ ≤
        C_tail * R_cut⁻¹ := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
      calc ENNReal.ofReal ‖∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
              (4 * R_cut))ᶜ.indicator (fun y ↦ (1 - χ_out y) •
                (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))) y ∂ν‖
          = ‖∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
              (fun y ↦ (1 - χ_out y) •
                (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))) y ∂ν‖ₑ :=
            ofReal_norm _
        _ ≤ ∫⁻ y, ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ.indicator
              (fun y ↦ (1 - χ_out y) •
                (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))) y‖ₑ ∂ν :=
            eNorm_integral_le_lintegral_eNorm _
        _ = ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ,
              ‖(1 - χ_out y) •
                (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))‖ₑ ∂ν := by
            rw [← lintegral_indicator measurableSet_ball.compl]
            refine lintegral_congr fun y ↦ ?_
            by_cases hy : y ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ <;>
              simp [hy]
        _ ≤ ∫⁻ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut))ᶜ,
              ENNReal.ofReal ((((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * D_sep) *
                ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) ∂ν := by
            refine setLIntegral_mono' measurableSet_ball.compl fun y hy ↦ ?_
            rw [← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            have h4 : 4 * R_cut ≤ ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ := by
              rw [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_comm, dist_eq_norm] at hy
              exact hy
            have hy_pos : 0 < ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ :=
              lt_of_lt_of_le (by positivity) h4
            have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
                (3 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ≤
                  ‖((1 - t) • w.2 + t • w.1) - y‖ := fun t ⟨ht0, ht1⟩ ↦ by
              have hzn : ‖(1 - t) • w.2 + t • w.1‖ < R_cut := by
                calc ‖(1 - t) • w.2 + t • w.1‖
                    ≤ ‖(1 - t) • w.2‖ + ‖t • w.1‖ := norm_add_le _ _
                  _ = (1 - t) * ‖w.2‖ + t * ‖w.1‖ := by
                      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                        Real.norm_of_nonneg ht0]
                  _ < (1 - t) * R_cut + t * R_cut := by
                      rcases eq_or_lt_of_le ht0 with rfl | ht0'
                      · simpa using hw2_R
                      · have h1 : (1 - t) * ‖w.2‖ ≤ (1 - t) * R_cut :=
                          mul_le_mul_of_nonneg_left hw2_R.le (by linarith)
                        have h2 : t * ‖w.1‖ < t * R_cut := mul_lt_mul_of_pos_left hw1_R ht0'
                        linarith
                  _ = R_cut := by ring
              have htri : ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ≤
                  ‖(1 - t) • w.2 + t • w.1‖ + ‖((1 - t) • w.2 + t • w.1) - y‖ := by
                rw [zero_sub, norm_neg]
                have h1 : ‖y‖ ≤ ‖y - ((1 - t) • w.2 + t • w.1)‖ + ‖(1 - t) • w.2 + t • w.1‖ := by
                  simpa [sub_add_cancel] using
                    norm_add_le (y - ((1 - t) • w.2 + t • w.1)) ((1 - t) • w.2 + t • w.1)
                rw [norm_sub_rev] at h1; linarith
              linarith
            have hmv := norm_rieszLayerKernel_sub_le_of_segment_dist (n := n)
              (by positivity : 0 < (3 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖) hseg
            have h1χ : ‖1 - χ_out y‖ ≤ 1 := by
              rw [Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ _ _ _))]
              linarith [radialCutoff_nonneg (0 : EuclideanSpace ℝ (Fin (n + 1)))
                (4 * R_cut) R_cut y]
            have hpow :
                ((3 / 4 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖) ^ (-(n : ℝ) - 1) =
                (4 / 3 : ℝ) ^ (n + 1) *
                  ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1) := by
              rw [Real.mul_rpow (by positivity) hy_pos.le]
              congr 1
              rw [show -(n : ℝ) - 1 = -((n + 1 : ℕ) : ℝ) by push_cast; ring,
                Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 4), Real.rpow_natCast, ← inv_pow]
              norm_num
            rw [hpow] at hmv
            calc ‖(1 - χ_out y) •
                    (rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y))‖
                = ‖1 - χ_out y‖ *
                    ‖rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y)‖ := norm_smul _ _
              _ ≤ 1 * ‖rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y)‖ :=
                  mul_le_mul_of_nonneg_right h1χ (norm_nonneg _)
              _ = ‖rieszLayerKernel n (w.1 - y) - rieszLayerKernel n (w.2 - y)‖ := one_mul _
              _ ≤ ((n : ℝ) + 2) * ((4 / 3 : ℝ) ^ (n + 1) *
                    ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) * ‖w.1 - w.2‖ :=
                  hmv
              _ ≤ ((n : ℝ) + 2) * ((4 / 3 : ℝ) ^ (n + 1) *
                    ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1)) * D_sep := by
                  gcongr
              _ = (((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * D_sep) *
                    ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) - y‖ ^ (-(n : ℝ) - 1) := by ring
        _ ≤ ENNReal.ofReal (C_tail * R_cut⁻¹) := by
            simp_rw [ENNReal.ofReal_mul
              (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 2) * (4 / 3 : ℝ) ^ (n + 1) * D_sep)]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine (mul_le_mul_right
              (setLIntegral_rpow_neg_succ_le hν 0 (by positivity)) _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [C_tail]; ring
    exact hle_tail.trans_lt hR_tail
  -- Uniform continuity of `D_loc` on the compact product ball
  have hD_unif : UniformContinuousOn (fun p : (EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) × EuclideanSpace ℝ (Fin (n + 1)) ↦ D_loc p.1 p.2)
      ((Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8)) ×ˢ
        Metric.closedBall 0 (5 * R_cut)) :=
    (((isCompact_closedBall q₁ (δ₀ / 8)).prod (isCompact_closedBall q₂ (δ₀ / 8))).prod
      (isCompact_closedBall 0 (5 * R_cut))).uniformContinuousOn_of_continuous fun ⟨w, y⟩ ⟨hw, _⟩ ↦
        (hD_cont_at w hw y).continuousWithinAt
  set M_ball : ℝ := A * (6 * R_cut) ^ n + 1
  have hM_pos : 0 < M_ball := by positivity
  obtain ⟨η_u, hη_u_pos, hη_u⟩ := Metric.uniformContinuousOn_iff.mp hD_unif (ε / (6 * M_ball))
    (by positivity)
  -- Coordinate-wise weak-* convergence for `∫ y, D_loc (q₁, q₂) y ∂μ j`
  have hweak_vec : Tendsto (fun j ↦ ∫ y, D_loc (q₁, q₂) y ∂μ j) atTop
      (𝓝 (∫ y, D_loc (q₁, q₂) y ∂μ_inf)) := by
    let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
    have hq_mem : (q₁, q₂) ∈ Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8) :=
      ⟨Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩
    have hcoord : ∀ a : Fin (n + 1),
        Tendsto (fun j ↦ ⟪∫ y, D_loc (q₁, q₂) y ∂μ j, e a⟫) atTop
          (𝓝 ⟪∫ y, D_loc (q₁, q₂) y ∂μ_inf, e a⟫) := fun a ↦ by
      let φ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ := innerSL ℝ (e a)
      let f_a : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun y ↦ φ (D_loc (q₁, q₂) y)
      have hf_cont : Continuous f_a := φ.continuous.comp (hD_w_cont (q₁, q₂) hq_mem)
      have hf_cs : HasCompactSupport f_a := (hD_w_cs (q₁, q₂)).comp_left (map_zero φ)
      have hcomm : ∀ (ν : Measure (EuclideanSpace ℝ (Fin (n + 1)))),
          HasUpperGrowth n A ν →
          ⟪∫ y, D_loc (q₁, q₂) y ∂ν, e a⟫ = ∫ y, f_a y ∂ν := fun ν hν ↦ by
        let _ := hν.isLocallyFiniteMeasure
        have hint : Integrable (fun y ↦ D_loc (q₁, q₂) y) ν :=
          (hD_w_cont (q₁, q₂) hq_mem).integrable_of_hasCompactSupport (hD_w_cs (q₁, q₂))
        have h1 := φ.integral_comp_comm hint
        have hφ_eq : ∀ v, φ v = ⟪v, e a⟫ := fun v ↦ by
          dsimp only [φ]; rw [innerSL_apply_apply, real_inner_comm]
        simpa [hφ_eq, f_a] using h1.symm
      simpa only [hcomm (μ _) (hμ _), hcomm μ_inf hμ_inf] using hweak f_a hf_cont hf_cs
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hpos_div : 0 < δ / ((n + 1 : ℕ) : ℝ) := by positivity
    have hev_all : ∀ᶠ j in atTop, ∀ a : Fin (n + 1),
        |⟪∫ y, D_loc (q₁, q₂) y ∂μ j, e a⟫ - ⟪∫ y, D_loc (q₁, q₂) y ∂μ_inf, e a⟫| <
          δ / ((n + 1 : ℕ) : ℝ) :=
      Filter.eventually_all.mpr fun a ↦ by
        simpa [Real.dist_eq] using Metric.tendsto_atTop.mp (hcoord a) _ hpos_div
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨N, fun j hj ↦ ?_⟩
    rw [dist_eq_norm]
    refine (norm_le_sum_abs_inner _).trans_lt ?_
    have hlt : ∑ a : Fin (n + 1),
          |⟪(∫ y, D_loc (q₁, q₂) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ_inf, e a⟫| <
        ∑ _a : Fin (n + 1), (δ / ((n + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ ?_
      rw [inner_sub_left]; exact hN j hj a
    refine hlt.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- Combine all four `ε / 6` bounds
  have hdisj_ev : ∀ᶠ j in atTop,
      p₁ j ∈ Metric.ball q₁ (min (δ₀ / 8) η_u) ∧
      p₂ j ∈ Metric.ball q₂ (min (δ₀ / 8) η_u) ∧
      Metric.ball q₁ (3 * δ₀ / 4) ∩ E j = ∅ ∧
      Metric.ball q₂ (3 * δ₀ / 4) ∩ E j = ∅ := by
    have h1 := hp₁_lim.eventually
      (Metric.ball_mem_nhds q₁ (lt_min (by positivity : (0 : ℝ) < δ₀ / 8) hη_u_pos))
    have h2 := hp₂_lim.eventually
      (Metric.ball_mem_nhds q₂ (lt_min (by positivity : (0 : ℝ) < δ₀ / 8) hη_u_pos))
    have h3 := hhaus (max ‖q₁‖ ‖q₂‖ + δ₀ + 1) (by positivity) (δ₀ / 4) (by positivity)
    filter_upwards [h1, h2, h3] with j hj1 hj2 ⟨_, hj3⟩
    have haux : ∀ (q : EuclideanSpace ℝ (Fin (n + 1))),
        Metric.ball q δ₀ ⊆ E_infᶜ → ‖q‖ ≤ max ‖q₁‖ ‖q₂‖ →
        Metric.ball q (3 * δ₀ / 4) ∩ E j = ∅ := fun q hqb hqn ↦
      Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyB, hyE⟩ ↦ by
        have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
            (max ‖q₁‖ ‖q₂‖ + δ₀ + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hd : dist y q < 3 * δ₀ / 4 := Metric.mem_ball.mp hyB
          have htri : ‖y‖ ≤ ‖y - q‖ + ‖q‖ := by
            simpa [sub_add_cancel] using norm_add_le (y - q) q
          rw [dist_eq_norm] at hd; linarith
        obtain ⟨w, hwE, hwy⟩ := Metric.mem_thickening_iff.mp (hj3 ⟨hyE, hy_cb⟩)
        have hw_in : w ∈ Metric.ball q δ₀ := by
          rw [Metric.mem_ball] at hyB ⊢; linarith [dist_triangle_left w q y]
        exact hqb hw_in hwE
    exact ⟨hj1, hj2, haux q₁ hball₁' (le_max_left _ _), haux q₂ hball₂' (le_max_right _ _)⟩
  have hweak_ev : ∀ᶠ j in atTop,
      ‖(∫ y, D_loc (q₁, q₂) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ_inf‖ < ε / 3 := by
    simpa [dist_eq_norm] using Metric.tendsto_atTop.mp hweak_vec (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hdisj_ev.and hweak_ev)
  refine ⟨N, fun j hj ↦ ?_⟩
  obtain ⟨⟨hp1_b, hp2_b, hdisj1, hdisj2⟩, hweak_j⟩ := hN j hj
  have hp_mem : (p₁ j, p₂ j) ∈ Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8) :=
    ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hp1_b),
     Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hp2_b)⟩
  have hq_mem : (q₁, q₂) ∈ Metric.closedBall q₁ (δ₀ / 8) ×ˢ Metric.closedBall q₂ (δ₀ / 8) :=
    ⟨Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self (by positivity)⟩
  have hμj1 : μ j (Metric.ball q₁ (3 * δ₀ / 4)) = 0 :=
    measure_mono_null (show Metric.ball q₁ (3 * δ₀ / 4) ⊆ (E j)ᶜ from
      fun y hy hyE ↦ Set.eq_empty_iff_forall_notMem.mp hdisj1 y ⟨hy, hyE⟩)
      (hcompl j)
  have hμj2 : μ j (Metric.ball q₂ (3 * δ₀ / 4)) = 0 :=
    measure_mono_null (show Metric.ball q₂ (3 * δ₀ / 4) ⊆ (E j)ᶜ from
      fun y hy hyE ↦ Set.eq_empty_iff_forall_notMem.mp hdisj2 y ⟨hy, hyE⟩)
      (hcompl j)
  have hμinf1 : μ_inf (Metric.ball q₁ (3 * δ₀ / 4)) = 0 :=
    measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball₁') hcompl_inf
  have hμinf2 : μ_inf (Metric.ball q₂ (3 * δ₀ / 4)) = 0 :=
    measure_mono_null ((Metric.ball_subset_ball (by linarith)).trans hball₂') hcompl_inf
  have htail_j := htail_approx (μ j) (hμ j) hμj1 hμj2 (p₁ j, p₂ j) hp_mem
  have htail_inf := htail_approx μ_inf hμ_inf hμinf1 hμinf2 (q₁, q₂) hq_mem
  have hmove_j : ‖(∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ j‖ ≤ ε / 6 := by
    let _ := (hμ j).isLocallyFiniteMeasure
    have hi1 : Integrable (fun y ↦ D_loc (p₁ j, p₂ j) y) (μ j) :=
      (hD_w_cont (p₁ j, p₂ j) hp_mem).integrable_of_hasCompactSupport (hD_w_cs _)
    have hi2 : Integrable (fun y ↦ D_loc (q₁, q₂) y) (μ j) :=
      (hD_w_cont (q₁, q₂) hq_mem).integrable_of_hasCompactSupport (hD_w_cs _)
    rw [← integral_sub hi1 hi2]
    have hpt : ∀ y, ‖D_loc (p₁ j, p₂ j) y - D_loc (q₁, q₂) y‖ ≤
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (6 * R_cut)).indicator
          (fun _ ↦ ε / (6 * M_ball)) y := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (5 * R_cut)
      · have hy6 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (6 * R_cut) :=
          Metric.closedBall_subset_ball (by linarith) hy
        rw [Set.indicator_of_mem hy6]
        have hd_p : dist ((p₁ j, p₂ j), y) ((q₁, q₂), y) < η_u := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq]
          exact max_lt
            (lt_of_lt_of_le (Metric.mem_ball.mp hp1_b) (min_le_right _ _))
            (lt_of_lt_of_le (Metric.mem_ball.mp hp2_b) (min_le_right _ _))
        rw [← dist_eq_norm]
        exact (hη_u ((p₁ j, p₂ j), y) ⟨hp_mem, hy⟩ ((q₁, q₂), y) ⟨hq_mem, hy⟩ hd_p).le
      · have hnotB : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (4 * R_cut + R_cut) := by
          intro hb
          have h5 : 4 * R_cut + R_cut = 5 * R_cut := by ring
          rw [h5] at hb
          exact hy (Metric.ball_subset_closedBall hb)
        have h0 : ∀ w, D_loc w y = 0 := fun w ↦ by
          dsimp only [D_loc, χ_out]
          rw [radialCutoff_eq_zero_of_notMem_ball hR_pos hnotB, zero_mul, zero_smul]
        rw [h0, h0, sub_self, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
    have hmeas_lt : μ j (Metric.ball 0 (6 * R_cut)) < ⊤ :=
      ((hμ j).2 0 (6 * R_cut) (by positivity)).trans_lt ENNReal.ofReal_lt_top
    have hint_dom : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1)))
        (6 * R_cut)).indicator (fun _ ↦ ε / (6 * M_ball))) (μ j) :=
      (integrableOn_const (hs := hmeas_lt.ne)).integrable_indicator measurableSet_ball
    calc ‖∫ y, (D_loc (p₁ j, p₂ j) y - D_loc (q₁, q₂) y) ∂μ j‖
        ≤ ∫ y, ‖D_loc (p₁ j, p₂ j) y - D_loc (q₁, q₂) y‖ ∂μ j := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (6 * R_cut)).indicator
            (fun _ ↦ ε / (6 * M_ball)) y ∂μ j :=
          integral_mono (hi1.sub hi2).norm hint_dom hpt
      _ = (μ j).real (Metric.ball 0 (6 * R_cut)) * (ε / (6 * M_ball)) := by
          rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]
      _ ≤ M_ball * (ε / (6 * M_ball)) := by
          have hreal : (μ j).real (Metric.ball 0 (6 * R_cut)) ≤ A * (6 * R_cut) ^ n := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              ((hμ j).2 0 (6 * R_cut) (by positivity))
            rwa [ENNReal.toReal_ofReal (by positivity)] at h1
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε / 6 := by field_simp [hM_pos.ne']
  rw [dist_eq_norm]
  have hdecomp : rieszDiff n (μ j) (p₁ j) (p₂ j) - rieszDiff n μ_inf q₁ q₂ =
      (rieszDiff n (μ j) (p₁ j) (p₂ j) - ∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) +
      ((∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ j) +
      ((∫ y, D_loc (q₁, q₂) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ_inf) -
      (rieszDiff n μ_inf q₁ q₂ - ∫ y, D_loc (q₁, q₂) y ∂μ_inf) := by abel
  rw [hdecomp]
  have htri1 := norm_sub_le ((rieszDiff n (μ j) (p₁ j) (p₂ j) - ∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) +
      ((∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ j) +
      ((∫ y, D_loc (q₁, q₂) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ_inf))
    (rieszDiff n μ_inf q₁ q₂ - ∫ y, D_loc (q₁, q₂) y ∂μ_inf)
  have htri2 := norm_add_le ((rieszDiff n (μ j) (p₁ j) (p₂ j) - ∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) +
      ((∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ j))
    ((∫ y, D_loc (q₁, q₂) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ_inf)
  have htri3 := norm_add_le (rieszDiff n (μ j) (p₁ j) (p₂ j) - ∫ y, D_loc (p₁ j, p₂ j) y ∂μ j)
    ((∫ y, D_loc (p₁ j, p₂ j) y ∂μ j) - ∫ y, D_loc (q₁, q₂) y ∂μ j)
  linarith

/-- **Fatou limit vanishing of the Riesz field gradient**: if a weak-* / local-Hausdorff ADR limit
has vanishing rescaled wide-shell energies on expanding shells `L j → ∞`, `M j → ∞`, then the
limit measure satisfies `rieszFieldGrad n μ_inf w = 0` everywhere on `E_infᶜ`. -/
theorem rieszFieldGrad_eq_zero_of_tendsto_wideShell {A : ℝ}
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E : ℕ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : ∀ j, HasUpperGrowth n A (μ j)) (hcompl : ∀ j, μ j (E j)ᶜ = 0)
    (hE_closed : ∀ j, IsClosed (E j))
    {μ_inf : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {E_inf : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ_inf : HasUpperGrowth n A μ_inf) (hE_inf_closed : IsClosed E_inf)
    (h0_inf : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ E_inf)
    (hcompl_inf : μ_inf E_infᶜ = 0)
    (hweak : ∀ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j ↦ ∫ y, f y ∂μ j) atTop (𝓝 (∫ y, f y ∂μ_inf)))
    (hhaus : ∀ ρ > 0, ∀ δ > 0, ∀ᶠ j in atTop,
      E_inf ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ (E j) ∧
      E j ∩ Metric.closedBall 0 ρ ⊆ Metric.thickening δ E_inf)
    (hinf : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      Tendsto (fun j ↦ Metric.infDist z (E j)) atTop (𝓝 (Metric.infDist z E_inf)))
    {L M : ℕ → ℕ} (hL_top : Tendsto L atTop atTop) (hM_top : Tendsto M atTop atTop)
    (henergy : Tendsto (fun j ↦
      ∫⁻ w in wideShellSet (E j) 0 1 (L j) (M j),
        ENNReal.ofReal (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2) ∂volume)
      atTop (𝓝 0)) :
    ∀ w ∈ E_infᶜ, rieszFieldGrad n μ_inf w = 0 := by
  intro w₀ hw₀
  have hδ_pos : 0 < Metric.infDist w₀ E_inf :=
    (hE_inf_closed.notMem_iff_infDist_pos ⟨0, h0_inf⟩).mp hw₀
  set δ := Metric.infDist w₀ E_inf
  set ρ := δ / 4
  have hρ_pos : 0 < ρ := by positivity
  -- Eventually `ball w₀ ρ ⊆ wideShellSet (E j) 0 1 (L j) (M j)`
  have hsub_ev : ∀ᶠ j in atTop, Metric.ball w₀ ρ ⊆ wideShellSet (E j) 0 1 (L j) (M j) := by
    have hL_ev : ∀ᶠ j in atTop, ‖w₀‖ + ρ < 20 * (10 : ℝ) ^ (L j) := by
      have hpow : Tendsto (fun k : ℕ ↦ (10 : ℝ) ^ k) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have h20 : Tendsto (fun j ↦ 20 * (10 : ℝ) ^ (L j)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) (hpow.comp hL_top)
      exact h20.eventually_gt_atTop (‖w₀‖ + ρ)
    have hM_ev : ∀ᶠ j in atTop, tenScale (M j) ≤ δ / 2 := by
      have hsc : Tendsto (fun k : ℕ ↦ tenScale k) atTop (𝓝 0) := by
        simp_rw [dyadicScale_eq_pow]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact (hsc.comp hM_top).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < δ / 2))
    have hH_ev := hhaus (‖w₀‖ + 2 * δ + 1) (by positivity) (δ / 4) (by positivity)
    filter_upwards [hL_ev, hM_ev, hH_ev] with j hLj hMj ⟨hHj1, hHj⟩ w hw
    rw [mem_wideShellSet_iff]
    have hw_lt : dist w w₀ < ρ := Metric.mem_ball.mp hw
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, mul_one]
      have htri : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
        simpa [sub_add_cancel] using norm_add_le (w - w₀) w₀
      rw [dist_eq_norm] at hw_lt; linarith
    · rw [mul_one]
      refine hMj.trans ?_
      have hEne : (E j).Nonempty := by
        have h0_mem : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
            E_inf ∩ Metric.closedBall 0 (‖w₀‖ + 2 * δ + 1) :=
          ⟨h0_inf, Metric.mem_closedBall_self (by positivity)⟩
        obtain ⟨y, hyE, _⟩ := Metric.mem_thickening_iff.mp (hHj1 h0_mem)
        exact ⟨y, hyE⟩
      by_contra hlt; push Not at hlt
      obtain ⟨y, hyE, hy_lt⟩ := (Metric.infDist_lt_iff hEne).mp hlt
      have hy_cb : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
          (‖w₀‖ + 2 * δ + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖y‖ ≤ ‖y - w‖ + ‖w - w₀‖ + ‖w₀‖ := by
          have ha : ‖y‖ ≤ ‖y - w‖ + ‖w‖ := by
            simpa [sub_add_cancel] using norm_add_le (y - w) w
          have hb : ‖w‖ ≤ ‖w - w₀‖ + ‖w₀‖ := by
            simpa [sub_add_cancel] using norm_add_le (w - w₀) w₀
          linarith
        rw [dist_eq_norm] at hw_lt hy_lt; rw [norm_sub_rev] at hy_lt
        dsimp only [ρ] at hw_lt; linarith
      obtain ⟨u, huE, hyu⟩ := Metric.mem_thickening_iff.mp (hHj ⟨hyE, hy_cb⟩)
      have hinf_le : Metric.infDist w₀ E_inf ≤ dist w₀ u := Metric.infDist_le_dist_of_mem huE
      have htri1 := dist_triangle w₀ y u
      have htri2 := dist_triangle w₀ w y
      rw [dist_comm w₀ w] at htri2
      dsimp only [δ, ρ] at hinf_le hw_lt hy_lt hyu; linarith
  -- Fatou on `ball w₀ ρ`
  let g_inf : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (Metric.infDist w E_inf * ‖rieszFieldGrad n μ_inf w‖ ^ 2)
  let g_seq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun j w ↦
    (wideShellSet (E j) 0 1 (L j) (M j)).indicator
      (fun w ↦ ENNReal.ofReal (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2)) w
  have hg_meas : ∀ j, AEMeasurable (g_seq j) (volume.restrict (Metric.ball w₀ ρ)) := fun j ↦ by
    have hfg_cont : ContinuousOn (rieszFieldGrad n (μ j)) (E j)ᶜ := fun w hw ↦ by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hE_closed j).isOpen_compl w hw
      exact (continuousAt_rieszFieldGrad (hμ j) hr
        (measure_mono_null hsub (hcompl j))).continuousWithinAt
    have hsub_compl : wideShellSet (E j) 0 1 (L j) (M j) ⊆ (E j)ᶜ := fun w hw hwE ↦ by
      rw [mem_wideShellSet_iff] at hw
      have h0 : Metric.infDist w (E j) = 0 := Metric.infDist_zero_of_mem hwE
      have hpos : 0 < tenScale (M j) * 1 := mul_pos (tenScale_pos _) one_pos
      linarith
    have hcont_ws : ContinuousOn (fun w ↦ ENNReal.ofReal
        (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2))
        (wideShellSet (E j) 0 1 (L j) (M j)) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((Metric.continuous_infDist_pt (E j)).continuousOn.mul
          (((hfg_cont.mono hsub_compl).norm).pow 2))
    have hmeas_ws : AEMeasurable (fun w ↦ ENNReal.ofReal
        (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2))
        ((volume.restrict (Metric.ball w₀ ρ)).restrict (wideShellSet (E j) 0 1 (L j) (M j))) :=
      hcont_ws.aemeasurable (measurableSet_wideShellSet _ _ _ _ _)
    exact (aemeasurable_indicator_iff (measurableSet_wideShellSet _ _ _ _ _)).mpr hmeas_ws
  have hlim_pt : ∀ w ∈ Metric.ball w₀ ρ,
      Tendsto (fun j ↦ g_seq j w) atTop (𝓝 (g_inf w)) := fun w hw ↦ by
    have hw_Ec : w ∈ E_infᶜ := fun hwE ↦ by
      have hle : Metric.infDist w₀ E_inf ≤ dist w₀ w := Metric.infDist_le_dist_of_mem hwE
      have hlt : dist w w₀ < ρ := Metric.mem_ball.mp hw
      rw [dist_comm] at hle; dsimp only [ρ, δ] at hle hlt; linarith
    have hgrad := tendsto_rieszFieldGrad_of_weak_adr_limit hμ hcompl hμ_inf hE_inf_closed hcompl_inf
      hweak hhaus hw_Ec tendsto_const_nhds
    have hprod : Tendsto (fun j ↦ ENNReal.ofReal
        (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2)) atTop (𝓝 (g_inf w)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((hinf w).mul ((hgrad.norm).pow 2))
    refine hprod.congr' ?_
    filter_upwards [hsub_ev] with j hj
    exact (Set.indicator_of_mem (hj hw) (fun w ↦
      ENNReal.ofReal (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2))).symm
  have hzero_int : ∫⁻ w in Metric.ball w₀ ρ, g_inf w ∂volume = 0 := by
    have hliminf_eq : ∀ w ∈ Metric.ball w₀ ρ, g_inf w = atTop.liminf (fun j ↦ g_seq j w) :=
      fun w hw ↦ (hlim_pt w hw).liminf_eq.symm
    have hle1 : ∫⁻ w in Metric.ball w₀ ρ, g_inf w ∂volume ≤
        atTop.liminf (fun j ↦ ∫⁻ w in Metric.ball w₀ ρ, g_seq j w ∂volume) := by
      have hcongr : ∫⁻ w in Metric.ball w₀ ρ, g_inf w ∂volume =
          ∫⁻ w in Metric.ball w₀ ρ, atTop.liminf (fun j ↦ g_seq j w) ∂volume :=
        setLIntegral_congr_fun measurableSet_ball hliminf_eq
      rw [hcongr]
      exact lintegral_liminf_le' hg_meas
    have hle2 : atTop.liminf (fun j ↦ ∫⁻ w in Metric.ball w₀ ρ, g_seq j w ∂volume) ≤ 0 := by
      have hbound : ∀ j, ∫⁻ w in Metric.ball w₀ ρ, g_seq j w ∂volume ≤
          ∫⁻ w in wideShellSet (E j) 0 1 (L j) (M j),
            ENNReal.ofReal (Metric.infDist w (E j) * ‖rieszFieldGrad n (μ j) w‖ ^ 2) ∂volume :=
        fun j ↦ by
          rw [← lintegral_indicator (measurableSet_wideShellSet _ _ _ _ _)]
          exact setLIntegral_le_lintegral _ _
      have hlim0 : Tendsto (fun j ↦ ∫⁻ w in Metric.ball w₀ ρ, g_seq j w ∂volume) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds henergy
          (fun _ ↦ bot_le) hbound
      exact hlim0.liminf_eq.le
    exact le_antisymm (hle1.trans hle2) bot_le
  -- Continuity of `g_inf` on `ball w₀ ρ` forces `g_inf w₀ = 0`
  have hg_cont_w₀ : ContinuousAt g_inf w₀ := by
    have hzero_ball : μ_inf (Metric.ball w₀ δ) = 0 :=
      measure_mono_null (show Metric.ball w₀ δ ⊆ E_infᶜ from fun w hw hwE ↦ by
        have hle : Metric.infDist w₀ E_inf ≤ dist w₀ w := Metric.infDist_le_dist_of_mem hwE
        have hlt : dist w w₀ < δ := Metric.mem_ball.mp hw
        rw [dist_comm] at hle; linarith) hcompl_inf
    exact ENNReal.continuous_ofReal.continuousAt.comp
      ((Metric.continuous_infDist_pt E_inf).continuousAt.mul
        (((continuousAt_rieszFieldGrad hμ_inf hδ_pos hzero_ball).norm).pow 2))
  have hg_zero : g_inf w₀ = 0 := by
    by_contra hne
    have hpos : (0 : ℝ≥0∞) < g_inf w₀ := pos_iff_ne_zero.mpr hne
    have hnhds : ∀ᶠ w in 𝓝 w₀, (0 : ℝ≥0∞) < g_inf w :=
      hg_cont_w₀.eventually (Ioi_mem_nhds hpos)
    obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
    set r₀ := min (r' / 2) ρ
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hr'_pos) hρ_pos
    have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball w₀ r₀) :=
      Metric.measure_ball_pos volume w₀ hr₀_pos
    have hzero_sub : ∫⁻ w in Metric.ball w₀ r₀, g_inf w ∂volume = 0 :=
      le_antisymm ((lintegral_mono_set (Metric.ball_subset_ball (min_le_right _ _))).trans
        hzero_int.le) bot_le
    have hae0 : ∀ᵐ w ∂volume.restrict (Metric.ball w₀ r₀), g_inf w = 0 := by
      have hmeas_g : AEMeasurable g_inf (volume.restrict (Metric.ball w₀ r₀)) := by
        have hcont_on : ContinuousOn g_inf (Metric.ball w₀ r₀) := fun w hw ↦ by
          have hw_δ : Metric.ball w (δ / 2) ⊆ E_infᶜ := fun z hz hzE ↦ by
            have h1 : Metric.infDist w₀ E_inf ≤ dist w₀ z := Metric.infDist_le_dist_of_mem hzE
            have h2 : dist w w₀ < r₀ := Metric.mem_ball.mp hw
            have h3 : dist z w < δ / 2 := Metric.mem_ball.mp hz
            have h4 : r₀ ≤ δ / 4 := (min_le_right _ _).trans le_rfl
            have htri := dist_triangle w₀ w z
            rw [dist_comm w₀ w, dist_comm w z] at htri; linarith
          exact (ENNReal.continuous_ofReal.continuousAt.comp
            ((Metric.continuous_infDist_pt E_inf).continuousAt.mul
              (((continuousAt_rieszFieldGrad hμ_inf (by positivity)
                (measure_mono_null hw_δ hcompl_inf)).norm).pow 2))).continuousWithinAt
        exact hcont_on.aemeasurable measurableSet_ball
      exact (lintegral_eq_zero_iff' hmeas_g).mp hzero_sub
    have hae_pos : ∀ᵐ w ∂volume.restrict (Metric.ball w₀ r₀), (0 : ℝ≥0∞) < g_inf w := by
      rw [ae_restrict_iff' measurableSet_ball]
      exact ae_of_all _ fun w hw ↦ hr'_sub w (Metric.ball_subset_ball
        ((min_le_left _ _).trans (by linarith)) hw)
    have hae_false : ∀ᵐ (_ : EuclideanSpace ℝ (Fin (n + 1))) ∂volume.restrict (Metric.ball w₀ r₀),
        False := by
      filter_upwards [hae0, hae_pos] with w h0 hp
      exact hp.ne' h0
    have hvol0 : volume (Metric.ball w₀ r₀) = 0 := by
      have h0 := ae_iff.mp hae_false
      simpa [Measure.restrict_apply_univ] using h0
    exact hvol_pos.ne' hvol0
  have hle0 : δ * ‖rieszFieldGrad n μ_inf w₀‖ ^ 2 ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hg_zero
  have hsq0 : ‖rieszFieldGrad n μ_inf w₀‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hle0 hδ_pos) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end

end MeasureTheory
