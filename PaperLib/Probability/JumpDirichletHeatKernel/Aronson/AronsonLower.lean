module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt

import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.AronsonLowerSubexp
import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.OffDiagonalLower

/-!
# Whole-Space Aronson Heat-Kernel Lower Bounds Across All Tempering Regimes

Proves the superexponential ($1 < \beta < \infty$) whole-space Chen--Kim--Kumagai Aronson
heat-kernel lower bound and assembles all four tempering regimes $\beta \in [0, \infty]$ into the
unified theorem `ProbabilityTheory.exists_wholeSpace_aronson_lower`.

## Main declarations

* `ProbabilityTheory.stableLikeLargeTimeProfile_anti_param`: parameter antitonicity of the
  large-time Aronson comparison profile.
* `ProbabilityTheory.exists_wholeSpace_aronson_lower`: complete whole-space Aronson lower bound
  for every `IsJumpHuntHeatKernel β α ψ κ p pD`.
-/

@[expose] public section

open MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section SuperexpAndUnifiedLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 4. Superexponential Regime ($1 < \beta < \infty$) -/

private lemma singleStep_lower_superexp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβtop : β ≠ ⊤) {L₁ L₂ γ₁ γ₂ : ℝ} (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ)
    (hb_pos : 0 < β.toReal) {T_step : ℝ} (hT_step : 0 < T_step) :
    ∃ c_st > 0, ∀ {τ : ℝ}, τ ∈ Ioc 0 T_step → ∀ {R : ℝ}, 1 ≤ R →
      ∀ u v : EuclideanSpace ℝ (Fin d), ‖u - v‖ ≤ R →
        c_st * τ * Real.exp (-(γ₂ + 1) * R ^ β.toReal) ≤ p τ u v := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  have hM_pos : 0 < max L₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A : ℝ := 4 * κ_J ^ (-α⁻¹)
  have hA : 0 < A := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd, hc_nd, hnd⟩ :=
    exists_nearDiagonal_lower_smallTime hsys (A := A) (T := T_step) hA
  obtain ⟨K_pow, hK_pow, hpow⟩ := rpow_le_const_mul_exp_rpow
    (p := (d : ℝ) + α) (γ := 1) (b := β.toReal) zero_lt_one hb_pos
  let c_st : ℝ := min (c_nd * T_step ^ (-(d : ℝ) / α - 1)) (c_J * (max L₂ 1)⁻¹ * K_pow⁻¹)
  have hc_st : 0 < c_st := lt_min (mul_pos hc_nd (Real.rpow_pos_of_pos hT_step _)) (by positivity)
  refine ⟨c_st, hc_st, fun {τ} hτ {R} hR u v huv ↦ ?_⟩
  have hR_pos : 0 < R := zero_lt_one.trans_le hR
  by_cases hnear : ‖u - v‖ ≤ A * τ ^ α⁻¹
  · have hpow_le : T_step ^ (-(d : ℝ) / α - 1) * τ ≤ τ ^ (-(d : ℝ) / α) := by
      have hexp_np : -(d : ℝ) / α - 1 ≤ 0 := by
        have : 0 ≤ (d : ℝ) / α := div_nonneg (Nat.cast_nonneg d) hα0.le
        rw [neg_div]; linarith
      have h1 : T_step ^ (-(d : ℝ) / α - 1) ≤ τ ^ (-(d : ℝ) / α - 1) :=
        Real.rpow_le_rpow_of_nonpos hτ.1 hτ.2 hexp_np
      calc T_step ^ (-(d : ℝ) / α - 1) * τ
          ≤ τ ^ (-(d : ℝ) / α - 1) * τ ^ (1 : ℝ) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right h1 hτ.1.le
        _ = τ ^ (-(d : ℝ) / α - 1 + 1) := (Real.rpow_add hτ.1 _ _).symm
        _ = τ ^ (-(d : ℝ) / α) := by rw [sub_add_cancel]
    have hexp_le1 : Real.exp (-(γ₂ + 1) * R ^ β.toReal) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [hψ.γ₂_pos]) (Real.rpow_nonneg hR_pos.le _))
    calc c_st * τ * Real.exp (-(γ₂ + 1) * R ^ β.toReal)
        ≤ c_st * τ * 1 := mul_le_mul_of_nonneg_left hexp_le1 (mul_nonneg hc_st.le hτ.1.le)
      _ = c_st * τ := mul_one _
      _ ≤ (c_nd * T_step ^ (-(d : ℝ) / α - 1)) * τ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.1.le
      _ = c_nd * (T_step ^ (-(d : ℝ) / α - 1) * τ) := by ring
      _ ≤ c_nd * τ ^ (-(d : ℝ) / α) := mul_le_mul_of_nonneg_left hpow_le hc_nd.le
      _ ≤ p τ u v := hnd hτ u v hnear
  · push Not at hnear
    have huv_pos : 0 < ‖u - v‖ :=
      (mul_pos hA (Real.rpow_pos_of_pos hτ.1 _)).trans hnear
    have hsep : 4 * aronsonScaleInv β α (τ / κ_J) ≤ ‖u - v‖ := by
      have h1 := stableLikeScaleInv_le_rpow_inv β hα0 hα2 (div_pos hτ.1 hκ_J)
      have h2 : (τ / κ_J) ^ α⁻¹ = κ_J ^ (-α⁻¹) * τ ^ α⁻¹ := by
        rw [Real.div_rpow hτ.1.le hκ_J.le, div_eq_mul_inv, ← Real.rpow_neg hκ_J.le, mul_comm]
      linarith [show 4 * (τ / κ_J) ^ α⁻¹ = A * τ ^ α⁻¹ by dsimp only [A]; rw [h2]; ring]
    have hanti : stableLikeRadialProfile β d α ψ R ≤ stableLikeRadialProfile β d α ψ ‖u - v‖ :=
      stableLikeRadialProfile_antitoneOn d hα0.le hψ.hasTemperingProfile huv_pos hR_pos huv
    have hrad := radialProfile_lower_of_ne_top hβtop hψ d α hR_pos
    have hRpow_lb : K_pow⁻¹ * Real.exp (-R ^ β.toReal) ≤ R ^ (-(d : ℝ) - α) := by
      have h1 := hpow R hR
      rw [one_mul] at h1
      have h2 := (inv_le_inv₀ (mul_pos hK_pow (Real.exp_pos _))
        (Real.rpow_pos_of_pos hR_pos _)).mpr h1
      rw [mul_inv, ← Real.exp_neg, ← Real.rpow_neg hR_pos.le] at h2
      rwa [show -((d : ℝ) + α) = -(d : ℝ) - α by ring] at h2
    have hexp_split : Real.exp (-(γ₂ + 1) * R ^ β.toReal) =
        Real.exp (-R ^ β.toReal) * Real.exp (-γ₂ * R ^ β.toReal) := by
      rw [← Real.exp_add]; congr 1; ring
    calc c_st * τ * Real.exp (-(γ₂ + 1) * R ^ β.toReal)
        ≤ (c_J * (max L₂ 1)⁻¹ * K_pow⁻¹) * τ * Real.exp (-(γ₂ + 1) * R ^ β.toReal) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.1.le)
            (Real.exp_nonneg _)
      _ = c_J * τ * ((max L₂ 1)⁻¹ * (K_pow⁻¹ * Real.exp (-R ^ β.toReal)) *
            Real.exp (-γ₂ * R ^ β.toReal)) := by rw [hexp_split]; ring
      _ ≤ c_J * τ * ((max L₂ 1)⁻¹ * R ^ (-(d : ℝ) - α) * Real.exp (-γ₂ * R ^ β.toReal)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRpow_lb (inv_nonneg.mpr hM_pos.le))
            (Real.exp_nonneg _)) (mul_nonneg hc_J.le hτ.1.le)
      _ ≤ c_J * τ * stableLikeRadialProfile β d α ψ R :=
          mul_le_mul_of_nonneg_left hrad (mul_nonneg hc_J.le hτ.1.le)
      _ ≤ c_J * τ * stableLikeRadialProfile β d α ψ ‖u - v‖ :=
          mul_le_mul_of_nonneg_left hanti (mul_nonneg hc_J.le hτ.1.le)
      _ ≤ p τ u v := hsing hτ.1 u v hsep

private lemma aronson_lower_superexp_small (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) {T : ℝ} (hT : 0 < T) :
    ∃ C₁ ≥ 1, ∃ c₀ > 0, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
      c₀ * stableLikeSmallTimeProfile β d α C₁ 1 T t ‖x - y‖ ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  let b : ℝ := β.toReal
  have hb1 : 1 < b := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hb_pos : 0 < b := zero_lt_one.trans hb1
  let q_exp : ℝ := (b - 1) / b
  have hq_pos : 0 < q_exp := div_pos (by linarith) hb_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A_sm : ℝ := 4 * κ_J ^ (-α⁻¹)
  have hA_sm : 0 < A_sm := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd_sm, hc_nd_sm, hnd_sm⟩ :=
    exists_nearDiagonal_lower_smallTime hsys (A := A_sm) (T := T) hA_sm
  obtain ⟨c_st, hc_st, hstep⟩ := singleStep_lower_superexp hsys hβtop hψ hb_pos hT
  let δ : ℝ := 1 / 6
  have hδ : 0 < δ := by norm_num
  let v₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)
  have hv₀ : 0 < v₀ := volume_real_ball_pos d hδ
  let a_sm : ℝ := c_st * v₀ * (T / 3)
  have ha_sm : 0 < a_sm := by positivity
  let M_sm : ℝ := 2 + max (-Real.log a_sm) 0 + (γ₂ + 1) * (2 : ℝ) ^ b
  have hM_sm : 1 ≤ M_sm := by
    have h1 : 0 ≤ (γ₂ + 1) * (2 : ℝ) ^ b :=
      mul_nonneg (by linarith [hψ.γ₂_pos]) (Real.rpow_nonneg (by norm_num) b)
    linarith [le_max_right (-Real.log a_sm) 0]
  let C₁ : ℝ := max (γ₂ + 1) (3 * M_sm)
  have hC₁ : 1 ≤ C₁ := by linarith [le_max_right (γ₂ + 1) (3 * M_sm)]
  let c_flat : ℝ := c_st * Real.exp (-(γ₂ + 1) * (Real.exp 1) ^ b)
  have hc_flat : 0 < c_flat := by positivity
  let c₀ : ℝ := min (min c_nd_sm c_J) (min c_st c_flat)
  have hc₀ : 0 < c₀ := lt_min (lt_min hc_nd_sm hc_J) (lt_min hc_st hc_flat)
  refine ⟨C₁, hC₁, c₀, hc₀, fun t ht x y ↦ ?_⟩
  by_cases hr0 : ‖x - y‖ = 0
  · rw [hr0, stableLikeSmallTimeProfile_zero_right ht.1 hT]
    have hle : ‖x - y‖ ≤ A_sm * t ^ α⁻¹ := by
      rw [hr0]; exact mul_nonneg hA_sm.le (Real.rpow_nonneg ht.1.le _)
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (Real.rpow_nonneg ht.1.le _)).trans (hnd_sm ht x y hle)
  · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    set r := ‖x - y‖
    by_cases hr1 : r < 1
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht.1 hT hr_pos hr1]
      have hmin_nn : 0 ≤ min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) :=
        le_min (Real.rpow_nonneg ht.1.le _) (mul_nonneg ht.1.le (Real.rpow_nonneg hr_pos.le _))
      by_cases hnear : r ≤ A_sm * t ^ α⁻¹
      · exact (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left _ _)
          hmin_nn hc_nd_sm.le).trans (hnd_sm ht x y hnear)
      · push Not at hnear
        have hsep : 4 * aronsonScaleInv β α (t / κ_J) ≤ r := by
          have h1 := stableLikeScaleInv_le_rpow_inv β hα0 hα2 (div_pos ht.1 hκ_J)
          have h2 : (t / κ_J) ^ α⁻¹ = κ_J ^ (-α⁻¹) * t ^ α⁻¹ := by
            rw [Real.div_rpow ht.1.le hκ_J.le, div_eq_mul_inv, ← Real.rpow_neg hκ_J.le, mul_comm]
          linarith [show 4 * (t / κ_J) ^ α⁻¹ = A_sm * t ^ α⁻¹ by
            dsimp only [A_sm]; rw [h2]; ring]
        have hrad : stableLikeRadialProfile β d α ψ r = r ^ (-(d : ℝ) - α) := by
          rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hr_pos,
            hψ.eq_one_of_mem_Ioc ⟨hr_pos, hr1.le⟩, inv_one, mul_one]
        have hsing' : c_J * (t * r ^ (-(d : ℝ) - α)) ≤ p t x y := by
          calc c_J * (t * r ^ (-(d : ℝ) - α))
              = c_J * t * stableLikeRadialProfile β d α ψ r := by rw [hrad]; ring
            _ ≤ p t x y := hsing ht.1 x y hsep
        exact (mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
          hmin_nn hc_J.le).trans hsing'
    · push Not at hr1
      rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht.1 hT hr1]
      let L : ℝ := truncatedPosLog (T * r / t)
      have hTrt_ge1 : 1 ≤ T * r / t :=
        (one_le_div ht.1).mpr (ht.2.trans (le_mul_of_one_le_right hT.le hr1))
      have hL_eq : L = Real.log (T * r / t) := truncatedPosLog_of_one_le hTrt_ge1
      have hL_nn : 0 ≤ L := truncatedPosLog_nonneg _
      have hmin_nn : 0 ≤ min (r * L ^ q_exp) (r ^ b) :=
        le_min (mul_nonneg hr_pos.le (Real.rpow_nonneg hL_nn _)) (Real.rpow_nonneg hr_pos.le _)
      by_cases hL1 : L ≤ 1
      · have hr_le_e : r ≤ Real.exp 1 := by
          have h1 : T * r / t ≤ Real.exp 1 := by
            rw [← Real.exp_log (zero_lt_one.trans_le hTrt_ge1), ← hL_eq]
            exact Real.exp_le_exp.mpr hL1
          have h2 : r ≤ T * r / t := by
            rw [le_div_iff₀ ht.1, mul_comm]
            exact mul_le_mul_of_nonneg_right ht.2 hr_pos.le
          exact h2.trans h1
        have hrb_le : r ^ b ≤ (Real.exp 1) ^ b :=
          Real.rpow_le_rpow hr_pos.le hr_le_e hb_pos.le
        have hexp_le1 : Real.exp (-C₁ * min (r * L ^ q_exp) (r ^ b)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hmin_nn)
        have hc_le : c₀ ≤ c_flat := (min_le_right _ _).trans (min_le_right _ _)
        calc c₀ * (t * Real.exp (-C₁ * min (r * L ^ q_exp) (r ^ b)))
            ≤ c_flat * t := by
              calc c₀ * (t * Real.exp (-C₁ * min (r * L ^ q_exp) (r ^ b)))
                  ≤ c_flat * (t * 1) :=
                    mul_le_mul hc_le (mul_le_mul_of_nonneg_left hexp_le1 ht.1.le)
                      (mul_nonneg ht.1.le (Real.exp_nonneg _)) hc_flat.le
                _ = c_flat * t := by rw [mul_one]
          _ = c_st * t * Real.exp (-(γ₂ + 1) * (Real.exp 1) ^ b) := by dsimp only [c_flat]; ring
          _ ≤ c_st * t * Real.exp (-(γ₂ + 1) * r ^ b) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrb_le
                (by linarith [hψ.γ₂_pos]))) (mul_nonneg hc_st.le ht.1.le)
          _ ≤ p t x y := hstep ht hr1 x y le_rfl
      · push Not at hL1
        have hL_pos : 0 < L := zero_lt_one.trans hL1
        let s : ℝ := L ^ b⁻¹
        have hs_gt1 : 1 < s := Real.one_lt_rpow hL1 (inv_pos.mpr hb_pos)
        have hs_pos : 0 < s := zero_lt_one.trans hs_gt1
        have hs_pow : s ^ b = L := by
          dsimp only [s]; rw [← Real.rpow_mul hL_pos.le, inv_mul_cancel₀ hb_pos.ne', Real.rpow_one]
        have hs_bm1 : s ^ (b - 1) = L ^ q_exp := by
          dsimp only [s, q_exp]
          rw [← Real.rpow_mul hL_pos.le, inv_mul_eq_div]
        by_cases hrs : r ≤ s
        · have hrb_le : r ^ b ≤ r * L ^ q_exp := by
            have h1 : r ^ (b - 1) ≤ s ^ (b - 1) :=
              Real.rpow_le_rpow hr_pos.le hrs (by linarith)
            calc r ^ b = r ^ (1 + (b - 1)) := by congr 1; ring
              _ = r * r ^ (b - 1) := by rw [Real.rpow_add hr_pos, Real.rpow_one]
              _ ≤ r * s ^ (b - 1) := mul_le_mul_of_nonneg_left h1 hr_pos.le
              _ = r * L ^ q_exp := by rw [hs_bm1]
          have hmin_eq : min (r * L ^ q_exp) (r ^ b) = r ^ b := min_eq_right hrb_le
          have hexp_le : Real.exp (-C₁ * r ^ b) ≤ Real.exp (-(γ₂ + 1) * r ^ b) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
              (neg_le_neg (le_max_left _ _)) (Real.rpow_nonneg hr_pos.le _))
          have hc_le : c₀ ≤ c_st := (min_le_right _ _).trans (min_le_left _ _)
          calc c₀ * (t * Real.exp (-C₁ * min (r * L ^ q_exp) (r ^ b)))
              = c₀ * t * Real.exp (-C₁ * r ^ b) := by rw [hmin_eq]; ring
            _ ≤ c_st * t * Real.exp (-(γ₂ + 1) * r ^ b) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hc_le ht.1.le) hexp_le
                  (Real.exp_nonneg _) (mul_nonneg hc_st.le ht.1.le)
            _ ≤ p t x y := hstep ht hr1 x y le_rfl
        · push Not at hrs
          have hmin_eq : min (r * L ^ q_exp) (r ^ b) = r * L ^ q_exp := by
            refine min_eq_left ?_
            have h1 : s ^ (b - 1) ≤ r ^ (b - 1) :=
              Real.rpow_le_rpow hs_pos.le hrs.le (by linarith)
            calc r * L ^ q_exp = r * s ^ (b - 1) := by rw [hs_bm1]
              _ ≤ r * r ^ (b - 1) := mul_le_mul_of_nonneg_left h1 hr_pos.le
              _ = r ^ (1 + (b - 1)) := by rw [Real.rpow_add hr_pos, Real.rpow_one]
              _ = r ^ b := by congr 1; ring
          have hrs_gt1 : 1 < r / s := (one_lt_div hs_pos).mpr hrs
          let N : ℕ := Nat.ceil (r / s) + 1
          have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
          have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
          have hN_lb : r / s ≤ (N : ℝ) := by
            have h1 : r / s ≤ (Nat.ceil (r / s) : ℝ) := Nat.le_ceil (r / s)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          have hN_ub : (N : ℝ) ≤ 3 * (r / s) := by
            have h1 : (Nat.ceil (r / s) : ℝ) < r / s + 1 := Nat.ceil_lt_add_one (by positivity)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          let R_step : ℝ := 2 * s
          have hR_ge1 : 1 ≤ R_step := by dsimp only [R_step]; linarith
          have hR_pow : R_step ^ b = (2 : ℝ) ^ b * L := by
            dsimp only [R_step]
            rw [Real.mul_rpow (by norm_num) hs_pos.le, hs_pow]
          have hτ_mem : t / (N : ℝ) ∈ Ioc 0 T :=
            ⟨div_pos ht.1 hN_pos, (div_le_self ht.1.le hN_ge1).trans ht.2⟩
          let E : ℝ := Real.exp (-(γ₂ + 1) * R_step ^ b)
          have hchain := chapmanKolmogorov_ball_chain hsys hN1 ht.1 hδ
            (mul_nonneg (mul_nonneg hc_st.le (div_nonneg ht.1.le hN_pos.le)) (Real.exp_nonneg _))
            (x := x) (y := y) (fun u v huv ↦ by
              have hdiv : r / (N : ℝ) ≤ s := by
                rw [div_le_iff₀ hN_pos]
                have := (div_le_iff₀ hs_pos).mp hN_lb
                linarith
              have huvR : ‖u - v‖ ≤ R_step := by
                dsimp only [δ, R_step] at huv ⊢; linarith
              exact hstep hτ_mem hR_ge1 u v huvR)
          have hfac_eq : (c_st * (t / (N : ℝ)) * E) ^ N * v₀ ^ (N - 1) =
              (c_st * (t / (N : ℝ))) * (c_st * v₀ * (t / (N : ℝ))) ^ (N - 1) * E ^ N := by
            have h1 : ∀ a : ℝ, a ^ N = a * a ^ (N - 1) := fun a ↦ by
              conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']
            rw [mul_pow, h1 (c_st * (t / (N : ℝ))), mul_pow, mul_pow]
            ring
          have hf1 : c_st * t * Real.exp (-(N : ℝ)) ≤ c_st * (t / (N : ℝ)) := by
            have hinv : Real.exp (-(N : ℝ)) ≤ (N : ℝ)⁻¹ := by
              rw [Real.exp_neg]
              exact (inv_le_inv₀ (Real.exp_pos _) hN_pos).mpr
                (by linarith [Real.add_one_le_exp (N : ℝ)])
            calc c_st * t * Real.exp (-(N : ℝ))
                ≤ c_st * t * (N : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_left hinv (mul_nonneg hc_st.le ht.1.le)
              _ = c_st * (t / (N : ℝ)) := by rw [div_eq_mul_inv]; ring
          have hf2_base : Real.exp (-(max (-Real.log a_sm) 0 + 1) * L) ≤
              c_st * v₀ * (t / (N : ℝ)) := by
            have hN_le_3r : (N : ℝ) ≤ 3 * r := by
              have h1 : r / s ≤ r := div_le_self hr_pos.le hs_gt1.le
              linarith
            have htN_lb : (T / 3) * Real.exp (-L) ≤ t / (N : ℝ) := by
              have hexpL : Real.exp (-L) = t / (T * r) := by
                rw [Real.exp_neg, hL_eq, Real.exp_log (zero_lt_one.trans_le hTrt_ge1), inv_div]
              calc (T / 3) * Real.exp (-L)
                  = t / (3 * r) := by rw [hexpL]; field_simp [hT.ne', hr_pos.ne']
                _ ≤ t / (N : ℝ) := div_le_div_of_nonneg_left ht.1.le hN_pos hN_le_3r
            have hexp_a : Real.exp (-(max (-Real.log a_sm) 0 + 1) * L) ≤
                a_sm * Real.exp (-L) := by
              conv_rhs => rw [← Real.exp_log ha_sm, ← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h1 : -Real.log a_sm ≤ max (-Real.log a_sm) 0 := le_max_left _ _
              have h2 : max (-Real.log a_sm) 0 ≤ max (-Real.log a_sm) 0 * L :=
                le_mul_of_one_le_right (le_max_right _ _) hL1.le
              linarith only [h1, h2]
            calc Real.exp (-(max (-Real.log a_sm) 0 + 1) * L)
                ≤ a_sm * Real.exp (-L) := hexp_a
              _ = c_st * v₀ * ((T / 3) * Real.exp (-L)) := by dsimp only [a_sm]; ring
              _ ≤ c_st * v₀ * (t / (N : ℝ)) :=
                  mul_le_mul_of_nonneg_left htN_lb (mul_nonneg hc_st.le hv₀.le)
          have hf2 : Real.exp (-(max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L) ≤
              (c_st * v₀ * (t / (N : ℝ))) ^ (N - 1) := by
            have hNm1_le : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) :=
              Nat.cast_le.mpr (Nat.sub_le N 1)
            have hexp_mono : Real.exp (-(max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L) ≤
                Real.exp (-(max (-Real.log a_sm) 0 + 1) * ((N - 1 : ℕ) : ℝ) * L) := by
              refine Real.exp_le_exp.mpr ?_
              have hcoeff : 0 ≤ (max (-Real.log a_sm) 0 + 1) * L :=
                mul_nonneg (by linarith [le_max_right (-Real.log a_sm) 0]) hL_pos.le
              have hmul := mul_le_mul_of_nonneg_right hNm1_le hcoeff
              linarith only [hmul]
            calc Real.exp (-(max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L)
                ≤ Real.exp (-(max (-Real.log a_sm) 0 + 1) * ((N - 1 : ℕ) : ℝ) * L) := hexp_mono
              _ = (Real.exp (-(max (-Real.log a_sm) 0 + 1) * L)) ^ (N - 1) := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ (c_st * v₀ * (t / (N : ℝ))) ^ (N - 1) :=
                  pow_le_pow_left₀ (Real.exp_nonneg _) hf2_base (N - 1)
          have hf3 : E ^ N = Real.exp (-(γ₂ + 1) * (2 : ℝ) ^ b * (N : ℝ) * L) := by
            dsimp only [E]
            rw [← Real.exp_nat_mul, hR_pow]; congr 1; ring
          have hNL_ub : (N : ℝ) * L ≤ 3 * (r * L ^ q_exp) := by
            have hLs : L / s = L ^ q_exp := by
              dsimp only [s, q_exp]
              rw [show L / L ^ b⁻¹ = L ^ (1 : ℝ) / L ^ b⁻¹ by rw [Real.rpow_one],
                ← Real.rpow_sub hL_pos]
              congr 1
              field_simp [hb_pos.ne']
            calc (N : ℝ) * L
                ≤ (3 * (r / s)) * L := mul_le_mul_of_nonneg_right hN_ub hL_pos.le
              _ = 3 * (r * (L / s)) := by ring
              _ = 3 * (r * L ^ q_exp) := by rw [hLs]
          have htot_exp : Real.exp (-C₁ * (r * L ^ q_exp)) ≤
              Real.exp (-(N : ℝ)) * Real.exp (-(max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L) *
                E ^ N := by
            rw [hf3, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have hN_le_NL : (N : ℝ) ≤ (N : ℝ) * L := le_mul_of_one_le_right hN_pos.le hL1.le
            have hC₁_ge : 3 * M_sm ≤ C₁ := le_max_right _ _
            have hM_eq : M_sm * ((N : ℝ) * L) = (N : ℝ) * L +
                (max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L +
                (γ₂ + 1) * (2 : ℝ) ^ b * (N : ℝ) * L := by
              dsimp only [M_sm]; ring
            have h1 : (N : ℝ) + (max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L +
                (γ₂ + 1) * (2 : ℝ) ^ b * (N : ℝ) * L ≤ M_sm * ((N : ℝ) * L) := by
              linarith only [hN_le_NL, hM_eq]
            have h2 : M_sm * ((N : ℝ) * L) ≤ C₁ * (r * L ^ q_exp) := by
              calc M_sm * ((N : ℝ) * L)
                  ≤ M_sm * (3 * (r * L ^ q_exp)) :=
                    mul_le_mul_of_nonneg_left hNL_ub (zero_le_one.trans hM_sm)
                _ = (3 * M_sm) * (r * L ^ q_exp) := by ring
                _ ≤ C₁ * (r * L ^ q_exp) :=
                    mul_le_mul_of_nonneg_right hC₁_ge
                      (mul_nonneg hr_pos.le (Real.rpow_nonneg hL_nn _))
            linarith only [h1, h2]
          have hc_le : c₀ ≤ c_st := (min_le_right _ _).trans (min_le_left _ _)
          calc c₀ * (t * Real.exp (-C₁ * min (r * L ^ q_exp) (r ^ b)))
              ≤ c_st * t * Real.exp (-C₁ * (r * L ^ q_exp)) := by
                rw [hmin_eq, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc_le ht.1.le)
                  (Real.exp_nonneg _)
            _ ≤ c_st * t * (Real.exp (-(N : ℝ)) *
                  Real.exp (-(max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L) * E ^ N) :=
                mul_le_mul_of_nonneg_left htot_exp (mul_nonneg hc_st.le ht.1.le)
            _ = (c_st * t * Real.exp (-(N : ℝ))) *
                  Real.exp (-(max (-Real.log a_sm) 0 + 1) * (N : ℝ) * L) * E ^ N := by ring
            _ ≤ (c_st * (t / (N : ℝ))) * (c_st * v₀ * (t / (N : ℝ))) ^ (N - 1) * E ^ N :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hf1 hf2 (Real.exp_nonneg _)
                    (mul_nonneg hc_st.le (div_nonneg ht.1.le hN_pos.le)))
                  (pow_nonneg (Real.exp_nonneg _) N)
            _ = (c_st * (t / (N : ℝ)) * E) ^ N * v₀ ^ (N - 1) := hfac_eq.symm
            _ ≤ p t x y := hchain

private lemma aronson_lower_superexp_large (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) {T : ℝ} (hT : 0 < T) :
    ∃ C₁ ≥ 1, ∃ c₀ > 0, ∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
      c₀ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ1).ne'
  let b : ℝ := β.toReal
  have hb1 : 1 < b := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hb_pos : 0 < b := zero_lt_one.trans hb1
  let q_exp : ℝ := (b - 1) / b
  have hq_nn : 0 ≤ q_exp := div_nonneg (by linarith) hb_pos.le
  have hq_le1 : q_exp ≤ 1 := (div_le_one hb_pos).mpr (by linarith)
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  have hM_pos : 0 < max L₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A_lg : ℝ := 4 * κ_J ^ (-(2⁻¹ : ℝ))
  have hA_lg : 0 < A_lg := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd_lg, hc_nd_lg, hnd_lg⟩ :=
    exists_nearDiagonal_lower_largeTime hsys hβ0 (A := A_lg) (T := T) hA_lg hT
  obtain ⟨c_G, hc_G, C_G, hCG, hgauss⟩ := gaussian_chaining_lower hsys hβ0 hT
  obtain ⟨K_pow, hK_pow, hpow⟩ := rpow_le_const_mul_exp_rpow
    (p := (d : ℝ) + α) (γ := 1) (b := b) zero_lt_one hb_pos
  let K_T : ℝ := 2 + max (Real.log T) 0
  have hKT_ge1 : 1 ≤ K_T := by linarith [le_max_right (Real.log T) 0]
  have hKT_pos : 0 < K_T := zero_lt_one.trans_le hKT_ge1
  obtain ⟨c_st, hc_st, hstep⟩ := singleStep_lower_superexp hsys hβtop hψ hb_pos hKT_pos
  let δ : ℝ := 1 / 6
  have hδ : 0 < δ := by norm_num
  let v₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)
  have hv₀ : 0 < v₀ := volume_real_ball_pos d hδ
  let a_lg : ℝ := c_st * v₀ * (T / 3)
  have ha_lg : 0 < a_lg := by positivity
  let M_lg : ℝ := 1 + max (-Real.log a_lg) 0 + (γ₂ + 1) * (2 : ℝ) ^ b
  have hM_lg : 1 ≤ M_lg := by
    have h1 : 0 ≤ (γ₂ + 1) * (2 : ℝ) ^ b :=
      mul_nonneg (by linarith [hψ.γ₂_pos]) (Real.rpow_nonneg (by norm_num) b)
    linarith [le_max_right (-Real.log a_lg) 0]
  let C₁ : ℝ := max (max C_G ((γ₂ + 1) * K_T)) (3 * M_lg * K_T)
  have hC₁ : 1 ≤ C₁ := hCG.trans ((le_max_left _ _).trans (le_max_left _ _))
  let c_sm_r : ℝ := c_J * T * T ^ ((d : ℝ) / 2)
  have hc_sm_r : 0 < c_sm_r := by positivity
  let c_mid_r : ℝ := c_J * (max L₂ 1)⁻¹ * K_pow⁻¹ * T * T ^ ((d : ℝ) / 2)
  have hc_mid_r : 0 < c_mid_r := by positivity
  let c_ch : ℝ := v₀⁻¹ * T ^ ((d : ℝ) / 2)
  have hc_ch : 0 < c_ch := by positivity
  let c₀ : ℝ := min (min c_nd_lg c_G) (min c_sm_r (min c_mid_r c_ch))
  have hc₀ : 0 < c₀ := lt_min (lt_min hc_nd_lg hc_G) (lt_min hc_sm_r (lt_min hc_mid_r hc_ch))
  refine ⟨C₁, hC₁, c₀, hc₀, fun t ht x y ↦ ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  by_cases hr0 : ‖x - y‖ = 0
  · rw [stableLikeLargeTimeProfile_ne_zero_of_nonpos hβ0 ht0 hT hr0.le]
    have hle : ‖x - y‖ ≤ A_lg * Real.sqrt t := by rw [hr0]; positivity
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (Real.rpow_nonneg ht0.le _)).trans (hnd_lg ht x y hle)
  · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
    rw [stableLikeLargeTimeProfile_of_Ioo_one_top hβ1 hβtop ht0 hT hr_pos]
    set r := ‖x - y‖
    let L₁ : ℝ := 1 + truncatedPosLog (T * r / t)
    have hL₁_ge1 : 1 ≤ L₁ := le_add_of_nonneg_right (truncatedPosLog_nonneg _)
    have hL₁_pos : 0 < L₁ := zero_lt_one.trans_le hL₁_ge1
    let X : ℝ := r * L₁ ^ q_exp
    let Y : ℝ := r ^ (2 : ℕ) / t
    have hX_nn : 0 ≤ X := mul_nonneg hr_pos.le (Real.rpow_nonneg hL₁_pos.le _)
    have hY_nn : 0 ≤ Y := div_nonneg (pow_nonneg hr_pos.le 2) ht0.le
    have hmin_nn : 0 ≤ min X Y := le_min hX_nn hY_nn
    have hexp_le1 : Real.exp (-C₁ * min X Y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hmin_nn)
    by_cases hrt : r ≤ t
    · have hY_le_X : Y ≤ X := by
        have h1 : Y ≤ r := by dsimp only [Y]; rw [div_le_iff₀ ht0]; nlinarith
        exact h1.trans (le_mul_of_one_le_right hr_pos.le (Real.one_le_rpow hL₁_ge1 hq_nn))
      have hmin_eq : min X Y = Y := min_eq_right hY_le_X
      have hc_le : c₀ ≤ c_G := (min_le_left _ _).trans (min_le_right _ _)
      have hCG_le : C_G ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
      have hexp_le : Real.exp (-C₁ * Y) ≤ Real.exp (-C_G * Y) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hCG_le) hY_nn)
      calc c₀ * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
          = c₀ * t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * Y) := by rw [hmin_eq]; ring
        _ ≤ c_G * t ^ (-(d : ℝ) / 2) * Real.exp (-C_G * Y) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg ht0.le _))
              hexp_le (Real.exp_nonneg _) (mul_nonneg hc_G.le (Real.rpow_nonneg ht0.le _))
        _ ≤ p t x y := hgauss ht x y hrt
    · push Not at hrt
      by_cases hr1 : r < 1
      · by_cases hnear : r ≤ A_lg * Real.sqrt t
        · have hc_le : c₀ ≤ c_nd_lg := (min_le_left _ _).trans (min_le_left _ _)
          calc c₀ * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
              ≤ c_nd_lg * t ^ (-(d : ℝ) / 2) :=
                mul_le_mul hc_le (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp_le1)
                  (by positivity) hc_nd_lg.le
            _ ≤ p t x y := hnd_lg ht x y hnear
        · push Not at hnear
          have hsep : 4 * aronsonScaleInv β α (t / κ_J) ≤ r := by
            have h1 := stableLikeScaleInv_le_sqrt hβ0 hα0 hα2 (div_pos ht0 hκ_J)
            have h2 : Real.sqrt (t / κ_J) = κ_J ^ (-(2⁻¹ : ℝ)) * Real.sqrt t := by
              rw [Real.sqrt_div ht0.le, div_eq_mul_inv, Real.sqrt_eq_rpow κ_J,
                ← Real.rpow_neg hκ_J.le, one_div, mul_comm]
            linarith [show 4 * Real.sqrt (t / κ_J) = A_lg * Real.sqrt t by
              dsimp only [A_lg]; rw [h2]; ring]
          have hrad1 : (1 : ℝ) ≤ stableLikeRadialProfile β d α ψ r := by
            rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hr_pos,
              hψ.eq_one_of_mem_Ioc ⟨hr_pos, hr1.le⟩, inv_one, mul_one]
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr1.le
              (by linarith [Nat.cast_nonneg (α := ℝ) d])
          have ht_lb : T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) ≤ t := by
            calc T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)
                = T * (T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by ring
              _ ≤ T * 1 := mul_le_mul_of_nonneg_left (rpow_neg_half_le_of_le d hT ht) hT.le
              _ ≤ t := by linarith
          have hc_le : c₀ ≤ c_sm_r := (min_le_right _ _).trans (min_le_left _ _)
          calc c₀ * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
              ≤ c_sm_r * t ^ (-(d : ℝ) / 2) :=
                mul_le_mul hc_le (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp_le1)
                  (by positivity) hc_sm_r.le
            _ = c_J * (T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by
                dsimp only [c_sm_r]; ring
            _ ≤ c_J * t * 1 := by linarith [mul_le_mul_of_nonneg_left ht_lb hc_J.le]
            _ ≤ c_J * t * stableLikeRadialProfile β d α ψ r :=
                mul_le_mul_of_nonneg_left hrad1 (mul_nonneg hc_J.le ht0.le)
            _ ≤ p t x y := hsing ht0 x y hsep
      · push Not at hr1
        have hL₁_le : L₁ ≤ K_T * (r / t) := one_add_truncatedPosLog_le_mul_div hT ht0 hrt
        have hX_le_Kmin : X ≤ K_T * min X Y := by
          have hLq_le : L₁ ^ q_exp ≤ L₁ := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL₁_ge1 hq_le1
          have hX_le_KY : X ≤ K_T * Y := by
            calc X = r * L₁ ^ q_exp := rfl
              _ ≤ r * L₁ := mul_le_mul_of_nonneg_left hLq_le hr_pos.le
              _ ≤ r * (K_T * (r / t)) := mul_le_mul_of_nonneg_left hL₁_le hr_pos.le
              _ = K_T * (r ^ (2 : ℕ) / t) := by ring
          exact (le_min (le_mul_of_one_le_left hX_nn hKT_ge1) hX_le_KY).trans_eq
            (mul_min_of_nonneg X Y hKT_pos.le).symm
        let s : ℝ := L₁ ^ b⁻¹
        have hs_ge1 : 1 ≤ s := Real.one_le_rpow hL₁_ge1 (inv_nonneg.mpr hb_pos.le)
        have hs_pos : 0 < s := zero_lt_one.trans_le hs_ge1
        have hs_pow : s ^ b = L₁ := by
          dsimp only [s]; rw [← Real.rpow_mul hL₁_pos.le, inv_mul_cancel₀ hb_pos.ne', Real.rpow_one]
        have hs_bm1 : s ^ (b - 1) = L₁ ^ q_exp := by
          dsimp only [s, q_exp]; rw [← Real.rpow_mul hL₁_pos.le, inv_mul_eq_div]
        by_cases hrs : r ≤ s
        · by_cases hnear : r ≤ A_lg * Real.sqrt t
          · have hc_le : c₀ ≤ c_nd_lg := (min_le_left _ _).trans (min_le_left _ _)
            calc c₀ * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
                ≤ c_nd_lg * t ^ (-(d : ℝ) / 2) :=
                  mul_le_mul hc_le (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp_le1)
                    (by positivity) hc_nd_lg.le
              _ ≤ p t x y := hnd_lg ht x y hnear
          · push Not at hnear
            have hsep : 4 * aronsonScaleInv β α (t / κ_J) ≤ r := by
              have h1 := stableLikeScaleInv_le_sqrt hβ0 hα0 hα2 (div_pos ht0 hκ_J)
              have h2 : Real.sqrt (t / κ_J) = κ_J ^ (-(2⁻¹ : ℝ)) * Real.sqrt t := by
                rw [Real.sqrt_div ht0.le, div_eq_mul_inv, Real.sqrt_eq_rpow κ_J,
                  ← Real.rpow_neg hκ_J.le, one_div, mul_comm]
              linarith [show 4 * Real.sqrt (t / κ_J) = A_lg * Real.sqrt t by
                dsimp only [A_lg]; rw [h2]; ring]
            have hrb_le_X : r ^ b ≤ X := by
              have h1 : r ^ (b - 1) ≤ s ^ (b - 1) :=
                Real.rpow_le_rpow hr_pos.le hrs (by linarith)
              calc r ^ b = r ^ (1 + (b - 1)) := by congr 1; ring
                _ = r * r ^ (b - 1) := by rw [Real.rpow_add hr_pos, Real.rpow_one]
                _ ≤ r * s ^ (b - 1) := mul_le_mul_of_nonneg_left h1 hr_pos.le
                _ = X := by rw [hs_bm1]
            have hC₁_ge : (γ₂ + 1) * K_T ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
            have hexp_le : Real.exp (-C₁ * min X Y) ≤ Real.exp (-(γ₂ + 1) * r ^ b) := by
              refine Real.exp_le_exp.mpr ?_
              have h1 : (γ₂ + 1) * r ^ b ≤ (γ₂ + 1) * (K_T * min X Y) :=
                mul_le_mul_of_nonneg_left (hrb_le_X.trans hX_le_Kmin) (by linarith [hψ.γ₂_pos])
              have h2 : ((γ₂ + 1) * K_T) * min X Y ≤ C₁ * min X Y :=
                mul_le_mul_of_nonneg_right hC₁_ge hmin_nn
              linarith
            have hrpow_lb : K_pow⁻¹ * Real.exp (-r ^ b) ≤ r ^ (-(d : ℝ) - α) := by
              have h1 := hpow r hr1
              rw [one_mul] at h1
              have h2 := (inv_le_inv₀ (mul_pos hK_pow (Real.exp_pos _))
                (Real.rpow_pos_of_pos hr_pos _)).mpr h1
              rw [mul_inv, ← Real.exp_neg, ← Real.rpow_neg hr_pos.le] at h2
              rwa [show -((d : ℝ) + α) = -(d : ℝ) - α by ring] at h2
            have ht_lb : T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) ≤ t := by
              calc T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)
                  = T * (T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by ring
                _ ≤ T * 1 := mul_le_mul_of_nonneg_left (rpow_neg_half_le_of_le d hT ht) hT.le
                _ ≤ t := by linarith
            have hexp_split : Real.exp (-(γ₂ + 1) * r ^ b) =
                Real.exp (-r ^ b) * Real.exp (-γ₂ * r ^ b) := by
              rw [← Real.exp_add]; congr 1; ring
            have hrad := radialProfile_lower_of_ne_top hβtop hψ d α hr_pos
            have hc_le : c₀ ≤ c_mid_r :=
              ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
            calc c₀ * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
                ≤ c_mid_r * (t ^ (-(d : ℝ) / 2) * Real.exp (-(γ₂ + 1) * r ^ b)) :=
                  mul_le_mul hc_le (mul_le_mul_of_nonneg_left hexp_le
                    (Real.rpow_nonneg ht0.le _)) (by positivity) hc_mid_r.le
              _ = c_J * (T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
                    ((max L₂ 1)⁻¹ * (K_pow⁻¹ * Real.exp (-r ^ b)) * Real.exp (-γ₂ * r ^ b)) := by
                  rw [hexp_split]; dsimp only [c_mid_r]; ring
              _ ≤ c_J * t * ((max L₂ 1)⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-γ₂ * r ^ b)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ht_lb hc_J.le)
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_lb
                      (inv_nonneg.mpr hM_pos.le)) (Real.exp_nonneg _))
                    (by positivity) (mul_nonneg hc_J.le ht0.le)
              _ ≤ c_J * t * stableLikeRadialProfile β d α ψ r :=
                  mul_le_mul_of_nonneg_left hrad (mul_nonneg hc_J.le ht0.le)
              _ ≤ p t x y := hsing ht0 x y hsep
        · push Not at hrs
          have hrs_gt1 : 1 < r / s := (one_lt_div hs_pos).mpr hrs
          let N : ℕ := Nat.ceil (r / s) + 1
          have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
          have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
          have hN_lb : r / s ≤ (N : ℝ) := by
            have h1 : r / s ≤ (Nat.ceil (r / s) : ℝ) := Nat.le_ceil (r / s)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          have hN_ub : (N : ℝ) ≤ 3 * (r / s) := by
            have h1 : (Nat.ceil (r / s) : ℝ) < r / s + 1 := Nat.ceil_lt_add_one (by positivity)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          let R_step : ℝ := 2 * s
          have hR_ge1 : 1 ≤ R_step := by dsimp only [R_step]; linarith
          have hR_pow : R_step ^ b = (2 : ℝ) ^ b * L₁ := by
            dsimp only [R_step]; rw [Real.mul_rpow (by norm_num) hs_pos.le, hs_pow]
          have hτ_le_KT : t / (N : ℝ) ≤ K_T := by
            have hs_le_L₁ : s ≤ L₁ := by
              have hbinv_le1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1.le
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL₁_ge1 hbinv_le1
            calc t / (N : ℝ)
                ≤ t / (r / s) := div_le_div_of_nonneg_left ht0.le (div_pos hr_pos hs_pos) hN_lb
              _ = (t / r) * s := by field_simp [hr_pos.ne', hs_pos.ne']
              _ ≤ (t / r) * L₁ := mul_le_mul_of_nonneg_left hs_le_L₁ (div_nonneg ht0.le hr_pos.le)
              _ ≤ (t / r) * (K_T * (r / t)) :=
                  mul_le_mul_of_nonneg_left hL₁_le (div_nonneg ht0.le hr_pos.le)
              _ = K_T := by field_simp [ht0.ne', hr_pos.ne']
          have hτ_mem : t / (N : ℝ) ∈ Ioc 0 K_T := ⟨div_pos ht0 hN_pos, hτ_le_KT⟩
          let E : ℝ := Real.exp (-(γ₂ + 1) * R_step ^ b)
          have hchain := chapmanKolmogorov_ball_chain hsys hN1 ht0 hδ
            (mul_nonneg (mul_nonneg hc_st.le (div_nonneg ht0.le hN_pos.le)) (Real.exp_nonneg _))
            (x := x) (y := y) (fun u v huv ↦ by
              have hdiv : r / (N : ℝ) ≤ s := by
                rw [div_le_iff₀ hN_pos]
                have := (div_le_iff₀ hs_pos).mp hN_lb
                linarith
              have huvR : ‖u - v‖ ≤ R_step := by
                dsimp only [δ, R_step] at huv ⊢; linarith
              exact hstep hτ_mem hR_ge1 u v huvR)
          have hpow_eq : v₀⁻¹ * (c_st * v₀ * (t / (N : ℝ)) * E) ^ N =
              (c_st * (t / (N : ℝ)) * E) ^ N * v₀ ^ (N - 1) := by
            have h1 : c_st * v₀ * (t / (N : ℝ)) * E = (c_st * (t / (N : ℝ)) * E) * v₀ := by ring
            rw [h1, mul_pow, show v₀ ^ N = v₀ * v₀ ^ (N - 1) by
              conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']]
            field_simp [hv₀.ne']
          have hstep_base : Real.exp (-M_lg * L₁) ≤ c_st * v₀ * (t / (N : ℝ)) * E := by
            have hN_le_3r : (N : ℝ) ≤ 3 * r := by
              have h1 : r / s ≤ r := div_le_self hr_pos.le hs_ge1
              linarith
            have htN_lb : (T / 3) * Real.exp (-L₁) ≤ t / (N : ℝ) := by
              have hTrt_pos : 0 < T * r / t := div_pos (mul_pos hT hr_pos) ht0
              have hTrt_le : T * r / t ≤ Real.exp L₁ := by
                rw [← Real.exp_log hTrt_pos]
                refine Real.exp_le_exp.mpr ?_
                have := log_le_truncatedPosLog hTrt_pos
                dsimp only [L₁]; linarith
              have hexp_le : Real.exp (-L₁) ≤ t / (T * r) := by
                rw [Real.exp_neg]
                have h1 := (inv_le_inv₀ (Real.exp_pos L₁) hTrt_pos).mpr hTrt_le
                rwa [inv_div] at h1
              calc (T / 3) * Real.exp (-L₁)
                  ≤ (T / 3) * (t / (T * r)) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
                _ = t / (3 * r) := by field_simp [hT.ne', hr_pos.ne']
                _ ≤ t / (N : ℝ) := div_le_div_of_nonneg_left ht0.le hN_pos hN_le_3r
            have hexp_a : Real.exp (-(1 + max (-Real.log a_lg) 0) * L₁) ≤
                a_lg * Real.exp (-L₁) := by
              conv_rhs => rw [← Real.exp_log ha_lg, ← Real.exp_add]
              refine Real.exp_le_exp.mpr ?_
              have h1 : -Real.log a_lg ≤ max (-Real.log a_lg) 0 := le_max_left _ _
              have h2 : max (-Real.log a_lg) 0 ≤ max (-Real.log a_lg) 0 * L₁ :=
                le_mul_of_one_le_right (le_max_right _ _) hL₁_ge1
              linarith only [h1, h2]
            calc Real.exp (-M_lg * L₁)
                = Real.exp (-(1 + max (-Real.log a_lg) 0) * L₁) *
                    Real.exp (-(γ₂ + 1) * (2 : ℝ) ^ b * L₁) := by
                  rw [← Real.exp_add]; dsimp only [M_lg]; congr 1; ring
              _ ≤ (a_lg * Real.exp (-L₁)) * E := by
                  dsimp only [E]; rw [hR_pow, show -(γ₂ + 1) * ((2 : ℝ) ^ b * L₁) =
                    -(γ₂ + 1) * (2 : ℝ) ^ b * L₁ by ring]
                  exact mul_le_mul_of_nonneg_right hexp_a (Real.exp_nonneg _)
              _ = c_st * v₀ * ((T / 3) * Real.exp (-L₁)) * E := by dsimp only [a_lg]; ring
              _ ≤ c_st * v₀ * (t / (N : ℝ)) * E :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left htN_lb (mul_nonneg hc_st.le hv₀.le))
                    (Real.exp_nonneg _)
          have hNL₁_ub : (N : ℝ) * L₁ ≤ 3 * X := by
            have hLs : L₁ / s = L₁ ^ q_exp := by
              dsimp only [s, q_exp]
              rw [show L₁ / L₁ ^ b⁻¹ = L₁ ^ (1 : ℝ) / L₁ ^ b⁻¹ by rw [Real.rpow_one],
                ← Real.rpow_sub hL₁_pos]
              congr 1; field_simp [hb_pos.ne']
            calc (N : ℝ) * L₁
                ≤ (3 * (r / s)) * L₁ := mul_le_mul_of_nonneg_right hN_ub hL₁_pos.le
              _ = 3 * (r * (L₁ / s)) := by ring
              _ = 3 * X := by rw [hLs]
          have hexp_tot : Real.exp (-C₁ * min X Y) ≤ (c_st * v₀ * (t / (N : ℝ)) * E) ^ N := by
            have hC₁_ge : 3 * M_lg * K_T ≤ C₁ := le_max_right _ _
            have hcomp : M_lg * ((N : ℝ) * L₁) ≤ C₁ * min X Y := by
              calc M_lg * ((N : ℝ) * L₁)
                  ≤ M_lg * (3 * X) := mul_le_mul_of_nonneg_left hNL₁_ub (zero_le_one.trans hM_lg)
                _ ≤ M_lg * (3 * (K_T * min X Y)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hX_le_Kmin (by norm_num))
                      (zero_le_one.trans hM_lg)
                _ = (3 * M_lg * K_T) * min X Y := by ring
                _ ≤ C₁ * min X Y := mul_le_mul_of_nonneg_right hC₁_ge hmin_nn
            calc Real.exp (-C₁ * min X Y)
                ≤ Real.exp ((N : ℝ) * (-M_lg * L₁)) :=
                  Real.exp_le_exp.mpr (by linarith only [hcomp])
              _ = (Real.exp (-M_lg * L₁)) ^ N := Real.exp_nat_mul _ N
              _ ≤ (c_st * v₀ * (t / (N : ℝ)) * E) ^ N :=
                  pow_le_pow_left₀ (Real.exp_nonneg _) hstep_base N
          have hc_le : c₀ ≤ c_ch :=
            ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
          calc c₀ * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
              ≤ c_ch * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y)) :=
                mul_le_mul_of_nonneg_right hc_le (by positivity)
            _ = v₀⁻¹ * ((T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
                  Real.exp (-C₁ * min X Y)) := by dsimp only [c_ch]; ring
            _ ≤ v₀⁻¹ * (1 * (c_st * v₀ * (t / (N : ℝ)) * E) ^ N) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (rpow_neg_half_le_of_le d hT ht) hexp_tot
                    (Real.exp_nonneg _) zero_le_one) (inv_nonneg.mpr hv₀.le)
            _ = (c_st * (t / (N : ℝ)) * E) ^ N * v₀ ^ (N - 1) := by rw [one_mul, hpow_eq]
            _ ≤ p t x y := hchain

/-- Parameter antitonicity of `ProbabilityTheory.stableLikeLargeTimeProfile`. -/
theorem stableLikeLargeTimeProfile_anti_param (β : ℝ≥0∞) (d : ℕ) (α : ℝ)
    {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (T t r : ℝ) :
    stableLikeLargeTimeProfile β d α a₂ T t r ≤
      stableLikeLargeTimeProfile β d α a₁ T t r := by
  by_cases h0 : t ≤ 0 ∨ T ≤ 0
  · simp [stableLikeLargeTimeProfile_def, h0]
  · push Not at h0
    by_cases hβ0 : β = 0
    · subst hβ0
      by_cases hr0 : r ≤ 0
      · simp [stableLikeLargeTimeProfile_zero_of_nonpos h0.1 h0.2 hr0]
      · simp [stableLikeLargeTimeProfile_zero_of_pos h0.1 h0.2 (not_le.mp hr0)]
    · by_cases hr0 : r ≤ 0
      · simp [stableLikeLargeTimeProfile_ne_zero_of_nonpos hβ0 h0.1 h0.2 hr0]
      · have hr : 0 < r := not_le.mp hr0
        by_cases hβ1 : β ≤ 1
        · rw [stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 h0.1 h0.2 hr,
            stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 h0.1 h0.2 hr]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (neg_le_neg ha)
              (le_min (Real.rpow_nonneg hr.le _) (div_nonneg (pow_nonneg hr.le 2) h0.1.le))))
            (Real.rpow_nonneg h0.1.le _)
        · by_cases hβtop : β ≠ ⊤
          · rw [stableLikeLargeTimeProfile_of_Ioo_one_top (not_le.mp hβ1) hβtop h0.1 h0.2 hr,
              stableLikeLargeTimeProfile_of_Ioo_one_top (not_le.mp hβ1) hβtop h0.1 h0.2 hr]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (neg_le_neg ha)
                (le_min (mul_nonneg hr.le (Real.rpow_nonneg
                    (zero_le_one.trans (le_add_of_nonneg_right (truncatedPosLog_nonneg _))) _))
                  (div_nonneg (pow_nonneg hr.le 2) h0.1.le))))
              (Real.rpow_nonneg h0.1.le _)
          · push Not at hβtop; subst hβtop
            rw [stableLikeLargeTimeProfile_of_top h0.1 h0.2 hr,
              stableLikeLargeTimeProfile_of_top h0.1 h0.2 hr]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right (neg_le_neg ha)
                (le_min (mul_nonneg hr.le (zero_le_one.trans
                    (le_add_of_nonneg_right (truncatedPosLog_nonneg _))))
                  (div_nonneg (pow_nonneg hr.le 2) h0.1.le))))
              (Real.rpow_nonneg h0.1.le _)

private theorem aronson_lower_superexp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) :
    ∃ γ_lo ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ_lo T t ‖x - y‖ ≤ p t x y) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y) := by
  refine ⟨1, le_rfl, fun T hT ↦ ?_⟩
  obtain ⟨C₁_sm, hC₁_sm, c_sm, hc_sm, hsm⟩ := aronson_lower_superexp_small hsys hβ1 hβtop hT
  obtain ⟨C₁_lg, hC₁_lg, c_lg, hc_lg, hlg⟩ := aronson_lower_superexp_large hsys hβ1 hβtop hT
  let C₁ : ℝ := max C₁_sm C₁_lg
  have hC₁ : 1 ≤ C₁ := hC₁_sm.trans (le_max_left _ _)
  let c₀ : ℝ := min c_sm c_lg
  have hc₀ : 0 < c₀ := lt_min hc_sm hc_lg
  let c : ℝ := max 1 c₀⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_inv : c⁻¹ ≤ c₀ := inv_le_of_inv_le₀ hc₀ (le_max_right _ _)
  refine ⟨C₁, hC₁, c, hc1, ?_, ?_⟩
  · intro t ht x y
    have hanti := stableLikeSmallTimeProfile_anti_param β d α (le_max_left C₁_sm C₁_lg)
      (le_refl (1 : ℝ)) ht.1 ht.2 ‖x - y‖
    calc c⁻¹ * stableLikeSmallTimeProfile β d α C₁ 1 T t ‖x - y‖
        ≤ c_sm * stableLikeSmallTimeProfile β d α C₁_sm 1 T t ‖x - y‖ :=
          mul_le_mul (hc_inv.trans (min_le_left _ _)) hanti
            (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _) hc_sm.le
      _ ≤ p t x y := hsm t ht x y
  · intro t ht x y
    have hanti := stableLikeLargeTimeProfile_anti_param β d α (le_max_right C₁_sm C₁_lg)
      T t ‖x - y‖
    calc c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖
        ≤ c_lg * stableLikeLargeTimeProfile β d α C₁_lg T t ‖x - y‖ :=
          mul_le_mul (hc_inv.trans (min_le_right _ _)) hanti
            (stableLikeLargeTimeProfile_nonneg _ _ _ _ _ _ _) hc_lg.le
      _ ≤ p t x y := hlg t ht x y

/-! ### 5. Unified Whole-Space Aronson Lower Bound -/

/-- Complete whole-space Chen--Kumagai / Chen--Kim--Kumagai Aronson heat-kernel lower bound for
all tempering regimes $\beta \in [0, \infty]$ and all time thresholds $T > 0$, with tempering
comparison rate $\gamma_{\mathrm{lo}} \ge 1$ independent of $T$. -/
theorem exists_wholeSpace_aronson_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ_lo ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ_lo T t ‖x - y‖ ≤ p t x y) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y) := by
  by_cases hβ0 : β = 0
  · subst hβ0; exact aronson_lower_zero hsys
  · by_cases hβ1 : β ≤ 1
    · exact aronson_lower_subexp hsys hβ0 hβ1
    · by_cases htop : β = ⊤
      · subst htop; exact aronson_lower_top hsys
      · exact aronson_lower_superexp hsys (not_le.mp hβ1) htop

end SuperexpAndUnifiedLower

end ProbabilityTheory
