module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpNashEntropy
public import PaperLib.Probability.JumpDirichletHeatKernel.JumpPoincare

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Scale-Invariant Ball Exit Survival Bound via Nash–Fabes–Stroock Entropy

This file completes the pure-proof under standard Lean axioms of the uniform scale-invariant ball
survival lower bound
(`ProbabilityTheory.exists_ballExit_scaleBound`), matching
`ProbabilityTheory.SatisfiesBallExitScaleBound β α pD` definitionally: for every $\kappa_0 > 0$,
there exists $c > 0$ depending only on $\kappa_0$ and the jump Hunt system such that for every
$r > 0$, every $t \in (0, \kappa_0 \Phi_{\beta,\alpha}(r)]$, and every $y \in \mathbb{R}^d$,
$$c \le \mathrm{survivalProb}\,(p_{B(y, r)})\,B(y, r)\,t\,y.$$

## Proof overview

1. **Riccati barrier lower bound** (`exists_nashEntropy_lower`): combining
   `exists_smallTime_ball_survival_ge_half` with `exists_dirichletHeatKernel_le_scaleInv` gives a
   uniform level-set mass $\theta_0 > 0$ at height $L_0 = -d \log r - C$ on $[t_0/2, t_0]$
   ($t_0 = c_t \Phi(r/8)$). Passing through `exists_weighted_nonlocal_poincare`,
   `lintegral_mul_jumpKernel_le_liminf`, `nashEntropy_diff_quotient_lower`, and
   `riccati_barrier_lower` gives a uniform lower bound $G_\eta(t_0) \ge -d \log r - C_G$
   independent of $r, y_0, x_0, \eta$.
2. **Near-diagonal lower bound and $K$-step chaining** (`exists_nearDiagonal_ball_lower`,
   `exists_ballExit_scaleBound`): an elementary `Real.add_one_le_exp` Jensen bound and
   $\eta \downarrow 0$ produce $p_B(2 t_0, x_0, x_1) \ge c_8 r^{-d}$ for all
   $x_0, x_1 \in B(y_0, r/4)$; iterating Chapman–Kolmogorov $K + 1$ times yields
   $\mathrm{survivalProb}\,(p_{B(y, r)})\,B(y, r)\,t\,y \ge q^{K + 1}$ for all
   $t \in (0, \kappa_0 \Phi(r)]$.
-/

open MeasureTheory Set Filter Topology PaperLib.ProbabilityTheory
open scoped ENNReal

namespace ProbabilityTheory

public section

section BallExitBound

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 1. Level-Set Mass and Uniform Nash Entropy Lower Bound via Riccati Barrier -/

private lemma exists_nashEntropy_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c_t > 0, ∃ C_G : ℝ, ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ x₀ ∈ Metric.ball y₀ (r / 4), ∀ η > 0,
        let B := Metric.ball y₀ r
        let φ := tentCutoff y₀ r
        let M_φ := ∫ x in B, φ x ^ 2
        let t₀ := c_t * stableLikeScale β α (r / 8);
        (-(d : ℝ) * Real.log r - C_G) ≤
          ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (pD B t₀ x₀ z + η) := by
  have hα₀ := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  obtain ⟨c₁, hc₁, hsurv_half⟩ := exists_smallTime_ball_survival_ge_half hsys
  obtain ⟨C₀, hC₀, hheat_ub⟩ := exists_dirichletHeatKernel_le_scaleInv hsys
  obtain ⟨C_E, hC_E, hE⟩ := exists_tentCutoff_dirichletForm_le hsys.admissible
  obtain ⟨C_P, hC_P, hP⟩ := exists_weighted_nonlocal_poincare hsys.admissible
  let c_t : ℝ := min c₁ 1
  have hc_t : 0 < c_t := lt_min hc₁ zero_lt_one
  have hc_t_le1 : c_t ≤ 1 := min_le_right c₁ 1
  have hc_t_lec1 : c_t ≤ c₁ := min_le_left c₁ 1
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hωd : 0 < ωd := measureReal_unitBall_pos d
  let U_max : ℝ := C₀ * ((128 / c_t) ^ α⁻¹) ^ d
  have hU_max : 0 < U_max := by dsimp only [U_max]; positivity
  let θ₀ : ℝ := (64 * tentCutoffMass d * U_max)⁻¹
  have hθ₀ : 0 < θ₀ := by dsimp only [θ₀]; positivity
  let M₀ : ℝ := Real.sqrt (8 * C_P * C_E / (θ₀ * tentCutoffMass d))
  have hM₀ : 0 ≤ M₀ := Real.sqrt_nonneg _
  let C_G : ℝ := Real.log (4 * ωd * (1 / 8 : ℝ) ^ d) + max M₀ (2048 * C_P / (θ₀ * c_t))
  refine ⟨c_t, hc_t, C_G, fun r hr y₀ x₀ hx₀ η hη ↦ ?_⟩
  intro B φ M_φ t₀
  have hB : IsOpen B := Metric.isOpen_ball
  have hBm : MeasurableSet B := hB.measurableSet
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  have hMφ_eq : M_φ = tentCutoffMass d * r ^ d := integral_tentCutoff_sq_ball y₀ hr
  have hMφ_pos : 0 < M_φ := by rw [hMφ_eq]; positivity
  have hΦr : 0 < stableLikeScale β α r := stableLikeScale_pos β α hr
  have hΦ8 : 0 < stableLikeScale β α (r / 8) := stableLikeScale_pos β α (by positivity)
  have ht₀_pos : 0 < t₀ := mul_pos hc_t hΦ8
  have hΦ_cmp : stableLikeScale β α r ≤ 64 * stableLikeScale β α (r / 8) := by
    have h1 := stableLikeScale_mul_le β hα₂.le (by norm_num : (1 : ℝ) ≤ 8)
      (by positivity : 0 < r / 8)
    have h8 : 8 * (r / 8) = r := by ring
    rw [h8] at h1
    norm_num at h1
    exact h1
  have ht₀_le_Φr : t₀ ≤ stableLikeScale β α r := by
    have h1 : t₀ ≤ stableLikeScale β α (r / 8) := by
      dsimp only [t₀]; nlinarith [hc_t_le1, hΦ8]
    exact h1.trans (stableLikeScale_mono β hα₀ (by linarith : r / 8 ≤ r))
  have ht₀_ge : (c_t / 64) * stableLikeScale β α r ≤ t₀ := by
    dsimp only [t₀]
    have h1 := mul_le_mul_of_nonneg_left hΦ_cmp hc_t.le
    linarith
  let G : ℝ → ℝ := fun s ↦ ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (pD B s x₀ z + η)
  let L₀ : ℝ := -(d : ℝ) * Real.log r - Real.log (4 * ωd * (1 / 8 : ℝ) ^ d)
  let a : ℝ := θ₀ / (8 * C_P * stableLikeScale β α r)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have hG_cont : ContinuousOn G (Icc (t₀ / 2) t₀) :=
    (continuousOn_nashEntropy hsys y₀ hr hη x₀).mono fun s hs ↦
      lt_of_lt_of_le (half_pos ht₀_pos) hs.1
  -- Level-set variance bound for every s ∈ (t₀ / 2, t₀)
  have hlevel_var : ∀ s ∈ Ioo (t₀ / 2) t₀, G s < L₀ →
      θ₀ * (L₀ - G s) ^ 2 ≤
        ∫ z in B, (φ z ^ 2 / M_φ) * (Real.log (pD B s x₀ z + η) - G s) ^ 2 := by
    intro s hs hG_lt
    have hs_pos : 0 < s := (half_pos ht₀_pos).trans hs.1
    have hs_le_Φr : s ≤ stableLikeScale β α r := hs.2.le.trans ht₀_le_Φr
    have hs_ge : (c_t / 128) * stableLikeScale β α r ≤ s := by linarith [hs.1, ht₀_ge]
    -- Upper bound on pD B s x₀ z for all z
    have hu_ub : ∀ z, pD B s x₀ z ≤ U_max * r ^ (-(d : ℝ)) := fun z ↦ by
      have hsc_pos : 0 < stableLikeScaleInv β α s := stableLikeScaleInv_pos β α hs_pos
      have hratio := div_stableLikeScaleInv_le β hα₀ hα₂.le hr hs_pos hs_le_Φr
      have hΦdiv : stableLikeScale β α r / s ≤ 128 / c_t := by
        rw [div_le_div_iff₀ hs_pos hc_t]
        linarith
      have hpow_le : (stableLikeScale β α r / s) ^ α⁻¹ ≤ (128 / c_t) ^ α⁻¹ :=
        Real.rpow_le_rpow (by positivity) hΦdiv (inv_nonneg.mpr hα₀.le)
      have hinv_le : (stableLikeScaleInv β α s)⁻¹ ≤ ((128 / c_t) ^ α⁻¹) * r⁻¹ := by
        have h1 : r / stableLikeScaleInv β α s ≤ (128 / c_t) ^ α⁻¹ := hratio.trans hpow_le
        have h2 : (r * (stableLikeScaleInv β α s)⁻¹) * r⁻¹ ≤ ((128 / c_t) ^ α⁻¹) * r⁻¹ :=
          mul_le_mul_of_nonneg_right (by rwa [div_eq_mul_inv] at h1) (inv_nonneg.mpr hr.le)
        rwa [mul_comm r, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one] at h2
      have hd_le : stableLikeScaleInv β α s ^ (-(d : ℝ)) ≤
          ((128 / c_t) ^ α⁻¹) ^ d * r ^ (-(d : ℝ)) := by
        rw [Real.rpow_neg hsc_pos.le, Real.rpow_natCast, ← inv_pow,
          Real.rpow_neg hr.le, Real.rpow_natCast, ← inv_pow, ← mul_pow]
        exact pow_le_pow_left₀ (inv_nonneg.mpr hsc_pos.le) hinv_le d
      exact (hheat_ub B hB s hs_pos x₀ z).trans (by
        dsimp only [U_max]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hd_le hC₀.le)
    -- Lower bound on ∫_{B(x₀, r/8)} pD B s x₀ z ≥ 1/2
    let B8 : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (r / 8)
    have hB8_sub38 : B8 ⊆ Metric.ball y₀ (3 * r / 8) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz hx₀ ⊢
      have htri : ‖z - y₀‖ ≤ ‖z - x₀‖ + ‖x₀ - y₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - x₀) (x₀ - y₀)
      linarith
    have hB8_subB : B8 ⊆ B := hB8_sub38.trans (Metric.ball_subset_ball (by linarith))
    have hmass_half : (1 / 2 : ℝ) ≤ ∫ z in B8, pD B s x₀ z := by
      have hs_in : s ∈ Ioc 0 (c₁ * stableLikeScale β α (r / 8)) :=
        ⟨hs_pos, hs.2.le.trans (mul_le_mul_of_nonneg_right hc_t_lec1 hΦ8.le)⟩
      have h1 := hsurv_half (r / 8) (by positivity) s hs_in x₀ x₀
        (Metric.mem_ball_self (by positivity))
      have h2 : survivalProb (pD B8) B8 s x₀ volume ≤ transitionProb (pD B) s x₀ B8 volume :=
        hsys.killedFamily.isKilledSubMarkovFamily.transitionProb_mono_domain
          (Set.mem_ofPred.mpr (Metric.isOpen_ball (x := x₀) (ε := r / 8)))
          (Set.mem_ofPred.mpr hB) hB8_subB hs_pos x₀ B8
      exact h1.trans (by simpa only [transitionProb_apply] using h2)
    -- Level set A_s = {z ∈ B8 | τ ≤ pD B s x₀ z}
    let τ : ℝ := (4 * ωd * (r / 8) ^ d)⁻¹
    have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
    let As : Set (EuclideanSpace ℝ (Fin d)) := B8 ∩ {z | τ ≤ pD B s x₀ z}
    have hAs_meas : MeasurableSet As :=
      Metric.isOpen_ball.measurableSet.inter
        (measurableSet_le measurable_const (hpB.measurable_slice hs_pos x₀))
    have hAs_sub_B8 : As ⊆ B8 := inter_subset_left
    have hAs_sub_38 : As ⊆ Metric.ball y₀ (3 * r / 8) := hAs_sub_B8.trans hB8_sub38
    have hAs_sub_B : As ⊆ B := hAs_sub_B8.trans hB8_subB
    have hB8_vol : volume.real B8 = (r / 8) ^ d * ωd :=
      measureReal_ball_euclidean (by positivity : 0 < r / 8) x₀
    have hB8_fin : volume B8 < ⊤ := Metric.isBounded_ball.measure_lt_top
    have hAs_fin : volume As < ⊤ := (measure_mono hAs_sub_B8).trans_lt hB8_fin
    have hdiff_fin : volume (B8 \ As) < ⊤ := (measure_mono sdiff_subset).trans_lt hB8_fin
    have hu_int_B8 : IntegrableOn (fun z ↦ pD B s x₀ z) B8 volume :=
      hpB.integrableOn_set hs_pos x₀ B8
    have hsplit_B8 : ∫ z in B8, pD B s x₀ z =
        (∫ z in As, pD B s x₀ z) + ∫ z in B8 \ As, pD B s x₀ z := by
      have hunion : B8 = As ∪ (B8 \ As) := (union_sdiff_cancel hAs_sub_B8).symm
      conv_lhs => rw [hunion]
      rw [setIntegral_union disjoint_sdiff_self_right
        (Metric.isOpen_ball.measurableSet.diff hAs_meas)
        (hu_int_B8.mono_set hAs_sub_B8) (hu_int_B8.mono_set sdiff_subset)]
    have hlo_int : ∫ z in B8 \ As, pD B s x₀ z ≤ 1 / 4 := by
      calc ∫ z in B8 \ As, pD B s x₀ z
          ≤ ∫ _ in B8 \ As, τ := setIntegral_mono_on (hu_int_B8.mono_set sdiff_subset)
            (integrableOn_const hdiff_fin.ne)
            (Metric.isOpen_ball.measurableSet.diff hAs_meas) fun z hz ↦ by
              have hnot : ¬(τ ≤ pD B s x₀ z) := fun hle ↦ hz.2 ⟨hz.1, hle⟩
              linarith
        _ = volume.real (B8 \ As) * τ := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ volume.real B8 * τ := mul_le_mul_of_nonneg_right
            (measureReal_mono sdiff_subset hB8_fin.ne) hτ_pos.le
        _ = 1 / 4 := by
            rw [hB8_vol]; dsimp only [τ]
            field_simp [hωd.ne', (pow_pos (by positivity : 0 < r / 8) d).ne']
    have hhi_int : ∫ z in As, pD B s x₀ z ≤ (U_max * r ^ (-(d : ℝ))) * volume.real As := by
      calc ∫ z in As, pD B s x₀ z
          ≤ ∫ _ in As, U_max * r ^ (-(d : ℝ)) := setIntegral_mono_on
            (hu_int_B8.mono_set hAs_sub_B8) (integrableOn_const hAs_fin.ne) hAs_meas fun z _ ↦
              hu_ub z
        _ = (U_max * r ^ (-(d : ℝ))) * volume.real As := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hAs_vol : (4 * U_max)⁻¹ * r ^ d ≤ volume.real As := by
      have hquarter : (1 / 4 : ℝ) ≤ (U_max * r ^ (-(d : ℝ))) * volume.real As := by linarith
      have hrd_pos : 0 < r ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hr _
      have hrd_inv : (r ^ (-(d : ℝ)))⁻¹ = r ^ d := by
        rw [Real.rpow_neg hr.le, inv_inv, Real.rpow_natCast]
      have h1 := mul_le_mul_of_nonneg_left hquarter
        (inv_nonneg.mpr (mul_nonneg hU_max.le hrd_pos.le))
      rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hU_max hrd_pos).ne', one_mul] at h1
      calc (4 * U_max)⁻¹ * r ^ d
          = (U_max * r ^ (-(d : ℝ)))⁻¹ * (1 / 4 : ℝ) := by
              rw [mul_inv (4 : ℝ) U_max, mul_inv U_max (r ^ (-(d : ℝ))), hrd_inv]; ring
        _ ≤ volume.real As := h1
    -- Lower bound on ∫_{As} ρ z ≥ θ₀
    have hρ_int_B : IntegrableOn (fun z ↦ φ z ^ 2 / M_φ) B volume := by
      have hφ_cont : Continuous φ := (lipschitzWith_tentCutoff y₀ hr).continuous
      exact (((hφ_cont.pow 2).div_const M_φ).continuousOn.integrableOn_compact
        (isCompact_closedBall y₀ r)).mono_set Metric.ball_subset_closedBall
    have hAs_rho : θ₀ ≤ ∫ z in As, φ z ^ 2 / M_φ := by
      calc θ₀ = ((1 / 16 : ℝ) / M_φ) * ((4 * U_max)⁻¹ * r ^ d) := by
              rw [hMφ_eq]; dsimp only [θ₀]
              field_simp [hCφ.ne', hU_max.ne', (pow_pos hr d).ne']
              ring
        _ ≤ ((1 / 16 : ℝ) / M_φ) * volume.real As :=
              mul_le_mul_of_nonneg_left hAs_vol (by positivity)
        _ = ∫ _ in As, (1 / 16 : ℝ) / M_φ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in As, φ z ^ 2 / M_φ := setIntegral_mono_on (integrableOn_const hAs_fin.ne)
              (hρ_int_B.mono_set hAs_sub_B) hAs_meas fun z hz ↦ by
                have hφ_q := tentCutoff_ge_quarter y₀ hr (hAs_sub_38 hz)
                exact div_le_div_of_nonneg_right (by nlinarith) hMφ_pos.le
    -- On As, log(pD B s x₀ z + η) ≥ L₀
    have hlog_ge_L₀ : ∀ z ∈ As, L₀ ≤ Real.log (pD B s x₀ z + η) := fun z hz ↦ by
      have hτ_eq : τ = (4 * ωd * (1 / 8 : ℝ) ^ d)⁻¹ * r ^ (-(d : ℝ)) := by
        dsimp only [τ]
        have h1 : (r / 8) ^ d = (1 / 8 : ℝ) ^ d * r ^ d := by rw [← mul_pow]; congr 1; ring
        rw [h1, Real.rpow_neg hr.le, Real.rpow_natCast]
        field_simp [hωd.ne', (pow_pos hr d).ne', (pow_pos (by norm_num : (0 : ℝ) < 1 / 8) d).ne']
      have hlog_τ : Real.log τ = L₀ := by
        rw [hτ_eq, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hr _).ne',
          Real.log_inv, Real.log_rpow hr]
        dsimp only [L₀]; ring
      rw [← hlog_τ]
      have hτz : τ ≤ pD B s x₀ z := hz.2
      exact Real.log_le_log hτ_pos (by linarith)
    -- Variance bound
    have hvar_int : IntegrableOn
        (fun z ↦ (φ z ^ 2 / M_φ) * (Real.log (pD B s x₀ z + η) - G s) ^ 2) B volume := by
      have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
      have hφ_m : Measurable φ := (lipschitzWith_tentCutoff y₀ hr).continuous.measurable
      have hm : Measurable
          (fun z ↦ (φ z ^ 2 / M_φ) * (Real.log (pD B s x₀ z + η) - G s) ^ 2) :=
        ((hφ_m.pow_const 2).div_const M_φ).mul
          (((Real.measurable_log.comp
            ((hpB.measurable_slice hs_pos x₀).add measurable_const)).sub
            measurable_const).pow_const 2)
      let Uhi : ℝ := U_max * r ^ (-(d : ℝ)) + η
      have hUhi_pos : 0 < Uhi := by
        dsimp only [Uhi]; have := Real.rpow_pos_of_pos hr (-(d : ℝ)); positivity
      let K : ℝ := M_φ⁻¹ * (max |Real.log η| |Real.log Uhi| + |G s|) ^ 2
      refine (integrableOn_const hBfin.ne (C := K)).mono' hm.aestronglyMeasurable
        (ae_of_all _ fun z ↦ ?_)
      have hφ2 : φ z ^ 2 ≤ 1 := by
        have := tentCutoff_le_one y₀ hr z; have := tentCutoff_nonneg y₀ r z; nlinarith
      have hρ_le : φ z ^ 2 / M_φ ≤ M_φ⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) hφ2
      have hU_lo : η ≤ pD B s x₀ z + η := le_add_of_nonneg_left (hpB.nonneg hs_pos x₀ z)
      have hU_hi : pD B s x₀ z + η ≤ Uhi := add_le_add (hu_ub z) le_rfl
      have hlog_bd : |Real.log (pD B s x₀ z + η)| ≤ max |Real.log η| |Real.log Uhi| := by
        rw [abs_le]
        exact ⟨by linarith [Real.log_le_log hη hU_lo, neg_abs_le (Real.log η),
            le_max_left |Real.log η| |Real.log Uhi|],
          by linarith [Real.log_le_log (hη.trans_le hU_lo) hU_hi, le_abs_self (Real.log Uhi),
            le_max_right |Real.log η| |Real.log Uhi|]⟩
      have hsq_bd : (Real.log (pD B s x₀ z + η) - G s) ^ 2 ≤
          (max |Real.log η| |Real.log Uhi| + |G s|) ^ 2 := by
        have h1 : |Real.log (pD B s x₀ z + η) - G s| ≤ max |Real.log η| |Real.log Uhi| + |G s| :=
          (abs_sub _ _).trans (add_le_add hlog_bd le_rfl)
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs] at h2
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hMφ_pos.le) (sq_nonneg _))]
      exact mul_le_mul hρ_le hsq_bd (sq_nonneg _) (inv_nonneg.mpr hMφ_pos.le)
    calc θ₀ * (L₀ - G s) ^ 2
        ≤ (∫ z in As, φ z ^ 2 / M_φ) * (L₀ - G s) ^ 2 :=
          mul_le_mul_of_nonneg_right hAs_rho (sq_nonneg _)
      _ = ∫ z in As, (φ z ^ 2 / M_φ) * (L₀ - G s) ^ 2 := (integral_mul_const _ _).symm
      _ ≤ ∫ z in As, (φ z ^ 2 / M_φ) * (Real.log (pD B s x₀ z + η) - G s) ^ 2 :=
          setIntegral_mono_on ((hρ_int_B.mono_set hAs_sub_B).mul_const _)
            (hvar_int.mono_set hAs_sub_B) hAs_meas fun z hz ↦ by
              refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (sq_nonneg _) hMφ_pos.le)
              have h1 : 0 ≤ L₀ - G s := by linarith
              have h2 : L₀ - G s ≤ Real.log (pD B s x₀ z + η) - G s := by linarith [hlog_ge_L₀ z hz]
              exact pow_le_pow_left₀ h1 h2 2
      _ ≤ ∫ z in B, (φ z ^ 2 / M_φ) * (Real.log (pD B s x₀ z + η) - G s) ^ 2 :=
          setIntegral_mono_set hvar_int
            (ae_of_all _ fun z ↦ mul_nonneg (div_nonneg (sq_nonneg _) hMφ_pos.le) (sq_nonneg _))
            (Eventually.of_forall hAs_sub_B)
  -- Verify Riccati right-Dini condition on (t₀ / 2, t₀)
  have hdini : ∀ s ∈ Ioo (t₀ / 2) t₀, G s < L₀ - M₀ → ∀ b' ∈ Ioo 0 a,
      ∀ᶠ h in nhdsWithin 0 (Ioi 0), b' * (L₀ - G s) ^ 2 < (G (s + h) - G s) / h := by
    intro s hs hGs_lt b' hb'
    have hs_pos : 0 < s := (half_pos ht₀_pos).trans hs.1
    have hGs_lt_L0 : G s < L₀ := by linarith
    have hΔ_pos : 0 < L₀ - G s := sub_pos.mpr hGs_lt_L0
    let v : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ Real.log (pD B s x₀ z + η)
    have hv_meas : Measurable v :=
      Real.measurable_log.comp ((hpB.measurable_slice hs_pos x₀).add measurable_const)
    have hv_bdd : ∃ M_v, ∀ z ∈ B, |v z| ≤ M_v := by
      let Uhi : ℝ := C₀ * stableLikeScaleInv β α s ^ (-(d : ℝ)) + η
      have hUhi_pos : 0 < Uhi := by
        dsimp only [Uhi]; have := stableLikeScaleInv_pos β α hs_pos; positivity
      refine ⟨max |Real.log η| |Real.log Uhi|, fun z _ ↦ ?_⟩
      rw [abs_le]
      have hlo : η ≤ pD B s x₀ z + η := le_add_of_nonneg_left (hpB.nonneg hs_pos x₀ z)
      have hhi : pD B s x₀ z + η ≤ Uhi := add_le_add (hheat_ub B hB s hs_pos x₀ z) le_rfl
      exact ⟨by linarith [Real.log_le_log hη hlo, neg_abs_le (Real.log η),
          le_max_left |Real.log η| |Real.log Uhi|],
        by linarith [Real.log_le_log (hη.trans_le hlo) hhi, le_abs_self (Real.log Uhi),
          le_max_right |Real.log η| |Real.log Uhi|]⟩
    have hpoinc := hP r hr y₀ v hv_meas hv_bdd
    let Gpair : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ min (φ q.1) (φ q.2) ^ 2 * (v q.1 - v q.2) ^ 2
    have hGpair_cont : ContinuousOn Gpair (B ×ˢ B) := by
      have hu_cont : ContinuousOn (fun z ↦ pD B s x₀ z) B := by
        have hjoint := hsys.killedFamily.continuousOn hB
        have hcomp : ContinuousOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, x₀, z)) B :=
          continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id)
        have hmaps : MapsTo (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, x₀, z)) B
            (Ioi 0 ×ˢ (B ×ˢ B)) := fun z hz ↦
          ⟨hs_pos, Metric.ball_subset_ball (by linarith) hx₀, hz⟩
        exact hjoint.comp hcomp hmaps
      have hv_cont : ContinuousOn v B :=
        (hu_cont.add continuousOn_const).log fun z _ ↦
          (hη.trans_le (le_add_of_nonneg_left (hpB.nonneg hs_pos x₀ z))).ne'
      have hφ_cont : Continuous φ := (lipschitzWith_tentCutoff y₀ hr).continuous
      have hmin_c : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          min (φ q.1) (φ q.2) ^ 2) (B ×ˢ B) :=
        (((hφ_cont.comp continuous_fst).min (hφ_cont.comp continuous_snd)).pow 2).continuousOn
      have hv1 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v q.1) (B ×ˢ B) := hv_cont.comp continuousOn_fst (fun _ h ↦ h.1)
      have hv2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v q.2) (B ×ˢ B) := hv_cont.comp continuousOn_snd (fun _ h ↦ h.2)
      exact hmin_c.mul ((hv1.sub hv2).pow 2)
    have hfatou := hsys.lintegral_mul_jumpKernel_le_liminf hB hGpair_cont
      (fun _ _ _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    -- Chain: ENNReal.ofReal (θ₀ * Δ²) ≤ ENNReal.ofReal (C_P * Φ(r) / M_φ) * liminf ...
    have hliminf_ge : ENNReal.ofReal (θ₀ * (L₀ - G s) ^ 2) ≤
        ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
          liminf (fun h : ℝ ↦ ∫⁻ q in B ×ˢ B,
            ENNReal.ofReal (h⁻¹ * Gpair q * pD B h q.1 q.2) ∂(volume.prod volume))
            (nhdsWithin 0 (Ioi 0)) := by
      have h1 : ENNReal.ofReal (θ₀ * (L₀ - G s) ^ 2) ≤
          ENNReal.ofReal (∫ z in B, (φ z ^ 2 / M_φ) * (v z - G s) ^ 2) :=
        ENNReal.ofReal_le_ofReal (hlevel_var s hs hGs_lt_L0)
      have h2 : ENNReal.ofReal (∫ z in B, (φ z ^ 2 / M_φ) * (v z - G s) ^ 2) ≤
          ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
            ∫⁻ q in B ×ˢ B, ENNReal.ofReal (Gpair q * stableLikeJumpKernel β α ψ κ q.1 q.2)
              ∂(volume.prod volume) := by
        simpa only [Gpair, mul_assoc] using hpoinc
      exact (h1.trans h2).trans (mul_le_mul_right hfatou _)
    -- Divide out C_P * Φ(r) / M_φ > 0 to get strict lower bound on liminf
    let E_c : ℝ := C_E / tentCutoffMass d / stableLikeScale β α r
    let δ : ℝ := (a - b') * (L₀ - G s) ^ 2
    have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hb'.2) (pow_pos hΔ_pos 2)
    have hM0_sq : E_c / a = M₀ ^ 2 := by
      dsimp only [M₀, E_c, a]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [hCφ.ne', hΦr.ne', hθ₀.ne', hC_P.ne']
    have hEc_lt : E_c < a * (L₀ - G s) ^ 2 := by
      have h1 : M₀ ^ 2 < (L₀ - G s) ^ 2 := pow_lt_pow_left₀ (by linarith) hM₀ two_ne_zero
      rw [← hM0_sq, div_lt_iff₀ ha_pos] at h1
      linarith
    have hstrict_real : 4 * M_φ * (b' * (L₀ - G s) ^ 2 + E_c + δ / 2) <
        M_φ / (C_P * stableLikeScale β α r) * (θ₀ * (L₀ - G s) ^ 2) := by
      have hcoef : M_φ / (C_P * stableLikeScale β α r) * θ₀ = 4 * M_φ * (2 * a) := by
        dsimp only [a]; field_simp [hC_P.ne', hΦr.ne']
        ring
      have h_inner : b' * (L₀ - G s) ^ 2 + E_c + δ / 2 < 2 * a * (L₀ - G s) ^ 2 := by
        dsimp only [δ]; linarith
      calc 4 * M_φ * (b' * (L₀ - G s) ^ 2 + E_c + δ / 2)
          < 4 * M_φ * (2 * a * (L₀ - G s) ^ 2) :=
            mul_lt_mul_of_pos_left h_inner (by positivity)
        _ = (4 * M_φ * (2 * a)) * (L₀ - G s) ^ 2 := by ring
        _ = M_φ / (C_P * stableLikeScale β α r) * (θ₀ * (L₀ - G s) ^ 2) := by
            rw [← hcoef]; ring
    have hstrict_enn : ENNReal.ofReal (4 * M_φ * (b' * (L₀ - G s) ^ 2 + E_c + δ / 2)) <
        liminf (fun h : ℝ ↦ ∫⁻ q in B ×ˢ B,
          ENNReal.ofReal (h⁻¹ * Gpair q * pD B h q.1 q.2) ∂(volume.prod volume))
          (nhdsWithin 0 (Ioi 0)) := by
      have hpos_r : 0 < M_φ / (C_P * stableLikeScale β α r) * (θ₀ * (L₀ - G s) ^ 2) := by
        positivity
      have h1 : ENNReal.ofReal (4 * M_φ * (b' * (L₀ - G s) ^ 2 + E_c + δ / 2)) <
          ENNReal.ofReal (M_φ / (C_P * stableLikeScale β α r) * (θ₀ * (L₀ - G s) ^ 2)) :=
        (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr hstrict_real
      have h2 : ENNReal.ofReal (M_φ / (C_P * stableLikeScale β α r) * (θ₀ * (L₀ - G s) ^ 2)) ≤
          liminf (fun h : ℝ ↦ ∫⁻ q in B ×ˢ B,
            ENNReal.ofReal (h⁻¹ * Gpair q * pD B h q.1 q.2) ∂(volume.prod volume))
            (nhdsWithin 0 (Ioi 0)) := by
        have hmul := mul_le_mul_right hliminf_ge
          (ENNReal.ofReal (M_φ / (C_P * stableLikeScale β α r)))
        rw [← ENNReal.ofReal_mul (by positivity)] at hmul
        conv_rhs at hmul => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        have hcancel : (M_φ / (C_P * stableLikeScale β α r)) *
            (C_P * stableLikeScale β α r / M_φ) = 1 := by
          field_simp [hMφ_pos.ne', hC_P.ne', hΦr.ne']
        rwa [hcancel, ENNReal.ofReal_one, one_mul] at hmul
      exact h1.trans_le h2
    have hev_liminf := Filter.eventually_lt_of_lt_liminf hstrict_enn
    -- Quadratic error vanishes as h ↓ 0 via convex_secant_diff_tendsto_zero
    let q_s : ℝ → ℝ := fun t ↦ ∫ z in B, pD B (s / 2) x₀ z *
      subMarkovOp B (pD B) t (fun w ↦ pD B (s / 2) x₀ w) volume z
    have hqs_conv : ConvexOn ℝ (Ici 0) q_s :=
      hsys.convexOn_integral_mul_subMarkovOp hB
        (memLp_two_slice_ball hsys y₀ (half_pos hs_pos) x₀)
    have herr_lim : Tendsto (fun h : ℝ ↦ M_φ⁻¹ * η⁻¹ ^ 2 *
        (h⁻¹ * (q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [mul_zero] using
        (convex_secant_diff_tendsto_zero hqs_conv hs_pos).const_mul (M_φ⁻¹ * η⁻¹ ^ 2)
    have hev_err : ∀ᶠ h in nhdsWithin 0 (Ioi 0),
        M_φ⁻¹ * η⁻¹ ^ 2 * (h⁻¹ * (q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s)) < δ / 2 :=
      herr_lim.eventually (Iio_mem_nhds (half_pos hδ_pos))
    filter_upwards [hev_liminf, hev_err, self_mem_nhdsWithin] with h hlt_l herr (hh : 0 < h)
    have hdq := nashEntropy_diff_quotient_lower hsys hE y₀ hr hs_pos hh hη x₀
    have hsq_eq : ∫ z in B, (pD B (s + h) x₀ z - pD B s x₀ z) ^ 2 =
        q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s := by
      have h1 := integral_sq_sub_slice_eq_ball hsys y₀ (r := r) (half_pos hs_pos)
        (by linarith : s / 2 ≤ s + h) (by linarith : s / 2 ≤ s) x₀
      have ha1 : 2 * (s + h - s / 2) = s + 2 * h := by ring
      have ha2 : s + h + s - 2 * (s / 2) = s + h := by ring
      have ha3 : 2 * (s - s / 2) = s := by ring
      simpa only [ha1, ha2, ha3] using h1
    have hmul_dq : ∫⁻ q in B ×ˢ B,
          ENNReal.ofReal (h⁻¹ * Gpair q * pD B h q.1 q.2) ∂(volume.prod volume) ≤
        ENNReal.ofReal (4 * M_φ * ((G (s + h) - G s) / h + E_c +
          M_φ⁻¹ * η⁻¹ ^ 2 * (h⁻¹ * (q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s)))) := by
      have h1 := mul_le_mul_right hdq (ENNReal.ofReal (4 * M_φ))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        mul_inv_cancel₀ (by positivity : (4 * M_φ) ≠ 0), ENNReal.ofReal_one, one_mul,
        ← ENNReal.ofReal_mul (by positivity)] at h1
      have hrewrite : (G (s + h) - G s) / h + C_E / tentCutoffMass d / stableLikeScale β α r +
            M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (pD B (s + h) x₀ z - pD B s x₀ z) ^ 2 =
          (G (s + h) - G s) / h + E_c +
            M_φ⁻¹ * η⁻¹ ^ 2 * (h⁻¹ * (q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s)) := by
        rw [hsq_eq]; dsimp only [E_c]; ring
      change ∫⁻ q in B ×ˢ B,
            ENNReal.ofReal (h⁻¹ * Gpair q * pD B h q.1 q.2) ∂(volume.prod volume) ≤
          ENNReal.ofReal (4 * M_φ * ((G (s + h) - G s) / h +
            C_E / tentCutoffMass d / stableLikeScale β α r +
            M_φ⁻¹ * η⁻¹ ^ 2 * h⁻¹ * ∫ z in B, (pD B (s + h) x₀ z - pD B s x₀ z) ^ 2)) at h1
      rwa [hrewrite] at h1
    have hlt_enn := hlt_l.trans_le hmul_dq
    have hlt_r : 4 * M_φ * (b' * (L₀ - G s) ^ 2 + E_c + δ / 2) <
        4 * M_φ * ((G (s + h) - G s) / h + E_c +
          M_φ⁻¹ * η⁻¹ ^ 2 * (h⁻¹ * (q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s))) := by
      by_contra hge
      push Not at hge
      exact hlt_enn.not_ge (ENNReal.ofReal_le_ofReal hge)
    have hlt_inner : b' * (L₀ - G s) ^ 2 + E_c + δ / 2 <
        (G (s + h) - G s) / h + E_c +
          M_φ⁻¹ * η⁻¹ ^ 2 * (h⁻¹ * (q_s (s + 2 * h) - 2 * q_s (s + h) + q_s s)) :=
      lt_of_mul_lt_mul_left hlt_r (by positivity)
    linarith
  -- Apply riccati_barrier_lower on [t₀ / 2, t₀]
  have hbar := riccati_barrier_lower (by linarith : t₀ / 2 < t₀) ha_pos hM₀ hG_cont hdini
  have hterm_le : 2 / (a * (t₀ - t₀ / 2)) ≤ 2048 * C_P / (θ₀ * c_t) := by
    have hden_ge : θ₀ * c_t / (1024 * C_P) ≤ a * (t₀ - t₀ / 2) := by
      have h1 : t₀ - t₀ / 2 = t₀ / 2 := by ring
      rw [h1]
      have h2 : (c_t / 128) * stableLikeScale β α r ≤ t₀ / 2 := by linarith [ht₀_ge]
      calc θ₀ * c_t / (1024 * C_P)
          = a * ((c_t / 128) * stableLikeScale β α r) := by
              dsimp only [a]; field_simp [hC_P.ne', hΦr.ne']; ring
        _ ≤ a * (t₀ / 2) := mul_le_mul_of_nonneg_left h2 ha_pos.le
    calc 2 / (a * (t₀ - t₀ / 2))
        ≤ 2 / (θ₀ * c_t / (1024 * C_P)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
      _ = 2048 * C_P / (θ₀ * c_t) := by field_simp [hθ₀.ne', hc_t.ne', hC_P.ne']; ring
  have hmax_le : max M₀ (2 / (a * (t₀ - t₀ / 2))) ≤ max M₀ (2048 * C_P / (θ₀ * c_t)) :=
    max_le_max_left M₀ hterm_le
  dsimp only [L₀, C_G] at hbar ⊢
  linarith

/-! ### 2. Near-Diagonal Killed Heat-Kernel Bound and $K$-Step Chaining -/

/-- Uniform near-diagonal lower bound for the killed ball heat kernel: there exist constants
$c_t > 0$ and $c_8 > 0$ depending only on the jump Hunt system such that for every $r > 0$,
every $y_0 \in \mathbb{R}^d$, and all $x_0, x_1 \in B(y_0, r/4)$,
$$c_8 r^{-d} \le p_{B(y_0, r)}(2 c_t \Phi_{\beta,\alpha}(r/8), x_0, x_1).$$ -/
theorem exists_nearDiagonal_ball_lower (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ c_t > 0, ∃ c₈ > 0, ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ x₀ ∈ Metric.ball y₀ (r / 4), ∀ x₁ ∈ Metric.ball y₀ (r / 4),
        c₈ * r ^ (-(d : ℝ)) ≤
          pD (Metric.ball y₀ r) (2 * (c_t * stableLikeScale β α (r / 8))) x₀ x₁ := by
  obtain ⟨c_t, hc_t, C_G, hG_lb⟩ := exists_nashEntropy_lower hsys
  let c₈ : ℝ := tentCutoffMass d * Real.exp (-2 * C_G)
  have hc₈ : 0 < c₈ := mul_pos (tentCutoffMass_pos d) (Real.exp_pos _)
  refine ⟨c_t, hc_t, c₈, hc₈, fun r hr y₀ x₀ hx₀ x₁ hx₁ ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y₀ r
  have hB : IsOpen B := Metric.isOpen_ball
  have hBm : MeasurableSet B := hB.measurableSet
  have hBfin : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
  let φ := tentCutoff y₀ r
  let M_φ := ∫ x in B, φ x ^ 2
  have hMφ_eq : M_φ = tentCutoffMass d * r ^ d := integral_tentCutoff_sq_ball y₀ hr
  have hMφ_pos : 0 < M_φ := by
    rw [hMφ_eq]; exact mul_pos (tentCutoffMass_pos d) (pow_pos hr d)
  let t₀ : ℝ := c_t * stableLikeScale β α (r / 8)
  have ht₀ : 0 < t₀ := mul_pos hc_t (stableLikeScale_pos β α (by positivity))
  have hρ_int : IntegrableOn (fun z ↦ φ z ^ 2 / M_φ) B volume := by
    have hφ_cont : Continuous φ := (lipschitzWith_tentCutoff y₀ hr).continuous
    exact (((hφ_cont.pow 2).div_const M_φ).continuousOn.integrableOn_compact
      (isCompact_closedBall y₀ r)).mono_set Metric.ball_subset_closedBall
  have hρ_mass : ∫ z in B, φ z ^ 2 / M_φ = 1 := by
    rw [integral_div]; exact div_self hMφ_pos.ne'
  -- For every η > 0, elementary Jensen via Real.add_one_le_exp gives c₈ r^{-d} ≤ p_B(2 t₀) + O(η)
  have hη_bound : ∀ η > 0, c₈ * r ^ (-(d : ℝ)) ≤
      pD B (2 * t₀) x₀ x₁ + 2 * η + η ^ 2 * volume.real B := fun η hη ↦ by
    let U₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ pD B t₀ x₀ z + η
    let U₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ pD B t₀ x₁ z + η
    let G₀ : ℝ := ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (U₀ z)
    let G₁ : ℝ := ∫ z in B, (φ z ^ 2 / M_φ) * Real.log (U₁ z)
    let E : ℝ := Real.exp (G₀ + G₁)
    have hE_pos : 0 < E := Real.exp_pos _
    have hU₀_pos : ∀ z, 0 < U₀ z := fun z ↦
      hη.trans_le (le_add_of_nonneg_left (hpB.nonneg ht₀ x₀ z))
    have hU₁_pos : ∀ z, 0 < U₁ z := fun z ↦
      hη.trans_le (le_add_of_nonneg_left (hpB.nonneg ht₀ x₁ z))
    have hprod_int : IntegrableOn (fun z ↦ U₀ z * U₁ z) B volume := by
      have h00 : IntegrableOn (fun z ↦ pD B t₀ x₀ z * pD B t₀ x₁ z) B volume :=
        (memLp_two_slice_ball hsys y₀ ht₀ x₀).integrable_mul
          (memLp_two_slice_ball hsys y₀ ht₀ x₁)
      have h0 : IntegrableOn (fun z ↦ pD B t₀ x₀ z) B volume := hpB.integrableOn_slice ht₀ x₀
      have h1 : IntegrableOn (fun z ↦ pD B t₀ x₁ z) B volume := hpB.integrableOn_slice ht₀ x₁
      have heq : (fun z ↦ U₀ z * U₁ z) =
          fun z ↦ (pD B t₀ x₀ z * pD B t₀ x₁ z + η * pD B t₀ x₀ z) +
            (η * pD B t₀ x₁ z + η ^ 2) := by ext z; dsimp only [U₀, U₁]; ring
      rw [heq]
      exact (h00.add (h0.const_mul η)).add ((h1.const_mul η).add (integrableOn_const hBfin.ne))
    have hρ_prod_int : IntegrableOn (fun z ↦ (φ z ^ 2 / M_φ) * (U₀ z * U₁ z)) B volume := by
      have hφ_m : Measurable φ := (lipschitzWith_tentCutoff y₀ hr).continuous.measurable
      have hm : Measurable (fun z ↦ (φ z ^ 2 / M_φ) * (U₀ z * U₁ z)) :=
        ((hφ_m.pow_const 2).div_const M_φ).mul
          (((hpB.measurable_slice ht₀ x₀).add measurable_const).mul
            ((hpB.measurable_slice ht₀ x₁).add measurable_const))
      refine (hprod_int.const_mul M_φ⁻¹).mono' hm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      have hφ2 : φ z ^ 2 ≤ 1 := by
        have := tentCutoff_le_one y₀ hr z; have := tentCutoff_nonneg y₀ r z; nlinarith
      have hρ_le : φ z ^ 2 / M_φ ≤ M_φ⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) hφ2
      rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hMφ_pos.le)
        (mul_nonneg (hU₀_pos z).le (hU₁_pos z).le))]
      exact mul_le_mul_of_nonneg_right hρ_le (mul_nonneg (hU₀_pos z).le (hU₁_pos z).le)
    have hlog0_int : IntegrableOn (fun z ↦ (φ z ^ 2 / M_φ) * Real.log (U₀ z)) B volume :=
      integrableOn_rho_mul_log_slice hsys y₀ hr ht₀ hη x₀
    have hlog1_int : IntegrableOn (fun z ↦ (φ z ^ 2 / M_φ) * Real.log (U₁ z)) B volume :=
      integrableOn_rho_mul_log_slice hsys y₀ hr ht₀ hη x₁
    have hjensen : E ≤ ∫ z in B, (φ z ^ 2 / M_φ) * (U₀ z * U₁ z) := by
      have hpt : ∀ z ∈ B,
          (φ z ^ 2 / M_φ) + (φ z ^ 2 / M_φ) * Real.log (U₀ z) +
            (φ z ^ 2 / M_φ) * Real.log (U₁ z) - (G₀ + G₁) * (φ z ^ 2 / M_φ) ≤
          E⁻¹ * ((φ z ^ 2 / M_φ) * (U₀ z * U₁ z)) := fun z _ ↦ by
        have hexp := Real.add_one_le_exp (Real.log (U₀ z) + Real.log (U₁ z) - (G₀ + G₁))
        have hval : Real.exp (Real.log (U₀ z) + Real.log (U₁ z) - (G₀ + G₁)) =
            E⁻¹ * (U₀ z * U₁ z) := by
          dsimp only [E]
          rw [Real.exp_sub, Real.exp_add, Real.exp_log (hU₀_pos z), Real.exp_log (hU₁_pos z),
            div_eq_inv_mul]
        rw [hval] at hexp
        have hmul := mul_le_mul_of_nonneg_left hexp (div_nonneg (sq_nonneg (φ z)) hMφ_pos.le)
        linarith
      have hρ_l0 : IntegrableOn (fun z ↦
          (φ z ^ 2 / M_φ) + (φ z ^ 2 / M_φ) * Real.log (U₀ z)) B volume :=
        hρ_int.add hlog0_int
      have hρ_l01 : IntegrableOn (fun z ↦
          (φ z ^ 2 / M_φ) + (φ z ^ 2 / M_φ) * Real.log (U₀ z) +
            (φ z ^ 2 / M_φ) * Real.log (U₁ z)) B volume :=
        hρ_l0.add hlog1_int
      have hρ_g : IntegrableOn (fun z ↦ (G₀ + G₁) * (φ z ^ 2 / M_φ)) B volume :=
        hρ_int.const_mul (G₀ + G₁)
      have hint_lhs : IntegrableOn (fun z ↦
          (φ z ^ 2 / M_φ) + (φ z ^ 2 / M_φ) * Real.log (U₀ z) +
            (φ z ^ 2 / M_φ) * Real.log (U₁ z) - (G₀ + G₁) * (φ z ^ 2 / M_φ)) B volume :=
        hρ_l01.sub hρ_g
      have hint_ineq := setIntegral_mono_on hint_lhs (hρ_prod_int.const_mul E⁻¹) hBm hpt
      rw [integral_sub hρ_l01 hρ_g, integral_add hρ_l0 hlog1_int, integral_add hρ_int hlog0_int,
        integral_const_mul, integral_const_mul, hρ_mass] at hint_ineq
      have h1 : (1 : ℝ) ≤ E⁻¹ * ∫ z in B, (φ z ^ 2 / M_φ) * (U₀ z * U₁ z) := by
        dsimp only [G₀, G₁] at hint_ineq ⊢; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hE_pos.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hE_pos.ne', one_mul] at h2
    have hupper : ∫ z in B, (φ z ^ 2 / M_φ) * (U₀ z * U₁ z) ≤
        M_φ⁻¹ * (pD B (2 * t₀) x₀ x₁ + 2 * η + η ^ 2 * volume.real B) := by
      have h1 : ∫ z in B, (φ z ^ 2 / M_φ) * (U₀ z * U₁ z) ≤ M_φ⁻¹ * ∫ z in B, U₀ z * U₁ z := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hρ_prod_int (hprod_int.const_mul M_φ⁻¹) hBm fun z _ ↦ ?_
        have hφ2 : φ z ^ 2 ≤ 1 := by
          have := tentCutoff_le_one y₀ hr z; have := tentCutoff_nonneg y₀ r z; nlinarith
        have hρ_le : φ z ^ 2 / M_φ ≤ M_φ⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.mpr hMφ_pos.le) hφ2
        exact mul_le_mul_of_nonneg_right hρ_le (mul_nonneg (hU₀_pos z).le (hU₁_pos z).le)
      have h00 : IntegrableOn (fun z ↦ pD B t₀ x₀ z * pD B t₀ x₁ z) B volume :=
        (memLp_two_slice_ball hsys y₀ ht₀ x₀).integrable_mul
          (memLp_two_slice_ball hsys y₀ ht₀ x₁)
      have h0 : IntegrableOn (fun z ↦ pD B t₀ x₀ z) B volume := hpB.integrableOn_slice ht₀ x₀
      have h1_i : IntegrableOn (fun z ↦ pD B t₀ x₁ z) B volume := hpB.integrableOn_slice ht₀ x₁
      have heval : ∫ z in B, U₀ z * U₁ z =
          pD B (2 * t₀) x₀ x₁ + η * survivalProb (pD B) B t₀ x₀ volume +
            η * survivalProb (pD B) B t₀ x₁ volume + η ^ 2 * volume.real B := by
        have h0_m : IntegrableOn (fun z ↦ η * pD B t₀ x₀ z) B volume := h0.const_mul η
        have h1_m : IntegrableOn (fun z ↦ η * pD B t₀ x₁ z) B volume := h1_i.const_mul η
        have hc_m : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ η ^ 2) B volume :=
          integrableOn_const hBfin.ne
        have ha1 : IntegrableOn (fun z ↦
            pD B t₀ x₀ z * pD B t₀ x₁ z + η * pD B t₀ x₀ z) B volume := h00.add h0_m
        have ha2 : IntegrableOn (fun z ↦ η * pD B t₀ x₁ z + η ^ 2) B volume := h1_m.add hc_m
        have hfun : (fun z ↦ U₀ z * U₁ z) =
            fun z ↦ (pD B t₀ x₀ z * pD B t₀ x₁ z + η * pD B t₀ x₀ z) +
              (η * pD B t₀ x₁ z + η ^ 2) := by ext z; dsimp only [U₀, U₁]; ring
        rw [hfun, integral_add ha1 ha2, integral_add h00 h0_m, integral_add h1_m hc_m,
          integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
        have hck : ∫ z in B, pD B t₀ x₀ z * pD B t₀ x₁ z = pD B (2 * t₀) x₀ x₁ := by
          rw [two_mul, hpB.chapmanKolmogorov ht₀ ht₀ x₀ x₁]
          refine setIntegral_congr_fun hBm fun z _ ↦ by rw [hpB.symm ht₀ z x₁]
        rw [hck, ← survivalProb_apply, ← survivalProb_apply]
        ring
      have hsum_le : ∫ z in B, U₀ z * U₁ z ≤
          pD B (2 * t₀) x₀ x₁ + 2 * η + η ^ 2 * volume.real B := by
        rw [heval]
        nlinarith [hpB.survivalProb_le_one ht₀ x₀, hpB.survivalProb_le_one ht₀ x₁]
      exact h1.trans (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hMφ_pos.le))
    have hE_lb : c₈ * r ^ (-(d : ℝ)) ≤ M_φ * E := by
      have hG0_lb : -(d : ℝ) * Real.log r - C_G ≤ G₀ := hG_lb r hr y₀ x₀ hx₀ η hη
      have hG1_lb : -(d : ℝ) * Real.log r - C_G ≤ G₁ := hG_lb r hr y₀ x₁ hx₁ η hη
      have hexp_le : Real.exp (-2 * (d : ℝ) * Real.log r - 2 * C_G) ≤ E :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_eq : Real.exp (-2 * (d : ℝ) * Real.log r - 2 * C_G) =
          r ^ (-2 * (d : ℝ)) * Real.exp (-2 * C_G) := by
        rw [Real.rpow_def_of_pos hr, ← Real.exp_add]
        congr 1; ring
      have hrd_eq : r ^ d * r ^ (-2 * (d : ℝ)) = r ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]
        congr 1; ring
      calc c₈ * r ^ (-(d : ℝ))
          = (tentCutoffMass d * r ^ d) * (r ^ (-2 * (d : ℝ)) * Real.exp (-2 * C_G)) := by
              dsimp only [c₈]; rw [← hrd_eq]; ring
        _ = M_φ * Real.exp (-2 * (d : ℝ) * Real.log r - 2 * C_G) := by rw [hMφ_eq, hexp_eq]
        _ ≤ M_φ * E := mul_le_mul_of_nonneg_left hexp_le hMφ_pos.le
    have hcomb := mul_le_mul_of_nonneg_left (hjensen.trans hupper) hMφ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hMφ_pos.ne', one_mul] at hcomb
    exact hE_lb.trans hcomb
  -- Let η ↓ 0
  have hlim : Tendsto (fun η : ℝ ↦ pD B (2 * t₀) x₀ x₁ + 2 * η + η ^ 2 * volume.real B)
      (nhdsWithin 0 (Ioi 0)) (nhds (pD B (2 * t₀) x₀ x₁)) := by
    have hc : Continuous (fun η : ℝ ↦ pD B (2 * t₀) x₀ x₁ + 2 * η + η ^ 2 * volume.real B) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        ((continuous_id.pow 2).mul continuous_const)
    simpa only [mul_zero, add_zero, zero_pow two_ne_zero, zero_mul] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with η hη; exact hη_bound η hη)

/-- **Uniform Scale-Invariant Ball Exit Survival Bound**: for every multiplier $\kappa_0 > 0$,
there exists $c > 0$ such that for all $r > 0$, all $t \in (0, \kappa_0 \Phi_{\beta,\alpha}(r)]$,
and all $y \in \mathbb{R}^d$,
$$c \le \mathrm{survivalProb}\,(p_{B(y, r)})\,B(y, r)\,t\,y.$$
This statement is definitionally identical to `SatisfiesBallExitScaleBound β α pD`. -/
theorem exists_ballExit_scaleBound (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∀ κ₀ > 0, ∃ c > 0, ∀ r > 0,
      ∀ t ∈ Ioc 0 (κ₀ * stableLikeScale β α r),
        ∀ y : EuclideanSpace ℝ (Fin d),
          c ≤ survivalProb (pD (Metric.ball y r)) (Metric.ball y r) t y volume := by
  have hα₂ := hsys.admissible.alpha_lt_two
  obtain ⟨c_t, hc_t, c₈, hc₈, hnd⟩ := exists_nearDiagonal_ball_lower hsys
  let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hωd : 0 < ωd := measureReal_unitBall_pos d
  let q : ℝ := c₈ * ωd * (1 / 4 : ℝ) ^ d
  have hq : 0 < q := by dsimp only [q]; positivity
  -- K-step Chapman-Kolmogorov chaining inside B(y, r / 4)
  have hchain : ∀ (r : ℝ) (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) (k : ℕ),
      ∀ x ∈ Metric.ball y (r / 4),
        let B := Metric.ball y r
        let t₀ := c_t * stableLikeScale β α (r / 8)
        q ^ (k + 1) ≤ transitionProb (pD B) (((k + 1 : ℕ) : ℝ) * (2 * t₀)) x
          (Metric.ball y (r / 4)) volume := by
    intro r hr y k
    let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y r
    let H : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y (r / 4)
    have hB : IsOpen B := Metric.isOpen_ball
    have hH : IsOpen H := Metric.isOpen_ball
    have hH_sub : H ⊆ B := Metric.ball_subset_ball (by linarith)
    have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity hB
    let t₀ : ℝ := c_t * stableLikeScale β α (r / 8)
    have ht₀ : 0 < t₀ := mul_pos hc_t (stableLikeScale_pos β α (by positivity))
    induction k with
    | zero =>
      intro x hx
      simp only [Nat.reduceAdd, Nat.cast_one, one_mul, pow_one, transitionProb_apply]
      have hH_vol : volume.real H = (r / 4) ^ d * ωd :=
        measureReal_ball_euclidean (by positivity : 0 < r / 4) y
      have hH_fin : volume H < ⊤ := Metric.isBounded_ball.measure_lt_top
      have hcalc : q = (c₈ * r ^ (-(d : ℝ))) * volume.real H := by
        rw [hH_vol]
        have h1 : (r / 4) ^ d = (1 / 4 : ℝ) ^ d * r ^ d := by rw [← mul_pow]; congr 1; ring
        have h2 : r ^ (-(d : ℝ)) * r ^ d = 1 := by
          rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hr d).ne']
        dsimp only [q]
        calc c₈ * ωd * (1 / 4 : ℝ) ^ d
            = c₈ * (r ^ (-(d : ℝ)) * r ^ d) * ((1 / 4 : ℝ) ^ d * ωd) := by rw [h2]; ring
          _ = (c₈ * r ^ (-(d : ℝ))) * ((r / 4) ^ d * ωd) := by rw [h1]; ring
      calc q = ∫ _ in H, c₈ * r ^ (-(d : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm, hcalc]
        _ ≤ ∫ z in H, pD B (2 * t₀) x z := setIntegral_mono_on (integrableOn_const hH_fin.ne)
            (hpB.integrableOn_set (by positivity) x H) hH.measurableSet fun z hz ↦
              hnd r hr y x hx z hz
    | succ k ih =>
      intro x hx
      dsimp only at ih ⊢
      let s₁ : ℝ := 2 * t₀
      let s₂ : ℝ := ((k + 1 : ℕ) : ℝ) * (2 * t₀)
      have hs₁ : 0 < s₁ := by dsimp only [s₁]; positivity
      have hs₂ : 0 < s₂ := by dsimp only [s₂]; positivity
      have hsum : (((k + 1 + 1 : ℕ) : ℝ) * (2 * t₀)) = s₁ + s₂ := by
        dsimp only [s₁, s₂]; push_cast; ring
      rw [hsum]
      have hbase : q ≤ transitionProb (pD B) s₁ x H volume := by
        have hH_vol : volume.real H = (r / 4) ^ d * ωd :=
          measureReal_ball_euclidean (by positivity : 0 < r / 4) y
        have hH_fin : volume H < ⊤ := Metric.isBounded_ball.measure_lt_top
        have hcalc : q = (c₈ * r ^ (-(d : ℝ))) * volume.real H := by
          rw [hH_vol]
          have h1 : (r / 4) ^ d = (1 / 4 : ℝ) ^ d * r ^ d := by rw [← mul_pow]; congr 1; ring
          have h2 : r ^ (-(d : ℝ)) * r ^ d = 1 := by
            rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_pos hr d).ne']
          dsimp only [q]
          calc c₈ * ωd * (1 / 4 : ℝ) ^ d
              = c₈ * (r ^ (-(d : ℝ)) * r ^ d) * ((1 / 4 : ℝ) ^ d * ωd) := by rw [h2]; ring
            _ = (c₈ * r ^ (-(d : ℝ))) * ((r / 4) ^ d * ωd) := by rw [h1]; ring
        rw [transitionProb_apply]
        calc q = ∫ _ in H, c₈ * r ^ (-(d : ℝ)) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm, hcalc]
          _ ≤ ∫ z in H, pD B s₁ x z := setIntegral_mono_on (integrableOn_const hH_fin.ne)
              (hpB.integrableOn_set hs₁ x H) hH.measurableSet fun z hz ↦
                hnd r hr y x hx z hz
      have hmeas_prod : Measurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (pD B s₁ x p.2 * pD B s₂ p.2 p.1)) :=
        ENNReal.measurable_ofReal.comp
          (((hpB.measurable_slice hs₁ x).comp measurable_snd).mul
            ((hpB.measurable_kernel hs₂).comp measurable_swap))
      have henn : ENNReal.ofReal (q ^ (k + 1 + 1)) ≤
          ENNReal.ofReal (transitionProb (pD B) (s₁ + s₂) x H volume) := by
        calc ENNReal.ofReal (q ^ (k + 1 + 1))
            = ENNReal.ofReal q * ENNReal.ofReal (q ^ (k + 1)) := by
                rw [pow_succ', ENNReal.ofReal_mul hq.le]
          _ ≤ ENNReal.ofReal (transitionProb (pD B) s₁ x H volume) *
                ENNReal.ofReal (q ^ (k + 1)) :=
                mul_le_mul_left (ENNReal.ofReal_le_ofReal hbase) _
          _ = ∫⁻ w in H, ENNReal.ofReal (pD B s₁ x w) * ENNReal.ofReal (q ^ (k + 1)) := by
                rw [transitionProb_apply, ofReal_integral_eq_lintegral_ofReal
                  (hpB.integrableOn_set hs₁ x H) (ae_of_all _ fun w ↦ hpB.nonneg hs₁ x w)]
                exact (lintegral_mul_const (ENNReal.ofReal (q ^ (k + 1)))
                  (ENNReal.measurable_ofReal.comp (hpB.measurable_slice hs₁ x))).symm
          _ ≤ ∫⁻ w in H, ENNReal.ofReal (pD B s₁ x w) *
                (∫⁻ z in H, ENNReal.ofReal (pD B s₂ w z)) := by
                refine setLIntegral_mono' hH.measurableSet fun w hw ↦ ?_
                refine mul_le_mul_right ?_ _
                rw [← ofReal_integral_eq_lintegral_ofReal (hpB.integrableOn_set hs₂ w H)
                  (ae_of_all _ fun z ↦ hpB.nonneg hs₂ w z)]
                exact ENNReal.ofReal_le_ofReal (ih w hw)
          _ ≤ ∫⁻ w in B, ENNReal.ofReal (pD B s₁ x w) *
                (∫⁻ z in H, ENNReal.ofReal (pD B s₂ w z)) :=
                lintegral_mono_set hH_sub
          _ = ∫⁻ w in B, ∫⁻ z in H, ENNReal.ofReal (pD B s₁ x w * pD B s₂ w z) := by
                refine lintegral_congr fun w ↦ ?_
                simp_rw [ENNReal.ofReal_mul (hpB.nonneg hs₁ x w)]
                exact (lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
                  (hpB.measurable_slice hs₂ w))).symm
          _ = ∫⁻ z in H, ∫⁻ w in B, ENNReal.ofReal (pD B s₁ x w * pD B s₂ w z) :=
                (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
          _ = ∫⁻ z in H, ENNReal.ofReal (pD B (s₁ + s₂) x z) := by
                refine lintegral_congr fun z ↦ ?_
                rw [hpB.chapmanKolmogorov hs₁ hs₂ x z,
                  ofReal_integral_eq_lintegral_ofReal (hpB.integrableOn_mul hs₁ hs₂ x z)
                    (ae_of_all _ fun w ↦ mul_nonneg (hpB.nonneg hs₁ x w) (hpB.nonneg hs₂ w z))]
          _ = ENNReal.ofReal (transitionProb (pD B) (s₁ + s₂) x H volume) := by
                rw [transitionProb_apply, ofReal_integral_eq_lintegral_ofReal
                  (hpB.integrableOn_set (add_pos hs₁ hs₂) x H)
                  (ae_of_all _ fun z ↦ hpB.nonneg (add_pos hs₁ hs₂) x z)]
      exact (ENNReal.ofReal_le_ofReal_iff (hpB.transitionProb_nonneg (add_pos hs₁ hs₂) x H)).mp henn
  -- Final step: given κ₀ > 0, pick K steps covering κ₀ * Φ(r)
  intro κ₀ hκ₀
  let K : ℕ := Nat.ceil (κ₀ / (2 * (c_t / 64)))
  refine ⟨q ^ (K + 1), pow_pos hq (K + 1), fun r hr t ht y ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball y r
  have hpB := hsys.killedFamily.isSymmetricSubMarkovDensity (Metric.isOpen_ball (x := y) (ε := r))
  let t₀ : ℝ := c_t * stableLikeScale β α (r / 8)
  have ht₀ : 0 < t₀ := mul_pos hc_t (stableLikeScale_pos β α (by positivity))
  have hΦ_cmp : stableLikeScale β α r ≤ 64 * stableLikeScale β α (r / 8) := by
    have h1 := stableLikeScale_mul_le β hα₂.le (by norm_num : (1 : ℝ) ≤ 8)
      (by positivity : 0 < r / 8)
    have h8 : 8 * (r / 8) = r := by ring
    rw [h8] at h1
    norm_num at h1
    exact h1
  have ht₀_ge : (c_t / 64) * stableLikeScale β α r ≤ t₀ := by
    dsimp only [t₀]; linarith [mul_le_mul_of_nonneg_left hΦ_cmp hc_t.le]
  have ht_le_K : t ≤ ((K + 1 : ℕ) : ℝ) * (2 * t₀) := by
    have hK_ge : κ₀ / (2 * (c_t / 64)) ≤ (K : ℝ) := Nat.le_ceil _
    have hκ_le : κ₀ ≤ ((K + 1 : ℕ) : ℝ) * (2 * (c_t / 64)) := by
      have h1 : κ₀ ≤ (K : ℝ) * (2 * (c_t / 64)) :=
        (div_le_iff₀ (by positivity : 0 < 2 * (c_t / 64))).mp hK_ge
      push_cast; nlinarith
    calc t ≤ κ₀ * stableLikeScale β α r := ht.2
      _ ≤ (((K + 1 : ℕ) : ℝ) * (2 * (c_t / 64))) * stableLikeScale β α r :=
          mul_le_mul_of_nonneg_right hκ_le (stableLikeScale_pos β α hr).le
      _ = ((K + 1 : ℕ) : ℝ) * (2 * ((c_t / 64) * stableLikeScale β α r)) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) * (2 * t₀) := by
          refine mul_le_mul_of_nonneg_left (by linarith [ht₀_ge]) (by positivity)
  have hKt_pos : 0 < ((K + 1 : ℕ) : ℝ) * (2 * t₀) := mul_pos (by positivity) (by positivity)
  calc q ^ (K + 1)
      ≤ transitionProb (pD B) (((K + 1 : ℕ) : ℝ) * (2 * t₀)) y (Metric.ball y (r / 4)) volume :=
        hchain r hr y K y (Metric.mem_ball_self (by positivity))
    _ ≤ survivalProb (pD B) B (((K + 1 : ℕ) : ℝ) * (2 * t₀)) y volume :=
        hpB.transitionProb_le_survivalProb hKt_pos y (Metric.ball y (r / 4))
    _ ≤ survivalProb (pD B) B t y volume :=
        hpB.survivalProb_antitone_time ht.1 ht_le_K y

end BallExitBound

end

end ProbabilityTheory
