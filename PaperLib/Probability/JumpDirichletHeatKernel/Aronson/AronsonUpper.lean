module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.AronsonUpperSubexp

/-!
# Whole-Space Aronson Upper Bounds (All Tempering Regimes)

Completes the Chen–Kumagai / Chen–Kim–Kumagai whole-space Aronson upper bounds for the
super-exponential ($1 < \beta < \infty$) and finite-range ($\beta = \infty$) regimes and combines
all four tempering regimes into `ProbabilityTheory.exists_wholeSpace_aronson_upper`.

## Main declarations

* `ProbabilityTheory.exists_wholeSpace_aronson_upper`: two-regime global Aronson upper bound for
  every `IsJumpHuntHeatKernel β α ψ κ p pD`, with tempering rate $\gamma_{\mathrm{up}} \ge 1$
  independent of the time threshold $T > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section FourRegimeUpper

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Shared super-exponential ($1 < \beta < \infty$) Davies optimization for large $r / t$. -/
private lemma aronson_upper_superexp_opt (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) :
    ∃ C_du > 0, ∃ L₃ > 0, ∃ C_q > 0, ∃ A_s > 0, ∃ K_g > 0,
      (∀ {ρ lam : ℝ}, 0 < ρ → 0 ≤ lam → lam ≤ 1 →
        radialDaviesGauge β d α ψ ρ lam ≤ C_q * lam ^ 2) ∧
      (∀ {lam G t : ℝ}, 0 ≤ lam → 0 < t →
        (∀ ρ ≥ 1, radialDaviesGauge β d α ψ ρ lam ≤ G) →
        ∀ x y : EuclideanSpace ℝ (Fin d),
          p t x y ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
            Real.exp (-lam * ‖x - y‖ + 14 * L₃ * G * t)) ∧
      (∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
        let r : ℝ := ‖x - y‖
        let θ : ℝ := (β.toReal - 1) / β.toReal
        2 * A_s * Real.exp K_g * t ≤ r →
        p t x y ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
          Real.exp (-(1 / (2 * K_g ^ θ)) * r *
            (Real.log (r / (2 * A_s * t))) ^ θ)) := by
  have hβr : 1 < β.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hβ_pos : 0 < β.toReal := zero_lt_one.trans hβr
  have hβm1 : 0 < β.toReal - 1 := sub_pos.mpr hβr
  let q : ℝ := β.toReal / (β.toReal - 1)
  let θ : ℝ := (β.toReal - 1) / β.toReal
  have hθ_pos : 0 < θ := div_pos hβm1 hβ_pos
  obtain ⟨C_q, hCq, C_s, hCs, K_g, hKg, hgauge_q, hgauge_s⟩ :=
    radialDaviesGauge_le_superexp hsys.admissible hβ1 hβtop
  obtain ⟨C_du, hCdu, L₃, hL₃, hdu⟩ := heatKernel_le_davies_twoRegime_of_uniform_gauge hsys
  let A_s : ℝ := 14 * L₃ * C_s
  have hAs : 0 < A_s := by positivity
  refine ⟨C_du, hCdu, L₃, hL₃, C_q, hCq, A_s, hAs, K_g, hKg, hgauge_q, hdu, ?_⟩
  intro t ht x y r _ hrt
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrt
  have hy_ge : Real.exp K_g ≤ r / (2 * A_s * t) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hy_pos : 0 < r / (2 * A_s * t) := lt_of_lt_of_le (Real.exp_pos _) hy_ge
  have hlog_ge : K_g ≤ Real.log (r / (2 * A_s * t)) := by
    have := Real.log_le_log (Real.exp_pos _) hy_ge
    rwa [Real.log_exp] at this
  let lam : ℝ := (K_g⁻¹ * Real.log (r / (2 * A_s * t))) ^ θ
  have hbase_ge1 : 1 ≤ K_g⁻¹ * Real.log (r / (2 * A_s * t)) := by
    rw [← mul_inv_cancel₀ hKg.ne', mul_comm]
    exact mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hKg.le)
  have hlam_ge1' : 1 ≤ lam := Real.one_le_rpow hbase_ge1 hθ_pos.le
  have hlam_nn : 0 ≤ lam := zero_le_one.trans hlam_ge1'
  have hKlamq : K_g * lam ^ q = Real.log (r / (2 * A_s * t)) := by
    dsimp only [lam]
    rw [← Real.rpow_mul (zero_le_one.trans hbase_ge1),
      show θ * q = 1 by dsimp only [θ, q]; field_simp [hβ_pos.ne', hβm1.ne'],
      Real.rpow_one, mul_inv_cancel_left₀ hKg.ne']
  have hbd := hdu hlam_nn ht
    (fun ρ hρ1 ↦ hgauge_s (zero_lt_one.trans_le hρ1) hlam_nn) x y
  have hAs_eq : 14 * L₃ * (C_s * Real.exp (K_g * lam ^ q)) * t = r / 2 := by
    rw [hKlamq, Real.exp_log hy_pos]
    dsimp only [A_s]; field_simp [hL₃.ne', hCs.ne', ht.ne']
  have hexp_le : -lam * r + 14 * L₃ * (C_s * Real.exp (K_g * lam ^ q)) * t ≤
      -(1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ := by
    rw [hAs_eq]
    have hlam_eq : lam = (1 / K_g ^ θ) * (Real.log (r / (2 * A_s * t))) ^ θ := by
      dsimp only [lam]
      rw [Real.mul_rpow (inv_nonneg.mpr hKg.le) (by linarith),
        Real.inv_rpow hKg.le, one_div]
    have hhalf : -lam * r + r / 2 ≤ -(1 / 2) * lam * r := by nlinarith
    have hrew : -(1 / 2) * ((1 / K_g ^ θ) * (Real.log (r / (2 * A_s * t))) ^ θ) * r =
        -(1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ := by ring
    rw [hlam_eq] at hhalf ⊢; linarith
  refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) ?_)
  exact mul_nonneg hCdu.le (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _))

/-- Helper log comparison for super-exponential ($1 < \beta < \infty$) upper bounds. -/
private lemma superexp_log_comp {A_s K_g T Th_T t r : ℝ} (hAs : 0 < A_s) (hKg : 0 < K_g)
    (hT : 0 < T) (ht : 0 < t)
    (hTh_ge : (max (2 * A_s * T) 1 * Real.exp (K_g + 1)) ^ 2 / T ≤ Th_T)
    (hrt : Th_T * t ≤ r) :
    (1 / 4) * (1 + truncatedPosLog (T * r / t)) ≤ Real.log (r / (2 * A_s * t)) ∧
      2 * A_s * Real.exp K_g * t ≤ r := by
  let B_T : ℝ := max (2 * A_s * T) 1 * Real.exp (K_g + 1)
  have hBT_ge1 : 1 ≤ B_T :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by positivity))
  have hBT2 : B_T ^ 2 ≤ T * r / t := by
    have h1 : (B_T ^ 2 / T) * t ≤ r := (mul_le_mul_of_nonneg_right hTh_ge ht.le).trans hrt
    rw [le_div_iff₀ ht]; field_simp [hT.ne'] at h1 ⊢; linarith
  have hTr_ge_e : Real.exp 1 ≤ T * r / t := by
    have h1 : Real.exp 1 ≤ B_T := by
      calc Real.exp 1 ≤ Real.exp (K_g + 1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ max (2 * A_s * T) 1 * Real.exp (K_g + 1) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ _)
    have h2 : B_T ≤ B_T ^ 2 := by nlinarith
    exact h1.trans (h2.trans hBT2)
  have hTr_ge1 : 1 ≤ T * r / t := (Real.one_le_exp zero_le_one).trans hTr_ge_e
  have h2As_le : 2 * A_s * T ≤ B_T :=
    (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity)))
  have hsqrt_le : Real.sqrt (T * r / t) ≤ r / (2 * A_s * t) := by
    have h1 : B_T ≤ Real.sqrt (T * r / t) := by
      rw [← Real.sqrt_sq (zero_le_one.trans hBT_ge1)]
      exact Real.sqrt_le_sqrt hBT2
    have h2 : Real.sqrt (T * r / t) * (2 * A_s * T) ≤ T * r / t := by
      calc Real.sqrt (T * r / t) * (2 * A_s * T)
          ≤ Real.sqrt (T * r / t) * B_T :=
            mul_le_mul_of_nonneg_left h2As_le (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (T * r / t) * Real.sqrt (T * r / t) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = T * r / t := Real.mul_self_sqrt (zero_le_one.trans hTr_ge1)
    have hrew : (T * r / t) / (2 * A_s * T) = r / (2 * A_s * t) := by
      field_simp [hT.ne', hAs.ne', ht.ne']
    rw [← hrew, le_div_iff₀ (by positivity)]
    exact h2
  have hrt_exp : 2 * A_s * Real.exp K_g * t ≤ r := by
    have h1 : Real.exp K_g ≤ B_T := by
      calc Real.exp K_g ≤ Real.exp (K_g + 1) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ max (2 * A_s * T) 1 * Real.exp (K_g + 1) :=
          le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ _)
    have h2 : Real.exp K_g ≤ r / (2 * A_s * t) :=
      (h1.trans (by
        rw [← Real.sqrt_sq (zero_le_one.trans hBT_ge1)]
        exact Real.sqrt_le_sqrt hBT2)).trans hsqrt_le
    rw [le_div_iff₀ (by positivity)] at h2; linarith
  refine ⟨?_, hrt_exp⟩
  rw [truncatedPosLog_of_one_le hTr_ge1]
  have hlog_ge1 : 1 ≤ Real.log (T * r / t) := by
    have := Real.log_le_log (Real.exp_pos 1) hTr_ge_e
    rwa [Real.log_exp] at this
  have hlog_half : (1 / 2) * Real.log (T * r / t) ≤ Real.log (r / (2 * A_s * t)) := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr (zero_lt_one.trans_le hTr_ge1)) hsqrt_le
    rwa [Real.log_sqrt (zero_le_one.trans hTr_ge1), div_eq_mul_inv, mul_comm, ← one_div] at h
  linarith

/-- Small-time super-exponential ($1 < \beta < \infty$) Aronson upper bound. -/
private lemma aronson_upper_superexp_smallTime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) {T : ℝ} (hT : 0 < T) :
    ∃ C₁ ≥ 1, ∃ c ≥ 1,
      ∀ C₁' ≥ C₁, ∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁'⁻¹ 1⁻¹ T t ‖x - y‖ := by
  have hα := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hd1 := hsys.admissible.one_le_dim
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ1).ne'
  have hβr : 1 < β.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hβ_pos : 0 < β.toReal := zero_lt_one.trans hβr
  have hβm1 : 0 < β.toReal - 1 := sub_pos.mpr hβr
  let θ : ℝ := (β.toReal - 1) / β.toReal
  have hθ_pos : 0 < θ := div_pos hβm1 hβ_pos
  obtain ⟨L₁, L₂, γ₁, γ₂, htemp⟩ := hsys.admissible.hasTemperingProfile
  have hL₁ := htemp.L₁_pos
  have hγ₁ := htemp.γ₁_pos
  obtain ⟨C_du, hCdu, L₃, hL₃, C_q, hCq, A_s, hAs, K_g, hKg, _, _, hsuper_opt⟩ :=
    aronson_upper_superexp_opt hsys hβ1 hβtop
  obtain ⟨c₀, hc₀, L₃', hL₃', C₀, hC₀, C_M, hC_M, hsm⟩ :=
    heatKernel_le_smallJump hsys
  let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  obtain ⟨C_poly, hCpoly, hpoly⟩ := heatKernel_le_smallTime_poly hsys hT
  let B_T : ℝ := max (2 * A_s * T) 1 * Real.exp (K_g + 1)
  let Th_T : ℝ := max (28 * L₃ * C_q) (B_T ^ 2 / T)
  have hTh_pos : 0 < Th_T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let a_sup : ℝ := (1 / (2 * K_g ^ θ)) * (1 / 4 : ℝ) ^ θ
  have ha_sup : 0 < a_sup := by positivity
  let C₁ : ℝ := max (1 : ℝ) (max (2 / a_sup) ((K : ℝ) ^ β.toReal / γ₁))
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hC₁_inv_sup : C₁⁻¹ ≤ a_sup / 2 := by
    have h : C₁⁻¹ ≤ (2 / a_sup)⁻¹ :=
      inv_anti₀ (by positivity) ((le_max_left _ _).trans (le_max_right (1 : ℝ) _))
    rwa [inv_div] at h
  have hC₁_inv_K : C₁⁻¹ ≤ γ₁ / (K : ℝ) ^ β.toReal := by
    have h : C₁⁻¹ ≤ ((K : ℝ) ^ β.toReal / γ₁)⁻¹ :=
      inv_anti₀ (by positivity) ((le_max_right _ _).trans (le_max_right (1 : ℝ) _))
    rwa [inv_div] at h
  let C_du_sm : ℝ := C_du * max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2))
  have hC_du_sm : 0 < C_du_sm := mul_pos hCdu (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C_comp : ℝ := C_poly * Th_T ^ ((d : ℝ) / α + 1) *
    Real.exp (C₁⁻¹ * (Th_T * T) ^ β.toReal)
  let C_tail_K : ℝ := max (L₃' * (K : ℝ) ^ ((d : ℝ) + α) *
      Real.exp (C₁⁻¹ * (2 * (K : ℝ)) ^ β.toReal))
    (L₃' * L₁⁻¹ * (K : ℝ) ^ ((d : ℝ) + α))
  have hC_tail_K : 0 ≤ C_tail_K := le_trans (by positivity) (le_max_right _ _)
  let C_cs : ℝ := max (C₀ * Real.exp (C_M * T))
    (C_du_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) + C_tail_K
  let c : ℝ := max (1 : ℝ) (max C_poly (max C_comp C_cs))
  refine ⟨C₁, hC₁_ge1, c, le_max_left _ _, fun C₁' hC₁' t ht x y ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
  · rw [← hr0, stableLikeSmallTimeProfile_zero_right ht0 hT]
    exact (hpoly t ht x y).1.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right (1 : ℝ) _)) (Real.rpow_nonneg ht0.le _))
  · let r : ℝ := ‖x - y‖
    have hr0' : 0 < r := hr
    by_cases hr1 : r < 1
    · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one hβ1 ht0 hT hr hr1,
        mul_min_of_nonneg _ _ (le_trans zero_le_one (le_max_left _ _))]
      have hcp : C_poly ≤ c := (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
      exact le_min
        ((hpoly t ht x y).1.trans (mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg ht0.le _)))
        (((hpoly t ht x y).2 hr).trans (mul_le_mul_of_nonneg_right hcp
          (mul_nonneg ht0.le (Real.rpow_nonneg hr0'.le _))))
    · push Not at hr1
      rw [stableLikeSmallTimeProfile_of_Ioo_one_top hβ1 hβtop ht0 hT hr1]
      let M : ℝ := min (r * (truncatedPosLog (T * r / t)) ^ θ) (r ^ β.toReal)
      have hM_nn : 0 ≤ M := le_min
        (mul_nonneg hr0'.le (Real.rpow_nonneg (truncatedPosLog_nonneg _) _))
        (Real.rpow_nonneg hr0'.le _)
      have hC₁'_exp : Real.exp (-C₁⁻¹ * M) ≤ Real.exp (-C₁'⁻¹ * M) := by
        refine Real.exp_le_exp.mpr ?_
        have hinv : C₁'⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁_pos hC₁'
        have := mul_le_mul_of_nonneg_right hinv hM_nn
        linarith
      suffices hbase : p t x y ≤ c * (t * Real.exp (-C₁⁻¹ * M)) from
        hbase.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hC₁'_exp ht0.le) (le_trans zero_le_one (le_max_left _ _)))
      by_cases hrt : Th_T * t ≤ r
      · obtain ⟨hlog_lb, hrt_exp⟩ := superexp_log_comp hAs hKg hT ht0 (le_max_right _ _) hrt
        have hopt := hsuper_opt ht0 x y hrt_exp
        have hexp_a : (1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ ≥
            a_sup * M := by
          have h1 : (1 / 4) * truncatedPosLog (T * r / t) ≤ Real.log (r / (2 * A_s * t)) := by
            linarith
          have h2 := Real.rpow_le_rpow
            (mul_nonneg (by norm_num) (truncatedPosLog_nonneg _)) h1 hθ_pos.le
          rw [Real.mul_rpow (by norm_num) (truncatedPosLog_nonneg _)] at h2
          have h3 : a_sup * (r * (truncatedPosLog (T * r / t)) ^ θ) ≤
              (1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ := by
            dsimp only [a_sup]
            calc (1 / (2 * K_g ^ θ)) * (1 / 4 : ℝ) ^ θ *
                  (r * (truncatedPosLog (T * r / t)) ^ θ)
                = (1 / (2 * K_g ^ θ)) * r *
                    ((1 / 4 : ℝ) ^ θ * (truncatedPosLog (T * r / t)) ^ θ) := by ring
              _ ≤ (1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ :=
                  mul_le_mul_of_nonneg_left h2 (by positivity)
          exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ha_sup.le).trans h3
        have hbd2 : p t x y ≤ C_du_sm * t ^ (-(d : ℝ) / α) * Real.exp (-a_sup * M) + 0 := by
          rw [add_zero]
          have hmax := max_rpow_le_smallTime hd1 hα hα₂ ht0 ht.2
          calc p t x y
              ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                  Real.exp (-(1 / (2 * K_g ^ θ)) * r *
                    (Real.log (r / (2 * A_s * t))) ^ θ) := hopt
            _ ≤ (C_du * (max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2)) * t ^ (-(d : ℝ) / α))) *
                  Real.exp (-a_sup * M) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdu.le)
                  (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
                  (mul_nonneg hCdu.le (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                    (Real.rpow_nonneg ht0.le _)))
            _ = C_du_sm * t ^ (-(d : ℝ) / α) * Real.exp (-a_sup * M) := by
                dsimp only [C_du_sm]; ring
        have htail1 : t * (L₃' * stableLikeRadialProfile β d α ψ (r / (K : ℝ))) ≤
            C_tail_K * (t * Real.exp (-C₁⁻¹ * M)) := by
          by_cases hr2K : r ≤ 2 * (K : ℝ)
          · have hj := stableLikeRadialProfile_le_rpow d α hsys.admissible.hasTemperingProfile
              (div_pos hr0' hK_pos)
            have hr_pow : (r / (K : ℝ)) ^ (-(d : ℝ) - α) ≤ (K : ℝ) ^ ((d : ℝ) + α) := by
              rw [Real.div_rpow hr0'.le hK_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hK_pos.le, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring]
              exact mul_le_of_le_one_left (by positivity)
                (Real.rpow_le_one_of_one_le_of_nonpos hr1
                  (by linarith [Nat.cast_nonneg (α := ℝ) d]))
            have hM_le : M ≤ (2 * (K : ℝ)) ^ β.toReal :=
              (min_le_right _ _).trans (Real.rpow_le_rpow hr0'.le hr2K hβ_pos.le)
            have hcancel : Real.exp (C₁⁻¹ * (2 * (K : ℝ)) ^ β.toReal) *
                Real.exp (-C₁⁻¹ * M) ≥ 1 := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith [inv_nonneg.mpr hC₁_pos.le])
            calc t * (L₃' * stableLikeRadialProfile β d α ψ (r / (K : ℝ)))
                ≤ t * (L₃' * (K : ℝ) ^ ((d : ℝ) + α)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hj.trans hr_pow) hL₃'.le)
                    ht0.le
              _ ≤ (L₃' * (K : ℝ) ^ ((d : ℝ) + α)) * t *
                    (Real.exp (C₁⁻¹ * (2 * (K : ℝ)) ^ β.toReal) *
                      Real.exp (-C₁⁻¹ * M)) := by
                  have := mul_le_mul_of_nonneg_left hcancel
                    (show 0 ≤ (L₃' * (K : ℝ) ^ ((d : ℝ) + α)) * t by positivity)
                  linarith
              _ = (L₃' * (K : ℝ) ^ ((d : ℝ) + α) *
                    Real.exp (C₁⁻¹ * (2 * (K : ℝ)) ^ β.toReal)) *
                    (t * Real.exp (-C₁⁻¹ * M)) := by ring
              _ ≤ C_tail_K * (t * Real.exp (-C₁⁻¹ * M)) :=
                  mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          · push Not at hr2K
            have hrK_gt1 : 1 < r / (K : ℝ) := by rw [lt_div_iff₀ hK_pos]; linarith
            have hrK_pos : 0 < r / (K : ℝ) := zero_lt_one.trans hrK_gt1
            have hψ := (htemp.bounds_of_ne_top hβtop hrK_gt1).1
            have hj : stableLikeRadialProfile β d α ψ (r / (K : ℝ)) ≤
                L₁⁻¹ * (K : ℝ) ^ ((d : ℝ) + α) * Real.exp (-C₁⁻¹ * M) := by
              rw [stableLikeRadialProfile_of_ne_top_of_pos hβtop d α ψ hrK_pos]
              have hrp : (r / (K : ℝ)) ^ (-(d : ℝ) - α) ≤ (K : ℝ) ^ ((d : ℝ) + α) := by
                rw [Real.div_rpow hr0'.le hK_pos.le, div_eq_mul_inv,
                  ← Real.rpow_neg hK_pos.le, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring]
                exact mul_le_of_le_one_left (by positivity)
                  (Real.rpow_le_one_of_one_le_of_nonpos hr1
                    (by linarith [Nat.cast_nonneg (α := ℝ) d]))
              have hinv : (ψ (r / (K : ℝ)))⁻¹ ≤ L₁⁻¹ * Real.exp (-C₁⁻¹ * M) := by
                have h1 : (ψ (r / (K : ℝ)))⁻¹ ≤
                    L₁⁻¹ * Real.exp (-(γ₁ * (r / (K : ℝ)) ^ β.toReal)) := by
                  calc (ψ (r / (K : ℝ)))⁻¹
                      ≤ (L₁ * Real.exp (γ₁ * (r / (K : ℝ)) ^ β.toReal))⁻¹ :=
                        inv_anti₀ (mul_pos hL₁ (Real.exp_pos _)) hψ
                    _ = L₁⁻¹ * Real.exp (-(γ₁ * (r / (K : ℝ)) ^ β.toReal)) := by
                        rw [mul_inv, Real.exp_neg]
                refine h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
                  (inv_nonneg.mpr hL₁.le))
                rw [Real.div_rpow hr0'.le hK_pos.le]
                have h2 := mul_le_mul_of_nonneg_right hC₁_inv_K
                  (Real.rpow_nonneg hr0'.le β.toReal)
                have h3 : C₁⁻¹ * M ≤ C₁⁻¹ * r ^ β.toReal :=
                  mul_le_mul_of_nonneg_left (min_le_right _ (r ^ β.toReal))
                    (inv_nonneg.mpr hC₁_pos.le)
                rw [div_mul_eq_mul_div, mul_div_assoc] at h2; linarith
              calc (r / (K : ℝ)) ^ (-(d : ℝ) - α) * (ψ (r / (K : ℝ)))⁻¹
                  ≤ (K : ℝ) ^ ((d : ℝ) + α) * (L₁⁻¹ * Real.exp (-C₁⁻¹ * M)) :=
                    mul_le_mul hrp hinv (inv_nonneg.mpr (htemp.pos_of_pos hrK_pos).le)
                      (by positivity)
                _ = L₁⁻¹ * (K : ℝ) ^ ((d : ℝ) + α) * Real.exp (-C₁⁻¹ * M) := by ring
            calc t * (L₃' * stableLikeRadialProfile β d α ψ (r / (K : ℝ)))
                ≤ t * (L₃' * (L₁⁻¹ * (K : ℝ) ^ ((d : ℝ) + α) *
                    Real.exp (-C₁⁻¹ * M))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hL₃'.le) ht0.le
              _ = (L₃' * L₁⁻¹ * (K : ℝ) ^ ((d : ℝ) + α)) *
                    (t * Real.exp (-C₁⁻¹ * M)) := by ring
              _ ≤ C_tail_K * (t * Real.exp (-C₁⁻¹ * M)) :=
                  mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        have hbd1 : c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ r ^ α →
            p t x y ≤ (C₀ * Real.exp (C_M * T)) * t * r ^ (-(d : ℝ) - α) *
              (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) +
              C_tail_K * (t * Real.exp (-C₁⁻¹ * M)) := by
          intro hcond
          have h1 := hsm ht0 x y hr0' hcond
          have hexp_t : Real.exp (if β = 0 then 0 else C_M * t) ≤ Real.exp (C_M * T) := by
            simp only [hβ0, ↓reduceIte]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC_M.le)
          have hfirst : (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t *
              r ^ (-(d : ℝ) - α) * (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) ≤
              (C₀ * Real.exp (C_M * T)) * t * r ^ (-(d : ℝ) - α) *
              (c₀ * (K : ℝ) ^ α * t / r ^ α) ^ ((K : ℝ) / 6) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t hC₀.le) ht0.le)
              (Real.rpow_nonneg hr0'.le _)) (by positivity)
          linarith
        have hcs := twoBound_caseSplit_smallTime (d := d) hα hc₀ ht0 hr0' hM_nn ha_sup
          (by positivity) hC_du_sm.le hbd1 hbd2
        have hr_le1 : r ^ (-(d : ℝ) - α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
        have hexp_c : Real.exp (-(a_sup / 2) * M) ≤ Real.exp (-C₁⁻¹ * M) := by
          refine Real.exp_le_exp.mpr ?_
          have := mul_le_mul_of_nonneg_right hC₁_inv_sup hM_nn
          linarith
        have htail_m : max (C_tail_K * (t * Real.exp (-C₁⁻¹ * M))) 0 =
            C_tail_K * (t * Real.exp (-C₁⁻¹ * M)) := max_eq_left (by positivity)
        rw [htail_m] at hcs
        have hfirst : max (C₀ * Real.exp (C_M * T))
            (C_du_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) * t *
            r ^ (-(d : ℝ) - α) * Real.exp (-(a_sup / 2) * M) ≤
            max (C₀ * Real.exp (C_M * T))
            (C_du_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) *
            (t * Real.exp (-C₁⁻¹ * M)) := by
          have hprod : t * r ^ (-(d : ℝ) - α) * Real.exp (-(a_sup / 2) * M) ≤
              t * Real.exp (-C₁⁻¹ * M) := by
            calc t * r ^ (-(d : ℝ) - α) * Real.exp (-(a_sup / 2) * M)
                ≤ t * 1 * Real.exp (-C₁⁻¹ * M) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hr_le1 ht0.le) hexp_c
                    (Real.exp_nonneg _) (mul_nonneg ht0.le zero_le_one)
              _ = t * Real.exp (-C₁⁻¹ * M) := by ring
          calc _ = max (C₀ * Real.exp (C_M * T))
                (C_du_sm * (c₀ * Real.exp 3 * (K : ℝ) ^ α) ^ ((d : ℝ) / α + 1)) *
                (t * r ^ (-(d : ℝ) - α) * Real.exp (-(a_sup / 2) * M)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hprod (le_trans (by positivity) (le_max_left _ _))
        have hfinal : p t x y ≤ C_cs * (t * Real.exp (-C₁⁻¹ * M)) := by
          dsimp only [C_cs]; linarith
        exact hfinal.trans (mul_le_mul_of_nonneg_right
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _))
          (by positivity))
      · push Not at hrt
        have ht_lb : Th_T⁻¹ ≤ t := by
          rw [inv_le_iff_one_le_mul₀' hTh_pos]; linarith
        have hr_ub : r ≤ Th_T * T := hrt.le.trans (mul_le_mul_of_nonneg_left ht.2 hTh_pos.le)
        have hM_ub : M ≤ (Th_T * T) ^ β.toReal :=
          (min_le_right _ _).trans (Real.rpow_le_rpow hr0'.le hr_ub hβ_pos.le)
        have ht_pow : t ^ (-(d : ℝ) / α) ≤ Th_T ^ ((d : ℝ) / α + 1) * t := by
          have h1 : t ^ (-((d : ℝ) / α + 1)) ≤ Th_T ^ ((d : ℝ) / α + 1) := by
            rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
            have h2 := inv_anti₀ (inv_pos.mpr hTh_pos) ht_lb
            rw [inv_inv] at h2
            exact Real.rpow_le_rpow (inv_nonneg.mpr ht0.le) h2 (by positivity)
          have ht_eq : t ^ (-(d : ℝ) / α) = t ^ (-((d : ℝ) / α + 1)) * t := by
            conv_rhs => arg 2; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht0]; congr 1; ring
          rw [ht_eq]; exact mul_le_mul_of_nonneg_right h1 ht0.le
        have hcancel : Real.exp (C₁⁻¹ * (Th_T * T) ^ β.toReal) *
            Real.exp (-C₁⁻¹ * M) ≥ 1 := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith [inv_nonneg.mpr hC₁_pos.le])
        have hfinal : p t x y ≤ C_comp * (t * Real.exp (-C₁⁻¹ * M)) := by
          calc p t x y ≤ C_poly * t ^ (-(d : ℝ) / α) := (hpoly t ht x y).1
            _ ≤ C_poly * (Th_T ^ ((d : ℝ) / α + 1) * t) :=
                mul_le_mul_of_nonneg_left ht_pow hCpoly.le
            _ ≤ (C_poly * Th_T ^ ((d : ℝ) / α + 1) * t) *
                  (Real.exp (C₁⁻¹ * (Th_T * T) ^ β.toReal) * Real.exp (-C₁⁻¹ * M)) := by
                have := mul_le_mul_of_nonneg_left hcancel
                  (show 0 ≤ C_poly * Th_T ^ ((d : ℝ) / α + 1) * t by positivity)
                linarith
            _ = C_comp * (t * Real.exp (-C₁⁻¹ * M)) := by dsimp only [C_comp]; ring
        exact hfinal.trans (mul_le_mul_of_nonneg_right
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _))
          (by positivity))

/-- Large-time super-exponential ($1 < \beta < \infty$) Aronson upper bound. -/
private lemma aronson_upper_superexp_largeTime (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) {T : ℝ} (hT : 0 < T) :
    ∃ C₁ ≥ 1, ∃ c ≥ 1,
      ∀ C₁' ≥ C₁, ∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁'⁻¹ T t ‖x - y‖ := by
  have hα := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hd1 := hsys.admissible.one_le_dim
  have hβ0 : β ≠ 0 := (zero_lt_one.trans hβ1).ne'
  have hβr : 1 < β.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono hβtop hβ1
  have hβ_pos : 0 < β.toReal := zero_lt_one.trans hβr
  have hβm1 : 0 < β.toReal - 1 := sub_pos.mpr hβr
  let θ : ℝ := (β.toReal - 1) / β.toReal
  have hθ_pos : 0 < θ := div_pos hβm1 hβ_pos
  obtain ⟨C_du, hCdu, L₃, hL₃, C_q, hCq, A_s, hAs, K_g, hKg, hgauge_q, hdu, hsuper_opt⟩ :=
    aronson_upper_superexp_opt hsys hβ1 hβtop
  let B_T : ℝ := max (2 * A_s * T) 1 * Real.exp (K_g + 1)
  let Th_T : ℝ := max (28 * L₃ * C_q) (B_T ^ 2 / T)
  let a_sup : ℝ := (1 / (2 * K_g ^ θ)) * (1 / 4 : ℝ) ^ θ
  have ha_sup : 0 < a_sup := by positivity
  let L_int : ℝ := 1 + truncatedPosLog (T * Th_T)
  have hLint_ge1 : 1 ≤ L_int := le_add_of_nonneg_right (truncatedPosLog_nonneg _)
  let C₁ : ℝ := max (1 : ℝ) (max (2 / a_sup) (max (56 * L₃ * C_q) (2 * L_int ^ θ)))
  have hC₁_ge1 : 1 ≤ C₁ := le_max_left _ _
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hC₁_inv_sup : C₁⁻¹ ≤ a_sup / 2 := by
    have h : C₁⁻¹ ≤ (2 / a_sup)⁻¹ :=
      inv_anti₀ (by positivity) ((le_max_left _ _).trans (le_max_right (1 : ℝ) _))
    rwa [inv_div] at h
  have hC₁_inv_q : C₁⁻¹ ≤ (56 * L₃ * C_q)⁻¹ :=
    inv_anti₀ (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _))
  have hC₁_inv_int : C₁⁻¹ ≤ (2 * L_int ^ θ)⁻¹ :=
    inv_anti₀ (by positivity)
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _))
  let C_du_lg : ℝ := C_du * max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α))
  let c : ℝ := max (1 : ℝ) C_du_lg
  refine ⟨C₁, hC₁_ge1, c, le_max_left _ _, fun C₁' hC₁' t ht x y ↦ ?_⟩
  have ht0 : 0 < t := hT.trans_le ht
  have hmax := max_rpow_le_largeTime hd1 hα hα₂ hT ht
  have hCdu_c : C_du_lg ≤ c := le_max_right (1 : ℝ) _
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
  · rw [← hr0, stableLikeLargeTimeProfile_ne_zero_of_nonpos hβ0 ht0 hT le_rfl]
    have h0 := hdu (lam := 0) (G := 0) le_rfl ht0
      (fun ρ _ ↦ by simp only [radialDaviesGauge_zero, le_rfl]) x y
    simp only [neg_zero, zero_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h0
    exact (h0.trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmax hCdu.le)).trans
      (mul_le_mul_of_nonneg_right hCdu_c (Real.rpow_nonneg ht0.le _))
  · rw [stableLikeLargeTimeProfile_of_Ioo_one_top hβ1 hβtop ht0 hT hr]
    let r : ℝ := ‖x - y‖
    have hr0' : 0 < r := hr
    let M_lg : ℝ := min (r * (1 + truncatedPosLog (T * r / t)) ^ θ) (r ^ (2 : ℕ) / t)
    have hM_lg_nn : 0 ≤ M_lg := le_min
      (mul_nonneg hr0'.le (Real.rpow_nonneg (by linarith [truncatedPosLog_nonneg (T * r / t)]) _))
      (by positivity)
    have hC₁'_exp : Real.exp (-C₁⁻¹ * M_lg) ≤ Real.exp (-C₁'⁻¹ * M_lg) := by
      refine Real.exp_le_exp.mpr ?_
      have hinv : C₁'⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁_pos hC₁'
      have := mul_le_mul_of_nonneg_right hinv hM_lg_nn
      linarith
    suffices hbase : p t x y ≤ c * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) from
      hbase.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hC₁'_exp (Real.rpow_nonneg ht0.le _))
        (le_trans zero_le_one (le_max_left _ _)))
    have hfrom_exp : ∀ {lam G : ℝ}, 0 ≤ lam →
        (∀ ρ ≥ 1, radialDaviesGauge β d α ψ ρ lam ≤ G) →
        -lam * r + 14 * L₃ * G * t ≤ -C₁⁻¹ * M_lg →
        p t x y ≤ c * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
      intro lam G hlam hG hexp
      have h0 := hdu hlam ht0 hG x y
      have h1 : p t x y ≤ C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
        calc p t x y
            ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                Real.exp (-lam * r + 14 * L₃ * G * t) := h0
          _ ≤ (C_du * (max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2))) *
                Real.exp (-C₁⁻¹ * M_lg) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdu.le)
                (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _)
                (mul_nonneg hCdu.le (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                  (Real.rpow_nonneg ht0.le _)))
          _ = C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
              dsimp only [C_du_lg]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right hCdu_c (by positivity))
    by_cases h1 : r ≤ 28 * L₃ * C_q * t
    · let lam : ℝ := r / (28 * L₃ * C_q * t)
      have hlam_nn : 0 ≤ lam := by positivity
      have hlam_le1 : lam ≤ 1 := (div_le_one (by positivity)).mpr h1
      refine hfrom_exp hlam_nn
        (fun ρ hρ1 ↦ hgauge_q (zero_lt_one.trans_le hρ1) hlam_nn hlam_le1) ?_
      have hrew : -lam * r + 14 * L₃ * (C_q * lam ^ 2) * t =
          -(r ^ (2 : ℕ) / (56 * L₃ * C_q * t)) := by
        dsimp only [lam]; field_simp [hL₃.ne', hCq.ne', ht0.ne']; ring
      rw [hrew]
      have hle : C₁⁻¹ * M_lg ≤ (56 * L₃ * C_q)⁻¹ * (r ^ (2 : ℕ) / t) :=
        (mul_le_mul_of_nonneg_left (min_le_right _ (r ^ (2 : ℕ) / t))
          (inv_nonneg.mpr hC₁_pos.le)).trans
          (mul_le_mul_of_nonneg_right hC₁_inv_q (by positivity))
      have hdiv : (56 * L₃ * C_q)⁻¹ * (r ^ (2 : ℕ) / t) =
          r ^ (2 : ℕ) / (56 * L₃ * C_q * t) := by ring
      linarith
    · push Not at h1
      by_cases h2 : r ≤ Th_T * t
      · refine hfrom_exp zero_le_one
          (fun ρ hρ1 ↦ hgauge_q (zero_lt_one.trans_le hρ1) zero_le_one le_rfl) ?_
        have hlog_le : 1 + truncatedPosLog (T * r / t) ≤ L_int := by
          have hdiv : T * r / t ≤ T * Th_T := by
            rw [div_le_iff₀ ht0]; nlinarith
          exact add_le_add le_rfl (monotone_truncatedPosLog hdiv)
        have hM_le : M_lg ≤ r * L_int ^ θ :=
          (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by linarith [truncatedPosLog_nonneg (T * r / t)])
              hlog_le hθ_pos.le) hr0'.le)
        have hC1M : C₁⁻¹ * M_lg ≤ r / 2 := by
          calc C₁⁻¹ * M_lg ≤ (2 * L_int ^ θ)⁻¹ * (r * L_int ^ θ) :=
                mul_le_mul hC₁_inv_int hM_le hM_lg_nn (inv_nonneg.mpr (by positivity))
            _ = r / 2 := by
                have hpos : 0 < L_int ^ θ :=
                  Real.rpow_pos_of_pos (zero_lt_one.trans_le hLint_ge1) _
                field_simp [hpos.ne']
        have hhalf : -1 * r + 14 * L₃ * (C_q * 1 ^ 2) * t ≤ -(r / 2) := by linarith
        linarith
      · push Not at h2
        obtain ⟨hlog_lb, hrt_exp⟩ := superexp_log_comp hAs hKg hT ht0 (le_max_right _ _) h2.le
        have hopt := hsuper_opt ht0 x y hrt_exp
        have hpow_lb := Real.rpow_le_rpow
          (mul_nonneg (by norm_num) (by linarith [truncatedPosLog_nonneg (T * r / t)]))
          hlog_lb hθ_pos.le
        rw [Real.mul_rpow (by norm_num)
          (by linarith [truncatedPosLog_nonneg (T * r / t)])] at hpow_lb
        have hC1_le_a : C₁⁻¹ * M_lg ≤
            (1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ := by
          have hstep : a_sup * M_lg ≤
              (1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ := by
            calc a_sup * M_lg
                ≤ a_sup * (r * (1 + truncatedPosLog (T * r / t)) ^ θ) :=
                  mul_le_mul_of_nonneg_left (min_le_left _ _) ha_sup.le
              _ = (1 / (2 * K_g ^ θ)) * r *
                    ((1 / 4 : ℝ) ^ θ * (1 + truncatedPosLog (T * r / t)) ^ θ) := by
                  dsimp only [a_sup]; ring
              _ ≤ (1 / (2 * K_g ^ θ)) * r * (Real.log (r / (2 * A_s * t))) ^ θ :=
                  mul_le_mul_of_nonneg_left hpow_lb (by positivity)
          have hinv : C₁⁻¹ ≤ a_sup := hC₁_inv_sup.trans (by linarith)
          exact (mul_le_mul_of_nonneg_right hinv hM_lg_nn).trans hstep
        have h1 : p t x y ≤ C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
          calc p t x y
              ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                  Real.exp (-(1 / (2 * K_g ^ θ)) * r *
                    (Real.log (r / (2 * A_s * t))) ^ θ) := hopt
            _ ≤ (C_du * (max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2))) *
                  Real.exp (-C₁⁻¹ * M_lg) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdu.le)
                  (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
                  (mul_nonneg hCdu.le (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                    (Real.rpow_nonneg ht0.le _)))
            _ = C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
                dsimp only [C_du_lg]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right hCdu_c (by positivity))

/-- Super-exponential ($1 < \beta < \infty$) whole-space Aronson upper bound. -/
private lemma aronson_upper_superexp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ1 : 1 < β) (hβtop : β ≠ ⊤) :
    ∃ γ_up ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ_up⁻¹ T t ‖x - y‖) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖) := by
  refine ⟨1, le_rfl, fun T hT ↦ ?_⟩
  obtain ⟨C₁_sm, hC₁_sm, c_sm, hc_sm, hsm⟩ :=
    aronson_upper_superexp_smallTime hsys hβ1 hβtop hT
  obtain ⟨C₁_lg, hC₁_lg, c_lg, hc_lg, hlg⟩ :=
    aronson_upper_superexp_largeTime hsys hβ1 hβtop hT
  let C₁ : ℝ := max C₁_sm C₁_lg
  refine ⟨C₁, hC₁_sm.trans (le_max_left _ _), max c_sm c_lg,
    hc_sm.trans (le_max_left _ _), ?_, ?_⟩
  · intro t ht x y
    exact (hsm C₁ (le_max_left _ _) t ht x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (stableLikeSmallTimeProfile_nonneg _ _ _ _ _ _ _ _))
  · intro t ht x y
    exact (hlg C₁ (le_max_right _ _) t ht x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (stableLikeLargeTimeProfile_nonneg _ _ _ _ _ _ _))

/-- Truncated ($\beta = \infty$) whole-space Aronson upper bound. -/
private lemma aronson_upper_top (hsys : IsJumpHuntHeatKernel ⊤ α ψ κ p pD) :
    ∃ γ_up ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤
          c * stableLikeSmallTimeProfile ⊤ d α C₁⁻¹ γ_up⁻¹ T t ‖x - y‖) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeLargeTimeProfile ⊤ d α C₁⁻¹ T t ‖x - y‖) := by
  have hα := hsys.admissible.alpha_pos
  have hα₂ := hsys.admissible.alpha_lt_two
  have hd1 := hsys.admissible.one_le_dim
  obtain ⟨C_q, hCq, C_t, hCt, hgauge_q, hgauge_t⟩ := radialDaviesGauge_le_top hsys.admissible
  obtain ⟨C_du, hCdu, L₃, hL₃, hdu⟩ := heatKernel_le_davies_twoRegime_of_uniform_gauge hsys
  obtain ⟨c₀, hc₀, L₃', hL₃', C₀, hC₀, C_M, hC_M, hsm⟩ :=
    heatKernel_le_smallJump hsys
  let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
  have hK_ge : 12 * ((d : ℝ) / α + 1) ≤ (K : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let A_t : ℝ := 14 * L₃ * C_t
  have hAt : 0 < A_t := by positivity
  -- Core truncated Davies optimization for large `r / t`
  have htop_opt : ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      let r : ℝ := ‖x - y‖
      2 * A_t * Real.exp 3 * t ≤ r →
      p t x y ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
        Real.exp (-(1 / 6) * r * Real.log (r / (2 * A_t * t))) := by
    intro t ht x y r hrt
    have hr : 0 < r := lt_of_lt_of_le (by positivity) hrt
    have hy_ge : Real.exp 3 ≤ r / (2 * A_t * t) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hy_pos : 0 < r / (2 * A_t * t) := lt_of_lt_of_le (Real.exp_pos 3) hy_ge
    have hlog_ge : 3 ≤ Real.log (r / (2 * A_t * t)) := by
      have := Real.log_le_log (Real.exp_pos 3) hy_ge
      rwa [Real.log_exp] at this
    let lam : ℝ := (1 / 3) * Real.log (r / (2 * A_t * t))
    have hlam_ge1 : 1 ≤ lam := by dsimp only [lam]; linarith
    have hlam_nn : 0 ≤ lam := zero_le_one.trans hlam_ge1
    have hbd := hdu hlam_nn ht
      (fun ρ hρ1 ↦ hgauge_t (zero_lt_one.trans_le hρ1) hlam_nn) x y
    have hAt_eq : 14 * L₃ * (C_t * Real.exp (3 * lam)) * t = r / 2 := by
      have h3lam : 3 * lam = Real.log (r / (2 * A_t * t)) := by dsimp only [lam]; ring
      rw [h3lam, Real.exp_log hy_pos]
      dsimp only [A_t]; field_simp [hL₃.ne', hCt.ne', ht.ne']
    have hexp_le : -lam * r + 14 * L₃ * (C_t * Real.exp (3 * lam)) * t ≤
        -(1 / 6) * r * Real.log (r / (2 * A_t * t)) := by
      rw [hAt_eq]
      have hhalf : -lam * r + r / 2 ≤ -(1 / 2) * lam * r := by nlinarith
      have hrew : -(1 / 2) * (1 / 3 * Real.log (r / (2 * A_t * t))) * r =
          -(1 / 6) * r * Real.log (r / (2 * A_t * t)) := by ring
      dsimp only [lam] at hhalf ⊢; linarith
    refine hbd.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) ?_)
    exact mul_nonneg hCdu.le (le_trans (Real.rpow_nonneg ht.le _) (le_max_left _ _))
  refine ⟨1, le_rfl, fun T hT ↦ ?_⟩
  obtain ⟨C_poly, hCpoly, hpoly⟩ := heatKernel_le_smallTime_poly hsys hT
  let B_T : ℝ := max (2 * A_t * T) 1 * Real.exp 4
  have hBT_ge1 : 1 ≤ B_T :=
    one_le_mul_of_one_le_of_one_le (le_max_right _ _) (Real.one_le_exp (by norm_num))
  let Th_T : ℝ := max (28 * L₃ * C_q) (B_T ^ 2 / T)
  have hTh_pos : 0 < Th_T := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlog_comp : ∀ {t r : ℝ}, 0 < t → Th_T * t ≤ r →
      (1 / 4) * (1 + truncatedPosLog (T * r / t)) ≤ Real.log (r / (2 * A_t * t)) ∧
        (1 / 2) * Real.log (T * r / t) ≤ Real.log (r / (2 * A_t * t)) ∧
        2 * A_t * Real.exp 3 * t ≤ r := by
    intro t r ht hrt
    have hBT2 : B_T ^ 2 ≤ T * r / t := by
      have h1 : (B_T ^ 2 / T) * t ≤ r :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le).trans hrt
      rw [le_div_iff₀ ht]; field_simp [hT.ne'] at h1 ⊢; linarith
    have hTr_ge_e : Real.exp 1 ≤ T * r / t := by
      have h1 : Real.exp 1 ≤ B_T := by
        calc Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ max (2 * A_t * T) 1 * Real.exp 4 :=
            le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ _)
      have h2 : B_T ≤ B_T ^ 2 := by nlinarith
      exact h1.trans (h2.trans hBT2)
    have hTr_ge1 : 1 ≤ T * r / t := (Real.one_le_exp zero_le_one).trans hTr_ge_e
    have h2At_le : 2 * A_t * T ≤ B_T :=
      (le_max_left _ _).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by norm_num)))
    have hsqrt_le : Real.sqrt (T * r / t) ≤ r / (2 * A_t * t) := by
      have h1 : B_T ≤ Real.sqrt (T * r / t) := by
        rw [← Real.sqrt_sq (zero_le_one.trans hBT_ge1)]
        exact Real.sqrt_le_sqrt hBT2
      have h2 : Real.sqrt (T * r / t) * (2 * A_t * T) ≤ T * r / t := by
        calc Real.sqrt (T * r / t) * (2 * A_t * T)
            ≤ Real.sqrt (T * r / t) * B_T :=
              mul_le_mul_of_nonneg_left h2At_le (Real.sqrt_nonneg _)
          _ ≤ Real.sqrt (T * r / t) * Real.sqrt (T * r / t) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
          _ = T * r / t := Real.mul_self_sqrt (zero_le_one.trans hTr_ge1)
      have hrew : (T * r / t) / (2 * A_t * T) = r / (2 * A_t * t) := by
        field_simp [hT.ne', hAt.ne', ht.ne']
      rw [← hrew, le_div_iff₀ (by positivity)]
      exact h2
    have hrt_exp : 2 * A_t * Real.exp 3 * t ≤ r := by
      have h1 : Real.exp 3 ≤ B_T := by
        calc Real.exp 3 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
          _ ≤ max (2 * A_t * T) 1 * Real.exp 4 :=
            le_mul_of_one_le_left (Real.exp_nonneg _) (le_max_right _ _)
      have h2 : Real.exp 3 ≤ r / (2 * A_t * t) :=
        (h1.trans (by
          rw [← Real.sqrt_sq (zero_le_one.trans hBT_ge1)]
          exact Real.sqrt_le_sqrt hBT2)).trans hsqrt_le
      rw [le_div_iff₀ (by positivity)] at h2; linarith
    have hlog_ge1 : 1 ≤ Real.log (T * r / t) := by
      have := Real.log_le_log (Real.exp_pos 1) hTr_ge_e
      rwa [Real.log_exp] at this
    have hlog_half : (1 / 2) * Real.log (T * r / t) ≤ Real.log (r / (2 * A_t * t)) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr (zero_lt_one.trans_le hTr_ge1)) hsqrt_le
      rwa [Real.log_sqrt (zero_le_one.trans hTr_ge1), div_eq_mul_inv, mul_comm,
        ← one_div] at h
    refine ⟨?_, hlog_half, hrt_exp⟩
    rw [truncatedPosLog_of_one_le hTr_ge1]; linarith
  let L_int : ℝ := 1 + truncatedPosLog (T * Th_T)
  have hLint_pos : 0 < L_int := by linarith [truncatedPosLog_nonneg (T * Th_T)]
  let C₁ : ℝ := max 24 (max (2 * (K : ℝ)) (max (56 * L₃ * C_q) (2 * L_int)))
  have hC₁_ge1 : 1 ≤ C₁ := (by norm_num : (1 : ℝ) ≤ 24).trans (le_max_left _ _)
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
  have hC₁_inv_24 : C₁⁻¹ ≤ 1 / 24 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num : (0 : ℝ) < 24) (le_max_left 24 _)
  have hC₁_inv_2K : C₁⁻¹ ≤ (2 * (K : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) ((le_max_left _ _).trans (le_max_right 24 _))
  have hC₁_inv_q : C₁⁻¹ ≤ (56 * L₃ * C_q)⁻¹ :=
    inv_anti₀ (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right 24 _))
  have hC₁_inv_int : C₁⁻¹ ≤ (2 * L_int)⁻¹ :=
    inv_anti₀ (by positivity)
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right 24 _))
  -- Small-time constants
  let C_du_sm : ℝ := C_du * max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2))
  have hC_du_sm : 0 < C_du_sm := mul_pos hCdu (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  let C_mid : ℝ := C_poly * (T * (2 * (K : ℝ)))
  let C_comp_K : ℝ := C_poly * (Th_T / (2 * (K : ℝ))) ^ ((d : ℝ) / α) *
    (T * (Th_T * T)) ^ (C₁⁻¹ * (Th_T * T)) *
    (Th_T / (2 * (K : ℝ))) ^ (C₁⁻¹ * (Th_T * T))
  let C_far : ℝ := C_du_sm * T ^ (-(d : ℝ) / α)
  let C_du_lg : ℝ := C_du * max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α))
  let c : ℝ := max (1 : ℝ) (max C_poly (max C_mid (max C_comp_K (max C_far C_du_lg))))
  have hc_ge1 : 1 ≤ c := le_max_left _ _
  refine ⟨C₁, hC₁_ge1, c, hc_ge1, ?_, ?_⟩
  · -- Small-time `t ∈ Ioc 0 T`
    intro t ht x y
    have ht0 : 0 < t := ht.1
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
    · rw [← hr0, stableLikeSmallTimeProfile_zero_right ht0 hT]
      exact (hpoly t ht x y).1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right (1 : ℝ) _)) (Real.rpow_nonneg ht0.le _))
    · let r : ℝ := ‖x - y‖
      have hr0' : 0 < r := hr
      by_cases hr1 : r < 1
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one (by norm_num) ht0 hT hr0' hr1,
          mul_min_of_nonneg _ _ (le_trans zero_le_one hc_ge1)]
        have hcp : C_poly ≤ c := (le_max_left _ _).trans (le_max_right (1 : ℝ) _)
        exact le_min
          ((hpoly t ht x y).1.trans (mul_le_mul_of_nonneg_right hcp (Real.rpow_nonneg ht0.le _)))
          (((hpoly t ht x y).2 hr0').trans (mul_le_mul_of_nonneg_right hcp
            (mul_nonneg ht0.le (Real.rpow_nonneg hr0'.le _))))
      · push Not at hr1
        rw [stableLikeSmallTimeProfile_of_top ht0 hT hr1]
        have htr_pos : 0 < t / (T * r) := div_pos ht0 (mul_pos hT hr0')
        have htr_le1 : t / (T * r) ≤ 1 :=
          (div_le_one (mul_pos hT hr0')).mpr (ht.2.trans (le_mul_of_one_le_right hT.le hr1))
        by_cases hr2K : r ≤ 2 * (K : ℝ)
        · -- `1 ≤ r ≤ 2 * K`: `C₁⁻¹ * r ≤ 1`, so `t / (T * r)` dominates
          have hexp_le1 : C₁⁻¹ * r ≤ 1 := by
            calc C₁⁻¹ * r ≤ (2 * (K : ℝ))⁻¹ * (2 * (K : ℝ)) :=
                  mul_le_mul hC₁_inv_2K hr2K hr0'.le (by positivity)
              _ = 1 := inv_mul_cancel₀ (by positivity)
          have hr_pow_le1 : r ^ (-(d : ℝ) - α) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hr1 (by linarith [Nat.cast_nonneg (α := ℝ) d])
          have h1 : p t x y ≤ C_poly * t := by
            calc p t x y ≤ C_poly * (t * r ^ (-(d : ℝ) - α)) := (hpoly t ht x y).2 hr0'
              _ ≤ C_poly * (t * 1) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_pow_le1 ht0.le) hCpoly.le
              _ = C_poly * t := by ring
          have h2 : t ≤ (T * (2 * (K : ℝ))) * (t / (T * r)) ^ (C₁⁻¹ * r) := by
            have hpow : t / (T * r) ≤ (t / (T * r)) ^ (C₁⁻¹ * r) := by
              conv_lhs => rw [← Real.rpow_one (t / (T * r))]
              exact Real.rpow_le_rpow_of_exponent_ge htr_pos htr_le1 hexp_le1
            calc t = (T * r) * (t / (T * r)) := (mul_div_cancel₀ t (mul_pos hT hr0').ne').symm
              _ ≤ (T * (2 * (K : ℝ))) * (t / (T * r)) ^ (C₁⁻¹ * r) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hr2K hT.le) hpow htr_pos.le (by positivity)
          have hfinal : p t x y ≤ C_mid * (t / (T * r)) ^ (C₁⁻¹ * r) := by
            dsimp only [C_mid]
            calc p t x y ≤ C_poly * t := h1
              _ ≤ C_poly * ((T * (2 * (K : ℝ))) * (t / (T * r)) ^ (C₁⁻¹ * r)) :=
                  mul_le_mul_of_nonneg_left h2 hCpoly.le
              _ = _ := by ring
          exact hfinal.trans (mul_le_mul_of_nonneg_right
            (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right (1 : ℝ) _))
            (by positivity))
        · push Not at hr2K
          by_cases hrt : Th_T * t ≤ r
          · obtain ⟨_, hlog_half, hrt_exp⟩ := hlog_comp ht0 hrt
            have hopt := htop_opt ht0 x y hrt_exp
            have hmax := max_rpow_le_smallTime hd1 hα hα₂ ht0 ht.2
            have hTr_pos : 0 < T * r / t := div_pos (mul_pos hT hr0') ht0
            have hexp_eq : Real.exp (-(1 / 12) * r * Real.log (T * r / t)) =
                (t / (T * r)) ^ ((1 / 12) * r) := by
              rw [Real.rpow_def_of_pos htr_pos, show t / (T * r) = (T * r / t)⁻¹ by rw [inv_div],
                Real.log_inv]; congr 1; ring
            have hopt2 : p t x y ≤ C_du_sm * t ^ (-(d : ℝ) / α) *
                (t / (T * r)) ^ ((1 / 12) * r) := by
              rw [← hexp_eq]
              calc p t x y
                  ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                      Real.exp (-(1 / 6) * r * Real.log (r / (2 * A_t * t))) := hopt
                _ ≤ (C_du * (max 1 (T ^ ((d : ℝ) / α - (d : ℝ) / 2)) *
                      t ^ (-(d : ℝ) / α))) *
                      Real.exp (-(1 / 12) * r * Real.log (T * r / t)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdu.le)
                      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _)
                      (mul_nonneg hCdu.le (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                        (Real.rpow_nonneg ht0.le _)))
                _ = C_du_sm * t ^ (-(d : ℝ) / α) *
                      Real.exp (-(1 / 12) * r * Real.log (T * r / t)) := by
                    dsimp only [C_du_sm]; ring
            have hr_ge : (d : ℝ) / α + C₁⁻¹ * r ≤ (1 / 12) * r := by
              have h1 : (d : ℝ) / α ≤ (1 / 24) * r := by linarith
              have h2 : C₁⁻¹ * r ≤ (1 / 24) * r :=
                mul_le_mul_of_nonneg_right hC₁_inv_24 hr0'.le
              linarith
            have hpow_le : (t / (T * r)) ^ ((1 / 12) * r) ≤
                (t / (T * r)) ^ ((d : ℝ) / α) * (t / (T * r)) ^ (C₁⁻¹ * r) := by
              rw [← Real.rpow_add htr_pos]
              exact Real.rpow_le_rpow_of_exponent_ge htr_pos htr_le1 hr_ge
            have ht_kill : t ^ (-(d : ℝ) / α) * (t / (T * r)) ^ ((d : ℝ) / α) ≤
                T ^ (-(d : ℝ) / α) := by
              rw [Real.div_rpow ht0.le (mul_pos hT hr0').le,
                div_eq_mul_inv (t ^ ((d : ℝ) / α)) ((T * r) ^ ((d : ℝ) / α)),
                ← Real.rpow_neg (mul_pos hT hr0').le,
                Real.mul_rpow hT.le hr0'.le]
              have ht_c : t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α) = 1 := by
                rw [← Real.rpow_add ht0, neg_div, neg_add_cancel, Real.rpow_zero]
              have hr_le1 : r ^ (-((d : ℝ) / α)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr (by positivity))
              calc t ^ (-(d : ℝ) / α) *
                    (t ^ ((d : ℝ) / α) * (T ^ (-((d : ℝ) / α)) * r ^ (-((d : ℝ) / α))))
                  = (t ^ (-(d : ℝ) / α) * t ^ ((d : ℝ) / α)) *
                      (T ^ (-((d : ℝ) / α)) * r ^ (-((d : ℝ) / α))) := by ring
                _ = T ^ (-((d : ℝ) / α)) * r ^ (-((d : ℝ) / α)) := by rw [ht_c, one_mul]
                _ ≤ T ^ (-((d : ℝ) / α)) * 1 :=
                    mul_le_mul_of_nonneg_left hr_le1 (Real.rpow_nonneg hT.le _)
                _ = T ^ (-(d : ℝ) / α) := by rw [mul_one, neg_div]
            have hfinal : p t x y ≤ C_far * (t / (T * r)) ^ (C₁⁻¹ * r) := by
              calc p t x y
                  ≤ C_du_sm * t ^ (-(d : ℝ) / α) *
                      ((t / (T * r)) ^ ((d : ℝ) / α) * (t / (T * r)) ^ (C₁⁻¹ * r)) :=
                    hopt2.trans (mul_le_mul_of_nonneg_left hpow_le
                      (mul_nonneg hC_du_sm.le (Real.rpow_nonneg ht0.le _)))
                _ = C_du_sm * (t ^ (-(d : ℝ) / α) * (t / (T * r)) ^ ((d : ℝ) / α)) *
                      (t / (T * r)) ^ (C₁⁻¹ * r) := by ring
                _ ≤ C_du_sm * T ^ (-(d : ℝ) / α) * (t / (T * r)) ^ (C₁⁻¹ * r) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left ht_kill hC_du_sm.le) (by positivity)
                _ = C_far * (t / (T * r)) ^ (C₁⁻¹ * r) := by dsimp only [C_far]
            exact hfinal.trans (mul_le_mul_of_nonneg_right
              (((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
                (le_max_right _ _)).trans (le_max_right (1 : ℝ) _)) (by positivity))
          · push Not at hrt
            -- Compact range: `2 * K < r < Th_T * t ≤ Th_T * T`
            have ht_lb : (2 * (K : ℝ)) / Th_T ≤ t := by
              rw [div_le_iff₀ hTh_pos]; linarith
            have hr_ub : r ≤ Th_T * T := hrt.le.trans (mul_le_mul_of_nonneg_left ht.2 hTh_pos.le)
            have ht_pow : t ^ (-(d : ℝ) / α) ≤
                (Th_T / (2 * (K : ℝ))) ^ ((d : ℝ) / α) := by
              rw [neg_div, Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
              have hinv := inv_anti₀ (div_pos (by positivity) hTh_pos) ht_lb
              rw [inv_div] at hinv
              exact Real.rpow_le_rpow (inv_nonneg.mpr ht0.le) hinv (by positivity)
            have hbase_lb :
                (T * (Th_T * T))⁻¹ * (Th_T / (2 * (K : ℝ)))⁻¹ ≤ t / (T * r) := by
              rw [inv_div, div_eq_mul_inv]
              have h1 : (T * (Th_T * T))⁻¹ ≤ (T * r)⁻¹ :=
                inv_anti₀ (mul_pos hT hr0') (mul_le_mul_of_nonneg_left hr_ub hT.le)
              calc (T * (Th_T * T))⁻¹ * (2 * (K : ℝ) / Th_T)
                  ≤ (T * r)⁻¹ * t := mul_le_mul h1 ht_lb (by positivity) (by positivity)
                _ = t * (T * r)⁻¹ := mul_comm _ _
            have hbase_le1 : (T * (Th_T * T))⁻¹ * (Th_T / (2 * (K : ℝ)))⁻¹ ≤ 1 :=
              hbase_lb.trans htr_le1
            have htr_lb :
                ((T * (Th_T * T)) * (Th_T / (2 * (K : ℝ)))) ^ (-(C₁⁻¹ * (Th_T * T))) ≤
                  (t / (T * r)) ^ (C₁⁻¹ * r) := by
              have h1 :
                  ((T * (Th_T * T))⁻¹ * (Th_T / (2 * (K : ℝ)))⁻¹) ^
                    (C₁⁻¹ * (Th_T * T)) ≤
                      (t / (T * r)) ^ (C₁⁻¹ * r) := by
                calc ((T * (Th_T * T))⁻¹ * (Th_T / (2 * (K : ℝ)))⁻¹) ^
                      (C₁⁻¹ * (Th_T * T))
                    ≤ ((T * (Th_T * T))⁻¹ * (Th_T / (2 * (K : ℝ)))⁻¹) ^ (C₁⁻¹ * r) :=
                      Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le1
                        (mul_le_mul_of_nonneg_left hr_ub (inv_nonneg.mpr hC₁_pos.le))
                  _ ≤ (t / (T * r)) ^ (C₁⁻¹ * r) :=
                      Real.rpow_le_rpow (by positivity) hbase_lb (by positivity)
              refine (le_of_eq ?_).trans h1
              rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), mul_inv]
            have hcancel :
                ((T * (Th_T * T)) ^ (C₁⁻¹ * (Th_T * T)) *
                  (Th_T / (2 * (K : ℝ))) ^ (C₁⁻¹ * (Th_T * T))) *
                ((T * (Th_T * T)) * (Th_T / (2 * (K : ℝ)))) ^
                  (-(C₁⁻¹ * (Th_T * T))) = 1 := by
              rw [← Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
            have hfinal : p t x y ≤ C_comp_K * (t / (T * r)) ^ (C₁⁻¹ * r) := by
              calc p t x y ≤ C_poly * t ^ (-(d : ℝ) / α) := (hpoly t ht x y).1
                _ ≤ C_poly * (Th_T / (2 * (K : ℝ))) ^ ((d : ℝ) / α) :=
                    mul_le_mul_of_nonneg_left ht_pow hCpoly.le
                _ = C_comp_K *
                      ((T * (Th_T * T)) * (Th_T / (2 * (K : ℝ)))) ^
                        (-(C₁⁻¹ * (Th_T * T))) := by
                    dsimp only [C_comp_K]
                    calc C_poly * (Th_T / (2 * (K : ℝ))) ^ ((d : ℝ) / α)
                        = C_poly * (Th_T / (2 * (K : ℝ))) ^ ((d : ℝ) / α) *
                            (((T * (Th_T * T)) ^ (C₁⁻¹ * (Th_T * T)) *
                              (Th_T / (2 * (K : ℝ))) ^ (C₁⁻¹ * (Th_T * T))) *
                            ((T * (Th_T * T)) *
                              (Th_T / (2 * (K : ℝ)))) ^ (-(C₁⁻¹ * (Th_T * T)))) := by
                          rw [hcancel, mul_one]
                      _ = _ := by ring
                _ ≤ C_comp_K * (t / (T * r)) ^ (C₁⁻¹ * r) :=
                    mul_le_mul_of_nonneg_left htr_lb (by positivity)
            exact hfinal.trans (mul_le_mul_of_nonneg_right
              ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
                (le_max_right (1 : ℝ) _)) (by positivity))
  · -- Large-time `t ≥ T`
    intro t ht x y
    have ht0 : 0 < t := hT.trans_le ht
    have hmax := max_rpow_le_largeTime hd1 hα hα₂ hT ht
    have hCdu_c : C_du_lg ≤ c :=
      (((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (le_max_right _ _)).trans (le_max_right (1 : ℝ) _))
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hr0 | hr
    · rw [← hr0, stableLikeLargeTimeProfile_ne_zero_of_nonpos ENNReal.top_ne_zero ht0 hT le_rfl]
      have h0 := hdu (lam := 0) (G := 0) le_rfl ht0
        (fun ρ _ ↦ by simp only [radialDaviesGauge_zero, le_rfl]) x y
      simp only [neg_zero, zero_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h0
      exact (h0.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmax hCdu.le)).trans
        (mul_le_mul_of_nonneg_right hCdu_c (Real.rpow_nonneg ht0.le _))
    · rw [stableLikeLargeTimeProfile_of_top ht0 hT hr]
      let r : ℝ := ‖x - y‖
      have hr0' : 0 < r := hr
      let M_lg : ℝ := min (r * (1 + truncatedPosLog (T * r / t))) (r ^ (2 : ℕ) / t)
      have hM_lg_nn : 0 ≤ M_lg := le_min
        (mul_nonneg hr0'.le (by linarith [truncatedPosLog_nonneg (T * r / t)]))
        (by positivity)
      have hfrom_exp : ∀ {lam G : ℝ}, 0 ≤ lam →
          (∀ ρ ≥ 1, radialDaviesGauge ⊤ d α ψ ρ lam ≤ G) →
          -lam * r + 14 * L₃ * G * t ≤ -C₁⁻¹ * M_lg →
          p t x y ≤ c * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
        intro lam G hlam hG hexp
        have h0 := hdu hlam ht0 hG x y
        have h1 : p t x y ≤ C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
          calc p t x y
              ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                  Real.exp (-lam * r + 14 * L₃ * G * t) := h0
            _ ≤ (C_du * (max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2))) *
                  Real.exp (-C₁⁻¹ * M_lg) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdu.le)
                  (Real.exp_le_exp.mpr hexp) (Real.exp_nonneg _)
                  (mul_nonneg hCdu.le (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                    (Real.rpow_nonneg ht0.le _)))
            _ = C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
                dsimp only [C_du_lg]; ring
        exact h1.trans (mul_le_mul_of_nonneg_right hCdu_c (by positivity))
      by_cases h1 : r ≤ 28 * L₃ * C_q * t
      · let lam : ℝ := r / (28 * L₃ * C_q * t)
        have hlam_nn : 0 ≤ lam := by positivity
        have hlam_le1 : lam ≤ 1 := (div_le_one (by positivity)).mpr h1
        refine hfrom_exp hlam_nn
          (fun ρ hρ1 ↦ hgauge_q (zero_lt_one.trans_le hρ1) hlam_nn hlam_le1) ?_
        have hrew : -lam * r + 14 * L₃ * (C_q * lam ^ 2) * t =
            -(r ^ (2 : ℕ) / (56 * L₃ * C_q * t)) := by
          dsimp only [lam]; field_simp [hL₃.ne', hCq.ne', ht0.ne']; ring
        rw [hrew]
        have hle : C₁⁻¹ * M_lg ≤ (56 * L₃ * C_q)⁻¹ * (r ^ (2 : ℕ) / t) :=
          (mul_le_mul_of_nonneg_left (min_le_right _ (r ^ (2 : ℕ) / t))
            (inv_nonneg.mpr hC₁_pos.le)).trans
            (mul_le_mul_of_nonneg_right hC₁_inv_q (by positivity))
        have hdiv : (56 * L₃ * C_q)⁻¹ * (r ^ (2 : ℕ) / t) =
            r ^ (2 : ℕ) / (56 * L₃ * C_q * t) := by ring
        linarith
      · push Not at h1
        by_cases h2 : r ≤ Th_T * t
        · refine hfrom_exp zero_le_one
            (fun ρ hρ1 ↦ hgauge_q (zero_lt_one.trans_le hρ1) zero_le_one le_rfl) ?_
          have hlog_le : 1 + truncatedPosLog (T * r / t) ≤ L_int := by
            have hdiv : T * r / t ≤ T * Th_T := by
              rw [div_le_iff₀ ht0]; nlinarith
            exact add_le_add le_rfl (monotone_truncatedPosLog hdiv)
          have hM_le : M_lg ≤ r * L_int :=
            (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hlog_le hr0'.le)
          have hC1M : C₁⁻¹ * M_lg ≤ r / 2 := by
            calc C₁⁻¹ * M_lg ≤ (2 * L_int)⁻¹ * (r * L_int) :=
                  mul_le_mul hC₁_inv_int hM_le hM_lg_nn (by positivity)
              _ = r / 2 := by field_simp [hLint_pos.ne']
          have hhalf : -1 * r + 14 * L₃ * (C_q * 1 ^ 2) * t ≤ -(r / 2) := by linarith
          linarith
        · push Not at h2
          obtain ⟨hlog_lb, _, hrt_exp⟩ := hlog_comp ht0 h2.le
          have hopt := htop_opt ht0 x y hrt_exp
          have hC1_le : C₁⁻¹ * M_lg ≤ (1 / 6) * r * Real.log (r / (2 * A_t * t)) := by
            calc C₁⁻¹ * M_lg
                ≤ (1 / 24) * (r * (1 + truncatedPosLog (T * r / t))) :=
                  mul_le_mul hC₁_inv_24 (min_le_left _ _) hM_lg_nn (by norm_num)
              _ = (1 / 6) * r * ((1 / 4) * (1 + truncatedPosLog (T * r / t))) := by ring
              _ ≤ (1 / 6) * r * Real.log (r / (2 * A_t * t)) :=
                  mul_le_mul_of_nonneg_left hlog_lb (by positivity)
          have h1 :
              p t x y ≤ C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
            calc p t x y
                ≤ C_du * max (t ^ (-(d : ℝ) / α)) (t ^ (-(d : ℝ) / 2)) *
                    Real.exp (-(1 / 6) * r * Real.log (r / (2 * A_t * t))) := hopt
              _ ≤ (C_du * (max 1 (T ^ ((d : ℝ) / 2 - (d : ℝ) / α)) * t ^ (-(d : ℝ) / 2))) *
                    Real.exp (-C₁⁻¹ * M_lg) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hmax hCdu.le)
                    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
                    (mul_nonneg hCdu.le (mul_nonneg (le_trans zero_le_one (le_max_left _ _))
                      (Real.rpow_nonneg ht0.le _)))
              _ = C_du_lg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁⁻¹ * M_lg)) := by
                  dsimp only [C_du_lg]; ring
          exact h1.trans (mul_le_mul_of_nonneg_right hCdu_c (by positivity))

/-- Complete whole-space Chen–Kumagai / Chen–Kim–Kumagai Aronson heat-kernel upper bound for
all tempering regimes $\beta \in [0, \infty]$ and all time thresholds $T > 0$, with tempering
comparison rate $\gamma_{\mathrm{up}} \ge 1$ independent of $T$. -/
theorem exists_wholeSpace_aronson_upper (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∃ γ_up ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeSmallTimeProfile β d α C₁⁻¹ γ_up⁻¹ T t ‖x - y‖) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        p t x y ≤ c * stableLikeLargeTimeProfile β d α C₁⁻¹ T t ‖x - y‖) := by
  by_cases hβ0 : β = 0
  · subst hβ0; exact aronson_upper_zero hsys
  · by_cases hβ1 : β ≤ 1
    · exact aronson_upper_subexp hsys hβ0 hβ1
    · by_cases htop : β = ⊤
      · subst htop; exact aronson_upper_top hsys
      · exact aronson_upper_superexp hsys (not_le.mp hβ1) htop

end FourRegimeUpper

end ProbabilityTheory
