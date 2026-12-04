module

public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.AronsonUpper

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Scale-Invariant Complement-Ball Tail-Mass Decay

Deduces the uniform scale-invariant complement-ball tail-mass decay estimate
$\int_{B(x, R)^c} p(t, x, y)\,dy \le \delta$ for $t \in (0, \kappa_0 \Phi_{\beta, \alpha}(R)]$
from the small-jump upper bound (`DaviesGauge.heatKernel_le_smallJump`) and the large-time Aronson
upper bound (`AronsonUpper.exists_wholeSpace_aronson_upper`).

## Main declarations

* `ProbabilityTheory.exists_tail_mass_le`: uniform scale-invariant complement-ball tail-mass
  decay $\int_{B(x, R)^c} p(t, x, y)\,dy \le \delta$ for
  $t \in (0, \kappa_0 \Phi_{\beta,\alpha}(R)]$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 3. Scale-Invariant Complement-Ball Tail-Mass Decay -/

section TailMassDecay

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Exact exterior-ball radial power integral for $s > d$:
$$\int_{\overline{B}(0, R)^c} \|u\|^{-s}\,du = d \omega_d \frac{R^{d - s}}{s - d}.$$ -/
private lemma integral_norm_rpow_compl_closedBall (hd : 1 ≤ d) {s R : ℝ}
    (hs : (d : ℝ) < s) (hR : 0 < R) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (-s))
      (Metric.closedBall 0 R)ᶜ volume ∧
      ∫ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖u‖ ^ (-s) =
        (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
          (R ^ ((d : ℝ) - s) / (s - (d : ℝ))) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    cases d with
    | zero => omega
    | succ n => infer_instance
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by simp
  have hint : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (-s))
      (Metric.closedBall 0 R)ᶜ volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (R := R) hR, hfinrank]; linarith
  refine ⟨hint, ?_⟩
  let f : ℝ → ℝ := (Ioi R).indicator (fun r ↦ r ^ (-s))
  have hconv : ∫ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, ‖u‖ ^ (-s) =
      ∫ u : EuclideanSpace ℝ (Fin d), f ‖u‖ := by
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet.compl]
    congr 1; ext u; simp [f, Set.indicator, Metric.mem_closedBall, not_le]
  rw [hconv, MeasureTheory.integral_fun_norm_addHaar volume f]
  have hfin_nat : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := by simp
  rw [hfin_nat]
  have heq : Set.EqOn (fun r : ℝ ↦ r ^ (d - 1) • f r)
      ((Ioi R).indicator fun r ↦ r ^ ((d : ℝ) - 1 - s)) (Ioi 0) := by
    intro r hr
    by_cases hrR : R < r
    · simp only [f, indicator_of_mem (show r ∈ Ioi R from hrR), smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr, ← sub_eq_add_neg]
    · simp [f, hrR]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi hR.le),
    integral_Ioi_rpow_of_lt (by linarith) hR]
  simp only [nsmul_eq_mul, smul_eq_mul]
  have hne : s - (d : ℝ) ≠ 0 := by linarith
  have hne' : (d : ℝ) - s ≠ 0 := by linarith
  have hexp : (d : ℝ) - 1 - s + 1 = (d : ℝ) - s := by ring
  rw [hexp]; field_simp [hne, hne']; ring

/-- Uniform scale-invariant complement-ball tail-mass decay: for every $\delta > 0$, there exists
$\kappa_0 > 0$ such that for every radius $R > 0$, every
$t \in (0, \kappa_0 \Phi_{\beta,\alpha}(R)]$, and every $x \in \mathbb{R}^d$,
$$\int_{B(x, R)^c} p(t, x, y)\,dy \le \delta.$$ -/
theorem exists_tail_mass_le (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∀ δ > 0, ∃ κ₀ > 0, ∀ {R : ℝ}, 0 < R →
      ∀ t ∈ Ioc 0 (κ₀ * stableLikeScale β α R), ∀ x : EuclideanSpace ℝ (Fin d),
        transitionProb p t x (Metric.ball x R)ᶜ volume ≤ δ := by
  intro δ hδ
  have hα := hsys.admissible.alpha_pos
  have hd1 := hsys.admissible.one_le_dim
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  obtain ⟨c₀, hc₀, L₃, hL₃, C₀, hC₀, C_M, hC_M, hsm⟩ := heatKernel_le_smallJump hsys
  let K : ℕ := Nat.ceil (12 * ((d : ℝ) / α + 1)) + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  let A_sj : ℝ := c₀ * Real.exp 3 * (K : ℝ) ^ α
  have hAsj : 0 < A_sj := by positivity
  let C_sj : ℝ := (C₀ * Real.exp C_M + L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * ((d : ℝ) * ω / α)
  have hCsj : 0 < C_sj := by positivity
  -- Helper: small-jump tail integral bound whenever `A_sj * t ≤ R^α` and `(β = 0 ∨ t ≤ 1)`
  have htail_sj : ∀ {R t : ℝ}, 0 < R → 0 < t → (β = 0 ∨ t ≤ 1) → A_sj * t ≤ R ^ α →
      ∀ x : EuclideanSpace ℝ (Fin d),
        transitionProb p t x (Metric.ball x R)ᶜ volume ≤ C_sj * (t * R ^ (-α)) := by
    intro R t hR ht hbt hcond x
    have hhp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
    have hsp0 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) = 0 := by
      cases d with
      | zero => omega
      | succ n => exact Measure.addHaar_sphere volume 0 R
    have hcb_ae : ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ : Set _) =ᵐ[volume]
        (Metric.closedBall 0 R)ᶜ := by
      have h1 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R : Set _) =ᵐ[volume]
          Metric.ball 0 R := by
        rw [← Metric.ball_union_sphere]
        exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hsp0)
      exact h1.symm.compl
    have hshift : transitionProb p t x (Metric.ball x R)ᶜ volume =
        ∫ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, p t x (x + u) := by
      rw [transitionProb_apply]
      have htr : ∫ y in (Metric.ball x R)ᶜ, p t x y =
          ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, p t x (x + u) := by
        rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl,
          ← integral_indicator Metric.isOpen_ball.measurableSet.compl,
          ← MeasureTheory.integral_add_left_eq_self
            (fun y ↦ (Metric.ball x R)ᶜ.indicator (p t x) y) x]
        congr 1; ext u
        by_cases hu : u ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
        · have hx : x + u ∈ (Metric.ball x R)ᶜ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hu
          simp [hu, hx]
        · have hx : x + u ∉ (Metric.ball x R)ᶜ := by
            simpa [Metric.mem_ball, dist_eq_norm] using hu
          simp [hu, hx]
      rw [htr, setIntegral_congr_set hcb_ae]
    rw [hshift]
    obtain ⟨hdom_int, hdom_val⟩ := integral_norm_rpow_compl_closedBall hd1
      (s := (d : ℝ) + α) (by linarith) hR
    let M_c : ℝ := (C₀ * Real.exp C_M + L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * t
    have hpt : ∀ u ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
        p t x (x + u) ≤ M_c * ‖u‖ ^ (-((d : ℝ) + α)) := by
      intro u hu
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
      have hu0 : 0 < ‖u‖ := hR.trans hu
      have hnorm_eq : ‖x - (x + u)‖ = ‖u‖ := by
        rw [show x - (x + u) = -u by abel, norm_neg]
      have hcond_u : c₀ * Real.exp 3 * (K : ℝ) ^ α * t ≤ ‖x - (x + u)‖ ^ α := by
        rw [hnorm_eq]; exact hcond.trans (Real.rpow_le_rpow hR.le hu.le hα.le)
      have h1 := hsm ht x (x + u) (hnorm_eq.symm ▸ hu0) hcond_u
      rw [hnorm_eq] at h1 hcond_u
      have hexp_t : Real.exp (if β = 0 then 0 else C_M * t) ≤ Real.exp C_M := by
        rcases hbt with hβ0 | ht1
        · simp only [hβ0, ↓reduceIte]; exact Real.exp_le_exp.mpr hC_M.le
        · split_ifs
          · exact Real.exp_le_exp.mpr hC_M.le
          · exact Real.exp_le_exp.mpr (by nlinarith)
      have hu_le1 : c₀ * (K : ℝ) ^ α * t / ‖u‖ ^ α ≤ 1 := by
        rw [div_le_one (Real.rpow_pos_of_pos hu0 α)]
        have he3 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
        have hfac : 0 ≤ c₀ * (K : ℝ) ^ α * t := by positivity
        nlinarith [hcond_u]
      have hu_pow : (c₀ * (K : ℝ) ^ α * t / ‖u‖ ^ α) ^ ((K : ℝ) / 6) ≤ 1 :=
        Real.rpow_le_one (by positivity) hu_le1 (by positivity)
      have hj_le : stableLikeRadialProfile β d α ψ (‖u‖ / (K : ℝ)) ≤
          (K : ℝ) ^ ((d : ℝ) + α) * ‖u‖ ^ (-(d : ℝ) - α) := by
        have h0 := stableLikeRadialProfile_le_rpow d α hsys.admissible.hasTemperingProfile
          (div_pos hu0 hK_pos)
        refine h0.trans_eq ?_
        rw [Real.div_rpow hu0.le hK_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hK_pos.le, show -(-(d : ℝ) - α) = (d : ℝ) + α by ring, mul_comm]
      rw [show -((d : ℝ) + α) = -(d : ℝ) - α by ring]
      have hfirst : (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * ‖u‖ ^ (-(d : ℝ) - α) *
          (c₀ * (K : ℝ) ^ α * t / ‖u‖ ^ α) ^ ((K : ℝ) / 6) ≤
          (C₀ * Real.exp C_M) * t * ‖u‖ ^ (-(d : ℝ) - α) := by
        calc _ ≤ (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * t * ‖u‖ ^ (-(d : ℝ) - α) * 1 :=
              mul_le_mul_of_nonneg_left hu_pow (by positivity)
          _ = (C₀ * Real.exp (if β = 0 then 0 else C_M * t)) * (t * ‖u‖ ^ (-(d : ℝ) - α)) := by ring
          _ ≤ (C₀ * Real.exp C_M) * (t * ‖u‖ ^ (-(d : ℝ) - α)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_t hC₀.le) (by positivity)
          _ = (C₀ * Real.exp C_M) * t * ‖u‖ ^ (-(d : ℝ) - α) := by ring
      have hsec : t * (L₃ * stableLikeRadialProfile β d α ψ (‖u‖ / (K : ℝ))) ≤
          (L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * t * ‖u‖ ^ (-(d : ℝ) - α) := by
        calc t * (L₃ * stableLikeRadialProfile β d α ψ (‖u‖ / (K : ℝ)))
            ≤ t * (L₃ * ((K : ℝ) ^ ((d : ℝ) + α) * ‖u‖ ^ (-(d : ℝ) - α))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_le hL₃.le) ht.le
          _ = (L₃ * (K : ℝ) ^ ((d : ℝ) + α)) * t * ‖u‖ ^ (-(d : ℝ) - α) := by ring
      dsimp only [M_c]; linarith
    have hp_int : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ p t x (x + u))
        (Metric.closedBall 0 R)ᶜ volume := by
      have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ p t x (x + u)) :=
        ((hhp.measurable.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).comp (measurable_const.add measurable_id))
      refine (hdom_int.const_mul M_c).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with u hu
      rw [Real.norm_of_nonneg (hhp.nonneg ht x (x + u))]
      exact hpt u hu
    have hmono := setIntegral_mono_on hp_int (hdom_int.const_mul M_c)
      Metric.isClosed_closedBall.measurableSet.compl hpt
    rw [integral_const_mul, hdom_val] at hmono
    refine hmono.trans_eq ?_
    rw [show (d : ℝ) - ((d : ℝ) + α) = -α by ring, show (d : ℝ) + α - (d : ℝ) = α by ring]
    dsimp only [M_c, C_sj, ω]; ring
  by_cases hβ0 : β = 0
  · subst hβ0
    let κ₀ : ℝ := min (A_sj⁻¹) (δ / C_sj)
    refine ⟨κ₀, lt_min (inv_pos.mpr hAsj) (div_pos hδ hCsj), fun {R} hR t ht x ↦ ?_⟩
    have hsc : stableLikeScale 0 α R = R ^ α := by
      rw [stableLikeScale_zero_left, stableLikeAsymptoticScale_zero_of_pos α hR]
    rw [hsc] at ht
    have hcond : A_sj * t ≤ R ^ α := by
      calc A_sj * t ≤ A_sj * (κ₀ * R ^ α) := mul_le_mul_of_nonneg_left ht.2 hAsj.le
        _ ≤ A_sj * (A_sj⁻¹ * R ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hR.le _)) hAsj.le
        _ = R ^ α := by field_simp [hAsj.ne']
    have h1 := htail_sj hR ht.1 (Or.inl rfl) hcond x
    have htR : t * R ^ (-α) ≤ κ₀ := by
      rw [Real.rpow_neg hR.le]
      calc t * (R ^ α)⁻¹ ≤ (κ₀ * R ^ α) * (R ^ α)⁻¹ :=
            mul_le_mul_of_nonneg_right ht.2 (by positivity)
        _ = κ₀ := mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hR α).ne' κ₀
    calc transitionProb p t x (Metric.ball x R)ᶜ volume
        ≤ C_sj * (t * R ^ (-α)) := h1
      _ ≤ C_sj * κ₀ := mul_le_mul_of_nonneg_left htR hCsj.le
      _ ≤ C_sj * (δ / C_sj) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCsj.le
      _ = δ := mul_div_cancel₀ δ hCsj.ne'
  · -- `β ≠ 0`: combine small-jump tail (`R ≤ 1 ∨ t ≤ 1`) with large-time `T = 1` bound (`t ≥ 1`)
    obtain ⟨γ_up, _, hup⟩ := exists_wholeSpace_aronson_upper hsys
    obtain ⟨C₁, hC₁_ge1, c_ar, hc_ar, _, hlg⟩ := hup 1 zero_lt_one
    have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁_ge1
    let a : ℝ := C₁⁻¹
    have ha : 0 < a := inv_pos.mpr hC₁_pos
    let b : ℝ := if β ≤ 1 then β.toReal else 1
    have hb_pos : 0 < b := by
      dsimp only [b]; split_ifs with h1
      · exact ENNReal.toReal_pos hβ0 (ne_top_of_le_ne_top ENNReal.one_ne_top h1)
      · exact zero_lt_one
    -- For `t ≥ 1, ‖u‖ > 1`, `p t x (x+u) ≤ c_ar * t^(-d/2) * (e^(-a‖u‖^b) + e^(-a‖u‖^2/t))`
    let m : ℕ := d + 1
    let n : ℕ := Nat.ceil (((d : ℝ) + 1) / b) + 1
    have hnb_ge : (d : ℝ) + 1 ≤ (n : ℝ) * b := by
      have h1 : ((d : ℝ) + 1) / b ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
      exact (div_le_iff₀ hb_pos).mp h1
    let C_g1 : ℝ := c_ar * ((m.factorial : ℝ) / a ^ m) * ((d : ℝ) * ω / ((d : ℝ) + 2))
    let C_g2 : ℝ := c_ar * ((n.factorial : ℝ) / a ^ n) * ((d : ℝ) * ω / ((n : ℝ) * b - (d : ℝ)))
    have hCg1 : 0 < C_g1 := by positivity
    have hCg2 : 0 < C_g2 := by
      have : 0 < (n : ℝ) * b - (d : ℝ) := by linarith
      positivity
    let κ_sj : ℝ := min 1 (min A_sj⁻¹ (min (A_sj ^ (-(4 / α)))
      (min (δ / C_sj) (min ((δ / C_sj) ^ 2) ((δ / C_sj) ^ (4 / α))))))
    let κ_lg : ℝ := min (1 / 2)
      (min ((δ / (2 * C_g1)) ^ (1 / ((d : ℝ) / 2 + 1))) ((δ / (2 * C_g2)) ^ 2))
    let κ₀ : ℝ := min κ_sj κ_lg
    have hκ₀ : 0 < κ₀ := by
      dsimp only [κ₀, κ_sj, κ_lg]
      exact lt_min
        (lt_min zero_lt_one (lt_min (inv_pos.mpr hAsj) (lt_min (Real.rpow_pos_of_pos hAsj _)
          (lt_min (div_pos hδ hCsj) (lt_min (by positivity)
            (Real.rpow_pos_of_pos (div_pos hδ hCsj) _))))))
        (lt_min (by norm_num) (lt_min (Real.rpow_pos_of_pos (by positivity) _) (by positivity)))
    have hκ_le_sj : κ₀ ≤ κ_sj := min_le_left _ _
    have hκ_le_lg : κ₀ ≤ κ_lg := min_le_right _ _
    have hκ_le1 : κ₀ ≤ 1 := hκ_le_sj.trans (min_le_left _ _)
    have hκ_Asj : κ₀ ≤ A_sj⁻¹ := hκ_le_sj.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hκ_Asj4 : κ₀ ≤ A_sj ^ (-(4 / α)) :=
      hκ_le_sj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hκ_δ : κ₀ ≤ δ / C_sj :=
      hκ_le_sj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hκ_δsq : κ₀ ≤ (δ / C_sj) ^ 2 :=
      hκ_le_sj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hκ_δ4 : κ₀ ≤ (δ / C_sj) ^ (4 / α) :=
      hκ_le_sj.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    refine ⟨κ₀, hκ₀, fun {R} hR t ht x ↦ ?_⟩
    by_cases hR1 : R ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hR, hR1⟩] at ht
      have ht1 : t ≤ 1 := ht.2.trans
        ((mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) hκ_le1).trans
          (Real.rpow_le_one hR.le hR1 hα.le))
      have hcond : A_sj * t ≤ R ^ α := by
        calc A_sj * t ≤ A_sj * (κ₀ * R ^ α) := mul_le_mul_of_nonneg_left ht.2 hAsj.le
          _ ≤ A_sj * (A_sj⁻¹ * R ^ α) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hκ_Asj (Real.rpow_nonneg hR.le _)) hAsj.le
          _ = R ^ α := by field_simp [hAsj.ne']
      have htR : t * R ^ (-α) ≤ κ₀ := by
        rw [Real.rpow_neg hR.le]
        calc t * (R ^ α)⁻¹ ≤ (κ₀ * R ^ α) * (R ^ α)⁻¹ :=
              mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = κ₀ := mul_inv_cancel_right₀ (Real.rpow_pos_of_pos hR α).ne' κ₀
      calc transitionProb p t x (Metric.ball x R)ᶜ volume
          ≤ C_sj * (t * R ^ (-α)) := htail_sj hR ht.1 (Or.inr ht1) hcond x
        _ ≤ C_sj * κ₀ := mul_le_mul_of_nonneg_left htR hCsj.le
        _ ≤ C_sj * (δ / C_sj) := mul_le_mul_of_nonneg_left hκ_δ hCsj.le
        _ = δ := mul_div_cancel₀ δ hCsj.ne'
    · push Not at hR1
      rw [stableLikeScale_of_one_lt β α hR1,
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ0 α hR, Real.rpow_two] at ht
      by_cases ht1 : t ≤ 1
      · -- `R > 1, t ≤ 1`: split on `R ≤ κ₀^(-1/4)` vs `R > κ₀^(-1/4)`
        by_cases hRsmall : R ≤ κ₀ ^ (-(1 / 4 : ℝ))
        · have ht_le_sqrt : t ≤ κ₀ ^ (1 / 2 : ℝ) := by
            have hR2 : R ^ 2 ≤ κ₀ ^ (-(1 / 2 : ℝ)) := by
              have h1 := pow_le_pow_left₀ hR.le hRsmall 2
              refine h1.trans_eq ?_
              rw [← Real.rpow_natCast, ← Real.rpow_mul hκ₀.le]; congr 1; norm_num
            calc t ≤ κ₀ * R ^ 2 := ht.2
              _ ≤ κ₀ * κ₀ ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hR2 hκ₀.le
              _ = κ₀ ^ (1 / 2 : ℝ) := by
                  conv_lhs => arg 1; rw [← Real.rpow_one κ₀]
                  rw [← Real.rpow_add hκ₀]; congr 1; norm_num
          have hκ_Asj2 : κ₀ ^ (1 / 2 : ℝ) ≤ A_sj⁻¹ := by
            rcases le_total A_sj 1 with hA1 | h1A
            · exact (Real.rpow_le_one hκ₀.le hκ_le1 (by norm_num)).trans
                ((one_le_inv₀ hAsj).mpr hA1)
            · have hp := Real.rpow_le_rpow hκ₀.le hκ_Asj4 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rw [← Real.rpow_mul hAsj.le,
                show -(4 / α) * (1 / 2) = -(2 / α) by ring] at hp
              have hexp : -(2 / α) ≤ -1 := by
                have h2α : 1 ≤ 2 / α := (one_le_div hα).mpr hsys.admissible.alpha_lt_two.le
                linarith
              exact hp.trans ((Real.rpow_le_rpow_of_exponent_le h1A hexp).trans_eq
                (Real.rpow_neg_one A_sj))
          have hcond : A_sj * t ≤ R ^ α := by
            have h1 : A_sj * t ≤ 1 := by
              calc A_sj * t ≤ A_sj * κ₀ ^ (1 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_left ht_le_sqrt hAsj.le
                _ ≤ A_sj * A_sj⁻¹ := mul_le_mul_of_nonneg_left hκ_Asj2 hAsj.le
                _ = 1 := mul_inv_cancel₀ hAsj.ne'
            exact h1.trans (Real.one_le_rpow hR1.le hα.le)
          have hκ_δ2 : κ₀ ^ (1 / 2 : ℝ) ≤ δ / C_sj := by
            have hp := Real.rpow_le_rpow hκ₀.le hκ_δsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rwa [← Real.rpow_natCast (δ / C_sj) 2, ← Real.rpow_mul (by positivity),
              show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at hp
          have hR_neg_le1 : R ^ (-α) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hR1.le (by linarith)
          calc transitionProb p t x (Metric.ball x R)ᶜ volume
              ≤ C_sj * (t * R ^ (-α)) := htail_sj hR ht.1 (Or.inr ht1) hcond x
            _ ≤ C_sj * (κ₀ ^ (1 / 2 : ℝ) * 1) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ht_le_sqrt hR_neg_le1 (Real.rpow_nonneg hR.le _) (by positivity))
                  hCsj.le
            _ = C_sj * κ₀ ^ (1 / 2 : ℝ) := by rw [mul_one]
            _ ≤ C_sj * (δ / C_sj) := mul_le_mul_of_nonneg_left hκ_δ2 hCsj.le
            _ = δ := mul_div_cancel₀ δ hCsj.ne'
        · push Not at hRsmall
          have hR_neg_le : R ^ (-α) ≤ κ₀ ^ (α / 4) := by
            have hp := Real.rpow_le_rpow (by positivity) hRsmall.le hα.le
            rw [← Real.rpow_mul hκ₀.le, show -(1 / 4 : ℝ) * α = -(α / 4) by ring] at hp
            rw [Real.rpow_neg hR.le]
            have hinv := inv_anti₀ (Real.rpow_pos_of_pos hκ₀ _) hp
            rwa [← Real.rpow_neg hκ₀.le, neg_neg] at hinv
          have hcond : A_sj * t ≤ R ^ α := by
            have hp := Real.rpow_le_rpow hκ₀.le hκ_Asj4 (by positivity : (0 : ℝ) ≤ α / 4)
            rw [← Real.rpow_mul hAsj.le, show -(4 / α) * (α / 4) = -1 by field_simp [hα.ne'],
              Real.rpow_neg_one] at hp
            have hR_lb : A_sj ≤ R ^ α := by
              have hinv := inv_anti₀ (Real.rpow_pos_of_pos hR _) (hR_neg_le.trans hp)
              rw [Real.rpow_neg hR.le, inv_inv, inv_inv] at hinv; exact hinv
            calc A_sj * t ≤ A_sj * 1 := mul_le_mul_of_nonneg_left ht1 hAsj.le
              _ = A_sj := mul_one _
              _ ≤ R ^ α := hR_lb
          have hκ_δα : κ₀ ^ (α / 4) ≤ δ / C_sj := by
            have hp := Real.rpow_le_rpow hκ₀.le hκ_δ4 (by positivity : (0 : ℝ) ≤ α / 4)
            rwa [← Real.rpow_mul (by positivity), show (4 / α) * (α / 4) = 1 by field_simp [hα.ne'],
              Real.rpow_one] at hp
          calc transitionProb p t x (Metric.ball x R)ᶜ volume
              ≤ C_sj * (t * R ^ (-α)) := htail_sj hR ht.1 (Or.inr ht1) hcond x
            _ ≤ C_sj * (1 * κ₀ ^ (α / 4)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ht1 hR_neg_le (Real.rpow_nonneg hR.le _) zero_le_one) hCsj.le
            _ = C_sj * κ₀ ^ (α / 4) := by rw [one_mul]
            _ ≤ C_sj * (δ / C_sj) := mul_le_mul_of_nonneg_left hκ_δα hCsj.le
            _ = δ := mul_div_cancel₀ δ hCsj.ne'
      · push Not at ht1
        -- `R > 1, t > 1`, `t ≤ κ₀ * R^2`: use large-time Aronson upper bound at `T = 1`
        have hhp := hsys.killedFamily.isSymmetricSubMarkovDensity_ambient
        have hsp0 : volume (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) R) = 0 := by
          cases d with
          | zero => omega
          | succ k => exact Measure.addHaar_sphere volume 0 R
        have hcb_ae : ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ : Set _) =ᵐ[volume]
            (Metric.closedBall 0 R)ᶜ := by
          have h1 : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R : Set _) =ᵐ[volume]
              Metric.ball 0 R := by
            rw [← Metric.ball_union_sphere]
            exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hsp0)
          exact h1.symm.compl
        have hshift : transitionProb p t x (Metric.ball x R)ᶜ volume =
            ∫ u in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, p t x (x + u) := by
          rw [transitionProb_apply, ← integral_indicator Metric.isOpen_ball.measurableSet.compl,
            ← MeasureTheory.integral_add_left_eq_self
              (fun y ↦ (Metric.ball x R)ᶜ.indicator (p t x) y) x]
          have htr : ∫ u, (Metric.ball x R)ᶜ.indicator (p t x) (x + u) =
              ∫ u in (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ, p t x (x + u) := by
            rw [← integral_indicator Metric.isOpen_ball.measurableSet.compl]
            congr 1; ext u
            by_cases hu : u ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ
            · have hx : x + u ∈ (Metric.ball x R)ᶜ := by
                simpa [Metric.mem_ball, dist_eq_norm] using hu
              simp [hu, hx]
            · have hx : x + u ∉ (Metric.ball x R)ᶜ := by
                simpa [Metric.mem_ball, dist_eq_norm] using hu
              simp [hu, hx]
          rw [htr, setIntegral_congr_set hcb_ae]
        rw [hshift]
        let A₁ : ℝ := c_ar * t ^ (-(d : ℝ) / 2) * ((m.factorial : ℝ) / a ^ m) * t ^ m
        let A₂ : ℝ := c_ar * ((n.factorial : ℝ) / a ^ n)
        have hpt : ∀ u ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)ᶜ,
            p t x (x + u) ≤ A₁ * ‖u‖ ^ (-(2 * (m : ℝ))) + A₂ * ‖u‖ ^ (-((n : ℝ) * b)) := by
          intro u hu
          rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
          have hu1 : 1 < ‖u‖ := hR1.trans hu
          have hu0 : 0 < ‖u‖ := zero_lt_one.trans hu1
          have hnorm_eq : ‖x - (x + u)‖ = ‖u‖ := by
            rw [show x - (x + u) = -u by abel, norm_neg]
          have h1 := hlg t ht1.le x (x + u)
          rw [hnorm_eq] at h1
          have hprof_le : stableLikeLargeTimeProfile β d α a 1 t ‖u‖ ≤
              t ^ (-(d : ℝ) / 2) *
                (Real.exp (-a * (‖u‖ ^ (2 : ℕ) / t)) + Real.exp (-a * ‖u‖ ^ b)) := by
            have hmin_sum : ∀ X : ℝ, ‖u‖ ^ b ≤ X →
                Real.exp (-a * min X (‖u‖ ^ (2 : ℕ) / t)) ≤
                  Real.exp (-a * (‖u‖ ^ (2 : ℕ) / t)) + Real.exp (-a * ‖u‖ ^ b) := by
              intro X hX
              rcases le_total X (‖u‖ ^ (2 : ℕ) / t) with hle | hle
              · rw [min_eq_left hle]
                have h2 : Real.exp (-a * X) ≤ Real.exp (-a * ‖u‖ ^ b) :=
                  Real.exp_le_exp.mpr (by nlinarith)
                linarith [Real.exp_pos (-a * (‖u‖ ^ (2 : ℕ) / t))]
              · rw [min_eq_right hle]
                linarith [Real.exp_pos (-a * ‖u‖ ^ b)]
            by_cases hβ1 : β ≤ 1
            · rw [stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 ht.1 zero_lt_one hu0]
              refine mul_le_mul_of_nonneg_left (hmin_sum _ ?_) (Real.rpow_nonneg ht.1.le _)
              simp [b, hβ1]
            · have hb1 : b = 1 := by simp [b, hβ1]
              have hlog_ge1 : 1 ≤ 1 + truncatedPosLog (1 * ‖u‖ / t) :=
                le_add_of_nonneg_right (truncatedPosLog_nonneg _)
              by_cases htop : β ≠ ⊤
              · rw [stableLikeLargeTimeProfile_of_Ioo_one_top (not_le.mp hβ1) htop
                  ht.1 zero_lt_one hu0]
                refine mul_le_mul_of_nonneg_left (hmin_sum _ ?_) (Real.rpow_nonneg ht.1.le _)
                rw [hb1, Real.rpow_one]
                have hβr : 1 < β.toReal :=
                  ENNReal.toReal_one ▸ ENNReal.toReal_strict_mono htop (not_le.mp hβ1)
                exact le_mul_of_one_le_right hu0.le
                  (Real.one_le_rpow hlog_ge1 (div_nonneg (by linarith) (by linarith)))
              · push Not at htop; subst htop
                rw [stableLikeLargeTimeProfile_of_top ht.1 zero_lt_one hu0]
                refine mul_le_mul_of_nonneg_left (hmin_sum _ ?_) (Real.rpow_nonneg ht.1.le _)
                rw [hb1, Real.rpow_one]
                exact le_mul_of_one_le_right hu0.le hlog_ge1
          have he1 : Real.exp (-a * (‖u‖ ^ (2 : ℕ) / t)) ≤
              ((m.factorial : ℝ) / a ^ m) * t ^ m * ‖u‖ ^ (-(2 * (m : ℝ))) := by
            have h0 := exp_neg_mul_le_factorial_mul_rpow ha (div_pos (pow_pos hu0 2) ht.1) m
            refine h0.trans_eq ?_
            rw [Real.div_rpow (sq_nonneg _) ht.1.le, Real.rpow_neg ht.1.le, div_inv_eq_mul,
              Real.rpow_natCast, ← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul hu0.le,
              show ((2 : ℕ) : ℝ) * -(m : ℝ) = -(2 * (m : ℝ)) by push_cast; ring]
            ring
          have he2 : Real.exp (-a * ‖u‖ ^ b) ≤
              ((n.factorial : ℝ) / a ^ n) * ‖u‖ ^ (-((n : ℝ) * b)) := by
            have h0 := exp_neg_mul_le_factorial_mul_rpow ha (Real.rpow_pos_of_pos hu0 b) n
            refine h0.trans_eq ?_
            rw [← Real.rpow_mul hu0.le, show b * -(n : ℝ) = -((n : ℝ) * b) by ring]
          have ht_le1 : t ^ (-(d : ℝ) / 2) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos ht1.le
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))
          have hstep : p t x (x + u) ≤ c_ar * (t ^ (-(d : ℝ) / 2) *
              (Real.exp (-a * (‖u‖ ^ (2 : ℕ) / t)) + Real.exp (-a * ‖u‖ ^ b))) :=
            h1.trans (mul_le_mul_of_nonneg_left hprof_le (zero_le_one.trans hc_ar))
          have hterm1 : c_ar * t ^ (-(d : ℝ) / 2) * Real.exp (-a * (‖u‖ ^ (2 : ℕ) / t)) ≤
              A₁ * ‖u‖ ^ (-(2 * (m : ℝ))) := by
            calc c_ar * t ^ (-(d : ℝ) / 2) * Real.exp (-a * (‖u‖ ^ (2 : ℕ) / t))
                ≤ c_ar * t ^ (-(d : ℝ) / 2) *
                    (((m.factorial : ℝ) / a ^ m) * t ^ m * ‖u‖ ^ (-(2 * (m : ℝ)))) :=
                  mul_le_mul_of_nonneg_left he1 (by positivity)
              _ = A₁ * ‖u‖ ^ (-(2 * (m : ℝ))) := by dsimp only [A₁]; ring
          have hterm2 : c_ar * t ^ (-(d : ℝ) / 2) * Real.exp (-a * ‖u‖ ^ b) ≤
              A₂ * ‖u‖ ^ (-((n : ℝ) * b)) := by
            calc c_ar * t ^ (-(d : ℝ) / 2) * Real.exp (-a * ‖u‖ ^ b)
                ≤ c_ar * 1 * (((n.factorial : ℝ) / a ^ n) * ‖u‖ ^ (-((n : ℝ) * b))) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ht_le1 (by positivity)) he2
                    (Real.exp_nonneg _) (by positivity)
              _ = A₂ * ‖u‖ ^ (-((n : ℝ) * b)) := by dsimp only [A₂]; ring
          linarith
        obtain ⟨hint1, hval1⟩ := integral_norm_rpow_compl_closedBall hd1
          (s := 2 * (m : ℝ)) (by dsimp only [m]; push_cast; linarith) hR
        obtain ⟨hint2, hval2⟩ := integral_norm_rpow_compl_closedBall hd1
          (s := (n : ℝ) * b) (by linarith) hR
        have hdom_int : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
            A₁ * ‖u‖ ^ (-(2 * (m : ℝ))) + A₂ * ‖u‖ ^ (-((n : ℝ) * b)))
            (Metric.closedBall 0 R)ᶜ volume :=
          (hint1.const_mul A₁).add (hint2.const_mul A₂)
        have hp_int : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ p t x (x + u))
            (Metric.closedBall 0 R)ᶜ volume := by
          have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ p t x (x + u)) :=
            ((hhp.measurable.comp (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).comp (measurable_const.add measurable_id))
          refine hdom_int.mono' hmeas.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet.compl] with u hu
          rw [Real.norm_of_nonneg (hhp.nonneg ht.1 x (x + u))]
          exact hpt u hu
        have hmono := setIntegral_mono_on hp_int hdom_int
          Metric.isClosed_closedBall.measurableSet.compl hpt
        rw [integral_add (hint1.const_mul A₁) (hint2.const_mul A₂),
          integral_const_mul, integral_const_mul, hval1, hval2] at hmono
        have hpart1 : A₁ * ((d : ℝ) * ω * (R ^ ((d : ℝ) - 2 * (m : ℝ)) /
            (2 * (m : ℝ) - (d : ℝ)))) ≤ δ / 2 := by
          have hm_eq : 2 * (m : ℝ) - (d : ℝ) = (d : ℝ) + 2 := by dsimp only [m]; push_cast; ring
          have hm_exp : (d : ℝ) - 2 * (m : ℝ) = -(2 * ((d : ℝ) / 2 + 1)) := by
            dsimp only [m]; push_cast; ring
          have ht_comb : t ^ (-(d : ℝ) / 2) * t ^ m * R ^ ((d : ℝ) - 2 * (m : ℝ)) =
              (t / R ^ 2) ^ ((d : ℝ) / 2 + 1) := by
            rw [← Real.rpow_natCast t m, ← Real.rpow_add ht.1,
              show -(d : ℝ) / 2 + (m : ℝ) = (d : ℝ) / 2 + 1 by dsimp only [m]; push_cast; ring,
              hm_exp, Real.div_rpow ht.1.le (sq_nonneg R),
              show -(2 * ((d : ℝ) / 2 + 1)) = (2 : ℝ) * -((d : ℝ) / 2 + 1) by ring,
              Real.rpow_mul hR.le, Real.rpow_two, Real.rpow_neg (sq_nonneg R), ← div_eq_mul_inv]
          have hκ_p1 : (t / R ^ 2) ^ ((d : ℝ) / 2 + 1) ≤ δ / (2 * C_g1) := by
            have h1 : t / R ^ 2 ≤ κ₀ := (div_le_iff₀ (sq_pos_of_pos hR)).mpr ht.2
            have h2 : κ₀ ≤ (δ / (2 * C_g1)) ^ (1 / ((d : ℝ) / 2 + 1)) :=
              hκ_le_lg.trans ((min_le_right _ _).trans (min_le_left _ _))
            have hp := Real.rpow_le_rpow (by positivity) (h1.trans h2)
              (by positivity : (0 : ℝ) ≤ (d : ℝ) / 2 + 1)
            rwa [← Real.rpow_mul (by positivity),
              one_div_mul_cancel (by positivity : ((d : ℝ) / 2 + 1) ≠ 0),
              Real.rpow_one] at hp
          calc A₁ * ((d : ℝ) * ω * (R ^ ((d : ℝ) - 2 * (m : ℝ)) / (2 * (m : ℝ) - (d : ℝ))))
              = C_g1 * (t ^ (-(d : ℝ) / 2) * t ^ m * R ^ ((d : ℝ) - 2 * (m : ℝ))) := by
                rw [hm_eq]; dsimp only [A₁, C_g1]; ring
            _ = C_g1 * (t / R ^ 2) ^ ((d : ℝ) / 2 + 1) := by rw [ht_comb]
            _ ≤ C_g1 * (δ / (2 * C_g1)) := mul_le_mul_of_nonneg_left hκ_p1 hCg1.le
            _ = δ / 2 := by field_simp [hCg1.ne']
        have hpart2 : A₂ * ((d : ℝ) * ω * (R ^ ((d : ℝ) - (n : ℝ) * b) /
            ((n : ℝ) * b - (d : ℝ)))) ≤ δ / 2 := by
          have hR_inv : R ^ ((d : ℝ) - (n : ℝ) * b) ≤ κ₀ ^ (1 / 2 : ℝ) := by
            have hR_le : R ^ ((d : ℝ) - (n : ℝ) * b) ≤ R ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hR1.le (by linarith)
            have hR_ge : κ₀ ^ (-(1 / 2 : ℝ)) ≤ R := by
              have h1 : 1 ≤ κ₀ * R ^ 2 := ht1.le.trans ht.2
              have h2 : κ₀⁻¹ ≤ R ^ 2 := by
                rw [inv_le_iff_one_le_mul₀' hκ₀]; linarith
              have hp := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
              rwa [← Real.rpow_neg_one κ₀, ← Real.rpow_mul hκ₀.le,
                ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
                show (-1 : ℝ) * (1 / 2) = -(1 / 2 : ℝ) by ring,
                show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hp
            have hinv : R ^ (-1 : ℝ) ≤ κ₀ ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_neg_one]
              have h1 := inv_anti₀ (Real.rpow_pos_of_pos hκ₀ _) hR_ge
              rwa [← Real.rpow_neg hκ₀.le, neg_neg] at h1
            exact hR_le.trans hinv
          have hκ_p2 : κ₀ ^ (1 / 2 : ℝ) ≤ δ / (2 * C_g2) := by
            have h1 : κ₀ ≤ (δ / (2 * C_g2)) ^ 2 :=
              hκ_le_lg.trans ((min_le_right _ _).trans (min_le_right _ _))
            have hp := Real.rpow_le_rpow hκ₀.le h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
            rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at hp
          calc A₂ * ((d : ℝ) * ω * (R ^ ((d : ℝ) - (n : ℝ) * b) / ((n : ℝ) * b - (d : ℝ))))
              = C_g2 * R ^ ((d : ℝ) - (n : ℝ) * b) := by dsimp only [A₂, C_g2]; ring
            _ ≤ C_g2 * (δ / (2 * C_g2)) :=
                mul_le_mul_of_nonneg_left (hR_inv.trans hκ_p2) hCg2.le
            _ = δ / 2 := by field_simp [hCg2.ne']
        linarith

end TailMassDecay

end ProbabilityTheory
