module

public import PaperLib.Probability.JumpDirichletHeatKernel.JumpHunt
public import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.NearDiagonalLower

import PaperLib.Probability.JumpDirichletHeatKernel.DomainGeometry
import PaperLib.Probability.JumpDirichletHeatKernel.Aronson.OffDiagonalLower

/-!
# Whole-Space Aronson Lower Bounds for Pure-Stable, Subexponential, and Truncated Regimes

Proves the whole-space Chen--Kumagai / Chen--Kim--Kumagai Aronson heat-kernel lower bounds in the
pure-stable ($\beta = 0$), subexponential ($0 < \beta \le 1$), and finite-range ($\beta = \infty$)
regimes, together with scale, exponential, and radial-profile helpers reused in the
superexponential regime ($1 < \beta < \infty$).

## Main declarations

* `ProbabilityTheory.aronson_lower_zero`: pure-stable regime $\beta = 0$.
* `ProbabilityTheory.aronson_lower_subexp`: subexponential regime $0 < \beta \le 1$.
* `ProbabilityTheory.aronson_lower_top`: truncated / finite-range regime $\beta = \infty$.
-/

@[expose] public section

open MeasureTheory Set PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section SubexpAndTopLower

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
variable {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
  EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

/-! ### 1. Scale, Exponential, and Radial-Profile Helpers -/

/-- The inverse global scale satisfies $\Phi_{\beta, \alpha}^{-1}(s) \le s^{1/\alpha}$. -/
lemma stableLikeScaleInv_le_rpow_inv (β : ℝ≥0∞) {α s : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hs : 0 < s) :
    aronsonScaleInv β α s ≤ s ^ α⁻¹ := by
  set r := aronsonScaleInv β α s
  have hr : 0 < r := aronsonScaleInv_pos β α hs
  have hPhi : stableLikeScale β α r = s := aronsonScale_scaleInv β hα0 hs
  have hra : r ^ α ≤ s := by
    rw [← hPhi]
    by_cases hr1 : r ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩]
    · rw [stableLikeScale_of_one_lt β α (not_le.mp hr1)]
      by_cases hβ : β = 0
      · rw [hβ, stableLikeAsymptoticScale_zero_of_pos α hr]
      · rw [stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hr]
        exact Real.rpow_le_rpow_of_exponent_le (not_le.mp hr1).le hα2.le
  calc r = (r ^ α) ^ α⁻¹ := by rw [← Real.rpow_mul hr.le, mul_inv_cancel₀ hα0.ne', Real.rpow_one]
    _ ≤ s ^ α⁻¹ := Real.rpow_le_rpow (Real.rpow_nonneg hr.le α) hra (inv_nonneg.mpr hα0.le)

/-- For $\beta \ne 0$, the inverse global scale satisfies
$\Phi_{\beta, \alpha}^{-1}(s) \le \sqrt{s}$. -/
lemma stableLikeScaleInv_le_sqrt {β : ℝ≥0∞} (hβ : β ≠ 0) {α s : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hs : 0 < s) :
    aronsonScaleInv β α s ≤ Real.sqrt s := by
  rw [Real.sqrt_eq_rpow]
  set r := aronsonScaleInv β α s
  have hr : 0 < r := aronsonScaleInv_pos β α hs
  have hPhi : stableLikeScale β α r = s := aronsonScale_scaleInv β hα0 hs
  have hr2 : r ^ (2 : ℝ) ≤ s := by
    rw [← hPhi]
    by_cases hr1 : r ≤ 1
    · rw [stableLikeScale_of_mem_Ioc β α ⟨hr, hr1⟩]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 hα2.le
    · rw [stableLikeScale_of_one_lt β α (not_le.mp hr1),
        stableLikeAsymptoticScale_of_ne_zero_of_pos hβ α hr]
  calc r = (r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hr.le, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one]
    _ ≤ s ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hr.le _) hr2 (by norm_num)

/-- Polynomial growth is dominated by any stretched exponential on $[1, \infty)$. -/
lemma rpow_le_const_mul_exp_rpow {p γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    ∃ K > 0, ∀ r : ℝ, 1 ≤ r → r ^ p ≤ K * Real.exp (γ * r ^ b) := by
  let m : ℕ := Nat.ceil (p / b) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hpb : p ≤ (m : ℝ) * b := by
    have h1 : p / b ≤ (Nat.ceil (p / b) : ℝ) := Nat.le_ceil (p / b)
    have h2 : (Nat.ceil (p / b) : ℝ) ≤ (m : ℝ) := by
      simp only [m, Nat.cast_add, Nat.cast_one]; linarith
    exact (div_le_iff₀ hb).mp (h1.trans h2)
  refine ⟨((m : ℝ) / γ) ^ m, pow_pos (div_pos hm_pos hγ) m, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hrb_nn : 0 ≤ r ^ b := Real.rpow_nonneg hr_pos.le b
  have hexp_step : (γ * r ^ b / (m : ℝ)) ^ m ≤ Real.exp (γ * r ^ b) := by
    have h1 : γ * r ^ b / (m : ℝ) ≤ Real.exp (γ * r ^ b / (m : ℝ)) := by
      linarith [Real.add_one_le_exp (γ * r ^ b / (m : ℝ))]
    calc (γ * r ^ b / (m : ℝ)) ^ m
        ≤ (Real.exp (γ * r ^ b / (m : ℝ))) ^ m :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg hγ.le hrb_nn) hm_pos.le) h1 m
      _ = Real.exp ((m : ℝ) * (γ * r ^ b / (m : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (γ * r ^ b) := by rw [mul_div_cancel₀ _ hm_pos.ne']
  have hprod : ((m : ℝ) / γ) ^ m * (γ * r ^ b / (m : ℝ)) ^ m = (r ^ b) ^ m := by
    rw [← mul_pow]
    congr 1
    field_simp [hγ.ne', hm_pos.ne']
  calc r ^ p
      ≤ r ^ ((m : ℝ) * b) := Real.rpow_le_rpow_of_exponent_le hr hpb
    _ = (r ^ b) ^ (m : ℝ) := by rw [mul_comm, Real.rpow_mul hr_pos.le]
    _ = (r ^ b) ^ m := Real.rpow_natCast (r ^ b) m
    _ = ((m : ℝ) / γ) ^ m * (γ * r ^ b / (m : ℝ)) ^ m := hprod.symm
    _ ≤ ((m : ℝ) / γ) ^ m * Real.exp (γ * r ^ b) :=
        mul_le_mul_of_nonneg_left hexp_step (pow_nonneg (div_nonneg hm_pos.le hγ.le) m)

/-- Stretched-exponential lower bound for the radial jump profile when $\beta \ne \infty$. -/
lemma radialProfile_lower_of_ne_top {β : ℝ≥0∞} (hβ : β ≠ ⊤) {L₁ L₂ γ₁ γ₂ : ℝ}
    {ψ : ℝ → ℝ} (hψ : IsTemperingProfile β L₁ L₂ γ₁ γ₂ ψ) (d : ℕ) (α : ℝ) {r : ℝ}
    (hr : 0 < r) :
    (max L₂ 1)⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-γ₂ * r ^ β.toReal) ≤
      stableLikeRadialProfile β d α ψ r := by
  have hM_pos : 0 < max L₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hψ_le : ψ r ≤ max L₂ 1 * Real.exp (γ₂ * r ^ β.toReal) := by
    by_cases hr1 : r ≤ 1
    · rw [hψ.eq_one_of_mem_Ioc ⟨hr, hr1⟩]
      have h1 : (1 : ℝ) ≤ max L₂ 1 := le_max_right _ _
      have h2 : (1 : ℝ) ≤ Real.exp (γ₂ * r ^ β.toReal) :=
        Real.one_le_exp (mul_nonneg hψ.γ₂_pos.le (Real.rpow_nonneg hr.le _))
      nlinarith
    · exact (hψ.bounds_of_ne_top hβ (not_le.mp hr1)).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hinv : (max L₂ 1)⁻¹ * Real.exp (-γ₂ * r ^ β.toReal) ≤ (ψ r)⁻¹ := by
    have h1 := (inv_le_inv₀ (mul_pos hM_pos (Real.exp_pos _)) (hψ.pos_of_pos hr)).mpr hψ_le
    rwa [mul_inv, ← Real.exp_neg, ← neg_mul] at h1
  rw [stableLikeRadialProfile_of_ne_top_of_pos hβ d α ψ hr]
  calc (max L₂ 1)⁻¹ * r ^ (-(d : ℝ) - α) * Real.exp (-γ₂ * r ^ β.toReal)
      = r ^ (-(d : ℝ) - α) * ((max L₂ 1)⁻¹ * Real.exp (-γ₂ * r ^ β.toReal)) := by ring
    _ ≤ r ^ (-(d : ℝ) - α) * (ψ r)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hr.le _)

/-- Pointwise bound $\log u \le \log_+(u)$ for every $u > 0$. -/
lemma log_le_truncatedPosLog {u : ℝ} (hu : 0 < u) : Real.log u ≤ truncatedPosLog u := by
  by_cases hu1 : 1 ≤ u
  · rw [truncatedPosLog_of_one_le hu1]
  · rw [truncatedPosLog_of_lt_one (not_le.mp hu1)]
    exact Real.log_nonpos hu.le (not_le.mp hu1).le

/-- Linear domination $1 + \log_+(T r / t) \le (2 + \max(\log T, 0))\,(r / t)$ for $0 < t < r$. -/
lemma one_add_truncatedPosLog_le_mul_div {T t r : ℝ}
    (hT : 0 < T) (ht : 0 < t) (htr : t < r) :
    1 + truncatedPosLog (T * r / t) ≤ (2 + max (Real.log T) 0) * (r / t) := by
  have hrt_gt1 : 1 < r / t := (one_lt_div ht).mpr htr
  have hrt_pos : 0 < r / t := zero_lt_one.trans hrt_gt1
  have hlog_le : truncatedPosLog (T * r / t) ≤ max (Real.log T) 0 + r / t := by
    by_cases hu1 : 1 ≤ T * r / t
    · rw [truncatedPosLog_of_one_le hu1, mul_div_assoc, Real.log_mul hT.ne' hrt_pos.ne']
      have h1 : Real.log T ≤ max (Real.log T) 0 := le_max_left _ _
      have h2 : Real.log (r / t) ≤ r / t := by linarith [Real.log_le_sub_one_of_pos hrt_pos]
      linarith
    · rw [truncatedPosLog_of_lt_one (not_le.mp hu1)]
      exact add_nonneg (le_max_right _ _) hrt_pos.le
  have hcoeff_nn : 0 ≤ 1 + max (Real.log T) 0 := by linarith [le_max_right (Real.log T) 0]
  have hmul : 1 + max (Real.log T) 0 ≤ (1 + max (Real.log T) 0) * (r / t) :=
    le_mul_of_one_le_right hcoeff_nn hrt_gt1.le
  linarith

/-- Monotone normalization $T^{d/2} t^{-d/2} \le 1$ for $0 < T \le t$. -/
lemma rpow_neg_half_le_of_le (d : ℕ) {T t : ℝ} (hT : 0 < T) (htT : T ≤ t) :
    T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) ≤ 1 := by
  have hle : t ^ (-(d : ℝ) / 2) ≤ T ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hT htT (by linarith [Nat.cast_nonneg (α := ℝ) d])
  calc T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)
      ≤ T ^ ((d : ℝ) / 2) * T ^ (-(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hT.le _)
    _ = T ^ ((d : ℝ) / 2 + -(d : ℝ) / 2) := (Real.rpow_add hT _ _).symm
    _ = 1 := by rw [show (d : ℝ) / 2 + -(d : ℝ) / 2 = 0 by ring, Real.rpow_zero]

/-- Strict positivity of the Lebesgue volume of any Euclidean ball of positive radius. -/
lemma volume_real_ball_pos (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ) := by
  rw [volume_real_ball_eq d 0 hδ]
  exact mul_pos (pow_pos hδ d) (volume_real_unitBall_pos d)

/-! ### 2. Pure-Stable ($\beta = 0$) and Subexponential ($0 < \beta \le 1$) Regimes -/

/-- Whole-space Aronson heat-kernel lower bound in the pure-stable regime $\beta = 0$. -/
theorem aronson_lower_zero (hsys : IsJumpHuntHeatKernel 0 α ψ κ p pD) :
    ∃ γ_lo ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeSmallTimeProfile 0 d α C₁ γ_lo T t ‖x - y‖ ≤ p t x y) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeLargeTimeProfile 0 d α C₁ T t ‖x - y‖ ≤ p t x y) := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A : ℝ := 4 * κ_J ^ (-α⁻¹)
  have hA : 0 < A := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd, hc_nd, hnd⟩ := exists_nearDiagonal_lower_zero hsys hA
  have hM_pos : 0 < max L₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c_j : ℝ := c_J * (max L₂ 1)⁻¹ * Real.exp (-γ₂)
  have hc_j : 0 < c_j := by positivity
  let c_0 : ℝ := min c_nd c_j
  have hc_0 : 0 < c_0 := lt_min hc_nd hc_j
  let c : ℝ := max 1 c_0⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_inv : c⁻¹ ≤ c_0 := inv_le_of_inv_le₀ hc_0 (le_max_right _ _)
  have hcore : ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      (‖x - y‖ ≤ 0 → c_0 * t ^ (-(d : ℝ) / α) ≤ p t x y) ∧
      (0 < ‖x - y‖ →
        c_0 * min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) ≤ p t x y) := by
    intro t ht x y
    refine ⟨fun hr0 ↦ ?_, fun hr0 ↦ ?_⟩
    · have hle : ‖x - y‖ ≤ A * t ^ α⁻¹ :=
        hr0.trans (mul_nonneg hA.le (Real.rpow_nonneg ht.le _))
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht.le _)).trans
        (hnd ht x y hle)
    · by_cases hnear : ‖x - y‖ ≤ A * t ^ α⁻¹
      · exact (mul_le_mul (min_le_left _ _) (min_le_left _ _)
          (le_min (Real.rpow_nonneg ht.le _) (mul_nonneg ht.le (Real.rpow_nonneg hr0.le _)))
          hc_nd.le).trans (hnd ht x y hnear)
      · push Not at hnear
        have hsep : 4 * aronsonScaleInv 0 α (t / κ_J) ≤ ‖x - y‖ := by
          have h1 := stableLikeScaleInv_le_rpow_inv 0 hα0 hα2 (div_pos ht hκ_J)
          have h2 : (t / κ_J) ^ α⁻¹ = κ_J ^ (-α⁻¹) * t ^ α⁻¹ := by
            rw [Real.div_rpow ht.le hκ_J.le, div_eq_mul_inv, ← Real.rpow_neg hκ_J.le, mul_comm]
          linarith [show 4 * (t / κ_J) ^ α⁻¹ = A * t ^ α⁻¹ by dsimp only [A]; rw [h2]; ring]
        have hrad := radialProfile_lower_of_ne_top ENNReal.zero_ne_top hψ d α hr0
        simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hrad
        have hstep : c_j * (t * ‖x - y‖ ^ (-(d : ℝ) - α)) ≤ p t x y := by
          calc c_j * (t * ‖x - y‖ ^ (-(d : ℝ) - α))
              = c_J * t * ((max L₂ 1)⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ₂)) := by
                dsimp only [c_j]; ring
            _ ≤ c_J * t * stableLikeRadialProfile 0 d α ψ ‖x - y‖ :=
                mul_le_mul_of_nonneg_left hrad (mul_nonneg hc_J.le ht.le)
            _ ≤ p t x y := hsing ht x y hsep
        exact (mul_le_mul (min_le_right _ _) (min_le_right _ _)
          (le_min (Real.rpow_nonneg ht.le _) (mul_nonneg ht.le (Real.rpow_nonneg hr0.le _)))
          hc_j.le).trans hstep
  refine ⟨1, le_rfl, fun T hT ↦ ⟨1, le_rfl, c, hc1, ?_, ?_⟩⟩
  · intro t ht x y
    have hnn := stableLikeSmallTimeProfile_nonneg 0 d α 1 1 T t ‖x - y‖
    refine (mul_le_mul_of_nonneg_right hc_inv hnn).trans ?_
    by_cases hr0 : ‖x - y‖ = 0
    · rw [hr0, stableLikeSmallTimeProfile_zero_right ht.1 hT]
      exact (hcore ht.1 x y).1 hr0.le
    · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      rw [stableLikeSmallTimeProfile_of_le_one zero_le_one ht.1 hT hr_pos]
      have hexp1 : Real.exp (-1 * ‖x - y‖ ^ (0 : ℝ≥0∞).toReal) ≤ 1 := by
        simp only [ENNReal.toReal_zero, Real.rpow_zero, mul_one, Real.exp_le_one_iff]
        norm_num
      have hmin : min (t ^ (-(d : ℝ) / α))
            (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-1 * ‖x - y‖ ^ (0 : ℝ≥0∞).toReal)) ≤
          min (t ^ (-(d : ℝ) / α)) (t * ‖x - y‖ ^ (-(d : ℝ) - α)) :=
        min_le_min_left _ (mul_le_of_le_one_right
          (mul_nonneg ht.1.le (Real.rpow_nonneg hr_pos.le _)) hexp1)
      exact (mul_le_mul_of_nonneg_left hmin hc_0.le).trans ((hcore ht.1 x y).2 hr_pos)
  · intro t ht x y
    have ht0 : 0 < t := hT.trans_le ht
    have hnn := stableLikeLargeTimeProfile_nonneg 0 d α 1 T t ‖x - y‖
    refine (mul_le_mul_of_nonneg_right hc_inv hnn).trans ?_
    by_cases hr0 : ‖x - y‖ = 0
    · rw [stableLikeLargeTimeProfile_zero_of_nonpos ht0 hT hr0.le]
      exact (hcore ht0 x y).1 hr0.le
    · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      rw [stableLikeLargeTimeProfile_zero_of_pos ht0 hT hr_pos]
      exact (hcore ht0 x y).2 hr_pos

/-- Whole-space Aronson heat-kernel lower bound in the subexponential regime $0 < \beta \le 1$. -/
theorem aronson_lower_subexp (hsys : IsJumpHuntHeatKernel β α ψ κ p pD)
    (hβ0 : β ≠ 0) (hβ1 : β ≤ 1) :
    ∃ γ_lo ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeSmallTimeProfile β d α C₁ γ_lo T t ‖x - y‖ ≤ p t x y) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeLargeTimeProfile β d α C₁ T t ‖x - y‖ ≤ p t x y) := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  have hβtop : β ≠ ⊤ := (lt_of_le_of_lt hβ1 ENNReal.one_lt_top).ne
  have hb_pos : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβtop
  have hb_le1 : β.toReal ≤ 1 := ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hβ1
  obtain ⟨L₁, L₂, γ₁, γ₂, hψ⟩ := hsys.admissible.hasTemperingProfile
  have hM_pos : 0 < max L₂ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let γ_lo : ℝ := max γ₂ 1
  refine ⟨γ_lo, le_max_right _ _, fun T hT ↦ ?_⟩
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A_sm : ℝ := 4 * κ_J ^ (-α⁻¹)
  have hA_sm : 0 < A_sm := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd_sm, hc_nd_sm, hnd_sm⟩ :=
    exists_nearDiagonal_lower_smallTime hsys (A := A_sm) (T := T) hA_sm
  let A_lg : ℝ := 4 * κ_J ^ (-(2⁻¹ : ℝ))
  have hA_lg : 0 < A_lg := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd_lg, hc_nd_lg, hnd_lg⟩ :=
    exists_nearDiagonal_lower_largeTime hsys hβ0 (A := A_lg) (T := T) hA_lg hT
  obtain ⟨c_G, hc_G, C_G, hCG, hgauss⟩ := gaussian_chaining_lower hsys hβ0 hT
  obtain ⟨K_pow, hK_pow, hpow⟩ := rpow_le_const_mul_exp_rpow
    (p := (d : ℝ) + α) (γ := 1) (b := β.toReal) zero_lt_one hb_pos
  let C₁ : ℝ := max C_G (γ₂ + 1)
  have hC₁ : 1 ≤ C₁ := hCG.trans (le_max_left _ _)
  let c_j : ℝ := c_J * (max L₂ 1)⁻¹
  have hc_j : 0 < c_j := mul_pos hc_J (inv_pos.mpr hM_pos)
  let c_sm_r : ℝ := c_J * T * T ^ ((d : ℝ) / 2)
  have hc_sm_r : 0 < c_sm_r := by positivity
  let c_bg_r : ℝ := c_j * T * T ^ ((d : ℝ) / 2) * K_pow⁻¹
  have hc_bg_r : 0 < c_bg_r := by positivity
  let c_0 : ℝ := min (min c_nd_sm c_j) (min (min c_nd_lg c_G) (min c_sm_r c_bg_r))
  have hc_0 : 0 < c_0 := lt_min (lt_min hc_nd_sm hc_j) (lt_min (lt_min hc_nd_lg hc_G)
    (lt_min hc_sm_r hc_bg_r))
  let c : ℝ := max 1 c_0⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_inv : c⁻¹ ≤ c_0 := inv_le_of_inv_le₀ hc_0 (le_max_right _ _)
  refine ⟨C₁, hC₁, c, hc1, ?_, ?_⟩
  · intro t ht x y
    have hnn := stableLikeSmallTimeProfile_nonneg β d α C₁ γ_lo T t ‖x - y‖
    refine (mul_le_mul_of_nonneg_right hc_inv hnn).trans ?_
    by_cases hr0 : ‖x - y‖ = 0
    · rw [hr0, stableLikeSmallTimeProfile_zero_right ht.1 hT]
      have hle : ‖x - y‖ ≤ A_sm * t ^ α⁻¹ := by
        rw [hr0]; exact mul_nonneg hA_sm.le (Real.rpow_nonneg ht.1.le _)
      exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
        (Real.rpow_nonneg ht.1.le _)).trans (hnd_sm ht x y hle)
    · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      rw [stableLikeSmallTimeProfile_of_le_one hβ1 ht.1 hT hr_pos]
      by_cases hnear : ‖x - y‖ ≤ A_sm * t ^ α⁻¹
      · have hmin_nn : 0 ≤ min (t ^ (-(d : ℝ) / α))
            (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ_lo * ‖x - y‖ ^ β.toReal)) :=
          le_min (Real.rpow_nonneg ht.1.le _)
            (mul_nonneg (mul_nonneg ht.1.le (Real.rpow_nonneg hr_pos.le _)) (Real.exp_nonneg _))
        exact (mul_le_mul ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left _ _)
          hmin_nn hc_nd_sm.le).trans (hnd_sm ht x y hnear)
      · push Not at hnear
        have hsep : 4 * aronsonScaleInv β α (t / κ_J) ≤ ‖x - y‖ := by
          have h1 := stableLikeScaleInv_le_rpow_inv β hα0 hα2 (div_pos ht.1 hκ_J)
          have h2 : (t / κ_J) ^ α⁻¹ = κ_J ^ (-α⁻¹) * t ^ α⁻¹ := by
            rw [Real.div_rpow ht.1.le hκ_J.le, div_eq_mul_inv, ← Real.rpow_neg hκ_J.le, mul_comm]
          linarith [show 4 * (t / κ_J) ^ α⁻¹ = A_sm * t ^ α⁻¹ by dsimp only [A_sm]; rw [h2]; ring]
        have hrad := radialProfile_lower_of_ne_top hβtop hψ d α hr_pos
        have hexp_le : Real.exp (-γ_lo * ‖x - y‖ ^ β.toReal) ≤
            Real.exp (-γ₂ * ‖x - y‖ ^ β.toReal) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (neg_le_neg (le_max_left γ₂ 1)) (Real.rpow_nonneg hr_pos.le _))
        have hstep : c_j * (t * ‖x - y‖ ^ (-(d : ℝ) - α) *
            Real.exp (-γ_lo * ‖x - y‖ ^ β.toReal)) ≤ p t x y := by
          calc c_j * (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ_lo * ‖x - y‖ ^ β.toReal))
              ≤ c_j * (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ₂ * ‖x - y‖ ^ β.toReal)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le
                  (mul_nonneg ht.1.le (Real.rpow_nonneg hr_pos.le _))) hc_j.le
            _ = c_J * t * ((max L₂ 1)⁻¹ * ‖x - y‖ ^ (-(d : ℝ) - α) *
                Real.exp (-γ₂ * ‖x - y‖ ^ β.toReal)) := by dsimp only [c_j]; ring
            _ ≤ c_J * t * stableLikeRadialProfile β d α ψ ‖x - y‖ :=
                mul_le_mul_of_nonneg_left hrad (mul_nonneg hc_J.le ht.1.le)
            _ ≤ p t x y := hsing ht.1 x y hsep
        have hmin_nn : 0 ≤ min (t ^ (-(d : ℝ) / α))
            (t * ‖x - y‖ ^ (-(d : ℝ) - α) * Real.exp (-γ_lo * ‖x - y‖ ^ β.toReal)) :=
          le_min (Real.rpow_nonneg ht.1.le _)
            (mul_nonneg (mul_nonneg ht.1.le (Real.rpow_nonneg hr_pos.le _)) (Real.exp_nonneg _))
        exact (mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _)
          hmin_nn hc_j.le).trans hstep
  · intro t ht x y
    have ht0 : 0 < t := hT.trans_le ht
    have hnn := stableLikeLargeTimeProfile_nonneg β d α C₁ T t ‖x - y‖
    refine (mul_le_mul_of_nonneg_right hc_inv hnn).trans ?_
    by_cases hr0 : ‖x - y‖ = 0
    · rw [stableLikeLargeTimeProfile_ne_zero_of_nonpos hβ0 ht0 hT hr0.le]
      have hle : ‖x - y‖ ≤ A_lg * Real.sqrt t := by rw [hr0]; positivity
      exact (mul_le_mul_of_nonneg_right
        (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
        (Real.rpow_nonneg ht0.le _)).trans (hnd_lg ht x y hle)
    · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      rw [stableLikeLargeTimeProfile_of_Ioc_zero_one hβ0 hβ1 ht0 hT hr_pos]
      set r := ‖x - y‖
      have hmin_nn : 0 ≤ min (r ^ β.toReal) (r ^ (2 : ℕ) / t) :=
        le_min (Real.rpow_nonneg hr_pos.le _) (div_nonneg (pow_nonneg hr_pos.le 2) ht0.le)
      have hexp_le1 : Real.exp (-C₁ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hmin_nn)
      by_cases hnear : r ≤ A_lg * Real.sqrt t
      · have hc_le : c_0 ≤ c_nd_lg :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        calc c_0 * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-C₁ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)))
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
        by_cases hr1 : r < 1
        · have hc_le : c_0 ≤ c_sm_r :=
            ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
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
          calc c_0 * (t ^ (-(d : ℝ) / 2) *
                Real.exp (-C₁ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)))
              ≤ c_sm_r * t ^ (-(d : ℝ) / 2) :=
                mul_le_mul hc_le (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp_le1)
                  (by positivity) hc_sm_r.le
            _ = c_J * (T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by dsimp only [c_sm_r]; ring
            _ ≤ c_J * t * 1 := by linarith [mul_le_mul_of_nonneg_left ht_lb hc_J.le]
            _ ≤ c_J * t * stableLikeRadialProfile β d α ψ r :=
                mul_le_mul_of_nonneg_left hrad1 (mul_nonneg hc_J.le ht0.le)
            _ ≤ p t x y := hsing ht0 x y hsep
        · push Not at hr1
          by_cases hgauss_branch : r ^ (2 : ℕ) / t ≤ r ^ β.toReal
          · have hrb_le_r : r ^ β.toReal ≤ r := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hr1 hb_le1
            have hrt : r ≤ t := by
              have h1 : r ^ (2 : ℕ) ≤ r * t :=
                (div_le_iff₀ ht0).mp (hgauss_branch.trans hrb_le_r)
              nlinarith
            have hmin_eq : min (r ^ β.toReal) (r ^ (2 : ℕ) / t) = r ^ (2 : ℕ) / t :=
              min_eq_right hgauss_branch
            have hc_le : c_0 ≤ c_G :=
              ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
            have hexp_le : Real.exp (-C₁ * (r ^ (2 : ℕ) / t)) ≤
                Real.exp (-C_G * (r ^ (2 : ℕ) / t)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
                (neg_le_neg (le_max_left _ _)) (div_nonneg (pow_nonneg hr_pos.le 2) ht0.le))
            calc c_0 * (t ^ (-(d : ℝ) / 2) *
                  Real.exp (-C₁ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)))
                = c_0 * t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * (r ^ (2 : ℕ) / t)) := by
                  rw [hmin_eq]; ring
              _ ≤ c_G * t ^ (-(d : ℝ) / 2) * Real.exp (-C_G * (r ^ (2 : ℕ) / t)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg ht0.le _))
                    hexp_le (Real.exp_nonneg _) (mul_nonneg hc_G.le (Real.rpow_nonneg ht0.le _))
              _ ≤ p t x y := hgauss ht x y hrt
          · push Not at hgauss_branch
            have hmin_eq : min (r ^ β.toReal) (r ^ (2 : ℕ) / t) = r ^ β.toReal :=
              min_eq_left hgauss_branch.le
            have hc_le : c_0 ≤ c_bg_r :=
              ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
            have hrpow_lb : K_pow⁻¹ * Real.exp (-r ^ β.toReal) ≤ r ^ (-(d : ℝ) - α) := by
              have h1 := hpow r hr1
              rw [one_mul] at h1
              have h2 := (inv_le_inv₀ (mul_pos hK_pow (Real.exp_pos _))
                (Real.rpow_pos_of_pos hr_pos _)).mpr h1
              rw [mul_inv, ← Real.exp_neg, ← Real.rpow_neg hr_pos.le] at h2
              rwa [show -((d : ℝ) + α) = -(d : ℝ) - α by ring] at h2
            have hrad := radialProfile_lower_of_ne_top hβtop hψ d α hr_pos
            have ht_lb : T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) ≤ t := by
              calc T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)
                  = T * (T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by ring
                _ ≤ T * 1 := mul_le_mul_of_nonneg_left (rpow_neg_half_le_of_le d hT ht) hT.le
                _ ≤ t := by linarith
            have hexp_le : Real.exp (-C₁ * r ^ β.toReal) ≤
                Real.exp (-(γ₂ + 1) * r ^ β.toReal) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
                (neg_le_neg (le_max_right _ _)) (Real.rpow_nonneg hr_pos.le _))
            have hexp_split : Real.exp (-(γ₂ + 1) * r ^ β.toReal) =
                Real.exp (-r ^ β.toReal) * Real.exp (-γ₂ * r ^ β.toReal) := by
              rw [← Real.exp_add]; congr 1; ring
            calc c_0 * (t ^ (-(d : ℝ) / 2) *
                  Real.exp (-C₁ * min (r ^ β.toReal) (r ^ (2 : ℕ) / t)))
                ≤ c_bg_r * (t ^ (-(d : ℝ) / 2) * Real.exp (-(γ₂ + 1) * r ^ β.toReal)) := by
                  rw [hmin_eq]
                  exact mul_le_mul hc_le (mul_le_mul_of_nonneg_left hexp_le
                    (Real.rpow_nonneg ht0.le _)) (by positivity) hc_bg_r.le
              _ = c_J * (T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
                  ((max L₂ 1)⁻¹ * (K_pow⁻¹ * Real.exp (-r ^ β.toReal)) *
                    Real.exp (-γ₂ * r ^ β.toReal)) := by
                  rw [hexp_split]; dsimp only [c_bg_r, c_j]; ring
              _ ≤ c_J * t * ((max L₂ 1)⁻¹ * r ^ (-(d : ℝ) - α) *
                  Real.exp (-γ₂ * r ^ β.toReal)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left ht_lb hc_J.le)
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_lb
                      (inv_nonneg.mpr hM_pos.le)) (Real.exp_nonneg _))
                    (by positivity) (mul_nonneg hc_J.le ht0.le)
              _ ≤ c_J * t * stableLikeRadialProfile β d α ψ r :=
                  mul_le_mul_of_nonneg_left hrad (mul_nonneg hc_J.le ht0.le)
              _ ≤ p t x y := hsing ht0 x y hsep

/-! ### 3. Truncated / Finite-Range Regime ($\beta = \infty$) -/

private lemma chaining_lower_top (hsys : IsJumpHuntHeatKernel ⊤ α ψ κ p pD)
    {T_step : ℝ} (hT_step : 0 < T_step) :
    ∃ v₀ > 0, ∃ c₁ > 0, ∀ {t : ℝ}, 0 < t → ∀ x y : EuclideanSpace ℝ (Fin d),
      1 ≤ ‖x - y‖ →
      t / ((Nat.ceil (2 * ‖x - y‖) + 1 : ℕ) : ℝ) ≤ T_step →
      v₀⁻¹ * (c₁ * (t / ‖x - y‖)) ^ (Nat.ceil (2 * ‖x - y‖) + 1) ≤ p t x y := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A : ℝ := 4 * κ_J ^ (-α⁻¹)
  have hA : 0 < A := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd, hc_nd, hnd⟩ :=
    exists_nearDiagonal_lower_smallTime hsys (A := A) (T := T_step) hA
  let c₀ : ℝ := min (c_nd * T_step ^ (-(d : ℝ) / α - 1)) c_J
  have hc₀ : 0 < c₀ := lt_min (mul_pos hc_nd (Real.rpow_pos_of_pos hT_step _)) hc_J
  have hstep_base : ∀ {τ : ℝ}, τ ∈ Ioc 0 T_step → ∀ u v : EuclideanSpace ℝ (Fin d),
      ‖u - v‖ ≤ (3 / 4 : ℝ) → c₀ * τ ≤ p τ u v := by
    intro τ hτ u v huv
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
      calc c₀ * τ
          ≤ (c_nd * T_step ^ (-(d : ℝ) / α - 1)) * τ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hτ.1.le
        _ = c_nd * (T_step ^ (-(d : ℝ) / α - 1) * τ) := by ring
        _ ≤ c_nd * τ ^ (-(d : ℝ) / α) := mul_le_mul_of_nonneg_left hpow_le hc_nd.le
        _ ≤ p τ u v := hnd hτ u v hnear
    · push Not at hnear
      have huv_pos : 0 < ‖u - v‖ :=
        (mul_pos hA (Real.rpow_pos_of_pos hτ.1 _)).trans hnear
      have hsep : 4 * aronsonScaleInv ⊤ α (τ / κ_J) ≤ ‖u - v‖ := by
        have h1 := stableLikeScaleInv_le_rpow_inv ⊤ hα0 hα2 (div_pos hτ.1 hκ_J)
        have h2 : (τ / κ_J) ^ α⁻¹ = κ_J ^ (-α⁻¹) * τ ^ α⁻¹ := by
          rw [Real.div_rpow hτ.1.le hκ_J.le, div_eq_mul_inv, ← Real.rpow_neg hκ_J.le, mul_comm]
        linarith [show 4 * (τ / κ_J) ^ α⁻¹ = A * τ ^ α⁻¹ by dsimp only [A]; rw [h2]; ring]
      have hrad1 : (1 : ℝ) ≤ stableLikeRadialProfile ⊤ d α ψ ‖u - v‖ := by
        rw [stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨huv_pos, by linarith⟩]
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos huv_pos (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) d])
      calc c₀ * τ
          ≤ c_J * τ * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) hτ.1.le
        _ ≤ c_J * τ * stableLikeRadialProfile ⊤ d α ψ ‖u - v‖ :=
            mul_le_mul_of_nonneg_left hrad1 (mul_nonneg hc_J.le hτ.1.le)
        _ ≤ p τ u v := hsing hτ.1 u v hsep
  let δ : ℝ := 1 / 8
  have hδ : 0 < δ := by norm_num
  let v₀ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ)
  have hv₀ : 0 < v₀ := volume_real_ball_pos d hδ
  let c₁ : ℝ := c₀ * v₀ / 4
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨v₀, hv₀, c₁, hc₁, fun {t} ht x y hr1 htN ↦ ?_⟩
  set r := ‖x - y‖
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let N : ℕ := Nat.ceil (2 * r) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_lb : 2 * r ≤ (N : ℝ) := by
    have h1 : 2 * r ≤ (Nat.ceil (2 * r) : ℝ) := Nat.le_ceil (2 * r)
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hN_ub : (N : ℝ) ≤ 4 * r := by
    have h1 : (Nat.ceil (2 * r) : ℝ) < 2 * r + 1 := Nat.ceil_lt_add_one (by positivity)
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith
  have hτ_mem : t / (N : ℝ) ∈ Ioc 0 T_step := ⟨div_pos ht hN_pos, htN⟩
  have hchain := chapmanKolmogorov_ball_chain hsys hN1 ht hδ
    (mul_nonneg hc₀.le (div_nonneg ht.le hN_pos.le)) (x := x) (y := y)
    (fun u v huv ↦ by
      have hdiv : r / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hN_pos]; linarith
      have huv34 : ‖u - v‖ ≤ 3 / 4 := by
        dsimp only [δ] at huv; linarith
      exact hstep_base hτ_mem u v huv34)
  have hbase_le : c₁ * (t / r) ≤ c₀ * (t / (N : ℝ)) * v₀ := by
    have htN_lb : t / (4 * r) ≤ t / (N : ℝ) :=
      div_le_div_of_nonneg_left ht.le hN_pos hN_ub
    calc c₁ * (t / r)
        = c₀ * (t / (4 * r)) * v₀ := by dsimp only [c₁]; ring
      _ ≤ c₀ * (t / (N : ℝ)) * v₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htN_lb hc₀.le) hv₀.le
  have hpow_eq : v₀⁻¹ * (c₀ * (t / (N : ℝ)) * v₀) ^ N =
      (c₀ * (t / (N : ℝ))) ^ N * v₀ ^ (N - 1) := by
    rw [mul_pow, show v₀ ^ N = v₀ * v₀ ^ (N - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hN1, pow_succ']]
    field_simp [hv₀.ne']
  calc v₀⁻¹ * (c₁ * (t / r)) ^ N
      ≤ v₀⁻¹ * (c₀ * (t / (N : ℝ)) * v₀) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase_le N)
          (inv_nonneg.mpr hv₀.le)
    _ = (c₀ * (t / (N : ℝ))) ^ N * v₀ ^ (N - 1) := hpow_eq
    _ ≤ p t x y := hchain

/-- Whole-space Aronson heat-kernel lower bound in the finite-range regime $\beta = \infty$. -/
theorem aronson_lower_top (hsys : IsJumpHuntHeatKernel ⊤ α ψ κ p pD) :
    ∃ γ_lo ≥ 1, ∀ T > 0, ∃ C₁ ≥ 1, ∃ c ≥ 1,
      (∀ t ∈ Ioc 0 T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeSmallTimeProfile ⊤ d α C₁ γ_lo T t ‖x - y‖ ≤ p t x y) ∧
      (∀ t ≥ T, ∀ x y : EuclideanSpace ℝ (Fin d),
        c⁻¹ * stableLikeLargeTimeProfile ⊤ d α C₁ T t ‖x - y‖ ≤ p t x y) := by
  have hα0 : 0 < α := hsys.admissible.alpha_pos
  have hα2 : α < 2 := hsys.admissible.alpha_lt_two
  refine ⟨1, le_rfl, fun T hT ↦ ?_⟩
  obtain ⟨κ_J, hκ_J, c_J, hc_J, hsing⟩ := exists_singleJump_lower hsys
  let A_sm : ℝ := 4 * κ_J ^ (-α⁻¹)
  have hA_sm : 0 < A_sm := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd_sm, hc_nd_sm, hnd_sm⟩ :=
    exists_nearDiagonal_lower_smallTime hsys (A := A_sm) (T := T) hA_sm
  let A_lg : ℝ := 4 * κ_J ^ (-(2⁻¹ : ℝ))
  have hA_lg : 0 < A_lg := mul_pos (by norm_num) (Real.rpow_pos_of_pos hκ_J _)
  obtain ⟨c_nd_lg, hc_nd_lg, hnd_lg⟩ :=
    exists_nearDiagonal_lower_largeTime hsys ENNReal.top_ne_zero (A := A_lg) (T := T) hA_lg hT
  obtain ⟨c_G, hc_G, C_G, hCG, hgauss⟩ := gaussian_chaining_lower hsys ENNReal.top_ne_zero hT
  obtain ⟨v_sm, hv_sm, c₁_sm, hc₁_sm, hchain_sm⟩ := chaining_lower_top hsys hT
  obtain ⟨v_lg, hv_lg, c₁_lg, hc₁_lg, hchain_lg⟩ :=
    chaining_lower_top hsys (T_step := 1 / 2) (by norm_num)
  let a_sm : ℝ := min (c₁_sm * T) 1
  have ha_sm_pos : 0 < a_sm := lt_min (mul_pos hc₁_sm hT) zero_lt_one
  have ha_sm_le1 : a_sm ≤ 1 := min_le_right _ _
  have hlog_half_neg : Real.log (1 / 2 : ℝ) < 0 :=
    Real.log_neg (by norm_num) (by norm_num)
  let K_sm : ℝ := Real.log a_sm / Real.log (1 / 2 : ℝ)
  have hK_sm_nn : 0 ≤ K_sm :=
    div_nonneg_of_nonpos (Real.log_nonpos ha_sm_pos.le ha_sm_le1) hlog_half_neg.le
  let K_T : ℝ := 2 + max (Real.log T) 0
  have hKT_ge1 : 1 ≤ K_T := by linarith [le_max_right (Real.log T) 0]
  let M_lg : ℝ := 1 + max (Real.log c₁_lg⁻¹ + Real.log T⁻¹) 0
  have hMlg_ge1 : 1 ≤ M_lg := by linarith [le_max_right (Real.log c₁_lg⁻¹ + Real.log T⁻¹) 0]
  let C₁ : ℝ := max (max C_G (4 * (K_sm + 1))) (4 * M_lg * K_T)
  have hC₁ : 1 ≤ C₁ := hCG.trans ((le_max_left _ _).trans (le_max_left _ _))
  let c_sm_big : ℝ := min (v_sm⁻¹ * (a_sm / 2) ^ (5 : ℕ)) v_sm⁻¹
  have hc_sm_big : 0 < c_sm_big := lt_min (by positivity) (inv_pos.mpr hv_sm)
  let c_lg_sm : ℝ := c_J * T * T ^ ((d : ℝ) / 2)
  have hc_lg_sm : 0 < c_lg_sm := by positivity
  let c_lg_bg : ℝ := v_lg⁻¹ * T ^ ((d : ℝ) / 2)
  have hc_lg_bg : 0 < c_lg_bg := by positivity
  let c_0 : ℝ := min (min (min c_nd_sm c_J) c_sm_big) (min (min c_nd_lg c_G) (min c_lg_sm c_lg_bg))
  have hc_0 : 0 < c_0 := lt_min (lt_min (lt_min hc_nd_sm hc_J) hc_sm_big)
    (lt_min (lt_min hc_nd_lg hc_G) (lt_min hc_lg_sm hc_lg_bg))
  let c : ℝ := max 1 c_0⁻¹
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_inv : c⁻¹ ≤ c_0 := inv_le_of_inv_le₀ hc_0 (le_max_right _ _)
  refine ⟨C₁, hC₁, c, hc1, ?_, ?_⟩
  · intro t ht x y
    have hnn := stableLikeSmallTimeProfile_nonneg ⊤ d α C₁ 1 T t ‖x - y‖
    refine (mul_le_mul_of_nonneg_right hc_inv hnn).trans ?_
    by_cases hr0 : ‖x - y‖ = 0
    · rw [hr0, stableLikeSmallTimeProfile_zero_right ht.1 hT]
      have hle : ‖x - y‖ ≤ A_sm * t ^ α⁻¹ := by
        rw [hr0]; exact mul_nonneg hA_sm.le (Real.rpow_nonneg ht.1.le _)
      have hc_le : c_0 ≤ c_nd_sm :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hc_le
        (Real.rpow_nonneg ht.1.le _)).trans (hnd_sm ht x y hle)
    · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      set r := ‖x - y‖
      by_cases hr1 : r < 1
      · rw [stableLikeSmallTimeProfile_of_gt_one_of_lt_one ENNReal.one_lt_top ht.1 hT hr_pos hr1]
        have hmin_nn : 0 ≤ min (t ^ (-(d : ℝ) / α)) (t * r ^ (-(d : ℝ) - α)) :=
          le_min (Real.rpow_nonneg ht.1.le _) (mul_nonneg ht.1.le (Real.rpow_nonneg hr_pos.le _))
        by_cases hnear : r ≤ A_sm * t ^ α⁻¹
        · have hc_le : c_0 ≤ c_nd_sm :=
            ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
          exact (mul_le_mul hc_le (min_le_left _ _) hmin_nn hc_nd_sm.le).trans (hnd_sm ht x y hnear)
        · push Not at hnear
          have hsep : 4 * aronsonScaleInv ⊤ α (t / κ_J) ≤ r := by
            have h1 := stableLikeScaleInv_le_rpow_inv ⊤ hα0 hα2 (div_pos ht.1 hκ_J)
            have h2 : (t / κ_J) ^ α⁻¹ = κ_J ^ (-α⁻¹) * t ^ α⁻¹ := by
              rw [Real.div_rpow ht.1.le hκ_J.le, div_eq_mul_inv, ← Real.rpow_neg hκ_J.le, mul_comm]
            linarith [show 4 * (t / κ_J) ^ α⁻¹ = A_sm * t ^ α⁻¹ by
              dsimp only [A_sm]; rw [h2]; ring]
          have hstep : c_J * (t * r ^ (-(d : ℝ) - α)) ≤ p t x y := by
            have hrad := stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hr_pos, hr1.le⟩
            calc c_J * (t * r ^ (-(d : ℝ) - α))
                = c_J * t * stableLikeRadialProfile ⊤ d α ψ r := by rw [hrad]; ring
              _ ≤ p t x y := hsing ht.1 x y hsep
          have hc_le : c_0 ≤ c_J :=
            ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
          exact (mul_le_mul hc_le (min_le_right _ _) hmin_nn hc_J.le).trans hstep
      · push Not at hr1
        rw [stableLikeSmallTimeProfile_of_top ht.1 hT hr1]
        let N : ℕ := Nat.ceil (2 * r) + 1
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
          simp only [N, Nat.cast_add, Nat.cast_one]
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil (2 * r))]
        have htN : t / (N : ℝ) ≤ T := (div_le_self ht.1.le hN_ge1).trans ht.2
        have hch := hchain_sm ht.1 x y hr1 htN
        let q : ℝ := t / (T * r)
        have hq_pos : 0 < q := div_pos ht.1 (mul_pos hT hr_pos)
        have hq_le1 : q ≤ 1 := (div_le_one (mul_pos hT hr_pos)).mpr
          (ht.2.trans (le_mul_of_one_le_right hT.le hr1))
        have hprod_le : a_sm * q ≤ c₁_sm * (t / r) := by
          calc a_sm * q
              ≤ (c₁_sm * T) * (t / (T * r)) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) hq_pos.le
            _ = c₁_sm * (t / r) := by field_simp [hT.ne', hr_pos.ne']
        have hch' : v_sm⁻¹ * (a_sm * q) ^ N ≤ p t x y :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod_le N)
            (inv_nonneg.mpr hv_sm.le)).trans hch
        by_cases hq_half : (1 / 2 : ℝ) ≤ q
        · have hr_le2 : r ≤ 2 := by
            have h1 : (1 / 2 : ℝ) * (T * r) ≤ t := (le_div_iff₀ (mul_pos hT hr_pos)).mp hq_half
            have h2 : T * r ≤ 2 * T := by linarith [ht.2]
            exact le_of_mul_le_mul_left (by linarith) hT
          have hN_le5 : N ≤ 5 := by
            have hceil : Nat.ceil (2 * r) ≤ 4 := Nat.ceil_le.mpr (by norm_num; linarith)
            omega
          have haq_le1 : a_sm * q ≤ 1 := by nlinarith
          have haq_ge : a_sm / 2 ≤ a_sm * q := by nlinarith
          have hpow5 : (a_sm / 2) ^ (5 : ℕ) ≤ (a_sm * q) ^ N := by
            calc (a_sm / 2) ^ (5 : ℕ)
                ≤ (a_sm * q) ^ (5 : ℕ) := pow_le_pow_left₀ (by positivity) haq_ge 5
              _ ≤ (a_sm * q) ^ N := pow_le_pow_of_le_one (by positivity) haq_le1 hN_le5
          have hq_pow_le1 : q ^ (C₁ * r) ≤ 1 :=
            Real.rpow_le_one hq_pos.le hq_le1 (mul_nonneg (by linarith) hr_pos.le)
          have hc_le : c_0 ≤ v_sm⁻¹ * (a_sm / 2) ^ (5 : ℕ) :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
          calc c_0 * q ^ (C₁ * r)
              ≤ (v_sm⁻¹ * (a_sm / 2) ^ (5 : ℕ)) * 1 :=
                mul_le_mul hc_le hq_pow_le1 (Real.rpow_nonneg hq_pos.le _) (by positivity)
            _ = v_sm⁻¹ * (a_sm / 2) ^ (5 : ℕ) := mul_one _
            _ ≤ v_sm⁻¹ * (a_sm * q) ^ N :=
                mul_le_mul_of_nonneg_left hpow5 (inv_nonneg.mpr hv_sm.le)
            _ ≤ p t x y := hch'
        · push Not at hq_half
          have hhalf_pow : (1 / 2 : ℝ) ^ K_sm = a_sm := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
              mul_div_cancel₀ _ hlog_half_neg.ne, Real.exp_log ha_sm_pos]
          have hqK_le : q ^ K_sm ≤ a_sm := by
            rw [← hhalf_pow]
            exact Real.rpow_le_rpow hq_pos.le hq_half.le hK_sm_nn
          have hbase_q : q ^ (K_sm + 1) ≤ a_sm * q := by
            rw [Real.rpow_add hq_pos, Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hqK_le hq_pos.le
          have hN_ub : (N : ℝ) ≤ 4 * r := by
            have h1 : (Nat.ceil (2 * r) : ℝ) < 2 * r + 1 := Nat.ceil_lt_add_one (by positivity)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          have hexp_le : (K_sm + 1) * (N : ℝ) ≤ C₁ * r := by
            have hC₁_ge : 4 * (K_sm + 1) ≤ C₁ :=
              (le_max_right _ _).trans (le_max_left _ _)
            calc (K_sm + 1) * (N : ℝ)
                ≤ (K_sm + 1) * (4 * r) := mul_le_mul_of_nonneg_left hN_ub (by linarith)
              _ = (4 * (K_sm + 1)) * r := by ring
              _ ≤ C₁ * r := mul_le_mul_of_nonneg_right hC₁_ge hr_pos.le
          have hpow_q : q ^ (C₁ * r) ≤ (a_sm * q) ^ N := by
            calc q ^ (C₁ * r)
                ≤ q ^ ((K_sm + 1) * (N : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hexp_le
              _ = (q ^ (K_sm + 1)) ^ (N : ℝ) := Real.rpow_mul hq_pos.le _ _
              _ = (q ^ (K_sm + 1)) ^ N := Real.rpow_natCast _ N
              _ ≤ (a_sm * q) ^ N := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hbase_q N
          have hc_le : c_0 ≤ v_sm⁻¹ :=
            ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
          calc c_0 * q ^ (C₁ * r)
              ≤ v_sm⁻¹ * (a_sm * q) ^ N :=
                mul_le_mul hc_le hpow_q (Real.rpow_nonneg hq_pos.le _) (inv_nonneg.mpr hv_sm.le)
            _ ≤ p t x y := hch'
  · intro t ht x y
    have ht0 : 0 < t := hT.trans_le ht
    have hnn := stableLikeLargeTimeProfile_nonneg ⊤ d α C₁ T t ‖x - y‖
    refine (mul_le_mul_of_nonneg_right hc_inv hnn).trans ?_
    by_cases hr0 : ‖x - y‖ = 0
    · rw [stableLikeLargeTimeProfile_ne_zero_of_nonpos ENNReal.top_ne_zero ht0 hT hr0.le]
      have hle : ‖x - y‖ ≤ A_lg * Real.sqrt t := by rw [hr0]; positivity
      have hc_le : c_0 ≤ c_nd_lg :=
        ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg ht0.le _)).trans (hnd_lg ht x y hle)
    · have hr_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr0)
      rw [stableLikeLargeTimeProfile_of_top ht0 hT hr_pos]
      set r := ‖x - y‖
      let L₁ : ℝ := 1 + truncatedPosLog (T * r / t)
      have hL₁_ge1 : 1 ≤ L₁ := le_add_of_nonneg_right (truncatedPosLog_nonneg _)
      let X : ℝ := r * L₁
      let Y : ℝ := r ^ (2 : ℕ) / t
      have hX_nn : 0 ≤ X := mul_nonneg hr_pos.le (zero_le_one.trans hL₁_ge1)
      have hY_nn : 0 ≤ Y := div_nonneg (pow_nonneg hr_pos.le 2) ht0.le
      have hmin_nn : 0 ≤ min X Y := le_min hX_nn hY_nn
      have hexp_le1 : Real.exp (-C₁ * min X Y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hmin_nn)
      by_cases hrt : r ≤ t
      · have hY_le_X : Y ≤ X := by
          have h1 : Y ≤ r := by
            dsimp only [Y]; rw [div_le_iff₀ ht0]; nlinarith
          exact h1.trans (le_mul_of_one_le_right hr_pos.le hL₁_ge1)
        have hmin_eq : min X Y = Y := min_eq_right hY_le_X
        have hc_le : c_0 ≤ c_G :=
          ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        have hCG_le : C_G ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
        have hexp_le : Real.exp (-C₁ * Y) ≤ Real.exp (-C_G * Y) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hCG_le) hY_nn)
        calc c_0 * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
            = c_0 * t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * Y) := by rw [hmin_eq]; ring
          _ ≤ c_G * t ^ (-(d : ℝ) / 2) * Real.exp (-C_G * Y) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg ht0.le _))
                hexp_le (Real.exp_nonneg _) (mul_nonneg hc_G.le (Real.rpow_nonneg ht0.le _))
          _ ≤ p t x y := hgauss ht x y hrt
      · push Not at hrt
        by_cases hr1 : r < 1
        · by_cases hnear : r ≤ A_lg * Real.sqrt t
          · have hc_le : c_0 ≤ c_nd_lg :=
              ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
            calc c_0 * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
                ≤ c_nd_lg * t ^ (-(d : ℝ) / 2) :=
                  mul_le_mul hc_le (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp_le1)
                    (by positivity) hc_nd_lg.le
              _ ≤ p t x y := hnd_lg ht x y hnear
          · push Not at hnear
            have hsep : 4 * aronsonScaleInv ⊤ α (t / κ_J) ≤ r := by
              have h1 := stableLikeScaleInv_le_sqrt ENNReal.top_ne_zero hα0 hα2 (div_pos ht0 hκ_J)
              have h2 : Real.sqrt (t / κ_J) = κ_J ^ (-(2⁻¹ : ℝ)) * Real.sqrt t := by
                rw [Real.sqrt_div ht0.le, div_eq_mul_inv, Real.sqrt_eq_rpow κ_J,
                  ← Real.rpow_neg hκ_J.le, one_div, mul_comm]
              linarith [show 4 * Real.sqrt (t / κ_J) = A_lg * Real.sqrt t by
                dsimp only [A_lg]; rw [h2]; ring]
            have hrad1 : (1 : ℝ) ≤ stableLikeRadialProfile ⊤ d α ψ r := by
              rw [stableLikeRadialProfile_top_of_mem_Ioc d α ψ ⟨hr_pos, hr1.le⟩]
              exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr_pos hr1.le
                (by linarith [Nat.cast_nonneg (α := ℝ) d])
            have ht_lb : T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) ≤ t := by
              calc T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)
                  = T * (T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by ring
                _ ≤ T * 1 := mul_le_mul_of_nonneg_left (rpow_neg_half_le_of_le d hT ht) hT.le
                _ ≤ t := by linarith
            have hc_le : c_0 ≤ c_lg_sm :=
              ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
            calc c_0 * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
                ≤ c_lg_sm * t ^ (-(d : ℝ) / 2) :=
                  mul_le_mul hc_le (mul_le_of_le_one_right (Real.rpow_nonneg ht0.le _) hexp_le1)
                    (by positivity) hc_lg_sm.le
              _ = c_J * (T * T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) := by
                  dsimp only [c_lg_sm]; ring
              _ ≤ c_J * t * 1 := by linarith [mul_le_mul_of_nonneg_left ht_lb hc_J.le]
              _ ≤ c_J * t * stableLikeRadialProfile ⊤ d α ψ r :=
                  mul_le_mul_of_nonneg_left hrad1 (mul_nonneg hc_J.le ht0.le)
              _ ≤ p t x y := hsing ht0 x y hsep
        · push Not at hr1
          let N : ℕ := Nat.ceil (2 * r) + 1
          have hN_lb : 2 * r ≤ (N : ℝ) := by
            have h1 : 2 * r ≤ (Nat.ceil (2 * r) : ℝ) := Nat.le_ceil (2 * r)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          have hN_ub : (N : ℝ) ≤ 4 * r := by
            have h1 : (Nat.ceil (2 * r) : ℝ) < 2 * r + 1 := Nat.ceil_lt_add_one (by positivity)
            simp only [N, Nat.cast_add, Nat.cast_one]; linarith
          have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
          have htN : t / (N : ℝ) ≤ 1 / 2 := by
            rw [div_le_iff₀ hN_pos]; linarith
          have hch := hchain_lg ht0 x y hr1 htN
          have hX_le_Kmin : X ≤ K_T * min X Y := by
            have hL₁_le := one_add_truncatedPosLog_le_mul_div hT ht0 hrt
            have hX_le_KY : X ≤ K_T * Y := by
              calc X = r * L₁ := rfl
                _ ≤ r * (K_T * (r / t)) := mul_le_mul_of_nonneg_left hL₁_le hr_pos.le
                _ = K_T * (r ^ (2 : ℕ) / t) := by ring
            exact le_min (le_mul_of_one_le_left hX_nn hKT_ge1) hX_le_KY
              |>.trans_eq (mul_min_of_nonneg X Y (zero_le_one.trans hKT_ge1)).symm
          have hbase_pos : 0 < c₁_lg * (t / r) := mul_pos hc₁_lg (div_pos ht0 hr_pos)
          have hneg_log : -Real.log (c₁_lg * (t / r)) ≤ M_lg * L₁ := by
            have h1 : -Real.log (c₁_lg * (t / r)) =
                Real.log c₁_lg⁻¹ + Real.log T⁻¹ + Real.log (T * r / t) := by
              have hinv : (c₁_lg * (t / r))⁻¹ = c₁_lg⁻¹ * T⁻¹ * (T * r / t) := by
                field_simp [hc₁_lg.ne', hT.ne', ht0.ne', hr_pos.ne']
              rw [← Real.log_inv, hinv,
                Real.log_mul (mul_pos (inv_pos.mpr hc₁_lg) (inv_pos.mpr hT)).ne'
                  (div_pos (mul_pos hT hr_pos) ht0).ne',
                Real.log_mul (inv_pos.mpr hc₁_lg).ne' (inv_pos.mpr hT).ne']
            have h2 : Real.log (T * r / t) ≤ truncatedPosLog (T * r / t) :=
              log_le_truncatedPosLog (div_pos (mul_pos hT hr_pos) ht0)
            have h3 : Real.log c₁_lg⁻¹ + Real.log T⁻¹ ≤
                max (Real.log c₁_lg⁻¹ + Real.log T⁻¹) 0 := le_max_left _ _
            have h4 : truncatedPosLog (T * r / t) ≤ L₁ := by dsimp only [L₁]; linarith
            have h5 : max (Real.log c₁_lg⁻¹ + Real.log T⁻¹) 0 ≤
                max (Real.log c₁_lg⁻¹ + Real.log T⁻¹) 0 * L₁ :=
              le_mul_of_one_le_right (le_max_right _ _) hL₁_ge1
            dsimp only [M_lg]
            linarith
          have hexp_le : Real.exp (-C₁ * min X Y) ≤ (c₁_lg * (t / r)) ^ N := by
            have hC₁_ge : 4 * M_lg * K_T ≤ C₁ := le_max_right _ _
            have hcomp : (N : ℝ) * (-Real.log (c₁_lg * (t / r))) ≤ C₁ * min X Y := by
              calc (N : ℝ) * (-Real.log (c₁_lg * (t / r)))
                  ≤ (N : ℝ) * (M_lg * L₁) := mul_le_mul_of_nonneg_left hneg_log hN_pos.le
                _ ≤ (4 * r) * (M_lg * L₁) :=
                    mul_le_mul_of_nonneg_right hN_ub (mul_nonneg (by linarith) (by linarith))
                _ = (4 * M_lg) * X := by dsimp only [X]; ring
                _ ≤ (4 * M_lg) * (K_T * min X Y) :=
                    mul_le_mul_of_nonneg_left hX_le_Kmin (by linarith)
                _ = (4 * M_lg * K_T) * min X Y := by ring
                _ ≤ C₁ * min X Y := mul_le_mul_of_nonneg_right hC₁_ge hmin_nn
            calc Real.exp (-C₁ * min X Y)
                ≤ Real.exp ((N : ℝ) * Real.log (c₁_lg * (t / r))) :=
                  Real.exp_le_exp.mpr (by linarith)
              _ = (c₁_lg * (t / r)) ^ (N : ℝ) := by
                  rw [Real.rpow_def_of_pos hbase_pos, mul_comm]
              _ = (c₁_lg * (t / r)) ^ N := Real.rpow_natCast _ N
          have hc_le : c_0 ≤ c_lg_bg :=
            ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
          calc c_0 * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y))
              ≤ c_lg_bg * (t ^ (-(d : ℝ) / 2) * Real.exp (-C₁ * min X Y)) :=
                mul_le_mul_of_nonneg_right hc_le (by positivity)
            _ = v_lg⁻¹ * ((T ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 2)) *
                  Real.exp (-C₁ * min X Y)) := by dsimp only [c_lg_bg]; ring
            _ ≤ v_lg⁻¹ * (1 * (c₁_lg * (t / r)) ^ N) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (rpow_neg_half_le_of_le d hT ht) hexp_le
                    (Real.exp_nonneg _) zero_le_one) (inv_nonneg.mpr hv_lg.le)
            _ = v_lg⁻¹ * (c₁_lg * (t / r)) ^ N := by rw [one_mul]
            _ ≤ p t x y := hch


end SubexpAndTopLower

end ProbabilityTheory
