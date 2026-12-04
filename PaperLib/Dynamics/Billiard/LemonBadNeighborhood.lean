module

public import PaperLib.Dynamics.Billiard.LemonPhaseStructure

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Asymmetric Lemon Billiard Flight-Time Bounds and Bad-Neighborhood Disjointness

This module develops free-path bounds, consecutive stay-count formulas, and corner bad-neighborhood
disjointness for asymmetric lemon billiard tables (`Dynamics.LemonParams`), covering:

- Free-path and chord-length identities and inequalities for cross-arc transitions, including the
  single-bounce ($n_1 = 0$) excess identity
  $\tau_0 + \tau_1 - d_0 - d_2 = 2 \sin\theta_1 (R - b \cos\Phi_1)$.
- Boundedness and exact formulas for consecutive stay counts (`Dynamics.subsequentCount`) on
  $\\mathrm{int}\\,M_r$ and $\\mathrm{int}\\,M_R$.
- Graded-strip coordinate distance lower bounds and disjointness of degree-$n$ strips ($n \\le 4$)
  from the $4.5 \\sqrt{r / R}$ corner bad neighborhoods.

All results are proved under standard Lean axioms.
-/

public section

namespace Dynamics

/-! ### Section 3: Free-path and chord-length identities and inequalities -/

section FlightTimeBounds

/-- Free-path and dot-product bounds for a cross-arc step from $\mathrm{int}\,M_r$ to
$\mathrm{int}\,M_R$. -/
theorem LemonParams.flightTime_small_to_large_bounds (p : LemonParams) {φ₀ θ₀ : ℝ}
    (hφ : φ₀ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hψ : φ₀ + 2 * θ₀ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    let q := p.gammaSmall φ₀; let v := billiardVel φ₀ θ₀
    let τ₀ := p.flightTime (.small φ₀ θ₀)
    let Φ₁ := billiardCircleAngleLarge p.centerDist (q.1 + τ₀ * v.1, q.2 + τ₀ * v.2)
    let θ₁ := Φ₁ - (φ₀ + θ₀) + 2 * Real.pi
    0 < τ₀ ∧ τ₀ < 2 * (p.r * Real.sin θ₀) ∧ τ₀ < 2 * (p.R * Real.sin θ₁) ∧
      τ₀ - p.r * Real.sin θ₀ = planarDot (p.gammaLarge Φ₁) v := by
  intro q v τ₀ Φ₁ θ₁
  obtain ⟨_, _, _, hft, hγ, hτpos, _⟩ := p.billiardMap_small_eq_large hφ hθ hψ
  have hθc : θ₀ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  have hτ_eq : p.flightTime (.small φ₀ θ₀) = p.exitTimeLarge q v := hft
  set t := p.exitTimeLarge q v
  set Φ := billiardCircleAngleLarge p.centerDist (q.1 + t * v.1, q.2 + t * v.2)
  set θ := Φ - (φ₀ + θ₀) + 2 * Real.pi
  have hΦ_eq : Φ₁ = Φ := by dsimp only [Φ₁, Φ, τ₀]; rw [hτ_eq]
  have hθ_eq : θ₁ = θ := by dsimp only [θ₁, θ]; rw [hΦ_eq]
  have hlt_small : t < 2 * (p.r * Real.sin θ₀) := by
    have hlt := (p.exitTimeLarge_lt_exitTimeSmall_small_iff hφ hθc).mpr hψ
    rw [p.exitTimeSmall_gammaSmall φ₀ hθc] at hlt; linarith
  have hlt_large : t < 2 * (p.R * Real.sin θ) := by
    have hqR := p.planarNormSq_gammaSmall_sub_centerLarge_lt_R_sq hφ
    have hq_sub : (q.1, q.2 - p.centerDist) =
        ((p.gammaLarge Φ).1 - t * v.1, (p.gammaLarge Φ).2 - p.centerDist - t * v.2) := by
      ext <;> [linarith [congrArg Prod.fst hγ]; linarith [congrArg Prod.snd hγ]]
    have hdot : planarDot ((p.gammaLarge Φ).1, (p.gammaLarge Φ).2 - p.centerDist) v =
        p.R * Real.sin θ := by
      simp only [LemonParams.gammaLarge_def, v, billiardVel_apply, planarDot_apply,
        sub_sub_cancel_left, θ, Real.sin_add_two_pi]
      linear_combination -p.R * Real.sin_sub Φ (φ₀ + θ₀)
    have hv1 := planarNormSq_billiardVel φ₀ θ₀
    have hR := p.planarNormSq_gammaLarge_sub_centerLarge Φ
    rw [hq_sub] at hqR; dsimp only [v] at hqR hdot
    simp only [planarNormSq_apply, planarDot_apply] at hqR hv1 hdot hR
    have hexpand : ((p.gammaLarge Φ).1 - t * (billiardVel φ₀ θ₀).1) ^ 2 +
        ((p.gammaLarge Φ).2 - p.centerDist - t * (billiardVel φ₀ θ₀).2) ^ 2 - p.R ^ 2 =
        t * (t - 2 * (p.R * Real.sin θ)) := by
      linear_combination hR - 2 * t * hdot + t ^ 2 * hv1
    have hprod : t * (t - 2 * (p.R * Real.sin θ)) < 0 := by linarith [hqR, hexpand]
    nlinarith [hprod, hτpos]
  have hdot_id : t - p.r * Real.sin θ₀ = planarDot (p.gammaLarge Φ) v := by
    have hq0 := p.planarDot_gammaSmall_vel φ₀ θ₀
    have hv1 := planarNormSq_billiardVel φ₀ θ₀
    have hfst : (p.gammaLarge Φ).1 = q.1 + t * v.1 := congrArg Prod.fst hγ
    have hsnd : (p.gammaLarge Φ).2 = q.2 + t * v.2 := congrArg Prod.snd hγ
    dsimp only [q, v] at hfst hsnd ⊢
    simp only [planarDot_apply, planarNormSq_apply] at hq0 hv1 ⊢
    rw [hfst, hsnd]; nlinarith [hq0, hv1]
  have hτ_t : τ₀ = t := hτ_eq
  rw [hτ_t, hΦ_eq, hθ_eq]; exact ⟨hτpos, hlt_small, hlt_large, hdot_id⟩

/-- Free-path and dot-product bounds for a cross-arc step from $\mathrm{int}\,M_R$ to
$\mathrm{int}\,M_r$. -/
theorem LemonParams.flightTime_large_to_small_bounds (p : LemonParams) {Φ' θ' : ℝ}
    (hΦ : Φ' ∈ Set.Ioo (-p.ς) p.ς) (hθ : θ' ∈ Set.Ioo 0 Real.pi)
    (hψ : Φ' + 2 * θ' ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) :
    let q := p.gammaLarge Φ'; let v := billiardVel Φ' θ'
    let τ₁ := p.flightTime (.large Φ' θ')
    let φ₂ := billiardCircleAngleSmall (q.1 + τ₁ * v.1, q.2 + τ₁ * v.2)
    let θ₂ := φ₂ - (Φ' + θ')
    0 < τ₁ ∧ τ₁ < 2 * (p.R * Real.sin θ') ∧ τ₁ < 2 * (p.r * Real.sin θ₂) ∧
      τ₁ - p.r * Real.sin θ₂ = -planarDot q v := by
  intro q v τ₁ φ₂ θ₂
  obtain ⟨_, _, _, hft, hγ, hτpos, _⟩ := p.billiardMap_large_eq_small hΦ hθ hψ
  have hθc : θ' ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  have hτ_eq : p.flightTime (.large Φ' θ') = p.exitTimeSmall q v := hft
  set t := p.exitTimeSmall q v
  set φ := billiardCircleAngleSmall (q.1 + t * v.1, q.2 + t * v.2)
  set θ := φ - (Φ' + θ')
  have hφ_eq : φ₂ = φ := by dsimp only [φ₂, φ, τ₁]; rw [hτ_eq]
  have hθ_eq : θ₂ = θ := by dsimp only [θ₂, θ]; rw [hφ_eq]
  have hlt_large : t < 2 * (p.R * Real.sin θ') := by
    have hlt := (p.exitTimeSmall_lt_exitTimeLarge_large_iff hΦ hθc).mpr hψ
    rw [p.exitTimeLarge_gammaLarge Φ' hθc] at hlt; linarith
  have hlt_small : t < 2 * (p.r * Real.sin θ) := by
    have hqr : planarNormSq q < p.r ^ 2 := p.planarNormSq_gammaLarge_lt_r_sq hΦ
    have hq_sub : q = ((p.gammaSmall φ).1 - t * v.1, (p.gammaSmall φ).2 - t * v.2) := by
      ext <;> [linarith [congrArg Prod.fst hγ]; linarith [congrArg Prod.snd hγ]]
    have hdot : planarDot (p.gammaSmall φ) v = p.r * Real.sin θ := by
      simp only [LemonParams.gammaSmall_def, v, billiardVel_apply, planarDot_apply, θ]
      linear_combination -p.r * Real.sin_sub φ (Φ' + θ')
    have hv1 := planarNormSq_billiardVel Φ' θ'; have hr := p.planarNormSq_gammaSmall φ
    rw [hq_sub] at hqr; dsimp only [v] at hqr hdot
    simp only [planarNormSq_apply, planarDot_apply] at hqr hv1 hdot hr
    have hexpand : ((p.gammaSmall φ).1 - t * (billiardVel Φ' θ').1) ^ 2 +
        ((p.gammaSmall φ).2 - t * (billiardVel Φ' θ').2) ^ 2 - p.r ^ 2 =
        t * (t - 2 * (p.r * Real.sin θ)) := by
      linear_combination hr - 2 * t * hdot + t ^ 2 * hv1
    have hprod : t * (t - 2 * (p.r * Real.sin θ)) < 0 := by linarith [hqr, hexpand]
    nlinarith [hprod, hτpos]
  have hdot_id : t - p.r * Real.sin θ = -planarDot q v := by
    have hq2 : planarDot (p.gammaSmall φ) v = p.r * Real.sin θ := by
      simp only [LemonParams.gammaSmall_def, v, billiardVel_apply, planarDot_apply, θ]
      linear_combination -p.r * Real.sin_sub φ (Φ' + θ')
    have hv1 := planarNormSq_billiardVel Φ' θ'
    have hfst : (p.gammaSmall φ).1 = q.1 + t * v.1 := congrArg Prod.fst hγ
    have hsnd : (p.gammaSmall φ).2 = q.2 + t * v.2 := congrArg Prod.snd hγ
    dsimp only [q, v] at hfst hsnd hq2 ⊢
    simp only [planarDot_apply, planarNormSq_apply] at hq2 hv1 ⊢
    rw [hfst, hsnd] at hq2; nlinarith [hq2, hv1]
  have hτ_t : τ₁ = t := hτ_eq
  rw [hτ_t, hθ_eq]; exact ⟨hτpos, hlt_large, hlt_small, hdot_id⟩

/-- Exact squared-norm comparison between incoming and outgoing rays at $\gamma_R(\Phi_1)$. -/
theorem LemonParams.planarNormSq_add_flight_vel_sub (p : LemonParams) (Φ₁ θ₁ t : ℝ) :
    let P := p.gammaLarge Φ₁; let v₀ := billiardVel Φ₁ (-θ₁); let v₁ := billiardVel Φ₁ θ₁
    planarNormSq (P.1 + t * v₁.1, P.2 + t * v₁.2) =
      planarNormSq (P.1 + t * v₀.1, P.2 + t * v₀.2) -
        4 * t * Real.sin θ₁ * (p.R - p.centerDist * Real.cos Φ₁) := by
  simp only [planarNormSq_apply, LemonParams.gammaLarge_def, billiardVel_apply]
  have h1 : Real.cos (Φ₁ + θ₁) = Real.cos Φ₁ * Real.cos θ₁ - Real.sin Φ₁ * Real.sin θ₁ :=
    Real.cos_add Φ₁ θ₁
  have h2 : Real.sin (Φ₁ + θ₁) = Real.sin Φ₁ * Real.cos θ₁ + Real.cos Φ₁ * Real.sin θ₁ :=
    Real.sin_add Φ₁ θ₁
  have h3 : Real.cos (Φ₁ + -θ₁) = Real.cos Φ₁ * Real.cos θ₁ + Real.sin Φ₁ * Real.sin θ₁ := by
    rw [← sub_eq_add_neg, Real.cos_sub]
  have h4 : Real.sin (Φ₁ + -θ₁) = Real.sin Φ₁ * Real.cos θ₁ - Real.cos Φ₁ * Real.sin θ₁ := by
    rw [← sub_eq_add_neg, Real.sin_sub]
  rw [h1, h2, h3, h4]
  linear_combination -4 * t * p.R * Real.sin θ₁ * Real.sin_sq_add_cos_sq Φ₁

/-- Positivity of $R - b \cos \Phi$ for all $\Phi \in \mathbb{R}$. -/
theorem LemonParams.R_sub_centerDist_cos_pos (p : LemonParams) (Φ : ℝ) :
    0 < p.R - p.centerDist * Real.cos Φ := by
  have h1 := mul_le_of_le_one_right p.centerDist_pos.le (Real.cos_le_one Φ)
  linarith [p.centerDist_lt_R]

/-- Sharp upper bound $R - b \cos \Phi < r$ for $\Phi \in (-\varsigma, \varsigma)$. -/
theorem LemonParams.R_sub_centerDist_cos_lt_r (p : LemonParams) {Φ : ℝ}
    (hΦ : Φ ∈ Set.Ioo (-p.ς) p.ς) : p.R - p.centerDist * Real.cos Φ < p.r := by
  have hlt := p.planarNormSq_gammaLarge_lt_r_sq hΦ
  have hid : (p.R - p.centerDist * Real.cos Φ) ^ 2 + (p.centerDist * Real.sin Φ) ^ 2 =
      planarNormSq (p.gammaLarge Φ) := by
    simp only [planarNormSq_apply, LemonParams.gammaLarge_def]
    linear_combination (p.centerDist ^ 2 - p.R ^ 2) * Real.sin_sq_add_cos_sq Φ
  have hsq : (p.R - p.centerDist * Real.cos Φ) ^ 2 < p.r ^ 2 := by
    nlinarith [sq_nonneg (p.centerDist * Real.sin Φ)]
  nlinarith [p.R_sub_centerDist_cos_pos Φ, p.hr]

private lemma two_step_chord_lt_sum {τ₀ τ₁ d₀ d₂ a₀ a₁ rsq qsq : ℝ}
    (hτ₀_pos : 0 < τ₀) (hτ₁_pos : 0 < τ₁) (hd₀_pos : 0 < d₀) (hd₂_pos : 0 < d₂)
    (hdot₀ : τ₀ - d₀ = a₀) (hdot₁ : τ₁ - d₂ = a₁) (hsum_gt : d₀ + d₂ < τ₀ + τ₁)
    (hP_lt : qsq < rsq) (hd₀_sq : d₀ ^ 2 - a₀ ^ 2 = rsq - qsq)
    (hd₂_sq : d₂ ^ 2 - a₁ ^ 2 = rsq - qsq) :
    2 * d₀ < τ₀ + τ₁ ∧ 2 * d₂ < τ₀ + τ₁ := by
  have ha₀_lt : a₀ < d₀ := by
    have h1 : a₀ ^ 2 < d₀ ^ 2 := by linarith
    nlinarith [sq_abs a₀, abs_of_pos hd₀_pos, le_abs_self a₀]
  have ha₁_lt : a₁ < d₂ := by
    have h1 : a₁ ^ 2 < d₂ ^ 2 := by linarith
    nlinarith [sq_abs a₁, abs_of_pos hd₂_pos, le_abs_self a₁]
  have ha_pos : 0 < a₀ + a₁ := by linarith
  have hτ₀_d : τ₀ = d₀ + a₀ := by linarith
  have hτ₁_d : τ₁ = d₂ + a₁ := by linarith
  have h3 : d₂ ^ 2 - a₁ ^ 2 = d₀ ^ 2 - a₀ ^ 2 := hd₂_sq.trans hd₀_sq.symm
  have h2d₀ : 2 * d₀ < τ₀ + τ₁ := by
    have hfac : (τ₀ + τ₁ - 2 * d₀) * (d₂ + d₀) = (a₀ + a₁) * (τ₁ + (d₀ - a₀)) := by
      calc (τ₀ + τ₁ - 2 * d₀) * (d₂ + d₀)
          = (a₀ + a₁ + (d₂ - d₀)) * (d₂ + d₀) := by rw [hτ₀_d, hτ₁_d]; ring
        _ = (a₀ + a₁) * (d₂ + a₁ + (d₀ - a₀)) + (d₂ ^ 2 - a₁ ^ 2 - (d₀ ^ 2 - a₀ ^ 2)) := by ring
        _ = (a₀ + a₁) * (τ₁ + (d₀ - a₀)) := by rw [h3, sub_self, add_zero, hτ₁_d]
    nlinarith [mul_pos ha_pos (by linarith : 0 < τ₁ + (d₀ - a₀)), hd₀_pos, hd₂_pos]
  have h2d₂ : 2 * d₂ < τ₀ + τ₁ := by
    have hfac : (τ₀ + τ₁ - 2 * d₂) * (d₀ + d₂) = (a₀ + a₁) * (τ₀ + (d₂ - a₁)) := by
      calc (τ₀ + τ₁ - 2 * d₂) * (d₀ + d₂)
          = (a₀ + a₁ + (d₀ - d₂)) * (d₀ + d₂) := by rw [hτ₀_d, hτ₁_d]; ring
        _ = (a₀ + a₁) * (d₀ + a₀ + (d₂ - a₁)) + (d₀ ^ 2 - a₀ ^ 2 - (d₂ ^ 2 - a₁ ^ 2)) := by ring
        _ = (a₀ + a₁) * (τ₀ + (d₂ - a₁)) := by rw [← h3, sub_self, add_zero, hτ₀_d]
    nlinarith [mul_pos ha_pos (by linarith : 0 < τ₀ + (d₂ - a₁)), hd₀_pos, hd₂_pos]
  exact ⟨h2d₀, h2d₂⟩

/-- Two-step cross-arc excess identity and chord-length bounds in the single-bounce regime
($n_1 = 0$). -/
theorem LemonParams.flightTime_two_step_n1_zero (p : LemonParams) {φ₀ θ₀ : ℝ}
    (hφ : φ₀ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ₀ : θ₀ ∈ Set.Ioo 0 Real.pi)
    (hψ₀ : φ₀ + 2 * θ₀ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ))
    (hψ₁ :
      let q₀ := p.gammaSmall φ₀; let v₀ := billiardVel φ₀ θ₀
      let τ₀ := p.flightTime (.small φ₀ θ₀)
      let Φ₁ := billiardCircleAngleLarge p.centerDist (q₀.1 + τ₀ * v₀.1, q₀.2 + τ₀ * v₀.2)
      let θ₁ := Φ₁ - (φ₀ + θ₀) + 2 * Real.pi
      Φ₁ + 2 * θ₁ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς)) :
    let q₀ := p.gammaSmall φ₀; let v₀ := billiardVel φ₀ θ₀
    let τ₀ := p.flightTime (.small φ₀ θ₀)
    let Φ₁ := billiardCircleAngleLarge p.centerDist (q₀.1 + τ₀ * v₀.1, q₀.2 + τ₀ * v₀.2)
    let θ₁ := Φ₁ - (φ₀ + θ₀) + 2 * Real.pi
    let q₁ := p.gammaLarge Φ₁; let v₁ := billiardVel Φ₁ θ₁
    let τ₁ := p.flightTime (.large Φ₁ θ₁)
    let φ₂ := billiardCircleAngleSmall (q₁.1 + τ₁ * v₁.1, q₁.2 + τ₁ * v₁.2)
    let θ₂ := φ₂ - (Φ₁ + θ₁); let d₀ := p.r * Real.sin θ₀; let d₂ := p.r * Real.sin θ₂
    τ₀ + τ₁ - d₀ - d₂ = 2 * Real.sin θ₁ * (p.R - p.centerDist * Real.cos Φ₁) ∧
      d₀ + d₂ < τ₀ + τ₁ ∧ 2 * d₀ < τ₀ + τ₁ ∧ 2 * d₂ < τ₀ + τ₁ ∧
      (p.R * Real.sin θ₁ < 2 * p.r → τ₀ + τ₁ - d₀ - d₂ < 4 * p.r ^ 2 / p.R) := by
  intro q₀ v₀ τ₀ Φ₁ θ₁ q₁ v₁ τ₁ φ₂ θ₂ d₀ d₂
  obtain ⟨hΦ₁, hθ₁, _, hft₀, hγ₀, _, _⟩ := p.billiardMap_small_eq_large hφ hθ₀ hψ₀
  have hτ₀_eq : p.flightTime (.small φ₀ θ₀) = p.exitTimeLarge q₀ v₀ := hft₀
  dsimp only at hψ₁; rw [hτ₀_eq] at hψ₁
  have hΦ₁' : Φ₁ ∈ Set.Ioo (-p.ς) p.ς := by dsimp only [Φ₁, τ₀]; rw [hτ₀_eq]; exact hΦ₁
  have hθ₁' : θ₁ ∈ Set.Ioo 0 Real.pi := by dsimp only [θ₁, Φ₁, τ₀]; rw [hτ₀_eq]; exact hθ₁
  have hγ₀' : q₁ = (q₀.1 + τ₀ * v₀.1, q₀.2 + τ₀ * v₀.2) := by
    dsimp only [q₁, Φ₁, τ₀]; rw [hτ₀_eq]; exact hγ₀
  have hψ₁' : Φ₁ + 2 * θ₁ ∈ Set.Ioo p.ς (2 * Real.pi - p.ς) := by
    dsimp only [Φ₁, θ₁, τ₀] at hψ₁ ⊢; rw [hτ₀_eq]; exact hψ₁
  obtain ⟨hτ₀_pos, _, _, hdot₀⟩ := p.flightTime_small_to_large_bounds hφ hθ₀ hψ₀
  obtain ⟨hτ₁_pos, _, _, hdot₁⟩ := p.flightTime_large_to_small_bounds hΦ₁' hθ₁' hψ₁'
  have hv₀ : v₀ = billiardVel Φ₁ (-θ₁) := by
    dsimp only [v₀, θ₁]
    rw [billiardVel_apply, billiardVel_apply]
    have harg : Φ₁ + -(Φ₁ - (φ₀ + θ₀) + 2 * Real.pi) = (φ₀ + θ₀) - 2 * Real.pi := by ring
    ext <;> [rw [harg, Real.cos_sub_two_pi]; rw [harg, Real.sin_sub_two_pi]]
  have hsum : τ₀ + τ₁ - d₀ - d₂ = 2 * Real.sin θ₁ * (p.R - p.centerDist * Real.cos Φ₁) := by
    have hdiff : planarDot q₁ (billiardVel Φ₁ (-θ₁)) - planarDot q₁ v₁ =
        2 * Real.sin θ₁ * (p.R - p.centerDist * Real.cos Φ₁) := by
      simp only [q₁, v₁, LemonParams.gammaLarge_def, billiardVel_apply, planarDot_apply,
        ← sub_eq_add_neg]
      linear_combination p.R * (Real.sin Φ₁ * (Real.cos_sub Φ₁ θ₁ - Real.cos_add Φ₁ θ₁) -
        Real.cos Φ₁ * (Real.sin_sub Φ₁ θ₁ - Real.sin_add Φ₁ θ₁)) +
        p.centerDist * (Real.sin_sub Φ₁ θ₁ - Real.sin_add Φ₁ θ₁) +
        2 * p.R * Real.sin θ₁ * Real.sin_sq_add_cos_sq Φ₁
    rw [← hv₀] at hdiff; linarith [hdot₀, hdot₁]
  have hsin₁ : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi hθ₁'.1 hθ₁'.2
  have hRcos : 0 < p.R - p.centerDist * Real.cos Φ₁ := p.R_sub_centerDist_cos_pos Φ₁
  have hsum_gt : d₀ + d₂ < τ₀ + τ₁ := by
    have : 0 < 2 * Real.sin θ₁ * (p.R - p.centerDist * Real.cos Φ₁) :=
      mul_pos (mul_pos two_pos hsin₁) hRcos
    linarith
  have hd₀_pos : 0 < d₀ := mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2)
  have hres := p.billiardMap_large_eq_small hΦ₁' hθ₁' hψ₁'
  have hθ₂' : θ₂ ∈ Set.Ioo 0 Real.pi := by
    dsimp only [θ₂, φ₂, q₁, v₁, τ₁]; rw [hres.2.2.2.1]; exact hres.2.1
  have hd₂_pos : 0 < d₂ := mul_pos p.hr (Real.sin_pos_of_pos_of_lt_pi hθ₂'.1 hθ₂'.2)
  have hd₀_sq : d₀ ^ 2 - (planarDot q₁ v₀) ^ 2 = p.r ^ 2 - planarNormSq q₁ := by
    have hq₀ : planarNormSq (q₁.1 - τ₀ * v₀.1, q₁.2 - τ₀ * v₀.2) = p.r ^ 2 := by
      rw [show q₁.1 - τ₀ * v₀.1 = q₀.1 by linarith [congrArg Prod.fst hγ₀'],
        show q₁.2 - τ₀ * v₀.2 = q₀.2 by linarith [congrArg Prod.snd hγ₀']]
      exact p.planarNormSq_gammaSmall φ₀
    have hv1 := planarNormSq_billiardVel φ₀ θ₀
    have hτa : d₀ = τ₀ - planarDot q₁ v₀ := by linarith [hdot₀]
    rw [hτa]; simp only [planarNormSq_apply, planarDot_apply] at hq₀ hv1 ⊢
    linear_combination hq₀ - τ₀ ^ 2 * hv1
  have hd₂_sq : d₂ ^ 2 - (-planarDot q₁ v₁) ^ 2 = p.r ^ 2 - planarNormSq q₁ := by
    have hq₂ : planarNormSq (q₁.1 + τ₁ * v₁.1, q₁.2 + τ₁ * v₁.2) = p.r ^ 2 := by
      dsimp only [φ₂, τ₁, q₁, v₁]
      rw [hres.2.2.2.1, ← hres.2.2.2.2.1]; exact p.planarNormSq_gammaSmall _
    have hv1 := planarNormSq_billiardVel Φ₁ θ₁
    have hτa : d₂ = τ₁ - (-planarDot q₁ v₁) := by linarith [hdot₁]
    rw [hτa]; simp only [planarNormSq_apply, planarDot_apply] at hq₂ hv1 ⊢
    linear_combination hq₂ - τ₁ ^ 2 * hv1
  obtain ⟨h2d₀, h2d₂⟩ := two_step_chord_lt_sum hτ₀_pos hτ₁_pos hd₀_pos hd₂_pos hdot₀ hdot₁
    hsum_gt (p.planarNormSq_gammaLarge_lt_r_sq hΦ₁') hd₀_sq hd₂_sq
  refine ⟨hsum, hsum_gt, h2d₀, h2d₂, fun hRsin => ?_⟩
  have hRcos_lt := p.R_sub_centerDist_cos_lt_r hΦ₁'
  rw [hsum, lt_div_iff₀ p.R_pos]; nlinarith

end FlightTimeBounds

/-! ### Section 4: Stay-count bounds, graded strips, and bad-neighborhood disjointness -/

section StayTimeAndBadNeighborhoods

/-- Dirichlet pigeonhole lemma on $\mathbb{R} / 2\pi\mathbb{Z}$: starting from
$\alpha_0 - 2\theta \in (a - 2\pi, b - 2\pi)$ with $0 < \theta < \pi$, some non-negative iterate
$\alpha_0 + 2 j \theta$ visits $(a, b) \pmod{2\pi}$. -/
theorem exists_add_two_mul_nat_mul_sub_int_two_pi_mem_Ioo {α₀ θ a b : ℝ}
    (hθ0 : 0 < θ) (hθpi : θ < Real.pi) (hab : a < b) (hb : b - a ≤ 2 * Real.pi)
    (hy : α₀ - 2 * θ ∈ Set.Ioo (a - 2 * Real.pi) (b - 2 * Real.pi)) :
    ∃ j : ℕ, ∃ m : ℤ, α₀ + 2 * (j : ℝ) * θ - (m : ℝ) * (2 * Real.pi) ∈ Set.Ioo a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set N : ℕ := Nat.floor (2 * Real.pi / (b - a)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt : 2 * Real.pi / (b - a) < (N : ℝ) := by
    simpa [N] using Nat.lt_floor_add_one (2 * Real.pi / (b - a))
  have hstep : 2 * Real.pi / (N : ℝ) < b - a := by
    rw [div_lt_iff₀ hN_real, mul_comm]; rw [div_lt_iff₀ hba] at hN_gt; linarith
  let bin : Fin (N + 1) → Fin N := fun j =>
    ⟨Nat.floor ((N : ℝ) * Int.fract (2 * (j.1 : ℝ) * θ / (2 * Real.pi))),
      Nat.floor_lt' hN_pos.ne' |>.mpr (by
        have hlt := Int.fract_lt_one (2 * (j.1 : ℝ) * θ / (2 * Real.pi)); nlinarith)⟩
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  wlog hlt : j₁.1 < j₂.1 generalizing j₁ j₂
  · exact this j₂ j₁ hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hne).symm)
  set q : ℕ := j₂.1 - j₁.1
  have hq_pos : 1 ≤ q := Nat.sub_pos_of_lt hlt
  have hq_cast : (q : ℝ) = (j₂.1 : ℝ) - (j₁.1 : ℝ) := Nat.cast_sub hlt.le
  set u₁ := 2 * (j₁.1 : ℝ) * θ / (2 * Real.pi); set u₂ := 2 * (j₂.1 : ℝ) * θ / (2 * Real.pi)
  have hfl : Nat.floor ((N : ℝ) * Int.fract u₁) = Nat.floor ((N : ℝ) * Int.fract u₂) :=
    congrArg Fin.val heq
  have h1_lo := Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg u₁))
  have h1_hi := Nat.lt_floor_add_one ((N : ℝ) * Int.fract u₁)
  have h2_lo : (Nat.floor ((N : ℝ) * Int.fract u₁) : ℝ) ≤ (N : ℝ) * Int.fract u₂ := by
    rw [hfl]; exact Nat.floor_le (mul_nonneg hN_real.le (Int.fract_nonneg u₂))
  have h2_hi : (N : ℝ) * Int.fract u₂ < (Nat.floor ((N : ℝ) * Int.fract u₁) : ℝ) + 1 := by
    rw [hfl]; exact Nat.lt_floor_add_one _
  set m : ℤ := ⌊u₂⌋ - ⌊u₁⌋; set δ : ℝ := 2 * (q : ℝ) * θ - (m : ℝ) * (2 * Real.pi)
  have hδ_eq : δ = 2 * Real.pi * (Int.fract u₂ - Int.fract u₁) := by
    have hf₁ := Int.self_sub_floor u₁; have hf₂ := Int.self_sub_floor u₂
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hudiff : 2 * Real.pi * (u₂ - u₁) = 2 * (q : ℝ) * θ := by
      simp only [u₁, u₂, hq_cast]; field_simp [h2pi]
    dsimp only [δ, m]; rw [← hudiff]; push_cast
    calc 2 * Real.pi * (u₂ - u₁) - ((⌊u₂⌋ : ℝ) - (⌊u₁⌋ : ℝ)) * (2 * Real.pi)
        = 2 * Real.pi * ((u₂ - (⌊u₂⌋ : ℝ)) - (u₁ - (⌊u₁⌋ : ℝ))) := by ring
      _ = 2 * Real.pi * (Int.fract u₂ - Int.fract u₁) := by rw [hf₁, hf₂]
  have hδ_bd : -(b - a) < δ ∧ δ < b - a := by
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hdiff_lo : -((N : ℝ)⁻¹) < Int.fract u₂ - Int.fract u₁ := by
      rw [← mul_lt_mul_iff_right₀ hN_real]; simpa [hN_real.ne'] using show -1 < (N : ℝ) *
        (Int.fract u₂ - Int.fract u₁) by linarith
    have hdiff_hi : Int.fract u₂ - Int.fract u₁ < (N : ℝ)⁻¹ := by
      rw [← mul_lt_mul_iff_right₀ hN_real]; simpa [hN_real.ne'] using show (N : ℝ) *
        (Int.fract u₂ - Int.fract u₁) < 1 by linarith
    have hmul : 2 * Real.pi * (N : ℝ)⁻¹ = 2 * Real.pi / (N : ℝ) := by ring
    exact ⟨by nlinarith, by nlinarith⟩
  set y₀ := α₀ - 2 * θ
  rcases lt_trichotomy δ 0 with hδ_neg | hδ_zero | hδ_pos
  · set δ' := -δ; have hδ' : 0 < δ' ∧ δ' < b - a := ⟨by linarith, by linarith⟩
    have hy_gt : b - 4 * Real.pi < y₀ := by linarith [hy.1]
    set k : ℕ := Nat.floor ((y₀ - (b - 4 * Real.pi)) / δ') + 1
    have hk_pos : 1 ≤ k := Nat.succ_pos _
    have hk_lo : y₀ - (b - 4 * Real.pi) < (k : ℝ) * δ' := by
      rw [← div_lt_iff₀ hδ'.1]; exact_mod_cast Nat.lt_floor_add_one ((y₀ - (b - 4 * Real.pi)) / δ')
    have hk_le : (k : ℝ) - 1 ≤ (y₀ - (b - 4 * Real.pi)) / δ' := by
      simpa [k] using Nat.floor_le (div_nonneg (by linarith) hδ'.1.le)
    have hk_hi : (k : ℝ) * δ' ≤ y₀ - (b - 4 * Real.pi) + δ' := by
      have := (le_div_iff₀ hδ'.1).mp hk_le; linarith
    have hkq : 1 ≤ k * q := Nat.mul_pos hk_pos hq_pos
    refine ⟨k * q - 1, (k : ℤ) * m - 2, ?_⟩
    rw [Nat.cast_sub hkq, Nat.cast_mul, Nat.cast_one]
    have hcast2 : (((k : ℤ) * m - 2 : ℤ) : ℝ) = (k : ℝ) * (m : ℝ) - 2 := by push_cast; ring
    rw [hcast2, show α₀ + 2 * ((k : ℝ) * (q : ℝ) - 1) * θ - ((k : ℝ) * (m : ℝ) - 2) *
      (2 * Real.pi) = y₀ + (k : ℝ) * δ + 4 * Real.pi by dsimp only [y₀, δ]; ring]
    exact ⟨by linarith [hδ'.2], by linarith⟩
  · refine ⟨q - 1, m - 1, ?_⟩
    rw [Nat.cast_sub hq_pos, Nat.cast_one]
    have hcast2 : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; ring
    rw [hcast2, show α₀ + 2 * ((q : ℝ) - 1) * θ - ((m : ℝ) - 1) * (2 * Real.pi) =
      y₀ + δ + 2 * Real.pi by dsimp only [y₀, δ]; ring, hδ_zero]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · have hy_le : y₀ < a := by linarith [hy.2]
    set k : ℕ := Nat.floor ((a - y₀) / δ) + 1; have hk_pos : 1 ≤ k := Nat.succ_pos _
    have hk_lo : a - y₀ < (k : ℝ) * δ := by
      rw [← div_lt_iff₀ hδ_pos]; exact_mod_cast Nat.lt_floor_add_one ((a - y₀) / δ)
    have hk_le : (k : ℝ) - 1 ≤ (a - y₀) / δ := by
      simpa [k] using Nat.floor_le (div_nonneg (by linarith) hδ_pos.le)
    have hk_hi : (k : ℝ) * δ ≤ a - y₀ + δ := by have := (le_div_iff₀ hδ_pos).mp hk_le; linarith
    have hkq : 1 ≤ k * q := Nat.mul_pos hk_pos hq_pos
    refine ⟨k * q - 1, (k : ℤ) * m, ?_⟩
    rw [Nat.cast_sub hkq, Nat.cast_mul, Nat.cast_one]
    have hcast2 : (((k : ℤ) * m : ℤ) : ℝ) = (k : ℝ) * (m : ℝ) := by push_cast; ring
    rw [hcast2, show α₀ + 2 * ((k : ℝ) * (q : ℝ) - 1) * θ - (k : ℝ) * (m : ℝ) * (2 * Real.pi) =
      y₀ + (k : ℝ) * δ by dsimp only [y₀, δ]; ring]
    exact ⟨by linarith, by linarith [hδ_bd.2]⟩

private lemma LemonParams.iterate_small_mod_two_pi (p : LemonParams) {φ θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∀ k : ℕ, (∀ i ≤ k, p.billiardMap^[i] (.small φ θ) ∈ p.smallComponentInt) →
      ∃ φk : ℝ, ∃ m : ℤ, p.billiardMap^[k] (.small φ θ) = .small φk θ ∧
        φk ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ) ∧
        φk = φ + 2 * (k : ℝ) * θ - (m : ℝ) * (2 * Real.pi)
  | 0, h => ⟨φ, 0, rfl, ((p.mem_smallComponentInt_small φ θ).mp (h 0 le_rfl)).1, by ring⟩
  | k + 1, h => by
    obtain ⟨φk, m, hk, hφk, hmod⟩ :=
      p.iterate_small_mod_two_pi hθ k fun i hi => h i (Nat.le_succ_of_le hi)
    have hnext : p.billiardMap (.small φk θ) ∈ p.smallComponentInt := by
      rw [← hk, ← Function.iterate_succ_apply' p.billiardMap]; exact h (k + 1) le_rfl
    have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
    rcases lt_or_ge (φk + 2 * θ) (2 * Real.pi - p.ζ) with h1 | h1
    · rw [(p.billiardMap_small_shear hθc ⟨by linarith [hφk.1, hθ.1], h1.le⟩).1] at hnext
      refine ⟨φk + 2 * θ, m, ?_, ((p.mem_smallComponentInt_small _ _).mp hnext).1,
        by push_cast; linarith⟩
      rw [Function.iterate_succ_apply', hk,
        (p.billiardMap_small_shear hθc ⟨by linarith [hφk.1, hθ.1], h1.le⟩).1]
    · rcases lt_or_ge (2 * Real.pi + p.ζ) (φk + 2 * θ) with h2 | h2
      · have hwrap := (p.billiardMap_small_shear_wrap (φ := φk) (θ := θ) hθc
          ⟨by linarith, by linarith [hφk.2, hθ.2]⟩).1
        rw [hwrap] at hnext
        refine ⟨φk + 2 * θ - 2 * Real.pi, m + 1, ?_,
          ((p.mem_smallComponentInt_small _ _).mp hnext).1, by push_cast; linarith⟩
        rw [Function.iterate_succ_apply', hk, hwrap]
      · exfalso
        rcases eq_or_lt_of_le h1 with heq1 | hgt1
        · rw [p.billiardMap_small_of_le hθc (by linarith [p.hζ_pos, hφk.1, hθ.1])
            (by linarith [p.hζ_pos, heq1]) (p.exitTimeSmall_le_exitTimeLarge_of_mem_Icc hθc
              ⟨by linarith [hφk.1, hθ.1], heq1.ge⟩), ← heq1] at hnext
          exact lt_irrefl _ ((p.mem_smallComponentInt_small _ _).mp hnext).1.2
        · rcases eq_or_lt_of_le h2 with heq2 | hlt2
          · rw [p.billiardMap_small_sub_two_pi_of_le (φ := φk) (θ := θ) hθc
              (by linarith [p.hζ_pos, heq2]) (by linarith [p.hζ_lt, Real.pi_pos, heq2])
              (p.exitTimeSmall_le_exitTimeLarge_of_sub_two_pi_mem_Icc (φ := φk) (θ := θ) hθc
                ⟨by linarith [p.hζ_pos, heq2], by linarith [p.hζ_lt, Real.pi_pos, heq2]⟩),
              show φk + 2 * θ - 2 * Real.pi = p.ζ by linarith] at hnext
            exact lt_irrefl _ ((p.mem_smallComponentInt_small _ _).mp hnext).1.1
          · obtain ⟨_, _, hmap, _⟩ := p.billiardMap_small_eq_large hφk hθ ⟨hgt1, hlt2⟩
            rw [hmap] at hnext; exact (p.mem_smallComponentInt_large _ _).mp hnext

private lemma LemonParams.iterate_large_mod_two_pi (p : LemonParams) {Φ θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ∀ k : ℕ, (∀ i ≤ k, p.billiardMap^[i] (.large Φ θ) ∈ p.largeComponentInt) →
      ∃ Φk : ℝ, ∃ m : ℤ, p.billiardMap^[k] (.large Φ θ) = .large Φk θ ∧
        Φk ∈ Set.Ioo (-p.ς) p.ς ∧ Φk = Φ + 2 * (k : ℝ) * θ - (m : ℝ) * (2 * Real.pi)
  | 0, h => ⟨Φ, 0, rfl, ((p.mem_largeComponentInt_large Φ θ).mp (h 0 le_rfl)).1, by ring⟩
  | k + 1, h => by
    obtain ⟨Φk, m, hk, hΦk, hmod⟩ :=
      p.iterate_large_mod_two_pi hθ k fun i hi => h i (Nat.le_succ_of_le hi)
    have hnext : p.billiardMap (.large Φk θ) ∈ p.largeComponentInt := by
      rw [← hk, ← Function.iterate_succ_apply' p.billiardMap]; exact h (k + 1) le_rfl
    have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
    rcases lt_or_ge (Φk + 2 * θ) p.ς with h1 | h1
    · rw [(p.billiardMap_large_shear (Φ := Φk) (θ := θ) hθc
        ⟨by linarith [hΦk.1, hθ.1], h1⟩).1] at hnext
      refine ⟨Φk + 2 * θ, m, ?_, ((p.mem_largeComponentInt_large _ _).mp hnext).1,
        by push_cast; linarith⟩
      rw [Function.iterate_succ_apply', hk,
        (p.billiardMap_large_shear (Φ := Φk) (θ := θ) hθc ⟨by linarith [hΦk.1, hθ.1], h1⟩).1]
    · rcases lt_or_ge (2 * Real.pi - p.ς) (Φk + 2 * θ) with h2 | h2
      · have hwrap := (p.billiardMap_large_shear_wrap (Φ := Φk) (θ := θ) hθc
          ⟨by linarith, by linarith [hΦk.2, hθ.2]⟩).1
        rw [hwrap] at hnext
        refine ⟨Φk + 2 * θ - 2 * Real.pi, m + 1, ?_,
          ((p.mem_largeComponentInt_large _ _).mp hnext).1, by push_cast; linarith⟩
        rw [Function.iterate_succ_apply', hk, hwrap]
      · exfalso
        have hle : p.exitTimeSmall (p.gammaLarge Φk) (billiardVel Φk θ) ≤
            p.exitTimeLarge (p.gammaLarge Φk) (billiardVel Φk θ) := by
          rcases eq_or_lt_of_le h1 with heq1 | hgt1
          · have hpt := p.gammaLarge_add_flight Φk θ
            have ht0 : 0 ≤ 2 * p.R * Real.sin θ :=
              mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθc)
            have hqr : planarNormSq ((p.gammaLarge Φk).1 - 0, (p.gammaLarge Φk).2 - 0) <
                p.r ^ 2 := by simpa using p.planarNormSq_gammaLarge_lt_r_sq hΦk
            rw [p.exitTimeLarge_gammaLarge Φk hθc, LemonParams.exitTimeSmall_def,
              billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φk θ) hqr ht0
                (by simp only [sub_zero]; rw [hpt, ← heq1]
                    exact p.planarNormSq_gammaLarge_eq_r_sq_of_ς)]
          · rcases eq_or_lt_of_le h2 with heq2 | hlt2
            · have hpt := p.gammaLarge_add_flight Φk θ
              have ht0 : 0 ≤ 2 * p.R * Real.sin θ :=
                mul_nonneg (mul_pos two_pos p.R_pos).le (Real.sin_nonneg_of_mem_Icc hθc)
              have hqr : planarNormSq ((p.gammaLarge Φk).1 - 0, (p.gammaLarge Φk).2 - 0) <
                  p.r ^ 2 := by simpa using p.planarNormSq_gammaLarge_lt_r_sq hΦk
              rw [p.exitTimeLarge_gammaLarge Φk hθc, LemonParams.exitTimeSmall_def,
                billiardExitTimeCircle_eq_of_normSq_eq (planarNormSq_billiardVel Φk θ) hqr ht0
                  (by simp only [sub_zero]; rw [hpt, heq2,
                        ← p.gammaLarge_sub_two_pi (2 * Real.pi - p.ς),
                        show (2 * Real.pi - p.ς) - 2 * Real.pi = -p.ς by ring]
                      exact p.planarNormSq_gammaLarge_eq_r_sq_of_neg_ς)]
            · exact ((p.exitTimeSmall_lt_exitTimeLarge_large_iff hΦk hθc).mpr ⟨hgt1, hlt2⟩).le
        rw [LemonParams.billiardMap_def] at hnext; dsimp only at hnext
        rw [LemonParams.pos_large, LemonParams.vel_large, ite_eq_left_iff.mpr fun h => absurd hle h]
          at hnext
        exact (p.mem_largeComponentInt_small _ _).mp hnext

/-- Boundedness of the stay-time set on $\mathrm{int}\,M_r$ for incoming points
$x \in M_r^{\mathrm{in}}$. -/
theorem LemonParams.bddAbove_staySet_smallComponentInt_of_mem_incoming (p : LemonParams)
    {x : LemonPhase} (hx : x ∈ p.smallComponentInt)
    (hin : x ∈ p.billiardMap '' p.largeComponentInt) :
    BddAbove {k : ℕ | ∀ i ≤ k, p.billiardMap^[i] x ∈ p.smallComponentInt} := by
  obtain ⟨φ, θ, hx_eq, _, hθ, hψ⟩ := (p.mem_small_inter_billiardMap_image_large_iff x).mp ⟨hx, hin⟩
  subst hx_eq
  obtain ⟨j, m', hj⟩ := exists_add_two_mul_nat_mul_sub_int_two_pi_mem_Ioo
    (α₀ := φ) (θ := θ) (a := 2 * Real.pi - p.ζ) (b := 2 * Real.pi + p.ζ) hθ.1 hθ.2
    (by linarith [p.hζ_pos]) (by linarith [p.hζ_lt, Real.pi_pos])
    ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  refine ⟨j, fun k hk => ?_⟩; by_contra hgt; push Not at hgt
  obtain ⟨φj, m, _, hφj, hmod⟩ := p.iterate_small_mod_two_pi hθ j fun i hi => hk i (hi.trans hgt.le)
  have hdiff : ((m' - m : ℤ) : ℝ) * (2 * Real.pi) =
      φj - (φ + 2 * (j : ℝ) * θ - (m' : ℝ) * (2 * Real.pi)) := by push_cast; linarith [hmod]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm1 : (-1 : ℝ) < (m' - m : ℤ) := by nlinarith [hφj.1, hj.2]
  have hm2 : ((m' - m : ℤ) : ℝ) < 0 := by nlinarith [hφj.2, hj.1]
  have : (-1 : ℤ) < m' - m ∧ m' - m < 0 := ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
  omega

/-- Boundedness of the stay-time set on $\mathrm{int}\,M_R$ for incoming points
$x \in M_R^{\mathrm{in}}$. -/
theorem LemonParams.bddAbove_staySet_largeComponentInt_of_mem_incoming (p : LemonParams)
    {x : LemonPhase} (hx : x ∈ p.largeComponentInt)
    (hin : x ∈ p.billiardMap '' p.smallComponentInt) :
    BddAbove {k : ℕ | ∀ i ≤ k, p.billiardMap^[i] x ∈ p.largeComponentInt} := by
  obtain ⟨Φ, θ, hx_eq, _, hθ, hψ⟩ := (p.mem_large_inter_billiardMap_image_small_iff x).mp ⟨hx, hin⟩
  subst hx_eq
  obtain ⟨j, m', hj⟩ := exists_add_two_mul_nat_mul_sub_int_two_pi_mem_Ioo
    (α₀ := Φ) (θ := θ) (a := p.ς) (b := 2 * Real.pi - p.ς) hθ.1 hθ.2
    (by linarith [p.ς_lt_pi_div_two, Real.pi_pos]) (by linarith [p.ς_pos])
    ⟨by linarith [hψ.1], by linarith [hψ.2]⟩
  refine ⟨j, fun k hk => ?_⟩; by_contra hgt; push Not at hgt
  obtain ⟨Φj, m, _, hΦj, hmod⟩ := p.iterate_large_mod_two_pi hθ j fun i hi => hk i (hi.trans hgt.le)
  have hdiff : ((m' - m : ℤ) : ℝ) * (2 * Real.pi) =
      Φj - (Φ + 2 * (j : ℝ) * θ - (m' : ℝ) * (2 * Real.pi)) := by push_cast; linarith [hmod]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hm1 : (-1 : ℝ) < (m' - m : ℤ) := by nlinarith [hΦj.1, hj.2]
  have hm2 : ((m' - m : ℤ) : ℝ) < 0 := by nlinarith [hΦj.2, hj.1]
  have : (-1 : ℤ) < m' - m ∧ m' - m < 0 := ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
  omega

/-- Exact forward shear formula along consecutive small-arc hits before reaching $2\pi - \zeta$. -/
theorem LemonParams.iterate_billiardMap_small_of_lt (p : LemonParams) {φ θ : ℝ} {n : ℕ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hlo : p.ζ < φ) (hhi : φ + 2 * (n : ℝ) * θ < 2 * Real.pi - p.ζ) :
    ∀ k ≤ n, p.billiardMap^[k] (.small φ θ) = .small (φ + 2 * (k : ℝ) * θ) θ
  | 0, _ => by simp
  | k + 1, hk => by
    have hk0 : 0 ≤ (k + 1 : ℝ) * θ := mul_nonneg (by positivity) hθ.1
    have hkn : ((k + 1 : ℕ) : ℝ) * θ ≤ (n : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hθ.1
    have ih := p.iterate_billiardMap_small_of_lt hθ hlo hhi k (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', ih, (p.billiardMap_small_shear
      (φ := φ + 2 * (k : ℝ) * θ) (θ := θ) hθ
      ⟨by push_cast at hkn; linarith, by push_cast at hkn; linarith⟩).1]
    push_cast; ring_nf

/-- Wrapped forward shear along consecutive small-arc hits retreating from $2\pi - \zeta$. -/
theorem LemonParams.iterate_billiardMap_small_wrap_of_gt (p : LemonParams) {φ θ : ℝ} {n : ℕ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hhi : φ < 2 * Real.pi - p.ζ)
    (hlo : p.ζ < φ - 2 * (n : ℝ) * (Real.pi - θ)) :
    ∀ k ≤ n, p.billiardMap^[k] (.small φ θ) = .small (φ - 2 * (k : ℝ) * (Real.pi - θ)) θ
  | 0, _ => by simp
  | k + 1, hk => by
    have hpiθ : 0 ≤ Real.pi - θ := sub_nonneg.mpr hθ.2
    have hkn : ((k + 1 : ℕ) : ℝ) * (Real.pi - θ) ≤ (n : ℝ) * (Real.pi - θ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hpiθ
    have hk0 : 0 ≤ (k : ℝ) * (Real.pi - θ) := mul_nonneg (Nat.cast_nonneg k) hpiθ
    have ih := p.iterate_billiardMap_small_wrap_of_gt hθ hhi hlo k (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', ih]
    have hwrap := (p.billiardMap_small_shear_wrap (φ := φ - 2 * (k : ℝ) * (Real.pi - θ)) (θ := θ)
      hθ ⟨by push_cast at hkn; linarith, by push_cast at hkn; linarith⟩).1
    rw [hwrap, show φ - 2 * (k : ℝ) * (Real.pi - θ) + 2 * θ - 2 * Real.pi =
      φ - 2 * ((k + 1 : ℕ) : ℝ) * (Real.pi - θ) by push_cast; ring]

/-- Exact stay-count characterization on $\mathrm{int}\,M_r$ in the non-wrapping regime. -/
theorem LemonParams.subsequentCount_small_eq_of_mem (p : LemonParams) {φ θ : ℝ} {n : ℕ}
    (hφ : φ ∈ Set.Ioo p.ζ (2 * Real.pi - p.ζ)) (hθ : θ ∈ Set.Ioo 0 Real.pi)
    (hlt : φ + 2 * (n : ℝ) * θ < 2 * Real.pi - p.ζ)
    (hnext : φ + 2 * ((n : ℝ) + 1) * θ ∈ Set.Icc (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    subsequentCount p.billiardMap p.smallComponentInt (.small φ θ) = n := by
  have hθc : θ ∈ Set.Icc 0 Real.pi := ⟨hθ.1.le, hθ.2.le⟩
  have hn0 : 0 ≤ (n : ℝ) * θ := mul_nonneg (Nat.cast_nonneg n) hθ.1.le
  have hstay : ∀ k ≤ n, p.billiardMap^[k] (.small φ θ) ∈ p.smallComponentInt := fun k hk => by
    have hk0 : 0 ≤ (k : ℝ) * θ := mul_nonneg (Nat.cast_nonneg k) hθ.1.le
    have hkn : (k : ℝ) * θ ≤ (n : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hθ.1.le
    rw [p.iterate_billiardMap_small_of_lt hθc hφ.1 hlt k hk, p.mem_smallComponentInt_small]
    exact ⟨⟨by linarith [hφ.1], by linarith⟩, hθ⟩
  have hexit : p.billiardMap^[n + 1] (.small φ θ) ∉ p.smallComponentInt := by
    rw [Function.iterate_succ_apply', p.iterate_billiardMap_small_of_lt hθc hφ.1 hlt n le_rfl]
    rcases eq_or_lt_of_le hnext.1 with h1 | h1
    · rw [p.billiardMap_small_of_le hθc (by linarith [p.hζ_pos, hφ.1]) (by linarith [p.hζ_pos, h1])
        (p.exitTimeSmall_le_exitTimeLarge_of_mem_Icc hθc ⟨by linarith [hφ.1], by linarith⟩)]
      simp [p.mem_smallComponentInt_small, show φ + 2 * (n : ℝ) * θ + 2 * θ =
        2 * Real.pi - p.ζ by linarith]
    · rcases eq_or_lt_of_le hnext.2 with h2 | h2
      · rw [p.billiardMap_small_sub_two_pi_of_le (φ := φ + 2 * (n : ℝ) * θ) (θ := θ) hθc
          (by linarith) (by linarith [p.hζ_lt, Real.pi_pos])
          (p.exitTimeSmall_le_exitTimeLarge_of_sub_two_pi_mem_Icc (φ := φ + 2 * (n : ℝ) * θ)
            (θ := θ) hθc ⟨by linarith, by linarith [p.hζ_lt, Real.pi_pos]⟩)]
        simp [p.mem_smallComponentInt_small, show φ + 2 * (n : ℝ) * θ + 2 * θ - 2 * Real.pi =
          p.ζ by linarith]
      · obtain ⟨_, _, hmap, _⟩ := p.billiardMap_small_eq_large
          ⟨by linarith [hφ.1], hlt⟩ hθ ⟨by linarith, by linarith⟩
        rw [hmap]; simp [p.mem_smallComponentInt_large]
  exact subsequentCount_eq_of_mem_of_notMem hstay hexit

/-- Lower bound on `subsequentCount` from non-wrapping forward shear. -/
theorem LemonParams.subsequentCount_small_ge_of_lt (p : LemonParams) {φ θ : ℝ} {n : ℕ}
    (hbdd : BddAbove {k : ℕ | ∀ i ≤ k, p.billiardMap^[i] (.small φ θ) ∈ p.smallComponentInt})
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hlo : p.ζ < φ)
    (hhi : φ + 2 * (n : ℝ) * θ < 2 * Real.pi - p.ζ) :
    n ≤ subsequentCount p.billiardMap p.smallComponentInt (.small φ θ) := by
  apply le_csSup hbdd; intro i hi
  have hi0 : 0 ≤ (i : ℝ) * θ := mul_nonneg (Nat.cast_nonneg i) hθ.1.le
  have hin : (i : ℝ) * θ ≤ (n : ℝ) * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hθ.1.le
  rw [p.iterate_billiardMap_small_of_lt ⟨hθ.1.le, hθ.2.le⟩ hlo hhi i hi,
    p.mem_smallComponentInt_small]
  exact ⟨⟨by linarith, by linarith⟩, hθ⟩

/-- Lower bound on `subsequentCount` from wrapped shear near $(2\pi - \zeta, \pi - \zeta)$. -/
theorem LemonParams.subsequentCount_small_ge_wrap_of_gt (p : LemonParams) {φ θ : ℝ} {n : ℕ}
    (hbdd : BddAbove {k : ℕ | ∀ i ≤ k, p.billiardMap^[i] (.small φ θ) ∈ p.smallComponentInt})
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hhi : φ < 2 * Real.pi - p.ζ)
    (hlo : p.ζ < φ - 2 * (n : ℝ) * (Real.pi - θ)) :
    n ≤ subsequentCount p.billiardMap p.smallComponentInt (.small φ θ) := by
  apply le_csSup hbdd; intro i hi
  have hpiθ : 0 ≤ Real.pi - θ := sub_nonneg.mpr hθ.2.le
  have hi0 : 0 ≤ (i : ℝ) * (Real.pi - θ) := mul_nonneg (Nat.cast_nonneg i) hpiθ
  have hin : (i : ℝ) * (Real.pi - θ) ≤ (n : ℝ) * (Real.pi - θ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hpiθ
  rw [p.iterate_billiardMap_small_wrap_of_gt ⟨hθ.1.le, hθ.2.le⟩ hhi hlo i hi,
    p.mem_smallComponentInt_small]
  exact ⟨⟨by linarith, by linarith⟩, hθ⟩

/-- Exact forward shear formula along consecutive large-arc hits before reaching $\varsigma$. -/
theorem LemonParams.iterate_billiardMap_large_of_lt (p : LemonParams) {Φ θ : ℝ} {n : ℕ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (hlo : -p.ς < Φ) (hhi : Φ + 2 * (n : ℝ) * θ < p.ς) :
    ∀ k ≤ n, p.billiardMap^[k] (.large Φ θ) = .large (Φ + 2 * (k : ℝ) * θ) θ
  | 0, _ => by simp
  | k + 1, hk => by
    have hk0 : 0 ≤ (k + 1 : ℝ) * θ := mul_nonneg (by positivity) hθ.1
    have hkn : ((k + 1 : ℕ) : ℝ) * θ ≤ (n : ℝ) * θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hθ.1
    have ih := p.iterate_billiardMap_large_of_lt hθ hlo hhi k (Nat.le_of_succ_le hk)
    rw [Function.iterate_succ_apply', ih, (p.billiardMap_large_shear
      (Φ := Φ + 2 * (k : ℝ) * θ) (θ := θ) hθ
      ⟨by push_cast at hkn; linarith, by push_cast at hkn; linarith⟩).1]
    push_cast; ring_nf

/-- Symmetry invariance of `subsequentCount` on `smallComponentInt` under $I \circ J$. -/
theorem LemonParams.subsequentCount_small_symI_symJ (p : LemonParams) {x : LemonPhase}
    (_hx : x ∈ p.smallComponentInt) :
    subsequentCount p.billiardMap p.smallComponentInt x.symI.symJ =
      subsequentCount p.billiardMap p.smallComponentInt x := by
  have hcomm : ∀ k : ℕ, (∀ i ≤ k, p.billiardMap^[i] x ∈ p.smallComponentInt) →
      p.billiardMap^[k] x.symI.symJ = (p.billiardMap^[k] x).symI.symJ := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih (fun i hi => hk i (Nat.le_succ_of_le hi)),
        p.billiardMap_symI_symJ_comm (Or.inl (hk k (Nat.le_succ _)))]
  have hinv : ∀ k : ℕ, (∀ i ≤ k, p.billiardMap^[i] x.symI.symJ ∈ p.smallComponentInt) →
      p.billiardMap^[k] x = (p.billiardMap^[k] x.symI.symJ).symI.symJ := by
    intro k hk; induction k with
    | zero => rw [Function.iterate_zero_apply, Function.iterate_zero_apply,
        LemonPhase.symI_symJ_comm x, LemonPhase.symI_symI, LemonPhase.symJ_symJ]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih (fun i hi => hk i (Nat.le_succ_of_le hi)),
        p.billiardMap_symI_symJ_comm (Or.inl (hk k (Nat.le_succ _)))]
  have hset : {k : ℕ | ∀ i ≤ k, p.billiardMap^[i] x.symI.symJ ∈ p.smallComponentInt} =
      {k : ℕ | ∀ i ≤ k, p.billiardMap^[i] x ∈ p.smallComponentInt} := by
    ext k; constructor
    · intro hk i hi
      rw [hinv i (fun j hj => hk j (hj.trans hi)), p.symJ_mem_smallComponentInt_iff,
        p.symI_mem_smallComponentInt_iff]; exact hk i hi
    · intro hk i hi
      rw [hcomm i (fun j hj => hk j (hj.trans hi)), p.symJ_mem_smallComponentInt_iff,
        p.symI_mem_smallComponentInt_iff]; exact hk i hi
  rw [subsequentCount_def, subsequentCount_def, hset]

/-- Exact linear combination identity for the degree-$n$ graded strip in $M_r^{\mathrm{in}}$. -/
theorem graded_strip_linear_combo (n : ℕ) (ζ φ θ : ℝ) :
    2 * (φ - ζ) + (θ - ζ) =
      5 * (Real.pi / ((n : ℝ) + 2) - ζ) +
        (4 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 2)) * (φ - 2 * θ + ζ) +
        5 / (2 * ((n : ℝ) + 2)) * (φ + 2 * ((n : ℝ) + 1) * θ - (2 * Real.pi - ζ)) := by
  have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- Cauchy-Schwarz Euclidean distance lower bound from $(\zeta, \zeta)$ on the degree-$n$ graded
strip of $M_r^{\mathrm{in}}$. -/
theorem LemonParams.planarNorm_sub_corner_gt_of_strip (p : LemonParams) (n : ℕ) {φ θ : ℝ}
    (hstrip : φ - 2 * θ ∈ Set.Ioo (-p.ζ) p.ζ)
    (hhi : φ + 2 * ((n : ℝ) + 1) * θ ∈ Set.Ioo (2 * Real.pi - p.ζ) (2 * Real.pi + p.ζ)) :
    Real.sqrt 5 * (Real.pi / ((n : ℝ) + 2) - p.ζ) < planarNorm (φ - p.ζ, θ - p.ζ) := by
  have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hc1 : 0 < (4 * (n : ℝ) + 3) / (2 * ((n : ℝ) + 2)) := by positivity
  have hc2 : 0 < 5 / (2 * ((n : ℝ) + 2)) := by positivity
  have hlin : 5 * (Real.pi / ((n : ℝ) + 2) - p.ζ) < 2 * (φ - p.ζ) + (θ - p.ζ) := by
    rw [graded_strip_linear_combo n p.ζ φ θ]
    nlinarith [mul_pos hc1 (by linarith [hstrip.1] : 0 < φ - 2 * θ + p.ζ),
      mul_pos hc2 (by linarith [hhi.1] : 0 < φ + 2 * ((n : ℝ) + 1) * θ - (2 * Real.pi - p.ζ))]
  have hcs : (2 * (φ - p.ζ) + (θ - p.ζ)) ^ 2 ≤ 5 * ((φ - p.ζ) ^ 2 + (θ - p.ζ) ^ 2) := by
    nlinarith [sq_nonneg ((φ - p.ζ) - 2 * (θ - p.ζ))]
  have hnorm_pos : 0 < planarNorm (φ - p.ζ, θ - p.ζ) := by
    rw [planarNorm_apply, Real.sqrt_pos]; by_contra hle; push Not at hle
    have hsq : (φ - p.ζ) ^ 2 + (θ - p.ζ) ^ 2 = 0 := le_antisymm hle (by positivity)
    have hφ : φ = p.ζ := by nlinarith [sq_nonneg (φ - p.ζ), sq_nonneg (θ - p.ζ)]
    have hθ : θ = p.ζ := by nlinarith [sq_nonneg (φ - p.ζ), sq_nonneg (θ - p.ζ)]
    linarith [hstrip.1]
  rcases le_or_gt (Real.pi / ((n : ℝ) + 2) - p.ζ) 0 with hnonpos | hpos
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 5) hnonpos) hnorm_pos
  · have hsq_lt : (Real.sqrt 5 * (Real.pi / ((n : ℝ) + 2) - p.ζ)) ^ 2 <
        planarNorm (φ - p.ζ, θ - p.ζ) ^ 2 := by
      rw [planarNorm_apply, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num)]
      have hsq1 : (5 * (Real.pi / ((n : ℝ) + 2) - p.ζ)) ^ 2 < (2 * (φ - p.ζ) + (θ - p.ζ)) ^ 2 :=
        sq_lt_sq' (by linarith) hlin
      linarith
    nlinarith [hsq_lt, mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) hpos, hnorm_pos]

/-- Sharp elementary bound $\arctan(1/3) < \pi / 8$. -/
theorem arctan_one_third_lt_pi_div_eight : Real.arctan (1 / 3 : ℝ) < Real.pi / 8 := by
  have hadd := Real.arctan_add (x := (1 / 3 : ℝ)) (y := (1 / 2 : ℝ)) (by norm_num)
  rw [show ((1 / 3 : ℝ) + 1 / 2) / (1 - 1 / 3 * (1 / 2)) = 1 by norm_num, Real.arctan_one] at hadd
  linarith [Real.arctan_strictMono (by norm_num : (1 / 3 : ℝ) < 1 / 2)]

/-- For $n \le 4$, $\zeta < \arctan(1/3)$, and $1700 r < R$, the bad-region radius
$4.5 \sqrt{r / R}$ is strictly smaller than $\sqrt{5} (\pi / (n + 2) - \zeta)$. -/
theorem LemonParams.deltaStar_lt_sqrt_five_mul_pi_div (p : LemonParams) {n : ℕ} (hn : n ≤ 4)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) :
    4.5 * Real.sqrt (p.r / p.R) < Real.sqrt 5 * (Real.pi / ((n : ℝ) + 2) - p.ζ) := by
  have hζ_lt : p.ζ < Real.pi / 8 := hζ.trans arctan_one_third_lt_pi_div_eight
  have hdiv : Real.pi / 6 ≤ Real.pi / ((n : ℝ) + 2) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 2)
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hgap : 0 < Real.pi / ((n : ℝ) + 2) - p.ζ := by linarith
  have hsq : (4.5 * Real.sqrt (p.r / p.R)) ^ 2 <
      (Real.sqrt 5 * (Real.pi / ((n : ℝ) + 2) - p.ζ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos p.hr p.R_pos).le, Real.sq_sqrt (by norm_num)]
    have hrR : p.r / p.R < 1 / 1700 := (div_lt_iff₀ p.R_pos).mpr (by linarith)
    have hgap_sq : (3.14 / 24 : ℝ) ^ 2 < (Real.pi / ((n : ℝ) + 2) - p.ζ) ^ 2 :=
      sq_lt_sq' (by linarith) (by linarith)
    nlinarith [hrR, hgap_sq]
  nlinarith [hsq, mul_nonneg (by norm_num : (0 : ℝ) ≤ 4.5) (Real.sqrt_nonneg (p.r / p.R)),
    mul_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) hgap]

/-- Disjointness of degree-$n$ incoming strips ($n \le 4$) from the $4.5 \sqrt{r / R}$
neighborhoods of both incoming corner grazing points $(\zeta, \zeta)$ and $(2\pi - \zeta, \pi -
\zeta)$. -/
theorem LemonParams.incoming_graded_disjoint_bad_nbhd (p : LemonParams) {n : ℕ} (hn : n ≤ 4)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {φ θ : ℝ}
    (hx : LemonPhase.small φ θ ∈ p.smallComponentInt)
    (hin : LemonPhase.small φ θ ∈ p.billiardMap '' p.largeComponentInt)
    (hcount : subsequentCount p.billiardMap p.smallComponentInt (.small φ θ) = n) :
    4.5 * Real.sqrt (p.r / p.R) ≤ planarNorm (φ - p.ζ, θ - p.ζ) ∧
      4.5 * Real.sqrt (p.r / p.R) ≤
        planarNorm (φ - (2 * Real.pi - p.ζ), θ - (Real.pi - p.ζ)) := by
  have hbdd := p.bddAbove_staySet_smallComponentInt_of_mem_incoming hx hin
  obtain ⟨_, _, heq, hφ, hθ, _⟩ := (p.mem_small_inter_billiardMap_image_large_iff _).mp ⟨hx, hin⟩
  obtain ⟨rfl, rfl⟩ := by simpa using heq
  set δ := 4.5 * Real.sqrt (p.r / p.R)
  have hδ0 : 0 ≤ δ := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hδ_lt : δ < 0.11 := by
    have hrR : p.r / p.R < 1 / 1700 := (div_lt_iff₀ p.R_pos).mpr (by linarith)
    have hsq : δ ^ 2 < 0.11 ^ 2 := by
      dsimp only [δ]; rw [mul_pow, Real.sq_sqrt (div_pos p.hr p.R_pos).le]; nlinarith
    nlinarith [hsq, hδ0]
  have hζ_lt : p.ζ < Real.pi / 8 := hζ.trans arctan_one_third_lt_pi_div_eight
  have hpi_hi := Real.pi_lt_d2; have hpi_lo := Real.pi_gt_d2
  have h11 : 11 * (p.ζ + δ) < 2 * Real.pi - p.ζ := by linarith
  have hn5 : ((n + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast Nat.succ_le_succ hn
  constructor
  · by_contra hlt; push Not at hlt
    have hlt_sq : planarNorm (φ - p.ζ, θ - p.ζ) ^ 2 < δ ^ 2 :=
      by nlinarith [hlt, planarNorm_nonneg (φ - p.ζ, θ - p.ζ), hδ0]
    have hsq1 : (φ - p.ζ) ^ 2 < δ ^ 2 := by
      have hle : (φ - p.ζ) ^ 2 ≤ planarNorm (φ - p.ζ, θ - p.ζ) ^ 2 := by
        rw [planarNorm_apply, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (θ - p.ζ)]
      linarith
    have hsq2 : (θ - p.ζ) ^ 2 < δ ^ 2 := by
      have hle : (θ - p.ζ) ^ 2 ≤ planarNorm (φ - p.ζ, θ - p.ζ) ^ 2 := by
        rw [planarNorm_apply, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (φ - p.ζ)]
      linarith
    have h1 : φ - p.ζ < δ := by nlinarith [hsq1, hδ0]
    have h2 : θ - p.ζ < δ := by nlinarith [hsq2, hδ0]
    have hmul : ((n + 1 : ℕ) : ℝ) * θ ≤ 5 * (p.ζ + δ) :=
      mul_le_mul hn5 (by linarith) hθ.1.le (by linarith [p.hζ_pos])
    have hge := p.subsequentCount_small_ge_of_lt hbdd hθ hφ.1 (by linarith)
    omega
  · by_contra hlt; push Not at hlt
    set a := φ - (2 * Real.pi - p.ζ); set b := θ - (Real.pi - p.ζ)
    have hlt_sq : planarNorm (a, b) ^ 2 < δ ^ 2 :=
      by nlinarith [hlt, planarNorm_nonneg (a, b), hδ0]
    have hsq1 : a ^ 2 < δ ^ 2 := by
      have hle : a ^ 2 ≤ planarNorm (a, b) ^ 2 := by
        rw [planarNorm_apply, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg b]
      linarith
    have hsq2 : b ^ 2 < δ ^ 2 := by
      have hle : b ^ 2 ≤ planarNorm (a, b) ^ 2 := by
        rw [planarNorm_apply, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg a]
      linarith
    have h1 : -a < δ := by nlinarith [hsq1, hδ0]
    have h2 : -b < δ := by nlinarith [hsq2, hδ0]
    have hmul : ((n + 1 : ℕ) : ℝ) * (Real.pi - θ) ≤ 5 * (p.ζ + δ) :=
      mul_le_mul hn5 (by linarith) (by linarith [hθ.2]) (by linarith [p.hζ_pos])
    have hge := p.subsequentCount_small_ge_wrap_of_gt hbdd hθ hφ.2 (by linarith)
    omega

/-- Disjointness of degree-$n$ outgoing strips ($n \le 4$) from the $4.5 \sqrt{r / R}$
neighborhoods of both outgoing corner grazing points $(2\pi - \zeta, \zeta)$ and $(\zeta, \pi -
\zeta)$. -/
theorem LemonParams.outgoing_graded_disjoint_bad_nbhd (p : LemonParams) {n : ℕ} (hn : n ≤ 4)
    (hζ : p.ζ < Real.arctan (1 / 3)) (hR : 1700 * p.r < p.R) {φ θ : ℝ}
    (hx : LemonPhase.small φ (Real.pi - θ) ∈ p.smallComponentInt)
    (hin : LemonPhase.small φ (Real.pi - θ) ∈ p.billiardMap '' p.largeComponentInt)
    (hcount :
      subsequentCount p.billiardMap p.smallComponentInt (.small φ (Real.pi - θ)) = n) :
    4.5 * Real.sqrt (p.r / p.R) ≤ planarNorm (φ - (2 * Real.pi - p.ζ), θ - p.ζ) ∧
      4.5 * Real.sqrt (p.r / p.R) ≤ planarNorm (φ - p.ζ, θ - (Real.pi - p.ζ)) := by
  obtain ⟨hA, hB⟩ := p.incoming_graded_disjoint_bad_nbhd hn hζ hR hx hin hcount
  simp only [planarNorm_apply] at hA hB ⊢
  refine ⟨?_, ?_⟩
  · rwa [show (θ - p.ζ) ^ 2 = (Real.pi - θ - (Real.pi - p.ζ)) ^ 2 by ring]
  · rwa [show (θ - (Real.pi - p.ζ)) ^ 2 = (Real.pi - θ - p.ζ) ^ 2 by ring]

end StayTimeAndBadNeighborhoods

end Dynamics
