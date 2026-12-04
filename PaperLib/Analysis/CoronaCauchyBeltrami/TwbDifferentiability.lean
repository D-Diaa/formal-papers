module

public import PaperLib.Analysis.CoronaCauchyBeltrami.TwbBlowup

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.UniformSpace.Cauchy

/-!
# Teichmüller–Wittich–Belinskii Complex Differentiability Along the Real Axis

Building on the TWB annulus distortion estimates (`TwbAnnulus`) and blow-up circle coherence
(`TwbBlowup`), this module proves that every compactly supported `k`-Beltrami solution
`ρ : ℂ ≃ₜ ℂ` conformal at `∞` with uniform TWB real-axis integrability is complex-differentiable
with nonvanishing derivative at every real point `t ∈ ℝ`:
1. `exists_tendsto_re_sub_id`: `u ↦ (F u).re - u` converges to a finite limit `logA` as `u → -∞`.
2. `exists_tendsto_im`: Belinskii's tilted-spiral quadratic discriminant bound yields convergence of
   `u ↦ (F u).im` to a finite limit `α₀` as `u → -∞`.
3. `twb_differentiableAt_and_deriv_ne_zero`: `HasDerivAt ρ (Complex.exp (logA + α₀ * I)) t`,
   hence `DifferentiableAt ℂ ρ (t : ℂ) ∧ deriv ρ (t : ℂ) ≠ 0` for all `t : ℝ`.
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open Set Metric Filter MeasureTheory TopologicalSpace
open scoped ENNReal NNReal Real Topology

section CauchyLimits

private lemma exists_tendsto_atBot_of_cauchy {f : ℝ → ℝ}
    (hf : ∀ ε > 0, ∃ U : ℝ, ∀ u₁ ≤ U, ∀ u₂ ≤ U, |f u₁ - f u₂| < ε) :
    ∃ l : ℝ, Tendsto f atBot (𝓝 l) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
  obtain ⟨U, hU⟩ := hf ε hε
  refine ⟨f '' Set.Iic U, Filter.image_mem_map (Filter.Iic_mem_atBot U), ?_⟩
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
  rw [Real.dist_eq]
  exact hU u₁ hu₁ u₂ hu₂

private lemma log_monodromy_zsmul {F : ℂ → ℂ}
    (hFper : ∀ ζ : ℂ, F (ζ + 2 * π * I) = F ζ + 2 * π * I) (n : ℤ) (ζ : ℂ) :
    F (ζ + (n : ℂ) * (2 * π * I)) = F ζ + (n : ℂ) * (2 * π * I) := by
  induction n using Int.induction_on generalizing ζ with
  | zero => simp
  | succ k ih =>
    have h1 : ζ + (((k : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) =
        (ζ + ((k : ℤ) : ℂ) * (2 * π * I)) + 2 * π * I := by
      push_cast; ring
    rw [h1, hFper, ih ζ]
    push_cast; ring
  | pred k ih =>
    have h1 : ζ + (((-(k : ℤ) - 1 : ℤ) : ℂ)) * (2 * π * I) + 2 * π * I =
        ζ + ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    have h2 := hFper (ζ + (((-(k : ℤ) - 1 : ℤ) : ℂ)) * (2 * π * I))
    rw [h1, ih ζ] at h2
    have h3 : ((-(k : ℤ) : ℤ) : ℂ) * (2 * π * I) - 2 * π * I =
        ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * π * I) := by
      push_cast; ring
    linear_combination -h2 + h3

/-- Global angular coherence: using `2πi`-monodromy, uniform circle coherence extends from
`θ ∈ [-π, π]` to all `φ : ℝ`. -/
lemma tendsto_log_circle_coherence_all {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    {F : ℂ → ℂ} (hFc : Continuous F)
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ ((t : ℂ) + Complex.exp ζ) - ρ (t : ℂ))
    (hFper : ∀ ζ : ℂ, F (ζ + 2 * π * I) = F ζ + 2 * π * I) :
    ∀ ε > 0, ∃ U : ℝ, ∀ u ≤ U, ∀ φ : ℝ,
      ‖F ((u : ℂ) + (φ : ℂ) * I) - F (u : ℂ) - (φ : ℂ) * I‖ < ε := by
  intro ε hε
  obtain ⟨U, hU⟩ := tendsto_log_circle_coherence hρ hTWB t hFc hFexp ε hε
  refine ⟨U, fun u hu φ ↦ ?_⟩
  set n : ℤ := Int.floor ((φ + π) / (2 * π))
  set θ : ℝ := φ - (n : ℝ) * (2 * π)
  have h2pi : 0 < 2 * π := by positivity
  have hθ : θ ∈ Set.Icc (-π) π := by
    have hle : (n : ℝ) ≤ (φ + π) / (2 * π) := Int.floor_le _
    have hlt : (φ + π) / (2 * π) < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (n : ℝ) * (2 * π) ≤ φ + π := (le_div_iff₀ h2pi).mp hle
    have h2 : φ + π < ((n : ℝ) + 1) * (2 * π) := (div_lt_iff₀ h2pi).mp hlt
    exact ⟨by linarith, by linarith⟩
  have hshift : (u : ℂ) + (φ : ℂ) * I =
      ((u : ℂ) + (θ : ℂ) * I) + (n : ℂ) * (2 * π * I) := by
    have hφ : φ = θ + (n : ℝ) * (2 * π) := by simp [θ]
    rw [hφ]
    push_cast
    ring
  have hdiff_eq : F ((u : ℂ) + (φ : ℂ) * I) - F (u : ℂ) - (φ : ℂ) * I =
      F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I := by
    rw [hshift, log_monodromy_zsmul hFper n]
    have hφ : φ = θ + (n : ℝ) * (2 * π) := by simp [θ]
    rw [hφ]
    push_cast
    ring
  rw [hdiff_eq]
  exact hU u hu θ hθ

private lemma re_log_between_circleMin_circleMax {ρ : ℂ ≃ₜ ℂ} {t : ℝ} {F : ℂ → ℂ}
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ ((t : ℂ) + Complex.exp ζ) - ρ (t : ℂ)) (u : ℝ) :
    Real.log (circleMin ρ (t : ℂ) (Real.exp u)) ≤ (F (u : ℂ)).re ∧
      (F (u : ℂ)).re ≤ Real.log (circleMax ρ (t : ℂ) (Real.exp u)) := by
  have hr : 0 < Real.exp u := Real.exp_pos u
  have hz_s : (t : ℂ) + Complex.exp (u : ℂ) ∈ Metric.sphere (t : ℂ) (Real.exp u) := by
    simp [Complex.norm_exp]
  have hnorm_eq : ‖ρ ((t : ℂ) + Complex.exp (u : ℂ)) - ρ (t : ℂ)‖ = Real.exp (F (u : ℂ)).re := by
    rw [← hFexp, Complex.norm_exp]
  have hm_pos : 0 < circleMin ρ (t : ℂ) (Real.exp u) := circleMin_pos ρ (t : ℂ) hr
  have hle1 : circleMin ρ (t : ℂ) (Real.exp u) ≤ Real.exp (F (u : ℂ)).re := by
    rw [← hnorm_eq]
    exact circleMin_le_of_mem_sphere ρ (t : ℂ) hz_s
  have hle2 : Real.exp (F (u : ℂ)).re ≤ circleMax ρ (t : ℂ) (Real.exp u) := by
    rw [← hnorm_eq]
    exact le_circleMax_of_mem_sphere ρ (t : ℂ) hz_s
  exact ⟨by simpa [Real.log_exp] using Real.log_le_log hm_pos hle1,
    by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle2⟩

/-- **Modulus convergence**: `u ↦ (F u).re - u` converges to a finite limit `logA` as `u → -∞`. -/
theorem exists_tendsto_re_sub_id {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    {F : ℂ → ℂ}
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ ((t : ℂ) + Complex.exp ζ) - ρ (t : ℂ)) :
    ∃ logA : ℝ, Tendsto (fun u : ℝ ↦ (F (u : ℂ)).re - u) atBot (𝓝 logA) := by
  have ⟨_, _, htwb⟩ := hTWB
  have hI_lim := tendsto_twbAnnulusIntegral_zero hρ.1.1 (htwb t).1
  have hcirc_lim := tendsto_log_circleMax_div_circleMin_zero hρ hTWB t
  refine exists_tendsto_atBot_of_cauchy fun ε hε ↦ ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := hI_lim (ε / 5) (by positivity)
  obtain ⟨U₁, hU₁⟩ :=
    Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp hcirc_lim) (ε / 5) (by positivity))
  refine ⟨min U₁ (Real.log δ), fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  have hpair : ∀ v₁ v₂ : ℝ, v₁ ≤ v₂ → v₁ ≤ min U₁ (Real.log δ) → v₂ ≤ min U₁ (Real.log δ) →
      |((F (v₂ : ℂ)).re - v₂) - ((F (v₁ : ℂ)).re - v₁)| < ε := by
    intro v₁ v₂ hv12 hv₁ hv₂
    set r₁ : ℝ := Real.exp v₁
    set r₂ : ℝ := Real.exp v₂
    have hr₁ : 0 < r₁ := Real.exp_pos v₁
    have hr₂ : 0 < r₂ := Real.exp_pos v₂
    have hr12 : r₁ ≤ r₂ := Real.exp_le_exp.mpr hv12
    have hr₂_le : r₂ ≤ δ := by
      have h1 : v₂ ≤ Real.log δ := le_trans hv₂ (min_le_right _ _)
      exact (Real.le_log_iff_exp_le hδ_pos).mp h1
    have hI_lt : twbAnnulusIntegral k μ (t : ℂ) r₁ r₂ < ε / 5 := hδ r₁ r₂ hr₁ hr12 hr₂_le
    have hη_lt : ∀ v : ℝ, v ≤ U₁ →
        Real.log (circleMax ρ (t : ℂ) (Real.exp v)) -
          Real.log (circleMin ρ (t : ℂ) (Real.exp v)) < ε / 5 := by
      intro v hv
      have h1 := hU₁ v hv
      have hm_pos := circleMin_pos ρ (t : ℂ) (Real.exp_pos v)
      have hM_ge := circleMin_le_circleMax ρ (t : ℂ) (Real.exp_pos v).le
      have hlog_nn : 0 ≤ Real.log (circleMax ρ (t : ℂ) (Real.exp v) /
          circleMin ρ (t : ℂ) (Real.exp v)) :=
        Real.log_nonneg ((one_le_div hm_pos).mpr hM_ge)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hlog_nn,
        Real.log_div (lt_of_lt_of_le hm_pos hM_ge).ne' hm_pos.ne'] at h1
      exact h1
    have hη₁ := hη_lt v₁ (le_trans hv₁ (min_le_left _ _))
    have hη₂ := hη_lt v₂ (le_trans hv₂ (min_le_left _ _))
    have hb₁ := re_log_between_circleMin_circleMax hFexp v₁
    have hb₂ := re_log_between_circleMin_circleMax hFexp v₂
    have hm₁_pos := circleMin_pos ρ (t : ℂ) hr₁
    have hM₁_pos := lt_of_lt_of_le hm₁_pos (circleMin_le_circleMax ρ (t : ℂ) hr₁.le)
    have hm₂_pos := circleMin_pos ρ (t : ℂ) hr₂
    have hM₂_pos := lt_of_lt_of_le hm₂_pos (circleMin_le_circleMax ρ (t : ℂ) hr₂.le)
    have hlb := twb_vertical_circle_lower_bound hρ (t : ℂ) hr₁ hr12
    have hub := twb_horizontal_ray_upper_bound hρ (t : ℂ) hr₁ hr12
    rw [Real.log_div hr₂.ne' hr₁.ne', Real.log_exp, Real.log_exp,
      Real.log_div hM₂_pos.ne' hm₁_pos.ne'] at hlb
    rw [Real.log_div hm₂_pos.ne' hM₁_pos.ne',
      Real.log_div hr₂.ne' hr₁.ne', Real.log_exp, Real.log_exp,
      Real.log_div hM₂_pos.ne' hm₂_pos.ne', Real.log_div hM₁_pos.ne' hm₁_pos.ne'] at hub
    rw [abs_lt]
    constructor <;> linarith
  rcases le_total u₁ u₂ with h12 | h21
  · rw [abs_sub_comm]; exact hpair u₁ u₂ h12 hu₁ hu₂
  · exact hpair u₂ u₁ h21 hu₂ hu₁

/-- Quadratic discriminant algebraic step for Belinskii's tilted spiral estimate:
if `√(D^2 + (lam * D + Δ)^2) ≤ √(1 + lam^2) * P` for all `lam : ℝ` with `0 < D < P`,
then `|Δ| ≤ 2 * (P - D)`. -/
private lemma abs_le_two_mul_sub_of_spiral_bound {D P Δ : ℝ} (hD : 0 < D) (hDP : D < P)
    (hbound : ∀ lam : ℝ, Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2) ≤ Real.sqrt (1 + lam ^ 2) * P) :
    |Δ| ≤ 2 * (P - D) := by
  have hP : 0 < P := hD.trans hDP
  set q : ℝ := P ^ 2 - D ^ 2
  have hq : 0 < q := by nlinarith
  set lam : ℝ := D * Δ / q
  have hsq : D ^ 2 + (lam * D + Δ) ^ 2 ≤ (1 + lam ^ 2) * P ^ 2 := by
    have h1 := hbound lam
    have h2 : (Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2)) ^ 2 ≤ (Real.sqrt (1 + lam ^ 2) * P) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)] at h2
    exact h2
  have hqlam : q * lam = D * Δ := mul_div_cancel₀ (D * Δ) hq.ne'
  have hquad : q * (q - Δ ^ 2) - (D * Δ) ^ 2 ≥ 0 := by
    have h1 : 0 ≤ q * ((1 + lam ^ 2) * P ^ 2 - (D ^ 2 + (lam * D + Δ) ^ 2)) :=
      mul_nonneg hq.le (sub_nonneg.mpr hsq)
    have hid : q * ((1 + lam ^ 2) * P ^ 2 - (D ^ 2 + (lam * D + Δ) ^ 2)) =
        (q * lam) ^ 2 - 2 * D * Δ * (q * lam) + q * (q - Δ ^ 2) := by
      simp only [q]; ring
    rw [hid, hqlam] at h1
    linarith
  have hPsq : (P * |Δ|) ^ 2 ≤ q ^ 2 := by
    have hid : q ^ 2 - (P * |Δ|) ^ 2 = q * (q - Δ ^ 2) - (D * Δ) ^ 2 := by
      rw [mul_pow, sq_abs]
      simp only [q]; ring
    linarith
  have hPabs : P * |Δ| ≤ q := by
    nlinarith [mul_nonneg hP.le (abs_nonneg Δ)]
  have hq_le : q ≤ 2 * P * (P - D) := by
    have hid : 2 * P * (P - D) - q = (P - D) ^ 2 := by simp only [q]; ring
    nlinarith [sq_nonneg (P - D)]
  have hfinal : P * |Δ| ≤ P * (2 * (P - D)) := by linarith
  exact le_of_mul_le_mul_left hfinal hP

/-- **Belinskii argument convergence**: `u ↦ (F u).im` converges to a finite limit `α₀` as
`u → -∞`. -/
theorem exists_tendsto_im {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ)
    {F : ℂ → ℂ} (hFc : Continuous F)
    (hFexp : ∀ ζ : ℂ, Complex.exp (F ζ) = ρ ((t : ℂ) + Complex.exp ζ) - ρ (t : ℂ))
    (hFper : ∀ ζ : ℂ, F (ζ + 2 * π * I) = F ζ + 2 * π * I) :
    ∃ α₀ : ℝ, Tendsto (fun u : ℝ ↦ (F (u : ℂ)).im) atBot (𝓝 α₀) := by
  have ⟨_, _, htwb⟩ := hTWB
  have hI_lim := tendsto_twbAnnulusIntegral_zero hρ.1.1 (htwb t).1
  have hcoh := tendsto_log_circle_coherence_all hρ hTWB t hFc hFexp hFper
  obtain ⟨logA, hre_lim⟩ := exists_tendsto_re_sub_id hρ hTWB t hFexp
  refine exists_tendsto_atBot_of_cauchy fun ε hε ↦ ?_
  set η₀ : ℝ := ε / 20
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := hI_lim η₀ hη₀
  obtain ⟨U₁, hU₁⟩ := hcoh η₀ hη₀
  obtain ⟨U₂, hU₂⟩ :=
    Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp hre_lim) (η₀ / 2) (by positivity))
  set U : ℝ := min (min U₁ U₂) (Real.log δ)
  have hpair : ∀ u₁ u₂ : ℝ, u₁ < u₂ → u₁ ≤ U → u₂ ≤ U →
      |(F (u₂ : ℂ)).im - (F (u₁ : ℂ)).im| < ε := by
    intro u₁ u₂ hu12 hu₁ hu₂
    have hu₁_U₁ : u₁ ≤ U₁ := le_trans hu₁ ((min_le_left _ _).trans (min_le_left _ _))
    have hu₂_U₁ : u₂ ≤ U₁ := le_trans hu₂ ((min_le_left _ _).trans (min_le_left _ _))
    have hu₁_U₂ : u₁ ≤ U₂ := le_trans hu₁ ((min_le_left _ _).trans (min_le_right _ _))
    have hu₂_U₂ : u₂ ≤ U₂ := le_trans hu₂ ((min_le_left _ _).trans (min_le_right _ _))
    have hu₂_δ : u₂ ≤ Real.log δ := le_trans hu₂ (min_le_right _ _)
    set r₁ : ℝ := Real.exp u₁
    set r₂ : ℝ := Real.exp u₂
    have hr₁ : 0 < r₁ := Real.exp_pos u₁
    have hr₂ : 0 < r₂ := Real.exp_pos u₂
    have hr12 : r₁ ≤ r₂ := Real.exp_le_exp.mpr hu12.le
    have hr₂_le : r₂ ≤ δ := (Real.le_log_iff_exp_le hδ_pos).mp hu₂_δ
    set D : ℝ := u₂ - u₁
    have hD : 0 < D := sub_pos.mpr hu12
    set Δ : ℝ := (F (u₂ : ℂ)).im - (F (u₁ : ℂ)).im
    have hre_diff : |((F (u₂ : ℂ)).re - u₂) - ((F (u₁ : ℂ)).re - u₁)| < η₀ := by
      have h1 := hU₂ u₁ hu₁_U₂
      have h2 := hU₂ u₂ hu₂_U₂
      rw [Real.dist_eq] at h1 h2
      have htri : |((F (u₂ : ℂ)).re - u₂) - ((F (u₁ : ℂ)).re - u₁)| ≤
          |((F (u₂ : ℂ)).re - u₂) - logA| + |((F (u₁ : ℂ)).re - u₁) - logA| := by
        have heq : ((F (u₂ : ℂ)).re - u₂) - ((F (u₁ : ℂ)).re - u₁) =
            (((F (u₂ : ℂ)).re - u₂) - logA) - (((F (u₁ : ℂ)).re - u₁) - logA) := by ring
        rw [heq]; exact abs_sub _ _
      linarith
    have hI_lt : twbAnnulusIntegral k μ (t : ℂ) r₁ r₂ < η₀ := hδ r₁ r₂ hr₁ hr12 hr₂_le
    have hI_nn : 0 ≤ twbAnnulusIntegral k μ (t : ℂ) r₁ r₂ :=
      twbAnnulusIntegral_nonneg hρ.1.1 μ (t : ℂ) r₁ r₂
    have hlogM_le : Real.log (circleMax ρ (t : ℂ) r₂ / circleMin ρ (t : ℂ) r₁) ≤ D + 3 * η₀ := by
      obtain ⟨z₁, hz₁_s, hz₁_eq⟩ := exists_mem_sphere_eq_circleMin ρ (t : ℂ) hr₁.le
      obtain ⟨z₂, hz₂_s, hz₂_eq⟩ := exists_mem_sphere_eq_circleMax ρ (t : ℂ) hr₂.le
      obtain ⟨θ₁, _, hz₁_cm⟩ := exists_angle_circleMap_eq hz₁_s
      obtain ⟨θ₂, _, hz₂_cm⟩ := exists_angle_circleMap_eq hz₂_s
      have hre1 : Real.log (circleMin ρ (t : ℂ) r₁) = (F ((u₁ : ℂ) + (θ₁ : ℂ) * I)).re := by
        rw [← hz₁_eq, ← hz₁_cm, circleMap, Complex.ofReal_exp, ← Complex.exp_add, ← hFexp,
          Complex.norm_exp, Real.log_exp]
      have hre2 : Real.log (circleMax ρ (t : ℂ) r₂) = (F ((u₂ : ℂ) + (θ₂ : ℂ) * I)).re := by
        rw [← hz₂_eq, ← hz₂_cm, circleMap, Complex.ofReal_exp, ← Complex.exp_add, ← hFexp,
          Complex.norm_exp, Real.log_exp]
      have hc1 : |(F ((u₁ : ℂ) + (θ₁ : ℂ) * I)).re - (F (u₁ : ℂ)).re| < η₀ := by
        have h := hU₁ u₁ hu₁_U₁ θ₁
        have hre_le := Complex.abs_re_le_norm
          (F ((u₁ : ℂ) + (θ₁ : ℂ) * I) - F (u₁ : ℂ) - (θ₁ : ℂ) * I)
        simpa using hre_le.trans_lt h
      have hc2 : |(F ((u₂ : ℂ) + (θ₂ : ℂ) * I)).re - (F (u₂ : ℂ)).re| < η₀ := by
        have h := hU₁ u₂ hu₂_U₁ θ₂
        have hre_le := Complex.abs_re_le_norm
          (F ((u₂ : ℂ) + (θ₂ : ℂ) * I) - F (u₂ : ℂ) - (θ₂ : ℂ) * I)
        simpa using hre_le.trans_lt h
      have hm₁_pos := circleMin_pos ρ (t : ℂ) hr₁
      have hM₂_pos := lt_of_lt_of_le (circleMin_pos ρ (t : ℂ) hr₂)
        (circleMin_le_circleMax ρ (t : ℂ) hr₂.le)
      rw [Real.log_div hM₂_pos.ne' hm₁_pos.ne', hre1, hre2]
      rw [abs_lt] at hc1 hc2 hre_diff
      linarith
    have hspiral_all : ∀ lam : ℝ,
        Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2) ≤ Real.sqrt (1 + lam ^ 2) * (D + 6 * η₀) := by
      intro lam
      have hsp := twb_tilted_spiral_bound hρ (t : ℂ) hr₁ hr12 hFc hFexp hFper lam
      rw [Real.log_exp, Real.log_exp, Real.log_div hr₂.ne' hr₁.ne', Real.log_exp, Real.log_exp]
        at hsp
      have hrhs_le : Real.sqrt ((D + twbAnnulusIntegral k μ (t : ℂ) r₁ r₂) *
          Real.log (circleMax ρ (t : ℂ) r₂ / circleMin ρ (t : ℂ) r₁)) ≤ D + 3 * η₀ := by
        have hprod : (D + twbAnnulusIntegral k μ (t : ℂ) r₁ r₂) *
            Real.log (circleMax ρ (t : ℂ) r₂ / circleMin ρ (t : ℂ) r₁) ≤ (D + 3 * η₀) ^ 2 := by
          nlinarith
        calc Real.sqrt ((D + twbAnnulusIntegral k μ (t : ℂ) r₁ r₂) *
              Real.log (circleMax ρ (t : ℂ) r₂ / circleMin ρ (t : ℂ) r₁))
            ≤ Real.sqrt ((D + 3 * η₀) ^ 2) := Real.sqrt_le_sqrt hprod
          _ = D + 3 * η₀ := Real.sqrt_sq (by linarith)
      have hpt_lb : ∀ θ : ℝ, Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2) - 3 * η₀ ≤
          ‖F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
            F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖ := by
        intro θ
        set A : ℂ := (D : ℂ) + ((lam * D + Δ : ℝ) : ℂ) * I
        set E₀ : ℂ := ((((F (u₂ : ℂ)).re - u₂) - ((F (u₁ : ℂ)).re - u₁) : ℝ) : ℂ)
        set E₂ : ℂ := F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) - F (u₂ : ℂ) -
          ((θ + lam * u₂ : ℝ) : ℂ) * I
        set E₁ : ℂ := F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I) - F (u₁ : ℂ) -
          ((θ + lam * u₁ : ℝ) : ℂ) * I
        have hid : F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
            F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I) = A + (E₀ + (E₂ - E₁)) := by
          have hF2 : F (u₂ : ℂ) = ((F (u₂ : ℂ)).re : ℂ) + ((F (u₂ : ℂ)).im : ℂ) * I :=
            (Complex.re_add_im _).symm
          have hF1 : F (u₁ : ℂ) = ((F (u₁ : ℂ)).re : ℂ) + ((F (u₁ : ℂ)).im : ℂ) * I :=
            (Complex.re_add_im _).symm
          simp only [A, E₀, E₂, E₁, D, Δ]
          push_cast
          linear_combination hF2 - hF1
        have hAnorm : ‖A‖ = Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2) := by
          have hsq : ‖A‖ ^ 2 = D ^ 2 + (lam * D + Δ) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp [A, sq]
          have := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _)] at this
        have hEnorm : ‖E₀ + (E₂ - E₁)‖ < 3 * η₀ := by
          have h0 : ‖E₀‖ < η₀ := by
            dsimp only [E₀]
            rwa [Complex.norm_real, Real.norm_eq_abs]
          have h2 : ‖E₂‖ < η₀ := hU₁ u₂ hu₂_U₁ (θ + lam * u₂)
          have h1 : ‖E₁‖ < η₀ := hU₁ u₁ hu₁_U₁ (θ + lam * u₁)
          calc ‖E₀ + (E₂ - E₁)‖
              ≤ ‖E₀‖ + ‖E₂ - E₁‖ := norm_add_le _ _
            _ ≤ ‖E₀‖ + (‖E₂‖ + ‖E₁‖) := by linarith [norm_sub_le E₂ E₁]
            _ < η₀ + (η₀ + η₀) := by linarith
            _ = 3 * η₀ := by ring
        have htri : ‖A‖ - ‖E₀ + (E₂ - E₁)‖ ≤ ‖A + (E₀ + (E₂ - E₁))‖ := by
          have h1 := norm_add_le (A + (E₀ + (E₂ - E₁))) (-(E₀ + (E₂ - E₁)))
          rw [add_neg_cancel_right, norm_neg] at h1
          linarith
        rw [hid]
        linarith
      have hcont : Continuous (fun θ : ℝ ↦
          ‖F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
            F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖) := by
        have hc2 : Continuous (fun θ : ℝ ↦ (u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) :=
          continuous_const.add ((Complex.continuous_ofReal.comp
            (continuous_id.add continuous_const)).mul continuous_const)
        have hc1 : Continuous (fun θ : ℝ ↦ (u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I) :=
          continuous_const.add ((Complex.continuous_ofReal.comp
            (continuous_id.add continuous_const)).mul continuous_const)
        exact ((hFc.comp hc2).sub (hFc.comp hc1)).norm
      have hpi : -π ≤ π := by linarith [Real.pi_pos]
      have hint_lb := intervalIntegral.integral_mono_on hpi
        (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable _ _)
        fun θ _ ↦ hpt_lb θ
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show π - -π = 2 * π by ring] at hint_lb
      have havg_lb : Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2) - 3 * η₀ ≤
          (2 * π)⁻¹ * ∫ θ in (-π)..π,
            ‖F ((u₂ : ℂ) + ((θ + lam * u₂ : ℝ) : ℂ) * I) -
              F ((u₁ : ℂ) + ((θ + lam * u₁ : ℝ) : ℂ) * I)‖ := by
        have h2pi_pos : 0 < 2 * π := by positivity
        have h1 := mul_le_mul_of_nonneg_left hint_lb (inv_nonneg.mpr h2pi_pos.le)
        rwa [← mul_assoc, inv_mul_cancel₀ h2pi_pos.ne', one_mul] at h1
      have hsqrt_ge1 : 1 ≤ Real.sqrt (1 + lam ^ 2) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + lam ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg lam])
      have hcomb : Real.sqrt (D ^ 2 + (lam * D + Δ) ^ 2) - 3 * η₀ ≤
          Real.sqrt (1 + lam ^ 2) * (D + 3 * η₀) :=
        havg_lb.trans (hsp.trans (mul_le_mul_of_nonneg_left hrhs_le (Real.sqrt_nonneg _)))
      nlinarith
    have hΔ_le := abs_le_two_mul_sub_of_spiral_bound hD (by linarith : D < D + 6 * η₀) hspiral_all
    have h12 : 2 * (D + 6 * η₀ - D) = 12 * η₀ := by ring
    have hη₀_def : η₀ = ε / 20 := rfl
    linarith
  refine ⟨U, fun u₁ hu₁ u₂ hu₂ ↦ ?_⟩
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · rw [abs_sub_comm]; exact hpair u₁ u₂ hlt hu₁ hu₂
  · simpa using hε
  · exact hpair u₂ u₁ hgt hu₂ hu₁

end CauchyLimits

section ComplexDifferentiability

/-- **TWB complex differentiability along `ℝ`**: at every `t ∈ ℝ`, `ρ` is complex-differentiable
with nonvanishing complex derivative `deriv ρ (t : ℂ) ≠ 0`. -/
theorem twb_differentiableAt_and_deriv_ne_zero {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) (hTWB : SatisfiesUniformTWB μ) (t : ℝ) :
    DifferentiableAt ℂ (ρ : ℂ → ℂ) (t : ℂ) ∧ deriv (ρ : ℂ → ℂ) (t : ℂ) ≠ 0 := by
  obtain ⟨F, hFc, hFexp, hFper⟩ := exists_continuous_log_exp_comp hρ (t : ℂ)
  obtain ⟨logA, hre_lim⟩ := exists_tendsto_re_sub_id hρ hTWB t hFexp
  obtain ⟨α₀, him_lim⟩ := exists_tendsto_im hρ hTWB t hFc hFexp hFper
  have hcoh := tendsto_log_circle_coherence hρ hTWB t hFc hFexp
  set L : ℂ := (logA : ℂ) + (α₀ : ℂ) * I
  set a : ℂ := Complex.exp L
  have ha_ne : a ≠ 0 := Complex.exp_ne_zero L
  have hhas : HasDerivAt (ρ : ℂ → ℂ) a (t : ℂ) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlog_tend : Tendsto (fun h : ℂ ↦
        F ((Real.log ‖h‖ : ℂ) + (Complex.arg h : ℂ) * I) -
          ((Real.log ‖h‖ : ℂ) + (Complex.arg h : ℂ) * I))
        (𝓝[≠] (0 : ℂ)) (𝓝 L) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨U₁, hU₁⟩ := hcoh (ε / 3) (by positivity)
      obtain ⟨U₂, hU₂⟩ :=
        Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp hre_lim) (ε / 3) (by positivity))
      obtain ⟨U₃, hU₃⟩ :=
        Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp him_lim) (ε / 3) (by positivity))
      set U : ℝ := min U₁ (min U₂ U₃)
      have hnorm_tend : Tendsto (fun h : ℂ ↦ Real.log ‖h‖) (𝓝[≠] (0 : ℂ)) atBot := by
        have h1 : Tendsto (fun h : ℂ ↦ ‖h‖) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℝ)) :=
          tendsto_nhdsWithin_iff.mpr ⟨(by
              simpa using ((continuous_norm (E := ℂ)).continuousAt (x := (0 : ℂ))).tendsto.mono_left
                nhdsWithin_le_nhds),
            eventually_nhdsWithin_of_forall fun h hh ↦ norm_ne_zero_iff.mpr hh⟩
        exact Real.tendsto_log_nhdsNE_zero.comp h1
      filter_upwards [hnorm_tend.eventually (Filter.Iic_mem_atBot U)] with h hu
      set u : ℝ := Real.log ‖h‖
      set θ : ℝ := Complex.arg h
      have hθ : θ ∈ Set.Icc (-π) π :=
        let hmem := Complex.arg_mem_Ioc h
        ⟨hmem.1.le, hmem.2⟩
      have hu₁ : u ≤ U₁ := le_trans hu (min_le_left _ _)
      have hu₂ : u ≤ U₂ := le_trans hu ((min_le_right _ _).trans (min_le_left _ _))
      have hu₃ : u ≤ U₃ := le_trans hu ((min_le_right _ _).trans (min_le_right _ _))
      have h1 := hU₁ u hu₁ θ hθ
      have h2 := hU₂ u hu₂
      have h3 := hU₃ u hu₃
      rw [Real.dist_eq] at h2 h3
      rw [dist_eq_norm]
      have hid : F ((u : ℂ) + (θ : ℂ) * I) - ((u : ℂ) + (θ : ℂ) * I) - L =
          (F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I) +
            (((F (u : ℂ)).re - u - logA : ℝ) : ℂ) +
            (((F (u : ℂ)).im - α₀ : ℝ) : ℂ) * I := by
        have hFu : F (u : ℂ) = ((F (u : ℂ)).re : ℂ) + ((F (u : ℂ)).im : ℂ) * I :=
          (Complex.re_add_im _).symm
        simp only [L]
        push_cast
        linear_combination hFu
      rw [hid]
      have htri1 := norm_add_le
        ((F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I) +
          (((F (u : ℂ)).re - u - logA : ℝ) : ℂ))
        ((((F (u : ℂ)).im - α₀ : ℝ) : ℂ) * I)
      have htri2 := norm_add_le
        (F ((u : ℂ) + (θ : ℂ) * I) - F (u : ℂ) - (θ : ℂ) * I)
        ((((F (u : ℂ)).re - u - logA : ℝ) : ℂ))
      have hn2 : ‖(((F (u : ℂ)).re - u - logA : ℝ) : ℂ)‖ = |(F (u : ℂ)).re - u - logA| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      have hn3 : ‖(((F (u : ℂ)).im - α₀ : ℝ) : ℂ) * I‖ = |(F (u : ℂ)).im - α₀| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hexp_tend : Tendsto (fun h : ℂ ↦
        Complex.exp (F ((Real.log ‖h‖ : ℂ) + (Complex.arg h : ℂ) * I) -
          ((Real.log ‖h‖ : ℂ) + (Complex.arg h : ℂ) * I)))
        (𝓝[≠] (0 : ℂ)) (𝓝 a) :=
      (Complex.continuous_exp.continuousAt.tendsto).comp hlog_tend
    refine hexp_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh
    have hlog_h : (Real.log ‖h‖ : ℂ) + (Complex.arg h : ℂ) * I = Complex.log h := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
    rw [hlog_h, Complex.exp_sub, hFexp, Complex.exp_log hh, smul_eq_mul, div_eq_inv_mul]
  exact ⟨hhas.differentiableAt, hhas.deriv.symm ▸ ha_ne⟩

end ComplexDifferentiability

end Complex
