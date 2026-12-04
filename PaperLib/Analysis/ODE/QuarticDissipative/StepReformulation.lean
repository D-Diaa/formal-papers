/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.QuarticDissipative.Flow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quartic Dissipative Scalar ODE: Monotonicity, Asymptotics, Trapping, and Step Reformulation

Monotonicity, asymptotic convergence, invariant trapping bounds, nonsingular finite-step
reformulation, and active/sharpness witnesses for the scalar quartic dissipative ODE
$$\frac{dT}{d\tau} = -K_4 T^4 - K_1 T + K_0 = -K_4 P(T), \qquad
  P(T) = T^4 + \frac{K_1}{K_4} T - \frac{K_0}{K_4},$$
for $K_4 > 0$, $K_0 > 0$ (including affine input $K_0 = K_0' + r \iota > 0$), and
$K_1 \in \mathbb{R}$, verified under standard Lean axioms:

1. **Monotonicity, asymptotics, and trapping**: strict antitonicity on `[0, ∞)` when
   `T₀ > s₁`, strict monotonicity on `[0, ∞)` when `-s₂ < T₀ < s₁`, strict monotonicity in the
   initial state `T₀ ∈ (-s₂, ∞)`, convergence `T(τ) → s₁` as `τ → +∞`, enclosure between `T₀`
   and `s₁`, trapping criteria `T(Δ) ≤ Tmax` and strict trapping `T(Δ) < Tmax`, and
   steady-state/fixed-point characterizations.
2. **Finite-step reformulation**: nonsingular finite-step exponent
   `ODE.quarticDissipativeExponentOfRoots` and `ODE.quarticDissipativeStepExponent` (`h₁`),
   the identity `log |(T - s₁)/(T₀ - s₁)| - h₁ = K₄ (s₁ + s₂) g₁ (Δ - τ(T))`, and exact
   equivalences `T(Δ) = T ↔ (T₀ - s₁) * exp h₁ = T - s₁`, including root-existential and
   `Fin N` trajectory forms.
3. **Active and sharpness witnesses**: concrete symmetric `(1, 0, 1)` and asymmetric
   `(1, 5, 6)`, `(1, -5, 6)` witnesses, finite-time blow-up below `-s₂`, and trapping boundary
   sharpness.

## Main declarations

* `ODE.strictAntiOn_quarticDissipativeSol_of_gt`,
  `ODE.strictMonoOn_quarticDissipativeSol_of_lt`,
  `ODE.strictMonoOn_quarticDissipativeSol_init`
* `ODE.tendsto_quarticDissipativeSol_atTop`, `ODE.tendsto_quarticDissipativeFlow_atTop`
* `ODE.quarticDissipativeSol_between`, `ODE.quarticDissipativeSol_le_of_le_of_posRoot_le`,
  `ODE.quarticDissipativeFlow_le_of_le_of_posRoot_le`,
  `ODE.quarticDissipativeFlow_le_of_le_of_rhs_le`, `ODE.quarticDissipativeSol_lt_of_lt`
* `ODE.quarticDissipativePosRoot_iff_steadyState`, `ODE.quarticDissipativeSol_fixed_iff`
* `ODE.quarticDissipativeExponentOfRoots`, `ODE.quarticDissipativeExponentOfRoots_def`,
  `ODE.quarticDissipativeExponentOfRoots_zero_self`
* `ODE.quarticDissipativeStepExponent`, `ODE.quarticDissipativeStepExponent_def`,
  `ODE.quarticDissipativeStepExponent_zero_self`
* `ODE.log_abs_div_sub_quarticDissipativeExponentOfRoots`,
  `ODE.log_abs_div_sub_quarticDissipativeStepExponent`
* `ODE.quarticDissipativeTime_eq_iff_stepEq`, `ODE.quarticDissipativeSol_eq_iff_stepEq`,
  `ODE.quarticDissipativeFlow_eq_iff_stepEq`,
  `ODE.quarticDissipativeFlow_eq_iff_exists_roots_stepEq`,
  `ODE.quarticDissipativeFlow_fin_trajectory_iff_stepEq`
* `ODE.quarticDissipative_symm_witness`, `ODE.quarticDissipative_asymm_pos_witness`,
  `ODE.quarticDissipative_asymm_neg_witness`,
  `ODE.not_exists_globalForward_quarticDissipativeODE_below_negRoot_witness`,
  `ODE.exists_not_trapped_quarticDissipativeFlow_sharpness`

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Monotonicity, Asymptotics, Trapping, and Step Reformulation -/

section AsymptoticsAndStep

/-- For `T₀ > s₁`, `τ ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ τ` is strictly decreasing on
`[0, ∞)`. -/
theorem strictAntiOn_quarticDissipativeSol_of_gt {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativePosRoot K₄ K₁ K₀ < T₀) :
    StrictAntiOn (quarticDissipativeSol K₄ K₁ K₀ T₀) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀ :=
    (quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
      ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hT₀)
  have h1 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_neg hT₀.ne' hτ₁
  have h2 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_neg hT₀.ne' hτ₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · rw [heq, h2] at h1; linarith
  · have := strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hT₀.ne' hT₀_neg
      (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hT₀ hτ₁).1
      (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hT₀ hτ₂).1 hlt'
    rw [h1, h2] at this; linarith

/-- For `-s₂ < T₀ < s₁`, `τ ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ τ` is strictly increasing on
`[0, ∞)`. -/
theorem strictMonoOn_quarticDissipativeSol_of_lt {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT₀_hi : T₀ < quarticDissipativePosRoot K₄ K₁ K₀) :
    StrictMonoOn (quarticDissipativeSol K₄ K₁ K₀ T₀) (Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have h1 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_lo hT₀_hi.ne hτ₁
  have h2 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀_lo hT₀_hi.ne hτ₂
  have hm1 := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀_lo hT₀_hi hτ₁
  have hm2 := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀_lo hT₀_hi hτ₂
  by_contra hle; push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt'
  · rw [heq, h1] at h2; linarith
  · have := strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hT₀_hi.ne hT₀_lo
      ⟨hT₀_lo.trans_le hm2.1, hm2.2⟩ ⟨hT₀_lo.trans_le hm1.1, hm1.2⟩ hlt'
    rw [h1, h2] at this; linarith

/-- Strict monotonicity in initial condition `T₀ ∈ (-s₂, ∞)` for fixed `τ ≥ 0`. -/
theorem strictMonoOn_quarticDissipativeSol_init {K₄ K₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hτ : 0 ≤ τ) :
    StrictMonoOn (fun T₀ : ℝ ↦ quarticDissipativeSol K₄ K₁ K₀ T₀ τ)
      (Ioi (quarticDissipativeNegRoot K₄ K₁ K₀)) := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  intro T₀ hT₀ T₀' hT₀' hlt
  dsimp only
  rcases lt_trichotomy T₀ s₁ with h₁_lt | rfl | h₁_gt
  · rcases lt_trichotomy T₀' s₁ with h₂_lt | rfl | h₂_gt
    · have h1 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ h₁_lt.ne hτ
      have h2 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀' h₂_lt.ne hτ
      have hm1 := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ h₁_lt hτ
      have hm2 := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀' h₂_lt hτ
      have hmono₁ := strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ h₁_lt.ne hT₀
      have hpos : 0 < quarticDissipativeTime K₄ K₁ K₀ T₀ T₀' := by
        simpa using hmono₁ ⟨hT₀, h₁_lt⟩ ⟨hT₀', h₂_lt⟩ hlt
      have hadd := quarticDissipativeTime_add hK₄ hK₀ K₁ h₁_lt.ne h₂_lt.ne hm2.2.ne
        hT₀ hT₀' (hT₀'.trans_le hm2.1)
      have hlt_time :
          quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ) <
          quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀' τ) := by
        linarith
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq | hbad
      · rw [heq] at hlt_time; exact lt_irrefl _ hlt_time
      · exact lt_irrefl _ ((hmono₁ ⟨hT₀'.trans_le hm2.1, hm2.2⟩
          ⟨hT₀.trans_le hm1.1, hm1.2⟩ hbad).trans hlt_time)
    · rw [quarticDissipativeSol_posRoot hK₄ hK₀]
      exact (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ h₁_lt hτ).2
    · exact (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ h₁_lt hτ).2.trans
        (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ h₂_gt hτ).1
  · rw [quarticDissipativeSol_posRoot hK₄ hK₀]
    exact (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hlt hτ).1
  · have h₂_gt := h₁_gt.trans hlt
    have h1 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ h₁_gt.ne' hτ
    have h2 := quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀' h₂_gt.ne' hτ
    have hm1 := (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ h₁_gt hτ).1
    have hm2 := (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ h₂_gt hτ).1
    have hanti₁ := strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ h₁_gt.ne' hT₀
    have hpos : 0 < quarticDissipativeTime K₄ K₁ K₀ T₀' T₀ := by
      simpa using
        strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ h₂_gt.ne' hT₀' h₁_gt h₂_gt hlt
    have hadd := quarticDissipativeTime_add hK₄ hK₀ K₁ h₂_gt.ne' h₁_gt.ne' hm2.ne' hT₀' hT₀
      ((quarticDissipativeNegRoot_neg hK₄ hK₀ K₁).trans
        ((quarticDissipativePosRoot_pos hK₄ hK₀ K₁).trans hm2))
    have hlt_time :
        quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀' τ) <
        quarticDissipativeTime K₄ K₁ K₀ T₀ (quarticDissipativeSol K₄ K₁ K₀ T₀ τ) := by
      linarith
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hbad
    · rw [heq] at hlt_time; exact lt_irrefl _ hlt_time
    · exact lt_irrefl _ ((hanti₁ hm2 hm1 hbad).trans hlt_time)

/-- Asymptotic convergence `T(τ) → s₁` as `τ → +∞` for every `T₀ > -s₂`. -/
theorem tendsto_quarticDissipativeSol_atTop {K₄ K₀ T₀ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) :
    Tendsto (quarticDissipativeSol K₄ K₁ K₀ T₀) atTop
      (𝓝 (quarticDissipativePosRoot K₄ K₁ K₀)) := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  rcases lt_trichotomy T₀ s₁ with hlt | rfl | hgt
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let Tε := max (s₁ - ε / 2) T₀
    have hTε_lo : quarticDissipativeNegRoot K₄ K₁ K₀ < Tε := hT₀.trans_le (le_max_right _ _)
    have hTε_hi : Tε < s₁ := max_lt (by linarith) hlt
    have hτε : 0 ≤ quarticDissipativeTime K₄ K₁ K₀ T₀ Tε := by
      simpa using (strictMonoOn_quarticDissipativeTime_Ioo hK₄ hK₀ K₁ hlt.ne hT₀).monotoneOn
        ⟨hT₀, hlt⟩ ⟨hTε_lo, hTε_hi⟩ (le_max_right _ _)
    refine ⟨quarticDissipativeTime K₄ K₁ K₀ T₀ Tε, fun τ hτ ↦ ?_⟩
    have hge := (strictMonoOn_quarticDissipativeSol_of_lt hK₄ hK₀ K₁ hT₀ hlt).monotoneOn
      hτε (hτε.trans hτ) hτ
    rw [(quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_lt hK₄ hK₀ K₁ hT₀ hlt hτε
      hTε_lo hTε_hi).mpr rfl] at hge
    have hsol_lt := (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ hlt (hτε.trans hτ)).2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_left (s₁ - ε / 2) T₀], by linarith⟩
  · have hfn : quarticDissipativeSol K₄ K₁ K₀ s₁ = fun _ ↦ s₁ := by
      ext τ; exact quarticDissipativeSol_posRoot hK₄ hK₀ K₁ τ
    rw [hfn]; exact tendsto_const_nhds
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    let Tε := min (s₁ + ε / 2) T₀
    have hTε_hi : s₁ < Tε := lt_min (by linarith) hgt
    have hτε : 0 ≤ quarticDissipativeTime K₄ K₁ K₀ T₀ Tε := by
      simpa using (strictAntiOn_quarticDissipativeTime_Ioi hK₄ hK₀ K₁ hgt.ne' hT₀).antitoneOn
        hTε_hi hgt (min_le_right _ _)
    refine ⟨quarticDissipativeTime K₄ K₁ K₀ T₀ Tε, fun τ hτ ↦ ?_⟩
    have hle := (strictAntiOn_quarticDissipativeSol_of_gt hK₄ hK₀ K₁ hgt).antitoneOn
      hτε (hτε.trans hτ) hτ
    rw [(quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_gt hK₄ hK₀ K₁ hgt hτε
      hTε_hi).mpr rfl] at hle
    have hsol_gt := (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hgt (hτε.trans hτ)).1
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [min_le_left (s₁ + ε / 2) T₀]⟩

/-- Asymptotic convergence `flow(Δ) → s₁` as `Δ → +∞`. -/
theorem tendsto_quarticDissipativeFlow_atTop {K₄ K₀' r T₀ ι : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) :
    Tendsto (fun Δ : ℝ ↦ quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι) atTop
      (𝓝 (quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι))) := by
  simpa only [quarticDissipativeFlow_def] using
    tendsto_quarticDissipativeSol_atTop hK₄ hK₀ K₁ hT₀

/-- Order enclosure between `T₀` and `s₁` for all `τ ≥ 0`. -/
theorem quarticDissipativeSol_between {K₄ K₀ T₀ τ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hτ : 0 ≤ τ) :
    min T₀ (quarticDissipativePosRoot K₄ K₁ K₀) ≤ quarticDissipativeSol K₄ K₁ K₀ T₀ τ ∧
      quarticDissipativeSol K₄ K₁ K₀ T₀ τ ≤ max T₀ (quarticDissipativePosRoot K₄ K₁ K₀) := by
  rcases lt_trichotomy T₀ (quarticDissipativePosRoot K₄ K₁ K₀) with hlt | rfl | hgt
  · obtain ⟨h1, h2⟩ := quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ hlt hτ
    exact ⟨(min_le_left _ _).trans h1, h2.le.trans (le_max_right _ _)⟩
  · rw [quarticDissipativeSol_posRoot hK₄ hK₀]; exact ⟨min_le_right _ _, le_max_right _ _⟩
  · obtain ⟨h1, h2⟩ := quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hgt hτ
    exact ⟨(min_le_right _ _).trans h1.le, h2.trans (le_max_left _ _)⟩

/-- Trapping: `T₀ ≤ Tmax` and `s₁ ≤ Tmax` imply `T(Δ) ≤ Tmax` for `Δ ≥ 0`. -/
theorem quarticDissipativeSol_le_of_le_of_posRoot_le {K₄ K₀ T₀ Δ Tmax : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (K₁ : ℝ) (hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hΔ : 0 ≤ Δ)
    (hT₀ : T₀ ≤ Tmax) (hs₁ : quarticDissipativePosRoot K₄ K₁ K₀ ≤ Tmax) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ Δ ≤ Tmax :=
  (quarticDissipativeSol_between hK₄ hK₀ K₁ hT₀_neg hΔ).2.trans (max_le hT₀ hs₁)

/-- Trapping for `ODE.quarticDissipativeFlow` in terms of `s₁ ≤ Tmax`. -/
theorem quarticDissipativeFlow_le_of_le_of_posRoot_le {K₄ K₀' r Δ T₀ ι Tmax : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀_neg : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) (hΔ : 0 ≤ Δ)
    (hT₀ : T₀ ≤ Tmax) (hs₁ : quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι) ≤ Tmax) :
    quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι ≤ Tmax := by
  rw [quarticDissipativeFlow_def]
  exact quarticDissipativeSol_le_of_le_of_posRoot_le hK₄ hK₀ K₁ hT₀_neg hΔ hT₀ hs₁

/-- Trapping for `ODE.quarticDissipativeFlow` in terms of
`K₀' + r * ι ≤ K₄ * Tmax^4 + K₁ * Tmax`. -/
theorem quarticDissipativeFlow_le_of_le_of_rhs_le {K₄ K₀' r Δ T₀ ι Tmax : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ) (hTmax : 0 ≤ Tmax)
    (hT₀_neg : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀) (hΔ : 0 ≤ Δ)
    (hT₀ : T₀ ≤ Tmax) (hrhs : K₀' + r * ι ≤ K₄ * Tmax ^ 4 + K₁ * Tmax) :
    quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι ≤ Tmax :=
  quarticDissipativeFlow_le_of_le_of_posRoot_le hK₄ hK₀ K₁ hT₀_neg hΔ hT₀
    ((quarticDissipativePosRoot_le_iff hK₄ hK₀ hTmax K₁).mpr hrhs)

/-- Strict upper-bound trapping for `Δ > 0`. -/
theorem quarticDissipativeSol_lt_of_lt {K₄ K₀ T₀ Δ Tmax : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀_neg : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hΔ : 0 < Δ)
    (hstrict : (T₀ < Tmax ∧ quarticDissipativePosRoot K₄ K₁ K₀ ≤ Tmax) ∨
      (T₀ ≤ Tmax ∧ quarticDissipativePosRoot K₄ K₁ K₀ < Tmax)) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ Δ < Tmax := by
  rcases lt_trichotomy T₀ (quarticDissipativePosRoot K₄ K₁ K₀) with hlt | rfl | hgt
  · have hmem := (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀_neg hlt hΔ.le).2
    rcases hstrict with ⟨_, hs₁⟩ | ⟨_, hs₁⟩ <;> linarith
  · rw [quarticDissipativeSol_posRoot hK₄ hK₀]
    rcases hstrict with ⟨hT₀, _⟩ | ⟨_, hs₁⟩ <;> linarith
  · have hlt0 := strictAntiOn_quarticDissipativeSol_of_gt hK₄ hK₀ K₁ hgt le_rfl hΔ.le hΔ
    rw [quarticDissipativeSol_zero hK₄ hK₀ K₁ hT₀_neg] at hlt0
    rcases hstrict with ⟨hT₀, _⟩ | ⟨hT₀, _⟩ <;> linarith

/-- Steady-state characterization: for `Tss > 0`, `Tss = s₁ ↔ K₄ * Tss^4 + K₁ * Tss = K₀`. -/
theorem quarticDissipativePosRoot_iff_steadyState {K₄ K₀ Tss : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (hTss : 0 < Tss) (K₁ : ℝ) :
    Tss = quarticDissipativePosRoot K₄ K₁ K₀ ↔ K₄ * Tss ^ 4 + K₁ * Tss = K₀ := by
  rw [← quarticDissipativePosRoot_eq_iff hK₄ hK₀ hTss K₁, eval_quarticDissipativePoly]
  have hid : K₄ * (Tss ^ 4 + K₁ / K₄ * Tss - K₀ / K₄) = K₄ * Tss ^ 4 + K₁ * Tss - K₀ := by
    field_simp [hK₄.ne']
  exact ⟨fun h ↦ by rw [h, mul_zero] at hid; linarith,
    fun h ↦ (mul_eq_zero.mp (by linarith)).resolve_left hK₄.ne'⟩

/-- Fixed-point characterization for `Δ > 0`: `T(Δ) = T₀ ↔ T₀ = s₁`. -/
theorem quarticDissipativeSol_fixed_iff {K₄ K₀ T₀ Δ : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀) (hΔ : 0 < Δ) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ Δ = T₀ ↔ T₀ = quarticDissipativePosRoot K₄ K₁ K₀ := by
  refine ⟨fun hfix ↦ ?_, fun heq ↦ by rw [heq, quarticDissipativeSol_posRoot hK₄ hK₀]⟩
  rcases lt_trichotomy T₀ (quarticDissipativePosRoot K₄ K₁ K₀) with hlt | heq | hgt
  · have hlt0 := strictMonoOn_quarticDissipativeSol_of_lt hK₄ hK₀ K₁ hT₀ hlt le_rfl hΔ.le hΔ
    rw [quarticDissipativeSol_zero hK₄ hK₀ K₁ hT₀] at hlt0; linarith
  · exact heq
  · have hlt0 := strictAntiOn_quarticDissipativeSol_of_gt hK₄ hK₀ K₁ hgt le_rfl hΔ.le hΔ
    rw [quarticDissipativeSol_zero hK₄ hK₀ K₁ hT₀] at hlt0; linarith

/-- Nonsingular finite-step exponent `h₁(Δ, s₁, s₂, T₀, T)` parameterized by roots
`(s₁, s₂)`. -/
def quarticDissipativeExponentOfRoots (K₄ Δ s₁ s₂ T₀ T : ℝ) : ℝ :=
  let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
  let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  (-K₄ * (s₁ + s₂) * g₁ * Δ) +
    (g₁ / g₂) * Real.log ((T + s₂) / (T₀ + s₂)) +
    ((s₁ + s₂) * p / g₂) *
      Real.log ((T ^ 2 - p * T + q) / (T₀ ^ 2 - p * T₀ + q)) +
    (4 * (s₁ + s₂) * s₁ * s₂ / (g₂ * Real.sqrt g₃)) *
      (Real.arctan ((2 * T - p) / Real.sqrt g₃) -
       Real.arctan ((2 * T₀ - p) / Real.sqrt g₃))

/-- Definitional unfolding of `ODE.quarticDissipativeExponentOfRoots`. -/
theorem quarticDissipativeExponentOfRoots_def (K₄ Δ s₁ s₂ T₀ T : ℝ) :
    quarticDissipativeExponentOfRoots K₄ Δ s₁ s₂ T₀ T =
      let p := s₂ - s₁; let q := s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2
      let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
      let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
      let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
      (-K₄ * (s₁ + s₂) * g₁ * Δ) +
        (g₁ / g₂) * Real.log ((T + s₂) / (T₀ + s₂)) +
        ((s₁ + s₂) * p / g₂) *
          Real.log ((T ^ 2 - p * T + q) / (T₀ ^ 2 - p * T₀ + q)) +
        (4 * (s₁ + s₂) * s₁ * s₂ / (g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * T - p) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - p) / Real.sqrt g₃)) := by rfl

/-- At `Δ = 0` and `T = T₀`, `ODE.quarticDissipativeExponentOfRoots` vanishes. -/
@[simp, grind =]
theorem quarticDissipativeExponentOfRoots_zero_self (K₄ s₁ s₂ T₀ : ℝ) :
    quarticDissipativeExponentOfRoots K₄ 0 s₁ s₂ T₀ T₀ = 0 := by
  rw [quarticDissipativeExponentOfRoots_def]
  have hlog : ∀ x : ℝ, Real.log (x / x) = 0 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx <;> simp [*]
  simp [hlog]

/-- Nonsingular finite-step exponent `h₁` associated to `(K₄, K₁, K₀, Δ, T₀, T)`. -/
def quarticDissipativeStepExponent (K₄ K₁ K₀ Δ T₀ T : ℝ) : ℝ :=
  quarticDissipativeExponentOfRoots K₄ Δ (quarticDissipativePosRoot K₄ K₁ K₀)
    (quarticDissipativeNegRootMag K₄ K₁ K₀) T₀ T

/-- Definitional unfolding of `ODE.quarticDissipativeStepExponent`. -/
theorem quarticDissipativeStepExponent_def (K₄ K₁ K₀ Δ T₀ T : ℝ) :
    quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T =
      quarticDissipativeExponentOfRoots K₄ Δ (quarticDissipativePosRoot K₄ K₁ K₀)
        (quarticDissipativeNegRootMag K₄ K₁ K₀) T₀ T := by rfl

/-- At `Δ = 0` and `T = T₀`, `ODE.quarticDissipativeStepExponent` vanishes. -/
@[simp, grind =]
theorem quarticDissipativeStepExponent_zero_self (K₄ K₁ K₀ T₀ : ℝ) :
    quarticDissipativeStepExponent K₄ K₁ K₀ 0 T₀ T₀ = 0 := by
  rw [quarticDissipativeStepExponent_def]
  exact quarticDissipativeExponentOfRoots_zero_self _ _ _ _

/-- Algebraic identity `log |(T - s₁)/(T₀ - s₁)| - h₁ = K₄ (s₁ + s₂) g₁ (Δ - τ(T))`. -/
theorem log_abs_div_sub_quarticDissipativeExponentOfRoots {K₄ s₁ s₂ : ℝ} (hK₄ : K₄ ≠ 0)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (Δ T₀ T : ℝ) :
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    Real.log |(T - s₁) / (T₀ - s₁)| - quarticDissipativeExponentOfRoots K₄ Δ s₁ s₂ T₀ T =
      K₄ * (s₁ + s₂) * g₁ * (Δ - quarticDissipativeTimeOfRoots K₄ s₁ s₂ T₀ T) := by
  dsimp only
  obtain ⟨-, hg₁, hg₂, hg₃, -, -, -⟩ := quarticDissipative_quad_pos_identities hs₁ hs₂
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
  let g₂ := s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  let g₃ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + 3 * s₂ ^ 2
  have hsum : s₁ + s₂ ≠ 0 := (add_pos hs₁ hs₂).ne'
  have hg₁_ne : g₁ ≠ 0 := hg₁.ne'
  have hg₂_ne : g₂ ≠ 0 := hg₂.ne'
  have hsqrt : Real.sqrt g₃ ≠ 0 := (Real.sqrt_pos.mpr hg₃).ne'
  rw [quarticDissipativeExponentOfRoots_def, quarticDissipativeTimeOfRoots_def]
  change Real.log |(T - s₁) / (T₀ - s₁)| -
      (-K₄ * (s₁ + s₂) * g₁ * Δ +
        (g₁ / g₂) * Real.log ((T + s₂) / (T₀ + s₂)) +
        ((s₁ + s₂) * (s₂ - s₁) / g₂) *
          Real.log ((T ^ 2 - (s₂ - s₁) * T + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2)) /
            (T₀ ^ 2 - (s₂ - s₁) * T₀ + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2))) +
        (4 * (s₁ + s₂) * s₁ * s₂ / (g₂ * Real.sqrt g₃)) *
          (Real.arctan ((2 * T - (s₂ - s₁)) / Real.sqrt g₃) -
           Real.arctan ((2 * T₀ - (s₂ - s₁)) / Real.sqrt g₃))) =
    K₄ * (s₁ + s₂) * g₁ * (Δ - (1 / K₄) * (
      -(1 / ((s₁ + s₂) * g₁)) * Real.log |(T - s₁) / (T₀ - s₁)| +
      (1 / ((s₁ + s₂) * g₂)) * Real.log ((T + s₂) / (T₀ + s₂)) +
      ((s₂ - s₁) / (g₁ * g₂)) *
        Real.log ((T ^ 2 - (s₂ - s₁) * T + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2)) /
          (T₀ ^ 2 - (s₂ - s₁) * T₀ + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2))) +
      (4 * s₁ * s₂ / (g₁ * g₂ * Real.sqrt g₃)) *
        (Real.arctan ((2 * T - (s₂ - s₁)) / Real.sqrt g₃) -
         Real.arctan ((2 * T₀ - (s₂ - s₁)) / Real.sqrt g₃))))
  set L₁ := Real.log |(T - s₁) / (T₀ - s₁)|
  set L₂ := Real.log ((T + s₂) / (T₀ + s₂))
  set L₃ := Real.log ((T ^ 2 - (s₂ - s₁) * T + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2)) /
    (T₀ ^ 2 - (s₂ - s₁) * T₀ + (s₁ ^ 2 - s₁ * s₂ + s₂ ^ 2)))
  set A := Real.arctan ((2 * T - (s₂ - s₁)) / Real.sqrt g₃) -
    Real.arctan ((2 * T₀ - (s₂ - s₁)) / Real.sqrt g₃)
  field_simp [hK₄, hsum, hg₁_ne, hg₂_ne, hsqrt]
  ring

/-- Algebraic identity `log |(T - s₁)/(T₀ - s₁)| - h₁ = K₄ (s₁ + s₂) g₁ (Δ - τ(T))`. -/
theorem log_abs_div_sub_quarticDissipativeStepExponent {K₄ K₀ : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀) (K₁ Δ T₀ T : ℝ) :
    let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
    let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
    let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
    Real.log |(T - s₁) / (T₀ - s₁)| - quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T =
      K₄ * (s₁ + s₂) * g₁ * (Δ - quarticDissipativeTime K₄ K₁ K₀ T₀ T) := by
  dsimp only
  rw [quarticDissipativeStepExponent_def, quarticDissipativeTime_def]
  exact log_abs_div_sub_quarticDissipativeExponentOfRoots hK₄.ne'
    (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
    (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁) Δ T₀ T

/-- Same-branch equivalence `τ(T) = Δ ↔ (T₀ - s₁) * exp h₁ = T - s₁`. -/
theorem quarticDissipativeTime_eq_iff_stepEq {K₄ K₀ Δ T₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : T₀ ≠ quarticDissipativePosRoot K₄ K₁ K₀)
    (hsame : 0 < (T - quarticDissipativePosRoot K₄ K₁ K₀) *
      (T₀ - quarticDissipativePosRoot K₄ K₁ K₀)) :
    quarticDissipativeTime K₄ K₁ K₀ T₀ T = Δ ↔
      (T₀ - quarticDissipativePosRoot K₄ K₁ K₀) *
          Real.exp (quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T) =
        T - quarticDissipativePosRoot K₄ K₁ K₀ := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  let s₂ := quarticDissipativeNegRootMag K₄ K₁ K₀
  let g₁ := 3 * s₁ ^ 2 - 2 * s₁ * s₂ + s₂ ^ 2
  change quarticDissipativeTime K₄ K₁ K₀ T₀ T = Δ ↔
    (T₀ - s₁) * Real.exp (quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T) = T - s₁
  obtain ⟨-, hg₁, -, -, -, -, -⟩ := quarticDissipative_quad_pos_identities
    (quarticDissipativePosRoot_pos hK₄ hK₀ K₁) (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁)
  have hfac : 0 < K₄ * (s₁ + s₂) * g₁ := mul_pos (mul_pos hK₄
    (add_pos (quarticDissipativePosRoot_pos hK₄ hK₀ K₁)
      (quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁))) hg₁
  have hdiv : 0 < (T - s₁) / (T₀ - s₁) := by
    rcases mul_pos_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2
  have hlog_id := log_abs_div_sub_quarticDissipativeStepExponent hK₄ hK₀ K₁ Δ T₀ T
  dsimp only at hlog_id
  rw [abs_of_pos hdiv] at hlog_id
  have hT₀ne : T₀ - s₁ ≠ 0 := sub_ne_zero.mpr hT₀
  refine ⟨fun heq ↦ ?_, fun hexp ↦ ?_⟩
  · have hlog : Real.log ((T - s₁) / (T₀ - s₁)) =
        quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T := by
      have : K₄ * (s₁ + s₂) * g₁ * (Δ - quarticDissipativeTime K₄ K₁ K₀ T₀ T) = 0 := by
        rw [heq, sub_self, mul_zero]
      linarith
    rw [← hlog, Real.exp_log hdiv]; field_simp [hT₀ne]
  · have hexp_eq : Real.exp (quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T) =
        (T - s₁) / (T₀ - s₁) := by field_simp [hT₀ne]; linarith
    have hlog : Real.log ((T - s₁) / (T₀ - s₁)) =
        quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T := by rw [← hexp_eq, Real.log_exp]
    have hprod : K₄ * (s₁ + s₂) * g₁ * (Δ - quarticDissipativeTime K₄ K₁ K₀ T₀ T) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hprod).resolve_left hfac.ne']

/-- Global finite-step equivalence: for all `T₀ > -s₂`, `T > -s₂`, and `Δ ≥ 0`,
`quarticDissipativeSol K₄ K₁ K₀ T₀ Δ = T ↔ (T₀ - s₁) * exp h₁ = T - s₁`. -/
theorem quarticDissipativeSol_eq_iff_stepEq {K₄ K₀ Δ T₀ T : ℝ} (hK₄ : 0 < K₄) (hK₀ : 0 < K₀)
    (K₁ : ℝ) (hT₀ : quarticDissipativeNegRoot K₄ K₁ K₀ < T₀)
    (hT : quarticDissipativeNegRoot K₄ K₁ K₀ < T) (hΔ : 0 ≤ Δ) :
    quarticDissipativeSol K₄ K₁ K₀ T₀ Δ = T ↔
      (T₀ - quarticDissipativePosRoot K₄ K₁ K₀) *
          Real.exp (quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T) =
        T - quarticDissipativePosRoot K₄ K₁ K₀ := by
  let s₁ := quarticDissipativePosRoot K₄ K₁ K₀
  rcases lt_trichotomy T₀ s₁ with hlt | rfl | hgt
  · refine ⟨?_, fun hstep ↦ ?_⟩
    · rintro rfl
      have hT_hi := (quarticDissipativeSol_mem_Ico_of_lt hK₄ hK₀ K₁ hT₀ hlt hΔ).2
      exact (quarticDissipativeTime_eq_iff_stepEq hK₄ hK₀ K₁ hlt.ne
        (mul_pos_of_neg_of_neg (sub_neg.mpr hT_hi) (sub_neg.mpr hlt))).mp
        (quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ hlt.ne hΔ)
    · have hT_hi : T < s₁ := by
        have := mul_neg_of_neg_of_pos (sub_neg.mpr hlt)
          (Real.exp_pos (quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T))
        linarith
      exact (quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_lt hK₄ hK₀ K₁ hT₀ hlt hΔ
        hT hT_hi).mpr ((quarticDissipativeTime_eq_iff_stepEq hK₄ hK₀ K₁ hlt.ne
        (mul_pos_of_neg_of_neg (sub_neg.mpr hT_hi) (sub_neg.mpr hlt))).mpr hstep)
  · rw [quarticDissipativeSol_posRoot hK₄ hK₀]
    dsimp only [s₁]
    exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp only [sub_self, zero_mul] at h; linarith⟩
  · refine ⟨?_, fun hstep ↦ ?_⟩
    · rintro rfl
      have hT_hi := (quarticDissipativeSol_mem_Ioc_of_gt hK₄ hK₀ K₁ hgt hΔ).1
      exact (quarticDissipativeTime_eq_iff_stepEq hK₄ hK₀ K₁ hgt.ne'
        (mul_pos (sub_pos.mpr hT_hi) (sub_pos.mpr hgt))).mp
        (quarticDissipativeTime_quarticDissipativeSol hK₄ hK₀ K₁ hT₀ hgt.ne' hΔ)
    · have hT_hi : s₁ < T := by
        have := mul_pos (sub_pos.mpr hgt)
          (Real.exp_pos (quarticDissipativeStepExponent K₄ K₁ K₀ Δ T₀ T))
        linarith
      exact (quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_gt hK₄ hK₀ K₁ hgt hΔ
        hT_hi).mpr ((quarticDissipativeTime_eq_iff_stepEq hK₄ hK₀ K₁ hgt.ne'
        (mul_pos (sub_pos.mpr hT_hi) (sub_pos.mpr hgt))).mpr hstep)

/-- Finite-step reformulation equivalence for `ODE.quarticDissipativeFlow`. -/
theorem quarticDissipativeFlow_eq_iff_stepEq {K₄ K₀' r Δ T₀ ι T : ℝ} (hK₄ : 0 < K₄)
    (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ)
    (hT₀ : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀)
    (hT : quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T) (hΔ : 0 ≤ Δ) :
    quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι = T ↔
      (T₀ - quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι)) *
          Real.exp (quarticDissipativeStepExponent K₄ K₁ (K₀' + r * ι) Δ T₀ T) =
        T - quarticDissipativePosRoot K₄ K₁ (K₀' + r * ι) := by
  rw [quarticDissipativeFlow_def]
  exact quarticDissipativeSol_eq_iff_stepEq hK₄ hK₀ K₁ hT₀ hT hΔ

/-- Single-step existential root-variable reformulation equivalence. -/
theorem quarticDissipativeFlow_eq_iff_exists_roots_stepEq {K₄ K₀' r Δ T₀ ι T : ℝ}
    (hK₄ : 0 < K₄) (hK₀ : 0 < K₀' + r * ι) (K₁ : ℝ) (hΔ : 0 ≤ Δ) :
    (quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι) < T₀ ∧
        quarticDissipativeFlow K₄ K₁ K₀' r Δ T₀ ι = T) ↔
      ∃ s₁ s₂ : ℝ, 0 < s₁ ∧ 0 < s₂ ∧
        K₄ * s₁ ^ 4 + K₁ * s₁ = K₀' + r * ι ∧
        K₄ * s₂ ^ 4 - K₁ * s₂ = K₀' + r * ι ∧
        -s₂ < T₀ ∧ -s₂ < T ∧
        (T₀ - s₁) * Real.exp (quarticDissipativeExponentOfRoots K₄ Δ s₁ s₂ T₀ T) = T - s₁ := by
  let K₀ := K₀' + r * ι
  rw [quarticDissipativeFlow_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hT₀, rfl⟩
    have hgt := quarticDissipativeSol_gt_negRoot hK₄ hK₀ K₁ hT₀ hΔ
    refine ⟨quarticDissipativePosRoot K₄ K₁ K₀, quarticDissipativeNegRootMag K₄ K₁ K₀,
      quarticDissipativePosRoot_pos hK₄ hK₀ K₁, quarticDissipativeNegRootMag_pos hK₄ hK₀ K₁,
      quarticDissipative_posRoot_eq hK₄ hK₀ K₁, quarticDissipative_negRootMag_eq hK₄ hK₀ K₁,
      by rwa [quarticDissipativeNegRootMag_def, neg_neg],
      by rwa [quarticDissipativeNegRootMag_def, neg_neg], ?_⟩
    exact (quarticDissipativeSol_eq_iff_stepEq hK₄ hK₀ K₁ hT₀ hgt hΔ).mp rfl
  · rintro ⟨s₁, s₂, hs₁, hs₂, heq1, heq2, hT₀, hT, hstep⟩
    have hs₁_eq := (quarticDissipativePosRoot_iff_steadyState hK₄ hK₀ hs₁ K₁).mpr heq1
    have hneg_ev : (quarticDissipativePoly K₄ K₁ K₀).eval (-s₂) = 0 := by
      rw [eval_quarticDissipativePoly]
      have : (-s₂) ^ 4 + K₁ / K₄ * (-s₂) - K₀ / K₄ =
          (K₄ * s₂ ^ 4 - K₁ * s₂ - K₀) / K₄ := by field_simp [hK₄.ne']; ring
      rw [this, heq2, sub_self, zero_div]
    have hs₂_eq := (quarticDissipativeNegRoot_eq_iff hK₄ hK₀ (neg_lt_zero.mpr hs₂) K₁).mp hneg_ev
    have hs₂_mag : s₂ = quarticDissipativeNegRootMag K₄ K₁ K₀ := by
      rw [quarticDissipativeNegRootMag_def, ← hs₂_eq, neg_neg]
    subst hs₁_eq; rw [hs₂_eq] at hT₀ hT; rw [hs₂_mag] at hstep
    exact ⟨hT₀, (quarticDissipativeSol_eq_iff_stepEq hK₄ hK₀ K₁ hT₀ hT hΔ).mpr hstep⟩

/-- Multi-step `Fin N` trajectory reformulation equivalence. -/
theorem quarticDissipativeFlow_fin_trajectory_iff_stepEq {N : ℕ} {K₄ K₀' r Δ : ℝ}
    (hK₄ : 0 < K₄) (K₁ : ℝ) (hΔ : 0 ≤ Δ) {T : Fin (N + 1) → ℝ} {ι : Fin N → ℝ}
    (hK₀ : ∀ t : Fin N, 0 < K₀' + r * ι t) :
    (∀ t : Fin N,
      quarticDissipativeNegRoot K₄ K₁ (K₀' + r * ι t) < T t.castSucc ∧
        quarticDissipativeFlow K₄ K₁ K₀' r Δ (T t.castSucc) (ι t) = T t.succ) ↔
      ∃ s₁ s₂ : Fin N → ℝ, ∀ t : Fin N,
        0 < s₁ t ∧ 0 < s₂ t ∧
        K₄ * s₁ t ^ 4 + K₁ * s₁ t = K₀' + r * ι t ∧
        K₄ * s₂ t ^ 4 - K₁ * s₂ t = K₀' + r * ι t ∧
        -s₂ t < T t.castSucc ∧ -s₂ t < T t.succ ∧
        (T t.castSucc - s₁ t) *
            Real.exp (quarticDissipativeExponentOfRoots K₄ Δ (s₁ t) (s₂ t)
              (T t.castSucc) (T t.succ)) =
          T t.succ - s₁ t := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨s₁, s₂, h⟩ t ↦
    (quarticDissipativeFlow_eq_iff_exists_roots_stepEq hK₄ (hK₀ t) K₁ hΔ).mpr ⟨s₁ t, s₂ t, h t⟩⟩
  have hs := fun t : Fin N ↦
    (quarticDissipativeFlow_eq_iff_exists_roots_stepEq hK₄ (hK₀ t) K₁ hΔ).mp (h t)
  exact ⟨fun t ↦ (hs t).choose, fun t ↦ (hs t).choose_spec.choose,
    fun t ↦ (hs t).choose_spec.choose_spec⟩

end AsymptoticsAndStep

/-! ### 2. Concrete Active and Sharpness Witnesses -/

section Witnesses

/-- **Active symmetric witness**: `(K₄, K₁, K₀) = (1, 0, 1)` (`s₁ = 1, -s₂ = -1`). -/
theorem quarticDissipative_symm_witness :
    quarticDissipativePosRoot 1 0 1 = 1 ∧
      quarticDissipativeNegRoot 1 0 1 = -1 ∧
      quarticDissipativeNegRootMag 1 0 1 = 1 ∧
      (∀ T₀ T : ℝ, quarticDissipativeTime 1 0 1 T₀ T =
        (-(1 / 4 : ℝ) * Real.log |(T - 1) / (T₀ - 1)| +
          (1 / 4 : ℝ) * Real.log ((T + 1) / (T₀ + 1)) +
          (1 / 2 : ℝ) * (Real.arctan T - Real.arctan T₀))) ∧
      (1 < quarticDissipativeSol 1 0 1 2 1 ∧ quarticDissipativeSol 1 0 1 2 1 < 2) ∧
      (0 < quarticDissipativeSol 1 0 1 0 1 ∧ quarticDissipativeSol 1 0 1 0 1 < 1) ∧
      quarticDissipativeSol 1 0 1 1 5 = 1 ∧
      quarticDissipativeSol 1 0 1 2 1 ≤ 2 ∧
      (2 - 1 : ℝ) * Real.exp (quarticDissipativeStepExponent 1 0 1 1 2
        (quarticDissipativeSol 1 0 1 2 1)) = quarticDissipativeSol 1 0 1 2 1 - 1 := by
  have hs₁ : quarticDissipativePosRoot 1 0 1 = 1 :=
    ((quarticDissipativePosRoot_eq_iff zero_lt_one zero_lt_one zero_lt_one 0).mp (by simp)).symm
  have hr₂ : quarticDissipativeNegRoot 1 0 1 = -1 :=
    ((quarticDissipativeNegRoot_eq_iff zero_lt_one zero_lt_one (by norm_num) 0).mp
      (by simp; norm_num)).symm
  have hs₂ : quarticDissipativeNegRootMag 1 0 1 = 1 := by
    rw [quarticDissipativeNegRootMag_def, hr₂, neg_neg]
  have htime : ∀ T₀ T : ℝ, quarticDissipativeTime 1 0 1 T₀ T =
      (-(1 / 4 : ℝ) * Real.log |(T - 1) / (T₀ - 1)| +
        (1 / 4 : ℝ) * Real.log ((T + 1) / (T₀ + 1)) +
        (1 / 2 : ℝ) * (Real.arctan T - Real.arctan T₀)) := fun T₀ T ↦ by
    rw [quarticDissipativeTime_def, quarticDissipativeTimeOfRoots_def, hs₁, hs₂]
    have h4 : Real.sqrt (3 * (1 : ℝ) ^ 2 - 2 * 1 * 1 + 3 * 1 ^ 2) = 2 := by
      have : (3 * (1 : ℝ) ^ 2 - 2 * 1 * 1 + 3 * 1 ^ 2) = 2 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    dsimp only; rw [h4]; ring_nf
  have h2_neg : quarticDissipativeNegRoot 1 0 1 < 2 := by rw [hr₂]; norm_num
  have h0_neg : quarticDissipativeNegRoot 1 0 1 < 0 := by rw [hr₂]; norm_num
  have hmem2 := quarticDissipativeSol_mem_Ioc_of_gt zero_lt_one zero_lt_one 0
    (T₀ := 2) (by rw [hs₁]; norm_num) zero_le_one
  have hanti2 := strictAntiOn_quarticDissipativeSol_of_gt zero_lt_one zero_lt_one 0
    (T₀ := 2) (by rw [hs₁]; norm_num)
  have hlt2 := hanti2 le_rfl zero_le_one zero_lt_one
  rw [quarticDissipativeSol_zero zero_lt_one zero_lt_one 0 h2_neg] at hlt2
  have hmem0 := quarticDissipativeSol_mem_Ico_of_lt zero_lt_one zero_lt_one 0
    (T₀ := 0) h0_neg (by rw [hs₁]; norm_num) zero_le_one
  have hmono0 := strictMonoOn_quarticDissipativeSol_of_lt zero_lt_one zero_lt_one 0
    (T₀ := 0) h0_neg (by rw [hs₁]; norm_num)
  have hlt0 := hmono0 le_rfl zero_le_one zero_lt_one
  rw [quarticDissipativeSol_zero zero_lt_one zero_lt_one 0 h0_neg] at hlt0
  have heq1 : quarticDissipativeSol 1 0 1 1 5 = 1 := by
    calc quarticDissipativeSol 1 0 1 1 5
        = quarticDissipativeSol 1 0 1 (quarticDissipativePosRoot 1 0 1) 5 := by rw [hs₁]
      _ = quarticDissipativePosRoot 1 0 1 :=
        quarticDissipativeSol_posRoot zero_lt_one zero_lt_one 0 5
      _ = 1 := hs₁
  have htrap := quarticDissipativeSol_le_of_le_of_posRoot_le zero_lt_one zero_lt_one 0
    (T₀ := 2) (Δ := 1) (Tmax := 2) h2_neg zero_le_one le_rfl (by rw [hs₁]; norm_num)
  have hgt_neg := quarticDissipativeSol_gt_negRoot zero_lt_one zero_lt_one 0
    (T₀ := 2) (τ := 1) h2_neg zero_le_one
  have hstep := (quarticDissipativeSol_eq_iff_stepEq zero_lt_one zero_lt_one 0
    h2_neg hgt_neg zero_le_one).mp rfl
  rw [hs₁] at hstep
  exact ⟨hs₁, hr₂, hs₂, htime, ⟨by linarith [hmem2.1], hlt2⟩,
    ⟨hlt0, by linarith [hmem0.2]⟩, heq1, htrap, hstep⟩

/-- **Active asymmetric witness with `K₁ > 0`**: `(K₄, K₁, K₀) = (1, 5, 6)`
(`s₁ = 1, s₂ = 2`). -/
theorem quarticDissipative_asymm_pos_witness :
    quarticDissipativePosRoot 1 5 6 = 1 ∧
      quarticDissipativeNegRoot 1 5 6 = -2 ∧
      quarticDissipativeNegRootMag 1 5 6 = 2 ∧
      (∀ T : ℝ, (quarticDissipativePoly 1 5 6).eval T =
        (T - 1) * (T + 2) * (T ^ 2 - T + 3)) ∧
      0 < quarticDissipativeTime 1 5 6 3 2 ∧
      (1 < quarticDissipativeSol 1 5 6 2 1 ∧ quarticDissipativeSol 1 5 6 2 1 < 2) := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hs₁ : quarticDissipativePosRoot 1 5 6 = 1 :=
    ((quarticDissipativePosRoot_eq_iff zero_lt_one h6 zero_lt_one 5).mp
      (by simp; norm_num)).symm
  have hr₂ : quarticDissipativeNegRoot 1 5 6 = -2 :=
    ((quarticDissipativeNegRoot_eq_iff zero_lt_one h6 (by norm_num : (-2 : ℝ) < 0) 5).mp
      (by simp; norm_num)).symm
  have hs₂ : quarticDissipativeNegRootMag 1 5 6 = 2 := by
    rw [quarticDissipativeNegRootMag_def, hr₂]; norm_num
  have h3_neg : quarticDissipativeNegRoot 1 5 6 < 3 := by rw [hr₂]; norm_num
  have h2_neg : quarticDissipativeNegRoot 1 5 6 < 2 := by rw [hr₂]; norm_num
  have hanti_t := strictAntiOn_quarticDissipativeTime_Ioi zero_lt_one h6 5
    (T₀ := 3) (by rw [hs₁]; norm_num) h3_neg
  have htime_pos := hanti_t (a := 2) (b := 3) (by rw [hs₁]; norm_num)
    (by rw [hs₁]; norm_num) (by norm_num)
  rw [quarticDissipativeTime_self] at htime_pos
  have hmem := quarticDissipativeSol_mem_Ioc_of_gt zero_lt_one h6 5
    (T₀ := 2) (by rw [hs₁]; norm_num) zero_le_one
  have hanti_s := strictAntiOn_quarticDissipativeSol_of_gt zero_lt_one h6 5
    (T₀ := 2) (by rw [hs₁]; norm_num)
  have hlt := hanti_s le_rfl zero_le_one zero_lt_one
  rw [quarticDissipativeSol_zero zero_lt_one h6 5 h2_neg] at hlt
  exact ⟨hs₁, hr₂, hs₂, fun T ↦ by rw [eval_quarticDissipativePoly]; ring, htime_pos,
    ⟨by linarith [hmem.1], hlt⟩⟩

/-- **Active asymmetric witness with `K₁ < 0`**: `(K₄, K₁, K₀) = (1, -5, 6)`
(`s₁ = 2, s₂ = 1`). -/
theorem quarticDissipative_asymm_neg_witness :
    quarticDissipativePosRoot 1 (-5) 6 = 2 ∧
      quarticDissipativeNegRoot 1 (-5) 6 = -1 ∧
      (∀ T : ℝ, (quarticDissipativePoly 1 (-5) 6).eval T =
        (T - 2) * (T + 1) * (T ^ 2 + T + 3)) ∧
      (0 < quarticDissipativeSol 1 (-5) 6 0 1 ∧ quarticDissipativeSol 1 (-5) 6 0 1 < 2) := by
  have h6 : (0 : ℝ) < 6 := by norm_num
  have hs₁ : quarticDissipativePosRoot 1 (-5) 6 = 2 :=
    ((quarticDissipativePosRoot_eq_iff zero_lt_one h6 (by norm_num : (0 : ℝ) < 2) (-5)).mp
      (by simp; norm_num)).symm
  have hr₂ : quarticDissipativeNegRoot 1 (-5) 6 = -1 :=
    ((quarticDissipativeNegRoot_eq_iff zero_lt_one h6 (by norm_num : (-1 : ℝ) < 0) (-5)).mp
      (by simp; norm_num)).symm
  have h0_neg : quarticDissipativeNegRoot 1 (-5) 6 < 0 := by rw [hr₂]; norm_num
  have hmem := quarticDissipativeSol_mem_Ico_of_lt zero_lt_one h6 (-5)
    (T₀ := 0) h0_neg (by rw [hs₁]; norm_num) zero_le_one
  have hmono := strictMonoOn_quarticDissipativeSol_of_lt zero_lt_one h6 (-5)
    (T₀ := 0) h0_neg (by rw [hs₁]; norm_num)
  have hgt := hmono le_rfl zero_le_one zero_lt_one
  rw [quarticDissipativeSol_zero zero_lt_one h6 (-5) h0_neg] at hgt
  exact ⟨hs₁, hr₂, fun T ↦ by rw [eval_quarticDissipativePoly]; ring,
    ⟨hgt, by linarith [hmem.2]⟩⟩

/-- **Blow-up sharpness witness**: for `(K₄, K₁, K₀) = (1, 0, 1)` (`-s₂ = -1`) and `T₀ = -2`,
no global forward solution exists on `[0, ∞)`, showing `T₀ > -s₂` is essential. -/
theorem not_exists_globalForward_quarticDissipativeODE_below_negRoot_witness :
    ¬ ∃ γ : ℝ → ℝ, γ 0 = -2 ∧
      ∀ τ ∈ Ici (0 : ℝ),
        HasDerivWithinAt γ (quarticDissipativeRHS 1 0 1 (γ τ)) (Ici 0) τ := by
  rintro ⟨γ, hγ0, hγ⟩
  have hle : ∀ t ∈ Ici (0 : ℝ), γ t ≤ -2 := fun t ht ↦ by
    by_contra hnot; push Not at hnot
    have hcont : ContinuousOn γ (Icc 0 t) :=
      fun s hs ↦ (hγ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    let S : Set ℝ := {s ∈ Icc 0 t | γ s ≤ -2}
    have hS_closed : IsClosed S :=
      hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (-2 : ℝ)))
    have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
    let c : ℝ := sSup S
    have hc_mem := hS_closed.csSup_mem ⟨0, ⟨le_rfl, ht⟩, by rw [hγ0]⟩ hS_bdd
    have hct : c < t := lt_of_le_of_ne hc_mem.1.2 fun h ↦ by
      have h' : sSup S = t := h
      rw [h'] at hc_mem
      linarith [hc_mem.2]
    have hc_eq : γ c = -2 := by
      rcases eq_or_lt_of_le hc_mem.2 with h | hlt
      · exact h
      · obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont c hc_mem.1)
          ((-2 - γ c) / 2) (half_pos (sub_pos.mpr hlt))
        let u : ℝ := min t (c + δ / 2)
        have hcu : c < u := lt_min hct (by linarith)
        have hu_Icc : u ∈ Icc 0 t := ⟨hc_mem.1.1.trans hcu.le, min_le_left _ _⟩
        have hdist : dist u c < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcu.le)]
          linarith [min_le_right t (c + δ / 2)]
        have hγu := hball hu_Icc hdist
        rw [Real.dist_eq] at hγu
        linarith [le_csSup hS_bdd (⟨hu_Icc, by linarith [(abs_lt.mp hγu).2]⟩ : u ∈ S)]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont c hc_mem.1) (1 / 2)
      (by norm_num)
    let t₁ : ℝ := min t (c + δ / 2)
    have hct₁ : c < t₁ := lt_min hct (by linarith)
    have hlt32 : ∀ s ∈ Icc c t₁, γ s < -3 / 2 := fun s hs ↦ by
      have hdist : dist s c < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_right t (c + δ / 2)]
      have hγdist := hball ⟨hc_mem.1.1.trans hs.1, hs.2.trans (min_le_left _ _)⟩ hdist
      rw [Real.dist_eq, hc_eq] at hγdist
      linarith [(abs_lt.mp hγdist).2]
    have hanti : AntitoneOn γ (Icc c t₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c t₁)
        (hcont.mono (Icc_subset_Icc hc_mem.1.1 (min_le_left _ _)))
        (f' := fun x ↦ quarticDissipativeRHS 1 0 1 (γ x)) ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        exact ((hγ x (hc_mem.1.1.trans_lt hx.1).le).hasDerivAt
          (Ici_mem_nhds (hc_mem.1.1.trans_lt hx.1))).hasDerivWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [quarticDissipativeRHS_def]
        have hx32 := hlt32 x (Ioo_subset_Icc_self hx)
        have hpow : (3 / 2 : ℝ) ^ 4 < (-γ x) ^ 4 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        have heven : (-γ x) ^ 4 = γ x ^ 4 := by ring
        linarith
    linarith [le_csSup hS_bdd (⟨⟨hc_mem.1.1.trans hct₁.le, min_le_left _ _⟩,
      (hanti ⟨le_rfl, hct₁.le⟩ ⟨hct₁.le, le_rfl⟩ hct₁.le).trans hc_mem.2⟩ : t₁ ∈ S)]
  let φ : ℝ → ℝ := fun τ ↦ -((γ τ) ^ 3)⁻¹
  have hcont_γ01 : ContinuousOn γ (Icc 0 1) := fun s hs ↦
    (hγ s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hcont_φ : ContinuousOn φ (Icc 0 1) := ContinuousOn.neg (ContinuousOn.inv₀
    (hcont_γ01.pow 3) (fun s hs ↦ pow_ne_zero 3 (by linarith [hle s hs.1])))
  have hderiv_φ : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (3 * ((γ τ) ^ 4)⁻¹ - 3) τ :=
    fun τ hτ ↦ by
    have hγne : γ τ ≠ 0 := by linarith [hle τ hτ.1.le]
    have hdγ : HasDerivAt γ (1 - γ τ ^ 4) τ := by
      refine ((hγ τ hτ.1.le).hasDerivAt (Ici_mem_nhds hτ.1)).congr_deriv ?_
      rw [quarticDissipativeRHS_def]; ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ γ s ^ 3) (3 * γ τ ^ 2 * (1 - γ τ ^ 4)) τ :=
      (HasDerivAt.pow hdγ 3).congr_deriv (by norm_num)
    refine (hd3.inv (pow_ne_zero 3 hγne)).neg.congr_deriv ?_
    field_simp [hγne]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun τ ↦ 3 * ((γ τ) ^ 4)⁻¹ - 3)
    zero_lt_one hcont_φ hderiv_φ
  have hξ4 : (16 : ℝ) ≤ γ ξ ^ 4 := by
    have h2 : (2 : ℝ) ^ 4 ≤ (-γ ξ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hle ξ hξ.1.le]) 4
    have hev : (-γ ξ) ^ 4 = γ ξ ^ 4 := by ring
    linarith
  have hinv4 : ((γ ξ) ^ 4)⁻¹ ≤ (1 / 16 : ℝ) := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hξ4
  have hφ0 : φ 0 = 1 / 8 := by dsimp [φ]; rw [hγ0]; norm_num
  have hφ1_pos : 0 < φ 1 := by
    dsimp [φ]
    have hγ1 := hle 1 zero_le_one
    have hcube : γ 1 ^ 3 ≤ -8 := by nlinarith [sq_nonneg (γ 1)]
    simpa [inv_neg] using inv_pos.mpr (show 0 < -(γ 1 ^ 3) by linarith)
  linarith [show (φ 1 - φ 0) / (1 - 0) = φ 1 - φ 0 by ring,
    show 3 * ((γ ξ) ^ 4)⁻¹ - 3 ≤ -2 by linarith]

/-- **Trapping sharpness witness**: neither `T₀ ≤ Tmax` nor `s₁ ≤ Tmax` can be omitted in
`T(Δ) ≤ Tmax` (shown on `(K₄, K₁, K₀) = (1, 0, 1)`, `s₁ = 1`). -/
theorem exists_not_trapped_quarticDissipativeFlow_sharpness :
    (∃ (T₀ Tmax : ℝ), quarticDissipativePosRoot 1 0 1 ≤ Tmax ∧
        ∃ Δ₀ > 0, ∀ Δ ∈ Ico (0 : ℝ) Δ₀, Tmax < quarticDissipativeSol 1 0 1 T₀ Δ) ∧
      (∃ (T₀ Tmax : ℝ), T₀ ≤ Tmax ∧
        ∀ Δ > 0, Tmax < quarticDissipativeSol 1 0 1 T₀ Δ) := by
  have hs₁ : quarticDissipativePosRoot 1 0 1 = 1 :=
    ((quarticDissipativePosRoot_eq_iff zero_lt_one zero_lt_one zero_lt_one 0).mp (by simp)).symm
  have hr₂ : quarticDissipativeNegRoot 1 0 1 = -1 :=
    ((quarticDissipativeNegRoot_eq_iff zero_lt_one zero_lt_one (by norm_num) 0).mp
      (by simp; norm_num)).symm
  have hneg_half : quarticDissipativeNegRoot 1 0 1 < 1 / 2 := by rw [hr₂]; norm_num
  have hneg_two : quarticDissipativeNegRoot 1 0 1 < 2 := by rw [hr₂]; norm_num
  refine ⟨?_, ?_⟩
  · refine ⟨2, 3 / 2, by rw [hs₁]; norm_num, ?_⟩
    let τ₁ := quarticDissipativeTime 1 0 1 2 (3 / 2)
    have hanti_t := strictAntiOn_quarticDissipativeTime_Ioi zero_lt_one zero_lt_one 0
      (T₀ := 2) (by rw [hs₁]; norm_num) hneg_two
    have hτ₁_pos := hanti_t (a := 3 / 2) (b := 2) (by rw [hs₁]; norm_num)
      (by rw [hs₁]; norm_num) (by norm_num)
    rw [quarticDissipativeTime_self] at hτ₁_pos
    have hanti_s := strictAntiOn_quarticDissipativeSol_of_gt zero_lt_one zero_lt_one 0
      (T₀ := 2) (by rw [hs₁]; norm_num)
    refine ⟨τ₁, hτ₁_pos, fun Δ hΔ ↦ ?_⟩
    have hlt := hanti_s hΔ.1 hτ₁_pos.le hΔ.2
    have heq : quarticDissipativeSol 1 0 1 2 τ₁ = 3 / 2 :=
      (quarticDissipativeSol_eq_iff_quarticDissipativeTime_eq_of_gt zero_lt_one zero_lt_one 0
        (by rw [hs₁]; norm_num) hτ₁_pos.le (by rw [hs₁]; norm_num)).mpr rfl
    linarith
  · refine ⟨1 / 2, 1 / 2, le_rfl, fun Δ hΔ ↦ ?_⟩
    have hmono := strictMonoOn_quarticDissipativeSol_of_lt zero_lt_one zero_lt_one 0
      (T₀ := 1 / 2) hneg_half (by rw [hs₁]; norm_num)
    have hlt := hmono le_rfl hΔ.le hΔ
    rwa [quarticDissipativeSol_zero zero_lt_one zero_lt_one 0 hneg_half] at hlt

end Witnesses

end ODE

end
