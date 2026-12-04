/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickInterior
public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickSymmetrize
public import PaperLib.Dynamics.Complex.BlaschkeProduct
public import TauCeti.Analysis.Complex.Poisson.Integral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Complex $\bar\partial$-Reduction, Finite Blaschke Factorization, and Poisson Formula

This module provides three foundational building blocks for Treil's Complex Stable Rank Theorem:

1. `exists_unit_bezout_of_smooth_nonvanishing_complex`: the complex (non-Schwarz) reduction from
   a `C²` nonvanishing approximation `F₀` matching `g₁` on `{‖g₂‖ < η}` with pointwise and
   Carleson $\bar\partial F₀$ bounds to an invertible Bézout combination `g₁ + h_sol * g₂ = u`
   on the unit disc (using `WickInterior.exists_bdd_dbar_solution_of_carleson` directly, with no
   logarithm needed).
2. `smoothComplexTreil_of_nonvanishing_sphere`: reduces `SmoothComplexTreil` to pairs `(g₁, g₂)`
   that do not vanish anywhere on the unit circle `sphere 0 1`, via finiteness of zeros and
   radial rescaling.
3. `exists_finiteBlaschke_factorization` and `neg_log_norm_outer_eq_planarPoissonIntegral`:
   every holomorphic function `f` on `ball 0 R` (`1 < R`) with `‖f‖ ≤ 1` on `closedBall 0 1`
   and `f ≠ 0` on `sphere 0 1` factors as `f = blaschkeProduct 1 A * O` with `O` holomorphic
   and nonvanishing on `closedBall 0 1`, `‖O‖ ≤ 1`, and `-log ‖O‖` equal to the planar Poisson
   integral of `-log ‖f‖`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickBlaschke

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickWolff
open Complex.WickInterior Complex.WickReduce Complex.WickSymmetrize

/-! ### Part 1: Complex (Non-Schwarz) `C²` Nonvanishing to Bézout Reduction -/

/-- Uniform bound for the complex non-Schwarz `C²` nonvanishing reduction. -/
def complexReduceBound (c₀ C₀ η B₁ B₂ : ℝ) : ℝ :=
  let M : ℝ := 3 * (max B₁ 0 / (c₀ * η)) +
    (10 / Real.pi) * ((c₀ * η)⁻¹ * B₂) * carlesonConstReal
  max 1 (max (max C₀ c₀⁻¹ * Real.exp M) (max (M * Real.exp M) ((C₀ * Real.exp M + 1) / η)))

lemma one_le_complexReduceBound (c₀ C₀ η B₁ B₂ : ℝ) : 1 ≤ complexReduceBound c₀ C₀ η B₁ B₂ :=
  le_max_left _ _

private lemma expRem_div_eq' {z a b : ℂ} (ha : a ≠ 0) :
    (z * cexp (a * b) - z) / a = z * b * expRem (-(a * b)) := by
  have hm := expRem_mul (-(a * b))
  rw [neg_neg] at hm
  field_simp [ha]
  linear_combination z * hm

/-- **Complex Non-Schwarz `C²` Nonvanishing Reduction**: given holomorphic `g₁, g₂` on
`ball 0 R` (`1 < R`) bounded by `1` on `closedBall 0 1`, and a `C²` function `F₀` on
`ball 0 R'` (`1 < R'`) satisfying `c₀ ≤ ‖F₀‖` on `ball 0 R'`, `‖F₀‖ ≤ C₀` on `ball 0 1`,
`F₀ = g₁` on `{‖g₂‖ < η}`, pointwise `(1 - ‖z‖) ‖∂̄ F₀‖ ≤ B₁`, and Carleson `‖∂̄ F₀‖` (`B₂`),
there exist holomorphic `u, h_sol` on `ball 0 1` bounded by `complexReduceBound c₀ C₀ η B₁ B₂`
with `g₁ + h_sol * g₂ = u`. -/
theorem exists_unit_bezout_of_smooth_nonvanishing_complex
    {R R' η c₀ C₀ B₁ : ℝ} {B₂ : ℝ≥0} {g₁ g₂ F₀ : ℂ → ℂ}
    (hR : 1 < R) (hR' : 1 < R') (hη : 0 < η) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hg₁ : DifferentiableOn ℂ g₁ (ball (0 : ℂ) R))
    (hg₂ : DifferentiableOn ℂ g₂ (ball (0 : ℂ) R))
    (hg₁_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1)
    (hg₂_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g₂ z‖ ≤ 1)
    (hF₀_c2 : ContDiffOn ℝ 2 F₀ (ball (0 : ℂ) R'))
    (hF₀_low : ∀ z ∈ ball (0 : ℂ) R', c₀ ≤ ‖F₀ z‖)
    (hF₀_up : ∀ z ∈ ball (0 : ℂ) 1, ‖F₀ z‖ ≤ C₀)
    (hF₀_match : ∀ z ∈ ball (0 : ℂ) (min R R'), ‖g₂ z‖ < η → F₀ z = g₁ z)
    (hF₀_pt : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖ ≤ B₁)
    (hF₀_carl : IsDiscCarlesonWith B₂
      ((ball (0 : ℂ) 1).indicator
        (fun z ↦ ENNReal.ofReal ‖TauCeti.conjWirtingerDeriv F₀ z 1‖))) :
    let C : ℝ := complexReduceBound c₀ C₀ η B₁ (B₂ : ℝ)
    ∃ u h_sol : ℂ → ℂ,
      DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
      DifferentiableOn ℂ h_sol (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, C⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖h_sol z‖ ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g₁ z + h_sol z * g₂ z = u z) := by
  intro C
  set R₁ : ℝ := min R R'
  have hR₁ : 1 < R₁ := lt_min hR hR'
  have hR₁_leR : R₁ ≤ R := min_le_left _ _
  have hR₁_leR' : R₁ ≤ R' := min_le_right _ _
  have hsubR : ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) R := ball_subset_ball hR₁_leR
  have hsubR' : ball (0 : ℂ) R₁ ⊆ ball (0 : ℂ) R' := ball_subset_ball hR₁_leR'
  have hF₀_ne : ∀ z ∈ ball (0 : ℂ) R₁, F₀ z ≠ 0 :=
    fun z hz ↦ norm_pos_iff.mp (hc₀.trans_le (hF₀_low z (hsubR' hz)))
  have hF₀_c1 : ContDiffOn ℝ 1 F₀ (ball (0 : ℂ) R₁) :=
    (hF₀_c2.of_le (by norm_num)).mono hsubR'
  have hF₀_dbar_c1 : ContDiffOn ℝ 1 (fun z ↦ TauCeti.conjWirtingerDeriv F₀ z 1)
      (ball (0 : ℂ) R₁) := by
    have hfd_c1 : ContDiffOn ℝ 1 (fderiv ℝ F₀) (ball (0 : ℂ) R') :=
      (hF₀_c2.fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)).congr
        fun z hz ↦ (fderivWithin_of_isOpen isOpen_ball hz).symm
    have h1 : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ F₀ z 1) (ball (0 : ℂ) R') :=
      (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.contDiffOn.comp hfd_c1 (mapsTo_univ _ _)
    have hI : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ F₀ z Complex.I) (ball (0 : ℂ) R') :=
      (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.contDiffOn.comp hfd_c1 (mapsTo_univ _ _)
    have heq : EqOn (fun z ↦ TauCeti.conjWirtingerDeriv F₀ z 1)
        (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ F₀ z 1 + Complex.I * fderiv ℝ F₀ z Complex.I))
        (ball (0 : ℂ) R') := fun z _ ↦ by
      dsimp only
      rw [TauCeti.conjWirtingerDeriv_apply]
      simp only [smul_eq_mul, mul_one]
    exact ((contDiffOn_const.mul (h1.add (contDiffOn_const.mul hI))).congr heq).mono hsubR'
  have hU_open : IsOpen {z ∈ ball (0 : ℂ) R₁ | ‖g₂ z‖ < η} :=
    (hg₂.continuousOn.mono hsubR).norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hF₀_dbar_zero : ∀ z ∈ ball (0 : ℂ) R₁, ‖g₂ z‖ < η →
      TauCeti.conjWirtingerDeriv F₀ z 1 = 0 := by
    intro z hz hlt
    have hev : F₀ =ᶠ[𝓝 z] g₁ := by
      filter_upwards [hU_open.mem_nhds ⟨hz, hlt⟩] with w hw
      exact hF₀_match w hw.1 hw.2
    have hfd : fderiv ℝ F₀ z = fderiv ℝ g₁ z := hev.fderiv_eq
    have hg₁_at : DifferentiableAt ℂ g₁ z :=
      hg₁.differentiableAt (isOpen_ball.mem_nhds (hsubR hz))
    have h0 : TauCeti.conjWirtingerDeriv g₁ z 1 = 0 :=
      congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hg₁_at.conjWirtingerDeriv_eq_zero
    rw [TauCeti.conjWirtingerDeriv_apply, hfd, ← TauCeti.conjWirtingerDeriv_apply]
    exact h0
  -- Define the `C¹` `∂̄`-datum `μ = -∂̄ F₀ / (F₀ * g₂)` (0 on `{‖g₂‖ < η}`).
  let μ : ℂ → ℂ := fun z ↦
    if ‖g₂ z‖ < η then 0 else -(TauCeti.conjWirtingerDeriv F₀ z 1 / (F₀ z * g₂ z))
  have hμ_c1 : ContDiffOn ℝ 1 μ (ball (0 : ℂ) R₁) := by
    intro z hz
    by_cases hlt : ‖g₂ z‖ < η
    · have hev : μ =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
        filter_upwards [hU_open.mem_nhds ⟨hz, hlt⟩] with w hw
        simp [μ, hw.2]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · push Not at hlt
      have hV_open : IsOpen {w ∈ ball (0 : ℂ) R₁ | η / 2 < ‖g₂ w‖} :=
        (hg₂.continuousOn.mono hsubR).norm.isOpen_inter_preimage isOpen_ball isOpen_Ioi
      have hzV : z ∈ {w ∈ ball (0 : ℂ) R₁ | η / 2 < ‖g₂ w‖} := ⟨hz, by linarith⟩
      have hev : μ =ᶠ[𝓝 z] fun w ↦ -(TauCeti.conjWirtingerDeriv F₀ w 1 / (F₀ w * g₂ w)) := by
        filter_upwards [hV_open.mem_nhds hzV] with w hw
        dsimp only [μ]
        split_ifs with hltw
        · rw [hF₀_dbar_zero w hw.1 hltw, zero_div, neg_zero]
        · rfl
      have hg₂_c1 : ContDiffOn ℝ 1 g₂ (ball (0 : ℂ) R₁) :=
        ((((hg₂.analyticOnNhd isOpen_ball).contDiffOn
          isOpen_ball.uniqueDiffOn).of_le (le_top : (1 : WithTop ℕ∞) ≤ ⊤)).restrict_scalars
            ℝ).mono hsubR
      have hden_ne : F₀ z * g₂ z ≠ 0 :=
        mul_ne_zero (hF₀_ne z hz) (norm_pos_iff.mp (hη.trans_le hlt))
      have hF₀_dbar_at : ContDiffAt ℝ 1 (fun w ↦ TauCeti.conjWirtingerDeriv F₀ w 1) z :=
        (hF₀_dbar_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)
      have hden_at : ContDiffAt ℝ 1 (fun w ↦ F₀ w * g₂ w) z :=
        ((hF₀_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).mul
          ((hg₂_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz))
      have hquot : ContDiffAt ℝ 1
          (fun w ↦ -(TauCeti.conjWirtingerDeriv F₀ w 1 / (F₀ w * g₂ w))) z := by
        have h1 : ContDiffAt ℝ 1
            (fun w ↦ -(TauCeti.conjWirtingerDeriv F₀ w 1 * (F₀ w * g₂ w)⁻¹)) z :=
          (hF₀_dbar_at.mul (hden_at.inv hden_ne)).neg
        exact h1.congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by dsimp only; rw [div_eq_mul_inv])
      exact (hquot.congr_of_eventuallyEq hev).contDiffWithinAt
  have hμ_eq : ∀ z ∈ ball (0 : ℂ) R₁,
      TauCeti.conjWirtingerDeriv F₀ z 1 + F₀ z * (g₂ z * μ z) = 0 := fun z hz ↦ by
    dsimp only [μ]
    split_ifs with hlt
    · rw [hF₀_dbar_zero z hz hlt]; ring
    · push Not at hlt
      have hg2_ne : g₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hlt)
      have hF0_ne : F₀ z ≠ 0 := hF₀_ne z hz
      field_simp [hF0_ne, hg2_ne]
      ring
  have hμ_norm_le : ∀ z ∈ ball (0 : ℂ) 1,
      ‖μ z‖ ≤ (c₀ * η)⁻¹ * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖ := fun z hz ↦ by
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    dsimp only [μ]
    split_ifs with hlt
    · rw [norm_zero]; positivity
    · push Not at hlt
      rw [norm_neg, norm_div, norm_mul, div_eq_inv_mul]
      have hmul : c₀ * η ≤ ‖F₀ z‖ * ‖g₂ z‖ :=
        mul_le_mul (hF₀_low z (hsubR' hz₁)) hlt hη.le (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos hc₀ hη) hmul) (norm_nonneg _)
  have hμ_pt : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖) * ‖μ z‖ ≤ max B₁ 0 / (c₀ * η) := fun z hz ↦ by
    have hpos : 0 ≤ 1 - ‖z‖ := by linarith [mem_ball_zero_iff.mp hz]
    calc (1 - ‖z‖) * ‖μ z‖
        ≤ (1 - ‖z‖) * ((c₀ * η)⁻¹ * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖) :=
          mul_le_mul_of_nonneg_left (hμ_norm_le z hz) hpos
      _ = ((1 - ‖z‖) * ‖TauCeti.conjWirtingerDeriv F₀ z 1‖) / (c₀ * η) := by ring
      _ ≤ max B₁ 0 / (c₀ * η) :=
          div_le_div_of_nonneg_right ((hF₀_pt z hz).trans (le_max_left _ _)) (by positivity)
  let cInv : ℝ≥0 := ⟨(c₀ * η)⁻¹, inv_nonneg.mpr (mul_pos hc₀ hη).le⟩
  have hμ_carl : IsDiscCarlesonWith (cInv * B₂)
      ((ball (0 : ℂ) 1).indicator (fun z ↦ ENNReal.ofReal ‖μ z‖)) := by
    refine isDiscCarlesonWith_of_le_mul hF₀_carl fun z ↦ ?_
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp only [indicator_of_mem hz]
      have hc : (cInv : ℝ≥0∞) = ENNReal.ofReal (c₀ * η)⁻¹ := by
        rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (mul_pos hc₀ hη).le)]; rfl
      rw [hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hc₀ hη).le)]
      exact ENNReal.ofReal_le_ofReal (hμ_norm_le z hz)
    · simp [indicator_of_notMem hz]
  obtain ⟨b, hb_c1, hb_dbar, hb_bd⟩ :=
    exists_bdd_dbar_solution_of_carleson hR₁ hμ_c1 hμ_pt hμ_carl
  set M : ℝ := 3 * (max B₁ 0 / (c₀ * η)) +
    (10 / Real.pi) * ((c₀ * η)⁻¹ * (B₂ : ℝ)) * carlesonConstReal
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ max B₁ 0 / (c₀ * η) := div_nonneg (le_max_right _ _) (by positivity)
    have h2 : 0 ≤ (10 / Real.pi) * ((c₀ * η)⁻¹ * (B₂ : ℝ)) * carlesonConstReal :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) Real.pi_pos.le)
        (mul_nonneg (inv_nonneg.mpr (mul_pos hc₀ hη).le) B₂.2)) carlesonConstReal_nonneg
    linarith
  have hb_bd' : ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ≤ M := fun z hz ↦ by
    have hcoe : ((cInv * B₂ : ℝ≥0) : ℝ) = (c₀ * η)⁻¹ * (B₂ : ℝ) := rfl
    have h1 := hb_bd z hz
    rw [hcoe] at h1
    exact h1
  -- Construct `u = F₀ * exp(g₂ * b)` and `h_sol = (u - g₁) / g₂`.
  let u : ℂ → ℂ := fun z ↦ F₀ z * cexp (g₂ z * b z)
  let h_sol : ℂ → ℂ := fun z ↦ if g₂ z = 0 then g₁ z * b z else (u z - g₁ z) / g₂ z
  have hu_holo : DifferentiableOn ℂ u (ball (0 : ℂ) 1) := by
    intro z hz
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    have hF_d : DifferentiableAt ℝ F₀ z :=
      ((hF₀_c1 z hz₁).contDiffAt (isOpen_ball.mem_nhds hz₁)).differentiableAt one_ne_zero
    have hg₂_h : DifferentiableAt ℂ g₂ z :=
      hg₂.differentiableAt (isOpen_ball.mem_nhds (hsubR hz₁))
    have hb_d : DifferentiableAt ℝ b z :=
      ((hb_c1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
    have hg₂b_d : DifferentiableAt ℝ (fun w ↦ g₂ w * b w) z :=
      (hg₂_h.restrictScalars ℝ).mul hb_d
    have hexp_d : DifferentiableAt ℝ (fun w ↦ cexp (g₂ w * b w)) z :=
      ((Complex.hasDerivAt_exp _).differentiableAt.restrictScalars ℝ).comp z hg₂b_d
    have hu_d : DifferentiableAt ℝ u z := hF_d.mul hexp_d
    have h0 : TauCeti.conjWirtingerDeriv u z 1 = 0 := by
      have hp := TauCeti.conjWirtingerDeriv_smul_apply hF_d hexp_d 1
      have hp2 := TauCeti.conjWirtingerDeriv_smul_apply (hg₂_h.restrictScalars ℝ) hb_d 1
      have hg₂0 : TauCeti.conjWirtingerDeriv g₂ z 1 = 0 :=
        congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L 1) hg₂_h.conjWirtingerDeriv_eq_zero
      have hexp_dbar : TauCeti.conjWirtingerDeriv (fun w ↦ cexp (g₂ w * b w)) z 1 =
          cexp (g₂ z * b z) * (g₂ z * μ z) := by
        let E : ℂ := cexp (g₂ z * b z)
        let LE : ℂ →L[ℝ] ℂ :=
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) E).restrictScalars ℝ
        have hLE : ∀ v : ℂ, LE v = v * E := fun v ↦ by
          change ((1 : ℂ →L[ℂ] ℂ) v) • E = v * E; simp [smul_eq_mul]
        have hfd_exp : HasFDerivAt cexp LE (g₂ z * b z) :=
          (Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ
        have hfd_c : fderiv ℝ (fun w ↦ cexp (g₂ w * b w)) z =
            LE.comp (fderiv ℝ (fun w ↦ g₂ w * b w) z) :=
          (hfd_exp.comp z hg₂b_d.hasFDerivAt).fderiv
        rw [TauCeti.conjWirtingerDeriv_apply, hfd_c]
        simp only [ContinuousLinearMap.comp_apply, hLE, smul_eq_mul, mul_one]
        have hfb : TauCeti.conjWirtingerDeriv (fun w ↦ g₂ w * b w) z 1 = g₂ z * μ z := by
          simp only [smul_eq_mul] at hp2
          rw [hp2, hb_dbar z hz, hg₂0, zero_mul, add_zero]
        rw [← hfb, TauCeti.conjWirtingerDeriv_apply]
        simp only [smul_eq_mul, mul_one]; ring
      simp only [smul_eq_mul] at hp
      change TauCeti.conjWirtingerDeriv (fun w ↦ F₀ w * cexp (g₂ w * b w)) z 1 = 0
      rw [hp, hexp_dbar]
      have hsum := hμ_eq z hz₁
      linear_combination cexp (g₂ z * b z) * hsum
    exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hu_d).mpr
      h0).differentiableWithinAt
  have hh_eq_U : ∀ z ∈ ball (0 : ℂ) 1, ‖g₂ z‖ < η →
      h_sol z = g₁ z * b z * expRem (-(g₂ z * b z)) := fun z hz hlt ↦ by
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    dsimp only [h_sol, u]
    rw [hF₀_match z hz₁ hlt]
    by_cases h0 : g₂ z = 0
    · simp only [h0, ↓reduceIte, zero_mul, neg_zero]
      rw [expRem_eq_integral]
      simp
    · simp only [h0, ↓reduceIte]
      exact expRem_div_eq' h0
  have hh_holo : DifferentiableOn ℂ h_sol (ball (0 : ℂ) 1) := by
    intro z hz
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    by_cases h0 : g₂ z = 0
    · have hU1 : IsOpen {w ∈ ball (0 : ℂ) 1 | ‖g₂ w‖ < η} :=
        (hg₂.continuousOn.mono (ball_subset_ball hR.le)).norm.isOpen_inter_preimage
          isOpen_ball isOpen_Iio
      have hzU1 : z ∈ {w ∈ ball (0 : ℂ) 1 | ‖g₂ w‖ < η} := ⟨hz, by rw [h0, norm_zero]; exact hη⟩
      have hb_holo_U1 : DifferentiableOn ℂ b {w ∈ ball (0 : ℂ) 1 | ‖g₂ w‖ < η} := by
        intro w hw
        have hw_d : DifferentiableAt ℝ b w :=
          ((hb_c1 w hw.1).contDiffAt (isOpen_ball.mem_nhds hw.1)).differentiableAt one_ne_zero
        have hw_0 : TauCeti.conjWirtingerDeriv b w 1 = 0 := by
          rw [hb_dbar w hw.1]; simp [μ, hw.2]
        exact ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hw_d).mpr
          hw_0).differentiableWithinAt
      have hev : h_sol =ᶠ[𝓝 z] fun w ↦ g₁ w * b w * expRem (-(g₂ w * b w)) := by
        filter_upwards [hU1.mem_nhds hzU1] with w hw
        exact hh_eq_U w hw.1 hw.2
      have hg₁_at : DifferentiableAt ℂ g₁ z :=
        hg₁.differentiableAt (isOpen_ball.mem_nhds (hsubR hz₁))
      have hg₂_at : DifferentiableAt ℂ g₂ z :=
        hg₂.differentiableAt (isOpen_ball.mem_nhds (hsubR hz₁))
      have hb_at : DifferentiableAt ℂ b z := hb_holo_U1.differentiableAt (hU1.mem_nhds hzU1)
      have hd : DifferentiableAt ℂ (fun w ↦ g₁ w * b w * expRem (-(g₂ w * b w))) z :=
        (hg₁_at.mul hb_at).mul (differentiable_expRem.differentiableAt.comp z
          (hg₂_at.mul hb_at).neg)
      exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hV : IsOpen {w ∈ ball (0 : ℂ) 1 | g₂ w ≠ 0} :=
        (hg₂.continuousOn.mono (ball_subset_ball hR.le)).isOpen_inter_preimage
          isOpen_ball isOpen_ne
      have hev : h_sol =ᶠ[𝓝 z] fun w ↦ (u w - g₁ w) / g₂ w := by
        filter_upwards [hV.mem_nhds ⟨hz, h0⟩] with w hw
        simp [h_sol, hw.2]
      have hg₁_at : DifferentiableAt ℂ g₁ z :=
        hg₁.differentiableAt (isOpen_ball.mem_nhds (hsubR hz₁))
      have hg₂_at : DifferentiableAt ℂ g₂ z :=
        hg₂.differentiableAt (isOpen_ball.mem_nhds (hsubR hz₁))
      have hu_at : DifferentiableAt ℂ u z := hu_holo.differentiableAt (isOpen_ball.mem_nhds hz)
      exact (((hu_at.sub hg₁_at).div hg₂_at h0).congr_of_eventuallyEq hev).differentiableWithinAt
  have hC_ge1 : 1 ≤ C := one_le_complexReduceBound c₀ C₀ η B₁ (B₂ : ℝ)
  have hC_pos : 0 < C := zero_lt_one.trans_le hC_ge1
  have hu_bd : ∀ z ∈ ball (0 : ℂ) 1, C⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ C := by
    intro z hz
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    have hgb : ‖g₂ z * b z‖ ≤ M := by
      rw [norm_mul]
      calc ‖g₂ z‖ * ‖b z‖ ≤ 1 * M :=
            mul_le_mul (hg₂_bd z (ball_subset_closedBall hz)) (hb_bd' z hz)
              (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    have hre_abs : |(g₂ z * b z).re| ≤ M := (Complex.abs_re_le_norm _).trans hgb
    have hnorm_u : ‖u z‖ = ‖F₀ z‖ * Real.exp (g₂ z * b z).re := by
      dsimp only [u]; rw [norm_mul, Complex.norm_exp]
    have hC_ge_u : max C₀ c₀⁻¹ * Real.exp M ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    constructor
    · have hlow_u : (c₀⁻¹ * Real.exp M)⁻¹ ≤ ‖u z‖ := by
        rw [hnorm_u, mul_inv, inv_inv, ← Real.exp_neg]
        exact mul_le_mul (hF₀_low z (hsubR' hz₁))
          (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hre_abs).1]))
          (Real.exp_pos _).le (norm_nonneg _)
      have hle_C : c₀⁻¹ * Real.exp M ≤ C :=
        (mul_le_mul_of_nonneg_right (le_max_right C₀ c₀⁻¹) (Real.exp_pos _).le).trans hC_ge_u
      exact (inv_anti₀ (mul_pos (inv_pos.mpr hc₀) (Real.exp_pos _)) hle_C).trans hlow_u
    · have hup_u : ‖u z‖ ≤ C₀ * Real.exp M := by
        rw [hnorm_u]
        exact mul_le_mul (hF₀_up z hz) (Real.exp_le_exp.mpr ((le_abs_self _).trans hre_abs))
          (Real.exp_pos _).le hC₀.le
      exact hup_u.trans ((mul_le_mul_of_nonneg_right (le_max_left C₀ c₀⁻¹)
        (Real.exp_pos _).le).trans hC_ge_u)
  have hh_bd : ∀ z ∈ ball (0 : ℂ) 1, ‖h_sol z‖ ≤ C := by
    intro z hz
    by_cases hlt : ‖g₂ z‖ < η
    · rw [hh_eq_U z hz hlt, norm_mul, norm_mul]
      have hgb : ‖-(g₂ z * b z)‖ ≤ M := by
        rw [norm_neg, norm_mul]
        calc ‖g₂ z‖ * ‖b z‖ ≤ 1 * M :=
              mul_le_mul (hg₂_bd z (ball_subset_closedBall hz)) (hb_bd' z hz)
                (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have h1 : ‖g₁ z‖ * ‖b z‖ ≤ M := by
        calc ‖g₁ z‖ * ‖b z‖ ≤ 1 * M :=
              mul_le_mul (hg₁_bd z (ball_subset_closedBall hz)) (hb_bd' z hz)
                (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have h2 : ‖expRem (-(g₂ z * b z))‖ ≤ Real.exp M :=
        (norm_expRem_le _).trans (Real.exp_le_exp.mpr hgb)
      have h3 : ‖g₁ z‖ * ‖b z‖ * ‖expRem (-(g₂ z * b z))‖ ≤ M * Real.exp M :=
        mul_le_mul h1 h2 (norm_nonneg _) hM_nn
      exact h3.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · push Not at hlt
      have hne : g₂ z ≠ 0 := norm_pos_iff.mp (hη.trans_le hlt)
      have heq : h_sol z = (u z - g₁ z) / g₂ z := by simp [h_sol, hne]
      rw [heq, norm_div]
      have hgb : ‖g₂ z * b z‖ ≤ M := by
        rw [norm_mul]
        calc ‖g₂ z‖ * ‖b z‖ ≤ 1 * M :=
              mul_le_mul (hg₂_bd z (ball_subset_closedBall hz)) (hb_bd' z hz)
                (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      have hu_up : ‖u z‖ ≤ C₀ * Real.exp M := by
        dsimp only [u]; rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (hF₀_up z hz)
          (Real.exp_le_exp.mpr ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hgb)))
          (Real.exp_pos _).le hC₀.le
      have hnum : ‖u z - g₁ z‖ ≤ C₀ * Real.exp M + 1 := by
        refine (norm_sub_le _ _).trans ?_
        linarith [hg₁_bd z (ball_subset_closedBall hz)]
      have hdiv : ‖u z - g₁ z‖ / ‖g₂ z‖ ≤ (C₀ * Real.exp M + 1) / η :=
        div_le_div₀ (by positivity) hnum hη hlt
      exact hdiv.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hbez : ∀ z ∈ ball (0 : ℂ) 1, g₁ z + h_sol z * g₂ z = u z := fun z hz ↦ by
    have hz₁ : z ∈ ball (0 : ℂ) R₁ := ball_subset_ball hR₁.le hz
    by_cases h0 : g₂ z = 0
    · have hlt : ‖g₂ z‖ < η := by rw [h0, norm_zero]; exact hη
      dsimp only [u]
      rw [hF₀_match z hz₁ hlt, h0, zero_mul, mul_zero, add_zero, Complex.exp_zero, mul_one]
    · simp only [h_sol, h0, ↓reduceIte, div_mul_cancel₀ _ h0, add_sub_cancel]
  exact ⟨u, h_sol, hu_holo, hh_holo, hu_bd, hh_bd, hbez⟩

/-! ### Part 2: Finiteness of Zeros & Reduction of `SmoothComplexTreil` to Nonvanishing on `S¹` -/

/-- A holomorphic function on `ball 0 R` (`0 < R`) that is not identically zero has only finitely
many zeros in `closedBall 0 r` for any `r < R`. -/
lemma finite_zeros_closedBall {R r : ℝ} {f : ℂ → ℂ} (hr : r < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0) :
    Set.Finite {z ∈ closedBall (0 : ℂ) r | f z = 0} := by
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) := hf.analyticOnNhd isOpen_ball
  have hnot0 : ¬ EqOn f 0 (ball (0 : ℂ) R) := by
    obtain ⟨z₀, hz₀, hfz₀⟩ := hne
    intro h0; exact hfz₀ (h0 hz₀)
  have hisol : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧
      (z ∈ closedBall (0 : ℂ) r → z ∈ U ∧ ∀ w ∈ U, w ≠ z → f w ≠ 0) := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · have hzR : z ∈ ball (0 : ℂ) R := closedBall_subset_ball hr hz
      have hnot_freq : ¬ ∃ᶠ w in 𝓝[≠] z, f w = 0 := fun hfreq ↦
        hnot0 (hf_an.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball (0 : ℂ) R).isPreconnected hzR hfreq)
      rw [Filter.not_frequently] at hnot_freq
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnot_freq
      obtain ⟨ε, hε, hball⟩ := hnot_freq
      refine ⟨ball z ε, isOpen_ball, fun _ ↦ ⟨mem_ball_self hε, fun w hw hne_w ↦ ?_⟩⟩
      exact hball (mem_ball.mp hw) hne_w
    · exact ⟨univ, isOpen_univ, fun h ↦ absurd h hz⟩
  choose U hU_open hU_prop using hisol
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover_image
    (fun z _ ↦ hU_open z)
    (fun z hz ↦ Set.mem_biUnion hz (hU_prop z hz).1)
  refine ht_fin.subset fun z hz ↦ ?_
  have hz_cov := ht_cov hz.1
  simp only [mem_iUnion, exists_prop] at hz_cov
  obtain ⟨w, hwt, hzw⟩ := hz_cov
  by_cases hzw_eq : z = w
  · exact hzw_eq ▸ hwt
  · exfalso; exact (hU_prop w (ht_sub hwt)).2 z hzw hzw_eq hz.2

/-- **Reduction to Nonvanishing Boundary Pairs**: to prove `SmoothComplexTreil`, it suffices to
prove it under the additional hypothesis that `g₁` and `g₂` have no zeros on `sphere 0 1`. -/
theorem smoothComplexTreil_of_nonvanishing_sphere
    (hmain : ∀ {δ₀ : ℝ}, 0 < δ₀ →
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ {R₀ : ℝ} {g₁ g₂ : ℂ → ℂ}, 1 < R₀ →
          DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀) →
          DifferentiableOn ℂ g₂ (ball (0 : ℂ) R₀) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1) →
          (∀ z ∈ closedBall (0 : ℂ) 1, ‖g₂ z‖ ≤ 1) →
          (∀ z ∈ closedBall (0 : ℂ) 1, δ₀ ≤ ‖g₁ z‖ + ‖g₂ z‖) →
          (∀ z ∈ sphere (0 : ℂ) 1, g₁ z ≠ 0 ∧ g₂ z ≠ 0) →
          ∃ u h_sol : ℂ → ℂ,
            DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
            DifferentiableOn ℂ h_sol (ball (0 : ℂ) 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1, C⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ C) ∧
            (∀ z ∈ ball (0 : ℂ) 1, ‖h_sol z‖ ≤ C) ∧
            (∀ z ∈ ball (0 : ℂ) 1, g₁ z + h_sol z * g₂ z = u z)) :
    SmoothComplexTreil := by
  intro δ₀ hδ₀
  obtain ⟨C', hC'_ge1, hC'⟩ := hmain (δ₀ := δ₀ / 4) (by positivity)
  have hC'_pos : 0 < C' := zero_lt_one.trans_le hC'_ge1
  set C : ℝ := max (2 * C') (max 1 δ₀⁻¹)
  have hC_ge1 : 1 ≤ C := (le_max_left 1 δ₀⁻¹).trans (le_max_right _ _)
  refine ⟨C, hC_ge1, fun {R₀ g₁ g₂} hR₀ hg₁ hg₂ hbd₁ hbd₂ hlow ↦ ?_⟩
  by_cases hg₂_zero : ∀ z ∈ ball (0 : ℂ) R₀, g₂ z = 0
  · refine ⟨g₁, fun _ ↦ 0, hg₁.mono (ball_subset_ball hR₀.le), differentiableOn_const 0,
      fun z hz ↦ ?_, fun _ _ ↦ by rw [norm_zero]; exact zero_le_one.trans hC_ge1,
      fun z _ ↦ by simp⟩
    have hcb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have h1 := hlow z hcb
    rw [hg₂_zero z (ball_subset_ball hR₀.le hz), norm_zero, add_zero] at h1
    have hCinv : C⁻¹ ≤ δ₀ := by
      have : δ₀⁻¹ ≤ C := (le_max_right 1 δ₀⁻¹).trans (le_max_right _ _)
      simpa using inv_anti₀ (inv_pos.mpr hδ₀) this
    exact ⟨hCinv.trans h1, (hbd₁ z hcb).trans hC_ge1⟩
  · by_cases hg₁_zero : ∀ z ∈ ball (0 : ℂ) R₀, g₁ z = 0
    · refine ⟨g₂, fun _ ↦ 1, hg₂.mono (ball_subset_ball hR₀.le), differentiableOn_const 1,
        fun z hz ↦ ?_, fun _ _ ↦ by rw [norm_one]; exact hC_ge1,
        fun z hz ↦ by simp [hg₁_zero z (ball_subset_ball hR₀.le hz)]⟩
      have hcb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
      have h1 := hlow z hcb
      rw [hg₁_zero z (ball_subset_ball hR₀.le hz), norm_zero, zero_add] at h1
      have hCinv : C⁻¹ ≤ δ₀ := by
        have : δ₀⁻¹ ≤ C := (le_max_right 1 δ₀⁻¹).trans (le_max_right _ _)
        simpa using inv_anti₀ (inv_pos.mpr hδ₀) this
      exact ⟨hCinv.trans h1, (hbd₂ z hcb).trans hC_ge1⟩
    · push Not at hg₁_zero hg₂_zero
      -- Choose `R₁ ∈ (1, R₀)` preserving `‖g_j‖ ≤ 2` and `δ₀/2 ≤ ‖g₁‖ + ‖g₂‖` on `closedBall 0 R₁`.
      have hopen : IsOpen {z ∈ ball (0 : ℂ) R₀ |
          ‖g₁ z‖ < 2 ∧ ‖g₂ z‖ < 2 ∧ δ₀ / 2 < ‖g₁ z‖ + ‖g₂ z‖} := by
        have h1 := hg₁.continuousOn.norm.isOpen_inter_preimage isOpen_ball
          (isOpen_Iio (a := (2 : ℝ)))
        have h2 := hg₂.continuousOn.norm.isOpen_inter_preimage isOpen_ball
          (isOpen_Iio (a := (2 : ℝ)))
        have h3 := (hg₁.continuousOn.norm.add hg₂.continuousOn.norm).isOpen_inter_preimage
          isOpen_ball (isOpen_Ioi (a := δ₀ / 2))
        convert (h1.inter h2).inter h3 using 1
        ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
      have hcb_sub : closedBall (0 : ℂ) 1 ⊆
          {z ∈ ball (0 : ℂ) R₀ | ‖g₁ z‖ < 2 ∧ ‖g₂ z‖ < 2 ∧ δ₀ / 2 < ‖g₁ z‖ + ‖g₂ z‖} :=
        fun z hz ↦ ⟨closedBall_subset_ball hR₀ hz, (hbd₁ z hz).trans_lt (by norm_num),
          (hbd₂ z hz).trans_lt (by norm_num), by linarith [hlow z hz]⟩
      obtain ⟨δb, hδb_pos, hδb_sub⟩ :=
        (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen hcb_sub
      set R₁ : ℝ := min ((1 + R₀) / 2) (1 + δb / 2)
      have hR₁_gt1 : 1 < R₁ := lt_min (by linarith) (by linarith)
      have hR₁_ltR₀ : R₁ < R₀ := (min_le_left _ _).trans_lt (by linarith)
      -- Zeros of `g₁` and `g₂` in `closedBall 0 R₁` are finite, so some `r ∈ (1, R₁)` avoids them.
      have hfin₁ := finite_zeros_closedBall hR₁_ltR₀ hg₁ hg₁_zero
      have hfin₂ := finite_zeros_closedBall hR₁_ltR₀ hg₂ hg₂_zero
      have hfin_norms : Set.Finite
          ((fun z : ℂ ↦ ‖z‖) '' ({z ∈ closedBall (0 : ℂ) R₁ | g₁ z = 0} ∪
            {z ∈ closedBall (0 : ℂ) R₁ | g₂ z = 0})) :=
        (hfin₁.union hfin₂).image _
      have hinf : (Ioo (1 : ℝ) R₁).Infinite := Set.Ioo_infinite hR₁_gt1
      obtain ⟨r, hr_mem, hr_avoid⟩ := (hinf.sdiff hfin_norms).nonempty
      have hr_gt1 : 1 < r := hr_mem.1
      have hr_ltR₁ : r < R₁ := hr_mem.2
      have hr_pos : 0 < r := zero_lt_one.trans hr_gt1
      have hr_ltR₀ : r < R₀ := hr_ltR₁.trans hR₁_ltR₀
      have hr_bds : ∀ z ∈ closedBall (0 : ℂ) r,
          ‖g₁ z‖ ≤ 2 ∧ ‖g₂ z‖ ≤ 2 ∧ δ₀ / 2 ≤ ‖g₁ z‖ + ‖g₂ z‖ := by
        intro z hz
        have hth : z ∈ thickening δb (closedBall (0 : ℂ) 1) := by
          rw [mem_thickening_iff_infDist_lt (nonempty_closedBall.mpr zero_le_one)]
          by_cases h1 : ‖z‖ ≤ 1
          · rw [Metric.infDist_zero_of_mem (mem_closedBall_zero_iff.mpr h1)]; exact hδb_pos
          · push Not at h1
            have hp : 0 < ‖z‖ := zero_lt_one.trans h1
            let w : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
            have hw : w ∈ closedBall (0 : ℂ) 1 := by
              rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
            have hd : dist z w = ‖z‖ - 1 := by
              rw [dist_eq_norm, show z - w = ((1 - ‖z‖⁻¹ : ℝ) : ℂ) * z by simp [w]; ring,
                norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
                sub_mul, one_mul, inv_mul_cancel₀ hp.ne']
            have hle : ‖z‖ ≤ 1 + δb / 2 :=
              (mem_closedBall_zero_iff.mp hz).trans (hr_ltR₁.le.trans (min_le_right _ _))
            exact (Metric.infDist_le_dist_of_mem hw).trans_lt (by rw [hd]; linarith)
        have h3 := (hδb_sub hth).2
        exact ⟨h3.1.le, h3.2.1.le, h3.2.2.le⟩
      -- Rescale to `ball 0 (R₀ / r)` and invoke `hC'`.
      let f₁ : ℂ → ℂ := fun z ↦ g₁ ((r : ℂ) * z) / 2
      let f₂ : ℂ → ℂ := fun z ↦ g₂ ((r : ℂ) * z) / 2
      have hRr : 1 < R₀ / r := (one_lt_div hr_pos).mpr hr_ltR₀
      have hmul_maps : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) (R₀ / r))
          (ball (0 : ℂ) R₀) := fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact (lt_div_iff₀' hr_pos).mp (mem_ball_zero_iff.mp hz)
      have hf₁_diff : DifferentiableOn ℂ f₁ (ball (0 : ℂ) (R₀ / r)) :=
        (hg₁.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn hmul_maps).div_const 2
      have hf₂_diff : DifferentiableOn ℂ f₂ (ball (0 : ℂ) (R₀ / r)) :=
        (hg₂.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn hmul_maps).div_const 2
      have hscale_cb : ∀ z ∈ closedBall (0 : ℂ) 1, (r : ℂ) * z ∈ closedBall (0 : ℂ) r :=
        fun z hz ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hr_pos]
          calc r * ‖z‖ ≤ r * 1 :=
                mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr_pos.le
            _ = r := mul_one r
      have hne_sph : ∀ z ∈ sphere (0 : ℂ) 1, f₁ z ≠ 0 ∧ f₂ z ≠ 0 := by
        intro z hz
        have hw_norm : ‖(r : ℂ) * z‖ = r := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
            mem_sphere_zero_iff_norm.mp hz, mul_one]
        have hw_cb : (r : ℂ) * z ∈ closedBall (0 : ℂ) R₁ := by
          rw [mem_closedBall_zero_iff, hw_norm]; exact hr_ltR₁.le
        have h1 : g₁ ((r : ℂ) * z) ≠ 0 := fun h0 ↦
          hr_avoid ⟨(r : ℂ) * z, Or.inl ⟨hw_cb, h0⟩, hw_norm⟩
        have h2 : g₂ ((r : ℂ) * z) ≠ 0 := fun h0 ↦
          hr_avoid ⟨(r : ℂ) * z, Or.inr ⟨hw_cb, h0⟩, hw_norm⟩
        exact ⟨div_ne_zero h1 two_ne_zero, div_ne_zero h2 two_ne_zero⟩
      obtain ⟨u₀, h₀, hu₀_diff, hh₀_diff, hu₀_bd, hh₀_bd, hbez₀⟩ :=
        hC' hRr hf₁_diff hf₂_diff
          (fun z hz ↦ by
            dsimp only [f₁]; rw [norm_div, Complex.norm_ofNat]
            linarith [(hr_bds _ (hscale_cb z hz)).1])
          (fun z hz ↦ by
            dsimp only [f₂]; rw [norm_div, Complex.norm_ofNat]
            linarith [(hr_bds _ (hscale_cb z hz)).2.1])
          (fun z hz ↦ by
            dsimp only [f₁, f₂]; rw [norm_div, norm_div, Complex.norm_ofNat]
            linarith [(hr_bds _ (hscale_cb z hz)).2.2])
          hne_sph
      -- Pull back from `ball 0 1` via `z ↦ z / r` (which maps `ball 0 1` into `ball 0 1`).
      let u : ℂ → ℂ := fun z ↦ 2 * u₀ (z / (r : ℂ))
      let h_sol : ℂ → ℂ := fun z ↦ h₀ (z / (r : ℂ))
      have hdiv_maps : MapsTo (fun z : ℂ ↦ z / (r : ℂ)) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
        fun z hz ↦ by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
          calc ‖z‖ / r < 1 / r := div_lt_div_of_pos_right (mem_ball_zero_iff.mp hz) hr_pos
            _ ≤ 1 := by rw [div_le_one hr_pos]; exact hr_gt1.le
      refine ⟨u, h_sol,
        (hu₀_diff.comp (differentiable_id.div_const _).differentiableOn hdiv_maps).const_mul 2,
        hh₀_diff.comp (differentiable_id.div_const _).differentiableOn hdiv_maps,
        fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
      · have h1 := hu₀_bd _ (hdiv_maps hz)
        dsimp only [u]; rw [norm_mul, Complex.norm_ofNat]
        have h2C_le : 2 * C' ≤ C := le_max_left _ _
        constructor
        · calc C⁻¹ ≤ (2 * C')⁻¹ := inv_anti₀ (by positivity) h2C_le
            _ ≤ C'⁻¹ := inv_anti₀ hC'_pos (by linarith)
            _ ≤ 2 * C'⁻¹ := by linarith [inv_pos.mpr hC'_pos]
            _ ≤ 2 * ‖u₀ (z / (r : ℂ))‖ := by linarith [h1.1]
        · exact (by linarith [h1.2] : 2 * ‖u₀ (z / (r : ℂ))‖ ≤ 2 * C').trans h2C_le
      · exact (hh₀_bd _ (hdiv_maps hz)).trans ((by linarith : C' ≤ 2 * C').trans (le_max_left _ _))
      · have h1 := hbez₀ (z / (r : ℂ)) (hdiv_maps hz)
        have hmul : (r : ℂ) * (z / (r : ℂ)) = z :=
          mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos.ne')
        dsimp only [f₁, f₂] at h1
        rw [hmul] at h1
        dsimp only [u, h_sol]
        linear_combination 2 * h1

/-! ### Part 3: Finite Blaschke–Outer Factorization and Poisson Representation -/

private lemma analyticOrderAt_ne_top_of_ne_zero {R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hne : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0) (hz : z ∈ ball (0 : ℂ) R) :
    analyticOrderAt f z ≠ ⊤ := by
  intro htop
  have hev : f =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have h0 : EqOn f 0 (ball (0 : ℂ) R) :=
    (hf.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) R).isPreconnected hz hev
  obtain ⟨z₀, hz₀, hfz₀⟩ := hne
  exact hfz₀ (h0 hz₀)

private lemma analyticOrderAt_blaschkeFactor_self {a : ℂ} (ha : ‖a‖ < 1) :
    analyticOrderAt (blaschkeFactor a) a = 1 := by
  have hden_ne : 1 - conj a * a ≠ 0 := by
    have hlt : ‖conj a * a‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a]
    intro h0
    have : conj a * a = 1 := by linear_combination -h0
    rw [this, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hden_an : AnalyticAt ℂ (fun z : ℂ ↦ (1 - conj a * z)⁻¹) a :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden_ne
  have hden_ord : analyticOrderAt (fun z : ℂ ↦ (1 - conj a * z)⁻¹) a = 0 :=
    analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero hden_ne))
  have hlin_an : AnalyticAt ℂ (fun z : ℂ ↦ z - a) a := analyticAt_id.sub analyticAt_const
  have hlin_ord : analyticOrderAt (fun z : ℂ ↦ z - a) a = 1 := by
    simp
  have heq : blaschkeFactor a = (fun z : ℂ ↦ z - a) * (fun z : ℂ ↦ (1 - conj a * z)⁻¹) := by
    ext z; simp [blaschkeFactor_def, div_eq_mul_inv]
  rw [heq, analyticOrderAt_mul hlin_an hden_an, hlin_ord, hden_ord, add_zero]

/-- **Finite Blaschke–Outer Factorization**: every holomorphic function `f` on `ball 0 R`
(`1 < R`) with `‖f‖ ≤ 1` on `closedBall 0 1` and `f ≠ 0` on `sphere 0 1` factors as
`f = blaschkeProduct 1 A * O` on `closedBall 0 1`, where `A` is a multiset of zeros in `ball 0 1`
and `O` is holomorphic on `ball 0 R`, nonvanishing on `closedBall 0 1`, and bounded by `1` on
`closedBall 0 1`. -/
theorem exists_finiteBlaschke_factorization {R : ℝ} {f : ℂ → ℂ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) R))
    (hbd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1)
    (hne : ∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0) :
    ∃ (A : Multiset ℂ) (O : ℂ → ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      DifferentiableOn ℂ O (ball (0 : ℂ) R) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, O z ≠ 0) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖O z‖ ≤ 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct 1 A z * O z) := by
  have hmain : ∀ (N : ℕ) (f : ℂ → ℂ),
      DifferentiableOn ℂ f (ball (0 : ℂ) R) →
      (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 1) →
      (∀ z ∈ sphere (0 : ℂ) 1, f z ≠ 0) →
      (∀ (hfin : Set.Finite {z ∈ closedBall (0 : ℂ) 1 | f z = 0}),
        ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z ≤ N) →
      ∃ (A : Multiset ℂ) (O : ℂ → ℂ),
        IsUnitDiscBlaschkeZeros A ∧
        DifferentiableOn ℂ O (ball (0 : ℂ) R) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, O z ≠ 0) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖O z‖ ≤ 1) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct 1 A z * O z) := by
    intro N
    induction N with
    | zero =>
      intro f hf hbd hne hord
      have hne_ex : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0 :=
        ⟨1, mem_ball_zero_iff.mpr (by simpa using hR), hne 1 (by simp)⟩
      have hfin := finite_zeros_closedBall hR hf hne_ex
      have hsum0 : ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z = 0 :=
        Nat.le_zero.mp (hord hfin)
      have hf_ne_cb : ∀ z ∈ closedBall (0 : ℂ) 1, f z ≠ 0 := by
        intro z hz hfz0
        have hz_mem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hfz0⟩
        have hord_z : analyticOrderNatAt f z = 0 :=
          (Finset.sum_eq_zero_iff.mp hsum0) z hz_mem
        have hntop : analyticOrderAt f z ≠ ⊤ :=
          analyticOrderAt_ne_top_of_ne_zero hf hne_ex (closedBall_subset_ball hR hz)
        have hord_enat : analyticOrderAt f z = 0 := by
          rw [← ENat.natCast_toNat hntop]
          change ((analyticOrderNatAt f z : ℕ) : ℕ∞) = 0
          rw [hord_z]; rfl
        rcases analyticOrderAt_eq_zero.mp hord_enat with hnot | hne0
        · exact hnot ((hf.analyticOnNhd isOpen_ball) z (closedBall_subset_ball hR hz))
        · exact hne0 hfz0
      refine ⟨0, f, isUnitDiscBlaschkeZeros_zero, hf, hf_ne_cb, hbd, fun z _ ↦ ?_⟩
      simp [blaschkeProduct_zero]
    | succ k ih =>
      intro f hf hbd hne hord
      have hne_ex : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0 :=
        ⟨1, mem_ball_zero_iff.mpr (by simpa using hR), hne 1 (by simp)⟩
      have hfin := finite_zeros_closedBall hR hf hne_ex
      by_cases hempty : hfin.toFinset = ∅
      · refine ⟨0, f, isUnitDiscBlaschkeZeros_zero, hf, fun z hz hfz0 ↦ ?_, hbd, fun z _ ↦ ?_⟩
        · have : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hfz0⟩
          rw [hempty] at this; exact Finset.notMem_empty z this
        · simp [blaschkeProduct_zero]
      · obtain ⟨a, ha_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have ha_zero : a ∈ closedBall (0 : ℂ) 1 ∧ f a = 0 := hfin.mem_toFinset.mp ha_mem
        have ha_lt1 : ‖a‖ < 1 := by
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp ha_zero.1) with hlt | heq
          · exact hlt
          · exfalso; exact hne a (mem_sphere_zero_iff_norm.mpr heq) ha_zero.2
        have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha_lt1
        have ha_ballR : a ∈ ball (0 : ℂ) R := ball_subset_ball hR.le ha_ball
        -- Peel off the single Blaschke factor `blaschkeFactor a`.
        let g : ℂ → ℂ := fun z ↦ dslope f a z * (1 - conj a * z)
        have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
          ((differentiableOn_dslope (isOpen_ball.mem_nhds ha_ballR)).mpr hf).mul
            ((differentiableOn_const 1).sub ((differentiableOn_const (conj a)).mul
              differentiableOn_id))
        have hfac : ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeFactor a z * g z := by
          intro z hz
          by_cases hza : z = a
          · rw [hza, ha_zero.2, blaschkeFactor_self, zero_mul]
          · have hden_ne : 1 - conj a * z ≠ 0 := by
              have hlt : ‖conj a * z‖ < 1 := by
                rw [norm_mul, Complex.norm_conj]
                calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 :=
                      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg a)
                  _ = ‖a‖ := mul_one _
                  _ < 1 := ha_lt1
              intro h0
              have : conj a * z = 1 := by linear_combination -h0
              rw [this, norm_one] at hlt; exact lt_irrefl 1 hlt
            have hden_ne' : 1 - z * conj a ≠ 0 := by rwa [mul_comm z (conj a)]
            dsimp only [g]
            rw [blaschkeFactor_def, dslope_of_ne _ hza, slope_def_field, ha_zero.2, sub_zero]
            have hsub_ne : z - a ≠ 0 := sub_ne_zero.mpr hza
            field_simp [hden_ne, hden_ne', hsub_ne]
        have hg_ne_sph : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0 := fun z hz hg0 ↦ by
          have := hfac z (sphere_subset_closedBall hz)
          rw [hg0, mul_zero] at this
          exact hne z hz this
        have hg_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
          have hg_sph : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖g z‖ ≤ 1 := by
            intro z hz
            rw [frontier_ball (0 : ℂ) one_ne_zero] at hz
            have hf_eq := hfac z (sphere_subset_closedBall hz)
            have hb1 : ‖blaschkeFactor a z‖ = 1 := norm_blaschkeFactor_eq_one ha_lt1 hz
            have hng : ‖g z‖ = ‖f z‖ := by
              have := congrArg norm hf_eq
              rw [norm_mul, hb1, one_mul] at this
              exact this.symm
            rw [hng]
            exact hbd z (sphere_subset_closedBall hz)
          have hdiffCl : DiffContOnCl ℂ g (ball (0 : ℂ) 1) :=
            (hg_diff.mono (closedBall_subset_ball hR)).diffContOnCl_ball subset_rfl
          intro z hz
          rw [← closure_ball (0 : ℂ) one_ne_zero] at hz
          exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiffCl hg_sph hz
        have hg_ord_le : ∀ (hfing : Set.Finite {z ∈ closedBall (0 : ℂ) 1 | g z = 0}),
            ∑ z ∈ hfing.toFinset, analyticOrderNatAt g z ≤ k := by
          intro hfing
          have hsub_fin : hfing.toFinset ⊆ hfin.toFinset := by
            intro z hz
            have hgz := hfing.mem_toFinset.mp hz
            exact hfin.mem_toFinset.mpr ⟨hgz.1, by rw [hfac z hgz.1, hgz.2, mul_zero]⟩
          have hg_ne_ex : ∃ z₀ ∈ ball (0 : ℂ) R, g z₀ ≠ 0 :=
            ⟨1, mem_ball_zero_iff.mpr (by simpa using hR), hg_ne_sph 1 (by simp)⟩
          have hord_add : ∀ z ∈ hfin.toFinset,
              analyticOrderNatAt f z =
                analyticOrderNatAt (blaschkeFactor a) z + analyticOrderNatAt g z := by
            intro z hz
            have hz_zero := hfin.mem_toFinset.mp hz
            have hz_lt1 : ‖z‖ < 1 := by
              rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz_zero.1) with hlt | heq
              · exact hlt
              · exfalso; exact hne z (mem_sphere_zero_iff_norm.mpr heq) hz_zero.2
            have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hz_lt1
            have hz_ballR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz_ball
            have hev : f =ᶠ[𝓝 z] blaschkeFactor a * g := by
              filter_upwards [isOpen_ball.mem_nhds hz_ball] with w hw
              exact hfac w (ball_subset_closedBall hw)
            have hba_an : AnalyticAt ℂ (blaschkeFactor a) z :=
              analyticOnNhd_blaschkeFactor a z (by
                have hlt : ‖conj a * z‖ < 1 := by
                  rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
                intro h0; rw [h0, norm_one] at hlt; exact lt_irrefl 1 hlt)
            have hg_an : AnalyticAt ℂ g z := (hg_diff.analyticOnNhd isOpen_ball) z hz_ballR
            have hba_ntop : analyticOrderAt (blaschkeFactor a) z ≠ ⊤ := by
              by_cases hza : z = a
              · rw [hza, analyticOrderAt_blaschkeFactor_self ha_lt1]; exact WithTop.coe_ne_top
              · have hne_ba : blaschkeFactor a z ≠ 0 := by
                  rw [blaschkeFactor_def]
                  refine div_ne_zero (sub_ne_zero.mpr hza) ?_
                  have hlt : ‖conj a * z‖ < 1 := by
                    rw [norm_mul, Complex.norm_conj]; nlinarith [norm_nonneg a, norm_nonneg z]
                  intro h0
                  have : conj a * z = 1 := by linear_combination -h0
                  rw [this, norm_one] at hlt; exact lt_irrefl 1 hlt
                rw [analyticOrderAt_eq_zero.mpr (Or.inr hne_ba)]
                exact WithTop.coe_ne_top
            have hg_ntop : analyticOrderAt g z ≠ ⊤ :=
              analyticOrderAt_ne_top_of_ne_zero hg_diff hg_ne_ex hz_ballR
            have hcongr : analyticOrderNatAt f z =
                analyticOrderNatAt (blaschkeFactor a * g) z := by
              simp [analyticOrderNatAt, analyticOrderAt_congr hev]
            rw [hcongr, analyticOrderNatAt_mul hba_an hg_an hba_ntop hg_ntop]
          have hba_a : analyticOrderNatAt (blaschkeFactor a) a = 1 := by
            simp [analyticOrderNatAt, analyticOrderAt_blaschkeFactor_self ha_lt1]
          have hsum_eq : ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z =
              (∑ z ∈ hfin.toFinset, analyticOrderNatAt (blaschkeFactor a) z) +
                ∑ z ∈ hfin.toFinset, analyticOrderNatAt g z := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl hord_add
          have hba_ge1 : 1 ≤ ∑ z ∈ hfin.toFinset, analyticOrderNatAt (blaschkeFactor a) z := by
            rw [← hba_a]
            exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ha_mem
          have hle_sum : ∑ z ∈ hfing.toFinset, analyticOrderNatAt g z ≤
              ∑ z ∈ hfin.toFinset, analyticOrderNatAt g z :=
            Finset.sum_le_sum_of_subset hsub_fin
          have hfk : ∑ z ∈ hfin.toFinset, analyticOrderNatAt f z ≤ k + 1 := hord hfin
          omega
        obtain ⟨A', O, hA', hO_diff, hO_ne, hO_bd, hO_fac⟩ := ih g hg_diff hg_bd hg_ne_sph hg_ord_le
        refine ⟨a ::ₘ A', O, isUnitDiscBlaschkeZeros_cons.mpr ⟨ha_lt1, hA'⟩, hO_diff, hO_ne, hO_bd,
          fun z hz ↦ ?_⟩
        rw [blaschkeProduct_cons, mul_assoc, ← hO_fac z hz, hfac z hz]
  have hne_ex : ∃ z₀ ∈ ball (0 : ℂ) R, f z₀ ≠ 0 :=
    ⟨1, mem_ball_zero_iff.mpr (by simpa using hR), hne 1 (by simp)⟩
  have hfin0 := finite_zeros_closedBall hR hf hne_ex
  exact hmain (∑ z ∈ hfin0.toFinset, analyticOrderNatAt f z) f hf hbd hne fun hfin ↦ by
    have hset : hfin.toFinset = hfin0.toFinset := by ext z; simp
    rw [hset]

/-- **Poisson Representation of the Outer Factor**: if `f = blaschkeProduct 1 A * O` on
`closedBall 0 1` with `IsUnitDiscBlaschkeZeros A` and `O` holomorphic and nonvanishing on
`closedBall 0 1`, then `-log ‖O z‖` equals the planar Poisson integral of `-log ‖f ·‖` on
`ball 0 1`. -/
theorem neg_log_norm_outer_eq_planarPoissonIntegral {R : ℝ} {A : Multiset ℂ} {f O : ℂ → ℂ}
    (hR : 1 < R) (hA : IsUnitDiscBlaschkeZeros A)
    (hO_diff : DifferentiableOn ℂ O (ball (0 : ℂ) R))
    (hO_ne : ∀ z ∈ closedBall (0 : ℂ) 1, O z ≠ 0)
    (hfac : ∀ z ∈ closedBall (0 : ℂ) 1, f z = blaschkeProduct 1 A z * O z)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    -Real.log ‖O z‖ = TauCeti.planarPoissonIntegral (fun w ↦ -Real.log ‖f w‖) 0 1 z := by
  have hO_an : AnalyticOnNhd ℂ O (closedBall (0 : ℂ) 1) :=
    (hO_diff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hR)
  have hharm :
      InnerProductSpace.HarmonicOnNhd (fun w ↦ -Real.log ‖O w‖) (closedBall (0 : ℂ) 1) :=
    fun w hw ↦ ((hO_an w hw).harmonicAt_log_norm (hO_ne w hw)).neg
  have hpois := hharm.circleAverage_poissonKernel_smul hz
  rw [TauCeti.planarPoissonIntegral_def, ← hpois]
  refine Real.circleAverage_congr_sphere fun w hw ↦ ?_
  have hw_sph : w ∈ sphere (0 : ℂ) 1 := by simpa using hw
  have hnorm_eq : ‖f w‖ = ‖O w‖ := by
    rw [hfac w (sphere_subset_closedBall hw_sph), norm_mul,
      norm_blaschkeProduct_eq_one 1 hA hw_sph, one_mul]
  simp [hnorm_eq]

end Complex.WickBlaschke
