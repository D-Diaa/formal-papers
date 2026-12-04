/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.NonlinearGoursat.LinearVolterra

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Compactness.Normed

/-!
# Collar Uniqueness and Second-Derivative Estimates for Nonlinear Goursat Continuation

This module establishes the quantitative uniqueness lemma on overlapping rectangles inside the
`ρ`-thickening of a compact enclosure `R ×ˢ K_D`, together with the Grönwall-based second-derivative
and collar-ball estimates (`‖∂_r^2 u‖ ≤ G_2`, `‖∂_l^2 u‖ ≤ G_2`, and `ρ / 2`-ball enclosure on the
`δ`-collar) used for finite-grid rectangular continuation.

## Main declarations

* `TauCeti.PDE.rectEnclosure_uniq_ball`: uniqueness of two nonlinear Goursat solutions on a compact
  rectangle inside the `ρ / 2`- and `ρ`-ball thickenings of `R ×ˢ K_D` when they agree on crossing
  characteristic lines.
* `TauCeti.PDE.rectEnclosure_collar_ball_and_G2`: uniform `ρ / 2`-ball membership and first- and
  second-order derivative bounds (`B_K'`, `G_2`) on an open rectangle inside the `δ`-collar of `R`
  from an a priori compact enclosure on `U' ∩ R`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

section CollarEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness of two nonlinear Goursat solutions on a compact rectangle `Icc a₁ b₁ ×ˢ Icc c₁ d₁`
when `u₁` stays in the `ρ / 2`-ball thickening and `u₂` stays in the `ρ`-ball thickening of
`R ×ˢ K_D` and both agree on the crossing characteristic lines `y = y₀` and `x = x₀`. -/
theorem rectEnclosure_uniq_ball [CompleteSpace E]
    {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)} {Ω : Set (ℝ × ℝ)} {D : Set (E × E × E)}
    {H : ℝ × ℝ → E → E → E → E} {ρ M_DF M_H L_H L_unif : ℝ}
    (hρ : 0 < ρ) (hMH : 0 ≤ M_H) (hM_LH : M_DF ≤ L_H)
    (hL_unif : 0 ≤ L_unif) (hLu1 : L_H ≤ L_unif) (hLu2 : 4 * M_H / ρ ≤ L_unif)
    (hRK_ball : ∀ z₀ ∈ R ×ˢ K_D, ∀ z ∈ Metric.ball z₀ ρ,
      z ∈ Ω ×ˢ D ∧ ‖fderiv ℝ (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) z‖ ≤ M_DF ∧
        ‖H z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ M_H)
    (hRK_lip_ball : ∀ z₀ ∈ R ×ˢ K_D, ∀ z₁ ∈ Metric.ball z₀ ρ, ∀ z₂ ∈ Metric.ball z₀ ρ,
      ‖H z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2 - H z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2‖ ≤ M_DF * ‖z₁ - z₂‖)
    {a₁ b₁ c₁ d₁ x₀ y₀ : ℝ} {u₁ u₂ : ℝ × ℝ → E} {U₁ U₂ : Set (ℝ × ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hx0 : x₀ ∈ Icc a₁ b₁) (hy0 : y₀ ∈ Icc c₁ d₁)
    (hsub1 : Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₁) (hsub2 : Icc a₁ b₁ ×ˢ Icc c₁ d₁ ⊆ U₂)
    (hu1 : IsNonlinearGoursatSolOn H u₁ U₁) (hu2 : IsNonlinearGoursatSolOn H u₂ U₂)
    (hK1 : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
      ∃ z₀ ∈ R ×ˢ K_D, (p, u₁ p, partialFst u₁ p, partialSnd u₁ p) ∈ Metric.ball z₀ (ρ / 2))
    (hK2 : ∀ p ∈ Icc a₁ b₁ ×ˢ Icc c₁ d₁,
      ∃ z₀ ∈ R ×ˢ K_D, (p, u₂ p, partialFst u₂ p, partialSnd u₂ p) ∈ Metric.ball z₀ ρ)
    (hhor : ∀ r ∈ Icc a₁ b₁, u₁ (r, y₀) = u₂ (r, y₀))
    (hver : ∀ l ∈ Icc c₁ d₁, u₁ (x₀, l) = u₂ (x₀, l)) :
    EqOn u₁ u₂ (Icc a₁ b₁ ×ˢ Icc c₁ d₁) := by
  refine eqOn_of_isNonlinearGoursatSolOn_rect_base (hU₁.inter hU₂) hx0 hy0
    (subset_inter hsub1 hsub2) (hu1.mono inter_subset_left) (hu2.mono inter_subset_right)
    hver hhor hL_unif fun p hp ↦ ?_
  let z₁ : (ℝ × ℝ) × E × E × E := (p, u₁ p, partialFst u₁ p, partialSnd u₁ p)
  let z₂ : (ℝ × ℝ) × E × E × E := (p, u₂ p, partialFst u₂ p, partialSnd u₂ p)
  obtain ⟨z₀₁, hz01, hz1_b⟩ := hK1 p hp
  obtain ⟨z₀₂, hz02, hz2_b⟩ := hK2 p hp
  have hsum_ge : ‖z₁ - z₂‖ ≤
      ‖u₁ p - u₂ p‖ + ‖partialFst u₁ p - partialFst u₂ p‖ +
        ‖partialSnd u₁ p - partialSnd u₂ p‖ := by
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · rw [show (z₁ - z₂).1 = (0 : ℝ × ℝ) from sub_self p, norm_zero]; positivity
    · change ‖u₁ p - u₂ p‖ ≤ _; linarith [norm_nonneg (partialFst u₁ p - partialFst u₂ p),
        norm_nonneg (partialSnd u₁ p - partialSnd u₂ p)]
    · change ‖partialFst u₁ p - partialFst u₂ p‖ ≤ _; linarith [norm_nonneg (u₁ p - u₂ p),
        norm_nonneg (partialSnd u₁ p - partialSnd u₂ p)]
    · change ‖partialSnd u₁ p - partialSnd u₂ p‖ ≤ _; linarith [norm_nonneg (u₁ p - u₂ p),
        norm_nonneg (partialFst u₁ p - partialFst u₂ p)]
  by_cases hclose : ‖z₁ - z₂‖ < ρ / 2
  · have hz1_full : z₁ ∈ Metric.ball z₀₁ ρ :=
      Metric.ball_subset_ball (half_le_self hρ.le) hz1_b
    have hz2_full : z₂ ∈ Metric.ball z₀₁ ρ := by
      rw [Metric.mem_ball] at hz1_b ⊢
      calc dist z₂ z₀₁ ≤ dist z₂ z₁ + dist z₁ z₀₁ := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 2 := by rw [dist_eq_norm, norm_sub_rev]; exact add_lt_add hclose hz1_b
        _ = ρ := by ring
    have hlip := hRK_lip_ball z₀₁ hz01 z₁ hz1_full z₂ hz2_full
    calc ‖H z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2 - H z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2‖
        ≤ M_DF * ‖z₁ - z₂‖ := hlip
      _ ≤ L_H * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hM_LH (norm_nonneg _)
      _ ≤ L_unif * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hLu1 (norm_nonneg _)
      _ ≤ L_unif * (‖u₁ p - u₂ p‖ + ‖partialFst u₁ p - partialFst u₂ p‖ +
            ‖partialSnd u₁ p - partialSnd u₂ p‖) :=
          mul_le_mul_of_nonneg_left hsum_ge hL_unif
  · replace hclose : ρ / 2 ≤ ‖z₁ - z₂‖ := le_of_not_gt hclose
    have hhalf : ρ / 2 ≤ ρ := half_le_self hρ.le
    have hbd1 : ‖H z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2‖ ≤ M_H :=
      (hRK_ball z₀₁ hz01 z₁ (Metric.ball_subset_ball hhalf hz1_b)).2.2
    have hbd2 : ‖H z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2‖ ≤ M_H :=
      (hRK_ball z₀₂ hz02 z₂ hz2_b).2.2
    have hdiff_le : ‖H z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2 - H z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2‖ ≤ 2 * M_H :=
      le_trans (norm_sub_le _ _) (two_mul M_H ▸ add_le_add hbd1 hbd2)
    have hdiv_nn : 0 ≤ 4 * M_H / ρ := div_nonneg (mul_nonneg (by norm_num) hMH) hρ.le
    have hdiv_le : 2 * M_H ≤ (4 * M_H / ρ) * ‖z₁ - z₂‖ := by
      have h1 : 2 * M_H = (4 * M_H / ρ) * (ρ / 2) := by
        field_simp [hρ.ne']; ring
      exact h1 ▸ mul_le_mul_of_nonneg_left hclose hdiv_nn
    calc ‖H z₁.1 z₁.2.1 z₁.2.2.1 z₁.2.2.2 - H z₂.1 z₂.2.1 z₂.2.2.1 z₂.2.2.2‖
        ≤ (4 * M_H / ρ) * ‖z₁ - z₂‖ := le_trans hdiff_le hdiv_le
      _ ≤ L_unif * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_right hLu2 (norm_nonneg _)
      _ ≤ L_unif * (‖u₁ p - u₂ p‖ + ‖partialFst u₁ p - partialFst u₂ p‖ +
            ‖partialSnd u₁ p - partialSnd u₂ p‖) :=
          mul_le_mul_of_nonneg_left hsum_ge hL_unif

omit [NormedSpace ℝ E] in
private theorem rectEnclosure_strip_nbhd_vert
    {U' : Set (ℝ × ℝ)} {D : Set (E × E × E)} {u_loc v w : ℝ × ℝ → E}
    (hU' : IsOpen U') (hD : IsOpen D)
    (hcont : ContinuousOn (fun z : ℝ × ℝ ↦ (u_loc z, v z, w z)) U')
    {x₀ c₀ d₀ : ℝ}
    (hseg : ∀ s ∈ Set.uIcc c₀ d₀, (x₀, s) ∈ U' ∧ (u_loc (x₀, s), v (x₀, s), w (x₀, s)) ∈ D) :
    ∃ ε > 0, x₀ ∈ Ioo (x₀ - ε) (x₀ + ε) ∧
      c₀ ∈ Ioo (min c₀ d₀ - ε) (max c₀ d₀ + ε) ∧
      d₀ ∈ Ioo (min c₀ d₀ - ε) (max c₀ d₀ + ε) ∧
      (∀ q ∈ Ioo (x₀ - ε) (x₀ + ε) ×ˢ Ioo (min c₀ d₀ - ε) (max c₀ d₀ + ε),
        q ∈ U' ∧ (u_loc q, v q, w q) ∈ D) := by
  let K_seg : Set (ℝ × ℝ) := {x₀} ×ˢ Set.uIcc c₀ d₀
  let Q_D : (ℝ × ℝ) → (ℝ × ℝ) → Prop :=
    fun d q ↦ q + d ∈ U' ∧ (u_loc (q + d), v (q + d), w (q + d)) ∈ D
  have hQ_D : ∀ q ∈ K_seg, ∀ᶠ x : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (0, q), Q_D x.1 x.2 := by
    intro q hq
    have hq1 : q.1 = x₀ := Set.mem_singleton_iff.mp hq.1
    have hqm := hseg q.2 hq.2
    rw [← hq1] at hqm
    have hadd : ContinuousAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ x.2 + x.1) (0, q) :=
      continuous_snd.continuousAt.add continuous_fst.continuousAt
    have hU_nhds : U' ∈ 𝓝 ((0, q).2 + (0, q).1) := by
      change U' ∈ 𝓝 (q + 0); simpa only [add_zero] using hU'.mem_nhds hqm.1
    have hU_ev : ∀ᶠ x : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (0, q), x.2 + x.1 ∈ U' :=
      hadd.preimage_mem_nhds hU_nhds
    have hZ_cont_at : ContinuousAt (fun z : ℝ × ℝ ↦ (u_loc z, v z, w z)) q :=
      hcont.continuousAt (hU'.mem_nhds hqm.1)
    have hZ_comp : ContinuousAt (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (u_loc (x.2 + x.1), v (x.2 + x.1), w (x.2 + x.1))) (0, q) :=
      ContinuousAt.comp (by simpa only [add_zero] using hZ_cont_at) hadd
    have hD_nhds : D ∈ 𝓝 (u_loc ((0, q).2 + (0, q).1), v ((0, q).2 + (0, q).1),
        w ((0, q).2 + (0, q).1)) := by
      change D ∈ 𝓝 (u_loc (q + 0), v (q + 0), w (q + 0))
      simpa only [add_zero] using hD.mem_nhds hqm.2
    have hD_ev : ∀ᶠ x : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 (0, q),
        (u_loc (x.2 + x.1), v (x.2 + x.1), w (x.2 + x.1)) ∈ D :=
      hZ_comp.preimage_mem_nhds hD_nhds
    filter_upwards [hU_ev, hD_ev] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  obtain ⟨ε, hε, hball_D⟩ :=
    ((isCompact_singleton (x := x₀)).prod isCompact_uIcc).exists_pos_forall_norm_lt
      (Q := Q_D) hQ_D
  refine ⟨ε, hε, ⟨sub_lt_self x₀ hε, lt_add_of_pos_right x₀ hε⟩,
    ⟨by linarith [min_le_left c₀ d₀], by linarith [le_max_left c₀ d₀]⟩,
    ⟨by linarith [min_le_right c₀ d₀], by linarith [le_max_right c₀ d₀]⟩, fun q hq ↦ ?_⟩
  let s : ℝ := max (min c₀ d₀) (min (max c₀ d₀) q.2)
  have hs_mem : s ∈ Set.uIcc c₀ d₀ :=
    ⟨le_max_left _ _, max_le min_le_max (min_le_left _ _)⟩
  have hnorm_1 : |q.1 - x₀| < ε := abs_lt.mpr ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
  have hnorm_2 : |q.2 - s| < ε := by
    rw [abs_lt]
    rcases le_total q.2 (min c₀ d₀) with h1 | h1
    · have hs_eq : s = min c₀ d₀ := by
        dsimp [s]; rw [min_eq_right (h1.trans min_le_max), max_eq_left h1]
      rw [hs_eq]; constructor <;> linarith [hq.2.1]
    · rcases le_total q.2 (max c₀ d₀) with h2 | h2
      · have hs_eq : s = q.2 := by dsimp [s]; rw [min_eq_right h2, max_eq_right h1]
        rw [hs_eq, sub_self]; exact ⟨neg_lt_zero.mpr hε, hε⟩
      · have hs_eq : s = max c₀ d₀ := by dsimp [s]; rw [min_eq_left h2, max_eq_right min_le_max]
        rw [hs_eq]; constructor <;> linarith [hq.2.2]
  have hnorm : ‖q - (x₀, s)‖ < ε := max_lt hnorm_1 hnorm_2
  have hres := hball_D hnorm (x₀, s) ⟨rfl, hs_mem⟩
  simpa only [Q_D, add_sub_cancel] using hres

omit [NormedSpace ℝ E] in
private theorem rectEnclosure_strip_nbhd_horiz
    {U' : Set (ℝ × ℝ)} {D : Set (E × E × E)} {u_loc v w : ℝ × ℝ → E}
    (hU' : IsOpen U') (hD : IsOpen D)
    (hcont : ContinuousOn (fun z : ℝ × ℝ ↦ (u_loc z, v z, w z)) U')
    {a₀ b₀ y₀ : ℝ}
    (hseg : ∀ t ∈ Set.uIcc a₀ b₀, (t, y₀) ∈ U' ∧ (u_loc (t, y₀), v (t, y₀), w (t, y₀)) ∈ D) :
    ∃ ε > 0, a₀ ∈ Ioo (min a₀ b₀ - ε) (max a₀ b₀ + ε) ∧
      b₀ ∈ Ioo (min a₀ b₀ - ε) (max a₀ b₀ + ε) ∧
      y₀ ∈ Ioo (y₀ - ε) (y₀ + ε) ∧
      (∀ q ∈ Ioo (min a₀ b₀ - ε) (max a₀ b₀ + ε) ×ˢ Ioo (y₀ - ε) (y₀ + ε),
        q ∈ U' ∧ (u_loc q, v q, w q) ∈ D) := by
  let U_sw : Set (ℝ × ℝ) := Prod.swap ⁻¹' U'
  have hU_sw : IsOpen U_sw := hU'.preimage continuous_swap
  have hcont_sw : ContinuousOn (fun z : ℝ × ℝ ↦ (u_loc z.swap, v z.swap, w z.swap)) U_sw :=
    hcont.comp continuous_swap.continuousOn fun _ hz ↦ hz
  obtain ⟨ε, hε, hy, ha, hb, hbox⟩ :=
    rectEnclosure_strip_nbhd_vert hU_sw hD hcont_sw (x₀ := y₀) (c₀ := a₀) (d₀ := b₀)
      (fun t ht ↦ hseg t ht)
  exact ⟨ε, hε, ha, hb, hy, fun q hq ↦ hbox q.swap ⟨hq.2, hq.1⟩⟩

private lemma contDiffOn_two_jet_of_le {m : ℕ∞} (hm : 2 ≤ m) {a' b' c' d' : ℝ}
    {u_loc : ℝ × ℝ → E} (hu_cm : ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d')) :
    IsOpen (Ioo a' b' ×ˢ Ioo c' d') ∧ ContDiffOn ℝ 2 u_loc (Ioo a' b' ×ˢ Ioo c' d') ∧
      ContDiffOn ℝ 1 u_loc (Ioo a' b' ×ˢ Ioo c' d') ∧
      ContDiffOn ℝ 1 (partialFst u_loc) (Ioo a' b' ×ˢ Ioo c' d') ∧
      ContDiffOn ℝ 1 (partialSnd u_loc) (Ioo a' b' ×ˢ Ioo c' d') := by
  have hU' : IsOpen (Ioo a' b' ×ˢ Ioo c' d') := isOpen_Ioo.prod isOpen_Ioo
  have hu2 : ContDiffOn ℝ 2 u_loc (Ioo a' b' ×ˢ Ioo c' d') :=
    hu_cm.of_le (WithTop.coe_le_coe.mpr hm)
  exact ⟨hU', hu2, hu2.of_le (by norm_num), hu2.partialFst hU', hu2.partialSnd hU'⟩

private theorem rectEnclosure_G2_fst [CompleteSpace E]
    {m : ℕ∞} (hm : 2 ≤ m) {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {Ω : Set (ℝ × ℝ)} {D : Set (E × E × E)} {H : ℝ × ℝ → E → E → E → E}
    {I₀ : Set ℝ} {φ : ℝ → E} {l₀ a' b' c' d' : ℝ}
    {ρ M_DF M_H B_K B_K' B_2 Len' C_0 G_2 : ℝ}
    (hρ : 0 < ρ) (hMDF : 0 ≤ M_DF) (hMH : 0 ≤ M_H) (hBK' : 0 ≤ B_K')
    (hBK'_eq : B_K' = B_K + ρ)
    (hC0 : 0 ≤ C_0) (hC0_eq : C_0 = M_DF * (1 + B_K' + M_H) * Len' + B_2)
    (hG2_eq : G_2 = C_0 * Real.exp (M_DF * Len'))
    (hΩ : IsOpen Ω) (hD : IsOpen D)
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) (Ω ×ˢ D))
    (hI₀ : IsOpen I₀) (hφ : ContDiffOn ℝ m φ I₀)
    (hRK_ball : ∀ z₀ ∈ R ×ˢ K_D, ∀ z ∈ Metric.ball z₀ ρ,
      z ∈ Ω ×ˢ D ∧ ‖fderiv ℝ (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) z‖ ≤ M_DF ∧
        ‖H z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ M_H)
    (hMK_v : ∀ x ∈ K_D, ‖x.2.1‖ ≤ B_K)
    {u_loc : ℝ × ℝ → E}
    (hl0' : l₀ ∈ Ioo c' d')
    (hU_Om : Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω) (hU_I : Ioo a' b' ⊆ I₀)
    (hu_cm : ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d'))
    (hu_sol : IsNonlinearGoursatSolOn H u_loc (Ioo a' b' ×ˢ Ioo c' d'))
    (hu_h : ∀ r ∈ Ioo a' b', u_loc (r, l₀) = φ r)
    {p : ℝ × ℝ} (hp : p ∈ Ioo a' b' ×ˢ Ioo c' d')
    (hφ2_bd : ‖deriv (deriv φ) p.1‖ ≤ B_2)
    (hlen_max : ∀ s ∈ Set.uIcc l₀ p.2, |s - l₀| ≤ Len')
    (hseg : ∀ s ∈ Set.uIcc l₀ p.2,
      ∃ z₀ ∈ R ×ˢ K_D,
        ((p.1, s), u_loc (p.1, s), partialFst u_loc (p.1, s), partialSnd u_loc (p.1, s)) ∈
          Metric.ball z₀ (ρ / 2)) :
    ‖partialFst (partialFst u_loc) p‖ ≤ G_2 := by
  let H_pack : (ℝ × ℝ) × E × E × E → E := fun z ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2
  have hU_prod : IsOpen (Ω ×ˢ D) := hΩ.prod hD
  have h1m : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm)
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞) := by
    have h2m : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := WithTop.coe_le_coe.mpr hm
    simpa [one_add_one_eq_two] using h2m
  have hφ'_cd : ContDiffOn ℝ 1 (deriv φ) I₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hI₀).mp (hφ.of_le h12) |>.2.2
  let U' := Ioo a' b' ×ˢ Ioo c' d'
  let v := partialFst u_loc
  let w := partialSnd u_loc
  obtain ⟨hU', hu2, hu1, hv1, hw1⟩ := contDiffOn_two_jet_of_le hm hu_cm
  let vx := partialFst v
  have hv1_0 : ContDiffOn ℝ ((0 : ℕ∞) + 1) v U' := by simpa using hv1
  have hvx_cont : ContinuousOn vx U' := (hv1_0.partialFst hU').continuousOn
  let Q_fst : ℝ × ℝ → E := fun q ↦ H q (u_loc q) (v q) (w q)
  have hQ_eq : ∀ q ∈ U', partialSnd v q = Q_fst q := fun q hq ↦ hu_sol.2 q hq
  have hp_seg_mem : ∀ s ∈ Set.uIcc l₀ p.2, (p.1, s) ∈ U' := fun s hs ↦
    ⟨hp.1, (convex_Ioo _ _).ordConnected.uIcc_subset hl0' hp.2 hs⟩
  obtain ⟨ε_p, hε_p, h1l_Ip, hl0_Jp, hp2_Jp, hbox⟩ :=
    rectEnclosure_strip_nbhd_vert hU' hD
      (hu1.continuousOn.prodMk (hv1.continuousOn.prodMk hw1.continuousOn))
      (x₀ := p.1) (c₀ := l₀) (d₀ := p.2) fun s hs ↦ by
        rcases hseg s hs with ⟨z₀, hz0, hzb⟩
        have hz_in := (hRK_ball z₀ hz0 _ (Metric.ball_subset_ball (half_le_self hρ.le) hzb)).1
        exact ⟨hp_seg_mem s hs, hz_in.2⟩
  let I_p := Ioo (p.1 - ε_p) (p.1 + ε_p)
  let J_p := Ioo (min l₀ p.2 - ε_p) (max l₀ p.2 + ε_p)
  have hp1_Ip : p.1 ∈ I_p := h1l_Ip
  have hIJ_sub_U : I_p ×ˢ J_p ⊆ U' := fun q hq ↦ (hbox q hq).1
  have hIJ_mem_D : ∀ q ∈ I_p ×ˢ J_p, (u_loc q, v q, w q) ∈ D := fun q hq ↦ (hbox q hq).2
  have hIJ_open : IsOpen (I_p ×ˢ J_p) := isOpen_Ioo.prod isOpen_Ioo
  have hQ_cd1 : ContDiffOn ℝ 1 Q_fst (I_p ×ˢ J_p) :=
    (hH.of_le h1m).comp
      (contDiffOn_id.prodMk ((hu1.mono hIJ_sub_U).prodMk
        ((hv1.mono hIJ_sub_U).prodMk (hw1.mono hIJ_sub_U))))
      fun q hq ↦ ⟨hU_Om (hIJ_sub_U hq), hIJ_mem_D q hq⟩
  have hQ_fst_cd : ContDiffOn ℝ 0 (partialFst Q_fst) (I_p ×ˢ J_p) :=
    hQ_cd1.partialFst hIJ_open
  have hv_eq_p : ∀ q ∈ I_p ×ˢ J_p, v q = deriv φ q.1 + ∫ s in l₀..q.2, Q_fst (q.1, s) := by
    intro q hq
    have hd_eq : ∀ s ∈ Set.uIcc l₀ q.2,
        HasDerivAt (fun τ ↦ v (q.1, τ)) (Q_fst (q.1, s)) s := fun s hs ↦ by
      have hqs : (q.1, s) ∈ U' :=
        hIJ_sub_U ⟨hq.1, (convex_Ioo _ _).ordConnected.uIcc_subset hl0_Jp hq.2 hs⟩
      rw [← hQ_eq (q.1, s) hqs, partialSnd_def]
      exact (hv1.differentiableAt_snd hU' le_rfl hqs).hasDerivAt
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_eq
      ((hQ_cd1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs ↦
          ⟨hq.1, (convex_Ioo _ _).ordConnected.uIcc_subset hl0_Jp hq.2 hs⟩).intervalIntegrable
          (μ := volume))
    have hv_l0 : v (q.1, l₀) = deriv φ q.1 := by
      rw [show v (q.1, l₀) = partialFst u_loc (q.1, l₀) from rfl, partialFst_def]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds (hIJ_sub_U hq).1] with x hx
        exact hu_h x hx)
    rw [hint_eq, hv_l0]; abel
  have hvx_eq_seg : ∀ s ∈ Set.uIcc l₀ p.2,
      vx (p.1, s) = deriv (deriv φ) p.1 + ∫ τ in l₀..s, partialFst Q_fst (p.1, τ) := by
    intro s hs
    have hsJp : s ∈ J_p := (convex_Ioo _ _).ordConnected.uIcc_subset hl0_Jp hp2_Jp hs
    have hderiv_int := hasDerivAt_verticalIntegral_fst_of_hasDerivAt_banach
      isOpen_Ioo (convex_Ioo _ _) hl0_Jp hQ_cd1.continuousOn hQ_fst_cd.continuousOn
      (fun q hq ↦ by
        rw [partialFst_def]
        exact (hQ_cd1.differentiableAt_fst hIJ_open le_rfl hq).hasDerivAt)
      hp1_Ip hsJp
    have hp1_U' : p.1 ∈ Ioo a' b' := hp.1
    have hφ_at : HasDerivAt (deriv φ) (deriv (deriv φ) p.1) p.1 :=
      ((hφ'_cd.contDiffAt (hI₀.mem_nhds (hU_I hp1_U'))).differentiableAt one_ne_zero).hasDerivAt
    have hv_sum := hφ_at.add hderiv_int
    have hv_eq_ev : (fun x ↦ v (x, s)) =ᶠ[𝓝 p.1]
        (fun x ↦ deriv φ x + ∫ τ in l₀..s, Q_fst (x, τ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp1_Ip] with x hx
      exact hv_eq_p (x, s) ⟨hx, hsJp⟩
    change partialFst v (p.1, s) = _
    rw [partialFst_def]
    change deriv (fun x ↦ v (x, s)) p.1 = _
    exact (hv_sum.congr_of_eventuallyEq hv_eq_ev).deriv
  have hQx_bd : ∀ τ ∈ Set.uIcc l₀ p.2,
      ‖partialFst Q_fst (p.1, τ)‖ ≤ M_DF * (1 + B_K' + M_H) + M_DF * ‖vx (p.1, τ)‖ := by
    intro τ hτ
    have hqm := hp_seg_mem τ hτ
    rcases hseg τ hτ with ⟨z₀, hz0, hzb⟩
    have hzb' := Metric.ball_subset_ball (half_le_self hρ.le) hzb
    have hz_in := (hRK_ball z₀ hz0 _ hzb').1
    have hDF_le := (hRK_ball z₀ hz0 _ hzb').2.1
    have hH_le := (hRK_ball z₀ hz0 _ hzb').2.2
    have hv_le : ‖v (p.1, τ)‖ ≤ B_K' := by
      rw [Metric.mem_ball, dist_eq_norm] at hzb
      have hdv : ‖v (p.1, τ) - z₀.2.2.1‖ ≤ ρ :=
        ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans
          (le_trans hzb.le (half_le_self hρ.le))
      have h1 : ‖v (p.1, τ)‖ ≤ ‖v (p.1, τ) - z₀.2.2.1‖ + ‖z₀.2.2.1‖ := by
        simpa [sub_add_cancel] using norm_add_le (v (p.1, τ) - z₀.2.2.1) z₀.2.2.1
      have h2 := hMK_v _ hz0.2
      rw [hBK'_eq]; linarith
    have hZ_diff : HasDerivAt (fun x ↦ ((x, τ), u_loc (x, τ), v (x, τ), w (x, τ)))
        (((1 : ℝ), (0 : ℝ)), v (p.1, τ), vx (p.1, τ), Q_fst (p.1, τ)) p.1 := by
      have h1 : HasDerivAt (fun x ↦ (x, τ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 τ)
      have h2 : HasDerivAt (fun x ↦ u_loc (x, τ)) (v (p.1, τ)) p.1 := by
        rw [show v (p.1, τ) = partialFst u_loc (p.1, τ) from rfl, partialFst_def]
        exact (hu1.differentiableAt_fst hU' le_rfl hqm).hasDerivAt
      have h3 : HasDerivAt (fun x ↦ v (x, τ)) (vx (p.1, τ)) p.1 := by
        rw [show vx (p.1, τ) = partialFst v (p.1, τ) from rfl, partialFst_def]
        exact (hv1.differentiableAt_fst hU' le_rfl hqm).hasDerivAt
      have h4 : HasDerivAt (fun x ↦ w (x, τ)) (Q_fst (p.1, τ)) p.1 := by
        have hsch := partialFst_partialSnd_eq_partialSnd_partialFst hU' hu2 hqm
        have hw_d := (hw1.differentiableAt_fst hU' le_rfl hqm).hasDerivAt
        have hweq : partialFst w (p.1, τ) = Q_fst (p.1, τ) := by
          change partialFst (partialSnd u_loc) (p.1, τ) = _
          rw [hsch]
          exact hQ_eq (p.1, τ) hqm
        rwa [← hweq, partialFst_def]
      exact h1.prodMk (h2.prodMk (h3.prodMk h4))
    have hH_at : HasFDerivAt H_pack
        (fderiv ℝ H_pack ((p.1, τ), u_loc (p.1, τ), v (p.1, τ), w (p.1, τ)))
        ((p.1, τ), u_loc (p.1, τ), v (p.1, τ), w (p.1, τ)) :=
      ((hH.of_le h1m).contDiffAt (hU_prod.mem_nhds hz_in)).differentiableAt
        one_ne_zero |>.hasFDerivAt
    have hcomp := hH_at.comp_hasDerivAt p.1 hZ_diff
    have hQx_eq : partialFst Q_fst (p.1, τ) =
        fderiv ℝ H_pack ((p.1, τ), u_loc (p.1, τ), v (p.1, τ), w (p.1, τ))
          (((1 : ℝ), (0 : ℝ)), v (p.1, τ), vx (p.1, τ), Q_fst (p.1, τ)) := by
      rw [partialFst_def]; exact hcomp.deriv
    have hvec_le : ‖(((1 : ℝ), (0 : ℝ)), v (p.1, τ), vx (p.1, τ), Q_fst (p.1, τ))‖ ≤
        (1 + B_K' + M_H) + ‖vx (p.1, τ)‖ := by
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · have h1 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [h1]; linarith [hBK', hMH, norm_nonneg (vx (p.1, τ))]
      · change ‖v (p.1, τ)‖ ≤ _; linarith [hMH, norm_nonneg (vx (p.1, τ))]
      · change ‖vx (p.1, τ)‖ ≤ _; linarith [hBK', hMH]
      · change ‖Q_fst (p.1, τ)‖ ≤ _; linarith [hBK', norm_nonneg (vx (p.1, τ))]
    rw [hQx_eq]
    calc ‖fderiv ℝ H_pack _ (((1 : ℝ), (0 : ℝ)), v (p.1, τ), vx (p.1, τ), Q_fst (p.1, τ))‖
        ≤ M_DF * ‖(((1 : ℝ), (0 : ℝ)), v (p.1, τ), vx (p.1, τ), Q_fst (p.1, τ))‖ :=
          ((fderiv ℝ H_pack _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hDF_le (norm_nonneg _))
      _ ≤ M_DF * ((1 + B_K' + M_H) + ‖vx (p.1, τ)‖) := mul_le_mul_of_nonneg_left hvec_le hMDF
      _ = M_DF * (1 + B_K' + M_H) + M_DF * ‖vx (p.1, τ)‖ := by ring
  let K_J := Set.uIcc l₀ p.2
  have hl0_KJ : l₀ ∈ K_J := Set.left_mem_uIcc
  have hKJ_eq : K_J = Icc (min l₀ p.2) (max l₀ p.2) := rfl
  let g : ℝ → ℝ := fun s ↦ ‖vx (p.1, s)‖
  have hg_cont : ContinuousOn g K_J :=
    (hvx_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ hp_seg_mem s hs).norm
  have hgr_le : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → Icc a₁ b₁ ⊆ K_J →
      ‖∫ τ in a₁..b₁, partialFst Q_fst (p.1, τ)‖ ≤
        M_DF * (1 + B_K' + M_H) * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, g τ := by
    intro a₁ b₁ hab1 hsub1
    have hu1' : Set.uIcc a₁ b₁ ⊆ K_J := (Set.uIcc_of_le hab1).symm ▸ hsub1
    have hsub_Jp : Set.uIcc a₁ b₁ ⊆ J_p :=
      hu1'.trans ((convex_Ioo _ _).ordConnected.uIcc_subset hl0_Jp hp2_Jp)
    have hic : IntervalIntegrable (fun τ ↦ ‖partialFst Q_fst (p.1, τ)‖) volume a₁ b₁ :=
      ((hQ_fst_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun τ hτ ↦ ⟨hp1_Ip, hsub_Jp hτ⟩).norm).intervalIntegrable (μ := volume)
    have hir : IntervalIntegrable (fun τ ↦ M_DF * (1 + B_K' + M_H) + M_DF * g τ) volume a₁ b₁ :=
      intervalIntegrable_const.add
        (((hg_cont.mono hu1').intervalIntegrable (μ := volume)).const_mul M_DF)
    calc ‖∫ τ in a₁..b₁, partialFst Q_fst (p.1, τ)‖
        ≤ ∫ τ in a₁..b₁, ‖partialFst Q_fst (p.1, τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab1
      _ ≤ ∫ τ in a₁..b₁, (M_DF * (1 + B_K' + M_H) + M_DF * g τ) :=
          intervalIntegral.integral_mono_on (μ := volume) hab1 hic hir
            fun τ hτ ↦ hQx_bd τ (hsub1 hτ)
      _ = M_DF * (1 + B_K' + M_H) * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, g τ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (((hg_cont.mono hu1').intervalIntegrable (μ := volume)).const_mul M_DF),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
  have hgr := linear_volterra_gronwall_signed (c := min l₀ p.2) (d := max l₀ p.2)
    (by rw [← hKJ_eq]; exact hl0_KJ) hMDF (by rw [← hKJ_eq]; exact hg_cont) (C₀ := C_0)
    (fun s hs ↦ by
      have hsK : s ∈ K_J := by rw [hKJ_eq]; exact ⟨(min_le_left _ _).trans hs.1, hs.2⟩
      have hlen_s : s - l₀ ≤ Len' := by
        have := hlen_max s hsK; rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at this
      have hmain := (norm_add_le _ _).trans (add_le_add hφ2_bd (hgr_le l₀ s hs.1 (by
        rw [hKJ_eq]; exact Icc_subset_Icc (min_le_left _ _) hs.2)))
      rw [← hvx_eq_seg s hsK] at hmain
      have h1 : M_DF * (1 + B_K' + M_H) * (s - l₀) ≤ M_DF * (1 + B_K' + M_H) * Len' := by gcongr
      rw [hC0_eq]; dsimp [g] at hmain ⊢; linarith)
    (fun s hs ↦ by
      have hsK : s ∈ K_J := by rw [hKJ_eq]; exact ⟨hs.1, hs.2.trans (le_max_left _ _)⟩
      have hlen_s : l₀ - s ≤ Len' := by
        have := hlen_max s hsK; rwa [abs_of_nonpos (sub_nonpos.mpr hs.2), neg_sub] at this
      have hmain := (norm_sub_le _ _).trans (add_le_add hφ2_bd (hgr_le s l₀ hs.2 (by
        rw [hKJ_eq]; exact Icc_subset_Icc hs.1 (le_max_left _ _))))
      rw [intervalIntegral.integral_symm l₀ s, sub_neg_eq_add, ← hvx_eq_seg s hsK] at hmain
      have h1 : M_DF * (1 + B_K' + M_H) * (l₀ - s) ≤ M_DF * (1 + B_K' + M_H) * Len' := by gcongr
      rw [hC0_eq]; dsimp [g] at hmain ⊢; linarith)
  have h1 := hgr p.2 (by rw [← hKJ_eq]; exact Set.right_mem_uIcc)
  have hexp : Real.exp (M_DF * |p.2 - l₀|) ≤ Real.exp (M_DF * Len') := by
    gcongr; exact hlen_max p.2 Set.right_mem_uIcc
  rw [hG2_eq]
  exact h1.trans (mul_le_mul_of_nonneg_left hexp hC0)

private theorem rectEnclosure_G2_snd [CompleteSpace E]
    {m : ℕ∞} (hm : 2 ≤ m) {R : Set (ℝ × ℝ)} {K_D : Set (E × E × E)}
    {Ω : Set (ℝ × ℝ)} {D : Set (E × E × E)} {H : ℝ × ℝ → E → E → E → E}
    {J₀ : Set ℝ} {ψ : ℝ → E} {r₀ a' b' c' d' : ℝ}
    {ρ M_DF M_H B_K B_K' B_2 Len' C_0 G_2 : ℝ}
    (hρ : 0 < ρ) (hMDF : 0 ≤ M_DF) (hMH : 0 ≤ M_H) (hBK' : 0 ≤ B_K')
    (hBK'_eq : B_K' = B_K + ρ)
    (hC0 : 0 ≤ C_0) (hC0_eq : C_0 = M_DF * (1 + B_K' + M_H) * Len' + B_2)
    (hG2_eq : G_2 = C_0 * Real.exp (M_DF * Len'))
    (hΩ : IsOpen Ω) (hD : IsOpen D)
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) (Ω ×ˢ D))
    (hJ₀ : IsOpen J₀) (hψ : ContDiffOn ℝ m ψ J₀)
    (hRK_ball : ∀ z₀ ∈ R ×ˢ K_D, ∀ z ∈ Metric.ball z₀ ρ,
      z ∈ Ω ×ˢ D ∧ ‖fderiv ℝ (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) z‖ ≤ M_DF ∧
        ‖H z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ M_H)
    (hMK_w : ∀ x ∈ K_D, ‖x.2.2‖ ≤ B_K)
    {u_loc : ℝ × ℝ → E}
    (hr0' : r₀ ∈ Ioo a' b')
    (hU_Om : Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω) (hU_J : Ioo c' d' ⊆ J₀)
    (hu_cm : ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d'))
    (hu_sol : IsNonlinearGoursatSolOn H u_loc (Ioo a' b' ×ˢ Ioo c' d'))
    (hu_v : ∀ l ∈ Ioo c' d', u_loc (r₀, l) = ψ l)
    {p : ℝ × ℝ} (hp : p ∈ Ioo a' b' ×ˢ Ioo c' d')
    (hψ2_bd : ‖deriv (deriv ψ) p.2‖ ≤ B_2)
    (hlen_max : ∀ t ∈ Set.uIcc r₀ p.1, |t - r₀| ≤ Len')
    (hseg : ∀ t ∈ Set.uIcc r₀ p.1,
      ∃ z₀ ∈ R ×ˢ K_D,
        ((t, p.2), u_loc (t, p.2), partialFst u_loc (t, p.2), partialSnd u_loc (t, p.2)) ∈
          Metric.ball z₀ (ρ / 2)) :
    ‖partialSnd (partialSnd u_loc) p‖ ≤ G_2 := by
  let H_pack : (ℝ × ℝ) × E × E × E → E := fun z ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2
  have hU_prod : IsOpen (Ω ×ˢ D) := hΩ.prod hD
  have h1m : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_trans (by norm_num : (1 : ℕ∞) ≤ 2) hm)
  have h12 : ((1 : WithTop ℕ∞) + 1) ≤ (m : WithTop ℕ∞) := by
    have h2m : ((2 : ℕ∞) : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := WithTop.coe_le_coe.mpr hm
    simpa [one_add_one_eq_two] using h2m
  have hψ'_cd : ContDiffOn ℝ 1 (deriv ψ) J₀ :=
    (contDiffOn_succ_iff_deriv_of_isOpen hJ₀).mp (hψ.of_le h12) |>.2.2
  let U' := Ioo a' b' ×ˢ Ioo c' d'
  let v := partialFst u_loc
  let w := partialSnd u_loc
  obtain ⟨hU', hu2, hu1, hv1, hw1⟩ := contDiffOn_two_jet_of_le hm hu_cm
  let wy := partialSnd w
  have hw1_0 : ContDiffOn ℝ ((0 : ℕ∞) + 1) w U' := by simpa using hw1
  have hwy_cont : ContinuousOn wy U' := (hw1_0.partialSnd hU').continuousOn
  let Q_fst : ℝ × ℝ → E := fun q ↦ H q (u_loc q) (v q) (w q)
  have hQ_eq : ∀ q ∈ U', partialFst w q = Q_fst q := fun q hq ↦ by
    change partialFst (partialSnd u_loc) q = _
    rw [partialFst_partialSnd_eq_partialSnd_partialFst hU' hu2 hq]
    exact hu_sol.2 q hq
  have hp_seg_mem : ∀ t ∈ Set.uIcc r₀ p.1, (t, p.2) ∈ U' := fun t ht ↦
    ⟨(convex_Ioo _ _).ordConnected.uIcc_subset hr0' hp.1 ht, hp.2⟩
  obtain ⟨ε_p, hε_p, hr0_Ip, hp1_Ip, hp2_Jp, hbox⟩ :=
    rectEnclosure_strip_nbhd_horiz hU' hD
      (hu1.continuousOn.prodMk (hv1.continuousOn.prodMk hw1.continuousOn))
      (a₀ := r₀) (b₀ := p.1) (y₀ := p.2) fun t ht ↦ by
        rcases hseg t ht with ⟨z₀, hz0, hzb⟩
        have hz_in := (hRK_ball z₀ hz0 _ (Metric.ball_subset_ball (half_le_self hρ.le) hzb)).1
        exact ⟨hp_seg_mem t ht, hz_in.2⟩
  let I_p := Ioo (min r₀ p.1 - ε_p) (max r₀ p.1 + ε_p)
  let J_p := Ioo (p.2 - ε_p) (p.2 + ε_p)
  have hIJ_sub_U : I_p ×ˢ J_p ⊆ U' := fun q hq ↦ (hbox q hq).1
  have hIJ_mem_D : ∀ q ∈ I_p ×ˢ J_p, (u_loc q, v q, w q) ∈ D := fun q hq ↦ (hbox q hq).2
  have hIJ_open : IsOpen (I_p ×ˢ J_p) := isOpen_Ioo.prod isOpen_Ioo
  have hQ_cd1 : ContDiffOn ℝ 1 Q_fst (I_p ×ˢ J_p) :=
    (hH.of_le h1m).comp
      (contDiffOn_id.prodMk ((hu1.mono hIJ_sub_U).prodMk
        ((hv1.mono hIJ_sub_U).prodMk (hw1.mono hIJ_sub_U))))
      fun q hq ↦ ⟨hU_Om (hIJ_sub_U hq), hIJ_mem_D q hq⟩
  have hQ_snd_cd : ContDiffOn ℝ 0 (partialSnd Q_fst) (I_p ×ˢ J_p) :=
    hQ_cd1.partialSnd hIJ_open
  have hw_eq_p : ∀ q ∈ I_p ×ˢ J_p, w q = deriv ψ q.2 + ∫ t in r₀..q.1, Q_fst (t, q.2) := by
    intro q hq
    have hd_eq : ∀ t ∈ Set.uIcc r₀ q.1,
        HasDerivAt (fun τ ↦ w (τ, q.2)) (Q_fst (t, q.2)) t := fun t ht ↦ by
      have hqt : (t, q.2) ∈ U' :=
        hIJ_sub_U ⟨(convex_Ioo _ _).ordConnected.uIcc_subset hr0_Ip hq.1 ht, hq.2⟩
      rw [← hQ_eq (t, q.2) hqt, partialFst_def]
      exact (hw1.differentiableAt_fst hU' le_rfl hqt).hasDerivAt
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_eq
      ((hQ_cd1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦
          ⟨(convex_Ioo _ _).ordConnected.uIcc_subset hr0_Ip hq.1 ht, hq.2⟩).intervalIntegrable
          (μ := volume))
    have hw_r0 : w (r₀, q.2) = deriv ψ q.2 := by
      rw [show w (r₀, q.2) = partialSnd u_loc (r₀, q.2) from rfl, partialSnd_def]
      exact Filter.EventuallyEq.deriv_eq (by
        filter_upwards [isOpen_Ioo.mem_nhds (hIJ_sub_U hq).2] with y hy
        exact hu_v y hy)
    rw [hint_eq, hw_r0]; abel
  have hwy_eq_seg : ∀ t ∈ Set.uIcc r₀ p.1,
      wy (t, p.2) = deriv (deriv ψ) p.2 + ∫ τ in r₀..t, partialSnd Q_fst (τ, p.2) := by
    intro t ht
    have htIp : t ∈ I_p := (convex_Ioo _ _).ordConnected.uIcc_subset hr0_Ip hp1_Ip ht
    have hQ_cd_sw : ContinuousOn (fun z : ℝ × ℝ ↦ Q_fst (z.2, z.1)) (J_p ×ˢ I_p) :=
      hQ_cd1.continuousOn.comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩
    have hQs_cd_sw : ContinuousOn (fun z : ℝ × ℝ ↦ partialSnd Q_fst (z.2, z.1)) (J_p ×ˢ I_p) :=
      hQ_snd_cd.continuousOn.comp continuous_swap.continuousOn fun _ hz ↦ ⟨hz.2, hz.1⟩
    have hderiv_int := hasDerivAt_verticalIntegral_fst_of_hasDerivAt_banach
      isOpen_Ioo (convex_Ioo _ _) hr0_Ip hQ_cd_sw hQs_cd_sw
      (fun z hz ↦ by
        change HasDerivAt (fun y ↦ Q_fst (z.2, y)) (partialSnd Q_fst (z.2, z.1)) z.1
        rw [partialSnd_def]
        exact (hQ_cd1.differentiableAt_snd (p := (z.2, z.1)) hIJ_open le_rfl
          ⟨hz.2, hz.1⟩).hasDerivAt)
      hp2_Jp htIp
    have hp2_U' : p.2 ∈ Ioo c' d' := hp.2
    have hψ_at : HasDerivAt (deriv ψ) (deriv (deriv ψ) p.2) p.2 :=
      ((hψ'_cd.contDiffAt (hJ₀.mem_nhds (hU_J hp2_U'))).differentiableAt one_ne_zero).hasDerivAt
    have hw_sum := hψ_at.add hderiv_int
    have hw_eq_ev : (fun y ↦ w (t, y)) =ᶠ[𝓝 p.2]
        (fun y ↦ deriv ψ y + ∫ τ in r₀..t, Q_fst (τ, y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp2_Jp] with y hy
      exact hw_eq_p (t, y) ⟨htIp, hy⟩
    change partialSnd w (t, p.2) = _
    rw [partialSnd_def]
    change deriv (fun y ↦ w (t, y)) p.2 = _
    exact (hw_sum.congr_of_eventuallyEq hw_eq_ev).deriv
  have hQy_bd : ∀ τ ∈ Set.uIcc r₀ p.1,
      ‖partialSnd Q_fst (τ, p.2)‖ ≤ M_DF * (1 + B_K' + M_H) + M_DF * ‖wy (τ, p.2)‖ := by
    intro τ hτ
    have hqm := hp_seg_mem τ hτ
    rcases hseg τ hτ with ⟨z₀, hz0, hzb⟩
    have hzb' := Metric.ball_subset_ball (half_le_self hρ.le) hzb
    have hz_in := (hRK_ball z₀ hz0 _ hzb').1
    have hDF_le := (hRK_ball z₀ hz0 _ hzb').2.1
    have hH_le := (hRK_ball z₀ hz0 _ hzb').2.2
    have hw_le : ‖w (τ, p.2)‖ ≤ B_K' := by
      rw [Metric.mem_ball, dist_eq_norm] at hzb
      have hdw : ‖w (τ, p.2) - z₀.2.2.2‖ ≤ ρ :=
        ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans
          (le_trans hzb.le (half_le_self hρ.le))
      have h1 : ‖w (τ, p.2)‖ ≤ ‖w (τ, p.2) - z₀.2.2.2‖ + ‖z₀.2.2.2‖ := by
        simpa [sub_add_cancel] using norm_add_le (w (τ, p.2) - z₀.2.2.2) z₀.2.2.2
      have h2 := hMK_w _ hz0.2
      rw [hBK'_eq]; linarith
    have hZ_diff : HasDerivAt (fun y ↦ ((τ, y), u_loc (τ, y), v (τ, y), w (τ, y)))
        (((0 : ℝ), (1 : ℝ)), w (τ, p.2), Q_fst (τ, p.2), wy (τ, p.2)) p.2 := by
      have h1 : HasDerivAt (fun y ↦ (τ, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 τ).prodMk (hasDerivAt_id p.2)
      have h2 : HasDerivAt (fun y ↦ u_loc (τ, y)) (w (τ, p.2)) p.2 := by
        rw [show w (τ, p.2) = partialSnd u_loc (τ, p.2) from rfl, partialSnd_def]
        exact (hu1.differentiableAt_snd hU' le_rfl hqm).hasDerivAt
      have h3 : HasDerivAt (fun y ↦ v (τ, y)) (Q_fst (τ, p.2)) p.2 := by
        have hv_d := (hv1.differentiableAt_snd hU' le_rfl hqm).hasDerivAt
        have hveq : partialSnd v (τ, p.2) = Q_fst (τ, p.2) := hu_sol.2 (τ, p.2) hqm
        rwa [← hveq, partialSnd_def]
      have h4 : HasDerivAt (fun y ↦ w (τ, y)) (wy (τ, p.2)) p.2 := by
        rw [show wy (τ, p.2) = partialSnd w (τ, p.2) from rfl, partialSnd_def]
        exact (hw1.differentiableAt_snd hU' le_rfl hqm).hasDerivAt
      exact h1.prodMk (h2.prodMk (h3.prodMk h4))
    have hH_at : HasFDerivAt H_pack
        (fderiv ℝ H_pack ((τ, p.2), u_loc (τ, p.2), v (τ, p.2), w (τ, p.2)))
        ((τ, p.2), u_loc (τ, p.2), v (τ, p.2), w (τ, p.2)) :=
      ((hH.of_le h1m).contDiffAt (hU_prod.mem_nhds hz_in)).differentiableAt
        one_ne_zero |>.hasFDerivAt
    have hcomp := hH_at.comp_hasDerivAt p.2 hZ_diff
    have hQy_eq : partialSnd Q_fst (τ, p.2) =
        fderiv ℝ H_pack ((τ, p.2), u_loc (τ, p.2), v (τ, p.2), w (τ, p.2))
          (((0 : ℝ), (1 : ℝ)), w (τ, p.2), Q_fst (τ, p.2), wy (τ, p.2)) := by
      rw [partialSnd_def]; exact hcomp.deriv
    have hvec_le : ‖(((0 : ℝ), (1 : ℝ)), w (τ, p.2), Q_fst (τ, p.2), wy (τ, p.2))‖ ≤
        (1 + B_K' + M_H) + ‖wy (τ, p.2)‖ := by
      refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
      · have h1 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        rw [h1]; linarith [hBK', hMH, norm_nonneg (wy (τ, p.2))]
      · change ‖w (τ, p.2)‖ ≤ _; linarith [hMH, norm_nonneg (wy (τ, p.2))]
      · change ‖Q_fst (τ, p.2)‖ ≤ _; linarith [hBK', norm_nonneg (wy (τ, p.2))]
      · change ‖wy (τ, p.2)‖ ≤ _; linarith [hBK', hMH]
    rw [hQy_eq]
    calc ‖fderiv ℝ H_pack _ (((0 : ℝ), (1 : ℝ)), w (τ, p.2), Q_fst (τ, p.2), wy (τ, p.2))‖
        ≤ M_DF * ‖(((0 : ℝ), (1 : ℝ)), w (τ, p.2), Q_fst (τ, p.2), wy (τ, p.2))‖ :=
          ((fderiv ℝ H_pack _).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hDF_le (norm_nonneg _))
      _ ≤ M_DF * ((1 + B_K' + M_H) + ‖wy (τ, p.2)‖) := mul_le_mul_of_nonneg_left hvec_le hMDF
      _ = M_DF * (1 + B_K' + M_H) + M_DF * ‖wy (τ, p.2)‖ := by ring
  let K_I := Set.uIcc r₀ p.1
  have hr0_KI : r₀ ∈ K_I := Set.left_mem_uIcc
  have hKI_eq : K_I = Icc (min r₀ p.1) (max r₀ p.1) := rfl
  let g : ℝ → ℝ := fun t ↦ ‖wy (t, p.2)‖
  have hg_cont : ContinuousOn g K_I :=
    (hwy_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun t ht ↦ hp_seg_mem t ht).norm
  have hgr_le : ∀ a₁ b₁ : ℝ, a₁ ≤ b₁ → Icc a₁ b₁ ⊆ K_I →
      ‖∫ τ in a₁..b₁, partialSnd Q_fst (τ, p.2)‖ ≤
        M_DF * (1 + B_K' + M_H) * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, g τ := by
    intro a₁ b₁ hab1 hsub1
    have hu1' : Set.uIcc a₁ b₁ ⊆ K_I := (Set.uIcc_of_le hab1).symm ▸ hsub1
    have hsub_Ip : Set.uIcc a₁ b₁ ⊆ I_p :=
      hu1'.trans ((convex_Ioo _ _).ordConnected.uIcc_subset hr0_Ip hp1_Ip)
    have hic : IntervalIntegrable (fun τ ↦ ‖partialSnd Q_fst (τ, p.2)‖) volume a₁ b₁ :=
      ((hQ_snd_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ ↦ ⟨hsub_Ip hτ, hp2_Jp⟩).norm).intervalIntegrable (μ := volume)
    have hir : IntervalIntegrable (fun τ ↦ M_DF * (1 + B_K' + M_H) + M_DF * g τ) volume a₁ b₁ :=
      intervalIntegrable_const.add
        (((hg_cont.mono hu1').intervalIntegrable (μ := volume)).const_mul M_DF)
    calc ‖∫ τ in a₁..b₁, partialSnd Q_fst (τ, p.2)‖
        ≤ ∫ τ in a₁..b₁, ‖partialSnd Q_fst (τ, p.2)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab1
      _ ≤ ∫ τ in a₁..b₁, (M_DF * (1 + B_K' + M_H) + M_DF * g τ) :=
          intervalIntegral.integral_mono_on (μ := volume) hab1 hic hir
            fun τ hτ ↦ hQy_bd τ (hsub1 hτ)
      _ = M_DF * (1 + B_K' + M_H) * (b₁ - a₁) + M_DF * ∫ τ in a₁..b₁, g τ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const
            (((hg_cont.mono hu1').intervalIntegrable (μ := volume)).const_mul M_DF),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
          ring
  have hgr := linear_volterra_gronwall_signed (c := min r₀ p.1) (d := max r₀ p.1)
    (by rw [← hKI_eq]; exact hr0_KI) hMDF (by rw [← hKI_eq]; exact hg_cont) (C₀ := C_0)
    (fun t ht ↦ by
      have htK : t ∈ K_I := by rw [hKI_eq]; exact ⟨(min_le_left _ _).trans ht.1, ht.2⟩
      have hlen_t : t - r₀ ≤ Len' := by
        have := hlen_max t htK; rwa [abs_of_nonneg (sub_nonneg.mpr ht.1)] at this
      have hmain := (norm_add_le _ _).trans (add_le_add hψ2_bd (hgr_le r₀ t ht.1 (by
        rw [hKI_eq]; exact Icc_subset_Icc (min_le_left _ _) ht.2)))
      rw [← hwy_eq_seg t htK] at hmain
      have h1 : M_DF * (1 + B_K' + M_H) * (t - r₀) ≤ M_DF * (1 + B_K' + M_H) * Len' := by gcongr
      rw [hC0_eq]; dsimp [g] at hmain ⊢; linarith)
    (fun t ht ↦ by
      have htK : t ∈ K_I := by rw [hKI_eq]; exact ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
      have hlen_t : r₀ - t ≤ Len' := by
        have := hlen_max t htK; rwa [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at this
      have hmain := (norm_sub_le _ _).trans (add_le_add hψ2_bd (hgr_le t r₀ ht.2 (by
        rw [hKI_eq]; exact Icc_subset_Icc ht.1 (le_max_left _ _))))
      rw [intervalIntegral.integral_symm r₀ t, sub_neg_eq_add, ← hwy_eq_seg t htK] at hmain
      have h1 : M_DF * (1 + B_K' + M_H) * (r₀ - t) ≤ M_DF * (1 + B_K' + M_H) * Len' := by gcongr
      rw [hC0_eq]; dsimp [g] at hmain ⊢; linarith)
  have h1 := hgr p.1 (by rw [← hKI_eq]; exact Set.right_mem_uIcc)
  have hexp : Real.exp (M_DF * |p.1 - r₀|) ≤ Real.exp (M_DF * Len') := by
    gcongr; exact hlen_max p.1 Set.right_mem_uIcc
  rw [hG2_eq]
  exact h1.trans (mul_le_mul_of_nonneg_left hexp hC0)

private lemma clamp_mem_Icc {u v x : ℝ} (huv : u ≤ v) : max u (min v x) ∈ Icc u v :=
  ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩

private lemma clamp_mem_uIcc {u v x₀ x : ℝ} (hx₀ : x₀ ∈ Icc u v) :
    max u (min v x) ∈ Set.uIcc x₀ x := by
  have huv : u ≤ v := hx₀.1.trans hx₀.2
  rw [Set.mem_uIcc]
  rcases le_total x u with hxu | hux
  · have hc : max u (min v x) = u := by rw [min_eq_right (hxu.trans huv), max_eq_left hxu]
    rw [hc]; exact Or.inr ⟨hxu, hx₀.1⟩
  · rcases le_total x v with hxv | hvx
    · have hc : max u (min v x) = x := by rw [min_eq_right hxv, max_eq_right hux]
      rw [hc]
      rcases le_total x₀ x with h | h
      · exact Or.inl ⟨h, le_rfl⟩
      · exact Or.inr ⟨le_rfl, h⟩
    · have hc : max u (min v x) = v := by rw [min_eq_left hvx, max_eq_right huv]
      rw [hc]; exact Or.inl ⟨hx₀.2, hvx⟩

private lemma abs_sub_clamp_le {u v x δ : ℝ} (huv : u ≤ v) (hδ : 0 ≤ δ)
    (hlo : u - δ ≤ x) (hhi : x ≤ v + δ) : |x - max u (min v x)| ≤ δ := by
  rw [abs_le]
  rcases le_total x u with hxu | hux
  · have hc : max u (min v x) = u := by rw [min_eq_right (hxu.trans huv), max_eq_left hxu]
    rw [hc]; exact ⟨by linarith only [hlo], by linarith only [hxu, hδ]⟩
  · rcases le_total x v with hxv | hvx
    · have hc : max u (min v x) = x := by rw [min_eq_right hxv, max_eq_right hux]
      rw [hc, sub_self]; exact ⟨by linarith only [hδ], hδ⟩
    · have hc : max u (min v x) = v := by rw [min_eq_left hvx, max_eq_right huv]
      rw [hc]; exact ⟨by linarith only [hvx, hδ], by linarith only [hhi]⟩

private lemma distIcc_convex_comb_le {u v x θ : ℝ} (huv : u ≤ v) (hθ0 : 0 ≤ θ) :
    |max u (min v x) + θ * (x - max u (min v x)) -
        max u (min v (max u (min v x) + θ * (x - max u (min v x))))| ≤
      θ * |x - max u (min v x)| := by
  set c := max u (min v x)
  set y := c + θ * (x - c)
  rcases le_total x u with hxu | hux
  · have hc : c = u := by dsimp [c]; rw [min_eq_right (hxu.trans huv), max_eq_left hxu]
    have hy_eq : y = u + θ * (x - u) := by dsimp [y]; rw [hc]
    have hyu : y ≤ u :=
      hy_eq ▸ add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr hxu))
    have hcy : max u (min v y) = u := by rw [min_eq_right (hyu.trans huv), max_eq_left hyu]
    rw [hc, hcy, show y - u = θ * (x - u) from by rw [hy_eq]; ring,
      abs_mul, abs_of_nonneg hθ0]
  · rcases le_total x v with hxv | hvx
    · have hc : c = x := by dsimp [c]; rw [min_eq_right hxv, max_eq_right hux]
      have hy : y = x := by dsimp [y]; rw [hc]; ring
      rw [hc, hy, min_eq_right hxv, max_eq_right hux, sub_self, abs_zero, mul_zero]
    · have hc : c = v := by dsimp [c]; rw [min_eq_left hvx, max_eq_right huv]
      have hy_eq : y = v + θ * (x - v) := by dsimp [y]; rw [hc]
      have hvy : v ≤ y := hy_eq ▸ le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr hvx))
      have hcy : max u (min v y) = v := by rw [min_eq_left hvy, max_eq_right huv]
      rw [hc, hcy, show y - v = θ * (x - v) from by rw [hy_eq]; ring,
        abs_mul, abs_of_nonneg hθ0]

private lemma distIcc_uIcc_mono {u v x₀ y t : ℝ} (huv : u ≤ v) (hx0 : x₀ ∈ Icc u v)
    (ht : t ∈ Set.uIcc x₀ y) :
    |t - max u (min v t)| ≤ |y - max u (min v y)| := by
  rw [Set.mem_uIcc] at ht
  rcases le_total y u with hyu | huy
  · have hcy : max u (min v y) = u := by rw [min_eq_right (hyu.trans huv), max_eq_left hyu]
    rw [hcy, abs_of_nonpos (sub_nonpos.mpr hyu)]
    have ht_le : y ≤ t ∧ t ≤ x₀ := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith only [hyu, hx0.1, h1, h2], by linarith only [hyu, hx0.1, h1, h2]⟩
      · exact ⟨h1, h2⟩
    rcases le_total t u with htu | hut
    · have hct : max u (min v t) = u := by rw [min_eq_right (htu.trans huv), max_eq_left htu]
      rw [hct, abs_of_nonpos (sub_nonpos.mpr htu)]; linarith only [ht_le.1]
    · have htv : t ≤ v := ht_le.2.trans hx0.2
      have hct : max u (min v t) = t := by rw [min_eq_right htv, max_eq_right hut]
      rw [hct, sub_self, abs_zero]; linarith only [hyu]
  · rcases le_total y v with hyv | hvy
    · have hcy : max u (min v y) = y := by rw [min_eq_right hyv, max_eq_right huy]
      rw [hcy, sub_self, abs_zero]
      have htu : u ≤ t := by
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith only [hx0.1, huy, h1]
      have htv : t ≤ v := by
        rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith only [hx0.2, hyv, h2]
      have hct : max u (min v t) = t := by rw [min_eq_right htv, max_eq_right htu]
      rw [hct, sub_self, abs_zero]
    · have hcy : max u (min v y) = v := by rw [min_eq_left hvy, max_eq_right huv]
      rw [hcy, abs_of_nonneg (sub_nonneg.mpr hvy)]
      have ht_ge : x₀ ≤ t ∧ t ≤ y := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact ⟨by linarith only [hx0.2, hvy, h1, h2], by linarith only [hx0.2, hvy, h1, h2]⟩
      rcases le_total t v with htv | hvt
      · have htu : u ≤ t := hx0.1.trans ht_ge.1
        have hct : max u (min v t) = t := by rw [min_eq_right htv, max_eq_right htu]
        rw [hct, sub_self, abs_zero]; linarith only [hvy]
      · have hct : max u (min v t) = v := by rw [min_eq_left hvt, max_eq_right huv]
        rw [hct, abs_of_nonneg (sub_nonneg.mpr hvt)]; linarith only [ht_ge.2]

private lemma clamp_convex_comb {u v x θ : ℝ} (huv : u ≤ v) (hθ0 : 0 ≤ θ) :
    max u (min v (max u (min v x) + θ * (x - max u (min v x)))) = max u (min v x) := by
  set c := max u (min v x)
  set y := c + θ * (x - c)
  rcases le_total x u with hxu | hux
  · have hc : c = u := by dsimp [c]; rw [min_eq_right (hxu.trans huv), max_eq_left hxu]
    have hyu : y ≤ u := by
      dsimp [y]; rw [hc]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hθ0 (sub_nonpos.mpr hxu))
    rw [hc, min_eq_right (hyu.trans huv), max_eq_left hyu]
  · rcases le_total x v with hxv | hvx
    · have hc : c = x := by dsimp [c]; rw [min_eq_right hxv, max_eq_right hux]
      have hy : y = x := by dsimp [y]; rw [hc]; ring
      rw [hc, hy, min_eq_right hxv, max_eq_right hux]
    · have hc : c = v := by dsimp [c]; rw [min_eq_left hvx, max_eq_right huv]
      have hvy : v ≤ y := by
        dsimp [y]; rw [hc]
        exact le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr hvx))
      rw [hc, min_eq_left hvy, max_eq_right huv]

/-- Collar enclosure and second-derivative bounds: any `C^m` nonlinear Goursat solution `u_loc`
on an open rectangle `Ioo a' b' ×ˢ Ioo c' d'` inside the `δ`-collar of `R = Icc a b ×ˢ Icc c d`
that matches `φ, ψ` along `l = l₀` and `r = r₀` and satisfies the a priori enclosure on `U' ∩ R`
remains in the `ρ / 2`-ball thickening of `R ×ˢ K_D` everywhere on `U'` and satisfies
`‖∂_r u_loc‖ ≤ B_K'`, `‖∂_l u_loc‖ ≤ B_K'`, `‖∂_r^2 u_loc‖ ≤ G_2`, `‖∂_l^2 u_loc‖ ≤ G_2`. -/
theorem rectEnclosure_collar_ball_and_G2 [CompleteSpace E]
    {m : ℕ∞} (hm : 2 ≤ m) {a b c d r₀ l₀ : ℝ}
    (hab : a < b) (hcd : c < d) (hr₀ : r₀ ∈ Icc a b) (hl₀ : l₀ ∈ Icc c d)
    {R : Set (ℝ × ℝ)} (hR_eq : R = Icc a b ×ˢ Icc c d)
    {K_D : Set (E × E × E)} {Ω : Set (ℝ × ℝ)} {D : Set (E × E × E)}
    {H : ℝ × ℝ → E → E → E → E}
    {I₀ J₀ : Set ℝ} {φ ψ : ℝ → E}
    {ρ M_DF M_H B_K B_K' B_2 Len' C_0 G_2 L_trace δ δ_00 : ℝ}
    (hρ : 0 < ρ) (hMDF : 0 ≤ M_DF) (hMH : 0 ≤ M_H) (hBK' : 0 ≤ B_K')
    (hBK'_eq : B_K' = B_K + ρ) (hC0 : 0 ≤ C_0)
    (hC0_eq : C_0 = M_DF * (1 + B_K' + M_H) * Len' + B_2)
    (hG2 : 0 ≤ G_2) (hG2_eq : G_2 = C_0 * Real.exp (M_DF * Len'))
    (hLen'_eq : Len' = max (b - a) (d - c) + 2 * δ_00)
    (hLtrace_pos : 0 < L_trace) (hLtrace_eq : L_trace = B_K' + M_H + G_2 + 1)
    (hδ : 0 < δ) (hδ00 : 0 < δ_00) (hδ_le_00 : δ ≤ δ_00)
    (hδ_le_collar : L_trace * δ ≤ ρ / 16)
    (hΩ : IsOpen Ω) (hD : IsOpen D)
    (hH : ContDiffOn ℝ m (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) (Ω ×ˢ D))
    (hI₀ : IsOpen I₀) (hJ₀ : IsOpen J₀)
    (hφ : ContDiffOn ℝ m φ I₀) (hψ : ContDiffOn ℝ m ψ J₀)
    (hRK_ball : ∀ z₀ ∈ R ×ˢ K_D, ∀ z ∈ Metric.ball z₀ ρ,
      z ∈ Ω ×ˢ D ∧
        ‖fderiv ℝ (fun z : (ℝ × ℝ) × E × E × E ↦ H z.1 z.2.1 z.2.2.1 z.2.2.2) z‖ ≤ M_DF ∧
        ‖H z.1 z.2.1 z.2.2.1 z.2.2.2‖ ≤ M_H)
    (hMK_v : ∀ x ∈ K_D, ‖x.2.1‖ ≤ B_K) (hMK_w : ∀ x ∈ K_D, ‖x.2.2‖ ≤ B_K)
    (hMφ2 : ∀ x ∈ Icc (a - 2 * δ_00) (b + 2 * δ_00), ‖deriv (deriv φ) x‖ ≤ B_2)
    (hMψ2 : ∀ y ∈ Icc (c - 2 * δ_00) (d + 2 * δ_00), ‖deriv (deriv ψ) y‖ ≤ B_2)
    (hapriori : ∀ {a' b' c' d' : ℝ} {u_loc : ℝ × ℝ → E},
      r₀ ∈ Ioo a' b' → l₀ ∈ Ioo c' d' →
      Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω → Ioo a' b' ⊆ I₀ → Ioo c' d' ⊆ J₀ →
      ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d') →
      IsNonlinearGoursatSolOn H u_loc (Ioo a' b' ×ˢ Ioo c' d') →
      (∀ r ∈ Ioo a' b', u_loc (r, l₀) = φ r) →
      (∀ l ∈ Ioo c' d', u_loc (r₀, l) = ψ l) →
      ∀ p ∈ (Ioo a' b' ×ˢ Ioo c' d') ∩ R,
        (u_loc p, partialFst u_loc p, partialSnd u_loc p) ∈ K_D)
    {a' b' c' d' : ℝ} {u_loc : ℝ × ℝ → E}
    (hr0' : r₀ ∈ Ioo a' b') (hl0' : l₀ ∈ Ioo c' d')
    (ha' : a - δ ≤ a') (hb' : b' ≤ b + δ) (hc' : c - δ ≤ c') (hd' : d' ≤ d + δ)
    (hU_Om : Ioo a' b' ×ˢ Ioo c' d' ⊆ Ω) (hU_I : Ioo a' b' ⊆ I₀) (hU_J : Ioo c' d' ⊆ J₀)
    (hu_cm : ContDiffOn ℝ m u_loc (Ioo a' b' ×ˢ Ioo c' d'))
    (hu_sol : IsNonlinearGoursatSolOn H u_loc (Ioo a' b' ×ˢ Ioo c' d'))
    (hu_h : ∀ r ∈ Ioo a' b', u_loc (r, l₀) = φ r)
    (hu_v : ∀ l ∈ Ioo c' d', u_loc (r₀, l) = ψ l)
    {q₀ : ℝ × ℝ} (hq0 : q₀ ∈ Ioo a' b' ×ˢ Ioo c' d') :
    (∃ z₀ ∈ R ×ˢ K_D,
      (q₀, u_loc q₀, partialFst u_loc q₀, partialSnd u_loc q₀) ∈ Metric.ball z₀ (ρ / 2)) ∧
    ‖partialFst u_loc q₀‖ ≤ B_K' ∧ ‖partialSnd u_loc q₀‖ ≤ B_K' ∧
    ‖partialFst (partialFst u_loc) q₀‖ ≤ G_2 ∧ ‖partialSnd (partialSnd u_loc) q₀‖ ≤ G_2 := by
  subst hR_eq
  let Len : ℝ := max (b - a) (d - c)
  have hG2_ball_fst : ∀ {p : ℝ × ℝ}, p ∈ Ioo a' b' ×ˢ Ioo c' d' →
      (∀ s ∈ Set.uIcc l₀ p.2,
        ∃ z₀ ∈ (Icc a b ×ˢ Icc c d) ×ˢ K_D,
          ((p.1, s), u_loc (p.1, s), partialFst u_loc (p.1, s), partialSnd u_loc (p.1, s)) ∈
            Metric.ball z₀ (ρ / 2)) →
      ‖partialFst (partialFst u_loc) p‖ ≤ G_2 := by
    intro p hp hseg
    have hp1_00 : p.1 ∈ Icc (a - 2 * δ_00) (b + 2 * δ_00) := by
      have h1 : a - 2 * δ_00 ≤ a' :=
        (sub_le_sub_left (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) a).trans ha'
      have h2 : b' ≤ b + 2 * δ_00 :=
        hb'.trans
          (add_le_add_right (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) b)
      exact ⟨h1.trans hp.1.1.le, hp.1.2.le.trans h2⟩
    have hφ2_bd : ‖deriv (deriv φ) p.1‖ ≤ B_2 := hMφ2 p.1 hp1_00
    have hlen_max : ∀ s ∈ Set.uIcc l₀ p.2, |s - l₀| ≤ Len' := fun s hs ↦ by
      have h2d : c - 2 * δ_00 ≤ c' :=
        (sub_le_sub_left (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) c).trans hc'
      have h2d' : d' ≤ d + 2 * δ_00 :=
        hd'.trans
          (add_le_add_right (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) d)
      have hc0 : c - 2 * δ_00 ≤ l₀ := (sub_le_self c (mul_nonneg two_pos.le hδ00.le)).trans hl₀.1
      have hd0 : l₀ ≤ d + 2 * δ_00 :=
        hl₀.2.trans (le_add_of_nonneg_right (mul_nonneg two_pos.le hδ00.le))
      have hcp : c - 2 * δ_00 ≤ p.2 := h2d.trans hp.2.1.le
      have hdp : p.2 ≤ d + 2 * δ_00 := hp.2.2.le.trans h2d'
      rw [Set.mem_uIcc] at hs
      have hs_lo : c - 2 * δ_00 ≤ s := by
        rcases hs with ⟨hs1, _⟩ | ⟨hs1, _⟩
        · exact hc0.trans hs1
        · exact hcp.trans hs1
      have hs_hi : s ≤ d + 2 * δ_00 := by
        rcases hs with ⟨_, hs2⟩ | ⟨_, hs2⟩
        · exact hs2.trans hdp
        · exact hs2.trans hd0
      have hlen_sub : d - c ≤ max (b - a) (d - c) := le_max_right (b - a) (d - c)
      rw [abs_le, hLen'_eq]
      refine ⟨?_, ?_⟩
      · have h1 : -(d - c + 2 * δ_00) ≤ s - l₀ := by
          calc -(d - c + 2 * δ_00) = (c - 2 * δ_00) - d := by ring
            _ ≤ s - d := sub_le_sub_right hs_lo d
            _ ≤ s - l₀ := sub_le_sub_left hl₀.2 s
        have h2 : d - c + 2 * δ_00 ≤ max (b - a) (d - c) + 2 * δ_00 := add_le_add hlen_sub le_rfl
        exact (neg_le_neg h2).trans h1
      · calc s - l₀ ≤ (d + 2 * δ_00) - c := sub_le_sub hs_hi hl₀.1
          _ = (d - c) + 2 * δ_00 := by ring
          _ ≤ max (b - a) (d - c) + 2 * δ_00 := add_le_add hlen_sub le_rfl
    exact rectEnclosure_G2_fst hm hρ hMDF hMH hBK' hBK'_eq hC0 hC0_eq hG2_eq
      hΩ hD hH hI₀ hφ hRK_ball hMK_v hl0' hU_Om hU_I hu_cm hu_sol hu_h hp hφ2_bd hlen_max hseg
  have hG2_ball_snd : ∀ {p : ℝ × ℝ}, p ∈ Ioo a' b' ×ˢ Ioo c' d' →
      (∀ t ∈ Set.uIcc r₀ p.1,
        ∃ z₀ ∈ (Icc a b ×ˢ Icc c d) ×ˢ K_D,
          ((t, p.2), u_loc (t, p.2), partialFst u_loc (t, p.2), partialSnd u_loc (t, p.2)) ∈
            Metric.ball z₀ (ρ / 2)) →
      ‖partialSnd (partialSnd u_loc) p‖ ≤ G_2 := by
    intro p hp hseg
    have hp2_00 : p.2 ∈ Icc (c - 2 * δ_00) (d + 2 * δ_00) := by
      have h1 : c - 2 * δ_00 ≤ c' :=
        (sub_le_sub_left (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) c).trans hc'
      have h2 : d' ≤ d + 2 * δ_00 :=
        hd'.trans
          (add_le_add_right (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) d)
      exact ⟨h1.trans hp.2.1.le, hp.2.2.le.trans h2⟩
    have hψ2_bd : ‖deriv (deriv ψ) p.2‖ ≤ B_2 := hMψ2 p.2 hp2_00
    have hlen_max : ∀ t ∈ Set.uIcc r₀ p.1, |t - r₀| ≤ Len' := fun t ht ↦ by
      have h2d : a - 2 * δ_00 ≤ a' :=
        (sub_le_sub_left (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) a).trans ha'
      have h2d' : b' ≤ b + 2 * δ_00 :=
        hb'.trans
          (add_le_add_right (le_trans hδ_le_00 (le_mul_of_one_le_left hδ00.le one_le_two)) b)
      have ha0 : a - 2 * δ_00 ≤ r₀ := (sub_le_self a (mul_nonneg two_pos.le hδ00.le)).trans hr₀.1
      have hb0 : r₀ ≤ b + 2 * δ_00 :=
        hr₀.2.trans (le_add_of_nonneg_right (mul_nonneg two_pos.le hδ00.le))
      have hap : a - 2 * δ_00 ≤ p.1 := h2d.trans hp.1.1.le
      have hbp : p.1 ≤ b + 2 * δ_00 := hp.1.2.le.trans h2d'
      rw [Set.mem_uIcc] at ht
      have ht_lo : a - 2 * δ_00 ≤ t := by
        rcases ht with ⟨ht1, _⟩ | ⟨ht1, _⟩
        · exact ha0.trans ht1
        · exact hap.trans ht1
      have ht_hi : t ≤ b + 2 * δ_00 := by
        rcases ht with ⟨_, ht2⟩ | ⟨_, ht2⟩
        · exact ht2.trans hbp
        · exact ht2.trans hb0
      have hlen_sub : b - a ≤ max (b - a) (d - c) := le_max_left (b - a) (d - c)
      rw [abs_le, hLen'_eq]
      refine ⟨?_, ?_⟩
      · have h1 : -(b - a + 2 * δ_00) ≤ t - r₀ := by
          calc -(b - a + 2 * δ_00) = (a - 2 * δ_00) - b := by ring
            _ ≤ t - b := sub_le_sub_right ht_lo b
            _ ≤ t - r₀ := sub_le_sub_left hr₀.2 t
        have h2 : b - a + 2 * δ_00 ≤ max (b - a) (d - c) + 2 * δ_00 := add_le_add hlen_sub le_rfl
        exact (neg_le_neg h2).trans h1
      · calc t - r₀ ≤ (b + 2 * δ_00) - a := sub_le_sub ht_hi hr₀.1
          _ = (b - a) + 2 * δ_00 := by ring
          _ ≤ max (b - a) (d - c) + 2 * δ_00 := add_le_add hlen_sub le_rfl
    exact rectEnclosure_G2_snd hm hρ hMDF hMH hBK' hBK'_eq hC0 hC0_eq hG2_eq
      hΩ hD hH hJ₀ hψ hRK_ball hMK_w hr0' hU_Om hU_J hu_cm hu_sol hu_v hp hψ2_bd hlen_max hseg
  let U' := Ioo a' b' ×ˢ Ioo c' d'
  let v := partialFst u_loc
  let w := partialSnd u_loc
  obtain ⟨hU', hu2, hu1, hv1, hw1⟩ := contDiffOn_two_jet_of_le hm hu_cm
  let z : ℝ × ℝ → (ℝ × ℝ) × E × E × E := fun q ↦ (q, u_loc q, v q, w q)
  let K_box : Set (ℝ × ℝ) := Set.uIcc r₀ q₀.1 ×ˢ Set.uIcc l₀ q₀.2
  have hK_comp : IsCompact K_box := isCompact_uIcc.prod isCompact_uIcc
  have hK_sub_U : K_box ⊆ U' := Set.prod_mono
    ((convex_Ioo _ _).ordConnected.uIcc_subset hr0' hq0.1)
    ((convex_Ioo _ _).ordConnected.uIcc_subset hl0' hq0.2)
  have hz_cont : ContinuousOn z K_box :=
    (continuousOn_id.prodMk (hu1.continuousOn.prodMk
      (hv1.continuousOn.prodMk hw1.continuousOn))).mono hK_sub_U
  let cx : ℝ → ℝ := fun x ↦ max a (min b x)
  let cy : ℝ → ℝ := fun y ↦ max c (min d y)
  have hcx_R : ∀ x : ℝ, cx x ∈ Icc a b := fun _ ↦ clamp_mem_Icc hab.le
  have hcy_R : ∀ y : ℝ, cy y ∈ Icc c d := fun _ ↦ clamp_mem_Icc hcd.le
  have hcx_uIcc : ∀ x : ℝ, cx x ∈ Set.uIcc r₀ x := fun _ ↦ clamp_mem_uIcc hr₀
  have hcy_uIcc : ∀ y : ℝ, cy y ∈ Set.uIcc l₀ y := fun _ ↦ clamp_mem_uIcc hl₀
  have hcx_dist_le : ∀ x ∈ Set.uIcc r₀ q₀.1, |x - cx x| ≤ δ := fun x hx ↦
    have hx_U' : x ∈ Ioo a' b' := (convex_Ioo _ _).ordConnected.uIcc_subset hr0' hq0.1 hx
    abs_sub_clamp_le hab.le hδ.le (ha'.trans hx_U'.1.le) (hx_U'.2.le.trans hb')
  have hcy_dist_le : ∀ y ∈ Set.uIcc l₀ q₀.2, |y - cy y| ≤ δ := fun y hy ↦
    have hy_U' : y ∈ Ioo c' d' := (convex_Ioo _ _).ordConnected.uIcc_subset hl0' hq0.2 hy
    abs_sub_clamp_le hcd.le hδ.le (hc'.trans hy_U'.1.le) (hy_U'.2.le.trans hd')
  let dR : ℝ × ℝ → ℝ := fun q ↦ max |q.1 - cx q.1| |q.2 - cy q.2|
  let distIcc : ℝ → ℝ → ℝ → ℝ := fun u v x ↦ |x - max u (min v x)|
  have hproj_conv : ∀ {u v x θ : ℝ}, u ≤ v → 0 ≤ θ → θ ≤ 1 →
      distIcc u v (max u (min v x) + θ * (x - max u (min v x))) ≤ θ * distIcc u v x :=
    fun huv hθ0 _ ↦ distIcc_convex_comb_le huv hθ0
  have hdist_uIcc_mono : ∀ {u v x₀ y t : ℝ}, u ≤ v → x₀ ∈ Icc u v → t ∈ Set.uIcc x₀ y →
      distIcc u v t ≤ distIcc u v y := fun huv hx0 ht ↦ distIcc_uIcc_mono huv hx0 ht
  have h_of_alpha : ∀ (α : ℝ), 0 ≤ α → α ≤ δ →
      (∀ q ∈ K_box, dR q ≤ α → ∃ z₀ ∈ (Icc a b ×ˢ Icc c d) ×ˢ K_D, z q ∈ Metric.ball z₀ (ρ / 2)) →
      ∀ q ∈ K_box, dR q ≤ α → ‖z q - z (cx q.1, cy q.2)‖ ≤ ρ / 8 := by
    intro α _ hα_le hα_ball q hq hqα
    have hcq_K : (cx q.1, cy q.2) ∈ K_box :=
      ⟨(convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq.1 (hcx_uIcc q.1),
       (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq.2 (hcy_uIcc q.2)⟩
    have hderiv_bd_of_dR : ∀ p ∈ K_box, dR p ≤ α →
        ‖partialFst z p‖ ≤ L_trace ∧ ‖partialSnd z p‖ ≤ L_trace := by
      intro p hp hpα
      have hp_U' : p ∈ U' := hK_sub_U hp
      rcases hα_ball p hp hpα with ⟨z₀, hz0, hzb⟩
      have hzb' := Metric.ball_subset_ball (half_le_self hρ.le) hzb
      have hH_le : ‖H p (u_loc p) (v p) (w p)‖ ≤ M_H := (hRK_ball z₀ hz0 _ hzb').2.2
      have hv_le : ‖v p‖ ≤ B_K' := by
        rw [Metric.mem_ball, dist_eq_norm] at hzb
        have hdv : ‖v p - z₀.2.2.1‖ ≤ ρ :=
          ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans
            (le_trans hzb.le (half_le_self hρ.le))
        have h1 : ‖v p‖ ≤ ‖v p - z₀.2.2.1‖ + ‖z₀.2.2.1‖ := by
          simpa [sub_add_cancel] using norm_add_le (v p - z₀.2.2.1) z₀.2.2.1
        have h2 := hMK_v _ hz0.2
        rw [hBK'_eq]; linarith only [h1, hdv, h2]
      have hw_le : ‖w p‖ ≤ B_K' := by
        rw [Metric.mem_ball, dist_eq_norm] at hzb
        have hdw : ‖w p - z₀.2.2.2‖ ≤ ρ :=
          ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans
            (le_trans hzb.le (half_le_self hρ.le))
        have h1 : ‖w p‖ ≤ ‖w p - z₀.2.2.2‖ + ‖z₀.2.2.2‖ := by
          simpa [sub_add_cancel] using norm_add_le (w p - z₀.2.2.2) z₀.2.2.2
        have h2 := hMK_w _ hz0.2
        rw [hBK'_eq]; linarith only [h1, hdw, h2]
      have hvx_le : ‖partialFst v p‖ ≤ G_2 := by
        refine hG2_ball_fst hp_U' fun s hs ↦ ?_
        have hs_Kb : (p.1, s) ∈ K_box :=
          ⟨hp.1, (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hp.2 hs⟩
        have hs_dR : dR (p.1, s) ≤ α :=
          max_le (le_trans (le_max_left _ _) hpα)
            ((hdist_uIcc_mono hcd.le hl₀ hs).trans (le_trans (le_max_right _ _) hpα))
        exact hα_ball (p.1, s) hs_Kb hs_dR
      have hwy_le : ‖partialSnd w p‖ ≤ G_2 := by
        refine hG2_ball_snd hp_U' fun t ht ↦ ?_
        have ht_Kb : (t, p.2) ∈ K_box :=
          ⟨(convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hp.1 ht, hp.2⟩
        have ht_dR : dR (t, p.2) ≤ α :=
          max_le ((hdist_uIcc_mono hab.le hr₀ ht).trans (le_trans (le_max_left _ _) hpα))
            (le_trans (le_max_right _ _) hpα)
        exact hα_ball (t, p.2) ht_Kb ht_dR
      have hfst_z :
          partialFst z p =
            (((1 : ℝ), (0 : ℝ)), v p, partialFst v p, H p (u_loc p) (v p) (w p)) := by
        have h1 : HasDerivAt (fun x ↦ (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        have h2 : HasDerivAt (fun x ↦ u_loc (x, p.2)) (v p) p.1 := by
          rw [show v p = partialFst u_loc p from rfl, partialFst_def]
          exact (hu1.differentiableAt_fst hU' le_rfl hp_U').hasDerivAt
        have h3 : HasDerivAt (fun x ↦ v (x, p.2)) (partialFst v p) p.1 := by
          rw [partialFst_def]; exact (hv1.differentiableAt_fst hU' le_rfl hp_U').hasDerivAt
        have h4 : HasDerivAt (fun x ↦ w (x, p.2)) (H p (u_loc p) (v p) (w p)) p.1 := by
          have hsch := partialFst_partialSnd_eq_partialSnd_partialFst hU' hu2 hp_U'
          have hw_d := (hw1.differentiableAt_fst hU' le_rfl hp_U').hasDerivAt
          have hweq : partialFst w p = H p (u_loc p) (v p) (w p) := by
            change partialFst (partialSnd u_loc) p = _
            rw [hsch]; exact hu_sol.2 p hp_U'
          rwa [← hweq, partialFst_def]
        have hz_d : HasDerivAt (fun x ↦ z (x, p.2))
            (((1 : ℝ), (0 : ℝ)), v p, partialFst v p, H p (u_loc p) (v p) (w p)) p.1 :=
          h1.prodMk (h2.prodMk (h3.prodMk h4))
        rw [partialFst_def]; exact hz_d.deriv
      have hsnd_z :
          partialSnd z p =
            (((0 : ℝ), (1 : ℝ)), w p, H p (u_loc p) (v p) (w p), partialSnd w p) := by
        have h1 : HasDerivAt (fun y ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        have h2 : HasDerivAt (fun y ↦ u_loc (p.1, y)) (w p) p.2 := by
          rw [show w p = partialSnd u_loc p from rfl, partialSnd_def]
          exact (hu1.differentiableAt_snd hU' le_rfl hp_U').hasDerivAt
        have h3 : HasDerivAt (fun y ↦ v (p.1, y)) (H p (u_loc p) (v p) (w p)) p.2 := by
          have hv_d := (hv1.differentiableAt_snd hU' le_rfl hp_U').hasDerivAt
          have hveq : partialSnd v p = H p (u_loc p) (v p) (w p) := hu_sol.2 p hp_U'
          rwa [← hveq, partialSnd_def]
        have h4 : HasDerivAt (fun y ↦ w (p.1, y)) (partialSnd w p) p.2 := by
          rw [partialSnd_def]; exact (hw1.differentiableAt_snd hU' le_rfl hp_U').hasDerivAt
        have hz_d : HasDerivAt (fun y ↦ z (p.1, y))
            (((0 : ℝ), (1 : ℝ)), w p, H p (u_loc p) (v p) (w p), partialSnd w p) p.2 :=
          h1.prodMk (h2.prodMk (h3.prodMk h4))
        rw [partialSnd_def]; exact hz_d.deriv
      have hL_ge_1 : 1 ≤ L_trace := by rw [hLtrace_eq]; linarith only [hBK', hMH, hG2]
      have hBK'_le : B_K' ≤ L_trace := by rw [hLtrace_eq]; linarith only [hMH, hG2]
      have hMH_le : M_H ≤ L_trace := by rw [hLtrace_eq]; linarith only [hBK', hG2]
      have hG2_le : G_2 ≤ L_trace := by rw [hLtrace_eq]; linarith only [hBK', hMH]
      refine ⟨?_, ?_⟩
      · rw [hfst_z]
        refine max_le ?_ (max_le (hv_le.trans hBK'_le)
          (max_le (hvx_le.trans hG2_le) (hH_le.trans hMH_le)))
        have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        exact h10.trans_le hL_ge_1
      · rw [hsnd_z]
        refine max_le ?_ (max_le (hw_le.trans hBK'_le)
          (max_le (hH_le.trans hMH_le) (hwy_le.trans hG2_le)))
        have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
        exact h01.trans_le hL_ge_1
    have hseg_1 : ‖z (q.1, cy q.2) - z (cx q.1, cy q.2)‖ ≤ L_trace * |q.1 - cx q.1| := by
      have hsub_K : Set.uIcc (cx q.1) q.1 ⊆ Set.uIcc r₀ q₀.1 :=
        (convex_uIcc _ _).ordConnected.uIcc_subset hcq_K.1 hq.1
      have hconv : Convex ℝ (Set.uIcc (cx q.1) q.1) := convex_uIcc _ _
      have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t ↦ z (t, cy q.2)) (f' := fun t ↦ partialFst z (t, cy q.2))
        (fun t ht ↦ by
          have htU : (t, cy q.2) ∈ U' := hK_sub_U ⟨hsub_K ht, hcq_K.2⟩
          have h1 : HasDerivAt (fun x ↦ (x, cy q.2)) ((1 : ℝ), (0 : ℝ)) t :=
            (hasDerivAt_id t).prodMk (hasDerivAt_const t (cy q.2))
          have h2 : HasDerivAt (fun x ↦ u_loc (x, cy q.2)) (v (t, cy q.2)) t := by
            rw [show v (t, cy q.2) = partialFst u_loc (t, cy q.2) from rfl, partialFst_def]
            exact (hu1.differentiableAt_fst hU' le_rfl htU).hasDerivAt
          have h3 : HasDerivAt (fun x ↦ v (x, cy q.2)) (partialFst v (t, cy q.2)) t := by
            rw [partialFst_def]; exact (hv1.differentiableAt_fst hU' le_rfl htU).hasDerivAt
          have h4 : HasDerivAt (fun x ↦ w (x, cy q.2)) (partialFst w (t, cy q.2)) t := by
            rw [partialFst_def]; exact (hw1.differentiableAt_fst hU' le_rfl htU).hasDerivAt
          have hz_d : HasDerivAt (fun x ↦ z (x, cy q.2))
              (((1 : ℝ), (0 : ℝ)), v (t, cy q.2), partialFst v (t, cy q.2),
                partialFst w (t, cy q.2)) t :=
            h1.prodMk (h2.prodMk (h3.prodMk h4))
          rw [partialFst_def, hz_d.deriv]
          exact hz_d.hasDerivWithinAt)
        (fun t ht ↦ by
          have ht_K : (t, cy q.2) ∈ K_box := ⟨hsub_K ht, hcq_K.2⟩
          have hcy_fix : cy (cy q.2) = cy q.2 := by
            have hm := hcy_R q.2
            dsimp [cy]; rw [min_eq_right hm.2, max_eq_right hm.1]
          have hα0 : 0 ≤ α := (abs_nonneg _).trans (le_trans (le_max_left _ _) hqα)
          have ht_dR : dR (t, cy q.2) ≤ α :=
            max_le ((hdist_uIcc_mono hab.le (hcx_R q.1) ht).trans (le_trans (le_max_left _ _) hqα))
              (by rw [hcy_fix, sub_self, abs_zero]; exact hα0)
          exact (hderiv_bd_of_dR (t, cy q.2) ht_K ht_dR).1)
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [Real.norm_eq_abs] using hle
    have hseg_2 : ‖z q - z (q.1, cy q.2)‖ ≤ L_trace * |q.2 - cy q.2| := by
      have hsub_K : Set.uIcc (cy q.2) q.2 ⊆ Set.uIcc l₀ q₀.2 :=
        (convex_uIcc _ _).ordConnected.uIcc_subset hcq_K.2 hq.2
      have hconv : Convex ℝ (Set.uIcc (cy q.2) q.2) := convex_uIcc _ _
      have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s ↦ z (q.1, s)) (f' := fun s ↦ partialSnd z (q.1, s))
        (fun s hs ↦ by
          have hsU : (q.1, s) ∈ U' := hK_sub_U ⟨hq.1, hsub_K hs⟩
          have h1 : HasDerivAt (fun y ↦ (q.1, y)) ((0 : ℝ), (1 : ℝ)) s :=
            (hasDerivAt_const s q.1).prodMk (hasDerivAt_id s)
          have h2 : HasDerivAt (fun y ↦ u_loc (q.1, y)) (w (q.1, s)) s := by
            rw [show w (q.1, s) = partialSnd u_loc (q.1, s) from rfl, partialSnd_def]
            exact (hu1.differentiableAt_snd hU' le_rfl hsU).hasDerivAt
          have h3 : HasDerivAt (fun y ↦ v (q.1, y)) (partialSnd v (q.1, s)) s := by
            rw [partialSnd_def]; exact (hv1.differentiableAt_snd hU' le_rfl hsU).hasDerivAt
          have h4 : HasDerivAt (fun y ↦ w (q.1, y)) (partialSnd w (q.1, s)) s := by
            rw [partialSnd_def]; exact (hw1.differentiableAt_snd hU' le_rfl hsU).hasDerivAt
          have hz_d : HasDerivAt (fun y ↦ z (q.1, y))
              (((0 : ℝ), (1 : ℝ)), w (q.1, s), partialSnd v (q.1, s),
                partialSnd w (q.1, s)) s :=
            h1.prodMk (h2.prodMk (h3.prodMk h4))
          rw [partialSnd_def, hz_d.deriv]
          exact hz_d.hasDerivWithinAt)
        (fun s hs ↦ by
          have hs_K : (q.1, s) ∈ K_box := ⟨hq.1, hsub_K hs⟩
          have hs_dR : dR (q.1, s) ≤ α :=
            max_le (le_trans (le_max_left _ _) hqα)
              ((hdist_uIcc_mono hcd.le (hcy_R q.2) hs).trans (le_trans (le_max_right _ _) hqα))
          exact (hderiv_bd_of_dR (q.1, s) hs_K hs_dR).2)
        Set.left_mem_uIcc Set.right_mem_uIcc
      simpa only [Real.norm_eq_abs] using hle
    have htri : ‖z q - z (cx q.1, cy q.2)‖ ≤ L_trace * (2 * δ) := by
      have h1 : ‖z q - z (cx q.1, cy q.2)‖ ≤
          ‖z q - z (q.1, cy q.2)‖ + ‖z (q.1, cy q.2) - z (cx q.1, cy q.2)‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (z q - z (q.1, cy q.2)) (z (q.1, cy q.2) - z (cx q.1, cy q.2))
      have hxδ := hcx_dist_le q.1 hq.1
      have hyδ := hcy_dist_le q.2 hq.2
      calc ‖z q - z (cx q.1, cy q.2)‖
          ≤ L_trace * |q.2 - cy q.2| + L_trace * |q.1 - cx q.1| :=
            h1.trans (add_le_add hseg_2 hseg_1)
        _ ≤ L_trace * δ + L_trace * δ :=
            add_le_add (mul_le_mul_of_nonneg_left hyδ hLtrace_pos.le)
              (mul_le_mul_of_nonneg_left hxδ hLtrace_pos.le)
        _ = L_trace * (2 * δ) := by ring
    calc ‖z q - z (cx q.1, cy q.2)‖
        ≤ 2 * (L_trace * δ) := htri.trans_eq (by ring)
      _ ≤ 2 * (ρ / 16) := mul_le_mul_of_nonneg_left hδ_le_collar (by norm_num)
      _ = ρ / 8 := by ring
  have h0_mem : ∀ q ∈ K_box, dR q ≤ 0 →
      ∃ z₀ ∈ (Icc a b ×ˢ Icc c d) ×ˢ K_D, z q ∈ Metric.ball z₀ (ρ / 2) := by
    intro q hq hq0
    have hx0 : q.1 - cx q.1 = 0 := abs_nonpos_iff.mp (le_trans (le_max_left _ _) hq0)
    have hy0 : q.2 - cy q.2 = 0 := abs_nonpos_iff.mp (le_trans (le_max_right _ _) hq0)
    have hqR : q ∈ Icc a b ×ˢ Icc c d :=
      ⟨sub_eq_zero.mp hx0 ▸ hcx_R q.1, sub_eq_zero.mp hy0 ▸ hcy_R q.2⟩
    have hzq : (u_loc q, v q, w q) ∈ K_D :=
      hapriori hr0' hl0' hU_Om hU_I hU_J hu_cm hu_sol hu_h hu_v q ⟨hK_sub_U hq, hqR⟩
    exact ⟨z q, ⟨hqR, hzq⟩, Metric.mem_ball_self (half_pos hρ)⟩
  let A : Set ℝ :=
    {α ∈ Icc (0 : ℝ) δ |
      ∀ q ∈ K_box, dR q ≤ α → ∃ z₀ ∈ (Icc a b ×ˢ Icc c d) ×ˢ K_D, z q ∈ Metric.ball z₀ (ρ / 2)}
  have hA_zero : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hδ.le⟩, h0_mem⟩
  have hA_bdd : BddAbove A := ⟨δ, fun _ hx ↦ hx.1.2⟩
  let α₀ : ℝ := sSup A
  have hα0_ge : 0 ≤ α₀ := le_csSup hA_bdd hA_zero
  have hα0_le : α₀ ≤ δ := csSup_le ⟨0, hA_zero⟩ fun _ hx ↦ hx.1.2
  have hα0_ball : ∀ q ∈ K_box, dR q ≤ α₀ →
      ∃ z₀ ∈ (Icc a b ×ˢ Icc c d) ×ˢ K_D, z q ∈ Metric.ball z₀ (ρ / 2) := by
    intro q hq hqα
    by_cases h0 : α₀ = 0
    · rw [h0] at hqα; exact h0_mem q hq hqα
    · have hα0_pos : 0 < α₀ := lt_of_le_of_ne hα0_ge (Ne.symm h0)
      have hcq_R : (cx q.1, cy q.2) ∈ Icc a b ×ˢ Icc c d := ⟨hcx_R q.1, hcy_R q.2⟩
      have hcq_K : (cx q.1, cy q.2) ∈ K_box :=
        ⟨(convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq.1 (hcx_uIcc q.1),
         (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq.2 (hcy_uIcc q.2)⟩
      have hcq_D : (u_loc (cx q.1, cy q.2), v (cx q.1, cy q.2), w (cx q.1, cy q.2)) ∈ K_D :=
        hapriori hr0' hl0' hU_Om hU_I hU_J hu_cm hu_sol hu_h hu_v (cx q.1, cy q.2)
          ⟨hK_sub_U hcq_K, hcq_R⟩
      suffices hclose : ‖z q - z (cx q.1, cy q.2)‖ ≤ ρ / 8 by
        refine ⟨z (cx q.1, cy q.2), ⟨hcq_R, hcq_D⟩, ?_⟩
        rw [Metric.mem_ball, dist_eq_norm]; linarith only [hclose, hρ]
      have hcont_seg : ContinuousOn (fun θ : ℝ ↦
          ‖z (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2)) -
            z (cx q.1, cy q.2)‖) (Icc (0 : ℝ) 1) := by
        have hmap : ContinuousOn (fun θ : ℝ ↦
            (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2))) (Icc (0 : ℝ) 1) :=
          ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
            (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
        have hsub : ∀ θ ∈ Icc (0 : ℝ) 1,
            (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2)) ∈ K_box := fun θ hθ ↦ by
          have hx_u : cx q.1 + θ * (q.1 - cx q.1) ∈ Set.uIcc (cx q.1) q.1 := by
            rw [Set.mem_uIcc]
            rcases le_total (cx q.1) q.1 with h | h
            · exact Or.inl ⟨by nlinarith only [h, hθ.1], by nlinarith only [h, hθ.2]⟩
            · exact Or.inr ⟨by nlinarith only [h, hθ.2], by nlinarith only [h, hθ.1]⟩
          have hy_u : cy q.2 + θ * (q.2 - cy q.2) ∈ Set.uIcc (cy q.2) q.2 := by
            rw [Set.mem_uIcc]
            rcases le_total (cy q.2) q.2 with h | h
            · exact Or.inl ⟨by nlinarith only [h, hθ.1], by nlinarith only [h, hθ.2]⟩
            · exact Or.inr ⟨by nlinarith only [h, hθ.2], by nlinarith only [h, hθ.1]⟩
          exact ⟨(convex_uIcc _ _).ordConnected.uIcc_subset hcq_K.1 hq.1 hx_u,
            (convex_uIcc _ _).ordConnected.uIcc_subset hcq_K.2 hq.2 hy_u⟩
        exact ((hz_cont.comp hmap hsub).sub continuousOn_const).norm
      have hlt1 : ∀ θ ∈ Ico (0 : ℝ) 1,
          ‖z (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2)) -
            z (cx q.1, cy q.2)‖ ≤ ρ / 8 := by
        intro θ hθ
        have hsub_pt : (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2)) ∈ K_box := by
          have hx_u : cx q.1 + θ * (q.1 - cx q.1) ∈ Set.uIcc (cx q.1) q.1 := by
            rw [Set.mem_uIcc]
            rcases le_total (cx q.1) q.1 with h | h
            · exact Or.inl ⟨by nlinarith only [h, hθ.1], by nlinarith only [h, hθ.2]⟩
            · exact Or.inr ⟨by nlinarith only [h, hθ.2], by nlinarith only [h, hθ.1]⟩
          have hy_u : cy q.2 + θ * (q.2 - cy q.2) ∈ Set.uIcc (cy q.2) q.2 := by
            rw [Set.mem_uIcc]
            rcases le_total (cy q.2) q.2 with h | h
            · exact Or.inl ⟨by nlinarith only [h, hθ.1], by nlinarith only [h, hθ.2]⟩
            · exact Or.inr ⟨by nlinarith only [h, hθ.2], by nlinarith only [h, hθ.1]⟩
          exact ⟨(convex_uIcc _ _).ordConnected.uIcc_subset hcq_K.1 hq.1 hx_u,
            (convex_uIcc _ _).ordConnected.uIcc_subset hcq_K.2 hq.2 hy_u⟩
        have hdR_pt : dR (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2)) ≤ θ * α₀ := by
          have h1 : |cx q.1 + θ * (q.1 - cx q.1) - cx (cx q.1 + θ * (q.1 - cx q.1))| ≤
              θ * |q.1 - cx q.1| :=
            hproj_conv hab.le hθ.1 hθ.2.le
          have h2 : |cy q.2 + θ * (q.2 - cy q.2) - cy (cy q.2 + θ * (q.2 - cy q.2))| ≤
              θ * |q.2 - cy q.2| :=
            hproj_conv hcd.le hθ.1 hθ.2.le
          have h3 : max (θ * |q.1 - cx q.1|) (θ * |q.2 - cy q.2|) ≤ θ * α₀ :=
            max_le (mul_le_mul_of_nonneg_left (le_trans (le_max_left _ _) hqα) hθ.1)
              (mul_le_mul_of_nonneg_left (le_trans (le_max_right _ _) hqα) hθ.1)
          change max |cx q.1 + θ * (q.1 - cx q.1) - cx (cx q.1 + θ * (q.1 - cx q.1))|
            |cy q.2 + θ * (q.2 - cy q.2) - cy (cy q.2 + θ * (q.2 - cy q.2))| ≤ θ * α₀
          exact (max_le_max h1 h2).trans h3
        obtain ⟨α₁, hα₁A, hα₁_gt⟩ := exists_lt_of_lt_csSup ⟨0, hA_zero⟩
          (mul_lt_of_lt_one_left hα0_pos hθ.2)
        have hmain := h_of_alpha α₁ hα₁A.1.1 hα₁A.1.2 hα₁A.2 _ hsub_pt (hdR_pt.trans hα₁_gt.le)
        rw [show cx (cx q.1 + θ * (q.1 - cx q.1)) = cx q.1 from clamp_convex_comb hab.le hθ.1,
          show cy (cy q.2 + θ * (q.2 - cy q.2)) = cy q.2 from
            clamp_convex_comb hcd.le hθ.1] at hmain
        exact hmain
      have hlim : Tendsto (fun θ : ℝ ↦
          ‖z (cx q.1 + θ * (q.1 - cx q.1), cy q.2 + θ * (q.2 - cy q.2)) -
            z (cx q.1, cy q.2)‖) (𝓝[<] (1 : ℝ)) (𝓝 ‖z q - z (cx q.1, cy q.2)‖) := by
        have h1 := (hcont_seg (1 : ℝ) ⟨zero_le_one, le_rfl⟩).tendsto
        have h2 : cx q.1 + (1 : ℝ) * (q.1 - cx q.1) = q.1 := by ring
        have h3 : cy q.2 + (1 : ℝ) * (q.2 - cy q.2) = q.2 := by ring
        rw [h2, h3] at h1
        exact h1.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
          (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self)))
      exact le_of_tendsto hlim
        (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun θ hθ ↦ hlt1 θ ⟨hθ.1.le, hθ.2⟩)
  have hα0_eq : α₀ = δ := by
    by_contra hlt
    have hα0_lt : α₀ < δ := lt_of_le_of_ne hα0_le hlt
    have hclose_α0 : ∀ q ∈ K_box, dR q ≤ α₀ → ‖z q - z (cx q.1, cy q.2)‖ ≤ ρ / 8 :=
      h_of_alpha α₀ hα0_ge hα0_le hα0_ball
    have huc :=
      Metric.uniformContinuousOn_iff.mp (hK_comp.uniformContinuousOn_of_continuous hz_cont)
    obtain ⟨ε_u, hε_u, huc_bd⟩ := huc (ρ / 8) (by positivity)
    let ε₁ : ℝ := min ((δ - α₀) / 2) (ε_u / 2)
    have hε₁ : 0 < ε₁ := lt_min (by linarith only [hα0_lt]) (by positivity)
    have hα1_mem : α₀ + ε₁ ∈ A := by
      refine ⟨⟨by linarith only [hα0_ge, hε₁],
        by linarith only [hα0_lt, min_le_left ((δ - α₀) / 2) (ε_u / 2)]⟩, ?_⟩
      intro q hq hq1
      by_cases hqα : dR q ≤ α₀
      · exact hα0_ball q hq hqα
      · have h_proj : ∃ q₁ ∈ K_box, dR q₁ ≤ α₀ ∧ dist q q₁ < ε_u := by
          have hdR_gt : α₀ < dR q := lt_of_not_ge hqα
          have hdR_pos : 0 < dR q := lt_of_le_of_lt hα0_ge hdR_gt
          set t : ℝ := α₀ / dR q
          have ht0 : 0 ≤ t := div_nonneg hα0_ge hdR_pos.le
          have ht1 : t ≤ 1 := (div_le_one hdR_pos).mpr hdR_gt.le
          set q₁ : ℝ × ℝ :=
            (cx q.1 + t * (q.1 - cx q.1), cy q.2 + t * (q.2 - cy q.2))
          refine ⟨q₁, ⟨?_, ?_⟩, ?_, ?_⟩
          · have hx_u : q₁.1 ∈ Set.uIcc (cx q.1) q.1 := by
              rw [Set.mem_uIcc]
              rcases le_total (cx q.1) q.1 with h | h
              · exact Or.inl ⟨by nlinarith only [h, ht0], by nlinarith only [h, ht1]⟩
              · exact Or.inr ⟨by nlinarith only [h, ht1], by nlinarith only [h, ht0]⟩
            have hcx_K : cx q.1 ∈ Set.uIcc r₀ q₀.1 :=
              (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq.1 (hcx_uIcc q.1)
            exact (convex_uIcc _ _).ordConnected.uIcc_subset hcx_K hq.1 hx_u
          · have hy_u : q₁.2 ∈ Set.uIcc (cy q.2) q.2 := by
              rw [Set.mem_uIcc]
              rcases le_total (cy q.2) q.2 with h | h
              · exact Or.inl ⟨by nlinarith only [h, ht0], by nlinarith only [h, ht1]⟩
              · exact Or.inr ⟨by nlinarith only [h, ht1], by nlinarith only [h, ht0]⟩
            have hcy_K : cy q.2 ∈ Set.uIcc l₀ q₀.2 :=
              (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq.2 (hcy_uIcc q.2)
            exact (convex_uIcc _ _).ordConnected.uIcc_subset hcy_K hq.2 hy_u
          · have h1 := hproj_conv (x := q.1) hab.le ht0 ht1
            have h2 := hproj_conv (x := q.2) hcd.le ht0 ht1
            have h3 : max (t * |q.1 - cx q.1|) (t * |q.2 - cy q.2|) ≤ t * dR q :=
              max_le (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
            have htdR : t * dR q = α₀ := by dsimp [t]; field_simp [hdR_pos.ne']
            exact ((max_le_max h1 h2).trans h3).trans_eq htdR
          · have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
            have hdx : |q.1 - q₁.1| = (1 - t) * |q.1 - cx q.1| := by
              rw [show q.1 - q₁.1 = (1 - t) * (q.1 - cx q.1) by dsimp [q₁]; ring,
                abs_mul, abs_of_nonneg h1mt]
            have hdy : |q.2 - q₁.2| = (1 - t) * |q.2 - cy q.2| := by
              rw [show q.2 - q₁.2 = (1 - t) * (q.2 - cy q.2) by dsimp [q₁]; ring,
                abs_mul, abs_of_nonneg h1mt]
            change max |q.1 - q₁.1| |q.2 - q₁.2| < ε_u
            rw [hdx, hdy, ← mul_max_of_nonneg _ _ h1mt]
            have heq : (1 - t) * dR q = dR q - α₀ := by
              dsimp [t]; field_simp [hdR_pos.ne']
            have hle_eps : dR q - α₀ ≤ ε₁ := by linarith only [hq1]
            have heps_lt : ε₁ < ε_u :=
              lt_of_le_of_lt (min_le_right _ _) (by linarith only [hε_u])
            exact lt_of_le_of_lt (heq ▸ hle_eps) heps_lt
        rcases h_proj with ⟨q₁, hq1_K, hq1_α, hq1_dist⟩
        have hz_d : dist (z q) (z q₁) < ρ / 8 := huc_bd q hq q₁ hq1_K hq1_dist
        have hcq_K : (cx q₁.1, cy q₁.2) ∈ K_box :=
          ⟨(convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq1_K.1 (hcx_uIcc q₁.1),
           (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc hq1_K.2 (hcy_uIcc q₁.2)⟩
        have hcq_R : (cx q₁.1, cy q₁.2) ∈ Icc a b ×ˢ Icc c d := ⟨hcx_R q₁.1, hcy_R q₁.2⟩
        have hcq_D : (u_loc (cx q₁.1, cy q₁.2), v (cx q₁.1, cy q₁.2),
            w (cx q₁.1, cy q₁.2)) ∈ K_D :=
          hapriori hr0' hl0' hU_Om hU_I hU_J hu_cm hu_sol hu_h hu_v (cx q₁.1, cy q₁.2)
            ⟨hK_sub_U hcq_K, hcq_R⟩
        refine ⟨z (cx q₁.1, cy q₁.2), ⟨hcq_R, hcq_D⟩, ?_⟩
        rw [Metric.mem_ball]
        calc dist (z q) (z (cx q₁.1, cy q₁.2))
            ≤ dist (z q) (z q₁) + dist (z q₁) (z (cx q₁.1, cy q₁.2)) := dist_triangle _ _ _
          _ < ρ / 8 + ρ / 8 := add_lt_add_of_lt_of_le hz_d (by
              rw [dist_eq_norm]; exact hclose_α0 q₁ hq1_K hq1_α)
          _ < ρ / 2 := by linarith only [hρ]
    linarith only [le_csSup hA_bdd hα1_mem, hε₁]
  have hq0_K : q₀ ∈ K_box := ⟨Set.right_mem_uIcc, Set.right_mem_uIcc⟩
  have hq0_dR : dR q₀ ≤ δ := max_le (hcx_dist_le q₀.1 Set.right_mem_uIcc)
    (hcy_dist_le q₀.2 Set.right_mem_uIcc)
  have hq0_ball := hα0_ball q₀ hq0_K (hα0_eq ▸ hq0_dR)
  have hv_bd : ‖v q₀‖ ≤ B_K' := by
    rcases hq0_ball with ⟨z₀, hz0, hzb⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have hdv : ‖v q₀ - z₀.2.2.1‖ ≤ ρ :=
      ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans
        (le_trans hzb.le (half_le_self hρ.le))
    have h1 : ‖v q₀‖ ≤ ‖v q₀ - z₀.2.2.1‖ + ‖z₀.2.2.1‖ := by
      simpa [sub_add_cancel] using norm_add_le (v q₀ - z₀.2.2.1) z₀.2.2.1
    have h2 := hMK_v _ hz0.2
    rw [hBK'_eq]; linarith only [h1, hdv, h2]
  have hw_bd : ‖w q₀‖ ≤ B_K' := by
    rcases hq0_ball with ⟨z₀, hz0, hzb⟩
    rw [Metric.mem_ball, dist_eq_norm] at hzb
    have hdw : ‖w q₀ - z₀.2.2.2‖ ≤ ρ :=
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le _))).trans
        (le_trans hzb.le (half_le_self hρ.le))
    have h1 : ‖w q₀‖ ≤ ‖w q₀ - z₀.2.2.2‖ + ‖z₀.2.2.2‖ := by
      simpa [sub_add_cancel] using norm_add_le (w q₀ - z₀.2.2.2) z₀.2.2.2
    have h2 := hMK_w _ hz0.2
    rw [hBK'_eq]; linarith only [h1, hdw, h2]
  have hvx_bd : ‖partialFst (partialFst u_loc) q₀‖ ≤ G_2 :=
    hG2_ball_fst hq0 fun s hs ↦
      hα0_ball (q₀.1, s) ⟨Set.right_mem_uIcc,
        (convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc Set.right_mem_uIcc hs⟩
        (hα0_eq ▸ max_le (hcx_dist_le q₀.1 Set.right_mem_uIcc)
          (hcy_dist_le s ((convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc
            Set.right_mem_uIcc hs)))
  have hwy_bd : ‖partialSnd (partialSnd u_loc) q₀‖ ≤ G_2 :=
    hG2_ball_snd hq0 fun t ht ↦
      hα0_ball (t, q₀.2) ⟨(convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc
        Set.right_mem_uIcc ht, Set.right_mem_uIcc⟩
        (hα0_eq ▸ max_le (hcx_dist_le t
          ((convex_uIcc _ _).ordConnected.uIcc_subset Set.left_mem_uIcc
          Set.right_mem_uIcc ht)) (hcy_dist_le q₀.2 Set.right_mem_uIcc))
  exact ⟨hq0_ball, hv_bd, hw_bd, hvx_bd, hwy_bd⟩


end CollarEstimates

end TauCeti.PDE

end
