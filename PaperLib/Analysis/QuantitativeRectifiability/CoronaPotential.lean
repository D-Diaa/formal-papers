/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.QuantitativeRectifiability.CoronaDecomp

/-!
# Scale-Jump Potential and Upward Variation Bound

This module establishes:
1. Theorem 4 monotonicity for `scaleJumpAmp` (`scaleJumpAmp_mono_step`), constancy of `scaleJumpAmp`
   along flat Corona trees (`flatTree_root_amp_close`, `flatTree_node_amp_close`), and the
   quantitative `c₀ - 5 δ_err` jump drop on `B_bad(Q)` for `Stop_nf` cubes (`stop_nf_dropBall`).
2. The layer-indexed potential `coronaPot` (`Ψ_j`) over active cubes `activeFin` / `activeUnion`,
   its measurability, bounds, ancestor descent, and integrated upward variation bound
   (`coronaPot_upward_sum_le`).
-/


open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal RealInnerProductSpace

namespace MeasureTheory

@[expose] public section

variable {n : ℕ}

section ScaleJumpAndPot

variable {C C_Riesz : ℝ} (P : CoronaParams n C)

private lemma infDist_pos_of_slab {E : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x ν w : EuclideanSpace ℝ (Fin (n + 1))} {r ε : ℝ}
    (hxE : x ∈ E) (hr : 0 < r) (hν : ‖ν‖ = 1) (hε : 10 * ε ≤ 1)
    (hslab : ∀ y ∈ E ∩ Metric.closedBall x (81 * r), |⟪y - x, ν⟫| ≤ 10 * ε * r)
    (hwx : dist w x ≤ 60 * r) (hwip : 20 * r ≤ |⟪w - x, ν⟫|) :
    0 < Metric.infDist w E := by
  have hge : 10 * r ≤ Metric.infDist w E := by
    refine (Metric.le_infDist ⟨x, hxE⟩).mpr fun y hyE ↦ ?_
    by_cases hy81 : y ∈ Metric.closedBall x (81 * r)
    · have hy_s : |⟪y - x, ν⟫| ≤ 10 * ε * r := hslab y ⟨hyE, hy81⟩
      have hlip : |⟪w - x, ν⟫ - ⟪y - x, ν⟫| ≤ dist w y := by
        rw [← inner_sub_left, show (w - x) - (y - x) = w - y by abel]
        simpa [hν, dist_eq_norm] using abs_real_inner_le_norm (w - y) ν
      have hrev : |⟪w - x, ν⟫| - |⟪y - x, ν⟫| ≤ |⟪w - x, ν⟫ - ⟪y - x, ν⟫| :=
        abs_sub_abs_le_abs_sub _ _
      nlinarith
    · rw [Metric.mem_closedBall, not_le] at hy81
      linarith [dist_triangle y w x, dist_comm w y]
  linarith

/-- Theorem 4 monotonicity step for the truncated scale-jump potential `scaleJumpAmp`:
at a good-energy cube `(k, x)`, `Φ_{k+m}(z) ≤ Φ_k(z) + δ_mono` for all `m ∈ [1, m₀]`. -/
lemma CoronaParams.scaleJumpAmp_mono_step (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {k : ℕ} {x z : EuclideanSpace ℝ (Fin (n + 1))}
    (hk : P.kInit ≤ k) (hxE : x ∈ E)
    (hws : wideShellEnergy n E x (tenScale k) P.LBig P.MBig ≤ P.ηSmall)
    (hz : z ∈ E ∩ Metric.closedBall x (2 * tenScale k))
    {m : ℕ} (hm : m ∈ Finset.Icc 1 P.m₀) :
    scaleJumpAmp n E P.ρ₁ P.U₀ (k + m) z ≤ scaleJumpAmp n E P.ρ₁ P.U₀ k z + P.δMono := by
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  have hM_nn : 0 ≤ scaleJumpAmp n E P.ρ₁ P.U₀ k z + P.δMono :=
    add_nonneg (scaleJumpAmp_nonneg E hU₀ k z) P.hδ_mono_pos.le
  refine scaleJumpAmp_le hM_nn fun p₁ hp₁B hp₁i p₂ hp₂B hp₂i ↦ ?_
  have hsc : tenScale (k + m) = tenScale m * tenScale k := by
    rw [dyadicScale_add, mul_comm]
  rw [hsc, ← mul_assoc] at hp₁B hp₁i hp₂B hp₂i
  have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hxE
    (tenScale_pos k) P.LBig P.MBig
  obtain ⟨x₁, hx₁B, hx₁i, x₂, hx₂B, hx₂i, hdiff⟩ :=
    P.hmono hE hxE (tenScale_pos k) (P.ediam_ge_of_scale hdiam hk).2 hfin hws hz m hm
      hp₁B hp₁i hp₂B hp₂i
  have hle_k := le_scaleJumpAmp hU₀ hx₁B hx₁i hx₂B hx₂i
  by_cases hcap : ‖rieszDiff n (μH[n].restrict E) x₁ x₂‖ ≤ P.U₀
  · rw [min_eq_right hcap] at hle_k
    exact (min_le_right _ _).trans (hdiff.trans (by linarith))
  · push Not at hcap
    rw [min_eq_left hcap.le] at hle_k
    exact (min_le_left _ _).trans (by linarith [P.hδ_mono_pos])

/-- Root comparison for `scaleJumpAmp` at a flat-good cube `(k₀, x₀)`: for `z ∈ E` with
`dist z x₀ ≤ 14 * 10^{-k₀}`, `‖w₀‖ - 2 δ_err ≤ Φ_{k₀}(z) ≤ ‖w₀‖ + δ_err`. -/
lemma CoronaParams.flatTree_root_amp_close (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ z : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀E : x₀ ∈ E) (hfg : P.IsFlatGood E R₀ k₀ x₀)
    (hzE : z ∈ E) (hzx : dist z x₀ ≤ 14 * tenScale k₀) :
    let ν₀ := P.chosenNormal E k₀ x₀
    let w₀ := rieszDiff n (μH[n].restrict E) (x₀ + (50 * tenScale k₀) • ν₀)
      (x₀ + (-(50 * tenScale k₀)) • ν₀)
    ‖w₀‖ - 2 * P.δErr ≤ scaleJumpAmp n E P.ρ₁ P.U₀ k₀ z ∧
      scaleJumpAmp n E P.ρ₁ P.U₀ k₀ z ≤ ‖w₀‖ + P.δErr := by
  intro ν₀ w₀
  have hnb := (P.not_isBad_iff E R₀ k₀ x₀).mp hfg.1
  obtain ⟨hν₀, hν₀_slab⟩ := P.chosenNormal_spec hfg.2.2
  have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hx₀E
    (tenScale_pos k₀) P.LBig P.MBig
  obtain ⟨hc1, hc2, _, hw_up, _, hmono_q⟩ := P.hthm1 hE hx₀E (tenScale_pos k₀)
    (P.ediam_ge_of_scale hdiam hk₀).2 hfin hnb.2 hν₀ hν₀_slab
  have hε_sm : 25 * P.εSlab + P.ρ₂ ≤ 1 / 2 := by
    linarith [P.hε_slab_α, P.hρ₂_α, P.hα_31100, P.hα_pos]
  have hU₀_ge : ‖w₀‖ + 2 * P.δErr ≤ P.U₀ := by
    linarith [hw_up, P.hδ_err_one, P.hU₀_eq]
  have hρ₂_ρ₁ : P.ρ₂ ≤ P.ρ₁ := by
    have hsc : tenScale P.m₀ ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le P.m₀)
    nlinarith [P.hρ₂_ρ₁, P.hρ₁_pos]
  refine ⟨scaleJumpAmp_ge_of_slab hn hE le_rfl (by linarith [tenScale_pos k₀]) hν₀ hzE hzx
    P.hρ₁_le P.hε_slab_pos.le P.hρ₂_pos.le hε_sm P.hδ_err_pos.le hν₀_slab hc1 hc2 hU₀_ge,
    scaleJumpAmp_le_of_slab (by linarith [tenScale_pos k₀]) hρ₂_ρ₁ P.hδ_err_pos.le hmono_q⟩

/-- Node comparison for `scaleJumpAmp` along a flat Corona tree `T` rooted at `(k₀, x₀)`:
for any `(k, q)` with `T.mem k q` and `z ∈ E` with `dist z q ≤ 14 * 10^{-k}`,
`Φ_k(z)` stays within `[‖w₀‖ - (2 δ_V + 4 δ_err), ‖w₀‖ + (2 δ_V + 3 δ_err)]`. -/
lemma CoronaParams.flatTree_node_amp_close (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀ : x₀ ∈ H.net k₀) (hfg : P.IsFlatGood E R₀ k₀ x₀)
    {k : ℕ} {q z : EuclideanSpace ℝ (Fin (n + 1))}
    (hm : (P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg).mem k q)
    (hzE : z ∈ E) (hzq : dist z q ≤ 14 * tenScale k) :
    let ν₀ := P.chosenNormal E k₀ x₀
    let w₀ := rieszDiff n (μH[n].restrict E) (x₀ + (50 * tenScale k₀) • ν₀)
      (x₀ + (-(50 * tenScale k₀)) • ν₀)
    ‖w₀‖ - (2 * P.δV + 4 * P.δErr) ≤ scaleJumpAmp n E P.ρ₁ P.U₀ k z ∧
      scaleJumpAmp n E P.ρ₁ P.U₀ k z ≤ ‖w₀‖ + (2 * P.δV + 3 * P.δErr) := by
  intro ν₀ w₀
  obtain ⟨ν_q, hν_q, hν_ang, hν_slab⟩ :=
    P.buildFlatTree_node_slab hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg k q hm
  obtain ⟨hν₀, hν₀_slab⟩ := P.chosenNormal_spec hfg.2.2
  have hqg := hm.2.2.2 k hm.1 le_rfl
  rw [H.ancUp_self] at hqg
  have hqE : q ∈ E := hKE (H.subset k hm.2.1)
  have hx₀E : x₀ ∈ E := hKE (H.subset k₀ hx₀)
  have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hqE
    (tenScale_pos k) P.LBig P.MBig
  obtain ⟨hc1, hc2, _, hwq_up, _, hmono_q⟩ := P.hthm1 hE hqE (tenScale_pos k)
    (P.ediam_ge_of_scale hdiam (hk₀.trans hm.1)).2 hfin hqg.2.2.2.1 hν_q hν_slab
  set w_q := rieszDiff n (μH[n].restrict E) (q + (50 * tenScale k) • ν_q)
    (q + (-(50 * tenScale k)) • ν_q)
  set a₁ := q + (50 * tenScale k) • ν₀
  set a₂ := q + (-(50 * tenScale k)) • ν₀
  set w_q0 := rieszDiff n (μH[n].restrict E) a₁ a₂
  have hrk : 0 < tenScale k := tenScale_pos k
  have hr₀ : 0 < tenScale k₀ := tenScale_pos k₀
  have hε_sm : 25 * P.εSlab + P.ρ₂ ≤ 1 / 2 := by
    linarith [P.hε_slab_α, P.hρ₂_α, P.hα_31100, P.hα_pos]
  have hε10 : 10 * P.εSlab ≤ 1 := by linarith [P.hε_slab_α, P.hα_31100]
  have hρ₂_ρ₁ : P.ρ₂ ≤ P.ρ₁ := by
    have hsc : tenScale P.m₀ ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le P.m₀)
    nlinarith [P.hρ₂_ρ₁, P.hρ₁_pos]
  have hamp_lo : ‖w_q‖ - 2 * P.δErr ≤ scaleJumpAmp n E P.ρ₁ P.U₀ k z :=
    scaleJumpAmp_ge_of_slab hn hE le_rfl (by linarith) hν_q hzE hzq P.hρ₁_le P.hε_slab_pos.le
      P.hρ₂_pos.le hε_sm P.hδ_err_pos.le hν_slab hc1 hc2
      (by linarith [hwq_up, P.hδ_err_one, P.hU₀_eq])
  have hamp_hi : scaleJumpAmp n E P.ρ₁ P.U₀ k z ≤ ‖w_q‖ + P.δErr :=
    scaleJumpAmp_le_of_slab (by linarith) hρ₂_ρ₁ P.hδ_err_pos.le hmono_q
  -- Compare `w_q0` with `w_q` via `hc1, hc2`
  have hip_ν : 1 - P.α / 2 ≤ ⟪ν₀, ν_q⟫ := by
    have h1 : ⟪ν₀, ν_q⟫ = 1 + ⟪ν₀ - ν_q, ν_q⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hν_q]; ring
    have h2 : |⟪ν₀ - ν_q, ν_q⟫| ≤ P.α / 2 := by
      have hcs := abs_real_inner_le_norm (ν₀ - ν_q) ν_q
      rw [hν_q, mul_one, norm_sub_rev] at hcs
      exact hcs.trans hν_ang
    linarith [(abs_le.mp h2).1]
  have ha₁_dist : dist a₁ q = 50 * tenScale k := by
    rw [dist_eq_norm, show a₁ - q = (50 * tenScale k) • ν₀ by dsimp only [a₁]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity), hν₀, mul_one]
  have ha₂_dist : dist a₂ q = 50 * tenScale k := by
    rw [dist_eq_norm, show a₂ - q = (-(50 * tenScale k)) • ν₀ by dsimp only [a₂]; abel,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hν₀, mul_one]
  have ha₁_ip : 40 * tenScale k ≤ ⟪a₁ - q, ν_q⟫ := by
    rw [show a₁ - q = (50 * tenScale k) • ν₀ by dsimp only [a₁]; abel, real_inner_smul_left]
    nlinarith [P.hα_31100]
  have ha₂_ip : ⟪a₂ - q, ν_q⟫ ≤ -(40 * tenScale k) := by
    rw [show a₂ - q = (-(50 * tenScale k)) • ν₀ by dsimp only [a₂]; abel, real_inner_smul_left]
    nlinarith [P.hα_31100]
  have ha₁_c := hc1 a₁ (Metric.mem_closedBall.mpr (by linarith))
    (by nlinarith [hε_sm, P.hε_slab_pos, hrk])
  have ha₂_c := hc2 a₂ (Metric.mem_closedBall.mpr (by linarith))
    (by nlinarith [hε_sm, P.hε_slab_pos, hrk])
  have hinf_a₁ : 0 < Metric.infDist a₁ E :=
    infDist_pos_of_slab hqE hrk hν_q hε10 hν_slab (by linarith)
      ((by linarith : 20 * tenScale k ≤ ⟪a₁ - q, ν_q⟫).trans (le_abs_self _))
  have hinf_a₂ : 0 < Metric.infDist a₂ E :=
    infDist_pos_of_slab hqE hrk hν_q hε10 hν_slab (by linarith)
      ((by linarith : 20 * tenScale k ≤ -⟪a₂ - q, ν_q⟫).trans (neg_le_abs _))
  have hinf_qp : 0 < Metric.infDist (q + (50 * tenScale k) • ν_q) E := by
    refine infDist_pos_of_slab hqE hrk hν_q hε10 hν_slab ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        hν_q, mul_one]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
        mul_one, abs_of_pos (by positivity)]; linarith
  have hinf_qn : 0 < Metric.infDist (q + (-(50 * tenScale k)) • ν_q) E := by
    refine infDist_pos_of_slab hqE hrk hν_q hε10 hν_slab ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity), hν_q, mul_one]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
        mul_one, abs_neg, abs_of_pos (by positivity)]; linarith
  have hinf_x0p : 0 < Metric.infDist (x₀ + (50 * tenScale k₀) • ν₀) E := by
    refine infDist_pos_of_slab hx₀E hr₀ hν₀ hε10 hν₀_slab ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        hν₀, mul_one]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀, one_pow,
        mul_one, abs_of_pos (by positivity)]; linarith
  have hinf_x0n : 0 < Metric.infDist (x₀ + (-(50 * tenScale k₀)) • ν₀) E := by
    refine infDist_pos_of_slab hx₀E hr₀ hν₀ hε10 hν₀_slab ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity), hν₀, mul_one]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν₀, one_pow,
        mul_one, abs_neg, abs_of_pos (by positivity)]; linarith
  have hdiff1 : |‖w_q0‖ - ‖w_q‖| ≤ 2 * P.δErr :=
    (abs_norm_sub_norm_le w_q0 w_q).trans
      ((norm_rieszDiff_sub_rieszDiff_le hn hE hinf_a₁ hinf_a₂ hinf_qp hinf_qn).trans (by linarith))
  have hdiff2 : |‖w_q0‖ - ‖w₀‖| ≤ 2 * P.δV :=
    (abs_norm_sub_norm_le w_q0 w₀).trans
      ((norm_rieszDiff_sub_rieszDiff_le hn hE hinf_a₁ hinf_a₂ hinf_x0p hinf_x0n).trans
        (by linarith [hqg.2.2.2.2.2.1, hqg.2.2.2.2.2.2]))
  exact ⟨by linarith [(abs_le.mp hdiff1).1, (abs_le.mp hdiff1).2,
      (abs_le.mp hdiff2).1, (abs_le.mp hdiff2).2],
    by linarith [(abs_le.mp hdiff1).1, (abs_le.mp hdiff1).2,
      (abs_le.mp hdiff2).1, (abs_le.mp hdiff2).2]⟩

/-- Existence of a non-flat drop ball `B_bad(q) = ball x_bad ((ε₂ / 6) * 10^{-k'})` for every
non-flat stopping cube `q = (k', x')` of a flat Corona tree `T`: on `E ∩ B_bad(q)`, `Φ` drops by
at least `c₀ - 5 δ_err` between scales `k'` and `k' + m₀`, and
`μ(H.cube q) ≤ C_ratio * μ(E ∩ B_bad)`. -/
lemma CoronaParams.stop_nf_dropBall (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} {k₀ : ℕ} {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hk₀ : P.kInit ≤ k₀) (hx₀ : x₀ ∈ H.net k₀) (hfg : P.IsFlatGood E R₀ k₀ x₀)
    {k' : ℕ} {x' : EuclideanSpace ℝ (Fin (n + 1))}
    (hst : (P.buildFlatTree hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
      hk₀ hx₀ hfg).IsStop k' x')
    (hnf : P.IsNonFlat E R₀ k' x') :
    ∃ x_bad ∈ E, dist x_bad x' ≤ 14 * tenScale k' ∧
      (∀ z ∈ E ∩ Metric.ball x_bad ((P.ε₂ / 6) * tenScale k'),
        z ∈ Metric.ball 0 R₀ ∧
        P.c₀ - 5 * P.δErr ≤
          scaleJumpAmp n E P.ρ₁ P.U₀ k' z - scaleJumpAmp n E P.ρ₁ P.U₀ (k' + P.m₀) z) ∧
      μH[n] (H.cube k' x') ≤
        ENNReal.ofReal P.CRatio * μH[n] (E ∩ Metric.ball x_bad ((P.ε₂ / 6) * tenScale k')) := by
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  obtain ⟨hx'_int, _, _, ν_q, hν_q, _, hslab_s, hslab_r⟩ :=
    P.buildFlatTree_stop_prop hn hC_Riesz H hKE hE hdiam hRiesz hk₀ hx₀ hfg k' x' hst
  have hnb := (P.not_isBad_iff E R₀ k' x').mp hnf.1
  have hnot_flat : ¬ IsBilateralFlatWith E x' (10 * tenScale k') P.ε₂ := by
    intro hfl
    exact hnf.2 ⟨hnf.1, hfl, ν_q, hν_q, hslab_r⟩
  have hx'E : x' ∈ E := hKE (H.subset k' hst.2.1)
  have hrk : 0 < tenScale k' := tenScale_pos k'
  have hs : 0 < (20 / 19 : ℝ) * tenScale k' := by positivity
  have hfin := lintegral_wideShellSet_lt_top_of_rieszBound hn hC_Riesz hE hRiesz hx'E hrk
    P.LBig P.MBig
  have hdiam_s := (P.ediam_ge_of_scale hdiam (hk₀.trans hst.1.le)).1
  have hdiam_r := (P.ediam_ge_of_scale hdiam (hk₀.trans hst.1.le)).2
  obtain ⟨x_bad, ⟨hx_badE, hx_bad_cb⟩, hdrop⟩ :=
    P.hthm2 hE hx'E hrk hdiam_s hfin hnb.2 hν_q
      (fun y hy ↦ (hslab_s y hy).trans (by nlinarith only [P.hε_slab_pos, hrk])) hnot_flat
  obtain ⟨hc1, hc2, hw_lo, hw_up, _, _⟩ :=
    P.hthm1 hE hx'E hrk hdiam_r hfin hnb.2 hν_q hslab_r
  set s := (20 / 19 : ℝ) * tenScale k'
  set w_r := rieszDiff n (μH[n].restrict E) (x' + (50 * tenScale k') • ν_q)
    (x' + (-(50 * tenScale k')) • ν_q)
  set w_s := rieszDiff n (μH[n].restrict E) (x' + (50 * s) • ν_q) (x' + (-(50 * s)) • ν_q)
  have hε₂_le : P.ε₂ ≤ 1 := by
    have := P.hε_slab_bound.trans (min_le_left _ _); linarith [P.hε₂_eq]
  have hε_sm : 25 * P.εSlab + P.ρ₂ ≤ 1 / 2 := by
    linarith [P.hε_slab_α, P.hρ₂_α, P.hα_31100, P.hα_pos]
  have hε10 : 10 * P.εSlab ≤ 1 := by linarith [P.hε_slab_α, P.hα_31100]
  have hdx_bad : dist x_bad x' ≤ 13 * s := Metric.mem_closedBall.mp hx_bad_cb
  have hdx_bad14 : dist x_bad x' ≤ 14 * tenScale k' := by dsimp only [s] at hdx_bad; linarith
  -- Compare `w_s` with `w_r` via `hc1, hc2`
  have hws_p : ‖rieszDiff n (μH[n].restrict E) (x' + (50 * s) • ν_q)
      (x' + (50 * tenScale k') • ν_q)‖ ≤ P.δErr := by
    refine hc1 _ ?_ ?_
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hν_q, mul_one]; dsimp only [s]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
        mul_one]; dsimp only [s]; nlinarith [hε_sm, P.hε_slab_pos, hrk]
  have hws_n : ‖rieszDiff n (μH[n].restrict E) (x' + (-(50 * s)) • ν_q)
      (x' + (-(50 * tenScale k')) • ν_q)‖ ≤ P.δErr := by
    refine hc2 _ ?_ ?_
    · rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hν_q, mul_one]
      dsimp only [s]; linarith
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
        mul_one]; dsimp only [s]; nlinarith [hε_sm, P.hε_slab_pos, hrk]
  have hinf_pt : ∀ c : ℝ, 20 * tenScale k' ≤ |c| → |c| ≤ 60 * tenScale k' →
      0 < Metric.infDist (x' + c • ν_q) E := fun c hc1' hc2' ↦ by
    refine infDist_pos_of_slab hx'E hrk hν_q hε10 hslab_r ?_ ?_
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hν_q, mul_one]; exact hc2'
    · rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν_q, one_pow,
        mul_one]; exact hc1'
  have hws_le_wr : ‖w_s‖ ≤ ‖w_r‖ + 2 * P.δErr := by
    have h1 := norm_rieszDiff_sub_rieszDiff_le hn hE
      (hinf_pt (50 * s) (by rw [abs_of_pos (by positivity)]; dsimp only [s]; linarith)
        (by rw [abs_of_pos (by positivity)]; dsimp only [s]; linarith))
      (hinf_pt (-(50 * s)) (by rw [abs_neg, abs_of_pos (by positivity)]; dsimp only [s]; linarith)
        (by rw [abs_neg, abs_of_pos (by positivity)]; dsimp only [s]; linarith))
      (hinf_pt (50 * tenScale k') (by rw [abs_of_pos (by positivity)]; linarith)
        (by rw [abs_of_pos (by positivity)]; linarith))
      (hinf_pt (-(50 * tenScale k')) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
        (by rw [abs_neg, abs_of_pos (by positivity)]; linarith))
    have h2 : ‖w_s‖ - ‖w_r‖ ≤ ‖w_s - w_r‖ := norm_sub_norm_le w_s w_r
    linarith
  refine ⟨x_bad, hx_badE, hdx_bad14, fun z ⟨hzE, hzB⟩ ↦ ?_, ?_⟩
  · have hdz_bad : dist z x_bad < (P.ε₂ / 6) * tenScale k' := Metric.mem_ball.mp hzB
    have hdz_x' : dist z x' ≤ 14 * tenScale k' := by
      have := dist_triangle z x_bad x'
      dsimp only [s] at hdx_bad
      nlinarith
    have hz_ball : z ∈ Metric.ball 0 R₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖z‖ ≤ ‖x'‖ + dist z x' := by
        simpa [dist_eq_norm, norm_sub_rev] using norm_le_norm_add_norm_sub' z x'
      linarith
    have hlo_k' : ‖w_r‖ - 2 * P.δErr ≤ scaleJumpAmp n E P.ρ₁ P.U₀ k' z :=
      scaleJumpAmp_ge_of_slab hn hE le_rfl (by linarith) hν_q hzE hdz_x' P.hρ₁_le
        P.hε_slab_pos.le P.hρ₂_pos.le hε_sm P.hδ_err_pos.le hslab_r hc1 hc2
        (by linarith [hw_up, P.hδ_err_one, P.hU₀_eq])
    have hhi_km : scaleJumpAmp n E P.ρ₁ P.U₀ (k' + P.m₀) z ≤
        (1 - P.cDrop) * ‖w_s‖ + P.δErr := by
      have hcDrop_le : P.cDrop ≤ 1 := by rw [P.hc_drop_eq]; norm_num
      refine scaleJumpAmp_le (by have := P.hδ_err_pos; have := norm_nonneg w_s; nlinarith)
        fun p₁ hp₁B hp₁i p₂ hp₂B hp₂i ↦ ?_
      have hsc : tenScale (k' + P.m₀) = tenScale P.m₀ * tenScale k' := by
        rw [dyadicScale_add, mul_comm]
      have h2m : 2 * tenScale (k' + P.m₀) + (P.ε₂ / 6) * tenScale k' ≤ (P.ε₂ / 3) * s := by
        rw [hsc]; dsimp only [s]; nlinarith [P.hm₀_scale, P.hε₂_pos]
      have hp₁_xb : p₁ ∈ Metric.closedBall x_bad ((P.ε₂ / 3) * s) :=
        Metric.mem_closedBall.mpr (by
          have := Metric.mem_closedBall.mp hp₁B
          have := dist_triangle p₁ z x_bad
          linarith)
      have hp₂_xb : p₂ ∈ Metric.closedBall x_bad ((P.ε₂ / 3) * s) :=
        Metric.mem_closedBall.mpr (by
          have := Metric.mem_closedBall.mp hp₂B
          have := dist_triangle p₂ z x_bad
          linarith)
      have hρ_le : P.ρ₂ * s ≤ P.ρ₁ * tenScale (k' + P.m₀) := by
        rw [hsc]; dsimp only [s]; nlinarith [P.hρ₂_ρ₁]
      exact (min_le_right _ _).trans
        (hdrop p₁ hp₁_xb (hρ_le.trans hp₁i) p₂ hp₂_xb (hρ_le.trans hp₂i))
    have hwr_ge : P.L₀ / 2 ≤ ‖w_r‖ := by
      have hip : ⟪w_r, ν_q⟫ ≤ ‖w_r‖ := by
        have := abs_real_inner_le_norm w_r ν_q
        rw [hν_q, mul_one] at this
        exact (le_abs_self _).trans this
      linarith [P.hδ_err_L₀]
    have hcDrop_pos : 0 < P.cDrop := by rw [P.hc_drop_eq]; norm_num
    have hcDrop_le : P.cDrop ≤ 1 := by rw [P.hc_drop_eq]; norm_num
    have hdrop_L : P.c₀ ≤ P.cDrop * ‖w_r‖ := by
      rw [P.hc₀_eq]; nlinarith
    refine ⟨hz_ball, ?_⟩
    nlinarith [P.hδ_err_pos]
  · -- Measure ratio `μ(H.cube k' x') ≤ C_ratio * μ(E ∩ ball x_bad ((ε₂ / 6) * r_{k'}))`
    have hC : 0 < C := hE.pos_constant
    have hup := cube_measure_upper hE hK hdiam k' hst.2.1
    have hsc_le : tenScale k' ≤ 1 := by
      simpa [dyadicScale_zero] using dyadicScale_antitone (Nat.zero_le k')
    have hrad_pos : 0 < (P.ε₂ / 6) * tenScale k' := by have := P.hε₂_pos; positivity
    have hrad_le2 : (P.ε₂ / 6) * tenScale k' ≤ 2 := by
      nlinarith only [P.hε₂_pos, hε₂_le, hrk, hsc_le]
    have hrad_diam : ENNReal.ofReal ((P.ε₂ / 6) * tenScale k') ≤ Metric.ediam E :=
      (ENNReal.ofReal_le_ofReal hrad_le2).trans hdiam
    have hlow := hE.lower_bound hx_badE hrad_pos hrad_diam
    have hmul : ENNReal.ofReal (C * (2 * tenScale k') ^ n) =
        ENNReal.ofReal P.CRatio * ENNReal.ofReal (C⁻¹ * ((P.ε₂ / 6) * tenScale k') ^ n) := by
      rw [← ENNReal.ofReal_mul (by rw [P.hC_ratio_eq]; have := P.hε₂_pos; positivity),
        P.hC_ratio_eq]
      congr 1
      have hεne : P.ε₂ ≠ 0 := P.hε₂_pos.ne'
      have hCne : C ≠ 0 := hC.ne'
      calc C * (2 * tenScale k') ^ n
          = (C ^ 2 * C⁻¹) * (((12 / P.ε₂) * (P.ε₂ / 6)) * tenScale k') ^ n := by
              congr 1
              · field_simp [hCne]
              · congr 1; field_simp [hεne]; ring
        _ = C ^ 2 * (12 / P.ε₂) ^ n * (C⁻¹ * ((P.ε₂ / 6) * tenScale k') ^ n) := by
              rw [mul_pow, mul_pow]; ring
    exact hup.trans (hmul.le.trans (mul_le_mul_right hlow _))

/-- Active finset of cubes in layer `j` with scale `< Hlim`. -/
noncomputable def CoronaParams.activeFin (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (Hlim j : ℕ) : Finset (ℕ × EuclideanSpace ℝ (Fin (n + 1))) :=
  (P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim).filter fun p ↦
    @Decidable.decide (p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j)
      (Classical.propDecidable _)

/-- Union of active cubes in layer `j` with scale `< Hlim`. -/
noncomputable def CoronaParams.activeUnion (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (Hlim j : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⋃ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j, H.cube p.1 p.2

/-- Membership characterization for `CoronaParams.activeUnion`. -/
@[simp]
lemma CoronaParams.mem_activeUnion (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (Hlim j : ℕ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    z ∈ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j ↔
      ∃ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j, z ∈ H.cube p.1 p.2 := by
  simp only [CoronaParams.activeUnion, mem_iUnion, exists_prop]

/-- Layer-indexed potential `Ψ_j(z)` tracking `scaleJumpAmp` along the active Corona cubes
below scale `Hlim`, freezing its value once `z` leaves `activeUnion Hlim j`. -/
noncomputable def CoronaParams.coronaPot (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (Hlim j : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
  Nat.rec
    (fun z ↦ ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim 0,
      (H.cube p.1 p.2).indicator (scaleJumpAmp n E P.ρ₁ P.U₀ p.1) z)
    (fun k prev z ↦
      (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1)).indicator
        (fun w ↦ ∑ q ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1),
          (H.cube q.1 q.2).indicator (scaleJumpAmp n E P.ρ₁ P.U₀ q.1) w) z +
      (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1))ᶜ.indicator prev z)
    j

lemma CoronaParams.mem_activeFin_iff (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (Hlim j : ℕ)
    (p : ℕ × EuclideanSpace ℝ (Fin (n + 1))) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j ↔
      p.1 < Hlim ∧ p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j := by
  intro hKE
  have hmb := P.mem_finCubesBelow_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim p
  dsimp only at hmb
  rw [CoronaParams.activeFin, Finset.mem_filter, hmb]
  constructor
  · rintro ⟨⟨h1, _⟩, h2⟩
    exact ⟨h1, by simpa only [decide_eq_true_eq] using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, j, h2⟩, by simp only [decide_eq_true_eq]; exact h2⟩

lemma CoronaParams.measurable_coronaPot (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (Hlim j : ℕ) :
    Measurable (P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j) := by
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  have hsum_m : ∀ k : ℕ, Measurable fun z ↦
      ∑ q ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim k,
        (H.cube q.1 q.2).indicator (scaleJumpAmp n E P.ρ₁ P.U₀ q.1) z := fun k ↦
    Finset.measurable_sum _ fun q _ ↦
      (measurable_scaleJumpAmp hn hE P.hρ₁_pos hU₀ q.1).indicator (H.measurableSet_cube q.1 q.2)
  have hU_m : ∀ k : ℕ,
      MeasurableSet (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim k) := fun k ↦
    Finset.measurableSet_biUnion _ fun q _ ↦ H.measurableSet_cube q.1 q.2
  induction j with
  | zero => exact hsum_m 0
  | succ k ih =>
    exact ((hsum_m (k + 1)).indicator (hU_m (k + 1))).add (ih.indicator (hU_m (k + 1)).compl)

lemma CoronaParams.coronaPot_eq_of_mem (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (Hlim j : ℕ)
    {p : ℕ × EuclideanSpace ℝ (Fin (n + 1))} {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ P.activeFin hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
      R₀ Hlim j)
    (hz : z ∈ H.cube p.1 p.2) :
    P.coronaPot hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz R₀ Hlim j z =
      scaleJumpAmp n E P.ρ₁ P.U₀ p.1 z := by
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hmem := P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j
  have hsum_eq : ∑ q ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
      (H.cube q.1 q.2).indicator (scaleJumpAmp n E P.ρ₁ P.U₀ q.1) z =
      scaleJumpAmp n E P.ρ₁ P.U₀ p.1 z := by
    rw [Finset.sum_eq_single p]
    · exact Set.indicator_of_mem hz _
    · intro q hq hne
      have hdisj := (hsp j).2 ((hmem q).mp hq).2 ((hmem p).mp hp).2 hne
      exact Set.indicator_of_notMem (fun hzq ↦ Set.disjoint_left.mp hdisj hzq hz) _
    · intro habs; exact (habs hp).elim
  cases j with
  | zero => exact hsum_eq
  | succ k =>
    have hzU : z ∈ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1) :=
      mem_biUnion hp hz
    change (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1)).indicator _ z +
        (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1))ᶜ.indicator _ z = _
    rw [Set.indicator_of_mem hzU, Set.indicator_of_notMem (by simpa using hzU), add_zero]
    exact hsum_eq

lemma CoronaParams.coronaPot_succ_eq_of_notMem (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hKE : K ⊆ E) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    (R₀ : ℝ) (Hlim j : ℕ) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ∉ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1)) :
    P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1) z =
      P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j z := by
  change (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1)).indicator _ z +
      (P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1))ᶜ.indicator _ z = _
  rw [Set.indicator_of_notMem hz, Set.indicator_of_mem hz, zero_add]
  rfl

lemma CoronaParams.coronaPot_bounds (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (Hlim j : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    0 ≤ P.coronaPot hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
        R₀ Hlim j z ∧
      P.coronaPot hn hC_Riesz H (by rw [hK]; exact inter_subset_left) hE hdiam hRiesz
        R₀ Hlim j z ≤ P.U₀ := by
  have hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  induction j with
  | zero =>
    by_cases hzU : z ∈ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim 0
    · rw [CoronaParams.activeUnion, mem_iUnion₂] at hzU
      obtain ⟨p, hp, hzp⟩ := hzU
      rw [P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim 0 hp hzp]
      exact ⟨scaleJumpAmp_nonneg E hU₀ p.1 z, scaleJumpAmp_le_top E hU₀ p.1 z⟩
    · have h0 : P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim 0 z = 0 := by
        change ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim 0,
          (H.cube p.1 p.2).indicator _ z = 0
        refine Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (fun hzp ↦
          hzU (mem_biUnion hp hzp)) _
      rw [h0]; exact ⟨le_rfl, hU₀⟩
  | succ k ih =>
    by_cases hzU : z ∈ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (k + 1)
    · rw [CoronaParams.activeUnion, mem_iUnion₂] at hzU
      obtain ⟨q, hq, hzq⟩ := hzU
      rw [P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim (k + 1) hq hzq]
      exact ⟨scaleJumpAmp_nonneg E hU₀ q.1 z, scaleJumpAmp_le_top E hU₀ q.1 z⟩
    · rw [P.coronaPot_succ_eq_of_notMem hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim k hzU]
      exact ih

private lemma ennreal_sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α)
    (f : α → ℝ≥0∞) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
  exact add_le_add_right (Finset.sum_le_sum_of_subset Finset.sdiff_subset) _


lemma CoronaParams.activeFin_ancestor (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (Hlim : ℕ) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    ∀ {j : ℕ} {p : ℕ × EuclideanSpace ℝ (Fin (n + 1))} {z : EuclideanSpace ℝ (Fin (n + 1))},
      p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j → z ∈ H.cube p.1 p.2 →
      ∀ i ≤ j, ∃ r ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim i,
        z ∈ H.cube r.1 r.2 ∧ r.1 ≤ p.1 ∧ (i < j → r.1 < p.1) := by
  intro hKE j
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  induction j with
  | zero =>
    intro p z hp hz i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact ⟨p, hp, hz, le_rfl, fun h ↦ by omega⟩
  | succ k ih =>
    intro p z hp hz i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · exact ⟨p, hp, hz, le_rfl, fun h ↦ by omega⟩
    · have hp_m := (P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim (k + 1) p).mp hp
      have hpL : p ∈ ⋃ q ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ k,
          P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ q := hp_m.2
      rw [mem_iUnion₂] at hpL
      obtain ⟨q, hqL, hp_ch⟩ := hpL
      have hq_sp := (hsp k).1 q hqL
      have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀
        (by omega : P.kInit ≤ q.1) hq_sp.2.1).1 p hp_ch
      have hq_act : q ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim k :=
        (P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim k q).mpr
          ⟨hcs.1.trans hp_m.1, hqL⟩
      obtain ⟨r, hr_act, hzr, hr_le, _⟩ := ih hq_act (hcs.2.2.1 hz) i (Nat.lt_succ_iff.mp hlt)
      exact ⟨r, hr_act, hzr, hr_le.trans hcs.1.le, fun _ ↦ lt_of_le_of_lt hr_le hcs.1⟩

/-- Integrated upward variation bound for `coronaPot` across layers `j < Hlim`. -/
lemma CoronaParams.coronaPot_upward_sum_le (hn : 1 ≤ n) (hC_Riesz : 0 < C_Riesz)
    {K E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (H : NetHierarchy K)
    (hK : K = E ∩ Metric.closedBall 0 4) (hE : IsADRegularSetWith n C E)
    (hdiam : ENNReal.ofReal 2 ≤ Metric.ediam E)
    (hRiesz : ∀ ⦃f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ⦄,
      MemLp f 2 (μH[n].restrict E) →
      ∫⁻ x in Eᶜ,
          ENNReal.ofReal (Metric.infDist x E *
            ‖fderiv ℝ (vectorRieszLayerPotential n E f) x‖ ^ 2) ∂volume ≤
        ENNReal.ofReal C_Riesz * ∫⁻ y in E, ENNReal.ofReal (f y ^ 2) ∂μH[n])
    {R₀ : ℝ} (hR₀ : R₀ ∈ Set.Icc (2 : ℝ) (5 / 2)) (Hlim : ℕ) :
    let hKE : K ⊆ E := by rw [hK]; exact inter_subset_left
    let Ψ := P.coronaPot hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim
    ∑ j ∈ Finset.range Hlim,
        ∫⁻ z in E ∩ Metric.closedBall 0 3,
          ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z)) ∂μH[n] ≤
      ENNReal.ofReal (2 * P.δV + 5 * P.δErr + P.δMono) *
        (∑ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim, μH[n] (H.cube p.1 p.2)) +
      ENNReal.ofReal P.δMono *
        (∑ p ∈ P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim, μH[n] (H.cube p.1 p.2)) +
      ENNReal.ofReal P.U₀ *
        (∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim, μH[n] (H.cube p.1 p.2)) := by
  intro hKE Ψ
  have hKcl : IsClosed K := by rw [hK]; exact hE.isClosed.inter Metric.isClosed_closedBall
  have hsp := P.coronaLayer_spec hn hC_Riesz H hK hE hdiam hRiesz hR₀
  have hU₀ : 0 ≤ P.U₀ := by linarith [P.hU₀_ge]
  let wt : ℕ × EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ := fun p ↦
    @ite _ (P.IsFlatGood E R₀ p.1 p.2) (Classical.propDecidable _)
      (ENNReal.ofReal (2 * P.δV + 5 * P.δErr + P.δMono))
      (@ite _ (P.IsNonFlat E R₀ p.1 p.2) (Classical.propDecidable _)
        (ENNReal.ofReal P.δMono) (ENNReal.ofReal P.U₀))
  have hpt : ∀ j ∈ Finset.range Hlim, ∀ z ∈ E ∩ Metric.closedBall 0 3,
      ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z)) ≤
        ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
          (H.cube p.1 p.2).indicator (fun _ ↦ wt p) z := by
    intro j _ z ⟨hzE, _⟩
    by_cases hzU : z ∈ P.activeUnion hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim (j + 1)
    · rw [CoronaParams.activeUnion, mem_iUnion₂] at hzU
      obtain ⟨c, hc_act, hzc⟩ := hzU
      have hc_m := (P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim (j + 1) c).mp
        hc_act
      have hcL : c ∈ ⋃ p ∈ P.coronaLayer hn hC_Riesz H hKE hE hdiam hRiesz R₀ j,
          P.stepChildren hn hC_Riesz H hKE hE hdiam hRiesz R₀ p := hc_m.2
      rw [mem_iUnion₂] at hcL
      obtain ⟨p, hpL, hc_ch⟩ := hcL
      have hp_sp := (hsp j).1 p hpL
      have hp1 : P.kInit ≤ p.1 := by omega
      have hcs := (P.stepChildren_spec hn hC_Riesz H hKcl hKE hE hdiam hRiesz R₀ hp1 hp_sp.2.1).1
        c hc_ch
      have hp_act : p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j :=
        (P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j p).mpr
          ⟨hcs.1.trans hc_m.1, hpL⟩
      have hzp : z ∈ H.cube p.1 p.2 := hcs.2.2.1 hzc
      have hΨ1 : Ψ (j + 1) z = scaleJumpAmp n E P.ρ₁ P.U₀ c.1 z :=
        P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim (j + 1) hc_act hzc
      have hΨ0 : Ψ j z = scaleJumpAmp n E P.ρ₁ P.U₀ p.1 z :=
        P.coronaPot_eq_of_mem hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j hp_act hzp
      have hterm : ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z)) ≤ wt p := by
        rw [hΨ1, hΨ0]
        by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
        · simp only [wt, hfg, ↓reduceIte]
          refine ENNReal.ofReal_le_ofReal (max_le (by
            have := P.hδ_V_pos; have := P.hδ_err_pos; have := P.hδ_mono_pos; linarith) ?_)
          have hst_eq :=
            P.stepChildren_of_flatGood hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp_sp.2.1 hfg
          rw [hst_eq] at hc_ch
          set T := P.buildFlatTree hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp_sp.2.1 hfg
          have hst : T.IsStop c.1 c.2 := hc_ch
          set kp := c.1 - 1
          set a := H.ancUp kp c.1 c.2
          have ha_mem : T.mem kp a := hst.2.2.2
          have hkp_eq : kp + 1 = c.1 := Nat.sub_add_cancel (by omega)
          have hza : z ∈ H.cube kp a := H.cube_subset_ancUp (Nat.sub_le c.1 1) hst.2.1 hzc
          have hqg := ha_mem.2.2.2 kp ha_mem.1 le_rfl
          rw [H.ancUp_self] at hqg
          have haE : a ∈ E := hKE (H.subset kp ha_mem.2.1)
          have hza_cb : z ∈ E ∩ Metric.closedBall a (2 * tenScale kp) :=
            ⟨hzE, Metric.mem_closedBall.mpr
              (le_of_lt (Metric.mem_ball.mp (H.cube_subset_ball kp a hza)))⟩
          have hmono := P.scaleJumpAmp_mono_step hn hC_Riesz hE hdiam hRiesz
            (hp1.trans ha_mem.1) haE hqg.2.2.2.1 hza_cb (Finset.mem_Icc.mpr ⟨le_rfl, by
              have := P.hK_esc_ge; have := P.hm₀_ge; omega⟩)
          rw [hkp_eq] at hmono
          have hdz_a : dist z a ≤ 14 * tenScale kp := by
            have := Metric.mem_closedBall.mp (H.cube_subset_closedBall kp a hza)
            linarith [tenScale_pos kp]
          have hdz_p : dist z p.2 ≤ 14 * tenScale p.1 := by
            have := Metric.mem_closedBall.mp (H.cube_subset_closedBall p.1 p.2 hzp)
            linarith [tenScale_pos p.1]
          have hnd := P.flatTree_node_amp_close hn hC_Riesz H hKE hE hdiam hRiesz
            hp1 hp_sp.2.1 hfg ha_mem hzE hdz_a
          have hrt := P.flatTree_root_amp_close hn hC_Riesz hE hdiam hRiesz
            hp1 (hKE (H.subset p.1 hp_sp.2.1)) hfg hzE hdz_p
          linarith [hnd.2, hrt.1]
        · by_cases hnf : P.IsNonFlat E R₀ p.1 p.2
          · simp only [wt, hfg, hnf, ↓reduceIte]
            refine ENNReal.ofReal_le_ofReal (max_le P.hδ_mono_pos.le ?_)
            have hnf_eq :=
              P.stepChildren_of_nonFlat hn hC_Riesz H hKE hE hdiam hRiesz hp1 hp_sp.2.1 hnf
            rw [hnf_eq] at hc_ch
            have hesc := (escapeFinset_spec H _ (P.KEsc + 1) p.1 p.2 hp_sp.2.1).1 c
              (Finset.mem_coe.mp hc_ch)
            have hm_icc : c.1 - p.1 ∈ Finset.Icc 1 P.m₀ := Finset.mem_Icc.mpr
              ⟨by omega, by have := P.hm₀_ge; omega⟩
            have hnb := (P.not_isBad_iff E R₀ p.1 p.2).mp hnf.1
            have hzp_cb : z ∈ E ∩ Metric.closedBall p.2 (2 * tenScale p.1) :=
              ⟨hzE, Metric.mem_closedBall.mpr
                (le_of_lt (Metric.mem_ball.mp (H.cube_subset_ball p.1 p.2 hzp)))⟩
            have hmono := P.scaleJumpAmp_mono_step hn hC_Riesz hE hdiam hRiesz hp1
              (hKE (H.subset p.1 hp_sp.2.1)) hnb.2 hzp_cb hm_icc
            rw [Nat.add_sub_cancel' hcs.1.le] at hmono
            linarith
          · simp only [wt, hfg, hnf, ↓reduceIte]
            refine ENNReal.ofReal_le_ofReal (max_le hU₀ ?_)
            linarith [scaleJumpAmp_nonneg (ρ₁ := P.ρ₁) E hU₀ p.1 z,
              scaleJumpAmp_le_top (ρ₁ := P.ρ₁) E hU₀ c.1 z]
      refine hterm.trans ?_
      have hle := Finset.single_le_sum (f := fun q : ℕ × EuclideanSpace ℝ (Fin (n + 1)) ↦
        (H.cube q.1 q.2).indicator (fun _ ↦ wt q) z) (fun _ _ ↦ zero_le) hp_act
      simpa only [Set.indicator_of_mem hzp] using hle
    · have hΨeq : Ψ (j + 1) z = Ψ j z :=
        P.coronaPot_succ_eq_of_notMem hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j hzU
      rw [hΨeq, sub_self, max_self, ENNReal.ofReal_zero]
      exact zero_le
  have hstep_int : ∀ j ∈ Finset.range Hlim,
      ∫⁻ z in E ∩ Metric.closedBall 0 3, ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z)) ∂μH[n] ≤
        ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
          wt p * μH[n] (H.cube p.1 p.2) := by
    intro j hj
    have hB₃ : MeasurableSet (E ∩ Metric.closedBall 0 3) :=
      hE.isClosed.measurableSet.inter Metric.isClosed_closedBall.measurableSet
    calc ∫⁻ z in E ∩ Metric.closedBall 0 3,
          ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z)) ∂μH[n]
        ≤ ∫⁻ z in E ∩ Metric.closedBall 0 3,
            ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
              (H.cube p.1 p.2).indicator (fun _ ↦ wt p) z ∂μH[n] :=
          setLIntegral_mono' hB₃ (hpt j hj)
      _ = ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
            ∫⁻ z in E ∩ Metric.closedBall 0 3,
              (H.cube p.1 p.2).indicator (fun _ ↦ wt p) z ∂μH[n] :=
          lintegral_finsetSum _ fun p _ ↦
            measurable_const.indicator (H.measurableSet_cube p.1 p.2)
      _ = ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
            wt p * μH[n] (H.cube p.1 p.2) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [lintegral_indicator_const (H.measurableSet_cube p.1 p.2),
            Measure.restrict_apply (H.measurableSet_cube p.1 p.2)]
          have hp_sub := ((hsp j).1 p ((P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀
            Hlim j p).mp hp).2).2.2.2.2
          rw [inter_eq_left.mpr hp_sub]
  -- Collapse the sum over layers `j < Hlim` to `finCubesBelow Hlim`
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range Hlim) : Set ℕ)
      (P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim) := by
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    exact Set.disjoint_left.mp (P.coronaLayer_disjoint hn hC_Riesz H hK hE hdiam hRiesz hR₀ hne)
      ((P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j₁ p).mp h1).2
      ((P.mem_activeFin_iff hn hC_Riesz H hK hE hdiam hRiesz hR₀ Hlim j₂ p).mp h2).2
  have hbi_sub : (Finset.range Hlim).biUnion
      (P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim) ⊆
      P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim := by
    intro p hp
    obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpj).1
  have hpart : P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim ⊆
      P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim ∪
      (P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim ∪
       P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim) := by
    intro p hp
    by_cases hfg : P.IsFlatGood E R₀ p.1 p.2
    · exact Finset.mem_union_left _
        ((P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim p).mpr ⟨hp, hfg⟩)
    · by_cases hbd : P.IsBad E R₀ p.1 p.2
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          ((P.mem_finBad_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim p).mpr ⟨hp, hbd⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim p).mpr ⟨hp, hbd, hfg⟩))
  calc ∑ j ∈ Finset.range Hlim,
        ∫⁻ z in E ∩ Metric.closedBall 0 3, ENNReal.ofReal (max 0 (Ψ (j + 1) z - Ψ j z)) ∂μH[n]
      ≤ ∑ j ∈ Finset.range Hlim,
          ∑ p ∈ P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim j,
            wt p * μH[n] (H.cube p.1 p.2) := Finset.sum_le_sum hstep_int
    _ = ∑ p ∈ (Finset.range Hlim).biUnion
          (P.activeFin hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim),
            wt p * μH[n] (H.cube p.1 p.2) := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ p ∈ P.finCubesBelow hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim,
          wt p * μH[n] (H.cube p.1 p.2) := Finset.sum_le_sum_of_subset hbi_sub
    _ ≤ ∑ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim ∪
          (P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim ∪
           P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim),
          wt p * μH[n] (H.cube p.1 p.2) := Finset.sum_le_sum_of_subset hpart
    _ ≤ (∑ p ∈ P.finFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim, wt p * μH[n] (H.cube p.1 p.2)) +
        ((∑ p ∈ P.finNonFlat hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim,
            wt p * μH[n] (H.cube p.1 p.2)) +
         (∑ p ∈ P.finBad hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim,
            wt p * μH[n] (H.cube p.1 p.2))) :=
        (ennreal_sum_union_le' _ _ _).trans (add_le_add_right (ennreal_sum_union_le' _ _ _) _)
    _ = _ := by
        rw [← add_assoc]
        congr 1
        · congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hfg := ((P.mem_finFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim p).mp hp).2
            simp only [wt, hfg, ↓reduceIte]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hnf := ((P.mem_finNonFlat_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim p).mp hp).2
            simp only [wt, hnf.2, hnf, ↓reduceIte]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hbd := ((P.mem_finBad_iff hn hC_Riesz H hKE hE hdiam hRiesz R₀ Hlim p).mp hp).2
          have hfg : ¬ P.IsFlatGood E R₀ p.1 p.2 := fun h ↦ h.1 hbd
          have hnf : ¬ P.IsNonFlat E R₀ p.1 p.2 := fun h ↦ h.1 hbd
          simp only [wt, hfg, hnf, ↓reduceIte]


end ScaleJumpAndPot

end
end MeasureTheory
