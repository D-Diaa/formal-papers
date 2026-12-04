module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.HormanderRegularizer

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding

/-!
# Regularized Sobolev Bootstrap and `C^∞` Extraction for Hörmander Operators

This file implements the regularized Sobolev bootstrap that promotes Kohn's subelliptic estimate
(`HormanderSubelliptic.subelliptic_estimate_H2`) into local `C^∞` regularity for tempered
distributions `w ∈ 𝓢'(ℝⁿ, ℂ)` satisfying `P w ∈ C^∞` near `x₀`.

## Main declarations

* `Hormander.bootstrap_step_vf`: gains `H^s` regularity of localized first derivatives `X_j w`
  from `H^s` regularity of `w` via `basic_energy_H2` and `inner_vfOpCLM_H2`.
* `Hormander.bootstrap_step`: advances local Sobolev regularity from `H^s` to `H^{s + ε}` with
  `ε = (1 / 2) ^ (2 * r + 1)` using `subelliptic_estimate_H2`.
* `Hormander.bootstrap_smooth_rep`: iterates the bootstrap to all Sobolev orders and extracts a
  global `C^∞` function representing `ψ_∞ w` via Sobolev embedding.
-/

public section
noncomputable section

open scoped SchwartzMap TemperedDistribution FourierTransform ContDiff LineDeriv
open scoped Topology BesselPotentialSpace
open MeasureTheory Set Filter TopologicalSpace TemperedDistribution

namespace Hormander

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-! ### Section 1: Tempered-Distribution Commutator Expansions -/

private lemma sumOfSquaresTD_comm_expand_left (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c : 𝓢(Rn n, ℂ))
    (B : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ)) (u : 𝓢'(Rn n, ℂ)) :
    sumOfSquaresTD X₀ X c (B u) =
      B (sumOfSquaresTD X₀ X c u) +
        (X₀.vfOpTD (B u) - B (X₀.vfOpTD u)) +
        (∑ j : κ,
          ((2 : ℂ) • (X j).vfOpTD ((X j).vfOpTD (B u) - B ((X j).vfOpTD u)) -
            ((X j).vfOpTD ((X j).vfOpTD (B u) - B ((X j).vfOpTD u)) -
              ((X j).vfOpTD (B ((X j).vfOpTD u)) -
                B ((X j).vfOpTD ((X j).vfOpTD u)))))) +
        (TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) (B u) -
          B (TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) u)) := by
  have h2 : ∀ x : 𝓢'(Rn n, ℂ), (2 : ℂ) • x = x + x := fun x ↦ by
    ext φ; simp [two_mul]
  have hsq (j : κ) :
      (2 : ℂ) • (X j).vfOpTD ((X j).vfOpTD (B u) - B ((X j).vfOpTD u)) -
        ((X j).vfOpTD ((X j).vfOpTD (B u) - B ((X j).vfOpTD u)) -
          ((X j).vfOpTD (B ((X j).vfOpTD u)) - B ((X j).vfOpTD ((X j).vfOpTD u)))) =
      (X j).vfOpTD ((X j).vfOpTD (B u)) - B ((X j).vfOpTD ((X j).vfOpTD u)) := by
    rw [h2]; simp only [map_sub]; abel
  simp_rw [hsq, sumOfSquaresTD_apply, map_add, map_sum, Finset.sum_sub_distrib]
  abel

private lemma toDistr_finset_sum {ι : Type*} {s : ℝ} (t : Finset ι)
    (f : ι → H^{s}(Rn n, ℂ)) :
    (∑ i ∈ t, f i).toDistr = ∑ i ∈ t, (f i).toDistr := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, BesselPotentialSpace.toDistr_add, ih]

private lemma sumOfSquaresTD_comm_expand_right (X₀ : SmoothCompactVF n)
    (X : κ → SmoothCompactVF n) (c : 𝓢(Rn n, ℂ))
    (B : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ)) (u : 𝓢'(Rn n, ℂ)) :
    sumOfSquaresTD X₀ X c (B u) =
      B (sumOfSquaresTD X₀ X c u) +
        (X₀.vfOpTD (B u) - B (X₀.vfOpTD u)) +
        (∑ j : κ,
          ((2 : ℂ) • ((X j).vfOpTD (B ((X j).vfOpTD u)) -
              B ((X j).vfOpTD ((X j).vfOpTD u))) +
            ((X j).vfOpTD ((X j).vfOpTD (B u) - B ((X j).vfOpTD u)) -
              ((X j).vfOpTD (B ((X j).vfOpTD u)) -
                B ((X j).vfOpTD ((X j).vfOpTD u)))))) +
        (TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) (B u) -
          B (TemperedDistribution.smulLeftCLM ℂ (c : Rn n → ℂ) u)) := by
  have h2 : ∀ x : 𝓢'(Rn n, ℂ), (2 : ℂ) • x = x + x := fun x ↦ by
    ext φ; simp [two_mul]
  have hsq (j : κ) :
      (2 : ℂ) • ((X j).vfOpTD (B ((X j).vfOpTD u)) - B ((X j).vfOpTD ((X j).vfOpTD u))) +
        ((X j).vfOpTD ((X j).vfOpTD (B u) - B ((X j).vfOpTD u)) -
          ((X j).vfOpTD (B ((X j).vfOpTD u)) - B ((X j).vfOpTD ((X j).vfOpTD u)))) =
      (X j).vfOpTD ((X j).vfOpTD (B u)) - B ((X j).vfOpTD ((X j).vfOpTD u)) := by
    rw [h2]; simp only [map_sub]; abel
  simp_rw [hsq, sumOfSquaresTD_apply, map_add, map_sum, Finset.sum_sub_distrib]
  abel

/-! ### Section 2: Bootstrap Substep A (First-Derivative Gain) -/

/-- **Bootstrap Substep A (first-derivative regularity gain)**: if `w ∈ H^{s₀}`, `P w` is smooth
near `x₀` (`M_{φ₁} (P w) = g_P`), and `M_{ψ_outer} w ∈ H^s` on `ball x₀ r_out`, then
`M_{ψ_in} (X_j w) ∈ H^s` for every `j` and every cutoff `ψ_in` supported inside `ball x₀ r_in`
(`r_in < r_out`). -/
theorem bootstrap_step_vf (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) {x₀ : Rn n} {R₁ r_in r_out s₀ s : ℝ}
    (_hr_in : 0 < r_in) (hr_io : r_in < r_out) (hr_oR : r_out < R₁)
    {w : 𝓢'(Rn n, ℂ)} (hw₀ : MemSobolev s₀ 2 w)
    {φ₀' φ₀'' φ₁ g_P ψ_outer ψ_in : 𝓢(Rn n, ℂ)}
    (hφ₀_sub : tsupport (φ₀' : Rn n → ℂ) ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}))
    (hφ₀_ball : Metric.closedBall x₀ R₁ ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}))
    (hw_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) w = w)
    (hφ₁_one : Metric.ball x₀ R₁ ⊆ (φ₁ : Rn n → ℂ) ⁻¹' {1})
    (hPw_sm : TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
      (sumOfSquaresTD X₀ X c w) = (g_P : 𝓢'(Rn n, ℂ)))
    (hψo_one : Metric.closedBall x₀ r_out ⊆ interior ((ψ_outer : Rn n → ℂ) ⁻¹' {1}))
    (hw_loc : MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (ψ_outer : Rn n → ℂ) w))
    (hψi_cpt : HasCompactSupport (ψ_in : Rn n → ℂ))
    (hψi_supp : tsupport (ψ_in : Rn n → ℂ) ⊆ Metric.ball x₀ r_in) :
    ∀ j : κ, MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (ψ_in : Rn n → ℂ)
      ((X j).vfOpTD w)) := by
  let r₁ : ℝ := (3 * r_in + r_out) / 4
  let r₂ : ℝ := (r_in + r_out) / 2
  let r₃ : ℝ := (r_in + 3 * r_out) / 4
  obtain ⟨ψ₂, hψ₂_cpt, hψ₂_one, hψ₂_supp⟩ := exists_schwartz_cutoff_ball x₀
    (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)
  obtain ⟨ψ_mid, _, hψm_one, hψm_supp⟩ := exists_schwartz_cutoff_ball x₀
    (show r₂ < r₃ by dsimp only [r₂, r₃]; linarith)
  have hφ₀''_w : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) w = w :=
    smulLeftCLM_eq_self_of_mul_eq
      (mul_eq_right_of_tsupport_subset_one (hφ₀_sub.trans interior_subset)) hw_supp
  have hφ₀''_Pw :
      TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) (sumOfSquaresTD X₀ X c w) =
        sumOfSquaresTD X₀ X c w :=
    smulLeftCLM_sumOfSquaresTD_eq_self_of_interior X₀ X c hφ₀_sub hw_supp
  have hφ₀''_Xj (j : κ) :
      TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) ((X j).vfOpTD w) =
        (X j).vfOpTD w :=
    smulLeftCLM_vfOpTD_eq_self_of_interior hφ₀_sub hw_supp (X j)
  have hdisj_ψ₂_o : Disjoint (tsupport (ψ₂ : Rn n → ℂ))
      (tsupport ((φ₀'' - ψ_outer : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr_oR.le)).trans
        (hφ₀_ball.trans interior_subset))
      (Metric.ball_subset_closedBall.trans (hψo_one.trans interior_subset))
      (hψ₂_supp.trans (Metric.ball_subset_ball (by dsimp only [r₂]; linarith)))
  have hdisj_ψ₂_φ₁ : Disjoint (tsupport (ψ₂ : Rn n → ℂ))
      (tsupport ((φ₀'' - φ₁ : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hφ₀_ball.trans interior_subset))
      hφ₁_one
      (hψ₂_supp.trans (Metric.ball_subset_ball (by dsimp only [r₂]; linarith)))
  have hdisj_ψi_m : Disjoint (tsupport (ψ_in : Rn n → ℂ))
      (tsupport ((φ₀'' - ψ_mid : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by dsimp only [r₂]; linarith))).trans
        (hφ₀_ball.trans interior_subset))
      (Metric.ball_subset_closedBall.trans (hψm_one.trans interior_subset))
      (hψi_supp.trans (Metric.ball_subset_ball (by dsimp only [r₂]; linarith)))
  have hmid_Xj (j : κ) :
      MemSobolev (s - 1) 2
        (TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ) ((X j).vfOpTD w)) := by
    have hmw : TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ) w =
        TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ)
          (TemperedDistribution.smulLeftCLM ℂ (ψ_outer : Rn n → ℂ) w) := by
      rw [smulLeftCLM_comp_eq]
      refine smulLeftCLM_congr_fun (fun x ↦ ?_) w
      rw [schwartzMul_apply, mul_comm]
      exact (mul_eq_right_of_tsupport_subset_one
        ((hψm_supp.trans (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by dsimp only [r₃]; linarith)))).trans
          (hψo_one.trans interior_subset)) x).symm
    have hXmw :
        TemperedDistribution.smulLeftCLM ℂ ((X j).vfOpSchwartz ψ_mid : Rn n → ℂ) w =
          TemperedDistribution.smulLeftCLM ℂ ((X j).vfOpSchwartz ψ_mid : Rn n → ℂ)
            (TemperedDistribution.smulLeftCLM ℂ (ψ_outer : Rn n → ℂ) w) := by
      rw [smulLeftCLM_comp_eq]
      refine smulLeftCLM_congr_fun (fun x ↦ ?_) w
      rw [schwartzMul_apply, mul_comm]
      exact (mul_eq_right_of_tsupport_subset_one
        (((tsupport_vfOpSchwartz_subset (X j) ψ_mid).trans hψm_supp).trans
          ((Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by dsimp only [r₃]; linarith))).trans
            (hψo_one.trans interior_subset))) x).symm
    have h1 : MemSobolev (s - 1) 2 ((X j).vfOpTD
        (TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ) w)) := by
      rw [hmw]; exact memSobolev_vfOpTD (memSobolev_smulLeftCLM ψ_mid hw_loc) (X j)
    have h2 : MemSobolev (s - 1) 2
        (TemperedDistribution.smulLeftCLM ℂ ((X j).vfOpSchwartz ψ_mid : Rn n → ℂ) w) := by
      rw [hXmw]
      exact (memSobolev_smulLeftCLM ((X j).vfOpSchwartz ψ_mid) hw_loc).mono (by linarith)
    have heq : TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ) ((X j).vfOpTD w) =
        (X j).vfOpTD (TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ) w) -
          TemperedDistribution.smulLeftCLM ℂ ((X j).vfOpSchwartz ψ_mid : Rn n → ℂ) w := by
      rw [(X j).vfOpTD_smulLeftCLM ψ_mid w]; abel
    rw [heq]
    exact h1.sub h2
  obtain ⟨M, hM⟩ := exists_nat_ge (s - s₀ + 4)
  have hPw₀ : MemSobolev (s₀ - 2) 2 (sumOfSquaresTD X₀ X c w) :=
    memSobolev_sumOfSquaresTD X₀ X c hw₀
  have hPw_loc : MemSobolev s 2
      (TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
        (sumOfSquaresTD X₀ X c w)) := by
    rw [hPw_sm]
    have h := (SchwartzMap.toBesselPotentialSpaceCLM s 2 g_P).memSobolev_toDistr
    rwa [SchwartzMap.toDistr_toBesselPotentialSpaceCLM] at h
  obtain ⟨C₀, hC₀0, hC₀⟩ := basic_energy_H2 X₀ X c
  obtain ⟨Kv, hKv0, hKv⟩ := exists_uniform_cutoff_besselReg_bound s s₀ M hw₀ hψ₂_cpt
    hφ₀''_w hw_loc hdisj_ψ₂_o
  obtain ⟨KP, hKP0, hKP⟩ := exists_uniform_cutoff_besselReg_bound s (s₀ - 2) M hPw₀
    hψ₂_cpt hφ₀''_Pw hPw_loc hdisj_ψ₂_φ₁
  obtain ⟨KX0, hKX00, hKX0⟩ := exists_uniform_vfCutoffComm_bound X₀ s s₀ M hw₀ hψ₂_cpt
    hφ₀''_w hw_loc hdisj_ψ₂_o
  obtain ⟨Kc, hKc0, hKc⟩ := exists_uniform_smulCutoffComm_bound c s s₀ M hw₀ hψ₂_cpt
    hφ₀''_w hw_loc hdisj_ψ₂_o
  have hKXj_each : ∀ j : κ, ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr = (X j).vfOpTD (TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) w)) -
          TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
              ((X j).vfOpTD w)) :=
    fun j ↦ exists_uniform_vfCutoffComm_bound (X j) s s₀ M hw₀ hψ₂_cpt hφ₀''_w
      hw_loc hdisj_ψ₂_o
  have hK2Xj_each : ∀ j : κ, ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr =
          let A : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
            (TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)).comp
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ))
          (X j).vfOpTD ((X j).vfOpTD (A w) - A ((X j).vfOpTD w)) -
            ((X j).vfOpTD (A ((X j).vfOpTD w)) - A ((X j).vfOpTD ((X j).vfOpTD w))) :=
    fun j ↦ exists_uniform_vfCutoffDoubleComm_bound (X j) s s₀ M hw₀ hψ₂_cpt hφ₀''_w
      hw_loc hdisj_ψ₂_o
  choose KXj hKXj0 hKXj using hKXj_each
  choose K2Xj hK2Xj0 hK2Xj using hK2Xj_each
  let θ : ℝ := 1 / (2 * max C₀ 1)
  have hθpos : 0 < θ := by positivity
  have hC0θ : C₀ * θ ≤ 1 / 2 := by
    dsimp only [θ]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    nlinarith only [le_max_left C₀ 1, le_max_right C₀ 1]
  let Dj : κ → ℝ :=
    fun j ↦ ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 (X j).div‖
  let K_en : ℝ := (KP + KX0 + Kc) * Kv + Kv ^ 2 +
    ∑ j : κ, (KXj j ^ 2 / θ + 2 * KXj j * Dj j * Kv + K2Xj j * Kv)
  have hKen0 : 0 ≤ K_en := add_nonneg (add_nonneg
    (mul_nonneg (add_nonneg (add_nonneg hKP0 hKX00) hKc0) hKv0) (sq_nonneg _))
    (Finset.sum_nonneg fun j _ ↦ add_nonneg (add_nonneg
      (div_nonneg (sq_nonneg _) hθpos.le)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (hKXj0 j)) (norm_nonneg _)) hKv0))
      (mul_nonneg (hK2Xj0 j) hKv0))
  let K₁ : ℝ := Real.sqrt (2 * C₀ * K_en)
  have hK₁0 : 0 ≤ K₁ := Real.sqrt_nonneg _
  have hunif_Xjv : ∀ τ ∈ Ioc (0 : ℝ) 1, ∀ j : κ,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K₁ + KXj j ∧
        z.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
          (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
            ((X j).vfOpTD w)) := by
    intro τ hτ
    obtain ⟨w3, hw3⟩ := besselReg_fixed_mem s s₀ 3 M (by linarith) hτ hw₀
    let v3 : H^{3}(Rn n, ℂ) := BesselPotentialSpace.smulLeftCLM 3 ψ₂ w3
    let v : H^{2}(Rn n, ℂ) := BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 3) v3
    have hv_distr : v.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
        (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) w) := by
      simp only [v, v3, BesselPotentialSpace.toDistr_inclusion,
        BesselPotentialSpace.toDistr_smulLeftCLM, hw3]
    let inc0 : H^{2}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2)
    let inc1 : H^{2 - 1}(Rn n, ℂ) →L[ℂ] H^{0}(Rn n, ℂ) :=
      BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2 - 1)
    obtain ⟨zv, hzv_le, hzv_d⟩ := hKv τ hτ
    have hinc0_eq : inc0 v = zv :=
      BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_inclusion, hv_distr, hzv_d])
    have hv0_le : ‖inc0 v‖ ≤ Kv := hinc0_eq ▸ hzv_le
    obtain ⟨zP, hzP_le, hzP_d⟩ := hKP τ hτ
    obtain ⟨zX0, hzX0_le, hzX0_d⟩ := hKX0 τ hτ
    obtain ⟨zc, hzc_le, hzc_d⟩ := hKc τ hτ
    have he_each : ∀ j : κ, ∃ e : H^{2}(Rn n, ℂ),
        e.toDistr = (X j).vfOpTD v.toDistr -
          TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
              ((X j).vfOpTD w)) := fun j ↦ by
      obtain ⟨uX2, huX2⟩ := besselReg_fixed_mem s (s₀ - 1) 2 M (by linarith) hτ
        (memSobolev_vfOpTD hw₀ (X j))
      let e1 : H^{2}(Rn n, ℂ) :=
        BesselPotentialSpace.inclusion (by norm_num : (2 : ℝ) ≤ 3 - 1) ((X j).vfOpCLM 3 v3)
      let e2 : H^{2}(Rn n, ℂ) := BesselPotentialSpace.smulLeftCLM 2 ψ₂ uX2
      refine ⟨e1 - e2, ?_⟩
      simp only [e1, e2, v, v3, BesselPotentialSpace.toDistr_sub,
        BesselPotentialSpace.toDistr_inclusion, SmoothCompactVF.toDistr_vfOpCLM,
        BesselPotentialSpace.toDistr_smulLeftCLM, hw3, huX2]
    choose e he_d using he_each
    have he0_le (j : κ) : ‖inc0 (e j)‖ ≤ KXj j := by
      obtain ⟨z, hz_le, hz_d⟩ := hKXj j τ hτ
      have heq : inc0 (e j) = z := BesselPotentialSpace.ext (by
        rw [BesselPotentialSpace.toDistr_inclusion, he_d j, hv_distr, hz_d])
      exact heq ▸ hz_le
    have hz2_each : ∀ j : κ, ∃ z2 : H^{0}(Rn n, ℂ), ‖z2‖ ≤ K2Xj j ∧
        z2.toDistr = (X j).vfOpTD (e j).toDistr -
          ((X j).vfOpTD (TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
                ((X j).vfOpTD w))) -
            TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
                ((X j).vfOpTD ((X j).vfOpTD w)))) := fun j ↦ by
      obtain ⟨z2, hz2_le, hz2_d⟩ := hK2Xj j τ hτ
      refine ⟨z2, hz2_le, ?_⟩
      dsimp only at hz2_d
      rw [hz2_d, he_d j, hv_distr]
      rfl
    choose z2 hz2_le hz2_d using hz2_each
    have hPv_eq : sumOfSquaresH2 X₀ X c v =
        zP + zX0 + (∑ j : κ, ((2 : ℂ) • inc1 ((X j).vfOpCLM 2 (e j)) - z2 j)) + zc := by
      refine BesselPotentialSpace.ext ?_
      simp only [toDistr_sumOfSquaresH2, BesselPotentialSpace.toDistr_add,
        toDistr_finset_sum, BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_smul,
        inc1, BesselPotentialSpace.toDistr_inclusion, SmoothCompactVF.toDistr_vfOpCLM,
        hzP_d, hzX0_d, hzc_d, hz2_d, he_d, hv_distr]
      let B : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
        (TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)).comp
          (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ))
      exact sumOfSquaresTD_comm_expand_left X₀ X c B w
    have hinner_bd : ‖inner ℂ (sumOfSquaresH2 X₀ X c v) (inc0 v)‖ + ‖inc0 v‖ ^ 2 ≤
        θ * (∑ j : κ, ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2) + K_en := by
      rw [hPv_eq, inner_add_left, inner_add_left, inner_add_left, sum_inner]
      let gTerm : κ → ℂ :=
        fun j ↦ inner ℂ ((2 : ℂ) • inc1 ((X j).vfOpCLM 2 (e j)) - z2 j) (inc0 v)
      have htri :
          ‖inner ℂ zP (inc0 v) + inner ℂ zX0 (inc0 v) + (∑ j : κ, gTerm j) +
              inner ℂ zc (inc0 v)‖ ≤
            ‖inner ℂ zP (inc0 v)‖ + ‖inner ℂ zX0 (inc0 v)‖ + (∑ j : κ, ‖gTerm j‖) +
              ‖inner ℂ zc (inc0 v)‖ := by
        have t1 := norm_add_le
          (inner ℂ zP (inc0 v) + inner ℂ zX0 (inc0 v) + ∑ j : κ, gTerm j)
          (inner ℂ zc (inc0 v))
        have t2 := norm_add_le
          (inner ℂ zP (inc0 v) + inner ℂ zX0 (inc0 v)) (∑ j : κ, gTerm j)
        have t3 := norm_add_le (inner ℂ zP (inc0 v)) (inner ℂ zX0 (inc0 v))
        have t4 := norm_sum_le Finset.univ gTerm
        linarith only [t1, t2, t3, t4]
      have hbP : ‖inner ℂ zP (inc0 v)‖ ≤ KP * Kv :=
        (norm_inner_le_norm _ _).trans (mul_le_mul hzP_le hv0_le (norm_nonneg _) hKP0)
      have hbX0 : ‖inner ℂ zX0 (inc0 v)‖ ≤ KX0 * Kv :=
        (norm_inner_le_norm _ _).trans (mul_le_mul hzX0_le hv0_le (norm_nonneg _) hKX00)
      have hbc : ‖inner ℂ zc (inc0 v)‖ ≤ Kc * Kv :=
        (norm_inner_le_norm _ _).trans (mul_le_mul hzc_le hv0_le (norm_nonneg _) hKc0)
      have hbj (j : κ) :
          ‖gTerm j‖ ≤
            θ * ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2 +
              (KXj j ^ 2 / θ + 2 * KXj j * Dj j * Kv + K2Xj j * Kv) := by
        dsimp only [gTerm]
        rw [inner_sub_left, inner_smul_left]
        have h_ibp :
            ‖(starRingEnd ℂ) (2 : ℂ) *
                inner ℂ (inc1 ((X j).vfOpCLM 2 (e j))) (inc0 v)‖ ≤
              θ * ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2 +
                (KXj j ^ 2 / θ + 2 * KXj j * Dj j * Kv) := by
          rw [norm_mul, RCLike.norm_conj, Complex.norm_ofNat, inner_vfOpCLM_H2 (X j) (e j) v]
          have hnorm_rhs :
              ‖-inc1 ((X j).vfOpCLM 2 v) -
                  BesselPotentialSpace.smulLeftCLM 0 (X j).div (inc0 v)‖ ≤
                ‖inc1 ((X j).vfOpCLM 2 v)‖ + Dj j * Kv := by
            calc _ ≤ ‖-inc1 ((X j).vfOpCLM 2 v)‖ +
                    ‖BesselPotentialSpace.smulLeftCLM 0 (X j).div (inc0 v)‖ := norm_sub_le _ _
              _ ≤ ‖inc1 ((X j).vfOpCLM 2 v)‖ + Dj j * Kv := by
                  rw [norm_neg]
                  exact add_le_add le_rfl
                    ((ContinuousLinearMap.le_opNorm _ _).trans
                      (mul_le_mul_of_nonneg_left hv0_le (norm_nonneg _)))
          have hcs : 2 * ‖inner ℂ (inc0 (e j)) (-inc1 ((X j).vfOpCLM 2 v) -
                BesselPotentialSpace.smulLeftCLM 0 (X j).div (inc0 v))‖ ≤
              2 * KXj j * (‖inc1 ((X j).vfOpCLM 2 v)‖ + Dj j * Kv) := by
            have h1 := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
              (mul_le_mul (he0_le j) hnorm_rhs (norm_nonneg _) (hKXj0 j))
            linarith only [h1]
          have hy := two_mul_le_young (a := KXj j) (b := ‖inc1 ((X j).vfOpCLM 2 v)‖) hθpos
          have hring : 2 * KXj j * (‖inc1 ((X j).vfOpCLM 2 v)‖ + Dj j * Kv) =
              2 * KXj j * ‖inc1 ((X j).vfOpCLM 2 v)‖ + 2 * KXj j * Dj j * Kv := by ring
          linarith only [hcs, hy, hring]
        have h_z2 : ‖inner ℂ (z2 j) (inc0 v)‖ ≤ K2Xj j * Kv :=
          (norm_inner_le_norm _ _).trans
            (mul_le_mul (hz2_le j) hv0_le (norm_nonneg _) (hK2Xj0 j))
        exact (norm_sub_le _ _).trans (by linarith only [h_ibp, h_z2])
      have hsum_j :
          ∑ j : κ, ‖gTerm j‖ ≤
            θ * (∑ j : κ, ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2) +
              ∑ j : κ, (KXj j ^ 2 / θ + 2 * KXj j * Dj j * Kv + K2Xj j * Kv) := by
        calc _ ≤ ∑ j : κ, (θ * ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2 +
                  (KXj j ^ 2 / θ + 2 * KXj j * Dj j * Kv + K2Xj j * Kv)) :=
                Finset.sum_le_sum fun j _ ↦ hbj j
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hv0_sq : ‖inc0 v‖ ^ 2 ≤ Kv ^ 2 := by
        nlinarith only [norm_nonneg (inc0 v), hv0_le, hKv0]
      dsimp only [K_en]
      have hring : KP * Kv + KX0 * Kv + Kc * Kv = (KP + KX0 + Kc) * Kv := by ring
      linarith only [htri, hbP, hbX0, hbc, hsum_j, hv0_sq, hring]
    have henergy := (hC₀ v).trans (mul_le_mul_of_nonneg_left hinner_bd hC₀0)
    have hsum_le : ∑ j : κ, ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2 ≤ 2 * C₀ * K_en := by
      have hS0 : 0 ≤ ∑ j : κ, ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      nlinarith only [henergy, hC0θ, hS0]
    intro j
    have hj_sq : ‖inc1 ((X j).vfOpCLM 2 v)‖ ^ 2 ≤ 2 * C₀ * K_en :=
      (Finset.single_le_sum (f := fun i : κ ↦ ‖inc1 ((X i).vfOpCLM 2 v)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans hsum_le
    have hj_le : ‖inc1 ((X j).vfOpCLM 2 v)‖ ≤ K₁ := Real.le_sqrt_of_sq_le hj_sq
    refine ⟨inc1 ((X j).vfOpCLM 2 v) - inc0 (e j), ?_, ?_⟩
    · exact (norm_sub_le _ _).trans (add_le_add hj_le (he0_le j))
    · simp only [BesselPotentialSpace.toDistr_sub, inc1, inc0,
        BesselPotentialSpace.toDistr_inclusion, SmoothCompactVF.toDistr_vfOpCLM, he_d j, hv_distr]
      abel
  intro j
  have hXjw₀ : MemSobolev (s₀ - 1) 2 ((X j).vfOpTD w) := memSobolev_vfOpTD hw₀ (X j)
  obtain ⟨Kcomm, hKcomm0, hKcomm⟩ := exists_uniform_besselReg_comm_bound s (s₀ - 1) 0 M
    hXjw₀ hψi_cpt (hφ₀''_Xj j) (by simpa only [add_zero] using hmid_Xj j) hdisj_ψi_m
  let Mψi : ℝ := ‖BesselPotentialSpace.smulLeftCLM (E := Rn n) (F := ℂ) 0 ψ_in‖
  let K_tot : ℝ := Mψi * (K₁ + KXj j) + Kcomm
  have hKtot0 : 0 ≤ K_tot :=
    add_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg hK₁0 (hKXj0 j))) hKcomm0
  have hmem_in : MemSobolev (s₀ - 1) 2
      (TemperedDistribution.smulLeftCLM ℂ (ψ_in : Rn n → ℂ) ((X j).vfOpTD w)) :=
    memSobolev_smulLeftCLM ψ_in hXjw₀
  have hM' : s - (s₀ - 1) ≤ (M : ℝ) := by linarith
  obtain ⟨hfinal, -⟩ :=
    memSobolev_of_uniform_besselReg_bound hKtot0 hM' hmem_in fun τ hτ ↦ by
      obtain ⟨zA, hzA_le, hzA_d⟩ := hunif_Xjv τ hτ j
      obtain ⟨zC, hzC_le, hzC_d⟩ := hKcomm τ hτ
      let z : H^{0}(Rn n, ℂ) := BesselPotentialSpace.smulLeftCLM 0 ψ_in zA + zC
      have hz_d : z.toDistr = TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
          (TemperedDistribution.smulLeftCLM ℂ (ψ_in : Rn n → ℂ) ((X j).vfOpTD w)) := by
        simp only [z, BesselPotentialSpace.toDistr_add, BesselPotentialSpace.toDistr_smulLeftCLM,
          hzA_d, hzC_d]
        have hψiψ₂ : TemperedDistribution.smulLeftCLM ℂ (ψ_in : Rn n → ℂ)
            (TemperedDistribution.smulLeftCLM ℂ (ψ₂ : Rn n → ℂ)
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
                ((X j).vfOpTD w))) =
            TemperedDistribution.smulLeftCLM ℂ (ψ_in : Rn n → ℂ)
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
                ((X j).vfOpTD w)) := by
          rw [smulLeftCLM_comp_eq]
          refine smulLeftCLM_congr_fun (fun x ↦ ?_) _
          rw [schwartzMul_apply, mul_comm]
          exact mul_eq_right_of_tsupport_subset_one
            ((hψi_supp.trans (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by dsimp only [r₁]; linarith)))).trans
              (hψ₂_one.trans interior_subset)) x
        rw [hψiψ₂]; abel
      have hz_le : ‖z‖ ≤ K_tot := by
        have h1 : ‖BesselPotentialSpace.smulLeftCLM 0 ψ_in zA‖ ≤ Mψi * (K₁ + KXj j) :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left hzA_le (norm_nonneg _))
        exact (norm_add_le _ _).trans (add_le_add h1 hzC_le)
      have hmem : MemSobolev 0 2 (TemperedDistribution.fourierMultiplierCLM ℂ
          (besselRegWeight s M τ)
          (TemperedDistribution.smulLeftCLM ℂ (ψ_in : Rn n → ℂ) ((X j).vfOpTD w))) :=
        hz_d ▸ z.memSobolev_toDistr
      refine ⟨hmem, ?_⟩
      have heq : hmem.toBesselPotentialSpace = z :=
        BesselPotentialSpace.ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hz_d])
      exact heq ▸ hz_le
  exact hfinal

/-! ### Section 3: Bootstrap Substep B (`s ↦ s + ε`) and `C^∞` Extraction -/

/-- **Bootstrap Substep B (Sobolev regularity gain `s ↦ s + ε`)**: under the local spanning
condition on `ball x₀ R₁`, promotes `M_{ψ_outer} w ∈ H^s` on `ball x₀ r_out` to
`M_{ψ_inner} w ∈ H^{s + ε}` (`ε = (1 / 2) ^ (2 * r + 1)`) for any `ψ_inner` supported in
`ball x₀ r_in` (`r_in < r_out`). -/
theorem bootstrap_step (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (r : ℕ) (W : Fin n → SmoothCompactVF n)
    (hW : ∀ m : Fin n, InVFBracketSet X₀ X r (W m))
    {x₀ : Rn n} {R₁ r_in r_out s₀ s : ℝ}
    (hr_in : 0 < r_in) (hr_io : r_in < r_out) (hr_oR : r_out < R₁)
    (hdet : ∀ x ∈ Metric.ball x₀ R₁,
      (Matrix.of fun m i : Fin n ↦ (W m).toFun x i).det ≠ 0)
    {w : 𝓢'(Rn n, ℂ)} (hw₀ : MemSobolev s₀ 2 w)
    {φ₀' φ₀'' φ₁ g_P ψ_outer ψ_inner : 𝓢(Rn n, ℂ)}
    (hφ₀_sub : tsupport (φ₀' : Rn n → ℂ) ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}))
    (hφ₀_ball : Metric.closedBall x₀ R₁ ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}))
    (hw_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) w = w)
    (hφ₁_one : Metric.ball x₀ R₁ ⊆ (φ₁ : Rn n → ℂ) ⁻¹' {1})
    (hPw_sm : TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
      (sumOfSquaresTD X₀ X c w) = (g_P : 𝓢'(Rn n, ℂ)))
    (hψo_one : Metric.closedBall x₀ r_out ⊆ interior ((ψ_outer : Rn n → ℂ) ⁻¹' {1}))
    (hw_loc : MemSobolev s 2 (TemperedDistribution.smulLeftCLM ℂ (ψ_outer : Rn n → ℂ) w))
    (hψi_cpt : HasCompactSupport (ψ_inner : Rn n → ℂ))
    (hψi_supp : tsupport (ψ_inner : Rn n → ℂ) ⊆ Metric.ball x₀ r_in) :
    MemSobolev (s + (1 / 2 : ℝ) ^ (2 * r + 1)) 2
      (TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ) w) := by
  let ε : ℝ := (1 / 2 : ℝ) ^ (2 * r + 1)
  have hε1 : ε ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hε2 : ε ≤ 2 := by linarith only [hε1]
  let r₁ : ℝ := (3 * r_in + r_out) / 4
  let r₂ : ℝ := (r_in + r_out) / 2
  let r₃ : ℝ := (r_in + 3 * r_out) / 4
  obtain ⟨ψ₃, hψ₃_cpt, hψ₃_one, hψ₃_supp⟩ := exists_schwartz_cutoff_ball x₀
    (show r₁ < r₂ by dsimp only [r₁, r₂]; linarith)
  obtain ⟨ψ_mid, hψm_cpt, hψm_one, hψm_supp⟩ := exists_schwartz_cutoff_ball x₀
    (show r₂ < r₃ by dsimp only [r₂, r₃]; linarith)
  have hmid_Xj_s : ∀ j : κ, MemSobolev s 2
      (TemperedDistribution.smulLeftCLM ℂ (ψ_mid : Rn n → ℂ) ((X j).vfOpTD w)) :=
    bootstrap_step_vf X₀ X c (by dsimp only [r₃]; linarith) (by dsimp only [r₃]; linarith)
      hr_oR hw₀ hφ₀_sub hφ₀_ball hw_supp hφ₁_one hPw_sm hψo_one hw_loc hψm_cpt hψm_supp
  obtain ⟨a, hspan⟩ := exists_spanning_coeffs W hdet ψ_inner hψi_cpt
    (hψi_supp.trans (Metric.ball_subset_ball (by linarith)))
  obtain ⟨Csub, hCsub0, hCsub⟩ := subelliptic_estimate_H2 X₀ X c r W hW ψ_inner a hspan
  have hφ₀''_w : TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) w = w :=
    smulLeftCLM_eq_self_of_mul_eq
      (mul_eq_right_of_tsupport_subset_one (hφ₀_sub.trans interior_subset)) hw_supp
  have hφ₀''_Pw :
      TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) (sumOfSquaresTD X₀ X c w) =
        sumOfSquaresTD X₀ X c w :=
    smulLeftCLM_sumOfSquaresTD_eq_self_of_interior X₀ X c hφ₀_sub hw_supp
  have hφ₀''_Xj (j : κ) :
      TemperedDistribution.smulLeftCLM ℂ (φ₀'' : Rn n → ℂ) ((X j).vfOpTD w) =
        (X j).vfOpTD w :=
    smulLeftCLM_vfOpTD_eq_self_of_interior hφ₀_sub hw_supp (X j)
  have hdisj_ψ₃_o : Disjoint (tsupport (ψ₃ : Rn n → ℂ))
      (tsupport ((φ₀'' - ψ_outer : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr_oR.le)).trans
        (hφ₀_ball.trans interior_subset))
      (Metric.ball_subset_closedBall.trans (hψo_one.trans interior_subset))
      (hψ₃_supp.trans (Metric.ball_subset_ball (by dsimp only [r₂]; linarith)))
  have hdisj_ψ₃_m : Disjoint (tsupport (ψ₃ : Rn n → ℂ))
      (tsupport ((φ₀'' - ψ_mid : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by dsimp only [r₂]; linarith))).trans
        (hφ₀_ball.trans interior_subset))
      (Metric.ball_subset_closedBall.trans (hψm_one.trans interior_subset))
      hψ₃_supp
  have hdisj_ψ₃_φ₁ : Disjoint (tsupport (ψ₃ : Rn n → ℂ))
      (tsupport ((φ₀'' - φ₁ : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hφ₀_ball.trans interior_subset))
      hφ₁_one
      (hψ₃_supp.trans (Metric.ball_subset_ball (by dsimp only [r₂]; linarith)))
  have hdisj_ψi_o : Disjoint (tsupport (ψ_inner : Rn n → ℂ))
      (tsupport ((φ₀'' - ψ_outer : 𝓢(Rn n, ℂ)) : Rn n → ℂ)) :=
    disjoint_tsupport_sub_of_open_one Metric.isOpen_ball
      ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr_oR.le)).trans
        (hφ₀_ball.trans interior_subset))
      (Metric.ball_subset_closedBall.trans (hψo_one.trans interior_subset))
      (hψi_supp.trans (Metric.ball_subset_ball hr_io.le))
  obtain ⟨M, hM⟩ := exists_nat_ge (s + ε - s₀ + 4)
  have hPw₀ : MemSobolev (s₀ - 2) 2 (sumOfSquaresTD X₀ X c w) :=
    memSobolev_sumOfSquaresTD X₀ X c hw₀
  have hPw_loc : MemSobolev s 2
      (TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
        (sumOfSquaresTD X₀ X c w)) := by
    rw [hPw_sm]
    have h := (SchwartzMap.toBesselPotentialSpaceCLM s 2 g_P).memSobolev_toDistr
    rwa [SchwartzMap.toDistr_toBesselPotentialSpaceCLM] at h
  obtain ⟨Kv, hKv0, hKv⟩ := exists_uniform_cutoff_besselReg_bound s s₀ M hw₀ hψ₃_cpt
    hφ₀''_w hw_loc hdisj_ψ₃_o
  obtain ⟨KP, hKP0, hKP⟩ := exists_uniform_cutoff_besselReg_bound s (s₀ - 2) M hPw₀
    hψ₃_cpt hφ₀''_Pw hPw_loc hdisj_ψ₃_φ₁
  obtain ⟨KX0, hKX00, hKX0⟩ := exists_uniform_vfCutoffComm_bound X₀ s s₀ M hw₀ hψ₃_cpt
    hφ₀''_w hw_loc hdisj_ψ₃_o
  obtain ⟨Kc, hKc0, hKc⟩ := exists_uniform_smulCutoffComm_bound c s s₀ M hw₀ hψ₃_cpt
    hφ₀''_w hw_loc hdisj_ψ₃_o
  have hKXj_each : ∀ j : κ, ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr = (X j).vfOpTD (TemperedDistribution.smulLeftCLM ℂ (ψ₃ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
              ((X j).vfOpTD w))) -
          TemperedDistribution.smulLeftCLM ℂ (ψ₃ : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
              ((X j).vfOpTD ((X j).vfOpTD w))) :=
    fun j ↦ exists_uniform_vfCutoffComm_bound (X j) s (s₀ - 1) M (memSobolev_vfOpTD hw₀ (X j))
      hψ₃_cpt (hφ₀''_Xj j) (hmid_Xj_s j) hdisj_ψ₃_m
  have hK2Xj_each : ∀ j : κ, ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∃ z : H^{0}(Rn n, ℂ), ‖z‖ ≤ K ∧
        z.toDistr =
          let A : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
            (TemperedDistribution.smulLeftCLM ℂ (ψ₃ : Rn n → ℂ)).comp
              (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ))
          (X j).vfOpTD ((X j).vfOpTD (A w) - A ((X j).vfOpTD w)) -
            ((X j).vfOpTD (A ((X j).vfOpTD w)) - A ((X j).vfOpTD ((X j).vfOpTD w))) :=
    fun j ↦ exists_uniform_vfCutoffDoubleComm_bound (X j) s s₀ M hw₀ hψ₃_cpt hφ₀''_w
      hw_loc hdisj_ψ₃_o
  choose KXj hKXj0 hKXj using hKXj_each
  choose K2Xj hK2Xj0 hK2Xj using hK2Xj_each
  obtain ⟨Kcomm, hKcomm0, hKcomm⟩ := exists_uniform_besselReg_comm_bound s s₀ 1 M hw₀
    hψi_cpt hφ₀''_w (by simpa only [add_sub_cancel_right] using hw_loc) hdisj_ψi_o
  let K_Pv : ℝ := KP + KX0 + (∑ j : κ, (2 * KXj j + K2Xj j)) + Kc
  have hKPv0 : 0 ≤ K_Pv := add_nonneg (add_nonneg (add_nonneg hKP0 hKX00)
    (Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_nonneg zero_le_two (hKXj0 j)) (hK2Xj0 j))) hKc0
  let K_tot : ℝ := Csub * (K_Pv + Kv) + Kcomm
  have hKtot0 : 0 ≤ K_tot := add_nonneg (mul_nonneg hCsub0 (add_nonneg hKPv0 hKv0)) hKcomm0
  have hmem_in : MemSobolev s₀ 2 (TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ) w) :=
    memSobolev_smulLeftCLM ψ_inner hw₀
  have hM' : s + ε - s₀ ≤ (M : ℝ) := by linarith
  obtain ⟨hfinal, -⟩ :=
    memSobolev_of_uniform_besselReg_bound hKtot0 hM' hmem_in fun τ hτ ↦ by
      obtain ⟨w2, hw2⟩ := besselReg_fixed_mem s s₀ 2 M (by
        have hε0 : 0 < ε := by dsimp only [ε]; positivity
        linarith) hτ hw₀
      let v : H^{2}(Rn n, ℂ) := BesselPotentialSpace.smulLeftCLM 2 ψ₃ w2
      have hv_d : v.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ₃ : Rn n → ℂ)
          (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) w) := by
        rw [BesselPotentialSpace.toDistr_smulLeftCLM, hw2]
      obtain ⟨zv, hzv_le, hzv_d⟩ := hKv τ hτ
      have hv0_le : ‖BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v‖ ≤ Kv := by
        have heq : BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 2) v = zv :=
          BesselPotentialSpace.ext (by rw [BesselPotentialSpace.toDistr_inclusion, hv_d, hzv_d])
        exact heq ▸ hzv_le
      obtain ⟨zP, hzP_le, hzP_d⟩ := hKP τ hτ
      obtain ⟨zX0, hzX0_le, hzX0_d⟩ := hKX0 τ hτ
      obtain ⟨zc, hzc_le, hzc_d⟩ := hKc τ hτ
      choose z1 hz1_le hz1_d using fun j ↦ hKXj j τ hτ
      choose z2 hz2_le hz2_d using fun j ↦ hK2Xj j τ hτ
      have hPv_eq : sumOfSquaresH2 X₀ X c v =
          zP + zX0 + (∑ j : κ, ((2 : ℂ) • z1 j + z2 j)) + zc := by
        refine BesselPotentialSpace.ext ?_
        simp only [toDistr_sumOfSquaresH2, BesselPotentialSpace.toDistr_add,
          toDistr_finset_sum, BesselPotentialSpace.toDistr_smul,
          hzP_d, hzX0_d, hzc_d, hz1_d, hz2_d, hv_d]
        let B : 𝓢'(Rn n, ℂ) →L[ℂ] 𝓢'(Rn n, ℂ) :=
          (TemperedDistribution.smulLeftCLM ℂ (ψ₃ : Rn n → ℂ)).comp
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ))
        exact sumOfSquaresTD_comm_expand_right X₀ X c B w
      have hPv_le : ‖sumOfSquaresH2 X₀ X c v‖ ≤ K_Pv := by
        rw [hPv_eq]
        have htri1 := norm_add_le (zP + zX0 + ∑ j : κ, ((2 : ℂ) • z1 j + z2 j)) zc
        have htri2 := norm_add_le (zP + zX0) (∑ j : κ, ((2 : ℂ) • z1 j + z2 j))
        have htri3 := norm_add_le zP zX0
        have htri4 : ‖∑ j : κ, ((2 : ℂ) • z1 j + z2 j)‖ ≤ ∑ j : κ, (2 * KXj j + K2Xj j) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          have h := norm_add_le ((2 : ℂ) • z1 j) (z2 j)
          rw [norm_smul, Complex.norm_ofNat] at h
          linarith only [h, hz1_le j, hz2_le j]
        dsimp only [K_Pv]
        linarith only [htri1, htri2, htri3, htri4, hzP_le, hzX0_le, hzc_le]
      let v_ε : H^{ε}(Rn n, ℂ) :=
        BesselPotentialSpace.smulLeftCLM ε ψ_inner (BesselPotentialSpace.inclusion hε2 v)
      have hvε_le : ‖v_ε‖ ≤ Csub * (K_Pv + Kv) :=
        (hCsub v).trans (mul_le_mul_of_nonneg_left (add_le_add hPv_le hv0_le) hCsub0)
      obtain ⟨zC1, hzC1_le, hzC1_d⟩ := hKcomm τ hτ
      let zCε : H^{ε}(Rn n, ℂ) := BesselPotentialSpace.inclusion hε1 zC1
      have hzCε_le : ‖zCε‖ ≤ Kcomm :=
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (BesselPotentialSpace.norm_inclusion_le hε1)
            (norm_nonneg _))).trans (by rw [one_mul]; exact hzC1_le)
      let z : H^{0}(Rn n, ℂ) := besselLiftToH0 v_ε + besselLiftToH0 zCε
      have hz_le : ‖z‖ ≤ K_tot := by
        calc ‖z‖ ≤ ‖besselLiftToH0 v_ε‖ + ‖besselLiftToH0 zCε‖ := norm_add_le _ _
          _ = ‖v_ε‖ + ‖zCε‖ := by rw [norm_besselLiftToH0, norm_besselLiftToH0]
          _ ≤ Csub * (K_Pv + Kv) + Kcomm := add_le_add hvε_le hzCε_le
      have hz_d : z.toDistr =
          TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight (s + ε) M τ)
            (TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ) w) := by
        rw [BesselPotentialSpace.toDistr_add, toDistr_besselLiftToH0, toDistr_besselLiftToH0,
          ← map_add]
        have hψiψ₃ : v_ε.toDistr = TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ)
            (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) w) := by
          simp only [v_ε, BesselPotentialSpace.toDistr_smulLeftCLM,
            BesselPotentialSpace.toDistr_inclusion, hv_d]
          rw [smulLeftCLM_comp_eq]
          refine smulLeftCLM_congr_fun (fun x ↦ ?_) _
          rw [schwartzMul_apply, mul_comm]
          exact mul_eq_right_of_tsupport_subset_one
            ((hψi_supp.trans (Metric.ball_subset_closedBall.trans
              (Metric.closedBall_subset_closedBall (by dsimp only [r₁]; linarith)))).trans
              (hψ₃_one.trans interior_subset)) x
        have hzCε_d : zCε.toDistr =
            TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ)
                (TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ) w) -
              TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ)
                (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight s M τ) w) := by
          rw [BesselPotentialSpace.toDistr_inclusion, hzC1_d]
        rw [hψiψ₃, hzCε_d, add_sub_cancel, besselPotential_besselReg, add_comm ε s]
      have hmem : MemSobolev 0 2
          (TemperedDistribution.fourierMultiplierCLM ℂ (besselRegWeight (s + ε) M τ)
            (TemperedDistribution.smulLeftCLM ℂ (ψ_inner : Rn n → ℂ) w)) :=
        hz_d ▸ z.memSobolev_toDistr
      refine ⟨hmem, ?_⟩
      have heq : hmem.toBesselPotentialSpace = z :=
        BesselPotentialSpace.ext (by rw [MemSobolev.toBesselPotentialSpace_toDistr, hz_d])
      exact heq ▸ hz_le
  exact hfinal

/-- **Full Sobolev bootstrap and `C^∞` extraction**: if `w ∈ H^{s₀}` has compact support
(`M_{φ₀'} w = w`), `P w` is smooth on `ball x₀ R₁`, and `n` depth-`r` brackets span `ℝⁿ` on
`ball x₀ R₁`, then there exist a cutoff `ψ_∞` equal to `1` near `x₀` and a global `C^∞` function
`g : ℝⁿ → ℂ` representing `M_{ψ_∞} w`. -/
theorem bootstrap_smooth_rep (X₀ : SmoothCompactVF n) (X : κ → SmoothCompactVF n)
    (c : 𝓢(Rn n, ℂ)) (r : ℕ) (W : Fin n → SmoothCompactVF n)
    (hW : ∀ m : Fin n, InVFBracketSet X₀ X r (W m))
    {x₀ : Rn n} {R₁ s₀ : ℝ} (hR₁ : 0 < R₁)
    (hdet : ∀ x ∈ Metric.ball x₀ R₁,
      (Matrix.of fun m i : Fin n ↦ (W m).toFun x i).det ≠ 0)
    {w : 𝓢'(Rn n, ℂ)} (hw₀ : MemSobolev s₀ 2 w)
    {φ₀' φ₁ g_P : 𝓢(Rn n, ℂ)}
    (hφ₀_cpt : HasCompactSupport (φ₀' : Rn n → ℂ))
    (hw_supp : TemperedDistribution.smulLeftCLM ℂ (φ₀' : Rn n → ℂ) w = w)
    (hφ₁_one : Metric.ball x₀ R₁ ⊆ (φ₁ : Rn n → ℂ) ⁻¹' {1})
    (hPw_sm : TemperedDistribution.smulLeftCLM ℂ (φ₁ : Rn n → ℂ)
      (sumOfSquaresTD X₀ X c w) = (g_P : 𝓢'(Rn n, ℂ))) :
    ∃ (ψ_inf : 𝓢(Rn n, ℂ)) (g : Rn n → ℂ),
      Metric.closedBall x₀ (R₁ / 4) ⊆ interior ((ψ_inf : Rn n → ℂ) ⁻¹' {1}) ∧
      tsupport (ψ_inf : Rn n → ℂ) ⊆ Metric.ball x₀ (R₁ / 2) ∧
      ContDiff ℝ ∞ g ∧
      ∀ φ : 𝓢(Rn n, ℂ),
        TemperedDistribution.smulLeftCLM ℂ (ψ_inf : Rn n → ℂ) w φ =
          ∫ y : Rn n, φ y * g y := by
  have hK_cpt : IsCompact (tsupport (φ₀' : Rn n → ℂ) ∪ Metric.closedBall x₀ R₁) :=
    hφ₀_cpt.union (isCompact_closedBall x₀ R₁)
  obtain ⟨φ₀''r, hφ₀''r_sm, -, hφ₀''r_one, hφ₀''r_cpt, -⟩ :=
    hK_cpt.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  let φ₀'' : 𝓢(Rn n, ℂ) :=
    (hφ₀''r_cpt.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ₀''r_sm)
  have hφ₀''_one : tsupport (φ₀' : Rn n → ℂ) ∪ Metric.closedBall x₀ R₁ ⊆
      interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}) :=
    hφ₀''r_one.trans (interior_mono fun x hx ↦ by
      change (φ₀''r x : ℂ) = 1; rw [hx, Complex.ofReal_one])
  have hφ₀_sub : tsupport (φ₀' : Rn n → ℂ) ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}) :=
    subset_union_left.trans hφ₀''_one
  have hφ₀_ball : Metric.closedBall x₀ R₁ ⊆ interior ((φ₀'' : Rn n → ℂ) ⁻¹' {1}) :=
    subset_union_right.trans hφ₀''_one
  let ε : ℝ := (1 / 2 : ℝ) ^ (2 * r + 1)
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  let R₀ : ℝ := R₁ / 2
  let ρ : ℕ → ℝ := fun k ↦ R₀ + (R₁ - R₀) / ((k : ℝ) + 2)
  have hρ_gt (k : ℕ) : R₀ < ρ k := by
    dsimp only [ρ, R₀]
    have h1 : (0 : ℝ) < (R₁ - R₁ / 2) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
    linarith
  have hρ_lt (k : ℕ) : ρ k < R₁ := by
    dsimp only [ρ, R₀]
    have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (R₁ - R₁ / 2) / ((k : ℝ) + 2) ≤ (R₁ - R₁ / 2) / 2 :=
      div_le_div_of_nonneg_left (by linarith) zero_lt_two h2
    linarith
  have hρ_anti (k : ℕ) : ρ (k + 1) < ρ k := by
    dsimp only [ρ, R₀]
    have hlt : (k : ℝ) + 2 < ((k + 1 : ℕ) : ℝ) + 2 := by push_cast; linarith
    have hdiv : (R₁ - R₁ / 2) / (((k + 1 : ℕ) : ℝ) + 2) < (R₁ - R₁ / 2) / ((k : ℝ) + 2) :=
      div_lt_div_of_pos_left (by linarith) (by positivity) hlt
    linarith
  have hstep : ∀ k : ℕ, ∃ ψ : 𝓢(Rn n, ℂ),
      HasCompactSupport (ψ : Rn n → ℂ) ∧
      Metric.closedBall x₀ (ρ k) ⊆ interior ((ψ : Rn n → ℂ) ⁻¹' {1}) ∧
      tsupport (ψ : Rn n → ℂ) ⊆ Metric.ball x₀ R₁ ∧
      MemSobolev (s₀ + (k : ℝ) * ε) 2 (TemperedDistribution.smulLeftCLM ℂ (ψ : Rn n → ℂ) w) := by
    intro k
    induction k with
    | zero =>
        obtain ⟨ψ, hψ_cpt, hψ_one, hψ_supp⟩ := exists_schwartz_cutoff_ball x₀ (hρ_lt 0)
        refine ⟨ψ, hψ_cpt, hψ_one, hψ_supp, ?_⟩
        simpa only [Nat.cast_zero, zero_mul, add_zero] using memSobolev_smulLeftCLM ψ hw₀
    | succ k ih =>
        obtain ⟨ψk, _, hψk_one, _, hψk_mem⟩ := ih
        let r_mid : ℝ := (ρ (k + 1) + ρ k) / 2
        have hlt1 : ρ (k + 1) < r_mid := by dsimp only [r_mid]; linarith [hρ_anti k]
        have hlt2 : r_mid < ρ k := by dsimp only [r_mid]; linarith [hρ_anti k]
        have hrmid0 : 0 < r_mid := by
          have h1 := hρ_gt (k + 1)
          dsimp only [R₀] at h1
          linarith
        obtain ⟨ψ', hψ'_cpt, hψ'_one, hψ'_supp⟩ := exists_schwartz_cutoff_ball x₀ hlt1
        have hmem' := bootstrap_step X₀ X c r W hW hrmid0 hlt2 (hρ_lt k)
          hdet hw₀ hφ₀_sub hφ₀_ball hw_supp hφ₁_one hPw_sm hψk_one hψk_mem hψ'_cpt hψ'_supp
        have hord : s₀ + ((k + 1 : ℕ) : ℝ) * ε = s₀ + (k : ℝ) * ε + ε := by push_cast; ring
        rw [← hord] at hmem'
        exact ⟨ψ', hψ'_cpt, hψ'_one,
          hψ'_supp.trans (Metric.ball_subset_ball (by linarith [hρ_lt k])), hmem'⟩
  obtain ⟨ψ_inf, _, hψinf_one, hψinf_supp⟩ :=
    exists_schwartz_cutoff_ball x₀ (show R₁ / 4 < R₁ / 2 by linarith)
  have hall (s : ℝ) : MemSobolev s 2
      (TemperedDistribution.smulLeftCLM ℂ (ψ_inf : Rn n → ℂ) w) := by
    obtain ⟨k, hk⟩ := exists_nat_ge ((s - s₀) / ε)
    have hs_le : s ≤ s₀ + (k : ℝ) * ε := by
      have h := (div_le_iff₀ hε0).1 hk
      linarith
    obtain ⟨ψk, _, hψk_one, _, hψk_mem⟩ := hstep k
    have heq : TemperedDistribution.smulLeftCLM ℂ (ψ_inf : Rn n → ℂ) w =
        TemperedDistribution.smulLeftCLM ℂ (ψ_inf : Rn n → ℂ)
          (TemperedDistribution.smulLeftCLM ℂ (ψk : Rn n → ℂ) w) := by
      rw [smulLeftCLM_comp_eq]
      refine smulLeftCLM_congr_fun (fun x ↦ ?_) w
      rw [schwartzMul_apply, mul_comm]
      exact (mul_eq_right_of_tsupport_subset_one
        ((hψinf_supp.trans (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (hρ_gt k).le))).trans
          (hψk_one.trans interior_subset)) x).symm
    rw [heq]
    exact (memSobolev_smulLeftCLM ψ_inf hψk_mem).mono hs_le
  obtain ⟨u₀, hu₀⟩ := TemperedDistribution.memSobolev_zero_iff.1 (hall 0)
  have hu₀_all (s : ℝ) : MemSobolev s 2 (u₀ : 𝓢'(Rn n, ℂ)) := hu₀ ▸ hall s
  have hgt (m : ℕ) : (Module.finrank ℝ (Rn n) : ℝ) + 2 * (m : ℝ) <
      2 * ((Module.finrank ℝ (Rn n) : ℝ) + (m : ℝ) + 1) := by linarith
  obtain ⟨g, hg0, hug⟩ :=
    (hu₀_all ((Module.finrank ℝ (Rn n) : ℝ) + (0 : ℕ) + 1)).exists_contDiff_ae_eq
      (k := 0) (hgt 0)
  have hg_smooth : ContDiff ℝ ∞ g := by
    refine contDiff_infty.2 fun m ↦ ?_
    obtain ⟨gm, hgm, hugm⟩ :=
      (hu₀_all ((Module.finrank ℝ (Rn n) : ℝ) + (m : ℝ) + 1)).exists_contDiff_ae_eq
        (k := m) (hgt m)
    have hae : g =ᵐ[volume] gm := hug.symm.trans hugm
    have heq : g = gm := (hg0.continuous.ae_eq_iff_eq volume hgm.continuous).1 hae
    exact heq ▸ hgm
  refine ⟨ψ_inf, g, hψinf_one, hψinf_supp, hg_smooth, fun φ ↦ ?_⟩
  rw [hu₀, Lp.toTemperedDistribution_apply]
  refine integral_congr_ae ?_
  filter_upwards [hug] with y hy
  simp only [hy, smul_eq_mul]

end Hormander
