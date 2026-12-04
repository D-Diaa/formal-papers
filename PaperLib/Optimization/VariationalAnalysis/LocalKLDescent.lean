/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Local Kurdyka–Łojasiewicz Convergence Near Isolated Minima

This module establishes the Attouch–Bolte–Svaiter (2013, Theorem 2.12) local
Kurdyka–Łojasiewicz (`KL`) finite-length trajectory convergence theorem for descent sequences
satisfying a sufficient decrease inequality and a relative limiting-subdifferential error bound
near an isolated local or global minimizer.

## Main declarations

* `Optimization.tendsto_of_kl_descent_near_isolated_critical`,
  `Optimization.tendsto_of_kl_descent_near_isolated_globalMin`.
-/

public section

noncomputable section

open Filter Set Topology

namespace Optimization

/-! ### Local KL convergence near isolated local minima (Attouch–Bolte–Svaiter 2013, Thm. 2.12) -/

section LocalKLConvergence

private lemma kl_prefix_length_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → EReal} {U : Set E} {c_star η a b : ℝ} {ψ : ℝ → ℝ} {z : ℕ → E}
    (ha : 0 < a) (hb : 0 < b)
    (hsat : VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η ψ)
    (hdec : ∀ k, φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k))
    (hrel : ∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
      ‖w‖ ≤ b * ‖z (k + 1) - z k‖)
    {K : ℕ}
    (hz_top : ∀ k ≤ K, φ (z k) ≠ ⊤) (hz_bot : ∀ k ≤ K, φ (z k) ≠ ⊥)
    (hz_ge : ∀ k ≤ K, c_star ≤ (φ (z k)).toReal)
    (hz_lt : ∀ k ≤ K, (φ (z k)).toReal < c_star + η)
    (hz_U : ∀ m, 1 ≤ m → m < K → z m ∈ U)
    (hz_gt : ∀ m, 1 ≤ m → m < K → c_star < (φ (z m)).toReal) :
    ∑ k ∈ Finset.range K, ‖z (k + 1) - z k‖ ≤
      2 * ‖z 1 - z 0‖ + (b / a) * ψ ((φ (z 0)).toReal - c_star) := by
  let e : ℕ → ℝ := fun k ↦ (φ (z k)).toReal
  have he_step : ∀ k < K, e (k + 1) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ e k := fun k hk ↦ by
    have hd := hdec k
    rw [← EReal.coe_toReal (hz_top (k + 1) hk) (hz_bot (k + 1) hk),
      ← EReal.coe_toReal (hz_top k hk.le) (hz_bot k hk.le), ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hd
    exact hd
  have hstep_kl : ∀ m, 1 ≤ m → m < K → 2 * ‖z (m + 1) - z m‖ ≤
      ‖z m - z (m - 1)‖ + (b / a) * (ψ (e m - c_star) - ψ (e (m + 1) - c_star)) := by
    intro m hm1 hmK
    have hm_mem : e m ∈ Set.Ioo c_star (c_star + η) := ⟨hz_gt m hm1 hmK, hz_lt m hmK.le⟩
    obtain ⟨w, hw_mem, hw_norm⟩ := hrel (m - 1)
    rw [show m - 1 + 1 = m by omega] at hw_mem hw_norm
    have hkl := hsat.2 (z m) (hz_U m hm1 hmK) (hz_bot m hmK.le) (hz_top m hmK.le)
      hm_mem w hw_mem
    have hd_pos := hsat.1.deriv_pos ⟨sub_pos.2 hm_mem.1, by linarith [hm_mem.2]⟩
    have hsq : 0 ≤ a * ‖z (m + 1) - z m‖ ^ 2 := mul_nonneg ha.le (sq_nonneg _)
    have htan := hsat.1.mul_sub_le_sub (sub_nonneg.2 (hz_ge (m + 1) hmK))
      (by linarith [he_step m hmK]) (by linarith [hm_mem.2]) (sub_pos.2 hm_mem.1)
    rw [show (e m - c_star) - (e (m + 1) - c_star) = e m - e (m + 1) by ring] at htan
    have hmul_d : deriv ψ (e m - c_star) * (a * ‖z (m + 1) - z m‖ ^ 2) ≤
        ψ (e m - c_star) - ψ (e (m + 1) - c_star) :=
      (mul_le_mul_of_nonneg_left (by linarith [he_step m hmK]) hd_pos.le).trans htan
    have hψ_diff_nn := (mul_nonneg hd_pos.le hsq).trans hmul_d
    have hkl' : 1 ≤ deriv ψ (e m - c_star) * (b * ‖z m - z (m - 1)‖) :=
      hkl.trans (mul_le_mul_of_nonneg_left hw_norm hd_pos.le)
    have h3 : a * ‖z (m + 1) - z m‖ ^ 2 ≤
        (ψ (e m - c_star) - ψ (e (m + 1) - c_star)) * (b * ‖z m - z (m - 1)‖) := by
      calc a * ‖z (m + 1) - z m‖ ^ 2
          = (a * ‖z (m + 1) - z m‖ ^ 2) * 1 := (mul_one _).symm
        _ ≤ (a * ‖z (m + 1) - z m‖ ^ 2) *
              (deriv ψ (e m - c_star) * (b * ‖z m - z (m - 1)‖)) :=
            mul_le_mul_of_nonneg_left hkl' hsq
        _ = deriv ψ (e m - c_star) * (a * ‖z (m + 1) - z m‖ ^ 2) *
              (b * ‖z m - z (m - 1)‖) := by ring
        _ ≤ (ψ (e m - c_star) - ψ (e (m + 1) - c_star)) * (b * ‖z m - z (m - 1)‖) :=
            mul_le_mul_of_nonneg_right hmul_d (mul_nonneg hb.le (norm_nonneg _))
    have h4 : ‖z (m + 1) - z m‖ ^ 2 ≤
        ((b / a) * (ψ (e m - c_star) - ψ (e (m + 1) - c_star))) * ‖z m - z (m - 1)‖ := by
      have hdiv := div_le_div_of_nonneg_right h3 ha.le
      rw [mul_div_cancel_left₀ _ ha.ne'] at hdiv
      exact hdiv.trans_eq (by ring)
    have ham := sq_nonneg (‖z m - z (m - 1)‖ -
      (b / a) * (ψ (e m - c_star) - ψ (e (m + 1) - c_star)))
    have hrhs_nn := add_nonneg (norm_nonneg (z m - z (m - 1)))
      (mul_nonneg (div_nonneg hb.le ha.le) hψ_diff_nn)
    nlinarith [norm_nonneg (z (m + 1) - z m)]
  cases K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact add_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) (mul_nonneg (div_nonneg hb.le ha.le)
      (hsat.1.nonneg ⟨sub_nonneg.2 (hz_ge 0 le_rfl), by linarith [hz_lt 0 le_rfl]⟩))
  | succ M =>
    rw [Finset.sum_range_succ']
    have hsum_kl : 2 * (∑ j ∈ Finset.range M, ‖z (j + 2) - z (j + 1)‖) ≤
        (∑ j ∈ Finset.range M, ‖z (j + 1) - z j‖) +
          (b / a) * (ψ (e 1 - c_star) - ψ (e (M + 1) - c_star)) := by
      induction M with
      | zero => simp
      | succ M ih =>
        have ih' := ih (fun k hk ↦ hz_top k (hk.trans (Nat.le_succ _)))
          (fun k hk ↦ hz_bot k (hk.trans (Nat.le_succ _)))
          (fun k hk ↦ hz_ge k (hk.trans (Nat.le_succ _)))
          (fun k hk ↦ hz_lt k (hk.trans (Nat.le_succ _)))
          (fun m hm1 hmM ↦ hz_U m hm1 (hmM.trans (Nat.lt_succ_self (M + 1))))
          (fun m hm1 hmM ↦ hz_gt m hm1 (hmM.trans (Nat.lt_succ_self (M + 1))))
          (fun k hk ↦ he_step k (hk.trans (Nat.lt_succ_self (M + 1))))
          (fun m hm1 hmM ↦ hstep_kl m hm1 (hmM.trans (Nat.lt_succ_self (M + 1))))
        have hlast := hstep_kl (M + 1) (Nat.le_add_left 1 M) (Nat.lt_succ_self (M + 1))
        rw [Nat.add_sub_cancel] at hlast
        have htel : (b / a) * (ψ (e 1 - c_star) - ψ (e (M + 1) - c_star)) +
            (b / a) * (ψ (e (M + 1) - c_star) - ψ (e (M + 1 + 1) - c_star)) =
            (b / a) * (ψ (e 1 - c_star) - ψ (e (M + 1 + 1) - c_star)) := by ring
        rw [Finset.sum_range_succ, mul_add, Finset.sum_range_succ]
        change 2 * ∑ j ∈ Finset.range M, ‖z (j + 2) - z (j + 1)‖ +
            2 * ‖z (M + 1 + 1) - z (M + 1)‖ ≤
          ∑ j ∈ Finset.range M, ‖z (j + 1) - z j‖ + ‖z (M + 1) - z M‖ +
            b / a * (ψ (e 1 - c_star) - ψ (e (M + 1 + 1) - c_star))
        linarith
    have hsum_shift : (∑ j ∈ Finset.range M, ‖z (j + 1) - z j‖) ≤
        ‖z 1 - z 0‖ + (∑ j ∈ Finset.range M, ‖z (j + 2) - z (j + 1)‖) := by
      cases M with
      | zero => simp [norm_nonneg]
      | succ N =>
        rw [Finset.sum_range_succ' (fun j ↦ ‖z (j + 1) - z j‖) N]
        have hle : (∑ k ∈ Finset.range N, ‖z (k + 2) - z (k + 1)‖) ≤
            ∑ j ∈ Finset.range (N + 1), ‖z (j + 2) - z (j + 1)‖ := by
          rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (norm_nonneg _)
        linarith
    have he1_le : e 1 ≤ e 0 := by
      have := he_step 0 (Nat.succ_pos M)
      have := mul_nonneg ha.le (sq_nonneg ‖z 1 - z 0‖)
      linarith
    have hψ_mono := hsat.1.strictMonoOn.monotoneOn
      ⟨sub_nonneg.2 (hz_ge 1 (Nat.le_add_left 1 M)), by linarith [hz_lt 1 (Nat.le_add_left 1 M)]⟩
      ⟨sub_nonneg.2 (hz_ge 0 (Nat.zero_le _)), by linarith [hz_lt 0 (Nat.zero_le _)]⟩
      (sub_le_sub_right he1_le c_star)
    have hψ_end_nn := hsat.1.nonneg
      ⟨sub_nonneg.2 (hz_ge (M + 1) le_rfl), by linarith [hz_lt (M + 1) le_rfl]⟩
    have hψ_bd := mul_le_mul_of_nonneg_left (show ψ (e 1 - c_star) - ψ (e (M + 1) - c_star) ≤
      ψ (e 0 - c_star) by linarith) (div_nonneg hb.le ha.le)
    rw [add_comm (∑ k ∈ Finset.range M, ‖z (k + 2) - z (k + 1)‖) ‖z 1 - z 0‖]
    linarith

/-- **Local KL convergence near isolated local minima (Attouch–Bolte–Svaiter 2013, Theorem 2.12)**:
on a complete normed space `E`, if `xStar` is a local minimizer and the unique limiting critical
point of `φ` on `Metric.ball xStar R` (`0 < R`), and `φ` satisfies `HasLocalSubdiffKLAt φ xStar`,
then there exist `δ₁ > 0` and `δ₂ > 0` such that any KL descent trajectory `z` (with parameters
`a, b > 0` and single-step ball guard `z k ∈ Metric.ball xStar (R / 2)` implying
`z (k + 1) ∈ Metric.ball xStar R`) starting with `‖z 0 - xStar‖ < δ₁`, `φ (z 0) ≠ ⊤`, and
`|(φ (z 0)).toReal - (φ xStar).toReal| < δ₂` remains in `Metric.ball xStar R`, has finite length
`Summable (fun k ↦ ‖z (k + 1) - z k‖)`, and converges to `xStar`. -/
theorem tendsto_of_kl_descent_near_isolated_critical {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : E → EReal} {xStar : E} {R a b : ℝ}
    (hbot : ∀ x, φ x ≠ ⊥) (hxStar_top : φ xStar ≠ ⊤)
    (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hkl : VariationalAnalysis.HasLocalSubdiffKLAt φ xStar)
    (hmin : ∀ y ∈ Metric.ball xStar R, φ xStar ≤ φ y)
    (hiso : ∀ y ∈ Metric.ball xStar R,
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ y → y = xStar) :
    ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ z : ℕ → E,
      (∀ k, φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k)) →
      (∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖) →
      (∀ (x : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) →
      (∀ k, z k ∈ Metric.ball xStar (R / 2) → z (k + 1) ∈ Metric.ball xStar R) →
      ‖z 0 - xStar‖ < δ₁ → φ (z 0) ≠ ⊤ → |(φ (z 0)).toReal - (φ xStar).toReal| < δ₂ →
      (∀ k, z k ∈ Metric.ball xStar R) ∧
        Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
        Tendsto z atTop (𝓝 xStar) := by
  classical
  rcases hkl with ⟨_, _, U, hU, η, ψ, hsat⟩
  let c_star : ℝ := (φ xStar).toReal
  change VariationalAnalysis.SatisfiesSubdiffKLOn φ U c_star η ψ at hsat
  obtain ⟨r₀, hr₀, hU_ball⟩ := Metric.mem_nhds_iff.1 hU
  let r : ℝ := min r₀ (R / 2)
  have hr_pos : 0 < r := lt_min hr₀ (half_pos hR)
  have hr_ball_U : Metric.ball xStar r ⊆ U :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hU_ball
  have hr_half_R : r ≤ R / 2 := min_le_right _ _
  have hr_lt_R : r < R := hr_half_R.trans_lt (half_lt_self hR)
  let Φ : ℝ → ℝ := fun t ↦ 2 * Real.sqrt (t / a) + (b / a) * ψ t
  have hΦ_tendsto : Tendsto Φ (𝓝[Set.Ico 0 η] 0) (𝓝 0) := by
    have hcont : ContinuousOn Φ (Set.Ico 0 η) :=
      ((continuous_const.mul (continuous_id.div_const a).sqrt).continuousOn).add
        (continuousOn_const.mul hsat.1.continuousOn)
    simpa [Φ, hsat.1.map_zero] using (hcont.continuousWithinAt ⟨le_rfl, hsat.1.eta_pos⟩).tendsto
  obtain ⟨ε, hε, hε_mem⟩ := Metric.mem_nhdsWithin_iff.1
    (hΦ_tendsto (Iio_mem_nhds (by positivity : (0 : ℝ) < r / 3)))
  let δ₁ : ℝ := r / 3
  let δ₂ : ℝ := min (η / 2) (ε / 2)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₂_pos : 0 < δ₂ := lt_min (half_pos hsat.1.eta_pos) (half_pos hε)
  have hδ₂_lt_η : δ₂ < η := (min_le_left _ _).trans_lt (half_lt_self hsat.1.eta_pos)
  have hΦ_δ₂ : Φ δ₂ < r / 3 := by
    refine hε_mem ⟨?_, ⟨hδ₂_pos.le, hδ₂_lt_η⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ₂_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨δ₁, hδ₁_pos, δ₂, hδ₂_pos,
    fun z hdec hrel hsubseq hstep hz0_dist hz0_top hz0_val ↦ ?_⟩
  have hz0_r3 : ‖z 0 - xStar‖ < r / 3 := hz0_dist
  let e : ℕ → ℝ := fun k ↦ (φ (z k)).toReal
  have hprefix : ∀ N : ℕ,
      (∀ k ≤ N, z k ∈ Metric.ball xStar r) ∧
        ∑ k ∈ Finset.range N, ‖z (k + 1) - z k‖ < (2 / 3) * r := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun k hk ↦ ?_, by rw [Finset.range_zero, Finset.sum_empty]; positivity⟩
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    | succ N ih =>
      rcases ih with ⟨hz_le, _⟩
      have hz_R : ∀ k ≤ N + 1, z k ∈ Metric.ball xStar R := fun k hk ↦ by
        rcases eq_or_lt_of_le hk with rfl | hlt
        · exact hstep N (Metric.ball_subset_ball hr_half_R (hz_le N le_rfl))
        · exact Metric.ball_subset_ball hr_lt_R.le (hz_le k (Nat.lt_succ_iff.1 hlt))
      have hz_top : ∀ k ≤ N + 1, φ (z k) ≠ ⊤ := fun k hk ↦ by
        induction k with
        | zero => exact hz0_top
        | succ k ihk =>
          exact ne_top_of_le_ne_top (ihk ((Nat.le_succ k).trans hk))
            ((le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg ha.le (sq_nonneg _)))).trans
              (hdec k))
      have he_step : ∀ k ≤ N, e (k + 1) + a * ‖z (k + 1) - z k‖ ^ 2 ≤ e k := fun k hk ↦ by
        have hd := hdec k
        rw [← EReal.coe_toReal (hz_top (k + 1) (Nat.add_le_add_right hk 1)) (hbot _),
          ← EReal.coe_toReal (hz_top k (hk.trans (Nat.le_succ N))) (hbot _),
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
        exact hd
      have he_anti : ∀ {i j : ℕ}, i ≤ j → j ≤ N + 1 → e j ≤ e i := fun {i j} hij hj ↦ by
        induction hij with
        | refl => exact le_rfl
        | @step m _ ih_m =>
          have hmN : m ≤ N := by omega
          have := he_step m hmN; have := mul_nonneg ha.le (sq_nonneg ‖z (m + 1) - z m‖)
          linarith [ih_m (hmN.trans (Nat.le_succ N))]
      have he_ge : ∀ k ≤ N + 1, c_star ≤ e k := fun k hk ↦ by
        have hle := hmin (z k) (hz_R k hk)
        rw [← EReal.coe_toReal hxStar_top (hbot xStar),
          ← EReal.coe_toReal (hz_top k hk) (hbot _), EReal.coe_le_coe_iff] at hle
        exact hle
      have he_lt : ∀ k ≤ N + 1, e k < c_star + η := fun k hk ↦ by
        have h0 : e 0 < c_star + δ₂ := by linarith [(abs_lt.1 hz0_val).2]
        linarith [he_anti (Nat.zero_le k) hk]
      have hinit_le : 2 * ‖z 1 - z 0‖ + (b / a) * ψ (e 0 - c_star) ≤ Φ δ₂ := by
        have hz1_le : ‖z 1 - z 0‖ ≤ Real.sqrt (δ₂ / a) := by
          have := he_step 0 (Nat.zero_le N); have := he_ge 1 (Nat.le_add_left 1 N)
          have h0 : e 0 < c_star + δ₂ := by linarith [(abs_lt.1 hz0_val).2]
          exact Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ ha, mul_comm]; linarith)
        have hψ_le : ψ (e 0 - c_star) ≤ ψ δ₂ := by
          have := he_ge 0 (Nat.zero_le (N + 1))
          have h0 : e 0 < c_star + δ₂ := by linarith [(abs_lt.1 hz0_val).2]
          exact hsat.1.strictMonoOn.monotoneOn
            ⟨sub_nonneg.2 this, by linarith [hδ₂_lt_η]⟩ ⟨hδ₂_pos.le, hδ₂_lt_η⟩ (by linarith)
        dsimp [Φ, e]
        exact add_le_add (mul_le_mul_of_nonneg_left hz1_le two_pos.le)
          (mul_le_mul_of_nonneg_left hψ_le (div_nonneg hb.le ha.le))
      have hmin_at : ∀ m ≤ N + 1, e m = c_star → z m = xStar := fun m hm heq ↦ by
        have hlocal : IsLocalMin φ (z m) :=
          Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hz_R m hm)) fun y hy ↦ by
            have hzm_eq : φ (z m) = φ xStar := by
              rw [← EReal.coe_toReal (hz_top m hm) (hbot _),
                ← EReal.coe_toReal hxStar_top (hbot _)]
              exact congrArg Real.toEReal heq
            exact hzm_eq.symm ▸ hmin y hy
        exact hiso (z m) (hz_R m hm)
          (VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff φ (z m)
            (VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin (hbot _)
              (hz_top m hm) hlocal))
      have hsum_succ : ∑ k ∈ Finset.range (N + 1), ‖z (k + 1) - z k‖ < (2 / 3) * r := by
        by_cases hex : ∃ m, m ≤ N ∧ e m = c_star
        · let m₀ := Nat.find hex
          have hm₀_spec : m₀ ≤ N ∧ e m₀ = c_star := Nat.find_spec hex
          have hm₀_min : ∀ k < m₀, ¬ (k ≤ N ∧ e k = c_star) := fun k hk ↦ Nat.find_min hex hk
          have hfix : ∀ k, m₀ ≤ k → k ≤ N + 1 → z k = xStar ∧ e k = c_star := by
            intro k hmk hkN
            induction k with
            | zero =>
              have hm₀0 : m₀ = 0 := Nat.eq_zero_of_le_zero hmk
              exact ⟨hmin_at 0 hkN (hm₀0 ▸ hm₀_spec.2), hm₀0 ▸ hm₀_spec.2⟩
            | succ k ihk =>
              rcases eq_or_lt_of_le hmk with hm₀_eq | hlt
              · exact ⟨hmin_at (k + 1) hkN (hm₀_eq ▸ hm₀_spec.2), hm₀_eq ▸ hm₀_spec.2⟩
              · have hkN' : k ≤ N := by omega
                obtain ⟨hzk, hek⟩ := ihk (Nat.lt_succ_iff.1 hlt) (hkN'.trans (Nat.le_succ N))
                have := he_ge (k + 1) hkN; have := hek ▸ he_step k hkN'
                have hnorm0 : ‖z (k + 1) - z k‖ = 0 :=
                  sq_eq_zero_iff.1 (by nlinarith [sq_nonneg ‖z (k + 1) - z k‖])
                have hzk1 : z (k + 1) = xStar := by
                  rw [sub_eq_zero.1 (norm_eq_zero.1 hnorm0), hzk]
                exact ⟨hzk1, by dsimp [e]; rw [hzk1]⟩
          have hsum_eq : ∑ k ∈ Finset.range (N + 1), ‖z (k + 1) - z k‖ =
              ∑ k ∈ Finset.range m₀, ‖z (k + 1) - z k‖ := by
            rw [← (by omega : m₀ + (N + 1 - m₀) = N + 1), Finset.sum_range_add]
            have hzero_tail : ∑ j ∈ Finset.range (N + 1 - m₀),
                ‖z (m₀ + j + 1) - z (m₀ + j)‖ = 0 := Finset.sum_eq_zero fun j hj ↦ by
              have := Finset.mem_range.1 hj
              rw [(hfix (m₀ + j) (Nat.le_add_right m₀ j) (by omega)).1,
                (hfix (m₀ + j + 1) (by omega) (by omega)).1, sub_self, norm_zero]
            rw [hzero_tail, add_zero]
          rw [hsum_eq]
          have hm₀_N1 : m₀ ≤ N + 1 := hm₀_spec.1.trans (Nat.le_succ N)
          have hkl_m₀ := kl_prefix_length_le ha hb hsat hdec hrel
            (fun k hk ↦ hz_top k (hk.trans hm₀_N1)) (fun k _ ↦ hbot (z k))
            (fun k hk ↦ he_ge k (hk.trans hm₀_N1)) (fun k hk ↦ he_lt k (hk.trans hm₀_N1))
            (fun m _ hmm₀ ↦ hr_ball_U (hz_le m (hmm₀.le.trans hm₀_spec.1)))
            (fun m _ hmm₀ ↦ lt_of_le_of_ne (he_ge m (hmm₀.le.trans hm₀_N1))
              (fun heq ↦ hm₀_min m hmm₀ ⟨hmm₀.le.trans hm₀_spec.1, by dsimp [e]; exact heq.symm⟩))
          linarith
        · push Not at hex
          have hkl_N1 := kl_prefix_length_le ha hb hsat hdec hrel hz_top (fun k _ ↦ hbot (z k))
            he_ge he_lt (fun m _ hmN ↦ hr_ball_U (hz_le m (Nat.lt_succ_iff.1 hmN)))
            (fun m _ hmN ↦ lt_of_le_of_ne (he_ge m hmN.le)
              (fun heq ↦ hex m (Nat.lt_succ_iff.1 hmN) (by dsimp [e]; exact heq.symm)))
          linarith
      refine ⟨fun k hk ↦ ?_, hsum_succ⟩
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [Metric.mem_ball, dist_eq_norm]
        have htri : ‖z (N + 1) - xStar‖ ≤
            ‖z 0 - xStar‖ + ∑ k ∈ Finset.range (N + 1), ‖z (k + 1) - z k‖ := by
          rw [show z (N + 1) - xStar =
              (z 0 - xStar) + ∑ k ∈ Finset.range (N + 1), (z (k + 1) - z k) by
            rw [Finset.sum_range_sub z (N + 1)]; abel]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
        linarith
      · exact hz_le k (Nat.lt_succ_iff.1 hlt)
  have hz_ball_r : ∀ k, z k ∈ Metric.ball xStar r := fun k ↦ (hprefix k).1 k le_rfl
  have hz_ball_R : ∀ k, z k ∈ Metric.ball xStar R := fun k ↦
    Metric.ball_subset_ball hr_lt_R.le (hz_ball_r k)
  have hsumm : Summable (fun k ↦ ‖z (k + 1) - z k‖) :=
    summable_of_sum_range_le (fun k ↦ norm_nonneg _) fun N ↦ (hprefix N).2.le
  obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := z) (hsumm.congr fun k ↦ by rw [dist_eq_norm, norm_sub_rev]))
  have hz_lim_R : z_lim ∈ Metric.ball xStar R :=
    Metric.closedBall_subset_ball hr_lt_R (Metric.isClosed_closedBall.mem_of_tendsto hz_lim
      (Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hz_ball_r k)))
  obtain ⟨hz_lim_top, hval_lim⟩ := hsubseq z_lim id strictMono_id hz_lim
  have hzero_crit : (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ z_lim := by
    choose w hw_mem hw_norm using hrel
    have hw_lim : Tendsto w atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hsumm.tendsto_atTop_zero.const_mul b)
        (fun k ↦ norm_nonneg (w k)) hw_norm
    exact VariationalAnalysis.mem_limitingSubdiff_of_tendsto (hbot z_lim) hz_lim_top hw_mem
      (hz_lim.comp (tendsto_add_atTop_nat 1)) (hval_lim.comp (tendsto_add_atTop_nat 1)) hw_lim
  obtain rfl : z_lim = xStar := hiso z_lim hz_lim_R hzero_crit
  exact ⟨hz_ball_R, hsumm, hz_lim⟩

/-- **Local KL convergence near isolated global minima**: specialization of
`Optimization.tendsto_of_kl_descent_near_isolated_critical` when `xStar` minimizes `φ` globally
(`∀ y, φ xStar ≤ φ y`), discharging the single-step ball guard automatically. -/
theorem tendsto_of_kl_descent_near_isolated_globalMin {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {φ : E → EReal} {xStar : E} {R a b : ℝ}
    (hbot : ∀ x, φ x ≠ ⊥) (hxStar_top : φ xStar ≠ ⊤)
    (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hkl : VariationalAnalysis.HasLocalSubdiffKLAt φ xStar)
    (hglobal_min : ∀ y, φ xStar ≤ φ y)
    (hiso : ∀ y ∈ Metric.ball xStar R,
      (0 : E →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff φ y → y = xStar) :
    ∃ δ₁ > (0 : ℝ), ∃ δ₂ > (0 : ℝ), ∀ z : ℕ → E,
      (∀ k, φ (z (k + 1)) + ((a * ‖z (k + 1) - z k‖ ^ 2 : ℝ) : EReal) ≤ φ (z k)) →
      (∀ k, ∃ w ∈ VariationalAnalysis.limitingSubdiff φ (z (k + 1)),
        ‖w‖ ≤ b * ‖z (k + 1) - z k‖) →
      (∀ (x : E) (σ : ℕ → ℕ), StrictMono σ → Tendsto (z ∘ σ) atTop (𝓝 x) →
        φ x ≠ ⊤ ∧ Tendsto (fun j ↦ (φ (z (σ j))).toReal) atTop (𝓝 (φ x).toReal)) →
      ‖z 0 - xStar‖ < δ₁ → φ (z 0) ≠ ⊤ → |(φ (z 0)).toReal - (φ xStar).toReal| < δ₂ →
      (∀ k, z k ∈ Metric.ball xStar R) ∧
        Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧ Tendsto z atTop (𝓝 xStar) := by
  obtain ⟨δ₁, hδ₁, δ₂, hδ₂, hconv⟩ := tendsto_of_kl_descent_near_isolated_critical
    hbot hxStar_top hR ha hb hkl (fun y _ ↦ hglobal_min y) hiso
  refine ⟨min δ₁ (R / 2), lt_min hδ₁ (half_pos hR), min δ₂ (a * (R / 2) ^ 2),
    lt_min hδ₂ (by positivity), fun z hdec hrel hsubseq hz0_dist hz0_top hz0_val ↦ ?_⟩
  have hz_top : ∀ k, φ (z k) ≠ ⊤ := fun k ↦ by
    induction k with
    | zero => exact hz0_top
    | succ k ihk =>
      exact ne_top_of_le_ne_top ihk
        ((le_add_of_nonneg_right (EReal.coe_nonneg.2 (mul_nonneg ha.le (sq_nonneg _)))).trans
          (hdec k))
  have he_anti : Antitone (fun k ↦ (φ (z k)).toReal) := antitone_nat_of_succ_le fun k ↦ by
    have hle := (le_add_of_nonneg_right (EReal.coe_nonneg.2
      (mul_nonneg ha.le (sq_nonneg ‖z (k + 1) - z k‖)))).trans (hdec k)
    rw [← EReal.coe_toReal (hz_top (k + 1)) (hbot _),
      ← EReal.coe_toReal (hz_top k) (hbot _), EReal.coe_le_coe_iff] at hle
    exact hle
  have hstep : ∀ k, z k ∈ Metric.ball xStar (R / 2) → z (k + 1) ∈ Metric.ball xStar R := by
    intro k hk
    have hd := hdec k
    rw [← EReal.coe_toReal (hz_top (k + 1)) (hbot _),
      ← EReal.coe_toReal (hz_top k) (hbot _), ← EReal.coe_add, EReal.coe_le_coe_iff] at hd
    have hmin_k1 := hglobal_min (z (k + 1))
    rw [← EReal.coe_toReal hxStar_top (hbot _),
      ← EReal.coe_toReal (hz_top (k + 1)) (hbot _), EReal.coe_le_coe_iff] at hmin_k1
    have hk0 := he_anti (Nat.zero_le k)
    have h0_lt := (abs_lt.1 (hz0_val.trans_le (min_le_right _ _))).2
    have hnorm_lt : ‖z (k + 1) - z k‖ < R / 2 := by
      have hsq_lt : ‖z (k + 1) - z k‖ ^ 2 < (R / 2) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (z (k + 1) - z k)]
    rw [Metric.mem_ball, dist_eq_norm] at hk ⊢
    rw [show z (k + 1) - xStar = (z (k + 1) - z k) + (z k - xStar) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact hconv z hdec hrel hsubseq hstep (hz0_dist.trans_le (min_le_left _ _)) hz0_top
    (hz0_val.trans_le (min_le_left _ _))

end LocalKLConvergence

end Optimization

end

end
