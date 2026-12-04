/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.StableRank.WickLog

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Complex-to-Real Symmetrization for Wick's Stabilization Theorem

This module proves **Theorem B** (`wick_smooth_of_complex_treil`): Treil's Complex Stable Rank
Theorem on smooth pairs (`SmoothComplexTreil`) implies uniform bounded unit-Bézout stabilization
for all `SmoothWickData δ ε` via Schwarz symmetrization and Theorem A (`WickLog`).
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Function Metric
open scoped ComplexConjugate Topology ENNReal NNReal

namespace Complex.WickSymmetrize

open Complex.WickMontel Complex.WickDbar Complex.WickCarleson Complex.WickWolff Complex.WickReduce
open Complex.WickCutoff Complex.WickLog

/-! ### Part 4: Theorem B — Complex Treil Implies Smooth Wick Stabilization -/

/-- Smooth-disc formulation of Treil's Complex Stable Rank Theorem (no Schwarz symmetry needed). -/
def SmoothComplexTreil : Prop :=
  ∀ {δ₀ : ℝ}, 0 < δ₀ →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {R₀ : ℝ} {g₁ g₂ : ℂ → ℂ}, 1 < R₀ →
        DifferentiableOn ℂ g₁ (ball (0 : ℂ) R₀) →
        DifferentiableOn ℂ g₂ (ball (0 : ℂ) R₀) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖g₁ z‖ ≤ 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖g₂ z‖ ≤ 1) →
        (∀ z ∈ closedBall (0 : ℂ) 1, δ₀ ≤ ‖g₁ z‖ + ‖g₂ z‖) →
        ∃ u h_sol : ℂ → ℂ,
          DifferentiableOn ℂ u (ball (0 : ℂ) 1) ∧
          DifferentiableOn ℂ h_sol (ball (0 : ℂ) 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1, C⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ C) ∧
          (∀ z ∈ ball (0 : ℂ) 1, ‖h_sol z‖ ≤ C) ∧
          (∀ z ∈ ball (0 : ℂ) 1, g₁ z + h_sol z * g₂ z = u z)

/-- Helper: Schwarz reflection of a holomorphic function on an open symmetric set is holomorphic. -/
private lemma differentiableOn_schwarzRefl {U : Set ℂ} {u : ℂ → ℂ}
    (hU : IsOpen U) (hU_sym : ∀ z ∈ U, conj z ∈ U) (hu : DifferentiableOn ℂ u U) :
    DifferentiableOn ℂ (fun z ↦ conj (u (conj z))) U := by
  intro z hz
  have hcz : conj z ∈ U := hU_sym z hz
  have hu_at : DifferentiableAt ℂ u (conj z) := hu.differentiableAt (hU.mem_nhds hcz)
  have h1 : HasDerivAt u (deriv u (conj z)) (conj z) := hu_at.hasDerivAt
  have h2 : HasDerivAt (fun w ↦ conj (u (conj w))) (conj (deriv u (conj z))) z := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hlim := hasDerivAt_iff_tendsto_slope_zero.mp h1
    have hcomp : Tendsto (fun t : ℂ ↦ (conj t)⁻¹ • (u (conj z + conj t) - u (conj z)))
        (𝓝[≠] (0 : ℂ)) (𝓝 (deriv u (conj z))) := by
      refine hlim.comp ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun t ht hc ↦
        ht (by simpa using congrArg conj hc)⟩
      simpa using (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds
    refine (Complex.continuous_conj.continuousAt.tendsto.comp hcomp).congr'
      (Eventually.of_forall fun t ↦ ?_)
    simp [smul_eq_mul, map_add, map_sub, map_mul, map_inv₀]
  exact h2.differentiableAt.differentiableWithinAt

/-- **Theorem B (Complex-to-Real Reduction)**: `SmoothComplexTreil` implies uniform bounded
unit-Bézout stabilization for all `SmoothWickData δ ε`. -/
theorem wick_smooth_of_complex_treil (htreil : SmoothComplexTreil) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f₁ f₂ : ℂ → ℂ, (h : SmoothWickData δ ε f₁ f₂) →
        Ring.HasBoundedUnitBezoutSolution C h.toLeft h.toRight := by
  obtain ⟨C_T, hCT_ge1, hCT⟩ := htreil (δ₀ := δ / 4) (by positivity)
  have hCT_pos : 0 < C_T := zero_lt_one.trans_le hCT_ge1
  set η : ℝ := min (ε / 2) (min (δ / 4) (1 / (8 * C_T ^ 2)))
  have hη_pos : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hη_lt : η < δ / 2 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  set M_log : ℝ := Real.log 2 + 3 * Real.pi / 2
  have hM_log_nn : 0 ≤ M_log := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  set C_final : ℝ := max 0 (wolffApproxBezoutBound δ η (2 * C_T) M_log)
  refine ⟨C_final, le_max_left _ _, fun f₁ f₂ h ↦ ?_⟩
  refine hasBoundedUnitBezoutSolution_mono ?_ (le_max_right _ _)
  have ⟨R, hR, hdiff₁, hdiff₂, hsym₁, hsym₂, hbd₁, hbd₂, hlow, _, hsign⟩ := h
  -- Step 1: Choose `r₀ ∈ (1, R)` preserving `‖f_j‖ ≤ 2`, `δ/2 ≤ ‖f₁‖ + ‖f₂‖`, and real sign.
  have hopen_bds : IsOpen {z ∈ ball (0 : ℂ) R |
      ‖f₁ z‖ < 2 ∧ ‖f₂ z‖ < 2 ∧ δ / 2 < ‖f₁ z‖ + ‖f₂ z‖} := by
    have h1 : IsOpen {z ∈ ball (0 : ℂ) R | ‖f₁ z‖ < 2} :=
      hdiff₁.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have h2 : IsOpen {z ∈ ball (0 : ℂ) R | ‖f₂ z‖ < 2} :=
      hdiff₂.continuousOn.norm.isOpen_inter_preimage isOpen_ball isOpen_Iio
    have h3 : IsOpen {z ∈ ball (0 : ℂ) R | δ / 2 < ‖f₁ z‖ + ‖f₂ z‖} :=
      (hdiff₁.continuousOn.norm.add hdiff₂.continuousOn.norm).isOpen_inter_preimage
        isOpen_ball isOpen_Ioi
    convert (h1.inter h2).inter h3 using 1
    ext z; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
  have hcb_bds : closedBall (0 : ℂ) 1 ⊆
      {z ∈ ball (0 : ℂ) R | ‖f₁ z‖ < 2 ∧ ‖f₂ z‖ < 2 ∧ δ / 2 < ‖f₁ z‖ + ‖f₂ z‖} := fun z hz ↦
    ⟨closedBall_subset_ball hR hz, (hbd₁ z hz).trans_lt (by norm_num),
      (hbd₂ z hz).trans_lt (by norm_num), by linarith [hlow z hz]⟩
  obtain ⟨δb, hδb_pos, hδb_sub⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hopen_bds hcb_bds
  -- Real-axis openness of `{x ∈ (-R, R) | ε/2 < ‖f₂ x‖ ∨ 0 < (f₁ x).re}` around `[-1, 1]`.
  have hf₁r_cont : ContinuousOn (fun x : ℝ ↦ (f₁ (x : ℂ)).re) (Ioo (-R) R) :=
    Complex.continuous_re.comp_continuousOn
      (hdiff₁.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx)
  have hf₂r_cont : ContinuousOn (fun x : ℝ ↦ ‖f₂ (x : ℂ)‖) (Ioo (-R) R) :=
    continuous_norm.comp_continuousOn
      (hdiff₂.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx ↦ by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx)
  have hopen_sign : IsOpen {x ∈ Ioo (-R) R | ε / 2 < ‖f₂ (x : ℂ)‖ ∨ 0 < (f₁ (x : ℂ)).re} := by
    have h1 := hf₂r_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi (t := Ioi (ε / 2))
    have h2 := hf₁r_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi (t := Ioi (0 : ℝ))
    convert h1.union h2 using 1
    ext x; simp only [mem_union, mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq]; tauto
  have hIcc_sign : Icc (-1 : ℝ) 1 ⊆
      {x ∈ Ioo (-R) R | ε / 2 < ‖f₂ (x : ℂ)‖ ∨ 0 < (f₁ (x : ℂ)).re} := fun x hx ↦ by
    refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
    rcases lt_or_ge (ε / 2) ‖f₂ (x : ℂ)‖ with hgt | hle
    · exact Or.inl hgt
    · exact Or.inr (hsign x hx (hle.trans_lt (by linarith)))
  obtain ⟨δs, hδs_pos, hδs_sub⟩ :=
    isCompact_Icc.exists_thickening_subset_open hopen_sign hIcc_sign
  set r₀ : ℝ := min ((1 + R) / 2) (1 + min δb δs / 2)
  have hr₀_gt1 : 1 < r₀ := lt_min (by linarith) (by linarith [lt_min hδb_pos hδs_pos])
  have hr₀_ltR : r₀ < R := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀_gt1
  have hr₀_bds : ∀ z ∈ closedBall (0 : ℂ) r₀,
      ‖f₁ z‖ ≤ 2 ∧ ‖f₂ z‖ ≤ 2 ∧ δ / 2 ≤ ‖f₁ z‖ + ‖f₂ z‖ := by
    intro z hz
    have hnorm : ‖z‖ ≤ 1 + min δb δs / 2 :=
      (mem_closedBall_zero_iff.mp hz).trans (min_le_right _ _)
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
        have hmin_le : min δb δs ≤ δb := min_le_left _ _
        have hmin_pos : 0 < min δb δs := lt_min hδb_pos hδs_pos
        exact (Metric.infDist_le_dist_of_mem hw).trans_lt (by rw [hd]; linarith)
    have h3 := (hδb_sub hth).2
    exact ⟨h3.1.le, h3.2.1.le, h3.2.2.le⟩
  have hr₀_sign : ∀ x : ℝ, x ∈ Ioo (-r₀) r₀ → ‖f₂ (x : ℂ)‖ < ε / 2 → 0 < (f₁ (x : ℂ)).re := by
    intro x hx hlt
    have hth : x ∈ thickening δs (Icc (-1 : ℝ) 1) := by
      rw [mem_thickening_iff]
      have hmin_pos : 0 < min δb δs := lt_min hδb_pos hδs_pos
      have hmin_le : min δb δs ≤ δs := min_le_right _ _
      have habs : |x| < 1 + min δb δs / 2 := (abs_lt.mpr hx).trans_le (min_le_right _ _)
      by_cases h1 : |x| ≤ 1
      · exact ⟨x, abs_le.mp h1, by simpa using hδs_pos⟩
      · push Not at h1
        rcases lt_or_ge x 0 with hneg | hnn
        · refine ⟨-1, ⟨le_rfl, by norm_num⟩, ?_⟩
          rw [Real.dist_eq, abs_of_neg (by linarith [abs_of_neg hneg])]
          linarith [abs_of_neg hneg]
        · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_pos (by linarith [abs_of_nonneg hnn])]
          linarith [abs_of_nonneg hnn]
    rcases (hδs_sub hth).2 with hgt | hpos
    · linarith
    · exact hpos
  -- Step 2: Apply `SmoothComplexTreil` to the rescaled pair on `ball 0 (R / r₀)`.
  let g₁ : ℂ → ℂ := fun z ↦ f₁ ((r₀ : ℂ) * z) / 2
  let g₂ : ℂ → ℂ := fun z ↦ f₂ ((r₀ : ℂ) * z) / 2
  have hR₀ : 1 < R / r₀ := (one_lt_div hr₀_pos).mpr hr₀_ltR
  have hmul_maps : MapsTo (fun z : ℂ ↦ (r₀ : ℂ) * z) (ball (0 : ℂ) (R / r₀)) (ball (0 : ℂ) R) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      exact (lt_div_iff₀' hr₀_pos).mp (mem_ball_zero_iff.mp hz)
  have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) (R / r₀)) :=
    (hdiff₁.comp (differentiable_id.const_mul (r₀ : ℂ)).differentiableOn hmul_maps).div_const 2
  have hg₂_diff : DifferentiableOn ℂ g₂ (ball (0 : ℂ) (R / r₀)) :=
    (hdiff₂.comp (differentiable_id.const_mul (r₀ : ℂ)).differentiableOn hmul_maps).div_const 2
  have hscale_cb : ∀ z ∈ closedBall (0 : ℂ) 1, (r₀ : ℂ) * z ∈ closedBall (0 : ℂ) r₀ := fun z hz ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    calc r₀ * ‖z‖ ≤ r₀ * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hr₀_pos.le
      _ = r₀ := mul_one r₀
  obtain ⟨u₀, h₀, hu₀_diff, hh₀_diff, hu₀_bd, hh₀_bd, hbez₀⟩ :=
    hCT hR₀ hg₁_diff hg₂_diff
      (fun z hz ↦ by
        dsimp only [g₁]; rw [norm_div, Complex.norm_ofNat]
        linarith [(hr₀_bds _ (hscale_cb z hz)).1])
      (fun z hz ↦ by
        dsimp only [g₂]; rw [norm_div, Complex.norm_ofNat]
        linarith [(hr₀_bds _ (hscale_cb z hz)).2.1])
      (fun z hz ↦ by
        dsimp only [g₁, g₂]; rw [norm_div, norm_div, Complex.norm_ofNat]
        linarith [(hr₀_bds _ (hscale_cb z hz)).2.2])
  -- Rescale `u`, `h_sol` back to `ball 0 r₀`.
  let u : ℂ → ℂ := fun z ↦ 2 * u₀ (z / (r₀ : ℂ))
  let h_sol : ℂ → ℂ := fun z ↦ h₀ (z / (r₀ : ℂ))
  have hdiv_maps : MapsTo (fun z : ℂ ↦ z / (r₀ : ℂ)) (ball (0 : ℂ) r₀) (ball (0 : ℂ) 1) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
      exact (div_lt_one hr₀_pos).mpr (mem_ball_zero_iff.mp hz)
  have hu_diff : DifferentiableOn ℂ u (ball (0 : ℂ) r₀) :=
    (hu₀_diff.comp (differentiable_id.div_const _).differentiableOn hdiv_maps).const_mul 2
  have hh_diff : DifferentiableOn ℂ h_sol (ball (0 : ℂ) r₀) :=
    hh₀_diff.comp (differentiable_id.div_const _).differentiableOn hdiv_maps
  have hu_bd : ∀ z ∈ ball (0 : ℂ) r₀, (2 * C_T)⁻¹ ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2 * C_T := fun z hz ↦ by
    have h1 := hu₀_bd _ (hdiv_maps hz)
    dsimp only [u]; rw [norm_mul, Complex.norm_ofNat]
    constructor
    · calc (2 * C_T)⁻¹ ≤ C_T⁻¹ := inv_anti₀ hCT_pos (by linarith)
        _ ≤ 2 * C_T⁻¹ := by linarith [inv_pos.mpr hCT_pos]
        _ ≤ 2 * ‖u₀ (z / (r₀ : ℂ))‖ := by linarith [h1.1]
    · linarith [h1.2]
  have hh_bd : ∀ z ∈ ball (0 : ℂ) r₀, ‖h_sol z‖ ≤ C_T := fun z hz ↦ hh₀_bd _ (hdiv_maps hz)
  have hbez : ∀ z ∈ ball (0 : ℂ) r₀, f₁ z + h_sol z * f₂ z = u z := fun z hz ↦ by
    have h1 := hbez₀ (z / (r₀ : ℂ)) (hdiv_maps hz)
    have hmul : (r₀ : ℂ) * (z / (r₀ : ℂ)) = z :=
      mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
    dsimp only [g₁, g₂] at h1
    rw [hmul] at h1
    dsimp only [u, h_sol]
    linear_combination 2 * h1
  -- Step 3: Symmetrize `u` to get holomorphic Schwarz-symmetric `G` on `ball 0 r₀`.
  have hball_sym : ∀ z ∈ ball (0 : ℂ) r₀, conj z ∈ ball (0 : ℂ) r₀ := fun z hz ↦ by
    simpa [mem_ball_zero_iff] using hz
  let G₀ : ℂ → ℂ := fun z ↦ u z * conj (u (conj z))
  have hG₀_diff : DifferentiableOn ℂ G₀ (ball (0 : ℂ) r₀) :=
    hu_diff.mul (differentiableOn_schwarzRefl isOpen_ball hball_sym hu_diff)
  have hG₀_ne : ∀ z ∈ ball (0 : ℂ) r₀, G₀ z ≠ 0 := fun z hz ↦ by
    have hcz : conj z ∈ ball (0 : ℂ) r₀ := hball_sym z hz
    have h1 : u z ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr (by positivity)).trans_le (hu_bd z hz).1)
    have h2 : u (conj z) ≠ 0 :=
      norm_pos_iff.mp ((inv_pos.mpr (by positivity)).trans_le (hu_bd _ hcz).1)
    exact mul_ne_zero h1 (by simpa using h2)
  have hG₀_sym : ∀ z ∈ ball (0 : ℂ) r₀, conj (G₀ (conj z)) = G₀ z := fun z _ ↦ by
    simp only [G₀, map_mul, Complex.conj_conj, mul_comm]
  obtain ⟨lam₀, hlam₀_diff, hlam₀_exp⟩ := exists_holo_log_ball hr₀_pos hG₀_diff hG₀_ne
  have hG₀_zero_pos : 0 < (G₀ 0).re ∧ (G₀ 0).im = 0 := by
    have h0 : G₀ 0 = ((‖u 0‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [G₀]
      rw [map_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h0, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    have := (inv_pos.mpr (by positivity : 0 < 2 * C_T)).trans_le (hu_bd 0 (mem_ball_self hr₀_pos)).1
    positivity
  let lam : ℂ → ℂ := fun z ↦ lam₀ z - ((lam₀ 0).im : ℂ) * Complex.I
  have hlam_diff : DifferentiableOn ℂ lam (ball (0 : ℂ) r₀) :=
    hlam₀_diff.sub (differentiableOn_const _)
  have hlam_exp : ∀ z ∈ ball (0 : ℂ) r₀, cexp (lam z) = G₀ z := fun z hz ↦ by
    have hexp0 : cexp (lam₀ 0) = G₀ 0 := hlam₀_exp 0 (mem_ball_self hr₀_pos)
    have hcos_sin : cexp (((lam₀ 0).im : ℂ) * Complex.I) = 1 := by
      have hre : (G₀ 0).re = Real.exp (lam₀ 0).re * Real.cos (lam₀ 0).im := by
        rw [← hexp0, Complex.exp_re]
      have him : (G₀ 0).im = Real.exp (lam₀ 0).re * Real.sin (lam₀ 0).im := by
        rw [← hexp0, Complex.exp_im]
      have hsin0 : Real.sin (lam₀ 0).im = 0 := by
        have := hG₀_zero_pos.2; rw [him] at this
        exact (mul_eq_zero.mp this).resolve_left (Real.exp_pos _).ne'
      have hcos_pos : 0 < Real.cos (lam₀ 0).im := by
        have := hG₀_zero_pos.1; rw [hre] at this
        exact pos_of_mul_pos_right this (Real.exp_pos _).le
      have hcos1 : Real.cos (lam₀ 0).im = 1 := by
        have hsq := Real.sin_sq_add_cos_sq (lam₀ 0).im
        rw [hsin0, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [sq_nonneg (Real.cos (lam₀ 0).im - 1)]
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos1, hsin0]
      simp
    dsimp only [lam]
    rw [Complex.exp_sub, hlam₀_exp z hz, hcos_sin, div_one]
  have hlam_sym : ∀ z ∈ ball (0 : ℂ) r₀, conj (lam (conj z)) = lam z := by
    let d : ℂ → ℂ := fun z ↦ conj (lam (conj z)) - lam z
    have hd_diff : DifferentiableOn ℂ d (ball (0 : ℂ) r₀) :=
      (differentiableOn_schwarzRefl isOpen_ball hball_sym hlam_diff).sub hlam_diff
    have hd_exp : ∀ z ∈ ball (0 : ℂ) r₀, cexp (d z) = 1 := fun z hz ↦ by
      have hcz : conj z ∈ ball (0 : ℂ) r₀ := hball_sym z hz
      dsimp only [d]
      rw [Complex.exp_sub, Complex.exp_conj, hlam_exp (conj z) hcz, hG₀_sym z hz, hlam_exp z hz,
        div_self (hG₀_ne z hz)]
    have hd_deriv0 : ∀ z ∈ ball (0 : ℂ) r₀, deriv d z = 0 := fun z hz ↦ by
      have hd_at : DifferentiableAt ℂ d z := hd_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hev : (fun _ ↦ (1 : ℂ)) =ᶠ[𝓝 z] (fun w ↦ cexp (d w)) := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (hd_exp w hw).symm
      have h1 := hd_at.hasDerivAt.cexp.congr_of_eventuallyEq hev
      have h0 := h1.unique (hasDerivAt_const z (1 : ℂ))
      exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
    have hd0 : d 0 = 0 := by
      dsimp only [d, lam]
      rw [map_zero]
      apply Complex.ext <;> simp
    have hconst : ∀ z ∈ ball (0 : ℂ) r₀, d z = 0 := fun z hz ↦ by
      have hfd0 : ∀ w ∈ ball (0 : ℂ) r₀, fderivWithin ℂ d (ball (0 : ℂ) r₀) w = 0 := fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw,
          (hd_diff.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.hasFDerivAt.fderiv,
          hd_deriv0 w hw]
        ext; simp
      rw [(convex_ball (0 : ℂ) r₀).is_const_of_fderivWithin_eq_zero hd_diff hfd0 hz
        (mem_ball_self hr₀_pos), hd0]
    exact fun z hz ↦ sub_eq_zero.mp (hconst z hz)
  let G : ℂ → ℂ := fun z ↦ cexp (lam z / 2)
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) r₀) :=
    (hlam_diff.div_const 2).cexp
  have hG_sym : ∀ z ∈ ball (0 : ℂ) r₀, conj (G (conj z)) = G z := fun z hz ↦ by
    dsimp only [G]
    rw [← Complex.exp_conj, map_div₀, map_ofNat, hlam_sym z hz]
  have hG_sq : ∀ z ∈ ball (0 : ℂ) r₀, G z ^ 2 = G₀ z := fun z hz ↦ by
    dsimp only [G]
    rw [sq, ← Complex.exp_add, show lam z / 2 + lam z / 2 = lam z by ring, hlam_exp z hz]
  have hG_bd_r₀ : ∀ z ∈ ball (0 : ℂ) r₀, (2 * C_T)⁻¹ ≤ ‖G z‖ ∧ ‖G z‖ ≤ 2 * C_T := fun z hz ↦ by
    have hcz : conj z ∈ ball (0 : ℂ) r₀ := hball_sym z hz
    have hsq : ‖G z‖ ^ 2 = ‖u z‖ * ‖u (conj z)‖ := by
      rw [← norm_pow, hG_sq z hz]; simp [G₀]
    have h1 := hu_bd z hz
    have h2 := hu_bd (conj z) hcz
    constructor
    · have : ((2 * C_T)⁻¹) ^ 2 ≤ ‖G z‖ ^ 2 := by
        rw [hsq, sq]; exact mul_le_mul h1.1 h2.1 (inv_nonneg.mpr (by positivity)) (norm_nonneg _)
      nlinarith [norm_nonneg (G z), inv_pos.mpr (by positivity : 0 < 2 * C_T)]
    · have : ‖G z‖ ^ 2 ≤ (2 * C_T) ^ 2 := by
        rw [hsq, sq]; exact mul_le_mul h1.2 h2.2 (norm_nonneg _) (by positivity)
      nlinarith [norm_nonneg (G z)]
  have hG_real_pos : ∀ x : ℝ, x ∈ Ioo (-r₀) r₀ → 0 < (G (x : ℂ)).re ∧ (G (x : ℂ)).im = 0 := by
    intro x hx
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) r₀ := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.mpr hx
    have hsym_x := hlam_sym (x : ℂ) hx_ball
    rw [Complex.conj_ofReal] at hsym_x
    have him0 : (lam (x : ℂ)).im = 0 := by
      have := congrArg Complex.im hsym_x; simp at this; linarith
    have hlam_eq : lam (x : ℂ) = ((lam (x : ℂ)).re : ℂ) := Complex.ext rfl (by simp [him0])
    dsimp only [G]
    rw [hlam_eq, show (((lam (x : ℂ)).re : ℂ) / 2) = (((lam (x : ℂ)).re / 2 : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Real.exp_pos _, rfl⟩
  -- Step 4: Principal logarithm `L = log(f₁ / u)` and symmetrization `ℓ₀` on `U`.
  let U : Set ℂ := {z ∈ ball (0 : ℂ) r₀ | ‖f₂ z‖ < η}
  have hU_open : IsOpen U :=
    ((hdiff₂.mono (ball_subset_ball hr₀_ltR.le)).continuousOn.norm).isOpen_inter_preimage
      isOpen_ball isOpen_Iio
  have hU_sym : ∀ z ∈ U, conj z ∈ U := fun z hz ↦ by
    refine ⟨hball_sym z hz.1, ?_⟩
    have := hsym₂ z (ball_subset_ball hr₀_ltR.le hz.1)
    rw [← Complex.norm_conj (f₂ (conj z)), this]
    exact hz.2
  have hrat_close : ∀ z ∈ U, ‖f₁ z / u z - 1‖ ≤ 1 / 4 := fun z hz ↦ by
    have hu_ne : u z ≠ 0 :=
      norm_pos_iff.mp ((inv_pos.mpr (by positivity)).trans_le (hu_bd z hz.1).1)
    have hsub : f₁ z / u z - 1 = -(h_sol z * f₂ z) / u z := by
      field_simp [hu_ne]; linear_combination hbez z hz.1
    rw [hsub, norm_div, norm_neg, norm_mul]
    have hη_le : η ≤ 1 / (8 * C_T ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hnum : ‖h_sol z‖ * ‖f₂ z‖ ≤ C_T * η :=
      mul_le_mul (hh_bd z hz.1) hz.2.le (norm_nonneg _) hCT_pos.le
    have hden : (2 * C_T)⁻¹ ≤ ‖u z‖ := (hu_bd z hz.1).1
    calc ‖h_sol z‖ * ‖f₂ z‖ / ‖u z‖
        ≤ (C_T * η) / (2 * C_T)⁻¹ :=
          div_le_div₀ (by positivity) hnum (inv_pos.mpr (by positivity)) hden
      _ = 2 * C_T ^ 2 * η := by field_simp
      _ ≤ 2 * C_T ^ 2 * (1 / (8 * C_T ^ 2)) :=
          mul_le_mul_of_nonneg_left hη_le (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hrat_slit : ∀ z ∈ U, f₁ z / u z ∈ Complex.slitPlane := fun z hz ↦ by
    have hlt : ‖1 - f₁ z / u z‖ < 1 := by
      rw [norm_sub_rev]; exact (hrat_close z hz).trans_lt (by norm_num)
    simpa [sub_sub_cancel] using one_sub_mem_slitPlane hlt
  let L : ℂ → ℂ := fun z ↦ Complex.log (f₁ z / u z)
  have hL_diff : DifferentiableOn ℂ L U := fun z hz ↦ by
    have hf₁_at : DifferentiableAt ℂ f₁ z :=
      hdiff₁.differentiableAt (isOpen_ball.mem_nhds (ball_subset_ball hr₀_ltR.le hz.1))
    have hu_at : DifferentiableAt ℂ u z := hu_diff.differentiableAt (isOpen_ball.mem_nhds hz.1)
    have hu_ne : u z ≠ 0 :=
      norm_pos_iff.mp ((inv_pos.mpr (by positivity)).trans_le (hu_bd z hz.1).1)
    exact ((Complex.hasDerivAt_log (hrat_slit z hz)).differentiableAt.comp z
      (hf₁_at.div hu_at hu_ne)).differentiableWithinAt
  have hL_bd : ∀ z ∈ U, ‖L z‖ ≤ Real.log 2 + Real.pi / 2 := fun z hz ↦ by
    have hcl := hrat_close z hz
    have hnorm_lo : 1 / 2 ≤ ‖f₁ z / u z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖f₁ z / u z‖ ≤ ‖f₁ z / u z - 1‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le 1 (f₁ z / u z)
      rw [norm_one] at htri; linarith
    have hnorm_hi : ‖f₁ z / u z‖ ≤ 2 := by
      have htri : ‖f₁ z / u z‖ - ‖(1 : ℂ)‖ ≤ ‖f₁ z / u z - 1‖ := norm_sub_norm_le _ _
      rw [norm_one] at htri; linarith
    have hre_pos : 0 < (f₁ z / u z).re := by
      have := (Complex.abs_re_le_norm (f₁ z / u z - 1)).trans hcl
      rw [Complex.sub_re, Complex.one_re] at this
      linarith [(abs_le.mp this).1]
    have hre_log : |(L z).re| ≤ Real.log 2 := by
      dsimp only [L]
      rw [Complex.log_re, abs_le]
      constructor
      · rw [show -Real.log 2 = Real.log (1 / 2) by rw [one_div, Real.log_inv]]
        exact Real.log_le_log (by norm_num) hnorm_lo
      · exact Real.log_le_log (by linarith) hnorm_hi
    have him_log : |(L z).im| ≤ Real.pi / 2 := by
      dsimp only [L]
      rw [Complex.log_im]
      exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)).le
    calc ‖L z‖ ≤ |(L z).re| + |(L z).im| := Complex.norm_le_abs_re_add_abs_im (L z)
      _ ≤ Real.log 2 + Real.pi / 2 := add_le_add hre_log him_log
  let ℓ₀ : ℂ → ℂ := fun z ↦ (L z + conj (L (conj z))) / 2
  have hℓ₀_diff : DifferentiableOn ℂ ℓ₀ U :=
    (hL_diff.add (differentiableOn_schwarzRefl hU_open hU_sym hL_diff)).div_const 2
  have hℓ₀_sym : ∀ z ∈ U, conj (ℓ₀ (conj z)) = ℓ₀ z := fun z _ ↦ by
    simp only [ℓ₀, map_div₀, map_add, map_ofNat, Complex.conj_conj, add_comm]
  have hℓ₀_bd : ∀ z ∈ U, ‖ℓ₀ z‖ ≤ Real.log 2 + Real.pi / 2 := fun z hz ↦ by
    dsimp only [ℓ₀]
    rw [norm_div, Complex.norm_ofNat]
    have htri := norm_add_le (L z) (conj (L (conj z)))
    rw [Complex.norm_conj] at htri
    linarith [hL_bd z hz, hL_bd (conj z) (hU_sym z hz)]
  -- Step 5: Sign-correct `ℓ₀` by `±iπ` on `{q = -1}` using Wick's real-axis sign condition!
  let q : ℂ → ℂ := fun z ↦ (f₁ z / G z) * cexp (-ℓ₀ z)
  have hq_sq : ∀ z ∈ U, q z ^ 2 = 1 := fun z hz ↦ by
    have hcz : conj z ∈ U := hU_sym z hz
    have hne1 : f₁ z / u z ≠ 0 := by
      have hcl := hrat_close z hz
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hcl; linarith
    have hne2 : f₁ (conj z) / u (conj z) ≠ 0 := by
      have hcl := hrat_close (conj z) hcz
      intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hcl; linarith
    have hexp2 : cexp (2 * ℓ₀ z) = (f₁ z / G z) ^ 2 := by
      have h2 : 2 * ℓ₀ z = L z + conj (L (conj z)) := by dsimp [ℓ₀]; ring
      rw [h2, Complex.exp_add, Complex.exp_conj, Complex.exp_log hne1, Complex.exp_log hne2,
        map_div₀, hsym₁ z (ball_subset_ball hr₀_ltR.le hz.1), div_mul_div_comm, ← sq,
        div_pow, hG_sq z hz.1]
    have hG_ne : G z ≠ 0 :=
      norm_pos_iff.mp ((inv_pos.mpr (by positivity)).trans_le (hG_bd_r₀ z hz.1).1)
    have hf1_ne : f₁ z ≠ 0 := by
      intro h0; exact hne1 (by simp [h0])
    dsimp only [q]
    rw [mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_neg, Complex.exp_neg, hexp2,
      mul_inv_cancel₀ (pow_ne_zero 2 (div_ne_zero hf1_ne hG_ne))]
  have hq_pm : ∀ z ∈ U, q z = 1 ∨ q z = -1 := fun z hz ↦
    sq_eq_one_iff.mp (hq_sq z hz)
  have hq_cont : ContinuousOn q U := by
    have hf₁_c : ContinuousOn f₁ U :=
      hdiff₁.continuousOn.mono fun z hz ↦ ball_subset_ball hr₀_ltR.le hz.1
    have hG_c : ContinuousOn G U := hG_diff.continuousOn.mono fun z hz ↦ hz.1
    have hG_ne : ∀ z ∈ U, G z ≠ 0 := fun z hz ↦
      norm_pos_iff.mp ((inv_pos.mpr (by positivity)).trans_le (hG_bd_r₀ z hz.1).1)
    exact (hf₁_c.div hG_c hG_ne).mul
      (Complex.continuous_exp.comp_continuousOn hℓ₀_diff.continuousOn.neg)
  have hq_sym : ∀ z ∈ U, conj (q (conj z)) = q z := fun z hz ↦ by
    dsimp only [q]
    rw [map_mul, map_div₀, hsym₁ z (ball_subset_ball hr₀_ltR.le hz.1), hG_sym z hz.1,
      ← Complex.exp_conj, map_neg, hℓ₀_sym z hz]
  have hq_real_one : ∀ z ∈ U, z.im = 0 → q z = 1 := fun z hz him0 ↦ by
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [him0])
    have hx_mem : z.re ∈ Ioo (-r₀) r₀ := by
      have h1 := mem_ball_zero_iff.mp hz.1
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs] at h1
      exact abs_lt.mp h1
    have hf₂_lt : ‖f₂ (z.re : ℂ)‖ < ε / 2 := by
      rw [← hz_eq]; exact hz.2.trans_le (min_le_left _ _)
    have hf₁_pos : 0 < (f₁ (z.re : ℂ)).re := hr₀_sign z.re hx_mem hf₂_lt
    have hf₁_im0 : (f₁ (z.re : ℂ)).im = 0 := by
      have hs := hsym₁ (z.re : ℂ) (ball_subset_ball hr₀_ltR.le (hz_eq ▸ hz.1))
      rw [Complex.conj_ofReal] at hs
      have := congrArg Complex.im hs; simp at this; linarith
    have hG_pos := hG_real_pos z.re hx_mem
    have hℓ₀_im0 : (ℓ₀ (z.re : ℂ)).im = 0 := by
      have hs := hℓ₀_sym (z.re : ℂ) (hz_eq ▸ hz)
      rw [Complex.conj_ofReal] at hs
      have := congrArg Complex.im hs; simp at this; linarith
    have hq_re_pos : 0 < (q z).re := by
      rw [hz_eq]
      have hf1_c : f₁ (z.re : ℂ) = ((f₁ (z.re : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hf₁_im0])
      have hG_c : G (z.re : ℂ) = ((G (z.re : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hG_pos.2])
      have hℓ_c : ℓ₀ (z.re : ℂ) = ((ℓ₀ (z.re : ℂ)).re : ℂ) := Complex.ext rfl (by simp [hℓ₀_im0])
      dsimp only [q]
      rw [hf1_c, hG_c, hℓ_c, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_pos (div_pos hf₁_pos hG_pos.1) (Real.exp_pos _)
    rcases hq_pm z hz with h1 | hm1
    · exact h1
    · rw [hm1, Complex.neg_re, Complex.one_re] at hq_re_pos; linarith
  -- Define `ℓ` on `U` by adding `±iπ` on `{q = -1} ∩ {±Im z > 0}`.
  let ℓ : ℂ → ℂ := fun z ↦
    if q z = 1 then ℓ₀ z else if 0 < z.im then ℓ₀ z + Complex.I * Real.pi else
      ℓ₀ z - Complex.I * Real.pi
  have hℓ_diff : DifferentiableOn ℂ ℓ U := by
    intro z hz
    have hopen_pos : IsOpen {w ∈ U | 0 < (q w).re} :=
      (Complex.continuous_re.comp_continuousOn hq_cont).isOpen_inter_preimage hU_open isOpen_Ioi
    have hopen_neg : IsOpen {w ∈ U | (q w).re < 0} :=
      (Complex.continuous_re.comp_continuousOn hq_cont).isOpen_inter_preimage hU_open isOpen_Iio
    rcases hq_pm z hz with hq1 | hqm1
    · have hz_mem : z ∈ {w ∈ U | 0 < (q w).re} := ⟨hz, by rw [hq1]; norm_num⟩
      have hev : ℓ =ᶠ[𝓝 z] ℓ₀ := by
        filter_upwards [hopen_pos.mem_nhds hz_mem] with w hw
        have hw1 : q w = 1 := (hq_pm w hw.1).resolve_right fun hm ↦ by
          have := hw.2; rw [hm] at this; norm_num at this
        simp [ℓ, hw1]
      exact ((hℓ₀_diff.differentiableAt (hU_open.mem_nhds hz)).congr_of_eventuallyEq
        hev).differentiableWithinAt
    · have him_ne : z.im ≠ 0 := fun h0 ↦ by
        have := hq_real_one z hz h0; rw [hqm1] at this; norm_num at this
      rcases lt_or_gt_of_ne him_ne with hneg | hpos
      · have hopen_lo : IsOpen ({w ∈ U | (q w).re < 0} ∩ {w : ℂ | w.im < 0}) :=
          hopen_neg.inter (isOpen_lt Complex.continuous_im continuous_const)
        have hev : ℓ =ᶠ[𝓝 z] fun w ↦ ℓ₀ w - Complex.I * Real.pi := by
          filter_upwards [hopen_lo.mem_nhds ⟨⟨hz, by rw [hqm1]; norm_num⟩, hneg⟩] with w hw
          have hwm1 : q w ≠ 1 := fun h1 ↦ by
            have := hw.1.2; rw [h1] at this; norm_num at this
          have hnot : ¬ 0 < w.im := not_lt.mpr hw.2.le
          simp [ℓ, hwm1, hnot]
        exact (((hℓ₀_diff.differentiableAt (hU_open.mem_nhds hz)).sub
          (differentiableAt_const _)).congr_of_eventuallyEq hev).differentiableWithinAt
      · have hopen_hi : IsOpen ({w ∈ U | (q w).re < 0} ∩ {w : ℂ | 0 < w.im}) :=
          hopen_neg.inter (isOpen_lt continuous_const Complex.continuous_im)
        have hev : ℓ =ᶠ[𝓝 z] fun w ↦ ℓ₀ w + Complex.I * Real.pi := by
          filter_upwards [hopen_hi.mem_nhds ⟨⟨hz, by rw [hqm1]; norm_num⟩, hpos⟩] with w hw
          have hwm1 : q w ≠ 1 := fun h1 ↦ by
            have := hw.1.2; rw [h1] at this; norm_num at this
          have hpos' : 0 < w.im := hw.2
          simp [ℓ, hwm1, hpos']
        exact (((hℓ₀_diff.differentiableAt (hU_open.mem_nhds hz)).add
          (differentiableAt_const _)).congr_of_eventuallyEq hev).differentiableWithinAt
  have hℓ_sym : ∀ z ∈ ball (0 : ℂ) r₀, ‖f₂ z‖ < η → conj (ℓ (conj z)) = ℓ z := by
    intro z hz hlt
    have hzU : z ∈ U := ⟨hz, hlt⟩
    have hqc : q (conj z) = q z := by
      rcases hq_pm z hzU with h1 | hm1
      · have := hq_sym z hzU; rw [h1] at this ⊢; simpa using congrArg conj this
      · have := hq_sym z hzU; rw [hm1] at this ⊢; simpa using congrArg conj this
    dsimp only [ℓ]
    rw [hqc]
    split_ifs with hq1 h1 h2
    · exact hℓ₀_sym z hzU
    · simp only [Complex.conj_im] at h1; linarith
    · simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, hℓ₀_sym z hzU]; ring
    · simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal, hℓ₀_sym z hzU]; ring
    · exfalso
      simp only [Complex.conj_im] at h1
      have him0 : z.im = 0 := by linarith
      exact hq1 (hq_real_one z hzU him0)
  have hℓ_exp : ∀ z ∈ ball (0 : ℂ) r₀, ‖f₂ z‖ < η → cexp (ℓ z) = f₁ z / G z := by
    intro z hz hlt
    have hzU : z ∈ U := ⟨hz, hlt⟩
    have hmul : (f₁ z / G z) = q z * cexp (ℓ₀ z) := by
      dsimp only [q]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [hmul]
    dsimp only [ℓ]
    rcases hq_pm z hzU with h1 | hm1
    · simp [h1]
    · rw [hm1]
      simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte]
      split_ifs
      · rw [Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
      · rw [Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]; ring
  have hℓ_bd : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f₂ z‖ < η → ‖ℓ z‖ ≤ M_log := fun z hz hlt ↦ by
    have hzU : z ∈ U := ⟨closedBall_subset_ball hr₀_gt1 hz, hlt⟩
    have h0 := hℓ₀_bd z hzU
    dsimp only [ℓ]
    split_ifs
    · exact h0.trans (by dsimp [M_log]; linarith [Real.pi_pos])
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      dsimp [M_log]; linarith
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      dsimp [M_log]; linarith
  -- Step 6: Invoke Theorem A (`hasBoundedUnitBezoutSolution_of_holo_log_approx`)!
  exact hasBoundedUnitBezoutSolution_of_holo_log_approx h hη_pos hη_lt (by linarith) hM_log_nn
    hr₀_gt1 hG_diff hG_sym (fun z hz ↦ hG_bd_r₀ z (closedBall_subset_ball hr₀_gt1 hz))
    hℓ_diff hℓ_sym hℓ_exp hℓ_bd


end Complex.WickSymmetrize
