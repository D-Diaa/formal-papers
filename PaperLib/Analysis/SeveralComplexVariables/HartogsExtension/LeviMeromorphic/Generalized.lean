/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Haar.Unique
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.NonVertical
import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.LeviMeromorphic.SlicePropagation

/-!
# Levi's Meromorphic Extension Theorem on Generalized Hartogs Figures

This module proves Levi's meromorphic extension theorem on generalized Hartogs figures in
`ℂ × (ℂ × E)` (`isMeromorphicExtOn_generalizedHartogsHull`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) by crossing the vertical bad locus
`B \ nonverticalGoodBase` using local coordinate shearing `(w₁, z') ↦ (w₁, z' + ε (w₁ - w₁₀) v)`
and reducing to non-vertical meromorphic extension and slice-propagation.

## Main results

* `PaperLib.SeveralComplexVariables.isMeromorphicExtOn_generalizedHartogsHull`:
  Levi's theorem on generalized Hartogs figures (`thm:levi-mero-generalized`).

## References

* E. E. Levi, *Studii sui punti singolari essenziali delle funzioni analitiche di due o più
  variabili complesse*, Ann. Mat. Pura Appl. (3) **17** (1910), 61–87.
* Y.-T. Siu, *Techniques of Extension of Analytic Objects*, Marcel Dekker, 1974.
* R. M. Range, *Holomorphic Functions and Integral Representations in Several Complex Variables*,
  Springer, 1986, `doi:10.1007/978-1-4757-1918-5`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology

namespace PaperLib.SeveralComplexVariables

/-! ### Private Helpers for Coordinate Shearing and Affine Pullbacks -/

section Helpers

private lemma not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro h
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hab] at h
  exact Cardinal.aleph0_lt_continuum.not_ge h

private lemma isOpen_annulus_prod_helper {E : Type*} [TopologicalSpace E]
    (c₂ : ℂ) (r₁ r₂ : ℝ) {U : Set (ℂ × E)} (hUo : IsOpen U) :
    IsOpen ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U) :=
  (isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm).prod hUo

private lemma isConnected_annulus_prod_helper {E : Type*} [TopologicalSpace E]
    (c₂ : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) {U : Set (ℂ × E)} (hUc : IsConnected U) :
    IsConnected ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ U) := by
  have hAnn_ne : {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂}.Nonempty := by
    refine ⟨c₂ + (((r₁ + r₂) / 2 : ℝ) : ℂ), ?_⟩
    rw [Set.mem_ofPred_eq, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  let φ : ℝ × ℝ → ℂ := fun p ↦ c₂ + (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ))
  have hφ_cont : Continuous φ :=
    continuous_const.add (Complex.continuous_ofReal.comp continuous_fst |>.mul
      (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_snd))))
  have himg : φ '' (Set.Ioo r₁ r₂ ×ˢ Set.univ) =
      {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} := by
    ext w
    simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true,
      Set.mem_ofPred_eq, φ]
    constructor
    · rintro ⟨⟨r, θ⟩, hr_mem, rfl⟩
      have hr_pos : 0 < r := hr₁.trans_lt hr_mem.1
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hr_mem
    · intro hw
      refine ⟨(‖w - c₂‖, Complex.arg (w - c₂)), hw, ?_⟩
      dsimp only
      rw [mul_comm Complex.I _, Complex.norm_mul_exp_arg_mul_I (w - c₂)]
      abel
  have hAnn_conn : IsConnected {w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} := by
    rw [← himg]
    exact (((convex_Ioo r₁ r₂).isConnected (Set.nonempty_Ioo.mpr hr)).prod
      isConnected_univ).image φ hφ_cont.continuousOn
  exact hAnn_conn.prod hUc

private lemma eqOn_sdiff_of_isOpen_of_interior_eq_empty {V : Type*} [PseudoMetricSpace V]
    {W S T : Set V} {f₁ f₂ : V → ℂ} (hWs : IsOpen (W \ S)) (hT_nd : interior T = ∅)
    (hf₁ : ContinuousOn f₁ (W \ S)) (hf₂ : ContinuousOn f₂ (W \ S))
    (heq : EqOn f₁ f₂ (W \ (S ∪ T))) :
    EqOn f₁ f₂ (W \ S) := by
  have hdense : W \ S ⊆ closure ((W \ S) \ T) :=
    subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWs hT_nd
  have heq' : EqOn f₁ f₂ ((W \ S) \ T) := fun z ⟨⟨hzW, hzS⟩, hzT⟩ ↦
    heq ⟨hzW, fun h ↦ h.elim hzS hzT⟩
  exact heq'.of_subset_closure hf₁ hf₂ Set.sdiff_subset hdense

private lemma isMeromorphicExtOn_inter_domain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : V → ℂ} {S U₁ U₂ : Set V}
    (hf : Complex.IsMeromorphicExtOn f S U₁) (hU₂ : IsOpen U₂) (hsub : U₂ ⊆ U₁) :
    Complex.IsMeromorphicExtOn f (S ∩ U₂) U₂ := by
  have h1 := hf.mono_domain hU₂ hsub
  refine ⟨h1.1.mono (fun _ hx ↦ ⟨hx.1, fun hs ↦ hx.2 ⟨hs, hx.1⟩⟩), fun p hp ↦ ?_⟩
  obtain ⟨_, r, hr, hball, g, h, hg, hh, hq, heq⟩ := h1.2 p hp
  exact ⟨hp, r, hr, hball, g, h, hg, hh, hq,
    fun z hz ↦ heq z ⟨hz.1, fun hs ↦ hz.2 ⟨hs, hball hz.1⟩⟩⟩
end Helpers

/-! ### Generalized Hartogs Figures: Local Sheared Extension and Main Theorem -/

section GeneralizedHartogsExtension

private lemma sheared_nonvertical_ball_of_regular_point {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {c₂ : ℂ} {r'₁ r'₂ : ℝ} {z'₀ z'₁ : ℂ × E} {η s : ℝ}
    (hr'₁_pos : 0 < r'₁) (hr'₁_r'₂ : r'₁ < r'₂) (hη : 0 < η)
    {S_loc : Set (ℂ × (ℂ × E))} {f_loc : ℂ × (ℂ × E) → ℂ}
    (hS_loc_closed : IsOpen
      (generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2)) \ S_loc))
    (hS_loc_nd : interior S_loc = ∅)
    (hf_loc_mero : Complex.IsMeromorphicExtOn f_loc S_loc
      (generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))))
    {ζ_star : ℂ} (hζ_ann : r'₁ < ‖ζ_star - c₂‖ ∧ ‖ζ_star - c₂‖ < r'₂)
    (hζ_hol : (ζ_star, z'₀) ∉ intrinsicSingularLocus f_loc
      (S_loc ∩ ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η))
      ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η)) :
    ∃ η' > 0, η' ≤ η ∧
      Metric.ball z'₀ η' ⊆
        nonverticalGoodBase f_loc S_loc c₂ r'₁ r'₂ (Metric.ball z'₀ η)
          (Metric.ball z'₁ (s / 2)) := by
  let H_loc := generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))
  let U_ann : Set (ℂ × (ℂ × E)) :=
    {w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η
  have hU_ann_o : IsOpen U_ann := isOpen_annulus_prod_helper c₂ r'₁ r'₂ isOpen_ball
  have hU_ann_sub_Hloc : U_ann ⊆ H_loc := by
    dsimp [H_loc]; rw [generalizedHartogsFigure_def]; exact Set.subset_union_right
  let U_w : Set ℂ := {w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂}
  have hUw_o : IsOpen U_w := isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm
  have hUw_c : IsPreconnected U_w := by
    have := isConnected_annulus_prod_helper c₂ hr'₁_pos.le hr'₁_r'₂
      ((convex_ball z'₀ η).isConnected (Metric.nonempty_ball.mpr hη))
    have himg : Prod.fst '' ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η) =
        U_w := by
      ext w₁
      simp only [Set.mem_image, Set.mem_prod, U_w]
      exact ⟨fun ⟨_, ⟨hq₁, _⟩, hqw⟩ ↦ hqw ▸ hq₁,
        fun hw₁ ↦ ⟨(w₁, z'₀), ⟨hw₁, Metric.mem_ball_self hη⟩, rfl⟩⟩
    rw [← himg]
    exact (this.image Prod.fst continuous_fst.continuousOn).isPreconnected
  have hf_loc_ann : Complex.IsMeromorphicExtOn f_loc (S_loc ∩ U_ann) U_ann :=
    isMeromorphicExtOn_inter_domain hf_loc_mero hU_ann_o hU_ann_sub_Hloc
  have hS_ann_closed' : IsOpen (U_ann \ (S_loc ∩ U_ann)) := by
    have heq : U_ann \ (S_loc ∩ U_ann) = U_ann ∩ (H_loc \ S_loc) := by
      ext q; simp only [Set.mem_sdiff, Set.mem_inter_iff]
      exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hU_ann_sub_Hloc hq, fun hs ↦ hn ⟨hs, hq⟩⟩,
        fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun h ↦ hn h.1⟩⟩
    rw [heq]; exact hU_ann_o.inter hS_loc_closed
  have hS_ann_nd' : interior (S_loc ∩ U_ann) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    hS_loc_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
  obtain ⟨_, hUw_disc, hUw_bad_count⟩ := exists_countable_singular_slice_of_isMeromorphicExtOn
    hUw_o hUw_c isOpen_ball (Metric.mem_ball_self hη) Set.inter_subset_right hS_ann_closed'
    hS_ann_nd' hf_loc_ann ⟨ζ_star, hζ_ann, hζ_hol⟩
  let U_hol : Set ℂ := {w₁ ∈ U_w | (w₁, z'₀) ∉ intrinsicSingularLocus f_loc (S_loc ∩ U_ann) U_ann}
  let R_bad_loc : Set ℝ := (fun w₁ : ℂ ↦ ‖w₁ - c₂‖) '' (U_w \ U_hol)
  have hR_bad_loc_count : R_bad_loc.Countable := hUw_bad_count.image _
  obtain ⟨ρ_loc, hρ_loc_Ioo, hρ_loc_not_bad⟩ : ∃ ρ ∈ Set.Ioo r'₁ r'₂, ρ ∉ R_bad_loc := by
    by_contra! hall
    exact not_countable_Ioo_real hr'₁_r'₂ (hR_bad_loc_count.mono hall)
  have hReg_loc_o : IsOpen (U_ann \ intrinsicSingularLocus f_loc (S_loc ∩ U_ann) U_ann) :=
    isOpen_sdiff_intrinsicSingularLocus f_loc (S_loc ∩ U_ann) U_ann
  have hsphere_sub_Reg : ∀ w ∈ Metric.sphere c₂ ρ_loc,
      ∃ r_w > 0, Metric.ball w r_w ⊆ U_w ∧ Metric.ball z'₀ r_w ⊆ Metric.ball z'₀ η ∧
        Metric.ball w r_w ×ˢ Metric.ball z'₀ r_w ⊆
          U_ann \ intrinsicSingularLocus f_loc (S_loc ∩ U_ann) U_ann := by
    intro w hw
    have hw_norm : ‖w - c₂‖ = ρ_loc := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
    have hw_Uw : w ∈ U_w := ⟨hw_norm ▸ hρ_loc_Ioo.1, hw_norm ▸ hρ_loc_Ioo.2⟩
    have hw_hol : w ∈ U_hol := by
      by_contra hnot
      exact hρ_loc_not_bad ⟨w, ⟨hw_Uw, hnot⟩, hw_norm⟩
    have hpt_reg : (w, z'₀) ∈ U_ann \ intrinsicSingularLocus f_loc (S_loc ∩ U_ann) U_ann :=
      ⟨⟨hw_Uw, Metric.mem_ball_self hη⟩, hw_hol.2⟩
    obtain ⟨r_w, hr_w, hr_w_sub⟩ := Metric.isOpen_iff.mp hReg_loc_o (w, z'₀) hpt_reg
    refine ⟨r_w, hr_w, ?_, ?_, ?_⟩
    · intro w₁ hw₁
      have hmem : (w₁, z'₀) ∈ Metric.ball (w, z'₀) r_w := by
        rw [← _root_.ball_prod_same]; exact ⟨hw₁, Metric.mem_ball_self hr_w⟩
      exact (hr_w_sub hmem).1.1
    · intro z'' hz''
      have hmem : (w, z'') ∈ Metric.ball (w, z'₀) r_w := by
        rw [← _root_.ball_prod_same]; exact ⟨Metric.mem_ball_self hr_w, hz''⟩
      exact (hr_w_sub hmem).1.2
    · intro q hq
      rw [_root_.ball_prod_same] at hq
      exact hr_w_sub hq
  choose rad_w hrad_pos _ hrad_η hrad_reg using hsphere_sub_Reg
  let K_sp : Set ℂ := Metric.sphere c₂ ρ_loc
  have hK_sp_cov : K_sp ⊆ ⋃ w : K_sp, Metric.ball w.1 (rad_w w.1 w.2) := fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hrad_pos w hw)⟩
  obtain ⟨t_sp, ht_sp⟩ := (isCompact_sphere c₂ ρ_loc).elim_finite_subcover
    (fun w : K_sp ↦ Metric.ball w.1 (rad_w w.1 w.2)) (fun _ ↦ isOpen_ball) hK_sp_cov
  have ht_sp_ne : t_sp.Nonempty := by
    have hsp_ne : K_sp.Nonempty := by
      refine ⟨c₂ + (ρ_loc : ℂ), ?_⟩
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hr'₁_pos.trans hρ_loc_Ioo.1).le]
    obtain ⟨w₀, hw₀⟩ := hsp_ne
    have hmem := ht_sp hw₀
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨i, hi, _⟩ := hmem
    exact ⟨i, hi⟩
  let U_sp : Set ℂ := ⋃ w ∈ t_sp, Metric.ball w.1 (rad_w w.1 w.2)
  have hU_sp_o : IsOpen U_sp := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hK_sp_sub_Usp : K_sp ⊆ U_sp := fun w hw ↦ by
    have h := ht_sp hw
    simp only [U_sp, Set.mem_iUnion, exists_prop] at h ⊢
    exact h
  let η' : ℝ := min η (t_sp.inf' ht_sp_ne fun w ↦ rad_w w.1 w.2)
  have hη' : 0 < η' := lt_min hη ((Finset.lt_inf'_iff ht_sp_ne).mpr fun w _ ↦ hrad_pos w.1 w.2)
  have hη'_le_η : η' ≤ η := min_le_left _ _
  let K_ann : Set ℂ := {w₁ : ℂ | r'₁ ≤ ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ ≤ r'₂} \ U_sp
  have hK_ann_comp : IsCompact K_ann := by
    have hcl : IsClosed {w₁ : ℂ | r'₁ ≤ ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ ≤ r'₂} :=
      isClosed_Icc.preimage (continuous_id.sub continuous_const).norm
    have hsub : {w₁ : ℂ | r'₁ ≤ ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ ≤ r'₂} ⊆ Metric.closedBall c₂ r'₂ :=
      fun _ hw ↦ Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hw.2)
    exact ((isCompact_closedBall c₂ r'₂).of_isClosed_subset hcl hsub).diff hU_sp_o
  obtain ⟨ε_loc, hε_loc, hε_loc_1, hε_loc_2, hAnn_sub_Usp⟩ :
      ∃ ε_loc > 0, r'₁ < ρ_loc - ε_loc ∧ ρ_loc + ε_loc < r'₂ ∧
        {w₁ : ℂ | ρ_loc - ε_loc < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < ρ_loc + ε_loc} ⊆ U_sp := by
    by_cases hne : K_ann.Nonempty
    · have hcont_d : Continuous (fun w₁ : ℂ ↦ abs (‖w₁ - c₂‖ - ρ_loc)) :=
        ((continuous_id.sub continuous_const).norm.sub continuous_const).abs
      obtain ⟨w_m, hw_m, hmin⟩ := hK_ann_comp.exists_isMinOn hne hcont_d.continuousOn
      have hpos_m : 0 < abs (‖w_m - c₂‖ - ρ_loc) := by
        refine abs_pos.mpr (sub_ne_zero.mpr fun heq ↦ hw_m.2 (hK_sp_sub_Usp ?_))
        simpa only [K_sp, Metric.mem_sphere, dist_eq_norm] using heq
      let ε_loc := min (min (ρ_loc - r'₁) (r'₂ - ρ_loc) / 2) (abs (‖w_m - c₂‖ - ρ_loc))
      have hε₁ : ε_loc ≤ (ρ_loc - r'₁) / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right
        (min_le_left _ _) (by norm_num))
      have hε₂ : ε_loc ≤ (r'₂ - ρ_loc) / 2 := (min_le_left _ _).trans (div_le_div_of_nonneg_right
        (min_le_right _ _) (by norm_num))
      refine ⟨ε_loc, lt_min (half_pos (lt_min (sub_pos.mpr hρ_loc_Ioo.1)
          (sub_pos.mpr hρ_loc_Ioo.2))) hpos_m,
        by linarith [hε₁, hρ_loc_Ioo.1], by linarith [hε₂, hρ_loc_Ioo.2], fun w₁ hw₁ ↦ ?_⟩
      have hw₁_r' : r'₁ ≤ ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ ≤ r'₂ :=
        ⟨by linarith [hw₁.1, hε₁, hρ_loc_Ioo.1], by linarith [hw₁.2, hε₂, hρ_loc_Ioo.2]⟩
      by_contra hnot
      have hle_m := hmin ⟨hw₁_r', hnot⟩
      have hlt_m : abs (‖w₁ - c₂‖ - ρ_loc) < abs (‖w_m - c₂‖ - ρ_loc) :=
        (abs_sub_lt_iff.mpr ⟨by linarith [hw₁.2], by linarith [hw₁.1]⟩).trans_le
          (min_le_right _ _)
      exact absurd hle_m hlt_m.not_ge
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      let ε_loc := min (ρ_loc - r'₁) (r'₂ - ρ_loc) / 2
      have hε₁ : ε_loc ≤ (ρ_loc - r'₁) / 2 := div_le_div_of_nonneg_right
        (min_le_left _ _) (by norm_num)
      have hε₂ : ε_loc ≤ (r'₂ - ρ_loc) / 2 := div_le_div_of_nonneg_right
        (min_le_right _ _) (by norm_num)
      refine ⟨ε_loc, half_pos (lt_min (sub_pos.mpr hρ_loc_Ioo.1) (sub_pos.mpr hρ_loc_Ioo.2)),
        by linarith [hε₁, hρ_loc_Ioo.1], by linarith [hε₂, hρ_loc_Ioo.2], fun w₁ hw₁ ↦ ?_⟩
      have hw₁_r' : r'₁ ≤ ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ ≤ r'₂ :=
        ⟨by linarith [hw₁.1, hε₁, hρ_loc_Ioo.1], by linarith [hw₁.2, hε₂, hρ_loc_Ioo.2]⟩
      by_contra hnot
      have hmem : w₁ ∈ K_ann := ⟨hw₁_r', hnot⟩
      rw [hne] at hmem
      exact hmem
  have hAnn_disj_Sig_loc :
      ({w₁ : ℂ | ρ_loc - ε_loc < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < ρ_loc + ε_loc} ×ˢ Metric.ball z'₀ η') ∩
        intrinsicSingularLocus f_loc S_loc H_loc = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro ⟨w₁, z''⟩ ⟨⟨hw₁, hz''⟩, hSig⟩
    rw [mem_intrinsicSingularLocus_iff] at hSig
    have hw₁_Usp := hAnn_sub_Usp hw₁
    simp only [U_sp, Set.mem_iUnion, exists_prop] at hw₁_Usp
    obtain ⟨w, hw_t, hw₁_ball⟩ := hw₁_Usp
    have hη'_le : η' ≤ rad_w w.1 w.2 :=
      (min_le_right _ _).trans (Finset.inf'_le (fun u ↦ rad_w u.1 u.2) hw_t)
    have hmem_reg := hrad_reg w.1 w.2 ⟨hw₁_ball, Metric.ball_subset_ball hη'_le hz''⟩
    have hnot_sig_ann := hmem_reg.2
    rw [mem_intrinsicSingularLocus_iff, not_and_or, not_not] at hnot_sig_ann
    have hreg_ann : (w₁, z'') ∈ regLocus f_loc (S_loc ∩ U_ann) U_ann :=
      hnot_sig_ann.resolve_left (not_not.mpr hmem_reg.1)
    rw [mem_regLocus_iff] at hreg_ann
    obtain ⟨_, W₀, hW₀_sub, hW₀_o, hpt_W₀, φ₀, hφ₀_an, hφ₀_eq⟩ := hreg_ann
    have hreg_loc : (w₁, z'') ∈ regLocus f_loc S_loc H_loc := by
      refine mem_regLocus_iff.mpr ⟨hU_ann_sub_Hloc hmem_reg.1, W₀,
        hW₀_sub.trans hU_ann_sub_Hloc, hW₀_o, hpt_W₀, φ₀, hφ₀_an, ?_⟩
      intro x ⟨hxW, hxS⟩
      exact hφ₀_eq ⟨hxW, fun h ↦ hxS h.1⟩
    exact hSig.2 hreg_loc
  refine ⟨η', hη', hη'_le_η, fun z'' hz'' ↦ ?_⟩
  rw [mem_nonverticalGoodBase_iff]
  exact ⟨Metric.ball_subset_ball hη'_le_η hz'', ρ_loc, hρ_loc_Ioo, ε_loc, hε_loc,
    Metric.ball z'₀ η', Metric.ball_subset_ball hη'_le_η, isOpen_ball, hz'', hε_loc_1, hε_loc_2,
    hAnn_disj_Sig_loc⟩

private lemma sheared_local_patch_from_good_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
    {μ : Measure (ℂ × (ℂ × E))} [μ.IsAddHaarMeasure]
    {B : Set (ℂ × E)} {c₂ : ℂ} {r₂ r'₁ r'₂ : ℝ}
    {S₀ : Set (ℂ × (ℂ × E))} {f : ℂ × (ℂ × E) → ℂ}
    {G_good : Set (ℂ × E)} {H_gen Sig₀ : Set (ℂ × (ℂ × E))} {f_reg : ℂ × (ℂ × E) → ℂ}
    (hG_open : IsOpen G_good) (hG_dense : B ⊆ closure G_good)
    (hSig₀_sub : Sig₀ ⊆ S₀) (hfreg_eq : EqOn f_reg f (H_gen \ S₀))
    (hS₀_closed : IsOpen (H_gen \ S₀)) (hS₀_nd : interior S₀ = ∅)
    {S' : Set (ℂ × (ℂ × E))} {f_ext : ℂ × (ℂ × E) → ℂ}
    (hS'_closed : IsOpen ((Metric.ball c₂ r₂ ×ˢ G_good) \ S')) (hS'_nd : interior S' = ∅)
    (hf_ext_mero : Complex.IsMeromorphicExtOn f_ext S' (Metric.ball c₂ r₂ ×ˢ G_good))
    (hf_ext_eq : EqOn f_ext f ((H_gen ∩ (Metric.ball c₂ r₂ ×ˢ G_good)) \ (S' ∪ S₀)))
    {p : ℂ × (ℂ × E)} {w₁₀ : ℂ} {z'₀ z'₁ : ℂ × E}
    (hw₁₀_ball : w₁₀ ∈ Metric.ball c₂ r₂) (hw₁₀_r'₂ : ‖w₁₀ - c₂‖ < r'₂)
    (hr'₁_pos : 0 < r'₁) (hr'₁_r'₂ : r'₁ < r'₂)
    {δ₂ η s η' : ℝ} (hη : 0 < η) (hs : 0 < s) (hη' : 0 < η')
    (hη'_le_η : η' ≤ η) (hη_lt_δ₂ : 2 * η ≤ δ₂)
    (h2η_sub_B : Metric.ball z'₀ δ₂ ⊆ B) (hη_sub_2η : Metric.ball z'₀ η ⊆ Metric.ball z'₀ δ₂)
    (hs_sub_η : Metric.ball z'₁ s ⊆ Metric.ball z'₀ η)
    (hz'₁_η : z'₁ ∈ Metric.ball z'₀ η)
    {φ_p : ℂ × E → ℂ} (hφ_an : AnalyticOnNhd ℂ φ_p (Metric.ball z'₀ δ₂))
    (hφz'₁ : φ_p z'₁ ≠ 0)
    (hφ_sub : (B \ G_good) ∩ Metric.ball z'₀ δ₂ ⊆ {z' ∈ Metric.ball z'₀ δ₂ | φ_p z' = 0})
    (T_lin : (ℂ × (ℂ × E)) ≃L[ℂ] (ℂ × (ℂ × E))) (c_T : ℂ × (ℂ × E))
    (hT_hull : MapsTo (fun q ↦ T_lin q + c_T) (Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₀ η)
      (Metric.ball c₂ r₂ ×ˢ Metric.ball z'₀ (2 * η)))
    (hT_ann_H : MapsTo (fun q ↦ T_lin q + c_T)
      ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η) H_gen)
    (hT_hit_p : T_lin (w₁₀, z'₀) + c_T = p)
    {S_loc : Set (ℂ × (ℂ × E))} {f_loc : ℂ × (ℂ × E) → ℂ}
    (hS_loc_sub :
      S_loc ⊆ generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2)))
    (hS_loc_closed : IsOpen
      (generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2)) \ S_loc))
    (hS_loc_nd : interior S_loc = ∅) (hS_loc_null : μ S_loc = 0)
    (hf_loc_mero : Complex.IsMeromorphicExtOn f_loc S_loc
      (generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))))
    (hf_loc_eq_ann : EqOn f_loc (f_reg ∘ fun q ↦ T_lin q + c_T)
      (({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η) \
        (((fun q ↦ T_lin q + c_T) ⁻¹' Sig₀) ∩
          ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η))))
    (hη'_sub_good : Metric.ball z'₀ η' ⊆
      nonverticalGoodBase f_loc S_loc c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))) :
    ∃ (V_p : Set (ℂ × (ℂ × E))) (S_p : Set (ℂ × (ℂ × E))) (f_p : ℂ × (ℂ × E) → ℂ),
      IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball c₂ r₂ ×ˢ B ∧
      S_p ⊆ V_p ∧ IsOpen (V_p \ S_p) ∧ interior S_p = ∅ ∧ μ S_p = 0 ∧
      Complex.IsMeromorphicExtOn f_p S_p V_p ∧
      EqOn f_p f_ext ((V_p ∩ (Metric.ball c₂ r₂ ×ˢ G_good)) \ (S_p ∪ S')) := by
  let Ω₀ := Metric.ball c₂ r₂ ×ˢ G_good
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.prod hG_open
  let T : ℂ × (ℂ × E) → ℂ × (ℂ × E) := fun q ↦ T_lin q + c_T
  let T_inv : ℂ × (ℂ × E) → ℂ × (ℂ × E) := fun q ↦ T_lin.symm q + (- T_lin.symm c_T)
  have hT_inv_cont : Continuous T_inv := T_lin.symm.continuous.add continuous_const
  have hT_inv_left : ∀ q, T_inv (T q) = q := fun q ↦ by
    dsimp [T, T_inv]; rw [map_add, T_lin.symm_apply_apply]; abel
  have hT_inv_right : ∀ q, T (T_inv q) = q := fun q ↦ by
    dsimp [T, T_inv]; rw [map_add, map_neg, T_lin.apply_symm_apply, T_lin.apply_symm_apply]; abel
  have hB₀_sub_loc : Metric.ball z'₁ (s / 2) ⊆ Metric.ball z'₀ η :=
    (Metric.ball_subset_ball (half_le_self hs.le)).trans hs_sub_η
  obtain ⟨_, _, _, _, _, S_loc_ext, f_loc_ext, _, hS_le_closed, hS_le_nd, hS_le_null,
      hf_le_mero, hf_le_eq⟩ :=
    nonvertical_meromorphicExtension_on_generalizedHartogsFigure
      isOpen_ball (Metric.nonempty_ball.mpr hη) (convex_ball _ _).isPreconnected
      isOpen_ball (Metric.nonempty_ball.mpr (half_pos hs)) hB₀_sub_loc
      hr'₁_pos hr'₁_r'₂ hS_loc_sub hS_loc_closed hS_loc_nd hS_loc_null hf_loc_mero
  let G_loc := nonverticalGoodBase f_loc S_loc c₂ r'₁ r'₂ (Metric.ball z'₀ η)
    (Metric.ball z'₁ (s / 2))
  let H_loc := generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))
  let U_ann : Set (ℂ × (ℂ × E)) :=
    {w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η
  let V_pre : Set (ℂ × (ℂ × E)) := Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₀ η'
  have hV_pre_o : IsOpen V_pre := isOpen_ball.prod isOpen_ball
  have hV_pre_sub : V_pre ⊆ Metric.ball c₂ r'₂ ×ˢ G_loc := Set.prod_mono Subset.rfl hη'_sub_good
  have hV_pre_conv : Convex ℝ V_pre := (convex_ball c₂ r'₂).prod (convex_ball z'₀ η')
  let V_p : Set (ℂ × (ℂ × E)) := T_inv ⁻¹' V_pre
  let S_p : Set (ℂ × (ℂ × E)) := (T_inv ⁻¹' S_loc_ext) ∩ V_p
  let f_p : ℂ × (ℂ × E) → ℂ := f_loc_ext ∘ T_inv
  have hVp_o : IsOpen V_p := hV_pre_o.preimage hT_inv_cont
  have hp_Vp : p ∈ V_p := by
    rw [Set.mem_preimage, ← hT_hit_p, hT_inv_left]
    exact ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hw₁₀_r'₂, Metric.mem_ball_self hη'⟩
  have hVp_sub : V_p ⊆ Metric.ball c₂ r₂ ×ˢ B := by
    intro q hq
    have h1 : T_inv q ∈ Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₀ η :=
      ⟨hq.1, Metric.ball_subset_ball hη'_le_η hq.2⟩
    have h2 := hT_hull h1
    change T (T_inv q) ∈ _ at h2
    rw [hT_inv_right q] at h2
    exact ⟨h2.1, h2η_sub_B (Metric.ball_subset_ball hη_lt_δ₂ h2.2)⟩
  have hSp_sub : S_p ⊆ V_p := Set.inter_subset_right
  have hSp_closed : IsOpen (V_p \ S_p) := by
    have heq : V_p \ S_p = V_p ∩ T_inv ⁻¹' ((Metric.ball c₂ r'₂ ×ˢ G_loc) \ S_loc_ext) := by
      ext q; simp only [S_p, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hV_pre_sub hq, fun hs ↦ hn ⟨hs, hq⟩⟩,
        fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun h ↦ hn h.1⟩⟩
    rw [heq]; exact hVp_o.inter (hS_le_closed.preimage hT_inv_cont)
  have hSp_nd : interior S_p = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have h0 : x ∈ interior (T_inv ⁻¹' S_loc_ext) := interior_mono Set.inter_subset_left hx
    exact absurd h0 <| by
      rw [interior_preimage_affine_eq_empty T_lin.symm (- T_lin.symm c_T) hS_le_nd]
      exact id
  have hSp_null : μ S_p = 0 :=
    measure_mono_null Set.inter_subset_left
      (measure_preimage_affine_eq_zero T_lin.symm (- T_lin.symm c_T) hS_le_null)
  have hfp_mero : Complex.IsMeromorphicExtOn f_p S_p V_p :=
    Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap hf_le_mero hVp_o
      (T_lin.symm : _ →L[ℂ] _) (- T_lin.symm c_T) T_lin.symm.toHomeomorph.isOpenMap
      (fun q hq ↦ hV_pre_sub hq) (fun q ⟨hq, hn⟩ ↦ ⟨hV_pre_sub hq, fun hs ↦ hn ⟨hs, hq⟩⟩)
  refine ⟨V_p, S_p, f_p, hVp_o, hp_Vp, hVp_sub, hSp_sub, hSp_closed, hSp_nd, hSp_null, hfp_mero, ?_⟩
  have hVp_conv : Convex ℝ V_p := by
    let T_aff : (ℂ × (ℂ × E)) →ᵃ[ℝ] (ℂ × (ℂ × E)) :=
      { toFun := T
        linear := (T_lin : _ →ₗ[ℂ] _).restrictScalars ℝ
        map_vadd' := fun q v ↦ by
          dsimp [T]; simp only [map_add]; abel }
    have himg : V_p = T_aff '' V_pre := by
      ext q
      simp only [V_p, Set.mem_preimage, Set.mem_image, T_aff, AffineMap.coe_mk]
      exact ⟨fun hq ↦ ⟨T_inv q, hq, hT_inv_right q⟩,
        fun ⟨y, hy, hyq⟩ ↦ by rw [← hyq, hT_inv_left]; exact hy⟩
    rw [himg]
    exact hV_pre_conv.affine_image T_aff
  have hVp_conn : IsConnected V_p := hVp_conv.isConnected ⟨p, hp_Vp⟩
  have hVp_inter_conn : IsConnected (V_p ∩ Ω₀) := by
    have heq : V_p ∩ Ω₀ = V_p \ (V_p \ Ω₀) := by ext x; simp
    rw [heq]
    refine isConnected_sdiff_of_local_analytic_zero hVp_o hVp_conn Set.sdiff_subset ?_ ?_
    · have heq2 : V_p \ (V_p \ Ω₀) = V_p ∩ Ω₀ := by ext x; simp
      rw [heq2]; exact hVp_o.inter hΩ₀_open
    · intro x hx
      obtain ⟨r_x, hr_x, hbx_sub⟩ := Metric.isOpen_iff.mp hVp_o x hx
      let Φ_x : ℂ × (ℂ × E) → ℂ := fun q ↦ φ_p q.2
      have hΦ_an : AnalyticOnNhd ℂ Φ_x (Metric.ball c₂ r₂ ×ˢ Metric.ball z'₀ δ₂) := fun q hq ↦
        (hφ_an q.2 hq.2).comp_of_eq
          (analyticAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ × E) (p := q)) rfl
      have hbx_sub_big : Metric.ball x r_x ⊆ Metric.ball c₂ r₂ ×ˢ Metric.ball z'₀ δ₂ := by
        intro q hq
        have h1 := hbx_sub hq
        have h2 := hT_hull ⟨h1.1, Metric.ball_subset_ball hη'_le_η h1.2⟩
        change T (T_inv q) ∈ _ at h2
        rw [hT_inv_right q] at h2
        exact ⟨h2.1, Metric.ball_subset_ball hη_lt_δ₂ h2.2⟩
      have hΦ_ne_big : ∃ q ∈ Metric.ball c₂ r₂ ×ˢ Metric.ball z'₀ δ₂, Φ_x q ≠ 0 :=
        ⟨(w₁₀, z'₁), ⟨hw₁₀_ball, hη_sub_2η hz'₁_η⟩, hφz'₁⟩
      have hΦ_ne_ball : ∃ q ∈ Metric.ball x r_x, Φ_x q ≠ 0 :=
        exists_ne_zero_of_isPreconnected hΦ_an
          ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
          hΦ_ne_big isOpen_ball (Metric.nonempty_ball.mpr hr_x) hbx_sub_big
      refine ⟨r_x, hr_x, hbx_sub, Φ_x, hΦ_an.mono hbx_sub_big, hΦ_ne_ball, ?_⟩
      rintro q ⟨⟨_, hq_not_Ω₀⟩, hq_ball⟩
      refine ⟨hq_ball, ?_⟩
      have hq_big := hbx_sub_big hq_ball
      have hq_not_good : q.2 ∉ G_good := fun hg ↦ hq_not_Ω₀ ⟨hq_big.1, hg⟩
      exact (hφ_sub ⟨⟨h2η_sub_B hq_big.2, hq_not_good⟩, hq_big.2⟩).2
  let A_pre : Set (ℂ × (ℂ × E)) :=
    {w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η'
  let W_p : Set (ℂ × (ℂ × E)) := (T_inv ⁻¹' A_pre) ∩ Ω₀
  have hA_pre_o : IsOpen A_pre := isOpen_annulus_prod_helper c₂ r'₁ r'₂ isOpen_ball
  have hA_pre_ne : A_pre.Nonempty :=
    (isConnected_annulus_prod_helper c₂ hr'₁_pos.le hr'₁_r'₂
      ((convex_ball z'₀ η').isConnected (Metric.nonempty_ball.mpr hη'))).nonempty
  have hA_pre_sub_V : A_pre ⊆ V_pre := fun ⟨w₁, z'⟩ ⟨hw₁, hz'⟩ ↦
    ⟨by simpa only [Metric.mem_ball, dist_eq_norm] using hw₁.2, hz'⟩
  have hA_pre_sub_Hloc : A_pre ⊆ H_loc := fun ⟨w₁, z'⟩ ⟨hw₁, hz'⟩ ↦
    Or.inr ⟨hw₁, Metric.ball_subset_ball hη'_le_η hz'⟩
  have hWp_o : IsOpen W_p := (hA_pre_o.preimage hT_inv_cont).inter hΩ₀_open
  have hWp_sub : W_p ⊆ V_p ∩ Ω₀ := fun q ⟨hqA, hqΩ⟩ ↦ ⟨hA_pre_sub_V hqA, hqΩ⟩
  have hWp_ne : W_p.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hA_pre_ne
    let q₀ := T y₀
    have hq₀_in : q₀ ∈ T_inv ⁻¹' A_pre := by rw [Set.mem_preimage, hT_inv_left]; exact hy₀
    have hq₀_sub : q₀ ∈ Metric.ball c₂ r₂ ×ˢ B := hVp_sub (hA_pre_sub_V hq₀_in)
    have hq₀_cl : q₀ ∈ closure Ω₀ := by
      rw [closure_prod_eq]
      exact ⟨subset_closure hq₀_sub.1, hG_dense hq₀_sub.2⟩
    exact _root_.mem_closure_iff_nhds.mp hq₀_cl (T_inv ⁻¹' A_pre)
      ((hA_pre_o.preimage hT_inv_cont).mem_nhds hq₀_in)
  have hf1_sub : Complex.IsMeromorphicExtOn f_p (S_p ∩ (V_p ∩ Ω₀)) (V_p ∩ Ω₀) :=
    isMeromorphicExtOn_inter_domain hfp_mero (hVp_o.inter hΩ₀_open) Set.inter_subset_left
  have hf2_sub : Complex.IsMeromorphicExtOn f_ext (S' ∩ (V_p ∩ Ω₀)) (V_p ∩ Ω₀) :=
    isMeromorphicExtOn_inter_domain hf_ext_mero (hVp_o.inter hΩ₀_open) Set.inter_subset_right
  have hSp_sub_closed : IsOpen ((V_p ∩ Ω₀) \ (S_p ∩ (V_p ∩ Ω₀))) := by
    have heq : (V_p ∩ Ω₀) \ (S_p ∩ (V_p ∩ Ω₀)) = (V_p \ S_p) ∩ Ω₀ := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [heq]; exact hSp_closed.inter hΩ₀_open
  have hS'_sub_closed : IsOpen ((V_p ∩ Ω₀) \ (S' ∩ (V_p ∩ Ω₀))) := by
    have heq : (V_p ∩ Ω₀) \ (S' ∩ (V_p ∩ Ω₀)) = V_p ∩ (Ω₀ \ S') := by
      ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto
    rw [heq]; exact hVp_o.inter hS'_closed
  have hSp_sub_nd : interior (S_p ∩ (V_p ∩ Ω₀)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hSp_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
  have hS'_sub_nd : interior (S' ∩ (V_p ∩ Ω₀)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hS'_nd.subset (interior_mono Set.inter_subset_left hx) |>.elim
  have heq_Wp : EqOn f_p f_ext (W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) := by
    have hWp_S_o : IsOpen (W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) := by
      have heq : W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀))) =
          W_p ∩ ((V_p \ S_p) ∩ (Ω₀ \ S')) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_or]
        exact ⟨fun ⟨hxW, h1, h2⟩ ↦ ⟨hxW, ⟨(hWp_sub hxW).1, fun hs ↦ h1 ⟨hs, hWp_sub hxW⟩⟩,
            ⟨(hWp_sub hxW).2, fun hs ↦ h2 ⟨hs, hWp_sub hxW⟩⟩⟩,
          fun ⟨hxW, ⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hxW, fun h ↦ h1 h.1, fun h ↦ h2 h.1⟩⟩
      rw [heq]; exact hWp_o.inter (hSp_closed.inter hS'_closed)
    have hWp_sub_H : W_p ⊆ H_gen := fun q ⟨hqA, _⟩ ↦
      hT_inv_right q ▸ hT_ann_H ⟨hqA.1, Metric.ball_subset_ball hη'_le_η hqA.2⟩
    have hWp_S0_o : IsOpen ((W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) \ S₀) := by
      have heq : (W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) \ S₀ =
          (W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) ∩ (H_gen \ S₀) := by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨hx, hn⟩ ↦ ⟨hx, hWp_sub_H hx.1, hn⟩, fun ⟨hx, _, hn⟩ ↦ ⟨hx, hn⟩⟩
      rw [heq]; exact hWp_S_o.inter hS₀_closed
    have hTinv_Sloc_nd : interior (T_inv ⁻¹' S_loc) = ∅ :=
      interior_preimage_affine_eq_empty T_lin.symm (- T_lin.symm c_T) hS_loc_nd
    have hdense_1 := subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWp_S0_o hTinv_Sloc_nd
    have hdense_2 := subset_closure_sdiff_of_isOpen_of_interior_eq_empty hWp_S_o hS₀_nd
    have h_eq_off : EqOn f_p f_ext
        (((W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) \ S₀) \ (T_inv ⁻¹' S_loc)) := by
      intro q ⟨⟨⟨hqW, hqn⟩, hqS₀⟩, hqSloc⟩
      have hqSp : T_inv q ∉ S_loc_ext := fun h ↦ hqn (Or.inl ⟨⟨h, hA_pre_sub_V hqW.1⟩, hWp_sub hqW⟩)
      have hqS' : q ∉ S' := fun h ↦ hqn (Or.inr ⟨h, hWp_sub hqW⟩)
      have hqUann : T_inv q ∈ U_ann := ⟨hqW.1.1, Metric.ball_subset_ball hη'_le_η hqW.1.2⟩
      have hqSann : T_inv q ∉ ((T ⁻¹' Sig₀) ∩ U_ann) := by
        rintro ⟨h1, _⟩
        rw [Set.mem_preimage, hT_inv_right] at h1
        exact hqS₀ (hSig₀_sub h1)
      have h1 : f_p q = f_loc (T_inv q) := hf_le_eq
        ⟨⟨hA_pre_sub_Hloc hqW.1, ⟨(hA_pre_sub_V hqW.1).1, hη'_sub_good hqW.1.2⟩⟩,
          fun h ↦ h.elim hqSp hqSloc⟩
      have h2 : f_loc (T_inv q) = f_reg (T (T_inv q)) := hf_loc_eq_ann ⟨hqUann, hqSann⟩
      have h3 : f_reg q = f q := hfreg_eq ⟨hWp_sub_H hqW, hqS₀⟩
      have h4 : f_ext q = f q := hf_ext_eq ⟨⟨hWp_sub_H hqW, hqW.2⟩, fun h ↦ h.elim hqS' hqS₀⟩
      change f_loc (T_inv q) = f_reg (T (T_inv q)) at h2
      rw [hT_inv_right] at h2
      exact h1.trans (h2.trans (h3.trans h4.symm))
    have hf1_cont : ContinuousOn f_p (W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) :=
      hfp_mero.analyticOnNhd.continuousOn.mono fun q ⟨hqW, hqn⟩ ↦
        ⟨(hWp_sub hqW).1, fun hs ↦ hqn (Or.inl ⟨hs, hWp_sub hqW⟩)⟩
    have hf2_cont : ContinuousOn f_ext (W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) :=
      hf_ext_mero.analyticOnNhd.continuousOn.mono fun q ⟨hqW, hqn⟩ ↦
        ⟨(hWp_sub hqW).2, fun hs ↦ hqn (Or.inr ⟨hs, hWp_sub hqW⟩)⟩
    have heq_noS0 : EqOn f_p f_ext ((W_p \ ((S_p ∩ (V_p ∩ Ω₀)) ∪ (S' ∩ (V_p ∩ Ω₀)))) \ S₀) :=
      h_eq_off.of_subset_closure (hf1_cont.mono Set.sdiff_subset) (hf2_cont.mono Set.sdiff_subset)
        Set.sdiff_subset hdense_1
    exact heq_noS0.of_subset_closure hf1_cont hf2_cont Set.sdiff_subset hdense_2
  have heq_all := eqOn_of_isMeromorphicExtOn_of_isConnected hVp_inter_conn.isPreconnected
    Set.inter_subset_right hSp_sub_closed hSp_sub_nd Set.inter_subset_right hS'_sub_closed
    hS'_sub_nd hf1_sub hf2_sub hWp_o hWp_ne hWp_sub heq_Wp
  intro q ⟨hqV, hqn⟩
  exact heq_all ⟨hqV, fun h ↦ hqn (h.elim (fun h1 ↦ Or.inl h1.1) (fun h2 ↦ Or.inr h2.1))⟩

private lemma sheared_local_glued_figure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
    {μ : Measure (ℂ × (ℂ × E))} [μ.IsAddHaarMeasure]
    {c₂ : ℂ} {r₂ r'₁ r'₂ : ℝ} {z'₀ z'₁ : ℂ × E} {η s : ℝ}
    {G_good : Set (ℂ × E)} {H_gen S₀ Sig₀ S' : Set (ℂ × (ℂ × E))}
    {f f_reg f_ext : ℂ × (ℂ × E) → ℂ}
    (hη : 0 < η) (hS₀_nd : interior S₀ = ∅)
    (hSig₀_eq : Sig₀ = intrinsicSingularLocus f S₀ H_gen)
    (hf_reg_eq : f_reg = regularize f S₀ H_gen)
    (hSig₀_closed : IsOpen (H_gen \ Sig₀)) (hSig₀_nd : interior Sig₀ = ∅)
    (hSig₀_null : μ Sig₀ = 0)
    (hfreg_mero : Complex.IsMeromorphicExtOn f_reg Sig₀ H_gen)
    (hfreg_eq : EqOn f_reg f (H_gen \ S₀))
    (hS'_closed : IsOpen ((Metric.ball c₂ r₂ ×ˢ G_good) \ S')) (hS'_nd : interior S' = ∅)
    (hS'_null : μ S' = 0)
    (hf_ext_mero : Complex.IsMeromorphicExtOn f_ext S' (Metric.ball c₂ r₂ ×ˢ G_good))
    (hf_ext_eq : EqOn f_ext f ((H_gen ∩ (Metric.ball c₂ r₂ ×ˢ G_good)) \ (S' ∪ S₀)))
    (T_lin : (ℂ × (ℂ × E)) ≃L[ℂ] (ℂ × (ℂ × E))) (c_T : ℂ × (ℂ × E))
    (hT_in_Ω₀ : MapsTo (fun q ↦ T_lin q + c_T) (Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₁ (s / 2))
      (Metric.ball c₂ r₂ ×ˢ G_good))
    (hT_ann_H : MapsTo (fun q ↦ T_lin q + c_T)
      ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η) H_gen)
    {ζ_star : ℂ} (hζ_ann : r'₁ < ‖ζ_star - c₂‖ ∧ ‖ζ_star - c₂‖ < r'₂)
    (hT_z0_not_Sig : T_lin (ζ_star, z'₀) + c_T ∉ Sig₀) :
    ∃ (S_loc : Set (ℂ × (ℂ × E))) (f_loc : ℂ × (ℂ × E) → ℂ),
      S_loc ⊆ generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2)) ∧
      IsOpen (generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2)) \
        S_loc) ∧
      interior S_loc = ∅ ∧ μ S_loc = 0 ∧
      Complex.IsMeromorphicExtOn f_loc S_loc
        (generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))) ∧
      EqOn f_loc (f_reg ∘ fun q ↦ T_lin q + c_T)
        (({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η) \
          (((fun q ↦ T_lin q + c_T) ⁻¹' Sig₀) ∩
            ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η))) ∧
      (ζ_star, z'₀) ∉ intrinsicSingularLocus f_loc
        (S_loc ∩ ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η))
        ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η) := by
  let Ω₀ := Metric.ball c₂ r₂ ×ˢ G_good
  let T : ℂ × (ℂ × E) → ℂ × (ℂ × E) := fun q ↦ T_lin q + c_T
  let H_loc := generalizedHartogsFigure c₂ r'₁ r'₂ (Metric.ball z'₀ η) (Metric.ball z'₁ (s / 2))
  let U_in : Set (ℂ × (ℂ × E)) := Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₁ (s / 2)
  let U_ann : Set (ℂ × (ℂ × E)) :=
    {w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η
  have hU_in_o : IsOpen U_in := isOpen_ball.prod isOpen_ball
  have hU_ann_o : IsOpen U_ann := isOpen_annulus_prod_helper c₂ r'₁ r'₂ isOpen_ball
  let S_in_loc : Set (ℂ × (ℂ × E)) := (T ⁻¹' S') ∩ U_in
  let S_ann_loc : Set (ℂ × (ℂ × E)) := (T ⁻¹' Sig₀) ∩ U_ann
  have hT_cont : Continuous T := T_lin.continuous.add continuous_const
  have hS_in_closed : IsOpen (U_in \ S_in_loc) := by
    have heq : U_in \ S_in_loc = U_in ∩ T ⁻¹' (Ω₀ \ S') := by
      ext q; simp only [S_in_loc, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hT_in_Ω₀ hq, fun hs ↦ hn ⟨hs, hq⟩⟩,
        fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun h ↦ hn h.1⟩⟩
    rw [heq]; exact hU_in_o.inter (hS'_closed.preimage hT_cont)
  have hS_ann_closed : IsOpen (U_ann \ S_ann_loc) := by
    have heq : U_ann \ S_ann_loc = U_ann ∩ T ⁻¹' (H_gen \ Sig₀) := by
      ext q; simp only [S_ann_loc, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hT_ann_H hq, fun hs ↦ hn ⟨hs, hq⟩⟩,
        fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun h ↦ hn h.1⟩⟩
    rw [heq]; exact hU_ann_o.inter (hSig₀_closed.preimage hT_cont)
  have hS_in_nd : interior S_in_loc = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have h0 : x ∈ interior (T ⁻¹' S') := interior_mono Set.inter_subset_left hx
    exact absurd h0 (by rw [interior_preimage_affine_eq_empty T_lin c_T hS'_nd]; exact id)
  have hS_ann_nd : interior S_ann_loc = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    have h0 : x ∈ interior (T ⁻¹' Sig₀) := interior_mono Set.inter_subset_left hx
    exact absurd h0 (by rw [interior_preimage_affine_eq_empty T_lin c_T hSig₀_nd]; exact id)
  have hS_in_null : μ S_in_loc = 0 :=
    measure_mono_null Set.inter_subset_left (measure_preimage_affine_eq_zero T_lin c_T hS'_null)
  have hS_ann_null : μ S_ann_loc = 0 :=
    measure_mono_null Set.inter_subset_left (measure_preimage_affine_eq_zero T_lin c_T hSig₀_null)
  have hf_in_mero : Complex.IsMeromorphicExtOn (f_ext ∘ T) S_in_loc U_in := by
    have h1 := Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap (S := S_in_loc) hf_ext_mero
      hU_in_o T_lin.toContinuousLinearMap c_T T_lin.toHomeomorph.isOpenMap
      (fun q hq ↦ by simpa only [ContinuousLinearEquiv.coe_coe] using hT_in_Ω₀ hq)
      (fun q ⟨hq, hns⟩ ↦ ⟨by simpa only [ContinuousLinearEquiv.coe_coe] using hT_in_Ω₀ hq,
        fun hs ↦ hns ⟨by simpa only [Set.mem_preimage, T, ContinuousLinearEquiv.coe_coe] using hs,
          hq⟩⟩)
    simpa only [T, Function.comp_def, ContinuousLinearEquiv.coe_coe] using h1
  have hf_ann_mero : Complex.IsMeromorphicExtOn (f_reg ∘ T) S_ann_loc U_ann := by
    have h1 := Complex.IsMeromorphicExtOn.comp_affine_of_isOpenMap (S := S_ann_loc) hfreg_mero
      hU_ann_o T_lin.toContinuousLinearMap c_T T_lin.toHomeomorph.isOpenMap
      (fun q hq ↦ by simpa only [ContinuousLinearEquiv.coe_coe] using hT_ann_H hq)
      (fun q ⟨hq, hns⟩ ↦ ⟨by simpa only [ContinuousLinearEquiv.coe_coe] using hT_ann_H hq,
        fun hs ↦ hns ⟨by simpa only [Set.mem_preimage, T, ContinuousLinearEquiv.coe_coe] using hs,
          hq⟩⟩)
    simpa only [T, Function.comp_def, ContinuousLinearEquiv.coe_coe] using h1
  have hcompat_loc : ∀ i j : Fin 2,
      EqOn (![f_ext ∘ T, f_reg ∘ T] i) (![f_ext ∘ T, f_reg ∘ T] j)
        ((![U_in, U_ann] i ∩ ![U_in, U_ann] j) \ (![S_in_loc, S_ann_loc] i ∪
          ![S_in_loc, S_ann_loc] j)) := by
    have heq_ov : EqOn (f_ext ∘ T) (f_reg ∘ T) ((U_in ∩ U_ann) \ (S_in_loc ∪ S_ann_loc)) := by
      intro q ⟨⟨hq_in, hq_ann⟩, hqn⟩
      have hW_o : IsOpen ((U_in ∩ U_ann) \ (S_in_loc ∪ S_ann_loc)) := by
        have heq : (U_in ∩ U_ann) \ (S_in_loc ∪ S_ann_loc) =
            (U_in \ S_in_loc) ∩ (U_ann \ S_ann_loc) := by
          ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, not_or]; tauto
        rw [heq]; exact hS_in_closed.inter hS_ann_closed
      have h_dense := subset_closure_sdiff_of_isOpen_of_interior_eq_empty hW_o
        (interior_preimage_affine_eq_empty T_lin c_T hS₀_nd)
      have h_eq_off : EqOn (f_ext ∘ T) (f_reg ∘ T)
          (((U_in ∩ U_ann) \ (S_in_loc ∪ S_ann_loc)) \ (T ⁻¹' S₀)) := by
        intro x ⟨⟨⟨hx_in, hx_ann⟩, hxn⟩, hxn0⟩
        have hxs0 : T x ∉ S₀ := fun h ↦ hxn0 h
        have hxS' : T x ∉ S' := fun h ↦ hxn (Or.inl ⟨h, hx_in⟩)
        have h1 := hf_ext_eq ⟨⟨hT_ann_H hx_ann, hT_in_Ω₀ hx_in⟩,
          fun h ↦ h.elim hxS' hxs0⟩
        have h2 := hfreg_eq ⟨hT_ann_H hx_ann, hxs0⟩
        exact h1.trans h2.symm
      have hf1_cont : ContinuousOn (f_ext ∘ T) ((U_in ∩ U_ann) \ (S_in_loc ∪ S_ann_loc)) :=
        hf_ext_mero.analyticOnNhd.continuousOn.comp hT_cont.continuousOn
          fun x ⟨⟨hx_in, _⟩, hxn⟩ ↦ ⟨hT_in_Ω₀ hx_in, fun h ↦ hxn (Or.inl ⟨h, hx_in⟩)⟩
      have hf2_cont : ContinuousOn (f_reg ∘ T) ((U_in ∩ U_ann) \ (S_in_loc ∪ S_ann_loc)) :=
        hfreg_mero.analyticOnNhd.continuousOn.comp hT_cont.continuousOn
          fun x ⟨⟨_, hx_ann⟩, hxn⟩ ↦ ⟨hT_ann_H hx_ann, fun h ↦ hxn (Or.inr ⟨h, hx_ann⟩)⟩
      exact h_eq_off.of_subset_closure hf1_cont hf2_cont Set.sdiff_subset h_dense
        ⟨⟨hq_in, hq_ann⟩, hqn⟩
    intro i j
    fin_cases i <;> fin_cases j
    · intro _ _; rfl
    · exact heq_ov
    · intro q ⟨hq, hn⟩; exact (heq_ov ⟨⟨hq.2, hq.1⟩, fun h ↦ hn (h.elim Or.inr Or.inl)⟩).symm
    · intro _ _; rfl
  obtain ⟨S_loc, f_loc, hS_loc_sub, hS_loc_closed, hS_loc_nd, hS_loc_null, hf_loc_mero,
      _, hf_loc_eq⟩ :=
    exists_isMeromorphicExtOn_iUnion_of_compatible
      (fun i ↦ match i with | ⟨0, _⟩ => hU_in_o | ⟨1, _⟩ => hU_ann_o)
      (fun i ↦ match i with | ⟨0, _⟩ => Set.inter_subset_right | ⟨1, _⟩ => Set.inter_subset_right)
      (fun i ↦ match i with | ⟨0, _⟩ => hS_in_closed | ⟨1, _⟩ => hS_ann_closed)
      (fun i ↦ match i with | ⟨0, _⟩ => hS_in_nd | ⟨1, _⟩ => hS_ann_nd)
      (fun i ↦ match i with | ⟨0, _⟩ => hS_in_null | ⟨1, _⟩ => hS_ann_null)
      (fun i ↦ match i with | ⟨0, _⟩ => hf_in_mero | ⟨1, _⟩ => hf_ann_mero)
      hcompat_loc
  have hUnion_loc : (⋃ i : Fin 2, ![U_in, U_ann] i) = H_loc := by
    ext q
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      H_loc, U_in, U_ann, mem_generalizedHartogsFigure_iff, Set.mem_prod]
    rfl
  rw [hUnion_loc] at hS_loc_sub hS_loc_closed hf_loc_mero
  have hU_ann_sub_Hloc : U_ann ⊆ H_loc := by
    dsimp [H_loc]; rw [generalizedHartogsFigure_def]; exact Set.subset_union_right
  have hf_loc_ann : Complex.IsMeromorphicExtOn f_loc (S_loc ∩ U_ann) U_ann :=
    isMeromorphicExtOn_inter_domain hf_loc_mero hU_ann_o hU_ann_sub_Hloc
  have hS_ann_closed' : IsOpen (U_ann \ (S_loc ∩ U_ann)) := by
    have heq : U_ann \ (S_loc ∩ U_ann) = U_ann ∩ (H_loc \ S_loc) := by
      ext q; simp only [Set.mem_sdiff, Set.mem_inter_iff]
      exact ⟨fun ⟨hq, hn⟩ ↦ ⟨hq, hU_ann_sub_Hloc hq, fun hs ↦ hn ⟨hs, hq⟩⟩,
        fun ⟨hq, _, hn⟩ ↦ ⟨hq, fun h ↦ hn h.1⟩⟩
    rw [heq]; exact hU_ann_o.inter hS_loc_closed
  have hζ_hol : (ζ_star, z'₀) ∉ intrinsicSingularLocus f_loc (S_loc ∩ U_ann) U_ann := by
    rw [mem_intrinsicSingularLocus_iff, not_and_or, not_not]
    refine Or.inr (mem_regLocus_iff.mpr ?_)
    have hT_z0_good : T (ζ_star, z'₀) ∈ H_gen \ Sig₀ :=
      ⟨hT_ann_H ⟨hζ_ann, Metric.mem_ball_self hη⟩, hT_z0_not_Sig⟩
    rw [hSig₀_eq, sdiff_intrinsicSingularLocus_eq_regLocus, mem_regLocus_iff] at hT_z0_good
    obtain ⟨_, W_raw, hW_raw_sub, hW_raw_o, hz_good_W, φ_good, hφ_good_an, hφ_good_eq⟩ :=
      hT_z0_good
    let W := U_ann ∩ T ⁻¹' W_raw
    have hWo : IsOpen W := hU_ann_o.inter (hW_raw_o.preimage hT_cont)
    have hζW : (ζ_star, z'₀) ∈ W := ⟨⟨hζ_ann, Metric.mem_ball_self hη⟩, hz_good_W⟩
    have hφ_eq_freg : EqOn φ_good f_reg W_raw := fun y hy ↦ by
      rw [hf_reg_eq]
      exact (regularize_eqOn_of_analyticOnNhd hS₀_nd hW_raw_sub hW_raw_o hφ_good_an
        hφ_good_eq hy).symm
    have hW_S_o : IsOpen (W \ (S_loc ∩ U_ann)) := by
      have heq : W \ (S_loc ∩ U_ann) = W ∩ (U_ann \ (S_loc ∩ U_ann)) := by
        ext q
        simp only [Set.mem_sdiff, Set.mem_inter_iff]
        exact ⟨fun ⟨hW, hn⟩ ↦ ⟨hW, hW.1, hn⟩, fun ⟨hW, _, hn⟩ ↦ ⟨hW, hn⟩⟩
      rw [heq]; exact hWo.inter hS_ann_closed'
    have hT_an : AnalyticOnNhd ℂ T W := fun q _ ↦
      (T_lin.toContinuousLinearMap.analyticAt q).add analyticAt_const
    refine ⟨⟨hζ_ann, Metric.mem_ball_self hη⟩, W, Set.inter_subset_left, hWo, hζW,
      φ_good ∘ T, hφ_good_an.comp hT_an (fun _ hx ↦ hx.2), ?_⟩
    refine eqOn_sdiff_of_isOpen_of_interior_eq_empty hW_S_o hS_ann_nd
      ((hφ_good_an.comp hT_an (fun _ hx ↦ hx.2)).continuousOn.mono Set.sdiff_subset)
      (hf_loc_ann.analyticOnNhd.continuousOn.mono (fun _ ⟨hxW, hxn⟩ ↦ ⟨hxW.1, hxn⟩)) ?_
    intro x ⟨hxW, hxn⟩
    have hx_not_ann : x ∉ S_ann_loc := fun h ↦ hxn (Or.inr h)
    have h1 : φ_good (T x) = f_reg (T x) := hφ_eq_freg hxW.2
    have h2 : f_loc x = f_reg (T x) := hf_loc_eq 1 ⟨hxW.1, hx_not_ann⟩
    exact h1.trans h2.symm
  exact ⟨S_loc, f_loc, hS_loc_sub, hS_loc_closed, hS_loc_nd, hS_loc_null, hf_loc_mero,
    fun q hq ↦ hf_loc_eq 1 hq, hζ_hol⟩

private lemma exists_local_sheared_extension {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
    {μ : Measure (ℂ × (ℂ × E))} [μ.IsAddHaarMeasure]
    {B B₀ : Set (ℂ × E)} {c₂ : ℂ} {r₁ r₂ : ℝ} {S₀ : Set (ℂ × (ℂ × E))} {f : ℂ × (ℂ × E) → ℂ}
    (_hBo : IsOpen B) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hS₀_closed : IsOpen (generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : μ S₀ = 0)
    (hf : Complex.IsMeromorphicExtOn f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀))
    (hE_loc : ∀ z'₀ ∈ B, ∃ δ > 0, Metric.ball z'₀ δ ⊆ B ∧ ∃ φ : ℂ × E → ℂ,
      AnalyticOnNhd ℂ φ (Metric.ball z'₀ δ) ∧ (∃ q ∈ Metric.ball z'₀ δ, φ q ≠ 0) ∧
      (B \ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀) ∩ Metric.ball z'₀ δ ⊆
        {z' ∈ Metric.ball z'₀ δ | φ z' = 0})
    (hG_dense : B ⊆ closure (nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀))
    {S' : Set (ℂ × (ℂ × E))} {f_ext : ℂ × (ℂ × E) → ℂ}
    (_hS'_sub : S' ⊆ Metric.ball c₂ r₂ ×ˢ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀)
    (hS'_closed : IsOpen ((Metric.ball c₂ r₂ ×ˢ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀) \ S'))
    (hS'_nd : interior S' = ∅) (hS'_null : μ S' = 0)
    (hf_ext_mero : Complex.IsMeromorphicExtOn f_ext S'
      (Metric.ball c₂ r₂ ×ˢ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀))
    (hf_ext_eq : EqOn f_ext f
      ((generalizedHartogsFigure c₂ r₁ r₂ B B₀ ∩
        (Metric.ball c₂ r₂ ×ˢ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀)) \ (S' ∪ S₀)))
    {p : ℂ × (ℂ × E)} (hp : p ∈ Metric.ball c₂ r₂ ×ˢ (B \ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀)) :
    ∃ (V_p : Set (ℂ × (ℂ × E))) (S_p : Set (ℂ × (ℂ × E))) (f_p : ℂ × (ℂ × E) → ℂ),
      IsOpen V_p ∧ p ∈ V_p ∧ V_p ⊆ Metric.ball c₂ r₂ ×ˢ B ∧
      S_p ⊆ V_p ∧ IsOpen (V_p \ S_p) ∧ interior S_p = ∅ ∧ μ S_p = 0 ∧
      Complex.IsMeromorphicExtOn f_p S_p V_p ∧
      EqOn f_p f_ext
        ((V_p ∩ (Metric.ball c₂ r₂ ×ˢ nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀)) \ (S_p ∪ S')) := by
  classical
  let H_gen := generalizedHartogsFigure c₂ r₁ r₂ B B₀
  let Sig₀ := intrinsicSingularLocus f S₀ H_gen
  let f_reg := regularize f S₀ H_gen
  let G_good := nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀
  let Ω₀ := Metric.ball c₂ r₂ ×ˢ G_good
  have hG_open : IsOpen G_good := isOpen_nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀
  have hSig₀_sub : Sig₀ ⊆ S₀ := intrinsicSingularLocus_subset hf hS₀_closed
  have hSig₀_closed : IsOpen (H_gen \ Sig₀) := isOpen_sdiff_intrinsicSingularLocus f S₀ H_gen
  have hSig₀_nd : interior Sig₀ = ∅ := interior_intrinsicSingularLocus hf hS₀_closed hS₀_nd
  have hSig₀_null : μ Sig₀ = 0 := measure_intrinsicSingularLocus hf hS₀_closed hS₀_null
  have hfreg_mero : Complex.IsMeromorphicExtOn f_reg Sig₀ H_gen :=
    isMeromorphicExtOn_regularize hf hS₀_nd
  have hfreg_eq : EqOn f_reg f (H_gen \ S₀) := regularize_eqOn_sdiff hf hS₀_closed hS₀_nd
  rcases hp with ⟨hp₁_ball, hp₂_B, _⟩
  let w₁₀ := p.1
  let z'₀ := p.2
  have hw₁₀_ball : ‖w₁₀ - c₂‖ < r₂ := by simpa only [Metric.mem_ball, dist_eq_norm] using hp₁_ball
  let r'₂ : ℝ := (max r₁ ‖w₁₀ - c₂‖ + r₂) / 2
  let r'₁ : ℝ := (r₁ + r'₂) / 2
  have hr₁_r'₂ : r₁ < r'₂ := by dsimp [r'₂]; linarith [le_max_left r₁ ‖w₁₀ - c₂‖]
  have hr'₂_r₂ : r'₂ < r₂ := by dsimp [r'₂]; linarith [max_lt hr₁₂ hw₁₀_ball]
  have hr₁_r'₁ : r₁ < r'₁ := by dsimp [r'₁]; linarith
  have hr'₁_r'₂ : r'₁ < r'₂ := by dsimp [r'₁]; linarith
  have hr'₁_pos : 0 < r'₁ := hr₁.trans hr₁_r'₁
  have hr'₂_pos : 0 < r'₂ := hr'₁_pos.trans hr'₁_r'₂
  have hw₁₀_r'₂ : ‖w₁₀ - c₂‖ < r'₂ := by
    dsimp [r'₂]; linarith [le_max_right r₁ ‖w₁₀ - c₂‖, max_lt hr₁₂ hw₁₀_ball]
  obtain ⟨δ₂, hδ₂, h2η_sub_B, φ_p, hφ_an, hφ_nz, hφ_sub⟩ := hE_loc z'₀ hp₂_B
  let η : ℝ := δ₂ / 2
  have hη : 0 < η := half_pos hδ₂
  have hη_sub_2η : Metric.ball z'₀ η ⊆ Metric.ball z'₀ δ₂ :=
    Metric.ball_subset_ball (by dsimp [η]; linarith)
  have hφ_ne_on_η : ∃ q ∈ Metric.ball z'₀ η, φ_p q ≠ 0 :=
    exists_ne_zero_of_isPreconnected hφ_an (convex_ball _ _).isPreconnected hφ_nz
      isOpen_ball (Metric.nonempty_ball.mpr hη) hη_sub_2η
  obtain ⟨z'₁, hz'₁_η, hφz'₁⟩ := hφ_ne_on_η
  have hφ_ev : ∀ᶠ z' in 𝓝 z'₁, z' ∈ Metric.ball z'₀ η ∧ φ_p z' ≠ 0 :=
    Filter.Eventually.and (isOpen_ball.mem_nhds hz'₁_η)
      ((hφ_an z'₁ (hη_sub_2η hz'₁_η)).continuousAt.eventually_ne hφz'₁)
  obtain ⟨s_raw, hs_raw, hs_prop⟩ := Metric.mem_nhds_iff.mp hφ_ev
  let s : ℝ := s_raw / 2
  have hs : 0 < s := half_pos hs_raw
  have hs_sub_η : Metric.ball z'₁ s ⊆ Metric.ball z'₀ η := fun _ hz ↦
    (hs_prop (Metric.ball_subset_ball (by dsimp [s]; linarith) hz)).1
  have hs_sub_G : Metric.ball z'₁ s ⊆ G_good := by
    intro z' hz'
    have hz'_prop := hs_prop (Metric.ball_subset_ball (by dsimp [s]; linarith) hz')
    have hz'_2η : z' ∈ Metric.ball z'₀ δ₂ := hη_sub_2η hz'_prop.1
    by_contra hnot
    exact hz'_prop.2 (hφ_sub ⟨⟨h2η_sub_B hz'_2η, hnot⟩, hz'_2η⟩).2
  let ε₀ : ℝ := min η (s / 2) / (4 * r'₂)
  have hε₀ : 0 < ε₀ := div_pos (lt_min hη (half_pos hs)) (mul_pos (by norm_num) hr'₂_pos)
  have h2r'₂_ε₀ : 2 * r'₂ * ε₀ < min η (s / 2) := by
    dsimp [ε₀]
    rw [show 2 * r'₂ * (min η (s / 2) / (4 * r'₂)) = min η (s / 2) / 2 by
      field_simp [hr'₂_pos.ne']; norm_num]
    linarith [lt_min hη (half_pos hs)]
  let a : ℝ := (r'₁ + r'₂) / 2
  have ha_mem : r'₁ < a ∧ a < r'₂ := ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have ha_pos : 0 < a := hr'₁_pos.trans ha_mem.1
  have htri : r'₁ < ‖(c₂ + (a : ℂ)) - w₁₀‖ ∨ r'₁ < ‖(c₂ - (a : ℂ)) - w₁₀‖ := by
    have hsum : 2 * a ≤ ‖(c₂ + (a : ℂ)) - w₁₀‖ + ‖(c₂ - (a : ℂ)) - w₁₀‖ := by
      have h1 : (2 * a : ℝ) = ‖((c₂ + (a : ℂ)) - w₁₀) - ((c₂ - (a : ℂ)) - w₁₀)‖ := by
        have hid : ((c₂ + (a : ℂ)) - w₁₀) - ((c₂ - (a : ℂ)) - w₁₀) = ((2 * a : ℝ) : ℂ) := by
          push_cast; ring
        rw [hid, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc 2 * a = ‖((c₂ + (a : ℂ)) - w₁₀) - ((c₂ - (a : ℂ)) - w₁₀)‖ := h1
        _ ≤ ‖(c₂ + (a : ℂ)) - w₁₀‖ + ‖(c₂ - (a : ℂ)) - w₁₀‖ := norm_sub_le _ _
    by_contra! hboth
    dsimp [a] at hsum
    linarith
  let ζ₀ : ℂ := if r'₁ < ‖(c₂ + (a : ℂ)) - w₁₀‖ then c₂ + (a : ℂ) else c₂ - (a : ℂ)
  have hζ₀_ann : r'₁ < ‖ζ₀ - c₂‖ ∧ ‖ζ₀ - c₂‖ < r'₂ := by
    dsimp only [ζ₀]
    split_ifs
    · simpa only [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        using ha_mem
    · simpa only [sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg ha_pos.le] using ha_mem
  have hζ₀_far : r'₁ < ‖ζ₀ - w₁₀‖ := by
    dsimp only [ζ₀]
    split_ifs with hplus
    · exact hplus
    · exact htri.resolve_left hplus
  have hU_ζ₀_open : IsOpen
      ({w : ℂ | r'₁ < ‖w - c₂‖ ∧ ‖w - c₂‖ < r'₂} ∩ {w : ℂ | r'₁ / 2 < ‖w - w₁₀‖}) :=
    (isOpen_Ioo.preimage (continuous_id.sub continuous_const).norm).inter
      (isOpen_Ioi.preimage (continuous_id.sub continuous_const).norm)
  obtain ⟨r_ζ, hr_ζ, hrζ_sub⟩ :=
    Metric.isOpen_iff.mp hU_ζ₀_open ζ₀ ⟨hζ₀_ann, (half_lt_self hr'₁_pos).trans hζ₀_far⟩
  let r_v : ℝ := (r'₁ / 2) * ε₀
  have hr_v : 0 < r_v := mul_pos (half_pos hr'₁_pos) hε₀
  have hrv_lt_η : r_v < η := by
    have h1 : (r'₁ / 2) * ε₀ ≤ 2 * r'₂ * ε₀ := by
      gcongr
      linarith [hr'₁_r'₂, hr'₂_pos]
    exact h1.trans_lt (h2r'₂_ε₀.trans_le (min_le_left _ _))
  let U_ζ : Set (ℂ × (ℂ × E)) := Metric.ball ζ₀ r_ζ ×ˢ Metric.ball z'₀ r_v
  have hU_ζ_open : IsOpen U_ζ := isOpen_ball.prod isOpen_ball
  have hU_ζ_ne : U_ζ.Nonempty :=
    (Metric.nonempty_ball.mpr hr_ζ).prod (Metric.nonempty_ball.mpr hr_v)
  have hU_ζ_sub_H : U_ζ ⊆ H_gen := by
    rintro ⟨w, z'⟩ ⟨hw, hz'⟩
    have hw_prop := hrζ_sub hw
    refine Or.inr ⟨⟨hr₁_r'₁.trans hw_prop.1.1, hw_prop.1.2.trans hr'₂_r₂⟩, ?_⟩
    exact h2η_sub_B (hη_sub_2η (Metric.ball_subset_ball hrv_lt_η.le hz'))
  have hU_ζ_not_sub : ¬ U_ζ ⊆ Sig₀ := by
    intro hsub
    obtain ⟨q₀, hq₀⟩ := hU_ζ_ne
    have : q₀ ∈ interior Sig₀ := interior_maximal hsub hU_ζ_open hq₀
    rwa [hSig₀_nd] at this
  obtain ⟨⟨ζ_star, z'_good⟩, h_uz, h_not_Sig⟩ := Set.not_subset.mp hU_ζ_not_sub
  have hζ_prop := hrζ_sub h_uz.1
  have hζ_ann : r'₁ < ‖ζ_star - c₂‖ ∧ ‖ζ_star - c₂‖ < r'₂ := hζ_prop.1
  have hζ_far : r'₁ / 2 < ‖ζ_star - w₁₀‖ := hζ_prop.2
  have hz'_good_rv : ‖z'_good - z'₀‖ < r_v := by
    simpa only [Metric.mem_ball, dist_eq_norm] using h_uz.2
  let ε : ℝ := if z'_good = z'₀ then 0 else ‖z'_good - z'₀‖ / ‖ζ_star - w₁₀‖
  let v : ℂ × E := if z'_good = z'₀ then ((1 : ℂ), (0 : E)) else
    (((‖ζ_star - w₁₀‖ : ℂ) / (ζ_star - w₁₀)) * ((‖z'_good - z'₀‖ : ℂ)⁻¹)) • (z'_good - z'₀)
  have hε_nonneg : 0 ≤ ε := by
    dsimp only [ε]
    split_ifs
    · exact le_rfl
    · positivity
  have hε_lt : ε < ε₀ := by
    dsimp only [ε]
    split_ifs
    · exact hε₀
    · rw [div_lt_iff₀ (by linarith)]
      refine hz'_good_rv.trans ?_
      dsimp [r_v]
      rw [mul_comm ε₀]
      exact mul_lt_mul_of_pos_right hζ_far hε₀
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    split_ifs with heq
    · simp [Prod.norm_def]
    · have hne_ζ : ζ_star - w₁₀ ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ_far; linarith
      have hne_z' : ‖z'_good - z'₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
      rw [norm_smul, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hne_ζ), one_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hne_z']
  have h_shear_hit : z'₀ + ((ε : ℂ) * (ζ_star - w₁₀)) • v = z'_good := by
    dsimp only [ε, v]
    split_ifs with heq
    · simp [heq]
    · have hne_ζ : (ζ_star - w₁₀ : ℂ) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hζ_far; linarith
      have hne_z' : (‖z'_good - z'₀‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq))
      rw [smul_smul]
      have hcoeff : (((‖z'_good - z'₀‖ / ‖ζ_star - w₁₀‖ : ℝ) : ℂ) * (ζ_star - w₁₀)) *
          (((‖ζ_star - w₁₀‖ : ℂ) / (ζ_star - w₁₀)) * (‖z'_good - z'₀‖ : ℂ)⁻¹) = 1 := by
        push_cast
        have hnz : (‖ζ_star - w₁₀‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne_ζ)
        field_simp [hne_ζ, hnz, hne_z']
      rw [hcoeff, one_smul, add_sub_cancel]
  have h2r'₂_ε : 2 * r'₂ * ε < min η (s / 2) := by
    calc 2 * r'₂ * ε ≤ 2 * r'₂ * ε₀ := by gcongr
      _ < min η (s / 2) := h2r'₂_ε₀
  let T_lin : (ℂ × (ℂ × E)) ≃L[ℂ] (ℂ × (ℂ × E)) :=
    { toFun := fun q ↦ (q.1, q.2 + ((ε : ℂ) * q.1) • v)
      invFun := fun q ↦ (q.1, q.2 - ((ε : ℂ) * q.1) • v)
      map_add' := fun ⟨w₁, z₁⟩ ⟨w₂, z₂⟩ ↦ by
        ext <;> simp [mul_add, add_smul, add_assoc, add_left_comm]
      map_smul' := fun c ⟨w₁, z₁⟩ ↦ Prod.ext rfl <| by
        change c • z₁ + ((ε : ℂ) * (c * w₁)) • v = c • (z₁ + ((ε : ℂ) * w₁) • v)
        rw [smul_add, smul_smul, mul_left_comm]
      left_inv := fun ⟨w₁, z₁⟩ ↦ by simp
      right_inv := fun ⟨w₁, z₁⟩ ↦ by simp
      continuous_toFun := continuous_fst.prodMk
        (continuous_snd.add ((continuous_const.mul continuous_fst).smul continuous_const))
      continuous_invFun := continuous_fst.prodMk
        (continuous_snd.sub ((continuous_const.mul continuous_fst).smul continuous_const)) }
  let c_T : ℂ × (ℂ × E) := (0, - (((ε : ℂ) * w₁₀) • v))
  let T : ℂ × (ℂ × E) → ℂ × (ℂ × E) := fun q ↦ T_lin q + c_T
  have hT_eq : ∀ w₁ z', T (w₁, z') = (w₁, z' + ((ε : ℂ) * (w₁ - w₁₀)) • v) := by
    intro w₁ z'
    dsimp [T, T_lin, c_T]
    refine Prod.ext (add_zero w₁) ?_
    simp only [mul_sub, sub_smul]
    abel
  have hT_shift_norm : ∀ {w₁ : ℂ}, w₁ ∈ Metric.ball c₂ r'₂ →
      ‖((ε : ℂ) * (w₁ - w₁₀)) • v‖ < min η (s / 2) := by
    intro w₁ hw₁
    have hw₁_r'₂ : ‖w₁ - c₂‖ < r'₂ := by simpa only [Metric.mem_ball, dist_eq_norm] using hw₁
    have hw_dist : ‖w₁ - w₁₀‖ < 2 * r'₂ := by
      calc ‖w₁ - w₁₀‖ = ‖(w₁ - c₂) - (w₁₀ - c₂)‖ := by ring_nf
        _ ≤ ‖w₁ - c₂‖ + ‖w₁₀ - c₂‖ := norm_sub_le _ _
        _ < r'₂ + r'₂ := add_lt_add hw₁_r'₂ hw₁₀_r'₂
        _ = 2 * r'₂ := by ring
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε_nonneg, hv_norm, mul_one]
    calc ε * ‖w₁ - w₁₀‖ ≤ ε * (2 * r'₂) := by gcongr
      _ = 2 * r'₂ * ε := by ring
      _ < min η (s / 2) := h2r'₂_ε
  have hT_ann : MapsTo T
      ({w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η)
      ({w₁ : ℂ | r₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r₂} ×ˢ Metric.ball z'₀ (2 * η)) := by
    rintro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    rw [hT_eq w₁ z']
    refine ⟨⟨hr₁_r'₁.trans hw₁.1, hw₁.2.trans hr'₂_r₂⟩, ?_⟩
    have hw₁_ball : w₁ ∈ Metric.ball c₂ r'₂ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hw₁.2
    have hshift := (hT_shift_norm hw₁_ball).trans_le (min_le_left _ _)
    rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢
    calc ‖z' + ((ε : ℂ) * (w₁ - w₁₀)) • v - z'₀‖
        = ‖(z' - z'₀) + ((ε : ℂ) * (w₁ - w₁₀)) • v‖ := by abel_nf
      _ ≤ ‖z' - z'₀‖ + ‖((ε : ℂ) * (w₁ - w₁₀)) • v‖ := norm_add_le _ _
      _ < η + η := add_lt_add hz' hshift
      _ = 2 * η := by ring
  have hT_in : MapsTo T
      (Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₁ (s / 2))
      (Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₁ s) := by
    rintro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    rw [hT_eq w₁ z']
    refine ⟨hw₁, ?_⟩
    have hshift := (hT_shift_norm hw₁).trans_le (min_le_right _ _)
    rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢
    calc ‖z' + ((ε : ℂ) * (w₁ - w₁₀)) • v - z'₁‖
        = ‖(z' - z'₁) + ((ε : ℂ) * (w₁ - w₁₀)) • v‖ := by abel_nf
      _ ≤ ‖z' - z'₁‖ + ‖((ε : ℂ) * (w₁ - w₁₀)) • v‖ := norm_add_le _ _
      _ < s / 2 + s / 2 := add_lt_add hz' hshift
      _ = s := add_halves s
  have hT_hull : MapsTo T
      (Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₀ η)
      (Metric.ball c₂ r₂ ×ˢ Metric.ball z'₀ (2 * η)) := by
    rintro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    rw [hT_eq w₁ z']
    refine ⟨Metric.ball_subset_ball hr'₂_r₂.le hw₁, ?_⟩
    have hshift := (hT_shift_norm hw₁).trans_le (min_le_left _ _)
    rw [Metric.mem_ball, dist_eq_norm] at hz' ⊢
    calc ‖z' + ((ε : ℂ) * (w₁ - w₁₀)) • v - z'₀‖
        = ‖(z' - z'₀) + ((ε : ℂ) * (w₁ - w₁₀)) • v‖ := by abel_nf
      _ ≤ ‖z' - z'₀‖ + ‖((ε : ℂ) * (w₁ - w₁₀)) • v‖ := norm_add_le _ _
      _ < η + η := add_lt_add hz' hshift
      _ = 2 * η := by ring
  have hT_hit_p : T (w₁₀, z'₀) = p := by rw [hT_eq w₁₀ z'₀]; simp [w₁₀, z'₀]
  have hT_hit_good : T (ζ_star, z'₀) = (ζ_star, z'_good) := by
    rw [hT_eq ζ_star z'₀, h_shear_hit]
  let U_in : Set (ℂ × (ℂ × E)) := Metric.ball c₂ r'₂ ×ˢ Metric.ball z'₁ (s / 2)
  let U_ann : Set (ℂ × (ℂ × E)) :=
    {w₁ : ℂ | r'₁ < ‖w₁ - c₂‖ ∧ ‖w₁ - c₂‖ < r'₂} ×ˢ Metric.ball z'₀ η
  have hT_in_Ω₀ : MapsTo T U_in Ω₀ := fun q hq ↦ by
    have h1 := hT_in hq
    exact ⟨Metric.ball_subset_ball hr'₂_r₂.le h1.1, hs_sub_G h1.2⟩
  have hT_ann_H : MapsTo T U_ann H_gen := fun q hq ↦ by
    have h1 := hT_ann hq
    refine Or.inr ⟨h1.1, h2η_sub_B (Metric.ball_subset_ball ?_ h1.2)⟩
    dsimp [η]; linarith
  have hT_z0_not_Sig : T (ζ_star, z'₀) ∉ Sig₀ := by rw [hT_hit_good]; exact h_not_Sig
  obtain ⟨S_loc, f_loc, hS_loc_sub, hS_loc_closed, hS_loc_nd, hS_loc_null, hf_loc_mero,
      hf_loc_eq_ann, hζ_hol⟩ :=
    sheared_local_glued_figure hη hS₀_nd rfl rfl hSig₀_closed hSig₀_nd hSig₀_null hfreg_mero
      hfreg_eq hS'_closed hS'_nd hS'_null hf_ext_mero hf_ext_eq T_lin c_T hT_in_Ω₀ hT_ann_H
      hζ_ann hT_z0_not_Sig
  obtain ⟨η', hη', hη'_le_η, hη'_sub_good⟩ :=
    sheared_nonvertical_ball_of_regular_point hr'₁_pos hr'₁_r'₂ hη
      hS_loc_closed hS_loc_nd hf_loc_mero hζ_ann hζ_hol
  exact sheared_local_patch_from_good_ball hG_open hG_dense hSig₀_sub hfreg_eq hS₀_closed hS₀_nd
    hS'_closed hS'_nd hf_ext_mero hf_ext_eq hp₁_ball hw₁₀_r'₂ hr'₁_pos hr'₁_r'₂
    hη hs hη' hη'_le_η (by dsimp [η]; linarith) h2η_sub_B hη_sub_2η hs_sub_η hz'₁_η
    hφ_an hφz'₁ hφ_sub T_lin c_T hT_hull hT_ann_H hT_hit_p hS_loc_sub hS_loc_closed
    hS_loc_nd hS_loc_null hf_loc_mero hf_loc_eq_ann hη'_sub_good

/-- **Levi's meromorphic extension theorem on generalized Hartogs figures
(`thm:levi-mero-generalized`)**: let `E` be a finite-dimensional complex normed space, `B ⊆ ℂ × E`
nonempty, connected, and open, `B₀ ⊆ B` nonempty and open, `c₂ : ℂ`, and `0 < r₁ < r₂`. Suppose
`f : ℂ × (ℂ × E) → ℂ` is meromorphic on `generalizedHartogsFigure c₂ r₁ r₂ B B₀` off a relatively
closed, nowhere-dense, Haar-null singular locus `S₀`. Then there exist a relatively closed,
nowhere-dense, Haar-null set `S ⊆ generalizedHartogsHull c₂ r₂ B` and a function
`f_ext : ℂ × (ℂ × E) → ℂ` meromorphic on `generalizedHartogsHull c₂ r₂ B` off `S` agreeing with
`f` on `generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ (S ∪ S₀)`. -/
theorem isMeromorphicExtOn_generalizedHartogsHull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace (ℂ × (ℂ × E))] [BorelSpace (ℂ × (ℂ × E))]
    {μ : Measure (ℂ × (ℂ × E))} [μ.IsAddHaarMeasure]
    {B B₀ : Set (ℂ × E)} {c₂ : ℂ} {r₁ r₂ : ℝ} {S₀ : Set (ℂ × (ℂ × E))} {f : ℂ × (ℂ × E) → ℂ}
    (hBo : IsOpen B) (hBne : B.Nonempty) (hBc : IsPreconnected B)
    (hB₀o : IsOpen B₀) (hB₀ne : B₀.Nonempty) (hB₀B : B₀ ⊆ B)
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hS₀_sub : S₀ ⊆ generalizedHartogsFigure c₂ r₁ r₂ B B₀)
    (hS₀_closed : IsOpen (generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ S₀))
    (hS₀_nd : interior S₀ = ∅) (hS₀_null : μ S₀ = 0)
    (hf : Complex.IsMeromorphicExtOn f S₀ (generalizedHartogsFigure c₂ r₁ r₂ B B₀)) :
    ∃ (S : Set (ℂ × (ℂ × E))) (f_ext : ℂ × (ℂ × E) → ℂ),
      S ⊆ generalizedHartogsHull c₂ r₂ B ∧
      IsOpen (generalizedHartogsHull c₂ r₂ B \ S) ∧
      interior S = ∅ ∧
      μ S = 0 ∧
      Complex.IsMeromorphicExtOn f_ext S (generalizedHartogsHull c₂ r₂ B) ∧
      EqOn f_ext f (generalizedHartogsFigure c₂ r₁ r₂ B B₀ \ (S ∪ S₀)) := by
  classical
  let H_gen := generalizedHartogsFigure c₂ r₁ r₂ B B₀
  let H_hat := generalizedHartogsHull c₂ r₂ B
  let G_good := nonverticalGoodBase f S₀ c₂ r₁ r₂ B B₀
  let Ω₀ := Metric.ball c₂ r₂ ×ˢ G_good
  obtain ⟨hG_open, hE_loc, _, hG_dense, _, S', f_ext, hS'_sub, hS'_closed, hS'_nd, hS'_null,
      hf_ext_mero, hf_ext_eq⟩ :=
    nonvertical_meromorphicExtension_on_generalizedHartogsFigure hBo hBne hBc hB₀o hB₀ne hB₀B
      hr₁ hr₁₂ hS₀_sub hS₀_closed hS₀_nd hS₀_null hf
  have hΩ₀_open : IsOpen Ω₀ := isOpen_ball.prod hG_open
  have hΩ₀_sub : Ω₀ ⊆ H_hat :=
    Set.prod_mono Subset.rfl (nonverticalGoodBase_subset f S₀ c₂ r₁ r₂ B B₀)
  have hΩ₀_dense : H_hat ⊆ closure Ω₀ := by
    rintro ⟨w₁, z'⟩ ⟨hw₁, hz'⟩
    rw [closure_prod_eq]
    exact ⟨subset_closure hw₁, hG_dense hz'⟩
  let Bad := Metric.ball c₂ r₂ ×ˢ (B \ G_good)
  have hloc : ∀ p : Bad, ∃ (V_p : Set (ℂ × (ℂ × E))) (S_p : Set (ℂ × (ℂ × E)))
      (f_p : ℂ × (ℂ × E) → ℂ),
      IsOpen V_p ∧ (p : ℂ × (ℂ × E)) ∈ V_p ∧ V_p ⊆ H_hat ∧
      S_p ⊆ V_p ∧ IsOpen (V_p \ S_p) ∧ interior S_p = ∅ ∧ μ S_p = 0 ∧
      Complex.IsMeromorphicExtOn f_p S_p V_p ∧
      EqOn f_p f_ext ((V_p ∩ Ω₀) \ (S_p ∪ S')) :=
    fun p ↦ exists_local_sheared_extension hBo hr₁ hr₁₂ hS₀_closed hS₀_nd hS₀_null hf hE_loc
      hG_dense hS'_sub hS'_closed hS'_nd hS'_null hf_ext_mero hf_ext_eq p.2
  let V_fam : Bad → Set (ℂ × (ℂ × E)) := fun p ↦ (hloc p).choose
  let S_fam : Bad → Set (ℂ × (ℂ × E)) := fun p ↦ (hloc p).choose_spec.choose
  let f_fam : Bad → ℂ × (ℂ × E) → ℂ := fun p ↦ (hloc p).choose_spec.choose_spec.choose
  have hfam_prop : ∀ p : Bad,
      IsOpen (V_fam p) ∧ (p : ℂ × (ℂ × E)) ∈ V_fam p ∧ V_fam p ⊆ H_hat ∧
      S_fam p ⊆ V_fam p ∧ IsOpen (V_fam p \ S_fam p) ∧ interior (S_fam p) = ∅ ∧
      μ (S_fam p) = 0 ∧ Complex.IsMeromorphicExtOn (f_fam p) (S_fam p) (V_fam p) ∧
      EqOn (f_fam p) f_ext ((V_fam p ∩ Ω₀) \ (S_fam p ∪ S')) :=
    fun p ↦ (hloc p).choose_spec.choose_spec.choose_spec
  let U_all : Option Bad → Set (ℂ × (ℂ × E))
    | none => Ω₀
    | some p => V_fam p
  let S_all_fam : Option Bad → Set (ℂ × (ℂ × E))
    | none => S'
    | some p => S_fam p
  let f_all_fam : Option Bad → ℂ × (ℂ × E) → ℂ
    | none => f_ext
    | some p => f_fam p
  have hUnion_eq : (⋃ i : Option Bad, U_all i) = H_hat := by
    apply Subset.antisymm
    · refine Set.iUnion_subset fun i ↦ ?_
      cases i with
      | none => exact hΩ₀_sub
      | some p => exact (hfam_prop p).2.2.1
    · intro q hq
      by_cases hqG : q.2 ∈ G_good
      · exact Set.mem_iUnion.mpr ⟨none, ⟨hq.1, hqG⟩⟩
      · exact Set.mem_iUnion.mpr ⟨some ⟨q, hq.1, hq.2, hqG⟩, (hfam_prop ⟨q, hq.1, hq.2, hqG⟩).2.1⟩
  have hU_o : ∀ i, IsOpen (U_all i) := by
    intro i; cases i with | none => exact hΩ₀_open | some p => exact (hfam_prop p).1
  have hS_sub : ∀ i, S_all_fam i ⊆ U_all i := by
    intro i; cases i with | none => exact hS'_sub | some p => exact (hfam_prop p).2.2.2.1
  have hS_closed : ∀ i, IsOpen (U_all i \ S_all_fam i) := by
    intro i; cases i with | none => exact hS'_closed | some p => exact (hfam_prop p).2.2.2.2.1
  have hS_nd : ∀ i, interior (S_all_fam i) = ∅ := by
    intro i; cases i with | none => exact hS'_nd | some p => exact (hfam_prop p).2.2.2.2.2.1
  have hS_null : ∀ i, μ (S_all_fam i) = 0 := by
    intro i; cases i with | none => exact hS'_null | some p => exact (hfam_prop p).2.2.2.2.2.2.1
  have hf_all : ∀ i, Complex.IsMeromorphicExtOn (f_all_fam i) (S_all_fam i) (U_all i) := by
    intro i
    cases i with
    | none => exact hf_ext_mero
    | some p => exact (hfam_prop p).2.2.2.2.2.2.2.1
  have hcompat : ∀ i j : Option Bad,
      EqOn (f_all_fam i) (f_all_fam j) ((U_all i ∩ U_all j) \ (S_all_fam i ∪ S_all_fam j)) := by
    intro i j q ⟨⟨hq_i, hq_j⟩, hqn⟩
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some p => exact ((hfam_prop p).2.2.2.2.2.2.2.2 ⟨⟨hq_j, hq_i⟩,
          fun h ↦ hqn (h.elim Or.inr Or.inl)⟩).symm
    | some p₁ =>
      cases j with
      | none => exact (hfam_prop p₁).2.2.2.2.2.2.2.2 ⟨⟨hq_i, hq_j⟩, hqn⟩
      | some p₂ =>
        have hW_o : IsOpen ((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) := by
          have heq : (V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂) =
              (V_fam p₁ \ S_fam p₁) ∩ (V_fam p₂ \ S_fam p₂) := by
            ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, not_or]; tauto
          rw [heq]; exact (hfam_prop p₁).2.2.2.2.1.inter (hfam_prop p₂).2.2.2.2.1
        have h_sub_hat : V_fam p₁ ∩ V_fam p₂ ⊆ H_hat :=
          Set.inter_subset_left.trans (hfam_prop p₁).2.2.1
        have h_dense_Ω₀ : (V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂) ⊆
            closure (((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) ∩ Ω₀) := by
          intro x ⟨hxV, hxS⟩
          rw [_root_.mem_closure_iff_nhds]
          intro t ht
          have ht' : t ∩ ((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) ∈ 𝓝 x :=
            Filter.inter_mem ht (hW_o.mem_nhds ⟨hxV, hxS⟩)
          obtain ⟨y, hy_t, hy_Ω⟩ :=
            _root_.mem_closure_iff_nhds.mp (hΩ₀_dense (h_sub_hat hxV)) _ ht'
          exact ⟨y, hy_t.1, hy_t.2, hy_Ω⟩
        have h_dense_S' : (((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) ∩ Ω₀) ⊆
            closure ((((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) ∩ Ω₀) \ S') :=
          subset_closure_sdiff_of_isOpen_of_interior_eq_empty (hW_o.inter hΩ₀_open) hS'_nd
        have h_dense_all : (V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂) ⊆
            closure ((((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) ∩ Ω₀) \ S') :=
          h_dense_Ω₀.trans (closure_minimal (h_dense_S'.trans Subset.rfl) isClosed_closure)
        have h_eq_off : EqOn (f_fam p₁) (f_fam p₂)
            ((((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) ∩ Ω₀) \ S') := by
          intro x ⟨⟨⟨⟨hx1, hx2⟩, hxn⟩, hxΩ⟩, hxS'⟩
          have h1 : f_fam p₁ x = f_ext x := (hfam_prop p₁).2.2.2.2.2.2.2.2
            ⟨⟨hx1, hxΩ⟩, fun h ↦ h.elim (fun h1 ↦ hxn (Or.inl h1)) hxS'⟩
          have h2 : f_fam p₂ x = f_ext x := (hfam_prop p₂).2.2.2.2.2.2.2.2
            ⟨⟨hx2, hxΩ⟩, fun h ↦ h.elim (fun h2 ↦ hxn (Or.inr h2)) hxS'⟩
          exact h1.trans h2.symm
        have hf1_cont : ContinuousOn (f_fam p₁)
            ((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) :=
          (hfam_prop p₁).2.2.2.2.2.2.2.1.analyticOnNhd.continuousOn.mono
            fun x ⟨hxV, hxn⟩ ↦ ⟨hxV.1, fun h ↦ hxn (Or.inl h)⟩
        have hf2_cont : ContinuousOn (f_fam p₂)
            ((V_fam p₁ ∩ V_fam p₂) \ (S_fam p₁ ∪ S_fam p₂)) :=
          (hfam_prop p₂).2.2.2.2.2.2.2.1.analyticOnNhd.continuousOn.mono
            fun x ⟨hxV, hxn⟩ ↦ ⟨hxV.2, fun h ↦ hxn (Or.inr h)⟩
        exact h_eq_off.of_subset_closure hf1_cont hf2_cont
          (Set.sdiff_subset.trans Set.inter_subset_left) h_dense_all ⟨⟨hq_i, hq_j⟩, hqn⟩
  obtain ⟨S, f_tilde, hS_sub_gl, hS_closed_gl, hS_nd_gl, hS_null_gl, hf_mero_gl, _, hf_eq_gl⟩ :=
    exists_isMeromorphicExtOn_iUnion_of_compatible hU_o hS_sub hS_closed hS_nd hS_null hf_all
      hcompat
  rw [hUnion_eq] at hS_sub_gl hS_closed_gl hf_mero_gl
  refine ⟨S, f_tilde, hS_sub_gl, hS_closed_gl, hS_nd_gl, hS_null_gl, hf_mero_gl, ?_⟩
  have hH_S_o : IsOpen (H_gen \ (S ∪ S₀)) := by
    have heq : H_gen \ (S ∪ S₀) =
        (H_gen \ S₀) ∩ (H_hat \ S) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, not_or]
      exact ⟨fun ⟨hxH, hns, hns0⟩ ↦ ⟨⟨hxH, hns0⟩,
          generalizedHartogsFigure_subset_generalizedHartogsHull hB₀B hxH, hns⟩,
        fun ⟨⟨hxH, hns0⟩, _, hns⟩ ↦ ⟨hxH, hns, hns0⟩⟩
    rw [heq]; exact hS₀_closed.inter hS_closed_gl
  have h_dense_Ω₀ : H_gen \ (S ∪ S₀) ⊆ closure ((H_gen \ (S ∪ S₀)) ∩ Ω₀) := by
    intro x ⟨hxH, hxn⟩
    rw [_root_.mem_closure_iff_nhds]
    intro t ht
    have ht' : t ∩ (H_gen \ (S ∪ S₀)) ∈ 𝓝 x := Filter.inter_mem ht (hH_S_o.mem_nhds ⟨hxH, hxn⟩)
    have hx_hat : x ∈ H_hat := generalizedHartogsFigure_subset_generalizedHartogsHull hB₀B hxH
    obtain ⟨y, hy_t, hy_Ω⟩ := _root_.mem_closure_iff_nhds.mp (hΩ₀_dense hx_hat) _ ht'
    exact ⟨y, hy_t.1, hy_t.2, hy_Ω⟩
  have h_dense_S' : (H_gen \ (S ∪ S₀)) ∩ Ω₀ ⊆ closure (((H_gen \ (S ∪ S₀)) ∩ Ω₀) \ S') :=
    subset_closure_sdiff_of_isOpen_of_interior_eq_empty (hH_S_o.inter hΩ₀_open) hS'_nd
  have h_dense : H_gen \ (S ∪ S₀) ⊆ closure (((H_gen \ (S ∪ S₀)) ∩ Ω₀) \ S') :=
    h_dense_Ω₀.trans (closure_minimal h_dense_S' isClosed_closure)
  have h_eq_off : EqOn f_tilde f (((H_gen \ (S ∪ S₀)) ∩ Ω₀) \ S') := by
    intro q ⟨⟨⟨hqH, hqn⟩, hqΩ⟩, hqS'⟩
    have h1 : f_tilde q = f_ext q := hf_eq_gl none ⟨hqΩ, hqS'⟩
    have h2 : f_ext q = f q :=
      hf_ext_eq ⟨⟨hqH, hqΩ⟩, fun h ↦ h.elim hqS' (fun h0 ↦ hqn (Or.inr h0))⟩
    exact h1.trans h2
  have hf1_cont : ContinuousOn f_tilde (H_gen \ (S ∪ S₀)) :=
    hf_mero_gl.analyticOnNhd.continuousOn.mono fun q ⟨hqH, hqn⟩ ↦
      ⟨generalizedHartogsFigure_subset_generalizedHartogsHull hB₀B hqH, fun hs ↦ hqn (Or.inl hs)⟩
  have hf2_cont : ContinuousOn f (H_gen \ (S ∪ S₀)) :=
    hf.analyticOnNhd.continuousOn.mono fun q ⟨hqH, hqn⟩ ↦ ⟨hqH, fun hs ↦ hqn (Or.inr hs)⟩
  exact h_eq_off.of_subset_closure hf1_cont hf2_cont
    (Set.sdiff_subset.trans Set.inter_subset_left) h_dense

end GeneralizedHartogsExtension

end PaperLib.SeveralComplexVariables
