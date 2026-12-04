/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Flow.ClosingLemma.FlowboxBump
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# $C^1$ continuous dependence of flows and differentials

This module establishes $C^1$ continuous dependence of global flows and their differentials in
chart coordinates (`exists_c1_perturbation_flow_mfderiv_close`) via Gronwall's inequality on the
trajectories and on the integral variational equation.
-/

public section

noncomputable section

open Bundle Filter Function Metric MeasureTheory Set Topology VectorField
open scoped ContDiff Interval Manifold NNReal

namespace Dynamics.ClosingLemma

section EuclideanVariational

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Exponential upper bound for `gronwallBound`: for nonnegative parameters,
`gronwallBound δ K ε x ≤ (δ + ε * x) * exp (K * x)`. -/
private lemma gronwallBound_le_mul_exp {δ K ε x : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε x ≤ (δ + ε * x) * Real.exp (K * x) := by
  by_cases hK0 : K = 0
  · subst hK0
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hsub : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have h2 : 1 - Real.exp (-(K * x)) ≤ K * x := by
        linarith [Real.add_one_le_exp (-(K * x))]
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (K * x)).le
      have hexp_mul : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith
    have hdiv : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      calc ε / K * (Real.exp (K * x) - 1)
          ≤ ε / K * (K * x * Real.exp (K * x)) :=
            mul_le_mul_of_nonneg_left hsub (div_nonneg hε hK)
        _ = ε * x * Real.exp (K * x) := by field_simp [hK0]
    linarith

/-- If a `C¹` family `F : ℝ → E → E` solves `∂_t F(t, ξ) = w(F(t, ξ))` on `Ioo a b ×ˢ V`
(`a < t₀ ≤ t₁ < b`, `V` open around `ξ₀`) with values in an open set `U` where `w` is `C¹`,
then `t ↦ fderiv ℝ (F t) ξ₀` is continuous on `[t₀, t₁]` and satisfies the variational ODE
`(D_t)' = (fderiv ℝ w (F t ξ₀)).comp D_t` for all `t ∈ [t₀, t₁]`. -/
private lemma hasDerivAt_fderiv_flow_coord
    {U V : Set E} {a b t₀ t₁ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V)
    (ha : a < t₀) (ht₀₁ : t₀ ≤ t₁) (hb : t₁ < b)
    {ξ₀ : E} (hξ₀ : ξ₀ ∈ V)
    {w : E → E} (hw : ContDiffOn ℝ 1 w U)
    {F : ℝ → E → E}
    (hF_c1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ F p.2 p.1) (V ×ˢ Ioo a b))
    (hF_mem : ∀ t ∈ Ioo a b, ∀ ξ ∈ V, F t ξ ∈ U)
    (hF_ode : ∀ t ∈ Ioo a b, ∀ ξ ∈ V, HasDerivAt (fun s ↦ F s ξ) (w (F t ξ)) t) :
    ContinuousOn (fun t ↦ fderiv ℝ (F t) ξ₀) (Icc t₀ t₁) ∧
      ∀ t ∈ Icc t₀ t₁,
        HasDerivAt (fun s ↦ fderiv ℝ (F s) ξ₀)
          ((fderiv ℝ w (F t ξ₀)).comp (fderiv ℝ (F t) ξ₀)) t := by
  let G : E → ℝ → E := fun ξ τ ↦ w (F τ ξ)
  have hVJ_open : IsOpen (V ×ˢ Ioo a b) := hV.prod isOpen_Ioo
  have hIcc_sub : Icc t₀ t₁ ⊆ Ioo a b := fun s hs ↦ ⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩
  have hG_c1 : ContDiffOn ℝ 1 G.uncurry (V ×ˢ Ioo a b) :=
    hw.comp hF_c1 fun p hp ↦ hF_mem p.2 hp.2 p.1 hp.1
  have hD_cont_J : ContinuousOn (fun t ↦ fderiv ℝ (F t) ξ₀) (Ioo a b) := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ (fun p : E × ℝ ↦ F p.2 p.1)) (V ×ˢ Ioo a b) :=
      hF_c1.continuousOn_fderiv_of_isOpen hVJ_open le_rfl
    have heq : ∀ t ∈ Ioo a b, fderiv ℝ (F t) ξ₀ =
        (fderiv ℝ (fun p : E × ℝ ↦ F p.2 p.1) (ξ₀, t)).comp (ContinuousLinearMap.inl ℝ E ℝ) := by
      intro t ht
      have hdiff : DifferentiableAt ℝ (fun p : E × ℝ ↦ F p.2 p.1) (ξ₀, t) :=
        ((hF_c1 _ ⟨hξ₀, ht⟩).differentiableWithinAt one_ne_zero).differentiableAt
          (hVJ_open.mem_nhds ⟨hξ₀, ht⟩)
      exact (hdiff.hasFDerivAt.comp ξ₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ξ₀ t)).fderiv
    refine ContinuousOn.congr ?_ heq
    have hpost : Continuous fun A : E × ℝ →L[ℝ] E ↦ A.comp (ContinuousLinearMap.inl ℝ E ℝ) :=
      (ContinuousLinearMap.compL ℝ E (E × ℝ) E).flip (ContinuousLinearMap.inl ℝ E ℝ) |>.continuous
    exact hpost.comp_continuousOn
      (hfderiv_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hξ₀, ht⟩)
  have h_int_formula : ∀ s ∈ Ioo a b,
      fderiv ℝ (F s) ξ₀ = fderiv ℝ (F t₀) ξ₀ +
        ∫ τ in t₀..s, (fderiv ℝ w (F τ ξ₀)).comp (fderiv ℝ (F τ) ξ₀) := by
    intro s hs
    have huIcc_sub : [[t₀, s]] ⊆ Ioo a b :=
      ordConnected_Ioo.uIcc_subset (hIcc_sub ⟨le_rfl, ht₀₁⟩) hs
    have hftc : ∀ ξ ∈ V, F s ξ - F t₀ ξ = ∫ τ in t₀..s, G ξ τ := fun ξ hξ ↦ by
      symm
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ hτ ↦ hF_ode τ (huIcc_sub hτ) ξ hξ) ?_
      have hcont_τ : ContinuousOn (G ξ) [[t₀, s]] :=
        (hG_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun τ hτ ↦ ⟨hξ, huIcc_sub hτ⟩)
      exact hcont_τ.intervalIntegrable
    have hF_diff : ∀ τ ∈ Ioo a b, DifferentiableAt ℝ (F τ) ξ₀ := fun τ hτ ↦ by
      have hdiff : DifferentiableAt ℝ (fun p : E × ℝ ↦ F p.2 p.1) (ξ₀, τ) :=
        ((hF_c1 _ ⟨hξ₀, hτ⟩).differentiableWithinAt one_ne_zero).differentiableAt
          (hVJ_open.mem_nhds ⟨hξ₀, hτ⟩)
      exact (hdiff.hasFDerivAt.comp ξ₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ξ₀ τ)).differentiableAt
    have hparam := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := volume) (f := G) (x₀ := ξ₀) (u := V) (a := t₀) (b := s)
      (hV.mem_nhds hξ₀) (hG_c1.mono (Set.prod_mono Subset.rfl huIcc_sub))
    have hlhs : HasFDerivAt (fun ξ ↦ F s ξ - F t₀ ξ)
        (fderiv ℝ (F s) ξ₀ - fderiv ℝ (F t₀) ξ₀) ξ₀ :=
      (hF_diff s hs).hasFDerivAt.sub (hF_diff t₀ (hIcc_sub ⟨le_rfl, ht₀₁⟩)).hasFDerivAt
    have hev : (fun ξ ↦ ∫ τ in t₀..s, G ξ τ) =ᶠ[𝓝 ξ₀] fun ξ ↦ F s ξ - F t₀ ξ := by
      filter_upwards [hV.mem_nhds hξ₀] with ξ hξ
      exact (hftc ξ hξ).symm
    have heq_fderiv : fderiv ℝ (F s) ξ₀ - fderiv ℝ (F t₀) ξ₀ =
        ∫ τ in t₀..s, fderiv ℝ (fun ξ ↦ G ξ τ) ξ₀ :=
      (hlhs.congr_of_eventuallyEq hev).unique hparam
    have hchain_int : ∫ τ in t₀..s, fderiv ℝ (fun ξ ↦ G ξ τ) ξ₀ =
        ∫ τ in t₀..s, (fderiv ℝ w (F τ ξ₀)).comp (fderiv ℝ (F τ) ξ₀) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτJ : τ ∈ Ioo a b := huIcc_sub hτ
      have hw_diff : DifferentiableAt ℝ w (F τ ξ₀) :=
        ((hw _ (hF_mem τ hτJ ξ₀ hξ₀)).differentiableWithinAt one_ne_zero).differentiableAt
          (hU.mem_nhds (hF_mem τ hτJ ξ₀ hξ₀))
      exact (hw_diff.hasFDerivAt.comp ξ₀ (hF_diff τ hτJ).hasFDerivAt).fderiv
    rw [← hchain_int, ← heq_fderiv]
    abel
  refine ⟨hD_cont_J.mono hIcc_sub, fun t ht ↦ ?_⟩
  let H_int : ℝ → E →L[ℝ] E := fun τ ↦ (fderiv ℝ w (F τ ξ₀)).comp (fderiv ℝ (F τ) ξ₀)
  have hH_cont : ContinuousOn H_int (Ioo a b) := by
    have hF_cont : ContinuousOn (fun τ ↦ F τ ξ₀) (Ioo a b) :=
      hF_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun τ hτ ↦ ⟨hξ₀, hτ⟩
    have hdw_cont : ContinuousOn (fun τ ↦ fderiv ℝ w (F τ ξ₀)) (Ioo a b) :=
      (hw.continuousOn_fderiv_of_isOpen hU le_rfl).comp hF_cont
        fun τ hτ ↦ hF_mem τ hτ ξ₀ hξ₀
    exact hdw_cont.clm_comp hD_cont_J
  have htJ : t ∈ Ioo a b := hIcc_sub ht
  have ht₀J : t₀ ∈ Ioo a b := hIcc_sub ⟨le_rfl, ht₀₁⟩
  have huIcc_t : [[t₀, t]] ⊆ Ioo a b := ordConnected_Ioo.uIcc_subset ht₀J htJ
  have hderiv_int : HasDerivAt (fun s ↦ ∫ τ in t₀..s, H_int τ) (H_int t) t :=
    intervalIntegral.integral_hasDerivAt_right (hH_cont.mono huIcc_t).intervalIntegrable
      (hH_cont.stronglyMeasurableAtFilter isOpen_Ioo t htJ)
      (hH_cont.continuousAt (isOpen_Ioo.mem_nhds htJ))
  have hev_eq : (fun s ↦ fderiv ℝ (F t₀) ξ₀ + ∫ τ in t₀..s, H_int τ) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (F s) ξ₀ := by
    filter_upwards [isOpen_Ioo.mem_nhds htJ] with s hs
    exact (h_int_formula s hs).symm
  exact (hderiv_int.const_add (fderiv ℝ (F t₀) ξ₀)).congr_of_eventuallyEq hev_eq.symm

omit [CompleteSpace E] in
/-- **Euclidean position Gronwall bootstrap**: if `w_f` is `K_f`-Lipschitz on
`closedBall z₀ (2 * r)`, `‖w_g - w_f‖ ≤ ε` there, `y_f` stays in `closedBall z₀ r` on `[a₀, b₀]`,
and `y_g` solves `y_g' = w_g(y_g)` whenever `y_g(t) ∈ closedBall z₀ (2 * r)`, then for
`(δ₀ + ε * (b₀ - a₀)) * exp (K_f * (b₀ - a₀)) ≤ r / 2` and `‖y_g a₀ - y_f a₀‖ ≤ δ₀`, `y_g` stays in
`closedBall z₀ (3 * r / 2)` and within `(δ₀ + ε * (b₀ - a₀)) * exp (K_f * (b₀ - a₀))` of `y_f`. -/
private lemma euclidean_position_gronwall_bootstrap
    {z₀ : E} {r : ℝ} (hr : 0 < r)
    {w_f w_g : E → E} {K_f : ℝ} (hKf_nn : 0 ≤ K_f)
    (hwf_lip : LipschitzOnWith ⟨K_f, hKf_nn⟩ w_f (closedBall z₀ (2 * r)))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hclose0 : ∀ z ∈ closedBall z₀ (2 * r), ‖w_g z - w_f z‖ ≤ ε)
    {a₀ b₀ : ℝ} (hab₀ : a₀ ≤ b₀)
    {y_f y_g : ℝ → E}
    (hyf_cont : ContinuousOn y_f (Icc a₀ b₀))
    (hyg_cont : ContinuousOn y_g (Icc a₀ b₀))
    (hyf_ode : ∀ t ∈ Ico a₀ b₀, HasDerivWithinAt y_f (w_f (y_f t)) (Ici t) t)
    (hyg_ode : ∀ t ∈ Ico a₀ b₀, y_g t ∈ closedBall z₀ (2 * r) →
      HasDerivWithinAt y_g (w_g (y_g t)) (Ici t) t)
    (hyf_ball : ∀ t ∈ Icc a₀ b₀, y_f t ∈ closedBall z₀ r)
    {δ₀ : ℝ} (hδ₀ : 0 ≤ δ₀) (hinit0 : ‖y_g a₀ - y_f a₀‖ ≤ δ₀)
    (hsmall : (δ₀ + ε * (b₀ - a₀)) * Real.exp (K_f * (b₀ - a₀)) ≤ r / 2) :
    ∀ t ∈ Icc a₀ b₀,
      y_g t ∈ closedBall z₀ (3 * r / 2) ∧
      ‖y_g t - y_f t‖ ≤ (δ₀ + ε * (b₀ - a₀)) * Real.exp (K_f * (b₀ - a₀)) := by
  set Δt := b₀ - a₀
  set η₀ := (δ₀ + ε * Δt) * Real.exp (K_f * Δt)
  have hΔt : 0 ≤ Δt := sub_nonneg.2 hab₀
  have hbound_of_stay : ∀ {s : ℝ}, s ∈ Icc a₀ b₀ →
      (∀ τ ∈ Icc a₀ s, y_g τ ∈ closedBall z₀ (2 * r)) →
      ∀ τ ∈ Icc a₀ s, ‖y_g τ - y_f τ‖ ≤ η₀ := by
    intro s hs hstay τ hτ
    have hgron := dist_le_of_approx_trajectories_ODE_of_mem
      (v := fun _ ↦ w_f) (s := fun _ ↦ closedBall z₀ (2 * r)) (K := ⟨K_f, hKf_nn⟩)
      (εf := ε) (εg := 0) (δ := δ₀)
      (fun _ _ ↦ hwf_lip)
      (hyg_cont.mono (Icc_subset_Icc_right hs.2))
      (fun u hu ↦ hyg_ode u ⟨hu.1, hu.2.trans_le hs.2⟩ (hstay u ⟨hu.1, hu.2.le⟩))
      (fun u hu ↦ by rw [dist_eq_norm]; exact hclose0 _ (hstay u ⟨hu.1, hu.2.le⟩))
      (fun u hu ↦ hstay u ⟨hu.1, hu.2.le⟩)
      (hyf_cont.mono (Icc_subset_Icc_right hs.2))
      (fun u hu ↦ hyf_ode u ⟨hu.1, hu.2.trans_le hs.2⟩)
      (fun _ _ ↦ by simp)
      (fun u hu ↦ closedBall_subset_closedBall (by linarith)
        (hyf_ball u ⟨hu.1, hu.2.le.trans hs.2⟩))
      (by rwa [dist_eq_norm]) τ hτ
    rw [dist_eq_norm, add_zero] at hgron
    exact hgron.trans ((gronwallBound_mono hδ₀ hε hKf_nn
      (sub_le_sub_right (hτ.2.trans hs.2) _)).trans
      (gronwallBound_le_mul_exp hKf_nn hε))
  let S : Set ℝ := {s ∈ Icc a₀ b₀ | ∀ τ ∈ Icc a₀ s, y_g τ ∈ closedBall z₀ (2 * r)}
  have ha₀_S : a₀ ∈ S := by
    refine ⟨⟨le_rfl, hab₀⟩, fun τ hτ ↦ ?_⟩
    have hτ_eq : τ = a₀ := le_antisymm hτ.2 hτ.1
    rw [hτ_eq, mem_closedBall_iff_norm]
    have hyf0 := mem_closedBall_iff_norm.1 (hyf_ball a₀ ⟨le_rfl, hab₀⟩)
    have hδ₀_le : δ₀ ≤ η₀ := by
      have h1 : 1 ≤ Real.exp (K_f * Δt) := Real.one_le_exp (mul_nonneg hKf_nn hΔt)
      calc δ₀ ≤ (δ₀ + ε * Δt) * 1 := by linarith [mul_nonneg hε hΔt]
        _ ≤ η₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc ‖y_g a₀ - z₀‖ = ‖(y_g a₀ - y_f a₀) + (y_f a₀ - z₀)‖ := by congr 1; abel
      _ ≤ ‖y_g a₀ - y_f a₀‖ + ‖y_f a₀ - z₀‖ := norm_add_le _ _
      _ ≤ δ₀ + r := add_le_add hinit0 hyf0
      _ ≤ 2 * r := by linarith [hδ₀_le.trans hsmall]
  set T := sSup S
  have hS_bdd : BddAbove S := ⟨b₀, fun _ hs ↦ hs.1.2⟩
  have hT_lub : IsLUB S T := isLUB_csSup ⟨a₀, ha₀_S⟩ hS_bdd
  have hT_Icc : T ∈ Icc a₀ b₀ := ⟨hT_lub.1 ha₀_S, hT_lub.2 fun _ hs ↦ hs.1.2⟩
  have hT_S : T ∈ S := by
    refine ⟨hT_Icc, fun τ hτ ↦ ?_⟩
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · obtain ⟨s, hsS, hτs⟩ := exists_lt_of_lt_csSup ⟨a₀, ha₀_S⟩ hlt
      exact hsS.2 τ ⟨hτ.1, hτs.le⟩
    · rcases eq_or_lt_of_le hT_Icc.1 with hT0 | hT0
      · exact hT0 ▸ ha₀_S.2 a₀ ⟨le_rfl, le_rfl⟩
      · have hIco : Ico a₀ T ⊆ Icc a₀ T ∩ y_g ⁻¹' closedBall z₀ (2 * r) := fun u hu ↦ by
          obtain ⟨s, hsS, hus⟩ := exists_lt_of_lt_csSup ⟨a₀, ha₀_S⟩ hu.2
          exact ⟨⟨hu.1, hu.2.le⟩, hsS.2 u ⟨hu.1, hus.le⟩⟩
        have hcl : IsClosed (Icc a₀ T ∩ y_g ⁻¹' closedBall z₀ (2 * r)) :=
          (hyg_cont.mono (Icc_subset_Icc_right hT_Icc.2)).preimage_isClosed_of_isClosed
            isClosed_Icc isClosed_closedBall
        have hmem := closure_minimal hIco hcl
        rw [closure_Ico hT0.ne] at hmem
        exact (hmem ⟨hT_Icc.1, le_rfl⟩).2
  have hT_eq : T = b₀ := by
    by_contra hne
    have hT_lt : T < b₀ := lt_of_le_of_ne hT_Icc.2 hne
    have h32 : y_g T ∈ ball z₀ (2 * r) := by
      rw [mem_ball_iff_norm]
      have hd := hbound_of_stay hT_Icc hT_S.2 T ⟨hT_Icc.1, le_rfl⟩
      have hyfT := mem_closedBall_iff_norm.1 (hyf_ball T hT_Icc)
      calc ‖y_g T - z₀‖ = ‖(y_g T - y_f T) + (y_f T - z₀)‖ := by congr 1; abel
        _ ≤ ‖y_g T - y_f T‖ + ‖y_f T - z₀‖ := norm_add_le _ _
        _ ≤ η₀ + r := add_le_add hd hyfT
        _ ≤ r / 2 + r := by linarith [hsmall]
        _ < 2 * r := by linarith
    have hev : ∀ᶠ u in 𝓝[Icc a₀ b₀] T, y_g u ∈ ball z₀ (2 * r) :=
      (hyg_cont T hT_Icc).eventually (isOpen_ball.mem_nhds h32)
    obtain ⟨O, hO_open, hTO, hO_sub⟩ := mem_nhdsWithin.1 hev
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 hO_open T hTO
    let δ := min (b₀ - T) (ρ / 2)
    have hδ_pos : 0 < δ := lt_min (sub_pos.2 hT_lt) (half_pos hρ)
    have hδ_le : T + δ ≤ b₀ := by linarith [min_le_left (b₀ - T) (ρ / 2)]
    have hmem_S : T + δ ∈ S := by
      refine ⟨⟨hT_Icc.1.trans (by linarith), hδ_le⟩, fun τ hτ ↦ ?_⟩
      rcases le_or_gt τ T with hτT | hτT
      · exact hT_S.2 τ ⟨hτ.1, hτT⟩
      · refine ball_subset_closedBall (hO_sub ⟨hρ_sub ?_, hτ.1, hτ.2.trans hδ_le⟩)
        rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hτT)]
        have hδ_ρ : δ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
        linarith [hτ.2]
    exact absurd (hT_lub.1 hmem_S) (by linarith)
  have hstay_all : ∀ t ∈ Icc a₀ b₀, y_g t ∈ closedBall z₀ (2 * r) := hT_eq ▸ hT_S.2
  intro t ht
  have hd := hbound_of_stay ⟨hab₀, le_rfl⟩ hstay_all t ht
  refine ⟨?_, hd⟩
  rw [mem_closedBall_iff_norm]
  have hyft := mem_closedBall_iff_norm.1 (hyf_ball t ht)
  calc ‖y_g t - z₀‖ = ‖(y_g t - y_f t) + (y_f t - z₀)‖ := by congr 1; abel
    _ ≤ ‖y_g t - y_f t‖ + ‖y_f t - z₀‖ := norm_add_le _ _
    _ ≤ η₀ + r := add_le_add hd hyft
    _ ≤ 3 * r / 2 := by linarith [hsmall]

/-- **Euclidean differential Gronwall step**: given two families `F_f, F_g` solving the variational
equations on `[t₀, t₁]` inside `closedBall z₀ (2 * r)`, bounds `‖D_g(t) - D_f(t)‖` in terms of
`‖D_g(t₀) - D_f(t₀)‖`, `ε`, and `sup_t ‖y_g(t) - y_f(t)‖`. -/
private lemma euclidean_fderiv_gronwall_step
    {U V : Set E} {a b t₀ t₁ : ℝ} {z₀ ξ₀ : E} {r : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (ha : a < t₀) (ht₀₁ : t₀ ≤ t₁) (hb : t₁ < b)
    (hξ₀ : ξ₀ ∈ V) (hB₂ : closedBall z₀ (2 * r) ⊆ U)
    {w_f w_g : E → E} (hw_f : ContDiffOn ℝ 2 w_f U) (hw_g : ContDiffOn ℝ 1 w_g U)
    {K_f K'_f : ℝ} (hKf_nn : 0 ≤ K_f) (hK'f_nn : 0 ≤ K'_f)
    (hKf : ∀ z ∈ closedBall z₀ (2 * r), ‖fderiv ℝ w_f z‖ ≤ K_f)
    (hK'f : ∀ z ∈ closedBall z₀ (2 * r), ‖fderiv ℝ (fderiv ℝ w_f) z‖ ≤ K'_f)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hclose1 : ∀ z ∈ closedBall z₀ (2 * r), ‖fderiv ℝ w_g z - fderiv ℝ w_f z‖ ≤ ε)
    {F_f F_g : ℝ → E → E}
    (hFf_c1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ F_f p.2 p.1) (V ×ˢ Ioo a b))
    (hFg_c1 : ContDiffOn ℝ 1 (fun p : E × ℝ ↦ F_g p.2 p.1) (V ×ˢ Ioo a b))
    (hFf_mem : ∀ t ∈ Ioo a b, ∀ ξ ∈ V, F_f t ξ ∈ U)
    (hFg_mem : ∀ t ∈ Ioo a b, ∀ ξ ∈ V, F_g t ξ ∈ U)
    (hFf_ode : ∀ t ∈ Ioo a b, ∀ ξ ∈ V, HasDerivAt (fun s ↦ F_f s ξ) (w_f (F_f t ξ)) t)
    (hFg_ode : ∀ t ∈ Ioo a b, ∀ ξ ∈ V, HasDerivAt (fun s ↦ F_g s ξ) (w_g (F_g t ξ)) t)
    (hyf_B : ∀ t ∈ Icc t₀ t₁, F_f t ξ₀ ∈ closedBall z₀ (2 * r))
    (hyg_B : ∀ t ∈ Icc t₀ t₁, F_g t ξ₀ ∈ closedBall z₀ (2 * r))
    {η₀ : ℝ} (hη₀_nn : 0 ≤ η₀) (hpos_diff : ∀ t ∈ Icc t₀ t₁, ‖F_g t ξ₀ - F_f t ξ₀‖ ≤ η₀)
    {M_Df : ℝ} (hMDf_nn : 0 ≤ M_Df) (hMDf : ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (F_f t) ξ₀‖ ≤ M_Df)
    {δ₁ : ℝ} (hδ₁_nn : 0 ≤ δ₁)
    (hinit1 : ‖fderiv ℝ (F_g t₀) ξ₀ - fderiv ℝ (F_f t₀) ξ₀‖ ≤ δ₁) :
    ∀ t ∈ Icc t₀ t₁,
      ‖fderiv ℝ (F_g t) ξ₀ - fderiv ℝ (F_f t) ξ₀‖ ≤
        (δ₁ + (ε + K'_f * η₀) * M_Df * (t₁ - t₀)) * Real.exp ((K_f + 1) * (t₁ - t₀)) := by
  have hw_f1 : ContDiffOn ℝ 1 w_f U := hw_f.of_le (by norm_cast)
  obtain ⟨hDf_cont, hDf_ode⟩ := hasDerivAt_fderiv_flow_coord hU hV ha ht₀₁ hb hξ₀ hw_f1
    hFf_c1 hFf_mem hFf_ode
  obtain ⟨hDg_cont, hDg_ode⟩ := hasDerivAt_fderiv_flow_coord hU hV ha ht₀₁ hb hξ₀ hw_g
    hFg_c1 hFg_mem hFg_ode
  have hdwf_c1 : ContDiffOn ℝ 1 (fderiv ℝ w_f) U := hw_f.fderiv_of_isOpen hU (by norm_cast)
  have hdwf_diff : ∀ z ∈ closedBall z₀ (2 * r), DifferentiableAt ℝ (fderiv ℝ w_f) z :=
    fun z hz ↦ ((hdwf_c1 z (hB₂ hz)).differentiableWithinAt one_ne_zero).differentiableAt
      (hU.mem_nhds (hB₂ hz))
  let D_diff : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (F_g t) ξ₀ - fderiv ℝ (F_f t) ξ₀
  let D_deriv : ℝ → E →L[ℝ] E := fun t ↦
    (fderiv ℝ w_g (F_g t ξ₀)).comp (fderiv ℝ (F_g t) ξ₀) -
      (fderiv ℝ w_f (F_f t ξ₀)).comp (fderiv ℝ (F_f t) ξ₀)
  set ε_D := (ε + K'_f * η₀) * M_Df
  have hεD_nn : 0 ≤ ε_D := mul_nonneg (add_nonneg hε (mul_nonneg hK'f_nn hη₀_nn)) hMDf_nn
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := D_diff) (f' := D_deriv) (δ := δ₁) (K := K_f + 1) (ε := ε_D) (a := t₀) (b := t₁)
    (hDg_cont.sub hDf_cont)
    (fun t ht ↦ ((hDg_ode t ⟨ht.1, ht.2.le⟩).sub (hDf_ode t ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
    hinit1 ?_
  · intro t ht
    have ht_le : t - t₀ ≤ t₁ - t₀ := sub_le_sub_right ht.2 t₀
    exact (hgron t ht).trans ((gronwallBound_mono hδ₁_nn hεD_nn (by linarith) ht_le).trans
      (gronwallBound_le_mul_exp (by linarith) hεD_nn))
  · intro t ht
    have ht_Icc : t ∈ Icc t₀ t₁ := ⟨ht.1, ht.2.le⟩
    have hsplit : D_deriv t =
        (fderiv ℝ w_g (F_g t ξ₀)).comp (D_diff t) +
          (fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)).comp (fderiv ℝ (F_f t) ξ₀) := by
      ext v
      simp [D_deriv, D_diff, sub_eq_add_neg, add_assoc]
    have hwg_norm : ‖fderiv ℝ w_g (F_g t ξ₀)‖ ≤ K_f + 1 := by
      have h1 := hclose1 (F_g t ξ₀) (hyg_B t ht_Icc)
      have h2 := hKf (F_g t ξ₀) (hyg_B t ht_Icc)
      calc ‖fderiv ℝ w_g (F_g t ξ₀)‖
          = ‖(fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_g t ξ₀)) +
              fderiv ℝ w_f (F_g t ξ₀)‖ := by congr 1; abel
        _ ≤ ‖fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_g t ξ₀)‖ +
              ‖fderiv ℝ w_f (F_g t ξ₀)‖ := norm_add_le _ _
        _ ≤ ε + K_f := add_le_add h1 h2
        _ ≤ K_f + 1 := by linarith
    have hdiff_dw : ‖fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)‖ ≤ ε + K'_f * η₀ := by
      have h1 := hclose1 (F_g t ξ₀) (hyg_B t ht_Icc)
      have h2 : ‖fderiv ℝ w_f (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)‖ ≤
          K'_f * ‖F_g t ξ₀ - F_f t ξ₀‖ :=
        (convex_closedBall z₀ (2 * r)).norm_image_sub_le_of_norm_fderiv_le hdwf_diff hK'f
          (hyf_B t ht_Icc) (hyg_B t ht_Icc)
      calc ‖fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)‖
          = ‖(fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_g t ξ₀)) +
              (fderiv ℝ w_f (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀))‖ := by congr 1; abel
        _ ≤ ‖fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_g t ξ₀)‖ +
              ‖fderiv ℝ w_f (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)‖ := norm_add_le _ _
        _ ≤ ε + K'_f * ‖F_g t ξ₀ - F_f t ξ₀‖ := add_le_add h1 h2
        _ ≤ ε + K'_f * η₀ := by gcongr; exact hpos_diff t ht_Icc
    rw [hsplit]
    calc ‖(fderiv ℝ w_g (F_g t ξ₀)).comp (D_diff t) +
            (fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)).comp (fderiv ℝ (F_f t) ξ₀)‖
        ≤ ‖(fderiv ℝ w_g (F_g t ξ₀)).comp (D_diff t)‖ +
            ‖(fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)).comp (fderiv ℝ (F_f t) ξ₀)‖ :=
          norm_add_le _ _
      _ ≤ ‖fderiv ℝ w_g (F_g t ξ₀)‖ * ‖D_diff t‖ +
            ‖fderiv ℝ w_g (F_g t ξ₀) - fderiv ℝ w_f (F_f t ξ₀)‖ * ‖fderiv ℝ (F_f t) ξ₀‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ (K_f + 1) * ‖D_diff t‖ + ε_D := by
          refine add_le_add (mul_le_mul_of_nonneg_right hwg_norm (norm_nonneg _)) ?_
          exact mul_le_mul hdiff_dw (hMDf t ht_Icc) (norm_nonneg _)
            (add_nonneg hε (mul_nonneg hK'f_nn hη₀_nn))

end EuclideanVariational

section ManifoldFlowStability

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [BoundarylessManifold I M]

omit [IsManifold I 2 M] [IsManifold I 3 M] in
/-- For a complete `C¹` vector field `g` and charts `e_dst, e_src` of `M`, the chart reading
`(ξ, t) ↦ (e_dst.extend I) (ψ t ((e_src.extend I).symm ξ))` is `C¹` on any set `W ⊆ E × ℝ`
where `ξ ∈ (e_src.extend I).target` and `ψ t ((e_src.extend I).symm ξ) ∈ e_dst.source`, and
solves the coordinate ODE `∂_t F(t, ξ) = chartVecField e_dst g (F(t, ξ))`. -/
private lemma contDiffOn_and_hasDerivAt_chart_globalFlow
    {g : (x : M) → TangentSpace I x}
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    (hgc : TauCeti.IsCompleteVectorField g)
    {e_src e_dst : OpenPartialHomeomorph M H}
    (he_src : e_src ∈ IsManifold.maximalAtlas I 1 M)
    (he_dst : e_dst ∈ IsManifold.maximalAtlas I 1 M)
    {W : Set (E × ℝ)}
    (hW_src : ∀ p ∈ W, p.1 ∈ (e_src.extend I).target)
    (hW_dst : ∀ p ∈ W,
      TauCeti.globalFlow g hg hgc p.2 ((e_src.extend I).symm p.1) ∈ e_dst.source) :
    let ψ := TauCeti.globalFlow g hg hgc
    let F : ℝ → E → E := fun t ξ ↦ e_dst.extend I (ψ t ((e_src.extend I).symm ξ))
    ContDiffOn ℝ 1 (fun p : E × ℝ ↦ F p.2 p.1) W ∧
      ∀ p ∈ W, HasDerivAt (fun s ↦ F s p.1) (chartVecField e_dst g (F p.2 p.1)) p.2 := by
  intro ψ F
  have hψ_md : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun q : ℝ × M ↦ ψ q.1 q.2) :=
    TauCeti.contMDiff_globalFlow_uncurry hgc le_rfl hg
  have hsymm_md : ContMDiffOn 𝓘(ℝ, E) I 1 (e_src.extend I).symm ((e_src.extend I).target) := by
    have h := contMDiffOn_extend_symm (I := I) he_src
    have heq : (e_src.extend I).target = I '' e_src.target := by
      rw [e_src.extend_target, I.image_eq, I.range_eq_univ, inter_univ]
    rwa [heq]
  have hext_md : ContMDiffOn I 𝓘(ℝ, E) 1 (e_dst.extend I) e_dst.source :=
    e_dst.contMDiffOn_extend (I := I) he_dst
  have hinner_md : ContMDiffOn 𝓘(ℝ, E × ℝ) I 1
      (fun p : E × ℝ ↦ ψ p.2 ((e_src.extend I).symm p.1)) W := by
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) 1 Prod.fst W :=
      contDiff_fst.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) 1 Prod.snd W :=
      contDiff_snd.contMDiff.contMDiffOn
    have hpair : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod I) 1
        (fun p : E × ℝ ↦ (p.2, (e_src.extend I).symm p.1)) W :=
      hsnd.prodMk (hsymm_md.comp hfst fun p hp ↦ hW_src p hp)
    exact (hψ_md.contMDiffOn (s := univ)).comp hpair fun _ _ ↦ mem_univ _
  have hcomp_md : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) 1 (fun p : E × ℝ ↦ F p.2 p.1) W :=
    hext_md.comp hinner_md fun p hp ↦ hW_dst p hp
  refine ⟨contMDiffOn_iff_contDiffOn.1 hcomp_md, fun p hp ↦ ?_⟩
  set x := (e_src.extend I).symm p.1
  set y := ψ p.2 x
  have hy_src : y ∈ e_dst.source := hW_dst p hp
  have hext_diff : MDifferentiableAt I 𝓘(ℝ, E) (e_dst.extend I) y :=
    (hext_md.mdifferentiableOn one_ne_zero y hy_src).mdifferentiableAt
      (e_dst.open_source.mem_nhds hy_src)
  have hcurve := TauCeti.isMIntegralCurve_globalFlow hg hgc x p.2
  have hd := TauCeti.Manifold.hasDerivAt_comp_curve hext_diff hcurve
  have hzt : e_dst.extend I y ∈ (e_dst.extend I).target :=
    (e_dst.extend I).map_source ((e_dst.extend_source (I := I)).symm ▸ hy_src)
  have hvec : mvfderiv I (e_dst.extend I) y (g y) = chartVecField e_dst g (e_dst.extend I y) := by
    rw [mvfderiv_apply_eq_mfderiv_apply, chartVecField_eq_mfderiv he_dst g hzt,
      (e_dst.extend I).left_inv ((e_dst.extend_source (I := I)).symm ▸ hy_src)]
  exact hvec ▸ hd

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [BoundarylessManifold I M] in
/-- **Chart transition for $C^1$-close flow maps**: if `φ_t(x)` lies in a compact subset `K_dst` of
`e₁.source ∩ e₂.source`, then sufficient $C^1$-closeness of `(e₁.extend I) ∘ ψ_t ∘ ...` to
`(e₁.extend I) ∘ φ_t ∘ ...` implies `δ`-closeness in chart `e₂` as well, uniformly over `K_dst`
and over bounded `fderiv` norm `M_D` of `(e₁.extend I) ∘ φ_t ∘ ...`. -/
private lemma exists_chart_transition_flow_c1_close [FiniteDimensional ℝ E]
    {e_init e₁ e₂ : OpenPartialHomeomorph M H}
    (he_init : e_init ∈ IsManifold.maximalAtlas I 2 M)
    (he₁ : e₁ ∈ IsManifold.maximalAtlas I 2 M)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas I 2 M)
    {K_dst : Set M} (hK_dst_comp : IsCompact K_dst)
    (hK_dst₁ : K_dst ⊆ e₁.source) (hK_dst₂ : K_dst ⊆ e₂.source)
    {M_D : ℝ} (hMD_nn : 0 ≤ M_D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > (0 : ℝ), ∀ (φ_t ψ_t : M → M),
      ContMDiff I I 1 φ_t → ContMDiff I I 1 ψ_t →
      ∀ x ∈ e_init.source, φ_t x ∈ K_dst → ψ_t x ∈ e₁.source →
      ‖fderiv ℝ (e₁.extend I ∘ φ_t ∘ (e_init.extend I).symm) (e_init.extend I x)‖ ≤ M_D →
      ‖e₁.extend I (ψ_t x) - e₁.extend I (φ_t x)‖ ≤ η →
      ‖fderiv ℝ (e₁.extend I ∘ ψ_t ∘ (e_init.extend I).symm) (e_init.extend I x) -
        fderiv ℝ (e₁.extend I ∘ φ_t ∘ (e_init.extend I).symm) (e_init.extend I x)‖ ≤ η →
      ψ_t x ∈ e₂.source ∧
      ‖e₂.extend I (ψ_t x) - e₂.extend I (φ_t x)‖ ≤ δ ∧
      ‖fderiv ℝ (e₂.extend I ∘ ψ_t ∘ (e_init.extend I).symm) (e_init.extend I x) -
        fderiv ℝ (e₂.extend I ∘ φ_t ∘ (e_init.extend I).symm) (e_init.extend I x)‖ ≤ δ := by
  have h12 : (1 : ℕ∞ω) ≤ 2 := by norm_cast
  have he_init1 := IsManifold.maximalAtlas_subset_of_le h12 he_init
  have he₁1 := IsManifold.maximalAtlas_subset_of_le h12 he₁
  have he₂1 := IsManifold.maximalAtlas_subset_of_le h12 he₂
  set τ := I.extendCoordChange e₁ e₂
  have hτ_open : IsOpen τ.source := I.isOpen_extendCoordChange_source
  have hτ_c2 : ContDiffOn ℝ 2 τ τ.source := I.contDiffOn_extendCoordChange he₁ he₂
  have hK_E_comp : IsCompact (e₁.extend I '' K_dst) := by
    have hcont : ContinuousOn (e₁.extend I) e₁.source := by
      simpa only [e₁.extend_source] using (e₁.contMDiffOn_extend (I := I) he₁1).continuousOn
    exact hK_dst_comp.image_of_continuousOn (hcont.mono hK_dst₁)
  have hK_E_sub : e₁.extend I '' K_dst ⊆ τ.source := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, e₂.extend_source, e₁.extend_target]
    have hys1 : y ∈ (e₁.extend I).source := by rw [e₁.extend_source]; exact hK_dst₁ hy
    refine ⟨?_, ?_⟩
    · simpa [e₁.extend_target] using (e₁.extend I).map_source hys1
    · change (e₁.extend I).symm (e₁.extend I y) ∈ e₂.source
      rw [(e₁.extend I).left_inv hys1]
      exact hK_dst₂ hy
  have hex_thick : ∃ r_τ > (0 : ℝ),
      ∃ K_thick : Set E, IsCompact K_thick ∧ K_thick ⊆ τ.source ∧
        ∀ z ∈ e₁.extend I '' K_dst, closedBall z r_τ ⊆ K_thick := by
    by_cases hne : (e₁.extend I '' K_dst).Nonempty
    · have hball_each : ∀ z ∈ e₁.extend I '' K_dst,
          ∃ ρ > (0 : ℝ), closedBall z (2 * ρ) ⊆ τ.source := fun z hz ↦ by
        obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.1 hτ_open z (hK_E_sub hz)
        exact ⟨R / 3, by positivity,
          (closedBall_subset_ball (by linarith)).trans hR_sub⟩
      choose ρ hρ_pos hρ_sub using hball_each
      obtain ⟨F, hF_cov⟩ := hK_E_comp.elim_nhds_subcover'
        (fun z hz ↦ ball z (ρ z hz))
        (fun z hz ↦ ball_mem_nhds z (hρ_pos z hz))
      have hF_ne : F.Nonempty := by
        obtain ⟨z, hz⟩ := hne
        obtain ⟨w, hwF, _⟩ := mem_iUnion₂.1 (hF_cov hz)
        exact ⟨w, hwF⟩
      let r_τ := F.inf' hF_ne fun w ↦ ρ w.1 w.2
      have hr_τ_pos : 0 < r_τ := (Finset.lt_inf'_iff hF_ne).2 fun w _ ↦ hρ_pos w.1 w.2
      let K_t := ⋃ w ∈ F, closedBall w.1 (2 * ρ w.1 w.2)
      have hKt_comp : IsCompact K_t :=
        F.isCompact_biUnion fun w _ ↦ isCompact_closedBall _ _
      have hKt_sub : K_t ⊆ τ.source := iUnion₂_subset fun w _ ↦ hρ_sub w.1 w.2
      refine ⟨r_τ, hr_τ_pos, K_t, hKt_comp, hKt_sub, fun z hz ↦ ?_⟩
      obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.1 (hF_cov hz)
      intro u hu
      refine mem_iUnion₂.2 ⟨w, hwF, ?_⟩
      have hr_le : r_τ ≤ ρ w.1 w.2 := Finset.inf'_le _ hwF
      rw [mem_closedBall] at hu ⊢
      rw [mem_ball] at hzw
      linarith [dist_triangle u z w.1]
    · rw [not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, ∅, isCompact_empty, empty_subset _,
        fun z hz ↦ False.elim (by rw [hne] at hz; exact hz)⟩
  obtain ⟨r_τ, hr_τ, K_t, hKt_comp, hKt_sub, hKt_ball⟩ := hex_thick
  obtain ⟨B_τ, hBτ_nn, hBτ⟩ := hτ_c2.exists_nonneg_bound_iteratedFDeriv_of_isOpen hτ_open
    hKt_comp hKt_sub
  have hdτ_c1 : ContDiffOn ℝ 1 (fderiv ℝ τ) τ.source :=
    hτ_c2.fderiv_of_isOpen hτ_open (by norm_cast)
  obtain ⟨B'_τ, hB'τ_nn, hB'τ⟩ := hdτ_c1.exists_nonneg_bound_iteratedFDeriv_of_isOpen hτ_open
    hKt_comp hKt_sub
  let C_lip := (B_τ + 1) + (B'_τ + 1) * M_D
  have hClip_pos : 0 < C_lip := by positivity
  let η := min r_τ (δ / C_lip)
  have hη_pos : 0 < η := lt_min hr_τ (div_pos hδ hClip_pos)
  refine ⟨η, hη_pos, fun φ_t ψ_t hφ_md hψ_md x hx_init hφ_K hψ_src₁ hDf_le hd0 hd1 ↦ ?_⟩
  set ξ₀ := e_init.extend I x
  set z_f := e₁.extend I (φ_t x)
  set z_g := e₁.extend I (ψ_t x)
  have hzf_mem : z_f ∈ e₁.extend I '' K_dst := ⟨φ_t x, hφ_K, rfl⟩
  have hcb_sub : closedBall z_f r_τ ⊆ K_t := hKt_ball z_f hzf_mem
  have hzg_cb : z_g ∈ closedBall z_f r_τ := by
    rw [mem_closedBall_iff_norm]
    exact hd0.trans (min_le_left _ _)
  have hzf_cb : z_f ∈ closedBall z_f r_τ := mem_closedBall_self hr_τ.le
  have hψ_src₂ : ψ_t x ∈ e₂.source := by
    have hzg_τ : z_g ∈ τ.source := hKt_sub (hcb_sub hzg_cb)
    simp only [τ, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, e₂.extend_source] at hzg_τ
    have hys1 : ψ_t x ∈ (e₁.extend I).source := by rw [e₁.extend_source]; exact hψ_src₁
    have hinv := (e₁.extend I).left_inv hys1
    have hzg_τ2 := hzg_τ.2
    change (e₁.extend I).symm z_g ∈ e₂.source at hzg_τ2
    rwa [hinv] at hzg_τ2
  have hτ_diff_cb : ∀ z ∈ closedBall z_f r_τ, DifferentiableAt ℝ τ z := fun z hz ↦
    (((hτ_c2.of_le h12) z (hKt_sub (hcb_sub hz))).differentiableWithinAt
      one_ne_zero).differentiableAt (hτ_open.mem_nhds (hKt_sub (hcb_sub hz)))
  have hdτ_bound : ∀ z ∈ closedBall z_f r_τ, ‖fderiv ℝ τ z‖ ≤ B_τ := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hBτ 1 (by norm_num) z (hcb_sub hz)
  have hd2τ_diff_cb : ∀ z ∈ closedBall z_f r_τ, DifferentiableAt ℝ (fderiv ℝ τ) z := fun z hz ↦
    ((hdτ_c1 z (hKt_sub (hcb_sub hz))).differentiableWithinAt one_ne_zero).differentiableAt
      (hτ_open.mem_nhds (hKt_sub (hcb_sub hz)))
  have hd2τ_bound : ∀ z ∈ closedBall z_f r_τ, ‖fderiv ℝ (fderiv ℝ τ) z‖ ≤ B'_τ := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hB'τ 1 le_rfl z (hcb_sub hz)
  have hτ_zf : τ z_f = e₂.extend I (φ_t x) := by
    simp only [τ, z_f, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
    rw [(e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hK_dst₁ hφ_K)]
  have hτ_zg : τ z_g = e₂.extend I (ψ_t x) := by
    simp only [τ, z_g, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply]
    rw [(e₁.extend I).left_inv (by rw [e₁.extend_source]; exact hψ_src₁)]
  have hη_Clip : C_lip * η ≤ δ := by
    calc C_lip * η ≤ C_lip * (δ / C_lip) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hClip_pos.le
      _ = δ := mul_div_cancel₀ δ hClip_pos.ne'
  refine ⟨hψ_src₂, ?_, ?_⟩
  · rw [← hτ_zg, ← hτ_zf]
    calc ‖τ z_g - τ z_f‖
        ≤ B_τ * ‖z_g - z_f‖ :=
          (convex_closedBall z_f r_τ).norm_image_sub_le_of_norm_fderiv_le
            hτ_diff_cb hdτ_bound hzf_cb hzg_cb
      _ ≤ B_τ * η := mul_le_mul_of_nonneg_left hd0 hBτ_nn
      _ ≤ C_lip * η := by
          refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
          dsimp only [C_lip]
          linarith [mul_nonneg (by positivity : 0 ≤ B'_τ + 1) hMD_nn]
      _ ≤ δ := hη_Clip
  · have hcomp_fderiv : ∀ χ : M → M, ContMDiff I I 1 χ →
        χ x ∈ e₁.source → e₁.extend I (χ x) ∈ closedBall z_f r_τ →
        fderiv ℝ (e₂.extend I ∘ χ ∘ (e_init.extend I).symm) ξ₀ =
          (fderiv ℝ τ (e₁.extend I (χ x))).comp
            (fderiv ℝ (e₁.extend I ∘ χ ∘ (e_init.extend I).symm) ξ₀) := by
      intro χ hχ hχ₁ hχ_cb
      have hx_src' : x ∈ (e_init.extend I).source := by rw [e_init.extend_source]; exact hx_init
      have hξ₀_tgt : ξ₀ ∈ (e_init.extend I).target := (e_init.extend I).map_source hx_src'
      have hopen_init : IsOpen (e_init.extend I).target := by
        rw [e_init.extend_target, I.range_eq_univ, inter_univ]
        exact e_init.open_target.preimage I.continuous_symm
      have hsymm_cont : ContinuousOn (e_init.extend I).symm (e_init.extend I).target := by
        have heq : (e_init.extend I).target = I '' e_init.target := by
          rw [e_init.extend_target, I.image_eq, I.range_eq_univ, inter_univ]
        rw [heq]
        exact (contMDiffOn_extend_symm (I := I) he_init1).continuousOn
      have hpre₁ : (e_init.extend I).target ∩
          (e_init.extend I).symm ⁻¹' (χ ⁻¹' e₁.source) ∈ 𝓝 ξ₀ := by
        refine (hsymm_cont.isOpen_inter_preimage hopen_init
          (e₁.open_source.preimage hχ.continuous)).mem_nhds ⟨hξ₀_tgt, ?_⟩
        rw [mem_preimage, mem_preimage, (e_init.extend I).left_inv hx_src']
        exact hχ₁
      have hev_eq : (e₂.extend I ∘ χ ∘ (e_init.extend I).symm) =ᶠ[𝓝 ξ₀]
          τ ∘ (e₁.extend I ∘ χ ∘ (e_init.extend I).symm) := by
        filter_upwards [hpre₁] with ξ hξ
        simp only [Function.comp_apply, τ, ModelWithCorners.extendCoordChange,
          PartialEquiv.trans_apply]
        have hy₁ : χ ((e_init.extend I).symm ξ) ∈ (e₁.extend I).source := by
          rw [e₁.extend_source]; exact hξ.2
        rw [(e₁.extend I).left_inv hy₁]
      have hinv_ξ₀ : (e_init.extend I).symm ξ₀ = x := (e_init.extend I).left_inv hx_src'
      have hval_ξ₀ : (e₁.extend I ∘ χ ∘ (e_init.extend I).symm) ξ₀ = e₁.extend I (χ x) := by
        change e₁.extend I (χ ((e_init.extend I).symm ξ₀)) = e₁.extend I (χ x)
        rw [hinv_ξ₀]
      have hχ_c1 : DifferentiableAt ℝ (e₁.extend I ∘ χ ∘ (e_init.extend I).symm) ξ₀ := by
        have hsymm_md : ContMDiffAt 𝓘(ℝ, E) I 1 (e_init.extend I).symm ξ₀ := by
          have heq : (e_init.extend I).target = I '' e_init.target := by
            rw [e_init.extend_target, I.image_eq, I.range_eq_univ, inter_univ]
          have h := contMDiffOn_extend_symm (I := I) he_init1
          rw [← heq] at h
          exact h.contMDiffAt (hopen_init.mem_nhds hξ₀_tgt)
        have hχ_md_at : ContMDiffAt I I 1 χ x := hχ.contMDiffAt
        have he₁_md : ContMDiffAt I 𝓘(ℝ, E) 1 (e₁.extend I) (χ x) :=
          (e₁.contMDiffOn_extend (I := I) he₁1).contMDiffAt (e₁.open_source.mem_nhds hχ₁)
        have htot : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1
            (e₁.extend I ∘ χ ∘ (e_init.extend I).symm) ξ₀ :=
          he₁_md.comp_of_eq (hχ_md_at.comp_of_eq hsymm_md hinv_ξ₀)
            (by change χ ((e_init.extend I).symm ξ₀) = χ x; rw [hinv_ξ₀])
        exact (contMDiffAt_iff_contDiffAt.1 htot).differentiableAt one_ne_zero
      have hτ_diff' : DifferentiableAt ℝ τ ((e₁.extend I ∘ χ ∘ (e_init.extend I).symm) ξ₀) := by
        rw [hval_ξ₀]; exact hτ_diff_cb _ hχ_cb
      rw [hev_eq.fderiv_eq, (hτ_diff'.hasFDerivAt.comp ξ₀ hχ_c1.hasFDerivAt).fderiv, hval_ξ₀]
    rw [hcomp_fderiv ψ_t hψ_md hψ_src₁ hzg_cb,
      hcomp_fderiv φ_t hφ_md (hK_dst₁ hφ_K) hzf_cb]
    set D_g := fderiv ℝ (e₁.extend I ∘ ψ_t ∘ (e_init.extend I).symm) ξ₀
    set D_f := fderiv ℝ (e₁.extend I ∘ φ_t ∘ (e_init.extend I).symm) ξ₀
    have hsplit : (fderiv ℝ τ z_g).comp D_g - (fderiv ℝ τ z_f).comp D_f =
        (fderiv ℝ τ z_g).comp (D_g - D_f) + (fderiv ℝ τ z_g - fderiv ℝ τ z_f).comp D_f := by
      ext v; simp [sub_eq_add_neg, add_assoc]
    have hdτ_diff : ‖fderiv ℝ τ z_g - fderiv ℝ τ z_f‖ ≤ B'_τ * η := by
      calc ‖fderiv ℝ τ z_g - fderiv ℝ τ z_f‖
          ≤ B'_τ * ‖z_g - z_f‖ :=
            (convex_closedBall z_f r_τ).norm_image_sub_le_of_norm_fderiv_le
              hd2τ_diff_cb hd2τ_bound hzf_cb hzg_cb
        _ ≤ B'_τ * η := mul_le_mul_of_nonneg_left hd0 hB'τ_nn
    rw [hsplit]
    calc ‖(fderiv ℝ τ z_g).comp (D_g - D_f) + (fderiv ℝ τ z_g - fderiv ℝ τ z_f).comp D_f‖
        ≤ ‖(fderiv ℝ τ z_g).comp (D_g - D_f)‖ + ‖(fderiv ℝ τ z_g - fderiv ℝ τ z_f).comp D_f‖ :=
          norm_add_le _ _
      _ ≤ ‖fderiv ℝ τ z_g‖ * ‖D_g - D_f‖ + ‖fderiv ℝ τ z_g - fderiv ℝ τ z_f‖ * ‖D_f‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ B_τ * η + (B'_τ * η) * M_D :=
          add_le_add (mul_le_mul (hdτ_bound z_g hzg_cb) hd1 (norm_nonneg _) hBτ_nn)
            (mul_le_mul hdτ_diff hDf_le (norm_nonneg _) (mul_nonneg hB'τ_nn hη_pos.le))
      _ ≤ C_lip * η := by
          have hle : B_τ + B'_τ * M_D ≤ C_lip := by
            dsimp only [C_lip]; linarith [hMD_nn]
          calc B_τ * η + (B'_τ * η) * M_D = (B_τ + B'_τ * M_D) * η := by ring
            _ ≤ C_lip * η := mul_le_mul_of_nonneg_right hle hη_pos.le
      _ ≤ δ := hη_Clip

omit [IsManifold I 2 M] [IsManifold I 3 M] in
/-- Position bootstrap on a single chart step: if `φ` stays in `closedBall z₀ r` inside
`e_step.extend I '' L_step` (which contains `closedBall z₀ (2 * r)`), `f` is `C²` with `‖fderiv ℝ
(chartVecField e_step f)‖ ≤ K_f` on `closedBall z₀ (2 * r)`, and `IsC1CloseOnChart I e_step L_step ε
f g` with `(δ_in + ε * (t₁ - t₀)) * exp (K_f * (t₁ - t₀)) ≤ r / 2`, then any complete `C¹` flow `ψ`
of `g` starting within `δ_in` of `φ t₀ x` stays in `e_step.source` and `closedBall z₀ (3 * r / 2)`
on `[t₀, t₁]`. -/
private lemma manifold_single_chart_position_bootstrap [FiniteDimensional ℝ E]
    {f g : (x : M) → TangentSpace I x}
    (hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    (hgc : TauCeti.IsCompleteVectorField g)
    {e_step : OpenPartialHomeomorph M H}
    (he_step1 : e_step ∈ IsManifold.maximalAtlas I 1 M)
    {z₀ : E} {r K_f ε δ_in : ℝ} (hr : 0 < r) (hKf_nn : 0 ≤ K_f)
    (hB₂_U : closedBall z₀ (2 * r) ⊆ (e_step.extend I).target)
    (hwf_lip : LipschitzOnWith ⟨K_f, hKf_nn⟩ (chartVecField e_step f) (closedBall z₀ (2 * r)))
    (hε : 0 ≤ ε)
    (hclose0 : ∀ z ∈ closedBall z₀ (2 * r),
      ‖chartVecField e_step g z - chartVecField e_step f z‖ ≤ ε)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) {x : M}
    (hφ_ball : ∀ t ∈ Icc t₀ t₁,
      TauCeti.globalFlow f hf1 hfc t x ∈ e_step.source ∧
      e_step.extend I (TauCeti.globalFlow f hf1 hfc t x) ∈ closedBall z₀ r)
    (hδ_in : 0 ≤ δ_in)
    (hψ0_src : TauCeti.globalFlow g hg hgc t₀ x ∈ e_step.source)
    (hd0 : ‖e_step.extend I (TauCeti.globalFlow g hg hgc t₀ x) -
      e_step.extend I (TauCeti.globalFlow f hf1 hfc t₀ x)‖ ≤ δ_in)
    (hsmall_r : (δ_in + ε * (t₁ - t₀)) * Real.exp (K_f * (t₁ - t₀)) ≤ r / 2) :
    let φ := TauCeti.globalFlow f hf1 hfc
    let ψ := TauCeti.globalFlow g hg hgc
    ∀ t ∈ Icc t₀ t₁,
      ψ t x ∈ e_step.source ∧
      e_step.extend I (ψ t x) ∈ closedBall z₀ (3 * r / 2) ∧
      ‖e_step.extend I (ψ t x) - e_step.extend I (φ t x)‖ ≤
        (δ_in + ε * (t₁ - t₀)) * Real.exp (K_f * (t₁ - t₀)) := by
  intro φ ψ
  set Δt := t₁ - t₀
  have hΔt : 0 ≤ Δt := sub_nonneg.2 ht₀₁
  let E_pos := Real.exp (K_f * Δt)
  let S_orb : Set ℝ := {s ∈ Icc t₀ t₁ | ∀ τ ∈ Icc t₀ s,
    ψ τ x ∈ e_step.source ∧ e_step.extend I (ψ τ x) ∈ closedBall z₀ (2 * r)}
  have ht₀_S : t₀ ∈ S_orb := by
    refine ⟨⟨le_rfl, ht₀₁⟩, fun τ hτ ↦ ?_⟩
    have hτ_eq : τ = t₀ := le_antisymm hτ.2 hτ.1
    rw [hτ_eq]
    refine ⟨hψ0_src, ?_⟩
    rw [mem_closedBall_iff_norm]
    have hφ0 := mem_closedBall_iff_norm.1 (hφ_ball t₀ ⟨le_rfl, ht₀₁⟩).2
    have hδ_le_r : δ_in ≤ r / 2 := by
      have h1 : 1 ≤ E_pos := Real.one_le_exp (mul_nonneg hKf_nn hΔt)
      calc δ_in ≤ (δ_in + ε * Δt) * 1 := by linarith [mul_nonneg hε hΔt]
        _ ≤ (δ_in + ε * Δt) * E_pos := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ r / 2 := hsmall_r
    calc ‖e_step.extend I (ψ t₀ x) - z₀‖
        = ‖(e_step.extend I (ψ t₀ x) - e_step.extend I (φ t₀ x)) +
            (e_step.extend I (φ t₀ x) - z₀)‖ := by congr 1; abel
      _ ≤ ‖e_step.extend I (ψ t₀ x) - e_step.extend I (φ t₀ x)‖ +
            ‖e_step.extend I (φ t₀ x) - z₀‖ := norm_add_le _ _
      _ ≤ δ_in + r := add_le_add hd0 hφ0
      _ ≤ 2 * r := by linarith
  have hstep_on_S : ∀ {s : ℝ}, s ∈ S_orb → ∀ τ ∈ Icc t₀ s,
      e_step.extend I (ψ τ x) ∈ closedBall z₀ (3 * r / 2) ∧
      ‖e_step.extend I (ψ τ x) - e_step.extend I (φ τ x)‖ ≤ (δ_in + ε * Δt) * E_pos := by
    intro s hs
    have hst : s - t₀ ≤ Δt := sub_le_sub_right hs.1.2 t₀
    have hs_le : (δ_in + ε * (s - t₀)) * Real.exp (K_f * (s - t₀)) ≤ (δ_in + ε * Δt) * E_pos :=
      mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hst hε) δ_in)
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hKf_nn))
        (Real.exp_nonneg _) (by positivity)
    have h_sub_s : ∀ τ ∈ Icc t₀ s,
        e_step.extend I (ψ τ x) ∈ closedBall z₀ (3 * r / 2) ∧
        ‖e_step.extend I (ψ τ x) - e_step.extend I (φ τ x)‖ ≤
          (δ_in + ε * (s - t₀)) * Real.exp (K_f * (s - t₀)) := by
      have hcont_ext : ContinuousOn (e_step.extend I) e_step.source := by
        simpa only [e_step.extend_source] using
          (e_step.contMDiffOn_extend (I := I) he_step1).continuousOn
      have h_ode : ∀ (h : (y : M) → TangentSpace I y)
          (hh : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, h y⟩ : TangentBundle I M)))
          (hhc : TauCeti.IsCompleteVectorField h) (τ : ℝ),
          TauCeti.globalFlow h hh hhc τ x ∈ e_step.source →
          HasDerivWithinAt (fun u ↦ e_step.extend I (TauCeti.globalFlow h hh hhc u x))
            (chartVecField e_step h (e_step.extend I (TauCeti.globalFlow h hh hhc τ x)))
            (Ici τ) τ := fun h hh hhc τ hsrc_τ ↦ by
        have hext_diff := ((e_step.contMDiffOn_extend (I := I) he_step1).mdifferentiableOn
          one_ne_zero _ hsrc_τ).mdifferentiableAt (e_step.open_source.mem_nhds hsrc_τ)
        have hd := TauCeti.Manifold.hasDerivAt_comp_curve hext_diff
          (TauCeti.isMIntegralCurve_globalFlow hh hhc x τ)
        have hzt := (e_step.extend I).map_source ((e_step.extend_source (I := I)).symm ▸ hsrc_τ)
        have hvec : mvfderiv I (e_step.extend I) (TauCeti.globalFlow h hh hhc τ x)
            (h (TauCeti.globalFlow h hh hhc τ x)) =
            chartVecField e_step h (e_step.extend I (TauCeti.globalFlow h hh hhc τ x)) := by
          rw [mvfderiv_apply_eq_mfderiv_apply, chartVecField_eq_mfderiv he_step1 h hzt,
            (e_step.extend I).left_inv ((e_step.extend_source (I := I)).symm ▸ hsrc_τ)]
        exact (hvec ▸ hd).hasDerivWithinAt
      exact euclidean_position_gronwall_bootstrap hr hKf_nn hwf_lip hε hclose0 hs.1.1
        (hcont_ext.comp (φ.continuous continuous_id continuous_const).continuousOn
          fun τ hτ ↦ (hφ_ball τ ⟨hτ.1, hτ.2.trans hs.1.2⟩).1)
        (hcont_ext.comp (ψ.continuous continuous_id continuous_const).continuousOn
          fun τ hτ ↦ (hs.2 τ hτ).1)
        (fun τ hτ ↦ h_ode f hf1 hfc τ (hφ_ball τ ⟨hτ.1, hτ.2.le.trans hs.1.2⟩).1)
        (fun τ hτ _ ↦ h_ode g hg hgc τ (hs.2 τ ⟨hτ.1, hτ.2.le⟩).1)
        (fun τ hτ ↦ (hφ_ball τ ⟨hτ.1, hτ.2.trans hs.1.2⟩).2) hδ_in hd0 (hs_le.trans hsmall_r)
    intro τ hτ; obtain ⟨hcb, hnorm⟩ := h_sub_s τ hτ; exact ⟨hcb, hnorm.trans hs_le⟩
  set T_orb := sSup S_orb
  have hT_lub : IsLUB S_orb T_orb := isLUB_csSup ⟨t₀, ht₀_S⟩ ⟨t₁, fun _ hs ↦ hs.1.2⟩
  have hT_Icc : T_orb ∈ Icc t₀ t₁ := ⟨hT_lub.1 ht₀_S, hT_lub.2 fun _ hs ↦ hs.1.2⟩
  let K_cb : Set M := (e_step.extend I).symm '' closedBall z₀ (2 * r)
  have hK_cb_comp : IsCompact K_cb := by
    have heq : (e_step.extend I).target = I '' e_step.target := by
      rw [e_step.extend_target, I.image_eq, I.range_eq_univ, inter_univ]
    exact (isCompact_closedBall z₀ (2 * r)).image_of_continuousOn
      ((heq ▸ contMDiffOn_extend_symm (I := I) he_step1).continuousOn.mono hB₂_U)
  have hT_S : T_orb ∈ S_orb := by
    refine ⟨hT_Icc, fun τ hτ ↦ ?_⟩
    rcases lt_or_eq_of_le hτ.2 with hlt | rfl
    · obtain ⟨s, hsS, hτs⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀_S⟩ hlt; exact hsS.2 τ ⟨hτ.1, hτs.le⟩
    · rcases eq_or_lt_of_le hT_Icc.1 with hT0 | hT0
      · exact hT0 ▸ ht₀_S.2 t₀ ⟨le_rfl, le_rfl⟩
      · have hIco_K : Ico t₀ T_orb ⊆ (fun u ↦ ψ u x) ⁻¹' K_cb := fun u hu ↦ by
          obtain ⟨s, hsS, hus⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀_S⟩ hu.2
          obtain ⟨hu_src, hu_cb⟩ := hsS.2 u ⟨hu.1, hus.le⟩
          exact ⟨e_step.extend I (ψ u x), hu_cb,
            (e_step.extend I).left_inv ((e_step.extend_source (I := I)).symm ▸ hu_src)⟩
        have hmem_K : ψ T_orb x ∈ K_cb := by
          have h := closure_minimal hIco_K
            (hK_cb_comp.isClosed.preimage (ψ.continuous continuous_id continuous_const))
          rw [closure_Ico hT0.ne] at h; exact h ⟨hT_Icc.1, le_rfl⟩
        obtain ⟨z, hz_cb, hsymm_z⟩ := hmem_K
        have hz_U : z ∈ (e_step.extend I).target := hB₂_U hz_cb
        have hsrc : ψ T_orb x ∈ e_step.source := by
          have h := (e_step.extend I).map_target hz_U; rwa [e_step.extend_source, hsymm_z] at h
        exact ⟨hsrc, by rw [← hsymm_z, (e_step.extend I).right_inv hz_U]; exact hz_cb⟩
  have hT_eq : T_orb = t₁ := by
    by_contra hne
    have hT_lt : T_orb < t₁ := lt_of_le_of_ne hT_Icc.2 hne
    have hball_2r : e_step.extend I (ψ T_orb x) ∈ ball z₀ (2 * r) :=
      (closedBall_subset_ball (by linarith)) (hstep_on_S hT_S T_orb ⟨hT_Icc.1, le_rfl⟩).1
    have hcont_ψ : Continuous (fun u ↦ ψ u x) := ψ.continuous continuous_id continuous_const
    have hcont_ext : ContinuousAt (e_step.extend I) (ψ T_orb x) :=
      ((e_step.contMDiffOn_extend (I := I) he_step1).continuousOn).continuousAt
        (e_step.open_source.mem_nhds (hT_S.2 T_orb ⟨hT_Icc.1, le_rfl⟩).1)
    obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.1 ((hcont_ψ.continuousAt.eventually
      (e_step.open_source.mem_nhds (hT_S.2 T_orb ⟨hT_Icc.1, le_rfl⟩).1)).and
      ((hcont_ext.comp (f := fun u ↦ ψ u x) hcont_ψ.continuousAt).eventually
        (isOpen_ball.mem_nhds hball_2r)))
    let δ := min (t₁ - T_orb) (ρ / 2)
    have hδ_pos : 0 < δ := lt_min (sub_pos.2 hT_lt) (half_pos hρ)
    have hmem_S : T_orb + δ ∈ S_orb := by
      refine ⟨⟨hT_Icc.1.trans (by linarith), by linarith [min_le_left (t₁ - T_orb) (ρ / 2)]⟩,
        fun τ hτ ↦ ?_⟩
      rcases le_or_gt τ T_orb with hτT | hτT
      · exact hT_S.2 τ ⟨hτ.1, hτT⟩
      · have hδ_ρ : δ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
        obtain ⟨h1, h2⟩ := hρ_sub (by
          rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hτT)]; linarith [hτ.2])
        exact ⟨h1, ball_subset_closedBall h2⟩
    exact absurd (hT_lub.1 hmem_S) (by linarith)
  exact fun t ht ↦ ⟨(hT_eq ▸ hT_S).2 t ht |>.1, hstep_on_S (hT_eq ▸ hT_S) t ht⟩

end ManifoldFlowStability

section ParamChoice

private lemma single_chart_step_param_choice
    {r K_f K'_f M_Df Δt δ_out : ℝ}
    (hr : 0 < r) (hKf_nn : 0 ≤ K_f) (hK'f_nn : 0 ≤ K'_f) (hMDf_nn : 0 ≤ M_Df)
    (hΔt : 0 ≤ Δt) (hδ_out : 0 < δ_out) :
    ∃ δ_in > (0 : ℝ), ∃ ε > (0 : ℝ),
      ε ≤ 1 ∧
      (δ_in + ε * Δt) * Real.exp (K_f * Δt) ≤ r / 2 ∧
      (δ_in + ε * Δt) * Real.exp (K_f * Δt) ≤ δ_out ∧
      ∀ s, 0 ≤ s → s ≤ Δt →
        (δ_in + (ε + K'_f * ((δ_in + ε * Δt) * Real.exp (K_f * Δt))) * M_Df * s) *
          Real.exp ((K_f + 1) * s) ≤ δ_out := by
  obtain ⟨E_pos, hE_pos_eq⟩ : ∃ x : ℝ, x = Real.exp (K_f * Δt) := ⟨_, rfl⟩
  obtain ⟨E_der, hE_der_eq⟩ : ∃ x : ℝ, x = Real.exp ((K_f + 1) * Δt) := ⟨_, rfl⟩
  have hE_pos : 0 < E_pos := hE_pos_eq ▸ Real.exp_pos _
  have hE_der : 0 < E_der := hE_der_eq ▸ Real.exp_pos _
  obtain ⟨η₀_max, hη₀_max_eq⟩ : ∃ x : ℝ, x = min (r / 2)
      (min δ_out (δ_out / (4 * E_der * ((K'_f + 1) * (M_Df + 1) * (Δt + 1))))) := ⟨_, rfl⟩
  have hη₀_max_pos : 0 < η₀_max :=
    hη₀_max_eq ▸ lt_min (half_pos hr) (lt_min hδ_out (div_pos hδ_out (by positivity)))
  obtain ⟨δ_in, hδ_in_eq⟩ :
      ∃ x : ℝ, x = min (η₀_max / (2 * E_pos)) (δ_out / (2 * E_der)) := ⟨_, rfl⟩
  have hδ_in_pos : 0 < δ_in :=
    hδ_in_eq ▸ lt_min (div_pos hη₀_max_pos (by positivity)) (div_pos hδ_out (by positivity))
  obtain ⟨ε, hε_eq⟩ : ∃ x : ℝ, x = min 1 (min (η₀_max / (2 * E_pos * (Δt + 1)))
      (δ_out / (4 * E_der * ((M_Df + 1) * (Δt + 1))))) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := hε_eq ▸ lt_min zero_lt_one
    (lt_min (div_pos hη₀_max_pos (by positivity)) (div_pos hδ_out (by positivity)))
  have hsmall_η₀ : (δ_in + ε * Δt) * E_pos ≤ η₀_max := by
    have h1 : δ_in * E_pos ≤ η₀_max / 2 :=
      ((mul_le_mul_of_nonneg_right (hδ_in_eq ▸ min_le_left _ _) hE_pos.le).trans_eq
        (by field_simp [hE_pos.ne']))
    have h2 : ε * Δt * E_pos ≤ η₀_max / 2 := by
      have hle : ε ≤ η₀_max / (2 * E_pos * (Δt + 1)) :=
        hε_eq ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hne1 : Δt + 1 ≠ 0 := by positivity
      calc ε * Δt * E_pos
          ≤ η₀_max / (2 * E_pos * (Δt + 1)) * (Δt + 1) * E_pos :=
            mul_le_mul_of_nonneg_right (mul_le_mul hle (le_add_of_nonneg_right zero_le_one) hΔt
              (div_nonneg hη₀_max_pos.le (by positivity))) hE_pos.le
        _ = η₀_max / 2 := by field_simp [hE_pos.ne', hne1]
    linarith
  have hr2 : (δ_in + ε * Δt) * Real.exp (K_f * Δt) ≤ r / 2 :=
    hE_pos_eq ▸ hsmall_η₀.trans (hη₀_max_eq ▸ min_le_left _ _)
  have hδ_le : (δ_in + ε * Δt) * Real.exp (K_f * Δt) ≤ δ_out :=
    hE_pos_eq ▸ hsmall_η₀.trans (hη₀_max_eq ▸ (min_le_right _ _).trans (min_le_left _ _))
  refine ⟨δ_in, hδ_in_pos, ε, hε_pos, hε_eq ▸ min_le_left _ _, hr2, hδ_le, fun s _hs0 hsΔ ↦ ?_⟩
  obtain ⟨η₀_act, hη₀_act_eq⟩ : ∃ x : ℝ, x = (δ_in + ε * Δt) * E_pos := ⟨_, rfl⟩
  rw [← hE_pos_eq, ← hη₀_act_eq]
  have hη₀_act_nn : 0 ≤ η₀_act := hη₀_act_eq ▸ by positivity
  have hq : ∀ {a b c : ℝ}, 0 ≤ a → 0 ≤ b → 0 < c → b ≤ c →
      a ≤ δ_out / (4 * E_der * c) → a * b * E_der ≤ δ_out / 4 := by
    intro a b c ha hb hc hbc hle
    calc a * b * E_der ≤ (δ_out / (4 * E_der * c) * c) * E_der :=
          mul_le_mul_of_nonneg_right (mul_le_mul hle hbc hb (div_nonneg hδ_out.le (by positivity)))
            hE_der.le
      _ = δ_out / 4 := by field_simp [hE_der.ne', hc.ne']
  have hterm1 : δ_in * E_der ≤ δ_out / 2 :=
    ((mul_le_mul_of_nonneg_right (hδ_in_eq ▸ min_le_right _ _) hE_der.le).trans_eq
      (by field_simp [hE_der.ne']))
  have hterm2 : ε * M_Df * Δt * E_der ≤ δ_out / 4 := by
    rw [mul_assoc ε M_Df Δt]
    exact hq hε_pos.le (mul_nonneg hMDf_nn hΔt) (by positivity)
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_right zero_le_one)
        hΔt (by positivity)) (hε_eq ▸ (min_le_right _ _).trans (min_le_right _ _))
  have hterm3 : K'_f * η₀_act * M_Df * Δt * E_der ≤ δ_out / 4 := by
    rw [show K'_f * η₀_act * M_Df * Δt * E_der = η₀_act * (K'_f * M_Df * Δt) * E_der by ring]
    have hKM : K'_f * M_Df * Δt ≤ (K'_f + 1) * (M_Df + 1) * (Δt + 1) :=
      mul_le_mul (mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (le_add_of_nonneg_right zero_le_one) hMDf_nn (by positivity))
        (le_add_of_nonneg_right zero_le_one) hΔt (by positivity)
    exact hq hη₀_act_nn (mul_nonneg (mul_nonneg hK'f_nn hMDf_nn) hΔt) (by positivity) hKM
      (hη₀_act_eq ▸ hsmall_η₀.trans (hη₀_max_eq ▸ (min_le_right _ _).trans (min_le_right _ _)))
  have hexp_le : Real.exp ((K_f + 1) * s) ≤ E_der :=
    hE_der_eq ▸ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsΔ (by positivity))
  calc (δ_in + (ε + K'_f * η₀_act) * M_Df * s) * Real.exp ((K_f + 1) * s)
      ≤ (δ_in + (ε + K'_f * η₀_act) * M_Df * Δt) * E_der :=
        mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hsΔ (mul_nonneg
          (add_nonneg hε_pos.le (mul_nonneg hK'f_nn hη₀_act_nn)) hMDf_nn)) δ_in)
          hexp_le (Real.exp_nonneg _) (by positivity)
    _ = δ_in * E_der + ε * M_Df * Δt * E_der + K'_f * η₀_act * M_Df * Δt * E_der := by ring
    _ ≤ δ_out / 2 + δ_out / 4 + δ_out / 4 := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = δ_out := by ring

end ParamChoice

section ManifoldFlowStabilityStep

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M] [IsManifold I 3 M]
  [BoundarylessManifold I M]

omit [CompleteSpace E] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [IsManifold I 3 M]
  [BoundarylessManifold I M] in
private lemma isOpen_extend_target' (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (e : OpenPartialHomeomorph M H) : IsOpen (e.extend I).target := by
  rw [e.extend_target, I.range_eq_univ, inter_univ]; exact e.open_target.preimage I.continuous_symm

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [IsManifold I 3 M]
  [BoundarylessManifold I M] in
private lemma continuousOn_extend_symm' {e : OpenPartialHomeomorph M H}
    (he1 : e ∈ IsManifold.maximalAtlas I 1 M) :
    ContinuousOn (e.extend I).symm (e.extend I).target := by
  have heq : (e.extend I).target = I '' e.target := by
    rw [e.extend_target, I.image_eq, I.range_eq_univ, inter_univ]
  rw [heq]; exact (contMDiffOn_extend_symm (I := I) he1).continuousOn

omit [CompleteSpace E] [I.Boundaryless] [T2Space M] [IsManifold I 1 M] [IsManifold I 3 M]
  [BoundarylessManifold I M] in
private lemma continuousOn_extend' {e : OpenPartialHomeomorph M H}
    (he1 : e ∈ IsManifold.maximalAtlas I 1 M) : ContinuousOn (e.extend I) e.source := by
  simpa only [e.extend_source] using (e.contMDiffOn_extend (I := I) he1).continuousOn

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [IsManifold I 3 M]
  [BoundarylessManifold I M] in
private lemma isOpen_chart_flow_domain {e_init e_step : OpenPartialHomeomorph M H}
    (he_init : e_init ∈ IsManifold.maximalAtlas I 1 M) (χ : Flow ℝ M) :
    IsOpen {p : E × ℝ |
      p.1 ∈ (e_init.extend I).target ∧ χ p.2 ((e_init.extend I).symm p.1) ∈ e_step.source} := by
  rw [isOpen_iff_mem_nhds]; rintro ⟨ξ, t⟩ ⟨hξ_t, hχ_s⟩
  have h1 : (e_init.extend I).target ×ˢ (univ : Set ℝ) ∈ 𝓝 (ξ, t) :=
    ((isOpen_extend_target' I e_init).prod isOpen_univ).mem_nhds ⟨hξ_t, trivial⟩
  have hcont_at : ContinuousAt (fun p : E × ℝ ↦ χ p.2 ((e_init.extend I).symm p.1)) (ξ, t) :=
    ContinuousAt.comp (f := fun p : E × ℝ ↦ (p.2, (e_init.extend I).symm p.1))
      χ.cont'.continuousAt (continuousAt_snd.prodMk (ContinuousAt.comp (f := Prod.fst)
        ((continuousOn_extend_symm' he_init).continuousAt
          ((isOpen_extend_target' I e_init).mem_nhds hξ_t)) continuousAt_fst))
  filter_upwards [h1, hcont_at.eventually (e_step.open_source.mem_nhds hχ_s)] with p hp1 hp2
  exact ⟨hp1.1, hp2⟩

omit [IsManifold I 3 M] in
private lemma exists_chart_flow_fderiv_bound
    {f : (x : M) → TangentSpace I x}
    (hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {e_init e_step : OpenPartialHomeomorph M H}
    (he_init1 : e_init ∈ IsManifold.maximalAtlas I 1 M)
    (he_step1 : e_step ∈ IsManifold.maximalAtlas I 1 M)
    {V₀ : Set M} (hV₀_comp : IsCompact V₀) (hV₀_sub : V₀ ⊆ e_init.source)
    {t₀ t₁ : ℝ} (hφ_src : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ V₀,
      TauCeti.globalFlow f hf1 hfc t x ∈ e_step.source) :
    let φ := TauCeti.globalFlow f hf1 hfc
    let F_f : ℝ → E → E := fun t ξ ↦ e_step.extend I (φ t ((e_init.extend I).symm ξ))
    let W_all : Set (E × ℝ) :=
      {p | p.1 ∈ (e_init.extend I).target ∧ φ p.2 ((e_init.extend I).symm p.1) ∈ e_step.source}
    IsOpen W_all ∧ ContDiffOn ℝ 1 (fun p : E × ℝ ↦ F_f p.2 p.1) W_all ∧
    (∀ p ∈ W_all, HasDerivAt (fun s ↦ F_f s p.1) (chartVecField e_step f (F_f p.2 p.1)) p.2) ∧
    ∃ M_Df : ℝ, 0 ≤ M_Df ∧ ∀ t ∈ Icc t₀ t₁, ∀ x ∈ V₀,
      ‖fderiv ℝ (F_f t) (e_init.extend I x)‖ ≤ M_Df := by
  intro φ F_f W_all
  have hW_all_open : IsOpen W_all := isOpen_chart_flow_domain he_init1 φ
  obtain ⟨hFf_c1_W, hFf_ode_W⟩ := contDiffOn_and_hasDerivAt_chart_globalFlow hf1 hfc
    he_init1 he_step1 (W := W_all) (fun p hp ↦ hp.1) (fun p hp ↦ hp.2)
  have hK_W_sub : (e_init.extend I '' V₀) ×ˢ Icc t₀ t₁ ⊆ W_all := by
    rintro ⟨_, t⟩ ⟨⟨x, hxV, rfl⟩, ht⟩
    have hx_src : x ∈ (e_init.extend I).source := by rw [e_init.extend_source]; exact hV₀_sub hxV
    exact ⟨(e_init.extend I).map_source hx_src,
      by rw [(e_init.extend I).left_inv hx_src]; exact hφ_src t ht x hxV⟩
  obtain ⟨M_Df, hMDf_nn, hMDf_iter⟩ := hFf_c1_W.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    hW_all_open ((hV₀_comp.image_of_continuousOn
      ((continuousOn_extend' he_init1).mono hV₀_sub)).prod isCompact_Icc) hK_W_sub
  refine ⟨hW_all_open, hFf_c1_W, hFf_ode_W, M_Df, hMDf_nn, fun t ht x hxV ↦ ?_⟩
  have hp_mem : (e_init.extend I x, t) ∈ (e_init.extend I '' V₀) ×ˢ Icc t₀ t₁ := ⟨⟨x, hxV, rfl⟩, ht⟩
  have hdiff : DifferentiableAt ℝ (fun p : E × ℝ ↦ F_f p.2 p.1) (e_init.extend I x, t) :=
    ((hFf_c1_W _ (hK_W_sub hp_mem)).differentiableWithinAt one_ne_zero).differentiableAt
      (hW_all_open.mem_nhds (hK_W_sub hp_mem))
  have hcomp := fderiv_comp (𝕜 := ℝ) (e_init.extend I x) hdiff
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) (e_init.extend I x) t).differentiableAt
  rw [(hasFDerivAt_prodMk_left (𝕜 := ℝ) (e_init.extend I x) t).fderiv] at hcomp
  change fderiv ℝ (F_f t) (e_init.extend I x) =
    (fderiv ℝ (fun p : E × ℝ ↦ F_f p.2 p.1) (e_init.extend I x, t)).comp
      (ContinuousLinearMap.inl ℝ E ℝ) at hcomp
  rw [hcomp]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul ?_
    (ContinuousLinearMap.norm_inl_le_one ℝ E ℝ) (norm_nonneg _) hMDf_nn).trans_eq (mul_one _))
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hMDf_iter 1 le_rfl _ hp_mem

omit [IsManifold I 3 M] in
private lemma manifold_single_chart_fderiv_bound_at
    {f g : (x : M) → TangentSpace I x}
    (hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
    (hgc : TauCeti.IsCompleteVectorField g)
    {e_init e_step : OpenPartialHomeomorph M H}
    (he_init1 : e_init ∈ IsManifold.maximalAtlas I 1 M)
    (he_step1 : e_step ∈ IsManifold.maximalAtlas I 1 M)
    {z₀ : E} {r K_f K'_f ε δ_in M_Df : ℝ} (hr : 0 < r)
    (hU_open : IsOpen (e_step.extend I).target)
    (hB₂_U : closedBall z₀ (2 * r) ⊆ (e_step.extend I).target)
    (hwf_c2 : ContDiffOn ℝ 2 (chartVecField e_step f) (e_step.extend I).target)
    (hwg_c1 : ContDiffOn ℝ 1 (chartVecField e_step g) (e_step.extend I).target)
    (hKf_nn : 0 ≤ K_f) (hK'f_nn : 0 ≤ K'_f)
    (hKf : ∀ z ∈ closedBall z₀ (2 * r), ‖fderiv ℝ (chartVecField e_step f) z‖ ≤ K_f)
    (hK'f : ∀ z ∈ closedBall z₀ (2 * r), ‖fderiv ℝ (fderiv ℝ (chartVecField e_step f)) z‖ ≤ K'_f)
    (hε_nn : 0 ≤ ε) (hε_le1 : ε ≤ 1)
    (hclose1 : ∀ z ∈ closedBall z₀ (2 * r),
      ‖fderiv ℝ (chartVecField e_step g) z - fderiv ℝ (chartVecField e_step f) z‖ ≤ ε)
    {W_all : Set (E × ℝ)} (hW_all_open : IsOpen W_all)
    (hW_all_eq : W_all = {p | p.1 ∈ (e_init.extend I).target ∧
      TauCeti.globalFlow f hf1 hfc p.2 ((e_init.extend I).symm p.1) ∈ e_step.source})
    (hFf_c1_W : ContDiffOn ℝ 1 (fun p : E × ℝ ↦
      e_step.extend I (TauCeti.globalFlow f hf1 hfc p.2 ((e_init.extend I).symm p.1))) W_all)
    (hFf_ode_W : ∀ p ∈ W_all, HasDerivAt (fun s ↦
      e_step.extend I (TauCeti.globalFlow f hf1 hfc s ((e_init.extend I).symm p.1)))
      (chartVecField e_step f (e_step.extend I
        (TauCeti.globalFlow f hf1 hfc p.2 ((e_init.extend I).symm p.1)))) p.2)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁) {x : M} (hx_init : x ∈ e_init.source)
    (hφ_ball : ∀ t ∈ Icc t₀ t₁,
      TauCeti.globalFlow f hf1 hfc t x ∈ e_step.source ∧
      e_step.extend I (TauCeti.globalFlow f hf1 hfc t x) ∈ closedBall z₀ r)
    (hψ_orbit : ∀ t ∈ Icc t₀ t₁,
      TauCeti.globalFlow g hg hgc t x ∈ e_step.source ∧
      e_step.extend I (TauCeti.globalFlow g hg hgc t x) ∈ closedBall z₀ (3 * r / 2) ∧
      ‖e_step.extend I (TauCeti.globalFlow g hg hgc t x) -
        e_step.extend I (TauCeti.globalFlow f hf1 hfc t x)‖ ≤
        (δ_in + ε * (t₁ - t₀)) * Real.exp (K_f * (t₁ - t₀)))
    (hMDf_nn : 0 ≤ M_Df)
    (hMDf : ∀ t ∈ Icc t₀ t₁, ‖fderiv ℝ (fun ξ ↦ e_step.extend I
      (TauCeti.globalFlow f hf1 hfc t ((e_init.extend I).symm ξ))) (e_init.extend I x)‖ ≤ M_Df)
    (hδ_in_nn : 0 ≤ δ_in)
    (hd1 : ‖fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow g hg hgc t₀ ∘ (e_init.extend I).symm)
        (e_init.extend I x) -
      fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow f hf1 hfc t₀ ∘ (e_init.extend I).symm)
        (e_init.extend I x)‖ ≤ δ_in) :
    ∀ t ∈ Icc t₀ t₁,
      ‖fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow g hg hgc t ∘ (e_init.extend I).symm)
          (e_init.extend I x) -
        fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow f hf1 hfc t ∘ (e_init.extend I).symm)
          (e_init.extend I x)‖ ≤
        (δ_in + (ε + K'_f * ((δ_in + ε * (t₁ - t₀)) * Real.exp (K_f * (t₁ - t₀)))) *
          M_Df * (t₁ - t₀)) * Real.exp ((K_f + 1) * (t₁ - t₀)) := by
  have hx_init_src : x ∈ (e_init.extend I).source := by rw [e_init.extend_source]; exact hx_init
  have hξ₀_tgt := (e_init.extend I).map_source hx_init_src
  have hinv_ξ₀ := (e_init.extend I).left_inv hx_init_src
  have htube_sub : ({e_init.extend I x} : Set E) ×ˢ Icc t₀ t₁ ⊆ W_all ∩
      {p : E × ℝ | p.1 ∈ (e_init.extend I).target ∧
        TauCeti.globalFlow g hg hgc p.2 ((e_init.extend I).symm p.1) ∈ e_step.source} := by
    rintro ⟨ξ, t⟩ ⟨hξ, ht⟩; obtain rfl := mem_singleton_iff.1 hξ; rw [hW_all_eq]
    exact ⟨⟨hξ₀_tgt, by rw [hinv_ξ₀]; exact (hφ_ball t ht).1⟩,
      ⟨hξ₀_tgt, by rw [hinv_ξ₀]; exact (hψ_orbit t ht).1⟩⟩
  obtain ⟨V_ξ, J_t, hV_open, hJ_open, hξ₀_V, hIcc_J, hprod_sub⟩ := generalized_tube_lemma
    isCompact_singleton isCompact_Icc
    (hW_all_open.inter (isOpen_chart_flow_domain he_init1 (TauCeti.globalFlow g hg hgc))) htube_sub
  obtain ⟨r_a, hr_a, hba⟩ := Metric.isOpen_iff.1 hJ_open t₀ (hIcc_J ⟨le_rfl, ht₀₁⟩)
  obtain ⟨r_b, hr_b, hbb⟩ := Metric.isOpen_iff.1 hJ_open t₁ (hIcc_J ⟨ht₀₁, le_rfl⟩)
  have hIoo_sub_J : Ioo (t₀ - r_a) (t₁ + r_b) ⊆ J_t := fun s hs ↦ by
    rcases lt_or_ge s t₀ with hlt0 | hge0
    · refine hba ?_; rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_neg (sub_neg.2 hlt0)]
      linarith [hs.1]
    · rcases le_or_gt s t₁ with hle1 | hgt1
      · exact hIcc_J ⟨hge0, hle1⟩
      · refine hbb ?_; rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hgt1)]
        linarith [hs.2]
  have hsub_both : V_ξ ×ˢ Ioo (t₀ - r_a) (t₁ + r_b) ⊆ W_all ∩
      {p : E × ℝ | p.1 ∈ (e_init.extend I).target ∧
        TauCeti.globalFlow g hg hgc p.2 ((e_init.extend I).symm p.1) ∈ e_step.source} :=
    (Set.prod_mono Subset.rfl hIoo_sub_J).trans hprod_sub
  obtain ⟨hFg_c1, hFg_ode⟩ := contDiffOn_and_hasDerivAt_chart_globalFlow hg hgc he_init1 he_step1
    (W := V_ξ ×ˢ Ioo (t₀ - r_a) (t₁ + r_b))
    (fun p hp ↦ (hsub_both hp).2.1) (fun p hp ↦ (hsub_both hp).2.2)
  have hη₀_act_nn : 0 ≤ (δ_in + ε * (t₁ - t₀)) * Real.exp (K_f * (t₁ - t₀)) :=
    have : 0 ≤ t₁ - t₀ := sub_nonneg.2 ht₀₁; by positivity
  exact euclidean_fderiv_gronwall_step hU_open hV_open
    (sub_lt_self t₀ hr_a) ht₀₁ (lt_add_of_pos_right t₁ hr_b) (hξ₀_V (mem_singleton _)) hB₂_U
    hwf_c2 hwg_c1 hKf_nn hK'f_nn hKf hK'f hε_nn hε_le1 hclose1
    (hFf_c1_W.mono fun p hp ↦ (hsub_both hp).1) hFg_c1
    (fun t ht ξ hξ ↦ by
      have hp := (hsub_both (show (ξ, t) ∈ V_ξ ×ˢ Ioo (t₀ - r_a) (t₁ + r_b) from ⟨hξ, ht⟩)).1
      rw [hW_all_eq] at hp
      exact (e_step.extend I).map_source ((e_step.extend_source (I := I)).symm ▸ hp.2))
    (fun t ht ξ hξ ↦ (e_step.extend I).map_source ((e_step.extend_source (I := I)).symm ▸
      (hsub_both (show (ξ, t) ∈ V_ξ ×ˢ Ioo (t₀ - r_a) (t₁ + r_b) from ⟨hξ, ht⟩)).2.2))
    (fun t ht ξ hξ ↦
      hFf_ode_W (ξ, t) (hsub_both (show (ξ, t) ∈ V_ξ ×ˢ Ioo (t₀ - r_a) (t₁ + r_b) from ⟨hξ, ht⟩)).1)
    (fun t ht ξ hξ ↦ hFg_ode (ξ, t) ⟨hξ, ht⟩)
    (fun t ht ↦ by rw [hinv_ξ₀]; exact closedBall_subset_closedBall (by linarith) (hφ_ball t ht).2)
    (fun t ht ↦ by
      simp only [Function.comp_apply, hinv_ξ₀]
      exact closedBall_subset_closedBall (by linarith) (hψ_orbit t ht).2.1)
    hη₀_act_nn
    (fun t ht ↦ by simp only [Function.comp_apply, hinv_ξ₀]; exact (hψ_orbit t ht).2.2)
    hMDf_nn hMDf hδ_in_nn hd1

omit [IsManifold I 3 M] in
/-- **Single-chart manifold flow Gronwall step**: if `e_init, e_step` are `C³` charts, `L_step ⊆
e_step.source` is compact, `V₀` is a compact subset of `e_init.source`, `t₀ ≤ t₁`, and for all
`x ∈ V₀` and `t ∈ [t₀, t₁]`, `φ t x ∈ e_step.source` with
`e_step.extend I (φ t x) ∈ closedBall z₀ r` where
`closedBall z₀ (2 * r) ⊆ e_step.extend I '' L_step`, then for any `δ_out > 0`, there exist
`δ_in > 0` and `ε > 0` such that if `IsC1CloseOnChart I e_step L_step ε f g` and `ψ` is
`δ_in`-close to `φ` in chart `e_step` at time `t₀` (in `C¹` with respect to `e_init` at
`x ∈ V₀`), then `ψ` remains in `e_step.source` and `δ_out`-close to `φ` in `C¹` for all
`t ∈ [t₀, t₁]`. -/
private lemma exists_manifold_single_chart_step_c1_close [FiniteDimensional ℝ E]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {e_init e_step : OpenPartialHomeomorph M H}
    (he_init : e_init ∈ IsManifold.maximalAtlas I 3 M)
    (he_step : e_step ∈ IsManifold.maximalAtlas I 3 M)
    {L_step : Set M} (hL_sub : L_step ⊆ e_step.source)
    {z₀ : E} {r : ℝ} (hr : 0 < r)
    (hB₂ : closedBall z₀ (2 * r) ⊆ e_step.extend I '' L_step)
    {V₀ : Set M} (hV₀_comp : IsCompact V₀) (hV₀_sub : V₀ ⊆ e_init.source)
    {t₀ t₁ : ℝ} (ht₀₁ : t₀ ≤ t₁)
    (hφ_ball : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ V₀,
      TauCeti.globalFlow f hf1 hfc t x ∈ e_step.source ∧
      e_step.extend I (TauCeti.globalFlow f hf1 hfc t x) ∈ closedBall z₀ r)
    {δ_out : ℝ} (hδ_out : 0 < δ_out) :
    ∃ δ_in > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ (g : (x : M) → TangentSpace I x)
        (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
        (hgc : TauCeti.IsCompleteVectorField g),
        IsC1CloseOnChart I e_step L_step ε f g →
        ∀ x ∈ V₀,
          TauCeti.globalFlow g hg hgc t₀ x ∈ e_step.source →
          ‖e_step.extend I (TauCeti.globalFlow g hg hgc t₀ x) -
            e_step.extend I (TauCeti.globalFlow f hf1 hfc t₀ x)‖ ≤ δ_in →
          ‖fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow g hg hgc t₀ ∘ (e_init.extend I).symm)
              (e_init.extend I x) -
            fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow f hf1 hfc t₀ ∘ (e_init.extend I).symm)
              (e_init.extend I x)‖ ≤ δ_in →
          ∀ t ∈ Icc t₀ t₁,
            TauCeti.globalFlow g hg hgc t x ∈ e_step.source ∧
            ‖e_step.extend I (TauCeti.globalFlow g hg hgc t x) -
              e_step.extend I (TauCeti.globalFlow f hf1 hfc t x)‖ ≤ δ_out ∧
            ‖fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow g hg hgc t ∘ (e_init.extend I).symm)
                (e_init.extend I x) -
              fderiv ℝ (e_step.extend I ∘ TauCeti.globalFlow f hf1 hfc t ∘ (e_init.extend I).symm)
                (e_init.extend I x)‖ ≤ δ_out := by
  have he_init1 := IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 3) he_init
  have he_step1 := IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 3) he_step
  have hU_open := isOpen_extend_target' I e_step
  have hB₂_U : closedBall z₀ (2 * r) ⊆ (e_step.extend I).target := hB₂.trans fun _ ⟨y, hyL, hy⟩ ↦
    hy ▸ (e_step.extend I).map_source ((e_step.extend_source (I := I)).symm ▸ hL_sub hyL)
  have hwf_c2 : ContDiffOn ℝ 2 (chartVecField e_step f) (e_step.extend I).target :=
    contDiffOn_chartVecField (m := 2) (n := 3) (by norm_num) (by norm_cast) he_step hf
  obtain ⟨K_f, hKf_nn, hKf_iter⟩ := hwf_c2.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    hU_open (isCompact_closedBall z₀ (2 * r)) hB₂_U
  have hdwf_c1 : ContDiffOn ℝ 1 (fderiv ℝ (chartVecField e_step f)) (e_step.extend I).target :=
    hwf_c2.fderiv_of_isOpen hU_open (by norm_cast)
  obtain ⟨K'_f, hK'f_nn, hK'f_iter⟩ := hdwf_c1.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    hU_open (isCompact_closedBall z₀ (2 * r)) hB₂_U
  have hKf : ∀ z ∈ closedBall z₀ (2 * r), ‖fderiv ℝ (chartVecField e_step f) z‖ ≤ K_f :=
    fun z hz ↦ by rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hKf_iter 1 (by norm_num) z hz
  have hK'f : ∀ z ∈ closedBall z₀ (2 * r),
      ‖fderiv ℝ (fderiv ℝ (chartVecField e_step f)) z‖ ≤ K'_f := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hK'f_iter 1 le_rfl z hz
  have hwf_diff : ∀ z ∈ closedBall z₀ (2 * r), DifferentiableAt ℝ (chartVecField e_step f) z :=
    fun z hz ↦ (((hwf_c2.of_le (by norm_cast : (1 : ℕ∞ω) ≤ 2)) z
      (hB₂_U hz)).differentiableWithinAt one_ne_zero).differentiableAt (hU_open.mem_nhds (hB₂_U hz))
  have hwf_lip : LipschitzOnWith ⟨K_f, hKf_nn⟩ (chartVecField e_step f) (closedBall z₀ (2 * r)) :=
    (convex_closedBall z₀ (2 * r)).lipschitzOnWith_of_nnNorm_fderiv_le hwf_diff
      (fun z hz ↦ by exact_mod_cast hKf z hz)
  obtain ⟨hW_all_open, hFf_c1_W, hFf_ode_W, M_Df, hMDf_nn, hMDf⟩ := exists_chart_flow_fderiv_bound
    hf1 hfc he_init1 he_step1 hV₀_comp hV₀_sub (fun t ht x hx ↦ (hφ_ball t ht x hx).1)
  obtain ⟨δ_in, hδ_in_pos, ε, hε_pos, hε_le1, hsmall_r, hsmall_δ, harith_der⟩ :=
    single_chart_step_param_choice hr hKf_nn hK'f_nn hMDf_nn (sub_nonneg.2 ht₀₁) hδ_out
  refine ⟨δ_in, hδ_in_pos, ε, hε_pos, fun g hg hgc hclose x hxV hψ0_src hd0 hd1 ↦ ?_⟩
  have hwg_c1 : ContDiffOn ℝ 1 (chartVecField e_step g) (e_step.extend I).target :=
    contDiffOn_chartVecField (n := 3) le_rfl (by norm_cast : ((1 : ℕ∞) : ℕ∞ω) + 1 ≤ 3) he_step hg
  have hclose1 : ∀ z ∈ closedBall z₀ (2 * r),
      ‖fderiv ℝ (chartVecField e_step g) z - fderiv ℝ (chartVecField e_step f) z‖ ≤ ε := fun z hz ↦
    by
      have h1 := (((isC1CloseOnChart_def _ _ _ _ _).1 hclose).2 z (hB₂ hz)).2
      have hwg_diff := ((hwg_c1 z (hB₂_U hz)).differentiableWithinAt one_ne_zero).differentiableAt
        (hU_open.mem_nhds (hB₂_U hz))
      rwa [← fderiv_sub hwg_diff (hwf_diff z hz)]
  have hψ_orbit := manifold_single_chart_position_bootstrap hf1 hfc hg hgc he_step1 hr hKf_nn
    hB₂_U hwf_lip hε_pos.le (fun z hz ↦ (((isC1CloseOnChart_def _ _ _ _ _).1 hclose).2 z
      (hB₂ hz)).1) ht₀₁ (fun t ht ↦ hφ_ball t ht x hxV) hδ_in_pos.le hψ0_src hd0 hsmall_r
  have hfderiv_bound := manifold_single_chart_fderiv_bound_at hf1 hfc hg hgc he_init1 he_step1 hr
    hU_open hB₂_U hwf_c2 hwg_c1 hKf_nn hK'f_nn hKf hK'f hε_pos.le hε_le1 hclose1 hW_all_open rfl
    hFf_c1_W hFf_ode_W ht₀₁ (hV₀_sub hxV) (fun t ht ↦ hφ_ball t ht x hxV) hψ_orbit hMDf_nn
    (fun t ht ↦ hMDf t ht x hxV) hδ_in_pos.le hd1
  exact fun t ht ↦ ⟨(hψ_orbit t ht).1, (hψ_orbit t ht).2.2.trans hsmall_δ,
    (hfderiv_bound t ht).trans (harith_der (t₁ - t₀) (sub_nonneg.2 ht₀₁) le_rfl)⟩

omit [CompleteSpace E] [T2Space M] [IsManifold I 1 M] [IsManifold I 3 M]
  [BoundarylessManifold I M] in
private lemma isOpen_extend_image_of_isOpen
    {e : OpenPartialHomeomorph M H} (he1 : e ∈ IsManifold.maximalAtlas I 1 M)
    {U : Set M} (hU : IsOpen U) (hU_sub : U ⊆ e.source) : IsOpen (e.extend I '' U) := by
  have heq_img : e.extend I '' U = (e.extend I).target ∩ (e.extend I).symm ⁻¹' U := by
    ext z; constructor
    · rintro ⟨y, hyU, rfl⟩
      have hys : y ∈ (e.extend I).source := by rw [e.extend_source]; exact hU_sub hyU
      exact ⟨(e.extend I).map_source hys, by rwa [mem_preimage, (e.extend I).left_inv hys]⟩
    · rintro ⟨hz, hzU⟩; exact ⟨(e.extend I).symm z, hzU, (e.extend I).right_inv hz⟩
  rw [heq_img]
  exact (continuousOn_extend_symm' he1).isOpen_inter_preimage (isOpen_extend_target' I e) hU

omit [IsManifold I 3 M] in
private lemma exists_flow_chain_c1_close [FiniteDimensional ℝ E]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {e_init : OpenPartialHomeomorph M H} (he_init : e_init ∈ IsManifold.maximalAtlas I 3 M)
    {V₀ : Set M} (hV₀_comp : IsCompact V₀) (hV₀_sub : V₀ ⊆ e_init.source)
    (m : ℕ) (t : ℕ → ℝ) (ht0 : t 0 = 0) (ht_mono : ∀ k < m, t k ≤ t (k + 1))
    (e_step : ℕ → OpenPartialHomeomorph M H)
    (he_step : ∀ k < m, e_step k ∈ IsManifold.maximalAtlas I 3 M)
    (L_step : ℕ → Set M) (hL_sub : ∀ k < m, L_step k ⊆ (e_step k).source)
    (z₀ : ℕ → E) (r : ℕ → ℝ) (hr : ∀ k < m, 0 < r k)
    (hB₂ : ∀ k < m, closedBall (z₀ k) (2 * r k) ⊆ (e_step k).extend I '' L_step k)
    (hφ_ball : ∀ k < m, ∀ s ∈ Icc (t k) (t (k + 1)), ∀ x ∈ V₀,
      TauCeti.globalFlow f hf1 hfc s x ∈ (e_step k).source ∧
      (e_step k).extend I (TauCeti.globalFlow f hf1 hfc s x) ∈ closedBall (z₀ k) (r k))
    {e_end : OpenPartialHomeomorph M H} (he_end : e_end ∈ IsManifold.maximalAtlas I 3 M)
    (hV_end : ∀ x ∈ V₀, TauCeti.globalFlow f hf1 hfc (t m) x ∈ e_end.source)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ (g : (x : M) → TangentSpace I x)
      (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
      (hgc : TauCeti.IsCompleteVectorField g),
      (∀ k < m, IsC1CloseOnChart I (e_step k) (L_step k) ε f g) → ∀ x ∈ V₀,
        TauCeti.globalFlow g hg hgc (t m) x ∈ e_end.source ∧
        ‖e_end.extend I (TauCeti.globalFlow g hg hgc (t m) x) -
          e_end.extend I (TauCeti.globalFlow f hf1 hfc (t m) x)‖ ≤ δ ∧
        ‖fderiv ℝ (e_end.extend I ∘ TauCeti.globalFlow g hg hgc (t m) ∘ (e_init.extend I).symm)
            (e_init.extend I x) -
          fderiv ℝ (e_end.extend I ∘ TauCeti.globalFlow f hf1 hfc (t m) ∘ (e_init.extend I).symm)
            (e_init.extend I x)‖ ≤ δ := by
  induction m generalizing e_end δ with
  | zero =>
    refine ⟨1, zero_lt_one, fun g hg hgc _ x hxV ↦ ?_⟩
    have h0g : TauCeti.globalFlow g hg hgc 0 = id := funext (Flow.map_zero_apply _)
    have h0f : TauCeti.globalFlow f hf1 hfc 0 = id := funext (Flow.map_zero_apply _)
    rw [ht0, h0g, h0f]
    exact ⟨by simpa [ht0, h0f] using hV_end x hxV, by simp [hδ.le], by simp [hδ.le]⟩
  | succ m ih =>
    have hmlt : m < m + 1 := Nat.lt_succ_self m
    have hφ_src_m : ∀ s ∈ Icc (t m) (t (m + 1)), ∀ x ∈ V₀,
        TauCeti.globalFlow f hf1 hfc s x ∈ (e_step m).source :=
      fun s hs x hx ↦ (hφ_ball m hmlt s hs x hx).1
    obtain ⟨_, _, _, M_D, hMD_nn, hMD⟩ := exists_chart_flow_fderiv_bound hf1 hfc
      (IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 3) he_init)
      (IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 3) (he_step m hmlt))
      hV₀_comp hV₀_sub hφ_src_m
    have hm_le : t m ≤ t (m + 1) := ht_mono m hmlt
    obtain ⟨η_tr, hη_tr, htr⟩ := exists_chart_transition_flow_c1_close
      (IsManifold.maximalAtlas_subset_of_le (by norm_cast : (2 : ℕ∞ω) ≤ 3) he_init)
      (IsManifold.maximalAtlas_subset_of_le (by norm_cast : (2 : ℕ∞ω) ≤ 3) (he_step m hmlt))
      (IsManifold.maximalAtlas_subset_of_le (by norm_cast : (2 : ℕ∞ω) ≤ 3) he_end)
      (hV₀_comp.image (TauCeti.contMDiff_globalFlow_apply hfc le_rfl hf1 (t (m + 1))).continuous)
      (by rintro _ ⟨x, hx, rfl⟩; exact hφ_src_m (t (m + 1)) ⟨hm_le, le_rfl⟩ x hx)
      (by rintro _ ⟨x, hx, rfl⟩; exact hV_end x hx) hMD_nn hδ
    obtain ⟨δ_in, hδ_in, ε_step, hε_step, hstep⟩ := exists_manifold_single_chart_step_c1_close
      hf hf1 hfc he_init (he_step m hmlt) (hL_sub m hmlt) (hr m hmlt) (hB₂ m hmlt)
      hV₀_comp hV₀_sub hm_le (hφ_ball m hmlt) hη_tr
    obtain ⟨ε_prev, hε_prev, hprev⟩ := ih (fun k hk ↦ ht_mono k (hk.trans hmlt))
      (fun k hk ↦ he_step k (hk.trans hmlt)) (fun k hk ↦ hL_sub k (hk.trans hmlt))
      (fun k hk ↦ hr k (hk.trans hmlt)) (fun k hk ↦ hB₂ k (hk.trans hmlt))
      (fun k hk ↦ hφ_ball k (hk.trans hmlt)) (he_step m hmlt)
      (fun x hx ↦ hφ_src_m (t m) ⟨le_rfl, hm_le⟩ x hx) hδ_in
    refine ⟨min ε_prev ε_step, lt_min hε_prev hε_step, fun g hg hgc hclose x hxV ↦ ?_⟩
    obtain ⟨h0_src, h0_d0, h0_d1⟩ := hprev g hg hgc
      (fun k hk ↦ (hclose k (hk.trans hmlt)).mono Subset.rfl (min_le_left _ _)) x hxV
    obtain ⟨h1_src, h1_d0, h1_d1⟩ := hstep g hg hgc
      ((hclose m hmlt).mono Subset.rfl (min_le_right _ _)) x hxV h0_src h0_d0 h0_d1
      (t (m + 1)) ⟨hm_le, le_rfl⟩
    exact htr (TauCeti.globalFlow f hf1 hfc (t (m + 1))) (TauCeti.globalFlow g hg hgc (t (m + 1)))
      (TauCeti.contMDiff_globalFlow_apply hfc le_rfl hf1 (t (m + 1)))
      (TauCeti.contMDiff_globalFlow_apply hgc le_rfl hg (t (m + 1)))
      x (hV₀_sub hxV) ⟨x, hxV, rfl⟩ h1_src (hMD (t (m + 1)) ⟨hm_le, le_rfl⟩ x hxV) h1_d0 h1_d1

omit [IsManifold I 3 M] in
private lemma exists_c1_perturbation_flow_mfderiv_close_near [FiniteDimensional ℝ E]
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {ι : Type*} (Φ : ι → OpenPartialHomeomorph M H)
    (hΦ : ∀ i, Φ i ∈ IsManifold.maximalAtlas I 3 M)
    (K : ι → Set M) (hK_sub : ∀ i, K i ⊆ (Φ i).source)
    {e_init e_end : OpenPartialHomeomorph M H}
    (he_init : e_init ∈ IsManifold.maximalAtlas I 3 M)
    (he_end : e_end ∈ IsManifold.maximalAtlas I 3 M)
    {x₀ : M} (hx₀_init : x₀ ∈ e_init.source) {T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ s ∈ Icc 0 T, ∃ i, TauCeti.globalFlow f hf1 hfc s x₀ ∈ interior (K i))
    (hx₀_end : TauCeti.globalFlow f hf1 hfc T x₀ ∈ e_end.source) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O : Set M, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ e_init.source ∧ ∃ ε > (0 : ℝ),
      ∀ (g : (x : M) → TangentSpace I x)
        (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
        (hgc : TauCeti.IsCompleteVectorField g),
        IsC1Close I Φ K ε f g → ∀ x ∈ O,
          TauCeti.globalFlow g hg hgc T x ∈ e_end.source ∧
          ‖e_end.extend I (TauCeti.globalFlow g hg hgc T x) -
            e_end.extend I (TauCeti.globalFlow f hf1 hfc T x)‖ ≤ δ ∧
          ‖fderiv ℝ (e_end.extend I ∘ TauCeti.globalFlow g hg hgc T ∘ (e_init.extend I).symm)
              (e_init.extend I x) -
            fderiv ℝ (e_end.extend I ∘ TauCeti.globalFlow f hf1 hfc T ∘ (e_init.extend I).symm)
              (e_init.extend I x)‖ ≤ δ := by
  have he_init1 := IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 3) he_init
  have hΦ1 : ∀ i, Φ i ∈ IsManifold.maximalAtlas I 1 M := fun i ↦
    IsManifold.maximalAtlas_subset_of_le (by norm_cast : (1 : ℕ∞ω) ≤ 3) (hΦ i)
  have hφ_cont : Continuous (fun p : ℝ × M ↦ TauCeti.globalFlow f hf1 hfc p.1 p.2) :=
    (TauCeti.globalFlow f hf1 hfc).continuous continuous_fst continuous_snd
  have hloc : ∀ s : Icc 0 T, ∃ (i : ι) (z : E) (r : ℝ) (A : Set ℝ) (B : Set M),
      0 < r ∧ closedBall z (2 * r) ⊆ (Φ i).extend I '' K i ∧ IsOpen A ∧ IsOpen B ∧
      s.1 ∈ A ∧ x₀ ∈ B ∧ ∀ t' ∈ A, ∀ y ∈ B,
        TauCeti.globalFlow f hf1 hfc t' y ∈ (Φ i).source ∧
        (Φ i).extend I (TauCeti.globalFlow f hf1 hfc t' y) ∈ closedBall z r := by
    intro s; obtain ⟨i, hi⟩ := hcov s.1 s.2
    have himg_open : IsOpen ((Φ i).extend I '' interior (K i)) :=
      isOpen_extend_image_of_isOpen (hΦ1 i) isOpen_interior (interior_subset.trans (hK_sub i))
    set z := (Φ i).extend I (TauCeti.globalFlow f hf1 hfc s.1 x₀)
    obtain ⟨R, hR, hR_sub⟩ := Metric.isOpen_iff.1 himg_open z ⟨_, hi, rfl⟩
    have hO_open : IsOpen ((Φ i).source ∩ (Φ i).extend I ⁻¹' ball z (R / 3)) :=
      (continuousOn_extend' (hΦ1 i)).isOpen_inter_preimage (Φ i).open_source isOpen_ball
    obtain ⟨A, B, hA, hB, hsA, hxB, hAB⟩ := isOpen_prod_iff.1 (hO_open.preimage hφ_cont) s.1 x₀
      ⟨hK_sub i (interior_subset hi), mem_ball_self (by positivity)⟩
    refine ⟨i, z, R / 3, A, B, by positivity, (closedBall_subset_ball (by linarith)).trans
      (hR_sub.trans (Set.image_mono interior_subset)), hA, hB, hsA, hxB, fun t' ht' y hy ↦ ?_⟩
    have hp := hAB (show (t', y) ∈ A ×ˢ B from ⟨ht', hy⟩); exact ⟨hp.1, ball_subset_closedBall hp.2⟩
  choose i_s z_s r_s A_s B_s hr_s hB₂_s hA_s hB_s hsA hxB hAB using hloc
  obtain ⟨F, hF_cov⟩ := isCompact_Icc.elim_finite_subcover A_s hA_s
    fun t ht ↦ mem_iUnion.2 ⟨⟨t, ht⟩, hsA ⟨t, ht⟩⟩
  let U₀ : Set M :=
    e_init.source ∩ (TauCeti.globalFlow f hf1 hfc T) ⁻¹' e_end.source ∩ ⋂ s ∈ F, B_s s
  have hU₀_sub : U₀ ⊆ e_init.source := inter_subset_left.trans inter_subset_left
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.isOpen_iff.1 (isOpen_extend_image_of_isOpen he_init1
    ((e_init.open_source.inter (e_end.open_source.preimage
      (TauCeti.contMDiff_globalFlow_apply hfc le_rfl hf1 T).continuous)).inter
      (isOpen_biInter_finset fun s _ ↦ hB_s s)) hU₀_sub) (e_init.extend I x₀)
    ⟨x₀, ⟨⟨hx₀_init, hx₀_end⟩, mem_iInter₂.2 fun s _ ↦ hxB s⟩, rfl⟩
  let W₀ : Set M := (e_init.extend I).symm '' closedBall (e_init.extend I x₀) (ρ / 2)
  have hW₀_comp : IsCompact W₀ := (isCompact_closedBall _ _).image_of_continuousOn
    ((continuousOn_extend_symm' he_init1).mono ((closedBall_subset_ball (by linarith)).trans
      (hρ_sub.trans fun _ ⟨y, hy, hy_eq⟩ ↦
        hy_eq ▸ (e_init.extend I).map_source ((e_init.extend_source (I := I)).symm ▸ hU₀_sub hy))))
  have hW₀_U₀ : W₀ ⊆ U₀ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hyU, hy_eq⟩ := hρ_sub (closedBall_subset_ball (by linarith) hw)
    rw [← hy_eq, (e_init.extend I).left_inv ((e_init.extend_source (I := I)).symm ▸ hU₀_sub hyU)]
    exact hyU
  let O : Set M := e_init.source ∩ e_init.extend I ⁻¹' ball (e_init.extend I x₀) (ρ / 2)
  have hO_W₀ : O ⊆ W₀ := fun y hy ↦ ⟨e_init.extend I y, ball_subset_closedBall hy.2,
    (e_init.extend I).left_inv ((e_init.extend_source (I := I)).symm ▸ hy.1)⟩
  obtain ⟨δ_L, hδ_L, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun s : F ↦ hA_s s.1) fun t ht ↦
      let ⟨s, hs, hts⟩ := mem_iUnion₂.1 (hF_cov ht); mem_iUnion.2 ⟨⟨s, hs⟩, hts⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (T / δ_L)
  let N : ℕ := m + 1; let Δt : ℝ := T / N; let t : ℕ → ℝ := fun k ↦ k * Δt
  have hΔt_nn : 0 ≤ Δt := div_nonneg hT (Nat.cast_nonneg N)
  have hΔt_lt : Δt < δ_L := by
    have hN_pos : (0 : ℝ) < N := by positivity
    rw [div_lt_iff₀ hN_pos]
    linarith
      [(div_lt_iff₀ hδ_L).1 (lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ N))]
  have ht_sub : ∀ k < N, ∃ s : F, Icc (t k) (t (k + 1)) ⊆ A_s s.1 := fun k hk ↦ by
    obtain ⟨s, hs⟩ := hleb (t k) ⟨mul_nonneg (Nat.cast_nonneg k) hΔt_nn,
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hΔt_nn).trans_eq
        (mul_div_cancel₀ T (by positivity))⟩
    refine ⟨s, fun u hu ↦ hs ?_⟩
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
    have hdiff : t (k + 1) - t k = Δt := by dsimp [t]; push_cast; ring
    linarith [hu.2]
  choose s_k hs_k using fun k : Fin N ↦ ht_sub k.1 k.2
  let idx : ℕ → Icc (0 : ℝ) T := fun k ↦ if hk : k < N then (s_k ⟨k, hk⟩).1 else ⟨0, le_rfl, hT⟩
  have hT_eq : t N = T := mul_div_cancel₀ T (by positivity)
  obtain ⟨ε, hε, hchain⟩ := exists_flow_chain_c1_close hf hf1 hfc he_init hW₀_comp
    (hW₀_U₀.trans hU₀_sub) N t (by simp [t])
    (fun k _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔt_nn)
    (fun k ↦ Φ (i_s (idx k))) (fun k _ ↦ hΦ _) (fun k ↦ K (i_s (idx k)))
    (fun k _ ↦ hK_sub _) (fun k ↦ z_s (idx k)) (fun k ↦ r_s (idx k)) (fun k _ ↦ hr_s _)
    (fun k _ ↦ hB₂_s _)
    (fun k hk u hu y hy ↦ by
      simp only [idx, hk, ↓reduceDIte]
      exact hAB _ u (hs_k ⟨k, hk⟩ hu) y (mem_iInter₂.1 (hW₀_U₀ hy).2 _ (s_k ⟨k, hk⟩).2))
    he_end (fun y hy ↦ by rw [hT_eq]; exact (hW₀_U₀ hy).1.2) hδ
  refine ⟨O, (continuousOn_extend' he_init1).isOpen_inter_preimage e_init.open_source isOpen_ball,
    ⟨hx₀_init, mem_ball_self (by positivity)⟩, (hO_W₀.trans hW₀_U₀).trans hU₀_sub, ε, hε,
    fun g hg hgc hclose x hxO ↦ ?_⟩
  simpa only [hT_eq] using
    hchain g hg hgc (fun k _ ↦ (isC1Close_def _ _ _ _ _).1 hclose |>.2 _) x (hO_W₀ hxO)

end ManifoldFlowStabilityStep

section MainFlowStability

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]

/-- **$C^1$ stability of flows and differentials in chart coordinates**: for a complete `C²` vector
field `f` on a boundaryless `C³` manifold `M`, a finite `C³` chart family `(Φ i, K i)` whose
interiors cover `φ([0, T] × V₀)` for a compact `V₀ ⊆ e_init.source` and `T ≥ 0` with
`φ T '' V₀ ⊆ e_end.source`, and any `δ > 0`, there exists `ε > 0` such that any complete `C¹`
vector field `g` that is `IsC1Close I Φ K ε f g` has its time-`T` map `ψ T` mapping `V₀` into
`e_end.source` and `δ`-close to `φ T` in $C^1$ chart coordinates `(e_init, e_end)`. -/
theorem exists_c1_perturbation_flow_mfderiv_close
    {f : (x : M) → TangentSpace I x}
    (hf : ContMDiff I I.tangent 2 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)))
    (hfc : TauCeti.IsCompleteVectorField f)
    {ι : Type*} (Φ : ι → OpenPartialHomeomorph M H)
    (hΦ : ∀ i, Φ i ∈ IsManifold.maximalAtlas I 3 M)
    (K : ι → Set M) (hK_sub : ∀ i, K i ⊆ (Φ i).source)
    {e_init e_end : OpenPartialHomeomorph M H}
    (he_init : e_init ∈ IsManifold.maximalAtlas I 3 M)
    (he_end : e_end ∈ IsManifold.maximalAtlas I 3 M)
    {V₀ : Set M} (hV₀_comp : IsCompact V₀) (hV₀_sub : V₀ ⊆ e_init.source)
    {T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ t ∈ Icc 0 T, ∀ x ∈ V₀,
      ∃ i, TauCeti.globalFlow f (hf.of_le (by norm_cast)) hfc t x ∈ interior (K i))
    (hV_end : ∀ x ∈ V₀, TauCeti.globalFlow f (hf.of_le (by norm_cast)) hfc T x ∈ e_end.source)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ (g : (x : M) → TangentSpace I x)
      (hg : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, g y⟩ : TangentBundle I M)))
      (hgc : TauCeti.IsCompleteVectorField g),
      IsC1Close I Φ K ε f g → ∀ x ∈ V₀,
        TauCeti.globalFlow g hg hgc T x ∈ e_end.source ∧
        ‖e_end.extend I (TauCeti.globalFlow g hg hgc T x) -
          e_end.extend I (TauCeti.globalFlow f (hf.of_le (by norm_cast)) hfc T x)‖ ≤ δ ∧
        ‖fderiv ℝ (e_end.extend I ∘ TauCeti.globalFlow g hg hgc T ∘ (e_init.extend I).symm)
            (e_init.extend I x) -
          fderiv ℝ (e_end.extend I ∘ TauCeti.globalFlow f (hf.of_le (by norm_cast)) hfc T ∘
            (e_init.extend I).symm) (e_init.extend I x)‖ ≤ δ := by
  have hf1 : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) :=
    hf.of_le (by norm_cast)
  choose O hO_open hx_O _ ε_x hε_x hnear using fun x : V₀ ↦
    exists_c1_perturbation_flow_mfderiv_close_near hf hf1 hfc Φ hΦ K hK_sub he_init he_end
      (hV₀_sub x.2) hT (fun s hs ↦ hcov s hs x.1 x.2) (hV_end x.1 x.2) hδ
  obtain ⟨S, hS_cov⟩ := hV₀_comp.elim_finite_subcover O hO_open
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hx_O ⟨x, hx⟩⟩
  by_cases hSne : S.Nonempty
  · refine ⟨S.inf' hSne ε_x, (Finset.lt_inf'_iff hSne).2 fun x _ ↦ hε_x x,
      fun g hg hgc hclose x hxV ↦ ?_⟩
    obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.1 (hS_cov hxV)
    exact hnear y g hg hgc (hclose.mono (Finset.inf'_le _ hyS)) x hxy
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    refine ⟨1, zero_lt_one, fun _ _ _ _ x hxV ↦ ?_⟩
    have hx_empty := hS_cov hxV; simp [hSne] at hx_empty

end MainFlowStability

end Dynamics.ClosingLemma
