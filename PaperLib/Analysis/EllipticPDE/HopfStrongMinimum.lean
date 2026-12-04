/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical Hopf Strong Minimum Principle on Connected Open Domains

This module proves the classical Hopf interior strong minimum principle for `C²` supersolutions
of `-Δ w + M w ≥ 0` on connected open domains in `ℝⁿ` (`n ≥ 1`):

* `EllipticPDE.contDiffOn_two_pos_of_neg_laplacian_add_nonneg_mul_nonneg`: if `Ω ⊆ ℝⁿ` (`n ≥ 1`)
  is connected and open, `w ∈ C²(Ω)` satisfies `w ≥ 0` and `-Δ w + M w ≥ 0` pointwise on `Ω`
  with constant `M ≥ 0`, and `w(y₀) > 0` at some `y₀ ∈ Ω`, then `w(x) > 0` for all `x ∈ Ω`.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set TauCeti TopologicalSpace
open scoped ContDiff Real Topology

namespace EllipticPDE

private lemma second_deriv_direction_nonneg_of_isLocalMin {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hpU : p ∈ U)
    (hh : ContDiffOn ℝ 2 h U) (hmin : IsLocalMin h p) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ fderiv ℝ (fderiv ℝ h) p v v := by
  by_contra hneg
  push Not at hneg
  have hcont2 : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ h) y v v) p := by
    have hD2 : ContinuousAt (fderiv ℝ (fderiv ℝ h)) p :=
      ((hh.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hU
        le_rfl).continuousAt (hU.mem_nhds hpU)
    have h1 : ContinuousAt (fun y ↦ fderiv ℝ (fderiv ℝ h) y v) p :=
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v
        ).continuous.continuousAt.comp hD2
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp h1
  have hv_nh : ∀ᶠ y in 𝓝 p, fderiv ℝ (fderiv ℝ h) y v v < 0 :=
    hcont2.preimage_mem_nhds (Iio_mem_nhds hneg)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ p + t • v
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_0 : γ 0 = p := by simp [γ]
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1
    (hγ_cont.continuousAt.preimage_mem_nhds
      (by rw [hγ_0]; exact Filter.inter_mem (hU.mem_nhds hpU) (Filter.inter_mem hv_nh hmin)))
  let s : ℝ := r / 2
  have hs : 0 < s := half_pos hr
  have hIcc_in : ∀ t ∈ Icc (0 : ℝ) s, γ t ∈ U ∧ fderiv ℝ (fderiv ℝ h) (γ t) v v < 0 ∧
      h p ≤ h (γ t) := fun t ht ↦ by
    have hball : t ∈ ball (0 : ℝ) r := by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 (half_lt_self hr)
    have hr' := hr_sub hball
    exact ⟨hr'.1, hr'.2.1, hr'.2.2⟩
  let g : ℝ → ℝ := fun t ↦ h (γ t)
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ h (γ t) v
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hγd : HasDerivAt γ (0 + (1 : ℝ) • v) t :=
      (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)
    have hγd' : HasDerivAt γ v t := by simpa only [zero_add, one_smul] using hγd
    have hhd : HasFDerivAt h (fderiv ℝ h (γ t)) (γ t) :=
      ((hh.differentiableOn (by norm_num) (γ t) (hIcc_in t ht).1).differentiableAt
        (hU.mem_nhds (hIcc_in t ht).1)).hasFDerivAt
    exact hhd.comp_hasDerivAt t hγd'
  have hg'_deriv : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt g' (fderiv ℝ (fderiv ℝ h) (γ t) v v) t :=
    fun t ht ↦ by
      have hγd : HasDerivAt γ (0 + (1 : ℝ) • v) t :=
        (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)
      have hγd' : HasDerivAt γ v t := by simpa only [zero_add, one_smul] using hγd
      have hD : HasFDerivAt (fderiv ℝ h) (fderiv ℝ (fderiv ℝ h) (γ t)) (γ t) :=
        (((hh.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero (γ t)
          (hIcc_in t ht).1).differentiableAt (hU.mem_nhds (hIcc_in t ht).1)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (γ t) hD).comp_hasDerivAt t hγd'
  have hg'_0 : g' 0 = 0 := by
    have hfd0 : fderiv ℝ h p = 0 := hmin.fderiv_eq_zero
    simp [g', γ, hfd0]
  have hg'_anti : StrictAntiOn g' (Icc (0 : ℝ) s) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 s)
      (fun t ht ↦ (hg'_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) s := interior_subset ht
        rw [(hg'_deriv t ht').deriv]
        exact (hIcc_in t ht').2.1)
  have hg_anti : StrictAntiOn g (Icc (0 : ℝ) s) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 s)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Icc (0 : ℝ) s := interior_subset ht
        have ht_oo : t ∈ Ioo (0 : ℝ) s := by rwa [interior_Icc] at ht
        rw [(hg_deriv t ht').deriv, ← hg'_0]
        exact hg'_anti (left_mem_Icc.2 hs.le) ht' ht_oo.1)
  have hlt : g s < g 0 := hg_anti (left_mem_Icc.2 hs.le) (right_mem_Icc.2 hs.le) hs
  have hge : g 0 ≤ g s := by
    simpa [g, γ] using (hIcc_in s (right_mem_Icc.2 hs.le)).2.2
  linarith

private lemma laplacian_nonneg_of_isLocalMin {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hpU : p ∈ U)
    (hh : ContDiffOn ℝ 2 h U) (hmin : IsLocalMin h p) :
    0 ≤ Δ h p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) p :=
    ((hh.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn one_ne_zero p
      hpU).differentiableAt (hU.mem_nhds hpU)
  rw [laplacian_eq_traceL, traceL_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  exact second_deriv_direction_nonneg_of_isLocalMin hU hpU hh hmin _

/-- **Classical Hopf strong minimum principle on connected open domains.**
Let `Ω ⊆ ℝⁿ` (`n ≥ 1`) be a connected open set and let `w ∈ C²(Ω)` satisfy `w ≥ 0` and
`-Δ w + M w ≥ 0` on `Ω` for some constant `M ≥ 0`. If `w(y₀) > 0` at some `y₀ ∈ Ω`, then
`w(x) > 0` for every `x ∈ Ω`. -/
theorem contDiffOn_two_pos_of_neg_laplacian_add_nonneg_mul_nonneg {n : ℕ} (hn : 0 < n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ_conn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw_cd : ContDiffOn ℝ 2 w (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hw_nn : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ w x)
    {M : ℝ} (hM : 0 ≤ M)
    (hPDE : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ -Δ w x + M * w x)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hy₀_pos : 0 < w y₀) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < w x := by
  let E := EuclideanSpace ℝ (Fin n)
  let U : Set E := {x ∈ (Ω : Set E) | 0 < w x}
  have hU_open : IsOpen U := hw_cd.continuousOn.isOpen_inter_preimage Ω.isOpen isOpen_Ioi
  have hcl : closure U ∩ (Ω : Set E) ⊆ U := by
    rintro x₁ ⟨hx₁_cl, hx₁_Ω⟩
    by_contra hx₁_notU
    have hx₁_w0 : w x₁ = 0 := le_antisymm
      (not_lt.1 fun hlt ↦ hx₁_notU ⟨hx₁_Ω, hlt⟩) (hw_nn x₁ hx₁_Ω)
    obtain ⟨r, hr, hr_ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hx₁_Ω)
    obtain ⟨z₀, hz₀_U, hz₀_ball⟩ := Metric.mem_closure_iff.1 hx₁_cl (r / 2) (half_pos hr)
    have hz₀_dist : dist z₀ x₁ < r / 2 := by simpa [dist_comm] using hz₀_ball
    let Z : Set E := {y ∈ closedBall z₀ (r / 2) | w y = 0}
    have hZ_sub : Z ⊆ closedBall z₀ (r / 2) := fun _ hy ↦ hy.1
    have hZ_closed : IsClosed Z := by
      have hcb_sub : closedBall z₀ (r / 2) ⊆ (Ω : Set E) := fun y hy ↦ hr_ball <|
        mem_closedBall.2 ((dist_triangle y z₀ x₁).trans (by
          have := mem_closedBall.1 hy
          linarith))
      have hw_cont : ContinuousOn w (closedBall z₀ (r / 2)) := hw_cd.continuousOn.mono hcb_sub
      exact hw_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton
    have hZ_cpt : IsCompact Z :=
      (isCompact_closedBall z₀ (r / 2)).of_isClosed_subset hZ_closed hZ_sub
    have hx₁_Z : x₁ ∈ Z := ⟨mem_closedBall.2 (by rw [dist_comm]; exact hz₀_dist.le), hx₁_w0⟩
    obtain ⟨x₀, hx₀_Z, hx₀_min⟩ := hZ_cpt.exists_isMinOn ⟨x₁, hx₁_Z⟩
      (continuous_id.dist continuous_const).continuousOn
    let R : ℝ := dist x₀ z₀
    have hR_pos : 0 < R := by
      rw [dist_pos]
      intro h0
      rw [h0] at hx₀_Z
      linarith [hz₀_U.2, hx₀_Z.2]
    have hR_le : R ≤ r / 2 := mem_closedBall.1 hx₀_Z.1
    have hball_sub_Ω : closedBall z₀ R ⊆ (Ω : Set E) := fun y hy ↦ hr_ball <|
      mem_closedBall.2 ((dist_triangle y z₀ x₁).trans (by
        have := mem_closedBall.1 hy
        linarith))
    have hw_pos_ball : ∀ y ∈ ball z₀ R, 0 < w y := fun y hy ↦ by
      have hyΩ : y ∈ (Ω : Set E) := hball_sub_Ω (ball_subset_closedBall hy)
      refine lt_of_le_of_ne (hw_nn y hyΩ) ?_
      intro hw0
      have hy_Z : y ∈ Z := ⟨mem_closedBall.2 ((mem_ball.1 hy).le.trans hR_le), hw0.symm⟩
      have hmin' : R ≤ dist y z₀ := hx₀_min hy_Z
      exact (mem_ball.1 hy).not_ge hmin'
    let S_in : Set E := sphere z₀ (R / 2)
    have hS_in_cpt : IsCompact S_in := isCompact_sphere z₀ (R / 2)
    have hS_in_ne : S_in.Nonempty := ⟨z₀ + (R / 2) • EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩, by
      rw [mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        OrthonormalBasis.norm_eq_one, mul_one, abs_of_pos (half_pos hR_pos)]⟩
    have hS_in_ball : S_in ⊆ ball z₀ R := fun y hy ↦ by
      rw [mem_sphere] at hy; rw [mem_ball, hy]; linarith
    obtain ⟨y_min, hy_min_S, hy_min⟩ := hS_in_cpt.exists_isMinOn hS_in_ne
      (hw_cd.continuousOn.mono (hS_in_ball.trans (ball_subset_closedBall.trans hball_sub_Ω)))
    let ε₀ : ℝ := w y_min
    have hε₀ : 0 < ε₀ := hw_pos_ball y_min (hS_in_ball hy_min_S)
    let α : ℝ := max 1 ((2 * (n : ℝ) + M + 1) / R ^ 2)
    have hα_ge1 : 1 ≤ α := le_max_left _ _
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα_ge1
    have hα_ineq : (2 * (n : ℝ) + M + 1) / R ^ 2 ≤ α := le_max_right _ _
    have hαR : 2 * (n : ℝ) + M + 1 ≤ α * R ^ 2 := (div_le_iff₀ (sq_pos_of_pos hR_pos)).1 hα_ineq
    let φ : E → ℝ := fun y ↦ Real.exp (-α * ‖y - z₀‖ ^ 2) - Real.exp (-α * R ^ 2)
    have hφ_cd : ContDiff ℝ 2 φ := by
      have hnm : ContDiff ℝ 2 (fun y : E ↦ -α * ‖y - z₀‖ ^ 2) :=
        contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
      exact (Real.contDiff_exp.comp hnm).sub contDiff_const
    have hφ_lap : ∀ y : E,
        Δ φ y = (4 * α ^ 2 * ‖y - z₀‖ ^ 2 - 2 * (n : ℝ) * α) * Real.exp (-α * ‖y - z₀‖ ^ 2) :=
      fun y ↦ by
        let ρ : ℝ → ℝ := fun s ↦ Real.exp (-α * s)
        have hρ : ContDiff ℝ 2 ρ := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
        have hρ1 : ∀ s, deriv ρ s = -α * Real.exp (-α * s) := fun s ↦
          (((hasDerivAt_id s).const_mul (-α)).exp).congr_deriv (by simp [mul_comm]) |>.deriv
        have hρ2 : ∀ s, deriv (deriv ρ) s = α ^ 2 * Real.exp (-α * s) := fun s ↦ by
          have heq : deriv ρ = fun t ↦ -α * Real.exp (-α * t) := funext hρ1
          rw [heq]
          exact (((hasDerivAt_id s).const_mul (-α)).exp.const_mul (-α)).congr_deriv
            (by simp; ring) |>.deriv
        have hsub' : Δ φ y = Δ (fun z : E ↦
            (fun u : E ↦ ρ (‖u‖ ^ 2) - Real.exp (-α * R ^ 2)) (z + (-z₀))) y := by
          congr 2
        have hc_eq : Δ (fun u : E ↦ ρ (‖u‖ ^ 2) - Real.exp (-α * R ^ 2)) =
            Δ (fun u : E ↦ ρ (‖u‖ ^ 2)) := by
          ext u
          have h1 : ContDiffAt ℝ 2 (fun v : E ↦ ρ (‖v‖ ^ 2)) u :=
            (hρ.comp (contDiff_id.norm_sq ℝ)).contDiffAt
          have h2 : ContDiffAt ℝ 2 (fun _ : E ↦ Real.exp (-α * R ^ 2)) u :=
            contDiff_const.contDiffAt
          change Δ ((fun v : E ↦ ρ (‖v‖ ^ 2)) - (fun _ : E ↦ Real.exp (-α * R ^ 2))) u = _
          rw [h1.laplacian_sub h2, laplacian_const, Pi.zero_apply, sub_zero]
        rw [hsub', TauCeti.laplacian_comp_add_right
            (fun u : E ↦ ρ (‖u‖ ^ 2) - Real.exp (-α * R ^ 2)) (-z₀), hc_eq]
        dsimp only
        rw [ContDiff.laplacian_comp_norm_sq hρ, hρ1, hρ2, finrank_euclideanSpace_fin,
          ← sub_eq_add_neg]
        ring
    let K_ann : Set E := closedBall z₀ R \ ball z₀ (R / 2)
    let A_ann : Set E := ball z₀ R \ closedBall z₀ (R / 2)
    have hA_open : IsOpen A_ann := isOpen_ball.sdiff isClosed_closedBall
    have hK_closed : IsClosed K_ann := isClosed_closedBall.sdiff isOpen_ball
    have hK_cpt : IsCompact K_ann :=
      (isCompact_closedBall z₀ R).of_isClosed_subset hK_closed sdiff_subset
    have hK_Ω : K_ann ⊆ (Ω : Set E) := sdiff_subset.trans hball_sub_Ω
    let h_diff : E → ℝ := w - ε₀ • φ
    have h_diff_cont : ContinuousOn h_diff K_ann :=
      (hw_cd.continuousOn.mono hK_Ω).sub (continuousOn_const.mul hφ_cd.continuous.continuousOn)
    have hx₀_K : x₀ ∈ K_ann := ⟨mem_closedBall.2 le_rfl, by
      rw [mem_ball, not_lt]; change R / 2 ≤ R; linarith⟩
    obtain ⟨p, hpK, hp_min⟩ := hK_cpt.exists_isMinOn ⟨x₀, hx₀_K⟩ h_diff_cont
    have h_diff_bdry : ∀ y ∈ K_ann \ A_ann, 0 ≤ h_diff y := fun y ⟨hy_cb, hy_not⟩ ↦ by
      have hdist_le : dist y z₀ ≤ R := mem_closedBall.1 hy_cb.1
      have hdist_ge : R / 2 ≤ dist y z₀ := not_lt.1 hy_cb.2
      have hcases : dist y z₀ = R ∨ dist y z₀ = R / 2 := by
        by_contra hneither
        push Not at hneither
        apply hy_not
        exact ⟨mem_ball.2 (lt_of_le_of_ne hdist_le hneither.1),
          by rw [mem_closedBall, not_le]; exact lt_of_le_of_ne hdist_ge hneither.2.symm⟩
      rcases hcases with hR_eq | hhalf_eq
      · have hφ0 : φ y = 0 := by
          dsimp only [φ]
          rw [← dist_eq_norm, hR_eq, sub_self]
        change 0 ≤ w y - ε₀ * φ y
        rw [hφ0, mul_zero, sub_zero]
        exact hw_nn y (hK_Ω ⟨hy_cb.1, hy_cb.2⟩)
      · have hyS : y ∈ S_in := mem_sphere.2 hhalf_eq
        have hw_ge : ε₀ ≤ w y := hy_min hyS
        have hφ_le1 : φ y ≤ 1 := by
          dsimp only [φ]
          have h1 : Real.exp (-α * ‖y - z₀‖ ^ 2) ≤ 1 := Real.exp_le_one_iff.2
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hα_pos.le) (sq_nonneg _))
          linarith [Real.exp_pos (-α * R ^ 2)]
        change 0 ≤ w y - ε₀ * φ y
        nlinarith [hε₀.le]
    have h_diff_nonneg : ∀ y ∈ K_ann, 0 ≤ h_diff y := fun y hyK ↦ by
      by_cases hneg : h_diff p < 0
      · have hpA : p ∈ A_ann := by
          by_contra hp_notA
          exact (h_diff_bdry p ⟨hpK, hp_notA⟩).not_gt hneg
        have hp_lmin : IsLocalMin h_diff p := by
          refine Filter.mem_of_superset (hA_open.mem_nhds hpA) fun q hqA ↦ ?_
          exact hp_min ⟨ball_subset_closedBall hqA.1, fun hqb ↦
            hqA.2 (ball_subset_closedBall hqb)⟩
        have hcd_diff : ContDiffOn ℝ 2 h_diff A_ann :=
          (hw_cd.mono ((sdiff_subset.trans ball_subset_closedBall).trans hball_sub_Ω)).sub
            (contDiff_const.mul hφ_cd).contDiffOn
        have hlap_ge : 0 ≤ Δ h_diff p :=
          laplacian_nonneg_of_isLocalMin hA_open hpA hcd_diff hp_lmin
        have hp_norm_sq : (R / 2) ^ 2 < ‖p - z₀‖ ^ 2 := by
          have hp_gt : R / 2 < ‖p - z₀‖ := by
            rw [← dist_eq_norm]; exact not_le.1 (mt mem_closedBall.2 hpA.2)
          exact sq_lt_sq' (by linarith [half_pos hR_pos]) hp_gt
        have hφ_pos : 0 < φ p := by
          dsimp only [φ]
          rw [sub_pos, Real.exp_lt_exp]
          have hp_lt : ‖p - z₀‖ < R := by rw [← dist_eq_norm]; exact mem_ball.1 hpA.1
          nlinarith [sq_lt_sq' (by linarith [norm_nonneg (p - z₀)]) hp_lt]
        have hφ_barrier : -Δ φ p + M * φ p < 0 := by
          rw [hφ_lap p]
          have hexp_ge : φ p ≤ Real.exp (-α * ‖p - z₀‖ ^ 2) := by
            dsimp only [φ]; linarith [Real.exp_pos (-α * R ^ 2)]
          have hcoef : 1 ≤ 4 * α ^ 2 * ‖p - z₀‖ ^ 2 - 2 * (n : ℝ) * α - M := by
            have h1 : α ^ 2 * R ^ 2 < 4 * α ^ 2 * ‖p - z₀‖ ^ 2 := by
              nlinarith [sq_pos_of_pos hα_pos]
            have h2 : 1 ≤ α * (α * R ^ 2 - 2 * (n : ℝ)) - M := by nlinarith
            nlinarith
          have hexp_pos : 0 < Real.exp (-α * ‖p - z₀‖ ^ 2) := Real.exp_pos _
          have hM_le : M * φ p ≤ M * Real.exp (-α * ‖p - z₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_ge hM
          nlinarith
        have h_lap_sum : Δ h_diff p = Δ w p - ε₀ * Δ φ p := by
          have h1 : ContDiffAt ℝ 2 w p :=
            hw_cd.contDiffAt (Ω.isOpen.mem_nhds (hK_Ω hpK))
          have h2 : ContDiffAt ℝ 2 (ε₀ • φ) p :=
            (contDiff_const.mul hφ_cd).contDiffAt
          have hsub_lap := h1.laplacian_sub h2
          rw [laplacian_smul _ hφ_cd.contDiffAt, smul_eq_mul] at hsub_lap
          exact hsub_lap
        have hPDE_p := hPDE p (hK_Ω hpK)
        have hcontr : -Δ h_diff p + M * h_diff p > 0 := by
          have : -Δ h_diff p + M * h_diff p =
              (-Δ w p + M * w p) - ε₀ * (-Δ φ p + M * φ p) := by
            change -(Δ h_diff p) + M * (w p - ε₀ * φ p) = _
            rw [h_lap_sum]; ring
          nlinarith
        have hupper : -Δ h_diff p + M * h_diff p ≤ 0 := by nlinarith
        linarith
      · push Not at hneg
        exact hneg.trans (hp_min hyK)
    have hw_lmin_x₀ : IsLocalMin w x₀ :=
      Filter.mem_of_superset (Ω.isOpen.mem_nhds (hball_sub_Ω (mem_closedBall.2 le_rfl)))
        fun y hy ↦ by rw [hx₀_Z.2]; exact hw_nn y hy
    have hfw0 : fderiv ℝ w x₀ = 0 := hw_lmin_x₀.fderiv_eq_zero
    let v : E := x₀ - z₀
    have hv_norm : ‖v‖ = R := by simp [v, R, dist_eq_norm]
    let γ : ℝ → E := fun s ↦ x₀ - s • v
    have hγ_deriv : HasDerivAt γ (0 - (1 : ℝ) • v) 0 :=
      HasDerivAt.sub (hasDerivAt_const (0 : ℝ) x₀) ((hasDerivAt_id (0 : ℝ)).smul_const v)
    have hw_deriv : HasDerivAt (fun s ↦ w (γ s)) 0 0 := by
      have hfd : HasFDerivAt w (fderiv ℝ w x₀) (γ 0) := by
        rw [show γ 0 = x₀ by simp [γ]]
        exact ((hw_cd.differentiableOn (by norm_num) x₀
          (hball_sub_Ω (mem_closedBall.2 le_rfl))).differentiableAt
          (Ω.isOpen.mem_nhds (hball_sub_Ω (mem_closedBall.2 le_rfl)))).hasFDerivAt
      simpa only [hfw0, Function.comp_def, zero_apply] using hfd.comp_hasDerivAt 0 hγ_deriv
    have hφ_deriv : HasDerivAt (fun s ↦ φ (γ s)) (2 * α * R ^ 2 * Real.exp (-α * R ^ 2)) 0 := by
      have hnorm : ∀ s, ‖γ s - z₀‖ ^ 2 = (1 - s) ^ 2 * R ^ 2 := fun s ↦ by
        have hdiff : γ s - z₀ = (1 - s) • v := by simp [γ, v]; module
        rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_norm]
      have h_eq : (fun s ↦ φ (γ s)) =
          fun s ↦ Real.exp (-α * ((1 - s) ^ 2 * R ^ 2)) - Real.exp (-α * R ^ 2) := by
        ext s; simp only [φ, hnorm s]
      rw [h_eq]
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) 0 :=
        HasDerivAt.sub (hasDerivAt_const (0 : ℝ) (1 : ℝ)) (hasDerivAt_id 0)
      have h1' : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) 0 := by simpa only [zero_sub] using h1
      have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (-2) 0 := by
        simpa using h1'.fun_pow 2
      have h3 := ((h2.mul_const (R ^ 2)).const_mul (-α)).exp.sub_const (Real.exp (-α * R ^ 2))
      exact h3.congr_deriv (by simp; ring)
    have h_diff_deriv : HasDerivAt (fun s ↦ h_diff (γ s))
        (-ε₀ * (2 * α * R ^ 2 * Real.exp (-α * R ^ 2))) 0 := by
      have h1 : HasDerivAt (fun s ↦ w (γ s) - ε₀ * φ (γ s))
          (0 - ε₀ * (2 * α * R ^ 2 * Real.exp (-α * R ^ 2))) 0 :=
        hw_deriv.sub (hφ_deriv.const_mul ε₀)
      exact h1.congr_deriv (by ring)
    have h_in_K : ∀ s ∈ Ico (0 : ℝ) (1 / 2), γ s ∈ K_ann := fun s ⟨hs0, hs1⟩ ↦ by
      have hdiff : γ s - z₀ = (1 - s) • v := by simp [γ, v]; module
      have hdist : dist (γ s) z₀ = (1 - s) * R := by
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hv_norm]
      refine ⟨mem_closedBall.2 (by rw [hdist]; nlinarith), ?_⟩
      rw [mem_ball, hdist]
      nlinarith
    have h_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 ≤ h_diff (γ s) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
      exact h_diff_nonneg (γ s) (h_in_K s ⟨hs.1.le, hs.2⟩)
    have h_diff0 : h_diff (γ 0) = 0 := by
      have hγ0 : γ 0 = x₀ := by simp [γ]
      have hφ0 : φ x₀ = 0 := by
        dsimp only [φ]
        rw [show ‖x₀ - z₀‖ = R from by rw [← dist_eq_norm], sub_self]
      change w (γ 0) - ε₀ * φ (γ 0) = 0
      rw [hγ0, hx₀_Z.2, hφ0, mul_zero, sub_zero]
    have htend : Tendsto (fun s : ℝ ↦ (h_diff (γ s) - h_diff (γ 0)) / s) (𝓝[>] 0)
        (𝓝 (-ε₀ * (2 * α * R ^ 2 * Real.exp (-α * R ^ 2)))) := by
      have ht := h_diff_deriv.tendsto_slope_zero_right
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (_ : 0 < s)
      simp [smul_eq_mul, div_eq_inv_mul]
    have h_ge0 : 0 ≤ -ε₀ * (2 * α * R ^ 2 * Real.exp (-α * R ^ 2)) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (by
        filter_upwards [h_ev, self_mem_nhdsWithin] with s hs_nn (hs_pos : 0 < s)
        rw [h_diff0, sub_zero]
        exact div_nonneg hs_nn hs_pos.le)
    have hneg_prod : -ε₀ * (2 * α * R ^ 2 * Real.exp (-α * R ^ 2)) < 0 := by
      have hexp : 0 < Real.exp (-α * R ^ 2) := Real.exp_pos _
      have hpos1 : 0 < 2 * α * R ^ 2 * Real.exp (-α * R ^ 2) := by positivity
      linarith [mul_pos hε₀ hpos1]
    linarith
  exact fun x hx ↦
    (hΩ_conn.subset_of_closure_inter_subset hU_open ⟨y₀, hy₀, ⟨hy₀, hy₀_pos⟩⟩ hcl hx).2

end EllipticPDE

end
