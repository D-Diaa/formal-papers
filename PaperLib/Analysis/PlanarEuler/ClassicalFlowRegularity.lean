/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Wronskian
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PlanarEuler.DiskBiotSavart
public import PaperLib.Analysis.PlanarEuler.OsgoodDiskFlow
public import PaperLib.Analysis.PlanarEuler.VelocityRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import PaperLib.Analysis.PlanarEuler.RegularizedFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Classical Flow Regularity, Transport PDE, and Smooth Odd Step Vorticity

Open-disk $C^1$ differentiability of the global Osgood flow `osgoodBallFlow` (requiring $C^1$
regularity of the velocity field only on the open disk `diskUnit`, rather than up to the boundary
`diskUnitClosed`), joint space-time differentiability of the inverse flow `(t, x) ↦ Φ t 0 x`,
classical vorticity transport along characteristics, the coupled Biot–Savart Hölder-to-$C^1$
classical regularity upgrade on `diskUnit`, and the smooth odd step initial vorticity family
`smoothOddStep`.

## Main declarations

* `PlanarEuler.hasFDerivAt_osgoodBallFlow_diskUnit`: spatial Fréchet differentiability of
  `osgoodBallFlow` on `diskUnit` under open-disk $C^1$ hypotheses on the velocity field.
* `PlanarEuler.hasDerivAt_osgoodBallFlow_fst_diskUnit`: initial-time differentiability of
  `s ↦ osgoodBallFlow s t x` for `x ∈ diskUnit`.
* `PlanarEuler.hasFDerivAt_osgoodBallFlow_inv_joint`: joint space-time Fréchet differentiability of
  `(t, x) ↦ osgoodBallFlow t 0 x` at every `(t₀, x₀) ∈ ℝ × diskUnit`.
* `PlanarEuler.hasFDerivAt_comp_osgoodBallFlow_inv`,
  `PlanarEuler.transport_pde_of_comp_osgoodBallFlow_inv`: joint differentiability and exact
  classical transport PDE `∂ₜ ω + (Dₓ ω)(v) = 0` for advected profiles `ω t x = ω₀ (Φ t 0 x)`.
* `PlanarEuler.classical_transport_of_coupled_biotSavart_flow`: coupled Hölder-to-$C^1$ classical
  regularity upgrade for the Biot–Savart flow driven by a $C^1$ initial vorticity `ω₀`.
* `PlanarEuler.smoothOddStep`: smooth odd step profile `smoothTransition (z.re / c) -
  smoothTransition (-z.re / c)` with $C^\infty$ regularity, vertical-reflection oddness, exact
  $L^\infty(D)$ norm `1`, and `2 * c` defect measure bound on `diskUnitRight`.
-/

public section
noncomputable section
namespace PlanarEuler

open Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Real Topology

/-! ### 1. Open-disk $C^1$ regularity of `osgoodBallFlow` and joint differentiability -/

private lemma mem_closedBall_of_diskUnit {x : ℂ} (hx : x ∈ diskUnit) :
    x ∈ closedBall Complex.I 1 :=
  diskUnitClosed_def ▸ diskUnit_subset_diskUnitClosed hx

private lemma norm_le_gronwall_dir {f f' : ℝ → ℂ} {s t δ K ε : ℝ}
    (hf : ∀ τ ∈ uIcc s t, HasDerivAt f (f' τ) τ) (hs : ‖f s‖ ≤ δ)
    (hb : ∀ τ ∈ uIcc s t, ‖f' τ‖ ≤ K * ‖f τ‖ + ε) :
    ‖f t‖ ≤ gronwallBound δ K ε |t - s| := by
  let sgn : ℝ := if s ≤ t then 1 else -1
  have hsgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let p : ℝ → ℝ := fun u ↦ s + sgn * u
  have hp_mem : ∀ u ∈ Icc 0 |t - s|, p u ∈ uIcc s t := fun u hu ↦ by
    dsimp [p, sgn]; split_ifs with h
    · rw [uIcc_of_le h]; rw [abs_of_nonneg (sub_nonneg.mpr h)] at hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [uIcc_of_ge (not_le.mp h).le]
      rw [abs_of_neg (sub_neg.mpr (not_le.mp h)), neg_sub] at hu
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hp_end : p |t - s| = t := by
    dsimp [p, sgn]; split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have hd : ∀ u ∈ Icc 0 |t - s|, HasDerivAt (f ∘ p) (sgn • f' (p u)) u := fun u hu ↦
    (hf (p u) (hp_mem u hu)).scomp u
      (by simpa only [p, mul_one, id_eq] using ((hasDerivAt_id u).const_mul sgn).const_add s)
  simpa [p, hp_end] using norm_le_gronwallBound_of_norm_deriv_right_le
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt) (by simpa [p] using hs)
    (fun u hu ↦ by
      rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul]
      exact hb (p u) (hp_mem u (Ico_subset_Icc_self hu)))
    |t - s| ⟨abs_nonneg _, le_rfl⟩

private lemma gronwallBound_zero_le_exp {K ε T : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε T ≤ ε * T * Real.exp (K * T) := by
  rcases hK.eq_or_lt with rfl | hKpos; · simp [gronwallBound]
  rw [gronwallBound_of_K_ne_0 hKpos.ne']; simp only [zero_mul, zero_add]
  have h1 : 1 - K * T ≤ Real.exp (-(K * T)) := by linarith [Real.add_one_le_exp (-(K * T))]
  have h2 : (1 - K * T) * Real.exp (K * T) ≤ 1 :=
    (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  exact (mul_le_mul_of_nonneg_left (by linarith : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T))
    (div_nonneg hε hKpos.le)).trans_eq (by field_simp [hKpos.ne'])

/-- Spatial Fréchet differentiability of `osgoodBallFlow` on `diskUnit` when the velocity field is
$C^1$ on the open disk `diskUnit` (without requiring $C^1$ regularity up to `∂D`), with derivative
equal to the variational linear propagator `TauCeti.linearPropagator`. -/
theorem hasFDerivAt_osgoodBallFlow_diskUnit {v : ℝ → ℂ → ℂ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hv_diff : ∀ t : ℝ, ∀ y ∈ diskUnit, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit))
    (s t : ℝ) {x : ℂ} (hx : x ∈ diskUnit) :
    HasFDerivAt (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan s t)
      (TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ)
        (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan s τ x)) t s) x := by
  let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
  have hx_cb := mem_closedBall_of_diskUnit hx
  have hΦ_cont_x : Continuous (fun τ : ℝ ↦ Φ s τ x) :=
    (continuousOn_osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan).comp_continuous
      (((continuous_const (y := s)).prodMk continuous_id).prodMk continuous_const)
      fun _ ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx_cb⟩
  have hΦ_open : ∀ τ : ℝ, Φ s τ x ∈ diskUnit := fun τ ↦
    diskUnit_def.symm ▸ osgoodBallFlow_mem_ball zero_lt_one hv_cont hv_lip hv_tan s τ
      (diskUnit_def ▸ hx)
  let A : ℝ → (ℂ →L[ℝ] ℂ) := fun τ ↦ fderiv ℝ (v τ) (Φ s τ x)
  have hA_cont : Continuous A :=
    hv_fderiv_cont.comp_continuous (continuous_id.prodMk hΦ_cont_x)
      fun τ ↦ ⟨mem_univ _, hΦ_open τ⟩
  let J : ℝ → (ℂ →L[ℝ] ℂ) := fun τ ↦ TauCeti.linearPropagator A τ s
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let a : ℝ := min s t; let b : ℝ := max s t; let T : ℝ := |t - s|
  have hba : b - a = T := max_sub_min_eq_abs s t
  -- Build a compact tubular neighborhood `K` of the trajectory `τ ↦ Φ s τ x` inside `diskUnit`.
  let γ_img : Set ℂ := (fun τ ↦ Φ s τ x) '' Icc a b
  have hγ_comp : IsCompact γ_img := isCompact_Icc.image hΦ_cont_x
  have hγ_sub : γ_img ⊆ diskUnit := by rintro _ ⟨τ, _, rfl⟩; exact hΦ_open τ
  obtain ⟨r₂, hr₂_pos, hr₂_thick⟩ :=
    hγ_comp.exists_thickening_subset_open (diskUnit_def ▸ isOpen_ball) hγ_sub
  let r : ℝ := r₂ / 2
  have hr : 0 < r := half_pos hr₂_pos
  let K : Set ℂ := cthickening r γ_img
  have hK_comp : IsCompact K := hγ_comp.cthickening
  have hK_sub : K ⊆ diskUnit :=
    (cthickening_subset_thickening' hr₂_pos (half_lt_self hr₂_pos) γ_img).trans hr₂_thick
  have hball_sub_K : ∀ τ ∈ Icc a b, closedBall (Φ s τ x) r ⊆ K := fun τ hτ ↦
    closedBall_subset_cthickening (show Φ s τ x ∈ γ_img from ⟨τ, hτ, rfl⟩) r
  have hIK_comp : IsCompact (Icc a b ×ˢ K) := isCompact_Icc.prod hK_comp
  have hIK_sub : Icc a b ×ˢ K ⊆ univ ×ˢ diskUnit := Set.prod_mono (subset_univ _) hK_sub
  obtain ⟨L₀, hL₀⟩ := hIK_comp.exists_bound_of_continuousOn (hv_fderiv_cont.mono hIK_sub)
  let L : ℝ := max L₀ 0; have hL : 0 ≤ L := le_max_right _ _
  have hDf_le : ∀ τ ∈ Icc a b, ∀ y ∈ K, ‖fderiv ℝ (v τ) y‖ ≤ L :=
    fun τ hτ y hy ↦ (hL₀ (τ, y) ⟨hτ, hy⟩).trans (le_max_left _ _)
  let η : ℝ := ε / ((T + 1) * Real.exp (2 * L * T))
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨σ, hσ, hσ_spec⟩ := (Metric.uniformContinuousOn_iff.mp <|
    hIK_comp.uniformContinuousOn_of_continuous (hv_fderiv_cont.mono hIK_sub)) η hη
  -- Ensure `Φ s τ (x + h)` stays within `min r (σ / 2)` of `Φ s τ x` for all `τ ∈ Icc a b`.
  let ρ : ℝ := min r (σ / 2)
  have hρ : 0 < ρ := lt_min hr (half_pos hσ)
  have hΦ_uc : UniformContinuousOn (fun p : ℝ × ℂ ↦ Φ s p.1 p.2)
      (Icc a b ×ˢ closedBall Complex.I 1) :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous <|
      (continuousOn_osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan).comp
        (((continuousOn_const (c := s)).prodMk continuousOn_fst).prodMk continuousOn_snd)
        (fun p hp ↦ ⟨⟨mem_univ _, mem_univ _⟩, hp.2⟩)
  obtain ⟨δ_tube, hδ_tube_pos, hδ_tube⟩ := (Metric.uniformContinuousOn_iff.mp hΦ_uc) ρ hρ
  let δ : ℝ := min ((1 - ‖x - Complex.I‖) / 2) (min (δ_tube / 2) (ρ / Real.exp (L * T)))
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr (mem_diskUnit_iff.mp hx)) two_pos)
    (lt_min (half_pos hδ_tube_pos) (div_pos hρ (Real.exp_pos _)))
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hδ] with h hh
  have hh_le : ‖h‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hh
  have hxh : x + h ∈ closedBall Complex.I 1 := by
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖x + h - Complex.I‖ ≤ ‖x - Complex.I‖ + ‖h‖ := by
      simpa only [add_sub_right_comm] using norm_add_le (x - Complex.I) h
    linarith [hh_le.trans (min_le_left _ _), mem_diskUnit_iff.mp hx]
  have h_in_rho : ∀ τ ∈ Icc a b, Φ s τ (x + h) ∈ closedBall (Φ s τ x) ρ := fun τ hτ ↦ by
    have hd : dist (τ, x + h) (τ, x) < δ_tube := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm, add_sub_cancel_left]
      exact lt_of_le_of_lt (hh_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (half_lt_self hδ_tube_pos)
    exact (hδ_tube (τ, x + h) ⟨hτ, hxh⟩ (τ, x) ⟨hτ, hx_cb⟩ hd).le
  have h_in_r : ∀ τ ∈ Icc a b, Φ s τ (x + h) ∈ closedBall (Φ s τ x) r := fun τ hτ ↦
    closedBall_subset_closedBall (min_le_left _ _) (h_in_rho τ hτ)
  have hdiff_bound : ∀ τ ∈ Icc a b, ‖Φ s τ (x + h) - Φ s τ x‖ ≤ ‖h‖ * Real.exp (L * T) :=
    fun τ hτ ↦ by
      have hu_sub : uIcc s τ ⊆ Icc a b := uIcc_subset_Icc ⟨min_le_left _ _, le_max_left _ _⟩ hτ
      have hgr := norm_le_gronwall_dir (f := fun r' ↦ Φ s r' (x + h) - Φ s r' x)
        (f' := fun r' ↦ v r' (Φ s r' (x + h)) - v r' (Φ s r' x)) (s := s) (t := τ) (δ := ‖h‖)
        (K := L) (ε := 0)
        (fun r' _ ↦ (osgoodBallFlow_hasDerivAt zero_lt_one hv_cont hv_lip hv_tan s r' hxh).sub
          (osgoodBallFlow_hasDerivAt zero_lt_one hv_cont hv_lip hv_tan s r' hx_cb))
        (by simp [Φ, osgoodBallFlow_self]) (fun r' hr' ↦ by
          rw [add_zero]
          have hr'_ab : r' ∈ Icc a b := hu_sub hr'
          exact (convex_closedBall (Φ s r' x) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
            (fun y hy ↦ (hv_diff r' y
              (hK_sub (hball_sub_K r' hr'_ab hy))).hasFDerivAt.hasFDerivWithinAt)
            (fun y hy ↦ hDf_le r' hr'_ab y (hball_sub_K r' hr'_ab hy))
            (mem_closedBall_self hr.le) (h_in_r r' hr'_ab))
      rw [gronwallBound_ε0] at hgr
      have hτs : |τ - s| ≤ T := abs_sub_le_iff.mpr
        ⟨by linarith [hτ.2, min_le_left s t, hba], by linarith [hτ.1, le_max_left s t, hba]⟩
      exact hgr.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτs hL)) (norm_nonneg h))
  have hrem_gr := norm_le_gronwall_dir (f := fun r' ↦ Φ s r' (x + h) - Φ s r' x - J r' h)
    (f' := fun r' ↦ v r' (Φ s r' (x + h)) - v r' (Φ s r' x) - A r' (J r' h)) (s := s) (t := t)
    (δ := 0) (K := L) (ε := η * (‖h‖ * Real.exp (L * T)))
    (fun r' _ ↦ ((osgoodBallFlow_hasDerivAt zero_lt_one hv_cont hv_lip hv_tan s r' hxh).sub
      (osgoodBallFlow_hasDerivAt zero_lt_one hv_cont hv_lip hv_tan s r' hx_cb)).sub
      (TauCeti.hasDerivAt_linearPropagator_apply hA_cont s h r'))
    (by simp [Φ, J, osgoodBallFlow_self, TauCeti.linearPropagator_self hA_cont])
    (fun r' hr' ↦ by
      have hr'_ab : r' ∈ Icc a b := hr'
      let y₀ : ℂ := Φ s r' x; let y₁ : ℂ := Φ s r' (x + h)
      have hy₀K : y₀ ∈ K := hball_sub_K r' hr'_ab (mem_closedBall_self hr.le)
      have hmvt : ‖(v r' y₁ - A r' y₁) - (v r' y₀ - A r' y₀)‖ ≤ η * ‖y₁ - y₀‖ :=
        (convex_closedBall y₀ ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun y ↦ v r' y - A r' y)
          (fun y hy ↦ ((hv_diff r' y (hK_sub (hball_sub_K r' hr'_ab
            (closedBall_subset_closedBall (min_le_left _ _) hy)))).hasFDerivAt.sub
            (A r').hasFDerivAt).hasFDerivWithinAt)
          (fun y hy ↦ by
            have hyK : y ∈ K :=
              hball_sub_K r' hr'_ab (closedBall_subset_closedBall (min_le_left _ _) hy)
            have hd := hσ_spec (r', y) ⟨hr'_ab, hyK⟩ (r', y₀) ⟨hr'_ab, hy₀K⟩ (by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              linarith [mem_closedBall.mp hy, min_le_right r (σ / 2), hσ])
            simpa only [dist_eq_norm, A, y₀] using hd.le)
          (mem_closedBall_self hρ.le) (h_in_rho r' hr'_ab)
      rw [show v r' (Φ s r' (x + h)) - v r' (Φ s r' x) - A r' (J r' h) =
          A r' (y₁ - y₀ - J r' h) + ((v r' y₁ - A r' y₁) - (v r' y₀ - A r' y₀)) by
        rw [map_sub, map_sub]; abel]
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hDf_le r' hr'_ab y₀ hy₀K) (norm_nonneg _)))
        (hmvt.trans (mul_le_mul_of_nonneg_left (hdiff_bound r' hr'_ab) hη.le))))
  calc ‖Φ s t (x + h) - Φ s t x - J t h‖
      ≤ (η * (‖h‖ * Real.exp (L * T))) * T * Real.exp (L * T) :=
        hrem_gr.trans (gronwallBound_zero_le_exp hL (by positivity))
    _ ≤ (η * (‖h‖ * Real.exp (L * T))) * (T + 1) * Real.exp (L * T) := by gcongr; linarith
    _ = ε * ‖h‖ := by
        have hpos : (T + 1) * Real.exp (2 * L * T) ≠ 0 := by positivity
        have hexp : Real.exp (L * T) * Real.exp (L * T) = Real.exp (2 * L * T) := by
          rw [← Real.exp_add]; congr 1; ring
        calc _ = η * ((T + 1) * (Real.exp (L * T) * Real.exp (L * T))) * ‖h‖ := by ring
          _ = (ε / ((T + 1) * Real.exp (2 * L * T))) * ((T + 1) * Real.exp (2 * L * T)) * ‖h‖ := by
              rw [hexp]
          _ = ε * ‖h‖ := by rw [div_mul_cancel₀ _ hpos]

private lemma hasFDerivAt_osgoodBallFlow_back_self {v : ℝ → ℂ → ℂ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (t₀ : ℝ) {x₀ : ℂ} (hx₀ : x₀ ∈ diskUnit) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan p.1 t₀ p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℂ -
        (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (v t₀ x₀)) (t₀, x₀) := by
  let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
  let L : ℝ × ℂ →L[ℝ] ℂ :=
    ContinuousLinearMap.snd ℝ ℝ ℂ - (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (v t₀ x₀)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  -- Joint continuity of `(s, τ, y) ↦ v τ (Φ s τ y)` at `(t₀, t₀, x₀)` controls the FTC integral.
  let F : (ℝ × ℝ) × ℂ → ℂ := fun q ↦ v q.1.2 (Φ q.1.1 q.1.2 q.2)
  have hF_cont : ContinuousOn F ((univ ×ˢ univ) ×ˢ closedBall Complex.I 1) :=
    hv_cont.comp (continuousOn_fst.snd.prodMk
      (continuousOn_osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan))
      fun q hq ↦ ⟨mem_univ _, osgoodBallFlow_mem_closedBall zero_lt_one hv_cont hv_lip hv_tan
        q.1.1 q.1.2 hq.2⟩
  have hF_at : ContinuousAt F ((t₀, t₀), x₀) :=
    hF_cont.continuousAt (((isOpen_univ.prod isOpen_univ).prod isOpen_ball).mem_nhds
      ⟨⟨mem_univ _, mem_univ _⟩, diskUnit_def ▸ hx₀⟩ |> fun h ↦
      Filter.mem_of_superset h (Set.prod_mono Subset.rfl ball_subset_closedBall))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hF_at ε hε
  let δ : ℝ := min ((1 - ‖x₀ - Complex.I‖) / 2) (δ₁ / 2)
  have hδ : 0 < δ := lt_min (div_pos (sub_pos.mpr (mem_diskUnit_iff.mp hx₀)) two_pos)
    (half_pos hδ₁_pos)
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ × ℂ) hδ] with p hp
  have hp_le : ‖p‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp
  have hp1_le : |p.1| ≤ δ := by
    simpa [Real.norm_eq_abs] using (norm_fst_le p).trans hp_le
  have hp2_le : ‖p.2‖ ≤ δ := (norm_snd_le p).trans hp_le
  have hx_mem : x₀ + p.2 ∈ closedBall Complex.I 1 := by
    rw [mem_closedBall, dist_eq_norm]
    have htri : ‖x₀ + p.2 - Complex.I‖ ≤ ‖x₀ - Complex.I‖ + ‖p.2‖ := by
      simpa only [add_sub_right_comm] using norm_add_le (x₀ - Complex.I) p.2
    linarith [hp2_le.trans (min_le_left _ _), mem_diskUnit_iff.mp hx₀]
  have hderiv : ∀ τ ∈ uIcc (t₀ + p.1) t₀,
      HasDerivAt (fun r ↦ Φ (t₀ + p.1) r (x₀ + p.2))
        (v τ (Φ (t₀ + p.1) τ (x₀ + p.2))) τ :=
    fun τ _ ↦ osgoodBallFlow_hasDerivAt zero_lt_one hv_cont hv_lip hv_tan (t₀ + p.1) τ hx_mem
  have hint : IntervalIntegrable (fun τ ↦ v τ (Φ (t₀ + p.1) τ (x₀ + p.2))) volume (t₀ + p.1) t₀ :=
    (hF_cont.comp_continuous (((continuous_const (y := t₀ + p.1)).prodMk continuous_id).prodMk
      continuous_const) (fun _ ↦ ⟨⟨mem_univ _, mem_univ _⟩, hx_mem⟩)).intervalIntegrable _ _
  have hftc : Φ (t₀ + p.1) t₀ (x₀ + p.2) - (x₀ + p.2) =
      ∫ τ in (t₀ + p.1)..t₀, v τ (Φ (t₀ + p.1) τ (x₀ + p.2)) := by
    simpa only [Φ, osgoodBallFlow_self] using
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
  have hconst_int : ∫ _ in (t₀ + p.1)..t₀, v t₀ x₀ = (-p.1) • v t₀ x₀ := by
    rw [intervalIntegral.integral_const, show t₀ - (t₀ + p.1) = -p.1 by ring]
  have hΦ_self : Φ t₀ t₀ x₀ = x₀ := osgoodBallFlow_self zero_lt_one hv_cont hv_lip hv_tan t₀ x₀
  have hrem_eq : Φ (t₀ + p.1) t₀ (x₀ + p.2) - Φ t₀ t₀ x₀ - L p =
      ∫ τ in (t₀ + p.1)..t₀, (v τ (Φ (t₀ + p.1) τ (x₀ + p.2)) - v t₀ x₀) := by
    have hL : L p = p.2 - p.1 • v t₀ x₀ := by
      simp [L, ContinuousLinearMap.smulRight_apply]
    rw [hΦ_self, hL,
      show Φ (t₀ + p.1) t₀ (x₀ + p.2) - x₀ - (p.2 - p.1 • v t₀ x₀) =
        (Φ (t₀ + p.1) t₀ (x₀ + p.2) - (x₀ + p.2)) - (-p.1) • v t₀ x₀ by
        rw [neg_smul]; abel,
      hftc, ← hconst_int, ← intervalIntegral.integral_sub hint intervalIntegrable_const]
  rw [show (t₀, x₀) + p = (t₀ + p.1, x₀ + p.2) by rfl, hrem_eq]
  have hbound : ∀ τ ∈ uIoc (t₀ + p.1) t₀,
      ‖v τ (Φ (t₀ + p.1) τ (x₀ + p.2)) - v t₀ x₀‖ ≤ ε := fun τ hτ ↦ by
    have hτ_le : |τ - t₀| ≤ |p.1| := by
      rcases le_total (t₀ + p.1) t₀ with hle | hle
      · rw [uIoc_of_le hle] at hτ
        rw [abs_of_nonpos (sub_nonpos.mpr hτ.2), abs_of_nonpos (by linarith)]
        linarith [hτ.1]
      · rw [uIoc_of_ge hle] at hτ
        rw [abs_of_nonneg (sub_nonneg.mpr hτ.1.le), abs_of_nonneg (by linarith)]
        linarith [hτ.2]
    have hdist : dist ((t₀ + p.1, τ), x₀ + p.2) ((t₀, t₀), x₀) < δ₁ := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_eq_norm,
        add_sub_cancel_left, add_sub_cancel_left]
      exact max_lt (max_lt
        (lt_of_le_of_lt (hp1_le.trans (min_le_right _ _)) (half_lt_self hδ₁_pos))
        (lt_of_le_of_lt (hτ_le.trans (hp1_le.trans (min_le_right _ _))) (half_lt_self hδ₁_pos)))
        (lt_of_le_of_lt (hp2_le.trans (min_le_right _ _)) (half_lt_self hδ₁_pos))
    have hspec := hδ₁ hdist
    simpa only [F, hΦ_self, dist_eq_norm] using hspec.le
  calc ‖∫ τ in (t₀ + p.1)..t₀, (v τ (Φ (t₀ + p.1) τ (x₀ + p.2)) - v t₀ x₀)‖
      ≤ ε * |t₀ - (t₀ + p.1)| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε * |p.1| := by rw [show t₀ - (t₀ + p.1) = -p.1 by ring, abs_neg]
    _ ≤ ε * ‖p‖ := mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_fst_le p) hε.le

/-- Initial-time differentiability of `s ↦ osgoodBallFlow s t x` for `x ∈ diskUnit` under open-disk
$C^1$ regularity of the velocity field `v`. -/
theorem hasDerivAt_osgoodBallFlow_fst_diskUnit {v : ℝ → ℂ → ℂ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hv_diff : ∀ t : ℝ, ∀ y ∈ diskUnit, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit))
    (s₀ t : ℝ) {x : ℂ} (hx : x ∈ diskUnit) :
    HasDerivAt (fun s ↦ osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan s t x)
      (-(TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ)
        (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan s₀ τ x)) t s₀ (v s₀ x))) s₀ := by
  let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
  have h1 : HasDerivAt (fun s ↦ Φ s s₀ x) (-v s₀ x) s₀ := by
    have hpair : HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : ℂ)) s₀ :=
      (hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ x)
    have hcomp := (hasFDerivAt_osgoodBallFlow_back_self hv_cont hv_lip hv_tan s₀ hx).comp_hasDerivAt
      s₀ hpair
    simpa only [Function.comp_def, FunLike.coe_sub, Pi.sub_apply,
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.smulRight_apply, one_smul, zero_sub] using hcomp
  have h2 : HasFDerivAt (Φ s₀ t)
      (TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ) (Φ s₀ τ x)) t s₀) (Φ s₀ s₀ x) := by
    rw [show Φ s₀ s₀ x = x from osgoodBallFlow_self zero_lt_one hv_cont hv_lip hv_tan s₀ x]
    exact hasFDerivAt_osgoodBallFlow_diskUnit hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont s₀ t hx
  have hcomp := h2.comp_hasDerivAt s₀ h1
  have heq : Φ s₀ t ∘ (fun s ↦ Φ s s₀ x) = fun s ↦ Φ s t x := funext fun s ↦
    osgoodBallFlow_comp zero_lt_one hv_cont hv_lip hv_tan s s₀ t (mem_closedBall_of_diskUnit hx)
  rw [heq, map_neg] at hcomp
  exact hcomp

/-- **Joint space-time Fréchet differentiability of the inverse flow `(t, x) ↦ Φ t 0 x`** at every
`(t₀, x₀) ∈ ℝ × diskUnit`, with exact derivative
`(h, k) ↦ D_x(Φ t₀ 0)(x₀)(k - h • v(t₀, x₀))`. -/
theorem hasFDerivAt_osgoodBallFlow_inv_joint {v : ℝ → ℂ → ℂ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hv_diff : ∀ t : ℝ, ∀ y ∈ diskUnit, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit))
    (t₀ : ℝ) {x₀ : ℂ} (hx₀ : x₀ ∈ diskUnit) :
    HasFDerivAt (fun p : ℝ × ℂ ↦ osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan p.1 0 p.2)
      ((TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ)
        (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t₀ τ x₀)) 0 t₀).comp
        (ContinuousLinearMap.snd ℝ ℝ ℂ -
          (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (v t₀ x₀))) (t₀, x₀) := by
  let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
  have h1 := hasFDerivAt_osgoodBallFlow_back_self hv_cont hv_lip hv_tan t₀ hx₀
  have h2 : HasFDerivAt (Φ t₀ 0)
      (TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ) (Φ t₀ τ x₀)) 0 t₀) (Φ t₀ t₀ x₀) := by
    rw [show Φ t₀ t₀ x₀ = x₀ from osgoodBallFlow_self zero_lt_one hv_cont hv_lip hv_tan t₀ x₀]
    exact hasFDerivAt_osgoodBallFlow_diskUnit hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont t₀ 0 hx₀
  have hcomp := h2.comp (t₀, x₀) h1
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod (diskUnit_def ▸ isOpen_ball)).mem_nhds
    ⟨mem_univ t₀, hx₀⟩] with p hp
  exact (osgoodBallFlow_comp zero_lt_one hv_cont hv_lip hv_tan p.1 t₀ 0
    (mem_closedBall_of_diskUnit hp.2)).symm

/-- Corollary: `(t, x) ↦ osgoodBallFlow t 0 x` is jointly differentiable at `(t₀, x₀)` for every
`t₀ : ℝ` and `x₀ ∈ diskUnit`. -/
theorem differentiableAt_osgoodBallFlow_inv_joint {v : ℝ → ℂ → ℂ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hv_diff : ∀ t : ℝ, ∀ y ∈ diskUnit, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit))
    (t₀ : ℝ) {x₀ : ℂ} (hx₀ : x₀ ∈ diskUnit) :
    DifferentiableAt ℝ
      (fun p : ℝ × ℂ ↦ osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan p.1 0 p.2) (t₀, x₀) :=
  (hasFDerivAt_osgoodBallFlow_inv_joint hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont t₀
    hx₀).differentiableAt

/-! ### 2. Classical transport PDE along characteristics -/

/-- Joint space-time Fréchet differentiability of an advected scalar `ω t x = ω₀ (Φ t 0 x)` when
`ω₀` is differentiable at `Φ t₀ 0 x₀`. -/
theorem hasFDerivAt_comp_osgoodBallFlow_inv {v : ℝ → ℂ → ℂ} {ω₀ : ℂ → ℝ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hv_diff : ∀ t : ℝ, ∀ y ∈ diskUnit, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit))
    (t₀ : ℝ) {x₀ : ℂ} (hx₀ : x₀ ∈ diskUnit)
    (hω₀ : DifferentiableAt ℝ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t₀ 0 x₀)) :
    HasFDerivAt
      (fun p : ℝ × ℂ ↦ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan p.1 0 p.2))
      ((fderiv ℝ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t₀ 0 x₀)).comp
        ((TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ)
          (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t₀ τ x₀)) 0 t₀).comp
          (ContinuousLinearMap.snd ℝ ℝ ℂ -
            (ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (v t₀ x₀)))) (t₀, x₀) :=
  hω₀.hasFDerivAt.comp (t₀, x₀)
    (hasFDerivAt_osgoodBallFlow_inv_joint hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont t₀ hx₀)

/-- **Classical transport PDE along `osgoodBallFlow`**: if `ω t x = ω₀ (Φ t 0 x)` and `ω₀` is
differentiable at `Φ t₀ 0 x₀`, then `uncurry ω` is jointly differentiable at `(t₀, x₀)` and
`∂ₜ ω(t₀, x₀) + (Dₓ ω(t₀, x₀))(v(t₀, x₀)) = 0`. -/
theorem transport_pde_of_comp_osgoodBallFlow_inv {v : ℝ → ℂ → ℂ} {ω₀ : ℂ → ℝ}
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hv_diff : ∀ t : ℝ, ∀ y ∈ diskUnit, DifferentiableAt ℝ (v t) y)
    (hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit))
    (t₀ : ℝ) {x₀ : ℂ} (hx₀ : x₀ ∈ diskUnit)
    (hω₀ : DifferentiableAt ℝ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t₀ 0 x₀)) :
    DifferentiableAt ℝ
      (uncurry fun t x ↦ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t 0 x)) (t₀, x₀) ∧
      deriv (fun s ↦ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan s 0 x₀)) t₀ +
        fderiv ℝ (fun x ↦ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t₀ 0 x)) x₀
          (v t₀ x₀) = 0 := by
  let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
  let J := TauCeti.linearPropagator (fun τ ↦ fderiv ℝ (v τ) (Φ t₀ τ x₀)) 0 t₀
  have hjoint := hasFDerivAt_comp_osgoodBallFlow_inv hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont
    t₀ hx₀ hω₀
  have ht : HasDerivAt (fun s ↦ ω₀ (Φ s 0 x₀)) (-(fderiv ℝ ω₀ (Φ t₀ 0 x₀) (J (v t₀ x₀)))) t₀ := by
    have h := hω₀.hasFDerivAt.comp_hasDerivAt t₀
      (hasDerivAt_osgoodBallFlow_fst_diskUnit hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont t₀ 0 hx₀)
    simpa only [Function.comp_def, map_neg] using h
  have hx : HasFDerivAt (fun x ↦ ω₀ (Φ t₀ 0 x)) ((fderiv ℝ ω₀ (Φ t₀ 0 x₀)).comp J) x₀ :=
    hω₀.hasFDerivAt.comp x₀
      (hasFDerivAt_osgoodBallFlow_diskUnit hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont t₀ 0 hx₀)
  refine ⟨hjoint.differentiableAt, ?_⟩
  rw [ht.deriv, hx.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_add_cancel]

/-! ### 3. Coupled Biot–Savart Hölder-to-$C^1$ classical regularity upgrade -/

private lemma exists_lipschitz_on_closedBall_of_contDiff {ω₀ : ℂ → ℝ} (hω₀ : ContDiff ℝ 1 ω₀) :
    ∃ K ≥ 0, ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
      |ω₀ x - ω₀ y| ≤ K * ‖x - y‖ := by
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall Complex.I 1).exists_bound_of_continuousOn
    (hω₀.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max K₀ 0, le_max_right K₀ 0, fun x hx y hy ↦ ?_⟩
  have hle := (convex_closedBall Complex.I 1).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hω₀.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (hK₀ z hz).trans (le_max_left K₀ 0)) hy hx
  simpa only [Real.norm_eq_abs] using hle

/-- **Coupled Biot–Savart Hölder-to-$C^1$ classical regularity upgrade**:
if `ω₀ : ℂ → ℝ` is $C^1$, `v` is an Osgood-admissible velocity field on `closedBall Complex.I 1`
coupled via `v t x = diskBiotSavart (fun y ↦ ω₀ (Φ t 0 y)) x` on `diskUnit`, then the advected
vorticity `ω t x = ω₀ (Φ t 0 x)` and velocity `diskBiotSavart (ω t)` upgrade to a classical $C^1$
solution of the 2D Euler vorticity–velocity system on `diskUnit`:
1. `uncurry ω` is jointly differentiable at every `(t, x) ∈ (0, ∞) × diskUnit`,
2. `∂ₜ ω(t, x) + (Dₓ ω(t, x))(diskBiotSavart (ω t) x) = 0` on `(0, ∞) × diskUnit`,
3. `diskBiotSavart (ω t)` is $C^1$ on `diskUnit` for every `t : ℝ`,
4. `diskBiotSavart (ω t)` is classically divergence-free on `diskUnit` for every `t : ℝ`,
5. `-planarCurl (diskBiotSavart (ω t)) x = ω t x` for every `t : ℝ` and `x ∈ diskUnit`. -/
theorem classical_transport_of_coupled_biotSavart_flow {ω₀ : ℂ → ℝ} {v : ℝ → ℂ → ℂ}
    (hω₀ : ContDiff ℝ 1 ω₀)
    (hv_cont : ContinuousOn (uncurry v) (univ ×ˢ closedBall Complex.I 1))
    (hv_lip : ∀ a b : ℝ, ∃ L ≥ 0, ∀ t ∈ Icc a b,
      ∀ x ∈ closedBall Complex.I 1, ∀ y ∈ closedBall Complex.I 1,
        ‖v t x - v t y‖ ≤ L * logLipModulus ‖x - y‖)
    (hv_tan : ∀ t : ℝ, ∀ y : ℂ, ‖y - Complex.I‖ = 1 → inner ℝ (v t y) (y - Complex.I) = 0)
    (hcouple : ∀ t : ℝ, ∀ x ∈ diskUnit,
      v t x = diskBiotSavart
        (fun y ↦ ω₀ (osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan t 0 y)) x) :
    let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
    let ω : ℝ → ℂ → ℝ := fun t x ↦ ω₀ (Φ t 0 x)
    (∀ t > 0, ∀ x ∈ diskUnit, DifferentiableAt ℝ (uncurry ω) (t, x)) ∧
      (∀ t > 0, ∀ x ∈ diskUnit,
        deriv (fun s ↦ ω s x) t + fderiv ℝ (ω t) x (diskBiotSavart (ω t) x) = 0) ∧
      (∀ t : ℝ, ContDiffOn ℝ 1 (diskBiotSavart (ω t)) diskUnit) ∧
      (∀ t : ℝ, TauCeti.PDE.IsClassicalDivergenceFreeOn diskUnit (diskBiotSavart (ω t))) ∧
      (∀ t : ℝ, ∀ x ∈ diskUnit, -planarCurl (diskBiotSavart (ω t)) x = ω t x) := by
  let Φ := osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan
  let ω : ℝ → ℂ → ℝ := fun t x ↦ ω₀ (Φ t 0 x)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall Complex.I 1).exists_bound_of_continuousOn
    hω₀.continuous.continuousOn
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hωb : ∀ t : ℝ, ∀ y ∈ diskUnit, |ω t y| ≤ M := fun t y hy ↦ by
    have hmem := osgoodBallFlow_mem_closedBall zero_lt_one hv_cont hv_lip hv_tan t 0
      (mem_closedBall_of_diskUnit hy)
    simpa only [Real.norm_eq_abs] using (hM₀ (Φ t 0 y) hmem).trans (le_max_left _ _)
  have hωm : ∀ t : ℝ, Measurable (ω t) := fun t ↦
    hω₀.continuous.measurable.comp (PaperLib.Analysis.PlanarEuler.measurable_osgoodBallFlow
      zero_lt_one hv_cont hv_lip hv_tan t 0)
  have hωc : ContinuousOn (fun p : ℝ × ℂ ↦ ω p.1 p.2) (univ ×ˢ diskUnit) :=
    hω₀.continuous.comp_continuousOn <|
      (continuousOn_osgoodBallFlow zero_lt_one hv_cont hv_lip hv_tan).comp
        ((continuousOn_fst.prodMk (continuousOn_const (c := (0 : ℝ)))).prodMk continuousOn_snd)
        fun p hp ↦ ⟨⟨mem_univ _, mem_univ _⟩, mem_closedBall_of_diskUnit hp.2⟩
  obtain ⟨K, hK, hK_lip⟩ := exists_lipschitz_on_closedBall_of_contDiff hω₀
  -- On every compact time window `Icc (-T) T` (`T > 0`), `ω` is uniformly `α`-Hölder on `diskUnit`.
  have hhold_win : ∀ T : ℝ, 0 < T →
      ∃ α : ℝ, 0 < α ∧ ∀ x₀ ∈ diskUnit, ∃ r > 0, ∃ H ≥ 0,
        closedBall x₀ (2 * r) ⊆ diskUnit ∧
        ∀ t ∈ Icc (-T) T, ∀ y₁ ∈ ball x₀ (2 * r), ∀ y₂ ∈ ball x₀ (2 * r),
          |ω t y₁ - ω t y₂| ≤ H * ‖y₁ - y₂‖ ^ α := by
    intro T hT
    obtain ⟨L, hL, hL_ab⟩ := hv_lip (-T) T
    let α : ℝ := Real.exp (-L * T)
    have hα : 0 < α := Real.exp_pos _
    refine ⟨α, hα, fun x₀ hx₀ ↦ ?_⟩
    -- Choose `r > 0` small enough that `4 * r < 1` and `e^2 * (4 * r / e^2) ^ α < 1`.
    let δ₀ : ℝ := Real.exp 2 * (Real.exp (-2)) ^ α⁻¹ / 2
    have hδ₀ : 0 < δ₀ := by positivity
    let r : ℝ := min ((1 - ‖x₀ - Complex.I‖) / 4) (min (1 / 8) (δ₀ / 4))
    have hr : 0 < r := lt_min (div_pos (sub_pos.mpr (mem_diskUnit_iff.mp hx₀)) (by norm_num))
      (lt_min (by norm_num) (div_pos hδ₀ (by norm_num)))
    let H : ℝ := K * Real.exp 2 * (Real.exp 2) ^ (-α)
    refine ⟨r, hr, H, by positivity, ?_, ?_⟩
    · intro y hy
      rw [mem_diskUnit_iff]
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [mem_closedBall, dist_eq_norm] using hy
      have htri : ‖y - Complex.I‖ ≤ ‖y - x₀‖ + ‖x₀ - Complex.I‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y - x₀) (x₀ - Complex.I)
      linarith [min_le_left ((1 - ‖x₀ - Complex.I‖) / 4) (min (1 / 8) (δ₀ / 4)),
        mem_diskUnit_iff.mp hx₀]
    · intro t ht y₁ hy₁ y₂ hy₂
      have hy₁_sub : y₁ ∈ diskUnit := by
        rw [mem_diskUnit_iff]
        have h1 : ‖y₁ - x₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hy₁
        have htri : ‖y₁ - Complex.I‖ ≤ ‖y₁ - x₀‖ + ‖x₀ - Complex.I‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y₁ - x₀) (x₀ - Complex.I)
        linarith [min_le_left ((1 - ‖x₀ - Complex.I‖) / 4) (min (1 / 8) (δ₀ / 4)),
          mem_diskUnit_iff.mp hx₀]
      have hy₂_sub : y₂ ∈ diskUnit := by
        rw [mem_diskUnit_iff]
        have h2 : ‖y₂ - x₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hy₂
        have htri : ‖y₂ - Complex.I‖ ≤ ‖y₂ - x₀‖ + ‖x₀ - Complex.I‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (y₂ - x₀) (x₀ - Complex.I)
        linarith [min_le_left ((1 - ‖x₀ - Complex.I‖) / 4) (min (1 / 8) (δ₀ / 4)),
          mem_diskUnit_iff.mp hx₀]
      by_cases h12 : y₁ = y₂
      · subst h12; simp [Real.zero_rpow hα.ne']
      have hpos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
      have hdist_lt : ‖y₁ - y₂‖ < 4 * r := by
        have h1 : ‖y₁ - x₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hy₁
        have h2 : ‖y₂ - x₀‖ < 2 * r := by simpa [mem_ball, dist_eq_norm] using hy₂
        have htri : ‖y₁ - y₂‖ ≤ ‖y₁ - x₀‖ + ‖y₂ - x₀‖ := by
          rw [show y₁ - y₂ = (y₁ - x₀) - (y₂ - x₀) by ring]; exact norm_sub_le _ _
        linarith
      have hle1 : ‖y₁ - y₂‖ ≤ 1 := by
        have hr8 : r ≤ 1 / 8 := (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hleδ : ‖y₁ - y₂‖ < δ₀ := by
        have hrδ : r ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have hdiv_lt : ‖y₁ - y₂‖ / Real.exp 2 < (Real.exp (-2)) ^ α⁻¹ := by
        have hpos_e : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
        rw [div_lt_iff₀ hpos_e]
        have hprod_pos : 0 < Real.exp 2 * (Real.exp (-2)) ^ α⁻¹ :=
          mul_pos hpos_e (Real.rpow_pos_of_pos (Real.exp_pos (-2)) α⁻¹)
        have hhalf : δ₀ < Real.exp 2 * (Real.exp (-2)) ^ α⁻¹ := by
          dsimp [δ₀]; linarith
        exact (hleδ.trans hhalf).trans_eq (mul_comm _ _)
      have hdiv_le1 : ‖y₁ - y₂‖ / Real.exp 2 ≤ 1 :=
        (div_le_one (Real.exp_pos 2)).mpr (hle1.trans (Real.one_le_exp (by norm_num)))
      let β : ℝ := Real.exp (-L * |0 - t|)
      have hα_le_β : α ≤ β := by
        apply Real.exp_le_exp.mpr
        have ht_abs : |0 - t| ≤ T := by
          rw [zero_sub, abs_neg, abs_le]; exact ⟨ht.1, ht.2⟩
        nlinarith
      have hrpow_le : (‖y₁ - y₂‖ / Real.exp 2) ^ β ≤ (‖y₁ - y₂‖ / Real.exp 2) ^ α :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hpos (Real.exp_pos 2)) hdiv_le1 hα_le_β
      have hsmall_α : Real.exp 2 * (‖y₁ - y₂‖ / Real.exp 2) ^ α < 1 := by
        have hlt : (‖y₁ - y₂‖ / Real.exp 2) ^ α < ((Real.exp (-2)) ^ α⁻¹) ^ α :=
          Real.rpow_lt_rpow (div_nonneg hpos.le (Real.exp_pos 2).le) hdiv_lt hα
        rw [← Real.rpow_mul (Real.exp_pos (-2)).le, inv_mul_cancel₀ hα.ne', Real.rpow_one] at hlt
        calc Real.exp 2 * (‖y₁ - y₂‖ / Real.exp 2) ^ α
            < Real.exp 2 * Real.exp (-2) := mul_lt_mul_of_pos_left hlt (Real.exp_pos 2)
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hsmall : Real.exp 2 * (‖y₁ - y₂‖ / Real.exp 2) ^ β < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 2).le) hsmall_α
      have hflow := norm_osgoodBallFlow_sub_le zero_lt_one hv_cont hv_lip hv_tan hL ht
        ⟨by linarith, hT.le⟩ (mem_closedBall_of_diskUnit hy₁_sub)
        (mem_closedBall_of_diskUnit hy₂_sub) hL_ab hpos hle1 hsmall
      have hlip := hK_lip (Φ t 0 y₁)
        (osgoodBallFlow_mem_closedBall zero_lt_one hv_cont hv_lip hv_tan t 0
          (mem_closedBall_of_diskUnit hy₁_sub))
        (Φ t 0 y₂)
        (osgoodBallFlow_mem_closedBall zero_lt_one hv_cont hv_lip hv_tan t 0
          (mem_closedBall_of_diskUnit hy₂_sub))
      calc |ω t y₁ - ω t y₂|
          ≤ K * ‖Φ t 0 y₁ - Φ t 0 y₂‖ := hlip
        _ ≤ K * (Real.exp 2 * (‖y₁ - y₂‖ / Real.exp 2) ^ β) :=
            mul_le_mul_of_nonneg_left hflow hK
        _ ≤ K * (Real.exp 2 * (‖y₁ - y₂‖ / Real.exp 2) ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hrpow_le (Real.exp_pos 2).le) hK
        _ = H * ‖y₁ - y₂‖ ^ α := by
            rw [Real.div_rpow hpos.le (Real.exp_pos 2).le, div_eq_mul_inv,
              ← Real.rpow_neg (Real.exp_pos 2).le]
            dsimp [H]; ring
  -- Deduce spatial C^1 regularity, div-free, curl recovery at every `t : ℝ`.
  have hspatial : ∀ t : ℝ, ContDiffOn ℝ 1 (diskBiotSavart (ω t)) diskUnit ∧
      TauCeti.PDE.IsClassicalDivergenceFreeOn diskUnit (diskBiotSavart (ω t)) ∧
      ∀ x ∈ diskUnit, -planarCurl (diskBiotSavart (ω t)) x = ω t x := fun t ↦ by
    let T : ℝ := |t| + 1
    have hT : 0 < T := by positivity
    obtain ⟨α, hα, hloc⟩ := hhold_win T hT
    have ht_mem : t ∈ Icc (-T) T := by
      have := abs_le.mp (le_refl |t|)
      exact ⟨by linarith, by linarith⟩
    exact contDiffOn_one_diskBiotSavart_of_locallyHolder hM hα (hωm t) (hωb t) fun x₀ hx₀ ↦ by
      obtain ⟨r, hr, H, hH, hsub, hH_spec⟩ := hloc x₀ hx₀
      exact ⟨r, hr, H, hH, hsub, fun y₁ hy₁ y₂ hy₂ ↦ hH_spec t ht_mem y₁ hy₁ y₂ hy₂⟩
  -- Deduce `hv_diff` and `hv_fderiv_cont` on `univ ×ˢ diskUnit` using `hcouple`!
  have hopen_disk : IsOpen diskUnit := diskUnit_def ▸ isOpen_ball
  have hv_eq_nhds : ∀ t : ℝ, ∀ x ∈ diskUnit, v t =ᶠ[𝓝 x] diskBiotSavart (ω t) := fun t x hx ↦
    Filter.mem_of_superset (hopen_disk.mem_nhds hx) fun y hy ↦ hcouple t y hy
  have hv_diff : ∀ t : ℝ, ∀ x ∈ diskUnit, DifferentiableAt ℝ (v t) x := fun t x hx ↦
    (((hspatial t).1.differentiableOn one_ne_zero).differentiableAt
      (hopen_disk.mem_nhds hx)).congr_of_eventuallyEq (hv_eq_nhds t x hx)
  have hv_fderiv_eq : ∀ t : ℝ, ∀ x ∈ diskUnit,
      fderiv ℝ (v t) x = fderiv ℝ (diskBiotSavart (ω t)) x := fun t x hx ↦
    (hv_eq_nhds t x hx).fderiv_eq
  have hv_fderiv_cont : ContinuousOn (fun p : ℝ × ℂ ↦ fderiv ℝ (v p.1) p.2) (univ ×ˢ diskUnit) := by
    refine ContinuousOn.congr (f := fun p : ℝ × ℂ ↦ fderiv ℝ (diskBiotSavart (ω p.1)) p.2) ?_
      fun p hp ↦ hv_fderiv_eq p.1 p.2 hp.2
    intro ⟨t₀, x₀⟩ ⟨_, hx₀⟩
    let T : ℝ := |t₀| + 1
    have hT : 0 < T := by positivity
    obtain ⟨α, hα, hloc⟩ := hhold_win T hT
    have hcont_T := continuousOn_fderiv_diskBiotSavart_time (I := Icc (-T) T) hM hα
      (fun t _ ↦ hωm t) (fun t _ ↦ hωb t)
      (hωc.mono (prod_subset_prod_left (subset_univ _))) hloc
    have hopen_nhds : (Ioo (-T) T ×ˢ diskUnit) ∈ 𝓝 (t₀, x₀) :=
      (isOpen_Ioo.prod hopen_disk).mem_nhds
        ⟨⟨by linarith [neg_abs_le t₀], by linarith [le_abs_self t₀]⟩, hx₀⟩
    have hsub_T : Ioo (-T) T ×ˢ diskUnit ⊆ Icc (-T) T ×ˢ diskUnit :=
      prod_subset_prod_left Ioo_subset_Icc_self
    exact (hcont_T.continuousAt (Filter.mem_of_superset hopen_nhds hsub_T)).continuousWithinAt
  -- Combine with `transport_pde_of_comp_osgoodBallFlow_inv`!
  refine ⟨?_, ?_, fun t ↦ (hspatial t).1, fun t ↦ (hspatial t).2.1, fun t ↦ (hspatial t).2.2⟩
  · intro t _ x hx
    exact (transport_pde_of_comp_osgoodBallFlow_inv hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont
      t hx (hω₀.differentiable one_ne_zero _)).1
  · intro t _ x hx
    rw [← hcouple t x hx]
    exact (transport_pde_of_comp_osgoodBallFlow_inv hv_cont hv_lip hv_tan hv_diff hv_fderiv_cont
      t hx (hω₀.differentiable one_ne_zero _)).2

/-! ### 4. Smooth odd step initial vorticity `smoothOddStep` -/

/-- Smooth odd step vorticity profile with transition width `c`:
`smoothOddStep c z = Real.smoothTransition (z.re / c) - Real.smoothTransition (-z.re / c)`. -/
def smoothOddStep (c : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (z.re / c) - Real.smoothTransition (-z.re / c)

/-- Defining equation for `PlanarEuler.smoothOddStep`. -/
theorem smoothOddStep_def (c : ℝ) (z : ℂ) :
    smoothOddStep c z = Real.smoothTransition (z.re / c) - Real.smoothTransition (-z.re / c) := by
  rfl

/-- `smoothOddStep c` is infinitely smooth (`ContDiff ℝ (⊤ : ℕ∞)`) on `ℂ` for every `c : ℝ`. -/
theorem contDiff_smoothOddStep (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (smoothOddStep c) := by
  have hre : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff
  exact (Real.smoothTransition.contDiff.comp (hre.div_const c)).sub
    (Real.smoothTransition.contDiff.comp (hre.neg.div_const c))

/-- Vertical-reflection oddness: `smoothOddStep c (reflectVert z) = -smoothOddStep c z`. -/
@[simp, grind =] theorem smoothOddStep_reflectVert (c : ℝ) (z : ℂ) :
    smoothOddStep c (reflectVert z) = -smoothOddStep c z := by
  rw [smoothOddStep_def, smoothOddStep_def, reflectVert_re, neg_neg]; ring

/-- Vanishing on the symmetry axis `Re z = 0`. -/
theorem smoothOddStep_of_re_eq_zero (c : ℝ) {z : ℂ} (hz : z.re = 0) :
    smoothOddStep c z = 0 := by
  rw [smoothOddStep_def, hz, neg_zero, zero_div, sub_self]

/-- On the right half-plane `0 ≤ z.re` (with `c > 0`), `smoothOddStep c z ∈ [0, 1]`. -/
theorem smoothOddStep_mem_Icc_of_re_nonneg {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 ≤ z.re) :
    0 ≤ smoothOddStep c z ∧ smoothOddStep c z ≤ 1 := by
  rw [smoothOddStep_def,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hc.le),
    sub_zero]
  exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- Uniform pointwise bound `|smoothOddStep c z| ≤ 1` for all `c : ℝ` and `z : ℂ`. -/
theorem abs_smoothOddStep_le_one (c : ℝ) (z : ℂ) : |smoothOddStep c z| ≤ 1 := by
  rw [smoothOddStep_def, abs_le]
  have h1 := Real.smoothTransition.nonneg (z.re / c)
  have h2 := Real.smoothTransition.le_one (z.re / c)
  have h3 := Real.smoothTransition.nonneg (-z.re / c)
  have h4 := Real.smoothTransition.le_one (-z.re / c)
  exact ⟨by linarith, by linarith⟩

/-- Plateau identity: for `0 < c`, `smoothOddStep c z = 1` whenever `c ≤ z.re`. -/
theorem smoothOddStep_eq_one_of_le_re {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : c ≤ z.re) :
    smoothOddStep c z = 1 := by
  rw [smoothOddStep_def,
    Real.smoothTransition.one_of_one_le ((one_le_div hc).mpr hz),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le),
    sub_zero]

/-- Exact $L^\infty(D)$ norm: for `0 < c < 1`,
`eLpNorm (smoothOddStep c) ⊤ (volume.restrict diskUnit) = 1`. -/
theorem eLpNorm_top_smoothOddStep_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    eLpNorm (smoothOddStep c) ⊤ (volume.restrict diskUnit) = 1 := by
  have hmeas : AEStronglyMeasurable (smoothOddStep c) (volume.restrict diskUnit) :=
    (contDiff_smoothOddStep c).continuous.aestronglyMeasurable
  rw [eLpNorm_exponent_top hmeas]
  refine le_antisymm ?_ ?_
  · simpa only [ENNReal.ofReal_one] using
      eLpNormEssSup_le_of_ae_bound (μ := volume.restrict diskUnit) (C := (1 : ℝ))
        (ae_of_all _ fun z ↦ by simpa only [Real.norm_eq_abs] using abs_smoothOddStep_le_one c z)
  · let z₀ : ℂ := ⟨(c + 1) / 2, 1⟩
    let ρ : ℝ := (1 - c) / 2
    have hρ : 0 < ρ := by dsimp [ρ]; linarith
    have hball_sub : ball z₀ ρ ⊆ diskUnit := fun z hz ↦ by
      rw [mem_diskUnit_iff]
      have h1 : ‖z - z₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
      have h2 : ‖z₀ - Complex.I‖ = (c + 1) / 2 := by
        rw [show z₀ - Complex.I = (((c + 1) / 2 : ℝ) : ℂ) by apply Complex.ext <;> simp [z₀],
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have htri : ‖z - Complex.I‖ ≤ ‖z - z₀‖ + ‖z₀ - Complex.I‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z - z₀) (z₀ - Complex.I)
      dsimp [ρ] at h1; linarith
    have hball_one : ∀ z ∈ ball z₀ ρ, ‖smoothOddStep c z‖ₑ = 1 := fun z hz ↦ by
      have hre : c ≤ z.re := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z - z₀)
        have h2 : ‖z - z₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hz
        have h3 := (abs_le.mp (h1.trans h2.le)).1
        dsimp [z₀, ρ] at h3; linarith
      rw [smoothOddStep_eq_one_of_le_re hc0 hre, eNorm_one]
    have hpos_meas : (volume.restrict diskUnit) (ball z₀ ρ) ≠ 0 := by
      rw [Measure.restrict_apply' measurableSet_diskUnit, inter_eq_left.mpr hball_sub]
      exact (isOpen_ball.measure_pos volume ⟨z₀, mem_ball_self hρ⟩).ne'
    have hae := eNorm_ae_le_eLpNormEssSup (smoothOddStep c) (volume.restrict diskUnit)
    have hnonempty : (ball z₀ ρ ∩ {z | ‖smoothOddStep c z‖ₑ ≤
        eLpNormEssSup (smoothOddStep c) (volume.restrict diskUnit)}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : ball z₀ ρ ⊆ {z | ¬ ‖smoothOddStep c z‖ₑ ≤
          eLpNormEssSup (smoothOddStep c) (volume.restrict diskUnit)} := fun z hz hle ↦ by
        have : z ∈ (∅ : Set ℂ) := hempty ▸ ⟨hz, hle⟩
        exact this
      exact hpos_meas (measure_mono_null hsub (ae_iff.mp hae))
    obtain ⟨z, hz_ball, hz_le⟩ := hnonempty
    change ‖smoothOddStep c z‖ₑ ≤ _ at hz_le
    rwa [hball_one z hz_ball] at hz_le

/-- Measure defect bound: for `0 < c`, the region in `diskUnitRight` where `smoothOddStep c x < 1`
has planar Lebesgue measure at most `ENNReal.ofReal (2 * c)`. -/
theorem volume_diskUnitRight_smoothOddStep_lt_one_le {c : ℝ} (hc : 0 < c) :
    volume {x ∈ diskUnitRight | smoothOddStep c x < 1} ≤ ENNReal.ofReal (2 * c) := by
  let R : Set ℂ := Complex.equivRealProd ⁻¹' (Ioo 0 c ×ˢ Ioo 0 2)
  have hsub : {x ∈ diskUnitRight | smoothOddStep c x < 1} ⊆ R := fun x ⟨hxR, hlt⟩ ↦ by
    obtain ⟨hxD, hxre⟩ := mem_diskUnitRight_iff.mp hxR
    have hx_lt_c : x.re < c := by
      by_contra hge
      rw [smoothOddStep_eq_one_of_le_re hc (not_lt.mp hge)] at hlt
      exact lt_irrefl 1 hlt
    have hxim : x.im ∈ Ioo 0 2 := by
      have h1 : |x.im - 1| ≤ ‖x - Complex.I‖ := by
        simpa only [Complex.sub_im, Complex.I_im] using Complex.abs_im_le_norm (x - Complex.I)
      have h2 : |x.im - 1| < 1 := lt_of_le_of_lt h1 (mem_diskUnit_iff.mp hxD)
      exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩
    exact ⟨⟨hxre, hx_lt_c⟩, hxim⟩
  have hvol_R : volume R = ENNReal.ofReal (2 * c) := by
    have hmp := Complex.volume_preserving_equiv_real_prod
    have hmeas : MeasurableSet (Ioo (0 : ℝ) c ×ˢ Ioo (0 : ℝ) 2) :=
      measurableSet_Ioo.prod measurableSet_Ioo
    rw [show volume R = volume (Ioo (0 : ℝ) c ×ˢ Ioo (0 : ℝ) 2) from
      hmp.measure_preimage hmeas.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      sub_zero, sub_zero, ← ENNReal.ofReal_mul hc.le, mul_comm]
  exact (measure_mono hsub).trans_eq hvol_R

/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Positive and symmetry witness for `smoothOddStep`: at `c = 1/2`, the plateau value `1` is
attained at `3/4 + i ∈ diskUnitRight`, the symmetry axis value is `0` at `i`, and the odd
reflection takes `-1` at `-3/4 + i ∈ diskUnitLeft`. -/
theorem smoothOddStep_half_witness :
    smoothOddStep (1 / 2) ⟨3 / 4, 1⟩ = 1 ∧
      smoothOddStep (1 / 2) ⟨0, 1⟩ = 0 ∧
      smoothOddStep (1 / 2) ⟨-(3 / 4), 1⟩ = -1 := by
  have h1 : smoothOddStep (1 / 2) ⟨3 / 4, 1⟩ = 1 :=
    smoothOddStep_eq_one_of_le_re (by norm_num) (by norm_num)
  have h0 : smoothOddStep (1 / 2) ⟨0, 1⟩ = 0 :=
    smoothOddStep_of_re_eq_zero (1 / 2) rfl
  have hneg : smoothOddStep (1 / 2) ⟨-(3 / 4), 1⟩ = -1 := by
    rw [show (⟨-(3 / 4), 1⟩ : ℂ) = reflectVert ⟨3 / 4, 1⟩ by
          apply Complex.ext <;> simp [reflectVert_re, reflectVert_im],
      smoothOddStep_reflectVert, h1]
  exact ⟨h1, h0, hneg⟩

end PlanarEuler
end
end
