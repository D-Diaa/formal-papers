module

public import PaperLib.Analysis.PDE.OverdeterminedBallDefect

import PaperLib.Analysis.PDE.SerrinSoap.HopfCoreChain
import PaperLib.Analysis.PDE.SerrinSoap.MovingPlaneCap
import PaperLib.Analysis.PDE.SerrinSoap.SerrinCollar
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Quantitative Logarithmic Stability Assembly for Serrin's Overdetermined Problem

This module proves `TauCeti.PDE.aftalion_busca_reichel_serrin_stability_aux`, assembling the
uniform `C^{1,α}` collar bounds (`SerrinCollar`), moving-planes critical touching dichotomy
(`MovingPlaneCap`), first- and second-order Hopf barriers and folded collar-core Harnack
propagation (`HopfCoreChain`), and barycenter annular ball-defect bound (`MovingPlaneDefect`) into a
complete standard-axiom proof of Aftalion–Busca–Reichel (1999), Theorem 1.

## Main declarations

* `TauCeti.PDE.aftalion_busca_reichel_serrin_stability_aux`
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal Pointwise RealInnerProductSpace

namespace TauCeti.PDE

private lemma corner_mixed_hessian_le_lip {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    {p e : EuclideanSpace ℝ (Fin d)}
    (hp_fr : p ∈ frontier Ω)
    (he : ‖e‖ = 1)
    (hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z)
    (hν_cd : ContDiffOn ℝ 1 ν (frontier Ω))
    (hu_cd : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x)
    (hu_zero : ∀ z ∈ frontier Ω, u z = 0)
    (hνp_orth : ⟪ν p, e⟫_ℝ = 0)
    (hbdd_lip : BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier Ω)
      (fun z ↦ ⟪gradient u z, ν z⟫_ℝ - c))) :
    |fderiv ℝ (fderiv ℝ u) p e (ν p)| ≤
      PaperLib.Metric.lipSeminormOn (frontier Ω) (fun z ↦ ⟪gradient u z, ν z⟫_ℝ - c) := by
  let g_N : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ⟪gradient u z, ν z⟫_ℝ - c
  set L_lip : ℝ := PaperLib.Metric.lipSeminormOn (frontier Ω) g_N
  have hL_nn : 0 ≤ L_lip := PaperLib.Metric.lipSeminormOn_nonneg (frontier Ω) g_N
  have hlip_pair : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |g_N x - g_N y| ≤ L_lip * dist x y :=
    (PaperLib.Metric.lipSeminormOn_le_iff_real hL_nn hbdd_lip
      (fun _ _ _ _ hd ↦ congrArg g_N (dist_eq_zero.mp hd))).mp le_rfl
  have hν_unit : ∀ z ∈ frontier Ω, ‖ν z‖ = 1 := fun z hz ↦ by
    have hin := (hasOutwardUnitNormalAt_iff.mp (hν z hz)).1
    have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at hn
  obtain ⟨hin_p, _, _, _⟩ := hasOutwardUnitNormalAt_iff.mp (hν p hp_fr)
  obtain ⟨_, _, _, htan_p⟩ := hasInwardUnitNormalAt_iff.mp hin_p
  have he_orth_neg : ⟪e, -ν p⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_comm, hνp_orth, neg_zero]
  obtain ⟨γ, hγ0, hγd, hγev⟩ := htan_p e he_orth_neg
  have hν_diff_w : DifferentiableWithinAt ℝ ν (frontier Ω) p :=
    (hν_cd.contDiffWithinAt hp_fr).differentiableWithinAt one_ne_zero
  let L_ν : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fderivWithin ℝ ν (frontier Ω) p
  have hL_ν : HasFDerivWithinAt ν L_ν (frontier Ω) p := hν_diff_w.hasFDerivWithinAt
  have hd_νγ : HasDerivAt (fun s : ℝ ↦ ν (γ s)) (L_ν e) 0 :=
    HasFDerivWithinAt.comp_hasDerivAt (x := 0) (hγ0.symm ▸ hL_ν) hγd hγev
  have hd_norm_sq : HasDerivAt (fun s : ℝ ↦ ⟪ν (γ s), ν (γ s)⟫_ℝ) (2 * ⟪L_ν e, ν p⟫_ℝ) 0 := by
    have h1 := hd_νγ.inner ℝ hd_νγ
    refine h1.congr_deriv ?_
    rw [hγ0, real_inner_comm (ν p) (L_ν e), two_mul]
  have hev_one : (fun s : ℝ ↦ ⟪ν (γ s), ν (γ s)⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hγev] with s hs
    rw [real_inner_self_eq_norm_sq, hν_unit (γ s) hs, one_pow]
  have hd_zero :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev_one).unique hd_norm_sq
  have hLν_orth : ⟪L_ν e, ν p⟫_ℝ = 0 := by linarith only [hd_zero]
  have hd_inner_νp : HasDerivAt (fun s : ℝ ↦ ⟪ν (γ s), ν p⟫_ℝ) 0 0 := by
    have h1 := hd_νγ.inner ℝ (hasDerivAt_const (0 : ℝ) (ν p))
    refine h1.congr_deriv ?_
    rw [inner_zero_right, zero_add, hLν_orth]
  have hd_fdu : DifferentiableAt ℝ (fderiv ℝ u) p :=
    ((hu_cd p (frontier_subset_closure hp_fr)).fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero
  let ev_νp : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (ν p)
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (γ s) (ν p))
      (fderiv ℝ (fderiv ℝ u) p e (ν p)) 0 := by
    have h1 := ev_νp.hasFDerivAt.comp_hasDerivAt 0
      ((hγ0.symm ▸ hd_fdu.hasFDerivAt).comp_hasDerivAt 0 hγd)
    refine h1.congr_deriv ?_
    dsimp only [ev_νp]
    rw [hγ0]
    rfl
  obtain ⟨U_u, hUu_nhds, hUu_cd⟩ :=
    (hu_cd p (frontier_subset_closure hp_fr)).contDiffOn (m := 2) le_rfl (by simp)
  have hev_u_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ u (γ s) := by
    have hγ_cont : Tendsto γ (𝓝 0) (𝓝 p) := hγ0 ▸ hγd.continuousAt.tendsto
    obtain ⟨δ_u, hδ_u, hball_Uu⟩ := Metric.mem_nhds_iff.mp hUu_nhds
    filter_upwards [hγ_cont.eventually (isOpen_ball.mem_nhds (mem_ball_self hδ_u))] with s hs
    exact ((hUu_cd.mono hball_Uu) (γ s) hs).contDiffAt (isOpen_ball.mem_nhds hs)
      |>.differentiableAt two_ne_zero
  have hev_id : ∀ᶠ s in 𝓝 (0 : ℝ),
      fderiv ℝ u (γ s) (ν p) - fderiv ℝ u p (ν p) =
        (g_N (γ s) - g_N p) * ⟪ν (γ s), ν p⟫_ℝ +
          ⟪gradient u p, ν p⟫_ℝ * (⟪ν (γ s), ν p⟫_ℝ - 1) := by
    filter_upwards [hγev, hev_u_diff] with s hs_fr hs_diff
    have hp_diff : DifferentiableAt ℝ u p :=
      (hu_cd p (frontier_subset_closure hp_fr)).differentiableAt two_ne_zero
    have hcol_s := gradient_eq_inner_smul_of_eq_zero_frontier hs_diff hu_zero (hν (γ s) hs_fr)
    have hcol_p := gradient_eq_inner_smul_of_eq_zero_frontier hp_diff hu_zero (hν p hp_fr)
    have hf1 : fderiv ℝ u (γ s) (ν p) = ⟪gradient u (γ s), ν p⟫_ℝ := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (ν p))
        (hasGradientAt_iff_hasFDerivAt.mp hs_diff.hasGradientAt).fderiv
    have hf2 : fderiv ℝ u p (ν p) = ⟪gradient u p, ν p⟫_ℝ := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (ν p))
        (hasGradientAt_iff_hasFDerivAt.mp hp_diff.hasGradientAt).fderiv
    rw [hf1, hf2, hcol_s, real_inner_smul_left]
    dsimp only [g_N]
    ring
  have hsl_lhs : Tendsto (fun s : ℝ ↦ s⁻¹ * (fderiv ℝ u (γ s) (ν p) - fderiv ℝ u p (ν p)))
      (𝓝[>] 0) (𝓝 (fderiv ℝ (fderiv ℝ u) p e (ν p))) := by
    simpa only [zero_add, sub_zero, hγ0, smul_eq_mul] using hd_lhs.tendsto_slope_zero_right
  have hsl_rot : Tendsto (fun s : ℝ ↦ ⟪gradient u p, ν p⟫_ℝ * (s⁻¹ * (⟪ν (γ s), ν p⟫_ℝ - 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s⁻¹ * (⟪ν (γ s), ν p⟫_ℝ - 1)) (𝓝[>] 0) (𝓝 0) := by
      have hp1 : ⟪ν (γ 0), ν p⟫_ℝ = 1 := by
        rw [hγ0, real_inner_self_eq_norm_sq, hν_unit p hp_fr, one_pow]
      simpa only [zero_add, sub_zero, hp1, smul_eq_mul] using hd_inner_νp.tendsto_slope_zero_right
    simpa only [mul_zero] using tendsto_const_nhds.mul h1
  have hsl_norm : Tendsto (fun s : ℝ ↦ L_lip * (s⁻¹ * dist (γ s) p)) (𝓝[>] 0) (𝓝 L_lip) := by
    have h1 : Tendsto (fun s : ℝ ↦ ‖s⁻¹ • (γ s - p)‖) (𝓝[>] 0) (𝓝 ‖e‖) := by
      have hp0 : γ 0 = p := hγ0
      simpa only [zero_add, sub_zero, hp0] using hγd.tendsto_slope_zero_right.norm
    rw [he] at h1
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ‖s⁻¹ • (γ s - p)‖ = s⁻¹ * dist (γ s) p := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), dist_eq_norm]
    simpa only [mul_one] using tendsto_const_nhds.mul (h1.congr' h2)
  have habs_tend : Tendsto
      (fun s : ℝ ↦ |s⁻¹ * (fderiv ℝ u (γ s) (ν p) - fderiv ℝ u p (ν p))|)
      (𝓝[>] 0) (𝓝 |fderiv ℝ (fderiv ℝ u) p e (ν p)|) := hsl_lhs.abs
  have hub_tend : Tendsto
      (fun s : ℝ ↦ L_lip * (s⁻¹ * dist (γ s) p) +
        |⟪gradient u p, ν p⟫_ℝ * (s⁻¹ * (⟪ν (γ s), ν p⟫_ℝ - 1))|)
      (𝓝[>] 0) (𝓝 L_lip) := by
    simpa only [abs_zero, add_zero] using hsl_norm.add hsl_rot.abs
  refine le_of_tendsto_of_tendsto habs_tend hub_tend ?_
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hγev hev_id), self_mem_nhdsWithin] with
    s ⟨hs_fr, hs_id⟩ (hs_pos : 0 < s)
  rw [hs_id, mul_add]
  have hcs : |⟪ν (γ s), ν p⟫_ℝ| ≤ 1 := by
    have h1 := abs_real_inner_le_norm (ν (γ s)) (ν p)
    rwa [hν_unit (γ s) hs_fr, hν_unit p hp_fr, mul_one] at h1
  have hterm1 : |s⁻¹ * ((g_N (γ s) - g_N p) * ⟪ν (γ s), ν p⟫_ℝ)| ≤
      L_lip * (s⁻¹ * dist (γ s) p) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
    have hmul1 : |g_N (γ s) - g_N p| * |⟪ν (γ s), ν p⟫_ℝ| ≤ (L_lip * dist (γ s) p) * 1 :=
      mul_le_mul (hlip_pair (γ s) hs_fr p hp_fr) hcs (abs_nonneg _)
        (mul_nonneg hL_nn dist_nonneg)
    have hmul2 := mul_le_mul_of_nonneg_left hmul1 (inv_nonneg.mpr hs_pos.le)
    have hid : s⁻¹ * (L_lip * dist (γ s) p * 1) = L_lip * (s⁻¹ * dist (γ s) p) := by ring
    linarith only [hmul2, hid]
  have hterm2 : |s⁻¹ * (⟪gradient u p, ν p⟫_ℝ * (⟪ν (γ s), ν p⟫_ℝ - 1))| =
      |⟪gradient u p, ν p⟫_ℝ * (s⁻¹ * (⟪ν (γ s), ν p⟫_ℝ - 1))| := by
    congr 1
    ring
  have htri := abs_add_le (s⁻¹ * ((g_N (γ s) - g_N p) * ⟪ν (γ s), ν p⟫_ℝ))
    (s⁻¹ * (⟪gradient u p, ν p⟫_ℝ * (⟪ν (γ s), ν p⟫_ℝ - 1)))
  linarith only [htri, hterm1, hterm2]

private lemma corner_oblique_reflection_limit {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {p e : EuclideanSpace ℝ (Fin d)}
    (he : ‖e‖ = 1)
    (hν : HasOutwardUnitNormalAt Ω (ν p) p)
    (hu_cd : ContDiffAt ℝ 2 u p)
    (hu_zero : ∀ z ∈ frontier Ω, u z = 0)
    (hνp_orth : ⟪ν p, e⟫_ℝ = 0) :
    Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * (u (p - t • ν p + t • e) - u (p - t • ν p - t • e)))
      (𝓝[>] 0) (𝓝 (-2 * fderiv ℝ (fderiv ℝ u) p e (ν p))) := by
  have hν_u : ‖ν p‖ = 1 := by
    have hin := (hasOutwardUnitNormalAt_iff.mp hν).1
    have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
    rwa [norm_neg] at hn
  have hp_diff : DifferentiableAt ℝ u p := hu_cd.differentiableAt two_ne_zero
  have hfdu_p_e : fderiv ℝ u p e = 0 := by
    have hcol := gradient_eq_inner_smul_of_eq_zero_frontier hp_diff hu_zero hν
    have hf1 : fderiv ℝ u p e = ⟪gradient u p, e⟫_ℝ := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L e)
        (hasGradientAt_iff_hasFDerivAt.mp hp_diff.hasGradientAt).fderiv
    rw [hf1, hcol, real_inner_smul_left, hνp_orth, mul_zero]
  have hsymm : fderiv ℝ (fderiv ℝ u) p (ν p) e = fderiv ℝ (fderiv ℝ u) p e (ν p) :=
    (hu_cd.isSymmSndFDerivAt (by simp)).eq (ν p) e
  let H : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ u) p
  have hH_fd : HasFDerivAt (fderiv ℝ u) H p :=
    (hu_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero |>.hasFDerivAt
  obtain ⟨U_u, hUu_nhds, hUu_cd⟩ := hu_cd.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨δ_u, hδ_u, hball_Uu⟩ := Metric.mem_nhds_iff.mp hUu_nhds
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  have hH_littleO : ∀ᶠ y in 𝓝 p,
      ‖fderiv ℝ u y - fderiv ℝ u p - H (y - p)‖ ≤ (ε / 8) * ‖y - p‖ :=
    hH_fd.isLittleO.bound hε8
  obtain ⟨δ_H, hδ_H, hball_H⟩ := Metric.mem_nhds_iff.mp hH_littleO
  set δ_t : ℝ := min (δ_u / 4) (δ_H / 4)
  have hδ_t_pos : 0 < δ_t := lt_min (by positivity) (by positivity)
  refine ⟨δ_t, hδ_t_pos, fun t ht_pos ht_dist ↦ ?_⟩
  change 0 < t at ht_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
  have ht_u : 2 * t < δ_u := by
    have h1 : δ_t ≤ δ_u / 4 := min_le_left _ _
    linarith only [ht_dist, h1, hδ_u]
  have ht_H : 2 * t < δ_H := by
    have h1 : δ_t ≤ δ_H / 4 := min_le_right _ _
    linarith only [ht_dist, h1, hδ_H]
  have hseg_ball : ∀ s ∈ Icc (-t) t, p - t • ν p + s • e ∈ ball p δ_u := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm]
    have hd : (p - t • ν p + s • e) - p = (-t) • ν p + s • e := by
      rw [neg_smul]
      abel
    have htri := norm_add_le ((-t) • ν p) (s • e)
    rw [← hd, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
      Real.norm_eq_abs, hν_u, he, mul_one, mul_one] at htri
    have hs_abs : |s| ≤ t := abs_le.mpr hs
    linarith only [htri, hs_abs, ht_u]
  have hdiff_seg : ∀ s ∈ Icc (-t) t, DifferentiableAt ℝ u (p - t • ν p + s • e) := fun s hs ↦ by
    have hmem : p - t • ν p + s • e ∈ ball p δ_u := hseg_ball s hs
    exact ((hUu_cd.mono hball_Uu) _ hmem).contDiffAt (isOpen_ball.mem_nhds hmem)
      |>.differentiableAt two_ne_zero
  let g_sym : ℝ → ℝ := fun s ↦ u (p - t • ν p + s • e) - u (p - t • ν p - s • e)
  have hg_hd : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt g_sym
        (fderiv ℝ u (p - t • ν p + s • e) e + fderiv ℝ u (p - t • ν p - s • e) e) s := by
    intro s hs
    have hs_p : s ∈ Icc (-t) t := ⟨by linarith only [hs.1, ht_pos], hs.2⟩
    have hs_m : -s ∈ Icc (-t) t := ⟨by linarith only [hs.2], by linarith only [hs.1, ht_pos]⟩
    have hd1 : HasDerivAt (fun r : ℝ ↦ p - t • ν p + r • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add (p - t • ν p)
    have hd2 : HasDerivAt (fun r : ℝ ↦ p - t • ν p - r • e) (-e) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r • e) e s := by
        simpa using (hasDerivAt_id s).smul_const e
      simpa [sub_eq_add_neg] using h1.neg.const_add (p - t • ν p)
    have hu1 := (hdiff_seg s hs_p).hasFDerivAt.comp_hasDerivAt s hd1
    have hu2_pt : DifferentiableAt ℝ u (p - t • ν p - s • e) := by
      have heq : p - t • ν p - s • e = p - t • ν p + (-s) • e := by
        rw [neg_smul, sub_eq_add_neg]
      rw [heq]
      exact hdiff_seg (-s) hs_m
    have hu2 := hu2_pt.hasFDerivAt.comp_hasDerivAt s hd2
    refine (hu1.sub hu2).congr_deriv ?_
    rw [map_neg, sub_neg_eq_add]
  obtain ⟨s_t, hs_t_mem, hs_t_eq⟩ := exists_hasDerivAt_eq_slope g_sym
    (fun s ↦ fderiv ℝ u (p - t • ν p + s • e) e + fderiv ℝ u (p - t • ν p - s • e) e)
    ht_pos (fun s hs ↦ (hg_hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hg_hd s ⟨hs.1.le, hs.2.le⟩)
  have hg0 : g_sym 0 = 0 := by
    dsimp only [g_sym]
    rw [zero_smul, add_zero, sub_zero, sub_self]
  rw [hg0, sub_zero, sub_zero] at hs_t_eq
  set y₁ : EuclideanSpace ℝ (Fin d) := p - t • ν p + s_t • e
  set y₂ : EuclideanSpace ℝ (Fin d) := p - t • ν p - s_t • e
  have hy₁_diff : y₁ - p = (-t) • ν p + s_t • e := by
    dsimp only [y₁]
    rw [neg_smul]
    abel
  have hy₂_diff : y₂ - p = (-t) • ν p - s_t • e := by
    dsimp only [y₂]
    rw [neg_smul]
    abel
  have hy₁_norm : ‖y₁ - p‖ ≤ 2 * t := by
    have htri := norm_add_le ((-t) • ν p) (s_t • e)
    rw [← hy₁_diff, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
      Real.norm_of_nonneg hs_t_mem.1.le, hν_u, he, mul_one, mul_one] at htri
    linarith only [htri, hs_t_mem.2]
  have hy₂_norm : ‖y₂ - p‖ ≤ 2 * t := by
    have htri := norm_sub_le ((-t) • ν p) (s_t • e)
    rw [← hy₂_diff, norm_smul, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos,
      Real.norm_of_nonneg hs_t_mem.1.le, hν_u, he, mul_one, mul_one] at htri
    linarith only [htri, hs_t_mem.2]
  have hb₁ := hball_H (mem_ball_iff_norm.mpr (hy₁_norm.trans_lt ht_H))
  have hb₂ := hball_H (mem_ball_iff_norm.mpr (hy₂_norm.trans_lt ht_H))
  have hev₁ : |fderiv ℝ u y₁ e - H (y₁ - p) e| ≤ (ε / 4) * t := by
    calc |fderiv ℝ u y₁ e - H (y₁ - p) e|
        = ‖(fderiv ℝ u y₁ - fderiv ℝ u p - H (y₁ - p)) e‖ := by
          rw [Real.norm_eq_abs, sub_apply, sub_apply, hfdu_p_e, sub_zero]
      _ ≤ ‖fderiv ℝ u y₁ - fderiv ℝ u p - H (y₁ - p)‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((ε / 8) * ‖y₁ - p‖) * 1 :=
          mul_le_mul hb₁ he.le (norm_nonneg _) (by positivity)
      _ ≤ (ε / 4) * t := by
          have hm := mul_le_mul_of_nonneg_left hy₁_norm hε8.le
          linarith only [hm]
  have hev₂ : |fderiv ℝ u y₂ e - H (y₂ - p) e| ≤ (ε / 4) * t := by
    calc |fderiv ℝ u y₂ e - H (y₂ - p) e|
        = ‖(fderiv ℝ u y₂ - fderiv ℝ u p - H (y₂ - p)) e‖ := by
          rw [Real.norm_eq_abs, sub_apply, sub_apply, hfdu_p_e, sub_zero]
      _ ≤ ‖fderiv ℝ u y₂ - fderiv ℝ u p - H (y₂ - p)‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((ε / 8) * ‖y₂ - p‖) * 1 :=
          mul_le_mul hb₂ he.le (norm_nonneg _) (by positivity)
      _ ≤ (ε / 4) * t := by
          have hm := mul_le_mul_of_nonneg_left hy₂_norm hε8.le
          linarith only [hm]
  have hH_sum : H (y₁ - p) e + H (y₂ - p) e = (-2 * t) * fderiv ℝ (fderiv ℝ u) p e (ν p) := by
    rw [hy₁_diff, hy₂_diff, map_add, map_sub, map_smul, map_smul, add_apply, sub_apply,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    dsimp only [H]
    rw [hsymm]
    ring
  have hquot_id : (t ^ 2)⁻¹ * g_sym t - (-2 * fderiv ℝ (fderiv ℝ u) p e (ν p)) =
      t⁻¹ * ((fderiv ℝ u y₁ e - H (y₁ - p) e) + (fderiv ℝ u y₂ e - H (y₂ - p) e)) := by
    have hg_div : g_sym t / t = fderiv ℝ u y₁ e + fderiv ℝ u y₂ e := hs_t_eq.symm
    have h1 : (t ^ 2)⁻¹ * g_sym t = t⁻¹ * (g_sym t / t) := by
      field_simp [ht_pos.ne']
    rw [h1, hg_div]
    have h2 : (-2 : ℝ) * fderiv ℝ (fderiv ℝ u) p e (ν p) =
        t⁻¹ * ((-2 * t) * fderiv ℝ (fderiv ℝ u) p e (ν p)) := by
      field_simp [ht_pos.ne']
    rw [h2, ← hH_sum]
    ring
  rw [Real.dist_eq]
  change |(t ^ 2)⁻¹ * g_sym t - (-2 * fderiv ℝ (fderiv ℝ u) p e (ν p))| < ε
  rw [hquot_id, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
  have htri := abs_add_le (fderiv ℝ u y₁ e - H (y₁ - p) e) (fderiv ℝ u y₂ e - H (y₂ - p) e)
  have hsum_le : |(fderiv ℝ u y₁ e - H (y₁ - p) e) + (fderiv ℝ u y₂ e - H (y₂ - p) e)| ≤
      (ε / 2) * t := by linarith only [htri, hev₁, hev₂]
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr ht_pos.le)
  have hid_half : t⁻¹ * ((ε / 2) * t) = ε / 2 := by field_simp [ht_pos.ne']
  rw [hid_half] at hmul_le
  linarith only [hmul_le, hε]

/-- **Constructive Aftalion–Busca–Reichel Logarithmic Serrin Stability** (ABR 1999, Theorem 1). -/
theorem aftalion_busca_reichel_serrin_stability_aux {d : ℕ} (hd : 2 ≤ d)
    {α r₀ M_bdry D_max U_max L_f d₀ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hr₀ : 0 < r₀) (hM_bdry : 0 < M_bdry)
    (hD : 0 < D_max) (hU : 0 < U_max) (hLf : 0 ≤ L_f) (hd₀ : 0 < d₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin d)))
        (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ),
        IsPreconnected Ω →
        Ω.Nonempty →
        Bornology.IsBounded Ω →
        HasCkHolderBoundary 2 α r₀ M_bdry Ω →
        Metric.diam Ω ≤ D_max →
        (∀ x ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν x) x) →
        ContDiffOn ℝ 1 ν (frontier Ω) →
        LocallyLipschitz f →
        0 ≤ f 0 →
        LipschitzOnWith ⟨L_f, hLf⟩ f (Icc 0 U_max) →
        (∀ t ∈ Icc 0 U_max, |f t| ≤ L_f) →
        (∀ x ∈ closure Ω, ContDiffAt ℝ 2 u x) →
        (∀ x ∈ Ω, -(Δ u x) = f (u x)) →
        (∀ x ∈ Ω, 0 < u x) →
        (∀ x ∈ Ω, u x ≤ U_max) →
        (∀ x ∈ frontier Ω, u x = 0) →
        (∀ x ∈ frontier Ω, d₀ ≤ |@inner ℝ _ _ (gradient u x) (ν x)|) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier Ω)
          (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c)) →
        PaperLib.Metric.uniformNormOn (frontier Ω)
            (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c) +
          PaperLib.Metric.lipSeminormOn (frontier Ω)
            (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c) < ε →
        Metric.ballDefect Ω ≤ C *
          |Real.log (PaperLib.Metric.uniformNormOn (frontier Ω)
              (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c) +
            PaperLib.Metric.lipSeminormOn (frontier Ω)
              (fun x ↦ @inner ℝ _ _ (gradient u x) (ν x) - c))| ^ (-(1 : ℝ) / (d : ℝ)) := by
  cases d with
  | zero => omega
  | succ m =>
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hm1_ge1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos m)
    have hsqrt_d : 0 < √((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
    have hsqrt_L : 0 < √(L_f + 1) := Real.sqrt_pos.mpr (by linarith only [hLf])
    set r_ball : ℝ := min (r₀ / 3) (1 / (2 * (M_bdry + 1)))
    have hr_ball : 0 < r_ball := lt_min (by positivity) (by positivity)
    obtain ⟨L_bdry, r_col, c_int, hL_bdry, hr_col, h2r_col_lt, hc_int, hcollar⟩ :=
      exists_serrin_collar_bounds hd hα₀ hα₁ hr₀ hM_bdry hD hLf hd₀
    obtain ⟨c_hopf1, hc_hopf1, hhopf1⟩ := exists_hopf_ball_lower_bound (m + 1) hLf hr_ball
    obtain ⟨c_hopf2, hc_hopf2, hhopf2⟩ := exists_serrin_half_annulus_lower_bound (m + 1) hLf hr_ball
    obtain ⟨C_H, hCH_gt1, hprop⟩ := exists_folded_collar_core_propagation (m + 1)
    have hCH_pos : 0 < C_H := zero_lt_one.trans hCH_gt1
    have hlog_CH : 0 < Real.log C_H := Real.log_pos hCH_gt1
    set C_seed : ℝ := max (2 * D_max / c_hopf1) (max (2 / c_hopf2) (4 / c_hopf2)) + 1
    have hC_seed : 0 < C_seed := by positivity
    set m_c0 : ℝ := min (d₀ / 2) (c_int / r_col)
    have hm_c0 : 0 < m_c0 := lt_min (half_pos hd₀) (div_pos hc_int hr_col)
    set κ_step : ℝ := min (1 / 2) (m_c0 / (2 * L_bdry))
    have hκ_step : 0 < κ_step := lt_min (by norm_num) (by positivity)
    have hκ_le_half : κ_step ≤ 1 / 2 := min_le_left _ _
    set A_step : ℝ := κ_step / (36 * √((m + 1 : ℕ) : ℝ))
    have hA_step : 0 < A_step := by positivity
    set δ_cap : ℝ :=
      min (min (r_col / 2) (r_ball / 8))
        (min (9 / (8 * √(L_f + 1) * κ_step)) (D_max / A_step))
    have hδ_cap : 0 < δ_cap :=
      lt_min (lt_min (half_pos hr_col) (by positivity))
        (lt_min (by positivity) (div_pos hD hA_step))
    set K_exp : ℝ := 2 * (4 * D_max / A_step) ^ (m + 1)
    have hK_exp : 0 < K_exp := by positivity
    set c_opt : ℝ := (2 * K_exp * Real.log C_H) ^ (1 / ((m + 1 : ℕ) : ℝ))
    have hc_opt : 0 < c_opt := Real.rpow_pos_of_pos (by positivity) _
    set L_min : ℝ := max 1 ((c_opt / δ_cap) ^ (m + 1))
    have hL_min_ge1 : 1 ≤ L_min := le_max_left _ _
    set ε_1 : ℝ := Real.exp (-L_min)
    have hε_1_pos : 0 < ε_1 := Real.exp_pos _
    have hε_1_lt1 : ε_1 < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hL_min_ge1])
    set ε_2 : ℝ := (m_c0 * c_opt / (8 * C_seed)) ^ 4
    have hε_2_pos : 0 < ε_2 := by positivity
    set ε : ℝ := min (ε_1 / 2) (min ε_2 (1 / 2))
    have hε_pos : 0 < ε := lt_min (half_pos hε_1_pos) (lt_min hε_2_pos (by norm_num))
    have hε_lt1 : ε < 1 :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
    set C_out : ℝ := 6 * c_opt
    have hC_out : 0 < C_out := by positivity
    refine ⟨ε, hε_pos, hε_lt1, C_out, hC_out, ?_⟩
    intro Ω ν f u c hΩ_conn hΩ_ne hΩ_bdd hΩ_ck hΩ_diam hν hν_cd _hf_loc hf0 hf_lip hf_bdd
      hu_cd hu_pde hu_pos hu_hi hu_zero hu_slope_abs hbdd_lip hη_lt
    have hΩ_open : IsOpen Ω := hΩ_ck.isOpen
    have hu_cont : ContinuousOn u (closure Ω) :=
      fun x hx ↦ (hu_cd x hx).continuousAt.continuousWithinAt
    let g_N : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ ⟪gradient u x, ν x⟫_ℝ - c
    set η : ℝ := PaperLib.Metric.uniformNormOn (frontier Ω) g_N +
      PaperLib.Metric.lipSeminormOn (frontier Ω) g_N
    have hη_nn : 0 ≤ η :=
      add_nonneg (PaperLib.Metric.uniformNormOn_nonneg _ _)
        (PaperLib.Metric.lipSeminormOn_nonneg _ _)
    have hlip_le_η : PaperLib.Metric.lipSeminormOn (frontier Ω) g_N ≤ η := by
      have hun_nn := PaperLib.Metric.uniformNormOn_nonneg (frontier Ω) g_N
      dsimp only [η]
      linarith only [hun_nn]
    have hlip_pair : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |g_N x - g_N y| ≤ η * dist x y := by
      have hp := (PaperLib.Metric.lipSeminormOn_le_iff_real
        (PaperLib.Metric.lipSeminormOn_nonneg _ _) hbdd_lip
        (fun _ _ _ _ hd ↦ congrArg g_N (dist_eq_zero.mp hd))).mp le_rfl
      exact fun x hx y hy ↦ (hp x hx y hy).trans
        (mul_le_mul_of_nonneg_right hlip_le_η dist_nonneg)
    have hu_Icc : ∀ x ∈ Ω, u x ∈ Icc 0 U_max :=
      fun x hx ↦ ⟨(hu_pos x hx).le, hu_hi x hx⟩
    have hu_lap_abs : ∀ x ∈ Ω, |Δ u x| ≤ L_f := fun x hx ↦ by
      have hp := hu_pde x hx
      have heq : Δ u x = -f (u x) := by linarith only [hp]
      rw [heq, abs_neg]
      exact hf_bdd (u x) (hu_Icc x hx)
    have hu_lap_super : ∀ x ∈ Ω, Δ u x ≤ L_f * u x := fun x hx ↦ by
      have hp := hu_pde x hx
      have heq : Δ u x = -f (u x) := by linarith only [hp]
      have hlip0 := hf_lip.dist_le_mul (u x) (hu_Icc x hx) 0 ⟨le_rfl, hU.le⟩
      change |f (u x) - f 0| ≤ L_f * |u x - 0| at hlip0
      rw [sub_zero, abs_of_pos (hu_pos x hx)] at hlip0
      have hlo := (abs_le.mp hlip0).1
      linarith only [heq, hlo, hf0]
    have hu_lip_lap : ∀ x ∈ Ω, ∀ y ∈ Ω, |Δ u y - Δ u x| ≤ L_f * |u y - u x| :=
      fun x hx y hy ↦ by
        have hpx := hu_pde x hx
        have hpy := hu_pde y hy
        have hdiff : Δ u y - Δ u x = f (u x) - f (u y) := by linarith only [hpx, hpy]
        rw [hdiff]
        have hl := hf_lip.dist_le_mul (u x) (hu_Icc x hx) (u y) (hu_Icc y hy)
        change |f (u x) - f (u y)| ≤ L_f * |u x - u y| at hl
        rwa [abs_sub_comm (u x) (u y)] at hl
    obtain ⟨hu_lip_inf, _, hu_pos_core⟩ :=
      hcollar Ω ν u hΩ_ne hΩ_bdd hΩ_ck hΩ_diam hν hu_cd hu_lap_abs hu_lap_super hu_pos hu_zero
        hu_slope_abs
    obtain ⟨_, hbdry_trap⟩ := ckHolderBoundary_quadratic_trap_and_balls hΩ_ck
    have hballs_in : ∀ z ∈ frontier Ω, ball (z - r_ball • ν z) r_ball ⊆ Ω := fun z hz ↦ by
      obtain ⟨ν_in, _, _, huniq, _, _, _, hb⟩ := hbdry_trap z hz
      have hν_eq : ν z = -ν_in := huniq (ν z) (hν z hz)
      rw [hν_eq, smul_neg, sub_neg_eq_add]
      exact (hb r_ball ⟨hr_ball, le_rfl⟩).1
    have hu_slope_pos : ∀ z ∈ frontier Ω, 0 < -⟪gradient u z, ν z⟫_ℝ := fun z hz ↦ by
      have hg := neg_inner_ge_of_abs_ge_of_pos
        ((hu_cd z (frontier_subset_closure hz)).differentiableAt two_ne_zero)
        hu_pos (hu_zero z hz) (hν z hz) (hu_slope_abs z hz)
      linarith only [hg, hd₀]
    obtain ⟨_, hcollar_conn⟩ :=
      isPreconnected_collar_of_hasCkHolderBoundary hΩ_conn hΩ_ne hΩ_bdd hΩ_ck
    obtain ⟨_, hdir_min⟩ :=
      exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hr_ball hν hballs_in
    have hseed_dir : ∀ {e : EuclideanSpace ℝ (Fin (m + 1))}, ‖e‖ = 1 →
        ∃ y_0 ∈ Ω, 3 * r_ball / 8 ≤ infDist y_0 (frontier Ω) ∧
          ⟪y_0, e⟫_ℝ ≤ critLevel Ω e - 5 * r_ball / 8 ∧
          u (reflectPlane e (critLevel Ω e) y_0) - u y_0 ≤ C_seed * η := by
      intro e he
      set lam : ℝ := critLevel Ω e
      let w_e : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ u (reflectPlane e lam x) - u x
      obtain ⟨hw_nn, hfold_lam, hw_reg, hw_lap⟩ :=
        moving_planes_nonneg_on_crit_cap hΩ_open hΩ_ne hΩ_bdd hLf hu_cd hu_pos hu_zero
          hu_lip_lap he
      obtain ⟨_, _, _, _, hfold_cl_cap⟩ := hdir_min he
      obtain ⟨p, hp_fr, c₀, hc₀_Ω, hc₀_ball, hp_vec, hc₀_le_lam, htouch⟩ :=
        exists_critical_touching_point hΩ_open hΩ_ne hΩ_bdd hr_ball hν hballs_in hLf
          hu_cd hu_pos hu_zero hu_slope_pos hu_lip_lap he
      have hνp_u : ‖ν p‖ = 1 := by
        have hin := (hasOutwardUnitNormalAt_iff.mp (hν p hp_fr)).1
        have hn := (hasInwardUnitNormalAt_iff.mp hin).2.1
        rwa [norm_neg] at hn
      have hcont_refl : Continuous (reflectPlane e lam) :=
        ((reflectPlaneAffineEquiv he lam).continuous).congr (reflectPlaneAffineEquiv_apply he lam)
      have hw_cd_cap : ContDiffOn ℝ 2 w_e (cap Ω e lam) :=
        (hw_reg lam).mono fun z hz ↦ ⟨(mem_cap_iff.mp hz).1, hfold_lam z hz⟩
      have hw_pde_cap : ∀ z ∈ cap Ω e lam, |Δ w_e z| ≤ L_f * w_e z := fun z hz ↦ by
        have hl := hw_lap lam z ⟨(mem_cap_iff.mp hz).1, hfold_lam z hz⟩
        rwa [abs_of_nonneg (hw_nn z hz)] at hl
      by_cases hlam_far : ⟪c₀, e⟫_ℝ + 5 * r_ball / 4 < lam
      · rcases htouch with ⟨hp_lt, hp'_fr, hνp'_eq⟩ | ⟨_, hc₀_eq, _⟩
        · have hc₀_dist : 3 * r_ball / 8 ≤ infDist c₀ (frontier Ω) := by
            have hle := le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd hr_ball hc₀_ball
            linarith only [hle, hr_ball]
          have hcb_sub_cl : closedBall c₀ r_ball ⊆ closure (cap Ω e lam) := by
            rw [← closure_ball c₀ hr_ball.ne']
            refine closure_mono fun z hz ↦ mem_cap_iff.mpr ⟨hc₀_ball hz, ?_⟩
            rw [mem_ball, dist_eq_norm] at hz
            have hcs : ⟪z - c₀, e⟫_ℝ ≤ ‖z - c₀‖ := by
              have h1 := real_inner_le_norm (z - c₀) e
              rwa [he, mul_one] at h1
            rw [inner_sub_left] at hcs
            linarith only [hcs, hz, hlam_far, hr_ball]
          have hb_sub_cap : ball c₀ r_ball ⊆ cap Ω e lam := fun z hz ↦ by
            refine mem_cap_iff.mpr ⟨hc₀_ball hz, ?_⟩
            rw [mem_ball, dist_eq_norm] at hz
            have hcs : ⟪z - c₀, e⟫_ℝ ≤ ‖z - c₀‖ := by
              have h1 := real_inner_le_norm (z - c₀) e
              rwa [he, mul_one] at h1
            rw [inner_sub_left] at hcs
            linarith only [hcs, hz, hlam_far, hr_ball]
          have hw_cont_cb : ContinuousOn w_e (closedBall c₀ r_ball) := by
            have hcl_sub : closure (cap Ω e lam) ⊆ closure Ω :=
              closure_minimal (fun z hz ↦ subset_closure (mem_cap_iff.mp hz).1) isClosed_closure
            have hrefl_cl : MapsTo (reflectPlane e lam) (closure (cap Ω e lam)) (closure Ω) :=
              closure_minimal (fun z hz ↦ hfold_cl_cap z hz)
                (isClosed_closure.preimage hcont_refl)
            exact ((hu_cont.comp hcont_refl.continuousOn hrefl_cl).sub
              (hu_cont.mono hcl_sub)).mono hcb_sub_cl
          have hh1 := fun x hx_cb hx_ge ↦
            hhopf1 c₀ w_e hw_cont_cb (hw_cd_cap.mono hb_sub_cap)
              (fun z hz ↦ hw_nn z (hb_sub_cap hz))
              (fun z hz ↦ hw_pde_cap z (hb_sub_cap hz)) x hx_cb hx_ge
          set p' : EuclideanSpace ℝ (Fin (m + 1)) := reflectPlane e lam p
          have hrefl_ray : ∀ t : ℝ,
              reflectPlane e lam (p - t • ν p) = p' - t • ν p' := fun t ↦ by
            dsimp only [p']
            rw [hνp'_eq, reflectPlane_apply, reflectPlane_apply, inner_sub_left,
              real_inner_smul_left, smul_sub, smul_smul]
            have hc : 2 * (lam - (⟪p, e⟫_ℝ - t * ⟪ν p, e⟫_ℝ)) =
                2 * (lam - ⟪p, e⟫_ℝ) + t * (2 * ⟪ν p, e⟫_ℝ) := by ring
            rw [hc, add_smul]
            abel
          have hu_p : DifferentiableAt ℝ u p :=
            (hu_cd p (frontier_subset_closure hp_fr)).differentiableAt two_ne_zero
          have hu_p' : DifferentiableAt ℝ u p' :=
            (hu_cd p' (frontier_subset_closure hp'_fr)).differentiableAt two_ne_zero
          have hd_ray_p : HasDerivAt (fun t : ℝ ↦ u (p - t • ν p)) (-⟪gradient u p, ν p⟫_ℝ) 0 := by
            have hlin : HasDerivAt (fun t : ℝ ↦ p + t • (-ν p)) (-ν p) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-ν p)).const_add p
            have h0 : p + (0 : ℝ) • (-ν p) = p := by simp
            have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u p))
                (p + (0 : ℝ) • (-ν p)) :=
              h0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_p.hasGradientAt
            have heq : (InnerProductSpace.toDual ℝ _ (gradient u p)) (-ν p) =
                -⟪gradient u p, ν p⟫_ℝ := by
              rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
            have hc := (hufd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv heq
            exact hc.congr_of_eventuallyEq
              (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
          have hd_ray_p' : HasDerivAt (fun t : ℝ ↦ u (p' - t • ν p'))
              (-⟪gradient u p', ν p'⟫_ℝ) 0 := by
            have hlin : HasDerivAt (fun t : ℝ ↦ p' + t • (-ν p')) (-ν p') 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-ν p')).const_add p'
            have h0 : p' + (0 : ℝ) • (-ν p') = p' := by simp
            have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u p'))
                (p' + (0 : ℝ) • (-ν p')) :=
              h0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_p'.hasGradientAt
            have heq : (InnerProductSpace.toDual ℝ _ (gradient u p')) (-ν p') =
                -⟪gradient u p', ν p'⟫_ℝ := by
              rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
            have hc := (hufd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv heq
            exact hc.congr_of_eventuallyEq
              (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
          have hd_we : HasDerivAt (fun t : ℝ ↦ w_e (p - t • ν p)) (g_N p - g_N p') 0 := by
            have h1 := hd_ray_p'.sub hd_ray_p
            have heq_fn : (fun t : ℝ ↦ w_e (p - t • ν p)) =
                fun t : ℝ ↦ u (p' - t • ν p') - u (p - t • ν p) := by
              ext t
              dsimp only [w_e]
              rw [hrefl_ray t]
            rw [heq_fn]
            refine h1.congr_deriv ?_
            dsimp only [g_N]
            ring
          have hw0 : w_e (p - (0 : ℝ) • ν p) = 0 := by
            dsimp only [w_e]
            rw [hrefl_ray 0, zero_smul, sub_zero, zero_smul, sub_zero, hu_zero p hp_fr,
              hu_zero p' hp'_fr, sub_self]
          have hsl_we : Tendsto (fun t : ℝ ↦ t⁻¹ * w_e (p - t • ν p)) (𝓝[>] 0)
              (𝓝 (g_N p - g_N p')) := by
            simpa only [zero_add, sub_zero, hw0, smul_eq_mul] using hd_we.tendsto_slope_zero_right
          have hle_lim : c_hopf1 * w_e c₀ ≤ g_N p - g_N p' := by
            refine le_of_tendsto_of_tendsto tendsto_const_nhds hsl_we ?_
            filter_upwards [Ioo_mem_nhdsGT (half_pos hr_ball)] with t ht
            have hnorm_t : ‖(p - t • ν p) - c₀‖ = r_ball - t := by
              have hd_t : (p - t • ν p) - c₀ = (r_ball - t) • ν p := by
                have h1 : (p - t • ν p) - c₀ = (p - c₀) - t • ν p := by abel
                rw [h1, hp_vec, sub_smul]
              rw [hd_t, norm_smul, Real.norm_of_nonneg (by linarith only [ht.2, hr_ball]),
                hνp_u, mul_one]
            have hcb_t : p - t • ν p ∈ closedBall c₀ r_ball := by
              rw [mem_closedBall, dist_eq_norm, hnorm_t]
              linarith only [ht.1]
            have hge_t : r_ball / 2 ≤ ‖(p - t • ν p) - c₀‖ := by
              rw [hnorm_t]
              linarith only [ht.2]
            have hht := hh1 (p - t • ν p) hcb_t hge_t
            rw [hnorm_t, sub_sub_cancel] at hht
            have hm := mul_le_mul_of_nonneg_left hht (inv_nonneg.mpr ht.1.le)
            have hid : t⁻¹ * (c_hopf1 * w_e c₀ * t) = c_hopf1 * w_e c₀ := by
              field_simp [ht.1.ne']
            rwa [hid] at hm
          have hdist_pp' : dist p p' ≤ D_max := by
            have h1 := Metric.dist_le_diam_of_mem hΩ_bdd.closure
              (frontier_subset_closure hp_fr) (frontier_subset_closure hp'_fr)
            rw [Metric.diam_closure] at h1
            exact h1.trans hΩ_diam
          have hgn_le : g_N p - g_N p' ≤ η * D_max := by
            have h1 := (le_abs_self _).trans (hlip_pair p hp_fr p' hp'_fr)
            exact h1.trans (mul_le_mul_of_nonneg_left hdist_pp' hη_nn)
          have hwc₀_le : w_e c₀ ≤ C_seed * η := by
            have h1 : w_e c₀ ≤ (2 * D_max / c_hopf1) * η := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hc_hopf1]
              have hd_nn : 0 ≤ η * D_max := mul_nonneg hη_nn hD.le
              have hid : w_e c₀ * c_hopf1 = c_hopf1 * w_e c₀ := mul_comm _ _
              linarith only [hle_lim, hgn_le, hd_nn, hid]
            have hseed_ge : 2 * D_max / c_hopf1 ≤ C_seed :=
              (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
            exact h1.trans (mul_le_mul_of_nonneg_right hseed_ge hη_nn)
          exact ⟨c₀, hc₀_Ω, hc₀_dist, by linarith only [hlam_far, hr_ball], hwc₀_le⟩
        · exfalso
          linarith only [hlam_far, hc₀_eq, hr_ball]
      · push Not at hlam_far
        let y_0 : EuclideanSpace ℝ (Fin (m + 1)) := c₀ - (5 * r_ball / 8) • e
        have hy0_ball : ball y_0 (3 * r_ball / 8) ⊆ Ω := fun z hz ↦ by
          apply hc₀_ball
          rw [mem_ball, dist_eq_norm] at hz ⊢
          have hd_z : z - c₀ = (z - y_0) - (5 * r_ball / 8) • e := by
            dsimp only [y_0]
            abel
          have htri := norm_sub_le (z - y_0) ((5 * r_ball / 8) • e)
          rw [← hd_z, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri
          linarith only [htri, hz]
        have hy0_Ω : y_0 ∈ Ω := hy0_ball (mem_ball_self (by positivity))
        have hy0_dist : 3 * r_ball / 8 ≤ infDist y_0 (frontier Ω) :=
          le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (by positivity) hy0_ball
        have hy0_in : ⟪y_0, e⟫_ℝ ≤ lam - 5 * r_ball / 8 := by
          dsimp only [y_0]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one]
          linarith only [hc₀_le_lam]
        have hBp_sub : ball c₀ r_ball ∩ {x | ⟪x, e⟫_ℝ < lam} ⊆ cap Ω e lam :=
          fun z hz ↦ mem_cap_iff.mpr ⟨hc₀_ball hz.1, hz.2⟩
        have hdom_sub_cl : closedBall c₀ r_ball ∩ {x | ⟪x, e⟫_ℝ ≤ lam} ⊆
            closure (cap Ω e lam) := fun z hz ↦ by
          refine Metric.mem_closure_iff.mpr fun δ_z hδ_z ↦ ?_
          set s_z : ℝ := min (1 / 2) (δ_z / (2 * r_ball + 1))
          have hs_pos : 0 < s_z := lt_min (by norm_num) (by positivity)
          have hs_lt1 : s_z < 1 := (min_le_left _ _).trans_lt (by norm_num)
          have hs_nn : 0 ≤ 1 - s_z := by linarith only [hs_lt1]
          let z' : EuclideanSpace ℝ (Fin (m + 1)) := (1 - s_z) • z + s_z • y_0
          have hz'_b : z' ∈ ball c₀ r_ball := by
            rw [mem_ball, dist_eq_norm]
            have hd_z : z' - c₀ = (1 - s_z) • (z - c₀) + s_z • (y_0 - c₀) := by
              ext i
              simp only [z', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            have htri := norm_add_le ((1 - s_z) • (z - c₀)) (s_z • (y_0 - c₀))
            have hy0_n : ‖y_0 - c₀‖ = 5 * r_ball / 8 := by
              dsimp only [y_0]
              rw [sub_sub_cancel_left, norm_neg, norm_smul,
                Real.norm_of_nonneg (by positivity), he, mul_one]
            rw [← hd_z, norm_smul, norm_smul, Real.norm_of_nonneg hs_nn,
              Real.norm_of_nonneg hs_pos.le, hy0_n] at htri
            have hz_leR : ‖z - c₀‖ ≤ r_ball := mem_closedBall_iff_norm.mp hz.1
            have hm1 := mul_le_mul_of_nonneg_left hz_leR hs_nn
            have hid : (1 - s_z) * r_ball + s_z * (5 * r_ball / 8) =
                r_ball - 3 * r_ball * s_z / 8 := by ring
            have hpos_r : 0 < 3 * r_ball * s_z / 8 := by positivity
            linarith only [htri, hm1, hid, hpos_r]
          have hz'_lt : ⟪z', e⟫_ℝ < lam := by
            dsimp only [z']
            rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
            have hz2 : ⟪z, e⟫_ℝ ≤ lam := hz.2
            have hm1 := mul_le_mul_of_nonneg_left hz2 hs_nn
            have hm2 := mul_le_mul_of_nonneg_left hy0_in hs_pos.le
            have hid : (1 - s_z) * lam + s_z * (lam - 5 * r_ball / 8) =
                lam - 5 * r_ball * s_z / 8 := by ring
            have hpos_r : 0 < 5 * r_ball * s_z / 8 := by positivity
            linarith only [hm1, hm2, hid, hpos_r]
          refine ⟨z', hBp_sub ⟨hz'_b, hz'_lt⟩, ?_⟩
          have hd_zz : z' - z = s_z • ((y_0 - c₀) - (z - c₀)) := by
            ext i
            simp only [z', PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          have htri := norm_sub_le (y_0 - c₀) (z - c₀)
          have hy0_n : ‖y_0 - c₀‖ = 5 * r_ball / 8 := by
            dsimp only [y_0]
            rw [sub_sub_cancel_left, norm_neg, norm_smul,
              Real.norm_of_nonneg (by positivity), he, mul_one]
          have hz_leR : ‖z - c₀‖ ≤ r_ball := mem_closedBall_iff_norm.mp hz.1
          have hzy_le : ‖(y_0 - c₀) - (z - c₀)‖ ≤ 2 * r_ball := by
            linarith only [htri, hy0_n, hz_leR, hr_ball]
          rw [dist_comm, dist_eq_norm, hd_zz, norm_smul, Real.norm_of_nonneg hs_pos.le]
          have hs_le2 : s_z ≤ δ_z / (2 * r_ball + 1) := min_le_right _ _
          have hm1 := mul_le_mul hs_le2 hzy_le (norm_nonneg _) (by positivity)
          have hlt_d : (δ_z / (2 * r_ball + 1)) * (2 * r_ball) < δ_z := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            linarith only [hδ_z]
          linarith only [hm1, hlt_d]
        have hw_cont_dom : ContinuousOn w_e (closedBall c₀ r_ball ∩ {x | ⟪x, e⟫_ℝ ≤ lam}) := by
          have hcl_sub : closure (cap Ω e lam) ⊆ closure Ω :=
            closure_minimal (fun z hz ↦ subset_closure (mem_cap_iff.mp hz).1) isClosed_closure
          have hrefl_cl : MapsTo (reflectPlane e lam) (closure (cap Ω e lam)) (closure Ω) :=
            closure_minimal (fun z hz ↦ hfold_cl_cap z hz)
              (isClosed_closure.preimage hcont_refl)
          exact ((hu_cont.comp hcont_refl.continuousOn hrefl_cl).sub
            (hu_cont.mono hcl_sub)).mono hdom_sub_cl
        have hh2 := fun x hx_cb hx_le hx_ge ↦
          hhopf2 c₀ e lam w_e he hc₀_le_lam hlam_far hw_cont_dom
            (hw_cd_cap.mono hBp_sub)
            (fun z hz ↦ hw_nn z (hBp_sub hz))
            (fun z hz ↦ hw_pde_cap z (hBp_sub hz)) x hx_cb hx_le hx_ge
        rcases htouch with ⟨hp_lt, hp'_fr, hνp'_eq⟩ | ⟨hp_eq, _, hνp_orth⟩
        · set p' : EuclideanSpace ℝ (Fin (m + 1)) := reflectPlane e lam p
          have hrefl_ray : ∀ t : ℝ,
              reflectPlane e lam (p - t • ν p) = p' - t • ν p' := fun t ↦ by
            dsimp only [p']
            rw [hνp'_eq, reflectPlane_apply, reflectPlane_apply, inner_sub_left,
              real_inner_smul_left, smul_sub, smul_smul]
            have hc : 2 * (lam - (⟪p, e⟫_ℝ - t * ⟪ν p, e⟫_ℝ)) =
                2 * (lam - ⟪p, e⟫_ℝ) + t * (2 * ⟪ν p, e⟫_ℝ) := by ring
            rw [hc, add_smul]
            abel
          have hu_p : DifferentiableAt ℝ u p :=
            (hu_cd p (frontier_subset_closure hp_fr)).differentiableAt two_ne_zero
          have hu_p' : DifferentiableAt ℝ u p' :=
            (hu_cd p' (frontier_subset_closure hp'_fr)).differentiableAt two_ne_zero
          have hd_ray_p : HasDerivAt (fun t : ℝ ↦ u (p - t • ν p)) (-⟪gradient u p, ν p⟫_ℝ) 0 := by
            have hlin : HasDerivAt (fun t : ℝ ↦ p + t • (-ν p)) (-ν p) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-ν p)).const_add p
            have h0 : p + (0 : ℝ) • (-ν p) = p := by simp
            have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u p))
                (p + (0 : ℝ) • (-ν p)) :=
              h0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_p.hasGradientAt
            have heq : (InnerProductSpace.toDual ℝ _ (gradient u p)) (-ν p) =
                -⟪gradient u p, ν p⟫_ℝ := by
              rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
            have hc := (hufd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv heq
            exact hc.congr_of_eventuallyEq
              (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
          have hd_ray_p' : HasDerivAt (fun t : ℝ ↦ u (p' - t • ν p'))
              (-⟪gradient u p', ν p'⟫_ℝ) 0 := by
            have hlin : HasDerivAt (fun t : ℝ ↦ p' + t • (-ν p')) (-ν p') 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-ν p')).const_add p'
            have h0 : p' + (0 : ℝ) • (-ν p') = p' := by simp
            have hufd : HasFDerivAt u (InnerProductSpace.toDual ℝ _ (gradient u p'))
                (p' + (0 : ℝ) • (-ν p')) :=
              h0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hu_p'.hasGradientAt
            have heq : (InnerProductSpace.toDual ℝ _ (gradient u p')) (-ν p') =
                -⟪gradient u p', ν p'⟫_ℝ := by
              rw [InnerProductSpace.toDual_apply_apply, inner_neg_right]
            have hc := (hufd.comp_hasDerivAt (0 : ℝ) hlin).congr_deriv heq
            exact hc.congr_of_eventuallyEq
              (Eventually.of_forall fun t ↦ by simp [sub_eq_add_neg])
          have hd_we : HasDerivAt (fun t : ℝ ↦ w_e (p - t • ν p)) (g_N p - g_N p') 0 := by
            have h1 := hd_ray_p'.sub hd_ray_p
            have heq_fn : (fun t : ℝ ↦ w_e (p - t • ν p)) =
                fun t : ℝ ↦ u (p' - t • ν p') - u (p - t • ν p) := by
              ext t
              dsimp only [w_e]
              rw [hrefl_ray t]
            rw [heq_fn]
            refine h1.congr_deriv ?_
            dsimp only [g_N]
            ring
          have hw0 : w_e (p - (0 : ℝ) • ν p) = 0 := by
            dsimp only [w_e]
            rw [hrefl_ray 0, zero_smul, sub_zero, zero_smul, sub_zero, hu_zero p hp_fr,
              hu_zero p' hp'_fr, sub_self]
          have hsl_we : Tendsto (fun t : ℝ ↦ t⁻¹ * w_e (p - t • ν p)) (𝓝[>] 0)
              (𝓝 (g_N p - g_N p')) := by
            simpa only [zero_add, sub_zero, hw0, smul_eq_mul] using hd_we.tendsto_slope_zero_right
          have hsl_lhs : Tendsto
              (fun t : ℝ ↦ c_hopf2 * w_e y_0 * (lam - ⟪p - t • ν p, e⟫_ℝ)) (𝓝[>] 0)
              (𝓝 (c_hopf2 * w_e y_0 * (lam - ⟪p, e⟫_ℝ))) := by
            have hcont_t : Continuous (fun t : ℝ ↦
                c_hopf2 * w_e y_0 * (lam - ⟪p - t • ν p, e⟫_ℝ)) :=
              continuous_const.mul (continuous_const.sub
                ((continuous_const.sub (continuous_id.smul continuous_const)).inner
                  continuous_const))
            have h0 : c_hopf2 * w_e y_0 * (lam - ⟪p - (0 : ℝ) • ν p, e⟫_ℝ) =
                c_hopf2 * w_e y_0 * (lam - ⟪p, e⟫_ℝ) := by rw [zero_smul, sub_zero]
            exact h0 ▸ hcont_t.continuousWithinAt.tendsto
          set t_max_A : ℝ := min (r_ball / 2) ((lam - ⟪p, e⟫_ℝ) / 2)
          have ht_max_pos : 0 < t_max_A := lt_min (half_pos hr_ball) (by linarith only [hp_lt])
          have hle_lim : c_hopf2 * w_e y_0 * (lam - ⟪p, e⟫_ℝ) ≤ g_N p - g_N p' := by
            refine le_of_tendsto_of_tendsto hsl_lhs hsl_we ?_
            filter_upwards [Ioo_mem_nhdsGT ht_max_pos] with t ht
            have ht_le1 : t ≤ r_ball / 2 := ht.2.le.trans (min_le_left _ _)
            have ht_le2 : t ≤ (lam - ⟪p, e⟫_ℝ) / 2 := ht.2.le.trans (min_le_right _ _)
            have hnorm_t : ‖(p - t • ν p) - c₀‖ = r_ball - t := by
              have hd_t : (p - t • ν p) - c₀ = (r_ball - t) • ν p := by
                have h1 : (p - t • ν p) - c₀ = (p - c₀) - t • ν p := by abel
                rw [h1, hp_vec, sub_smul]
              rw [hd_t, norm_smul, Real.norm_of_nonneg (by linarith only [ht_le1, hr_ball]),
                hνp_u, mul_one]
            have hcb_t : p - t • ν p ∈ closedBall c₀ r_ball := by
              rw [mem_closedBall, dist_eq_norm, hnorm_t]
              linarith only [ht.1]
            have hge_t : r_ball / 2 ≤ ‖(p - t • ν p) - c₀‖ := by
              rw [hnorm_t]
              linarith only [ht_le1]
            have hle_lam_t : ⟪p - t • ν p, e⟫_ℝ ≤ lam := by
              have hcs : |⟪ν p, e⟫_ℝ| ≤ 1 := by
                have h1 := abs_real_inner_le_norm (ν p) e
                rwa [hνp_u, he, mul_one] at h1
              have hlo := (abs_le.mp hcs).1
              have hm := mul_le_mul_of_nonneg_left hlo ht.1.le
              have hid_t : t * (-1) = -t := by ring
              rw [inner_sub_left, real_inner_smul_left]
              linarith only [hm, hid_t, ht_le2, hp_lt]
            have hht := hh2 (p - t • ν p) hcb_t hle_lam_t hge_t
            rw [hnorm_t, sub_sub_cancel] at hht
            have hm := mul_le_mul_of_nonneg_left hht (inv_nonneg.mpr ht.1.le)
            have hid : t⁻¹ * (c_hopf2 * w_e y_0 * (lam - ⟪p - t • ν p, e⟫_ℝ) * t) =
                c_hopf2 * w_e y_0 * (lam - ⟪p - t • ν p, e⟫_ℝ) := by
              field_simp [ht.1.ne']
            rwa [hid] at hm
          have hdist_pp' : dist p p' = 2 * (lam - ⟪p, e⟫_ℝ) := by
            dsimp only [p']
            rw [dist_comm, dist_eq_norm, reflectPlane_apply, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by linarith only [hp_lt]), he, mul_one]
          have hgn_le : g_N p - g_N p' ≤ 2 * η * (lam - ⟪p, e⟫_ℝ) := by
            have h1 := (le_abs_self _).trans (hlip_pair p hp_fr p' hp'_fr)
            rw [hdist_pp'] at h1
            linarith only [h1]
          have hwy0_le : w_e y_0 ≤ C_seed * η := by
            have h1 : c_hopf2 * w_e y_0 ≤ 2 * η :=
              le_of_mul_le_mul_right (hle_lim.trans hgn_le) (by linarith only [hp_lt])
            have h2 : w_e y_0 ≤ (2 / c_hopf2) * η := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hc_hopf2]
              linarith only [h1]
            have hseed_ge : 2 / c_hopf2 ≤ C_seed :=
              (le_max_left _ _).trans ((le_max_right _ _).trans
                (le_add_of_nonneg_right zero_le_one))
            exact h2.trans (mul_le_mul_of_nonneg_right hseed_ge hη_nn)
          exact ⟨y_0, hy0_Ω, hy0_dist, hy0_in, hwy0_le⟩
        · have hhess_le := corner_mixed_hessian_le_lip hp_fr he hν hν_cd hu_cd hu_zero
            hνp_orth hbdd_lip
          have hlim_obl := corner_oblique_reflection_limit he (hν p hp_fr)
            (hu_cd p (frontier_subset_closure hp_fr)) hu_zero hνp_orth
          have hrefl_obl : ∀ t : ℝ,
              reflectPlane e lam (p - t • ν p - t • e) = p - t • ν p + t • e := fun t ↦ by
            rw [reflectPlane_apply, inner_sub_left, inner_sub_left, real_inner_smul_left,
              real_inner_smul_left, hνp_orth, mul_zero, sub_zero, real_inner_self_eq_norm_sq,
              he, one_pow, mul_one, hp_eq]
            have hc : 2 * (lam - (lam - t)) = 2 * t := by ring
            rw [hc, two_mul, add_smul]
            abel
          have hlim_we : Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ * w_e (p - t • ν p - t • e))
              (𝓝[>] 0) (𝓝 (-2 * fderiv ℝ (fderiv ℝ u) p e (ν p))) := by
            refine hlim_obl.congr fun t ↦ ?_
            dsimp only [w_e]
            rw [hrefl_obl t]
          have hle_lim : (1 / 2 : ℝ) * c_hopf2 * w_e y_0 ≤
              -2 * fderiv ℝ (fderiv ℝ u) p e (ν p) := by
            refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim_we ?_
            filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r_ball / 4)] with t ht
            set x_t : EuclideanSpace ℝ (Fin (m + 1)) := p - t • ν p - t • e
            have hxt_diff : x_t - c₀ = (r_ball - t) • ν p - t • e := by
              dsimp only [x_t]
              have h1 : (p - t • ν p - t • e) - c₀ = ((p - c₀) - t • ν p) - t • e := by abel
              rw [h1, hp_vec, sub_smul]
            have hxt_sq : ‖x_t - c₀‖ ^ 2 = (r_ball - t) ^ 2 + t ^ 2 := by
              rw [hxt_diff, norm_sub_sq_real, norm_smul,
                Real.norm_of_nonneg (by linarith only [ht.2, hr_ball]), hνp_u, mul_one,
                real_inner_smul_left, real_inner_smul_right, hνp_orth, mul_zero, mul_zero,
                mul_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.1.le, he, mul_one]
            have hxt_le_half : ‖x_t - c₀‖ ≤ r_ball - t / 2 := by
              have hsq_le : ‖x_t - c₀‖ ^ 2 ≤ (r_ball - t / 2) ^ 2 := by
                rw [hxt_sq]
                have hid : (r_ball - t / 2) ^ 2 - ((r_ball - t) ^ 2 + t ^ 2) =
                    t * (r_ball - 7 * t / 4) := by ring
                have hp_prod : 0 ≤ t * (r_ball - 7 * t / 4) :=
                  mul_nonneg ht.1.le (by linarith only [ht.2, hr_ball])
                linarith only [hid, hp_prod]
              nlinarith only [hsq_le, norm_nonneg (x_t - c₀), ht.2, hr_ball]
            have hxt_ge_half : r_ball / 2 ≤ ‖x_t - c₀‖ := by
              have hsq_ge : (r_ball / 2) ^ 2 ≤ ‖x_t - c₀‖ ^ 2 := by
                rw [hxt_sq]
                have h1 : (r_ball / 2) ^ 2 ≤ (r_ball - t) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith only [ht.2, hr_ball]) 2
                have h2 : 0 ≤ t ^ 2 := sq_nonneg t
                linarith only [h1, h2]
              nlinarith only [hsq_ge, norm_nonneg (x_t - c₀), hr_ball]
            have hxt_cb : x_t ∈ closedBall c₀ r_ball := by
              rw [mem_closedBall, dist_eq_norm]
              linarith only [hxt_le_half, ht.1]
            have hxt_in : ⟪x_t, e⟫_ℝ = lam - t := by
              dsimp only [x_t]
              rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
                hνp_orth, mul_zero, sub_zero, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
                hp_eq]
            have hht := hh2 x_t hxt_cb (by linarith only [hxt_in, ht.1]) hxt_ge_half
            have hrem_ge : t / 2 ≤ r_ball - ‖x_t - c₀‖ := by linarith only [hxt_le_half]
            have hwy0_nn : 0 ≤ w_e y_0 := hw_nn y_0 (mem_cap_iff.mpr ⟨hy0_Ω,
              by linarith only [hy0_in, hr_ball]⟩)
            have h1 : c_hopf2 * w_e y_0 * t * (t / 2) ≤
                c_hopf2 * w_e y_0 * (lam - ⟪x_t, e⟫_ℝ) * (r_ball - ‖x_t - c₀‖) := by
              rw [hxt_in, sub_sub_cancel]
              exact mul_le_mul_of_nonneg_left hrem_ge
                (mul_nonneg (mul_nonneg hc_hopf2.le hwy0_nn) ht.1.le)
            have h2 := h1.trans hht
            have hm := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (sq_nonneg t))
            have hid : (t ^ 2)⁻¹ * (c_hopf2 * w_e y_0 * t * (t / 2)) =
                (1 / 2 : ℝ) * c_hopf2 * w_e y_0 := by
              field_simp [ht.1.ne']
            rwa [hid] at hm
          have hrhs_le : -2 * fderiv ℝ (fderiv ℝ u) p e (ν p) ≤ 2 * η := by
            have h1 := (neg_abs_le (fderiv ℝ (fderiv ℝ u) p e (ν p)))
            have h2 := hhess_le.trans hlip_le_η
            linarith only [h1, h2]
          have hwy0_le : w_e y_0 ≤ C_seed * η := by
            have h1 : w_e y_0 ≤ (4 / c_hopf2) * η := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hc_hopf2]
              linarith only [hle_lim, hrhs_le]
            have hseed_ge : 4 / c_hopf2 ≤ C_seed :=
              (le_max_right _ _).trans ((le_max_right _ _).trans
                (le_add_of_nonneg_right zero_le_one))
            exact h1.trans (mul_le_mul_of_nonneg_right hseed_ge hη_nn)
          exact ⟨y_0, hy0_Ω, hy0_dist, hy0_in, hwy0_le⟩
    have hgap_of_δ : ∀ δ : ℝ, 0 < δ → δ ≤ δ_cap →
        C_H ^ (2 * ⌈(2 * D_max + A_step * δ) / (A_step * δ)⌉₊ ^ (m + 1)) * (C_seed * η) ≤
          (m_c0 * δ) / 2 →
        Metric.ballDefect Ω ≤ 6 * δ := by
      intro δ hδ_pos hδ_le_cap hCH_small
      have hδ_le_col : δ ≤ r_col / 2 :=
        hδ_le_cap.trans ((min_le_left _ _).trans (min_le_left _ _))
      have hδ_le_rb : δ ≤ r_ball / 8 :=
        hδ_le_cap.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hδ_le_Lf : δ ≤ 9 / (8 * √(L_f + 1) * κ_step) :=
        hδ_le_cap.trans ((min_le_right _ _).trans (min_le_left _ _))
      set r_step : ℝ := A_step * δ
      have hr_step_pos : 0 < r_step := mul_pos hA_step hδ_pos
      let C_core : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
        {x ∈ Ω | δ < infDist x (frontier Ω)}
      obtain ⟨hC_open, _, hC_conn⟩ :=
        hcollar_conn δ hδ_pos (by linarith only [hδ_le_rb, hr_ball])
      have hC_sub : C_core ⊆ Ω := fun _ hx ↦ hx.1
      have hC_bdd : Bornology.IsBounded C_core := hΩ_bdd.subset hC_sub
      have hC_diam : Metric.diam C_core ≤ D_max :=
        (Metric.diam_mono hC_sub hΩ_bdd).trans hΩ_diam
      have hC_dist : ∀ z ∈ C_core, δ ≤ infDist z (frontier Ω) := fun _ hz ↦ hz.2.le
      have hC_ulo : ∀ z ∈ C_core, m_c0 * δ ≤ u z := fun z hz ↦ by
        have hp := hu_pos_core z hz.1
        refine le_trans ?_ hp
        refine le_min ?_ ?_
        · exact mul_le_mul_of_nonneg_right (min_le_left _ _) hδ_pos.le
            |>.trans (mul_le_mul_of_nonneg_left hz.2.le (by positivity))
        · have h1 : m_c0 * δ ≤ (c_int / r_col) * r_col :=
            mul_le_mul (min_le_right _ _) (by linarith only [hδ_le_col, hr_col])
              hδ_pos.le (div_nonneg hc_int.le hr_col.le)
          rwa [div_mul_cancel₀ _ hr_col.ne'] at h1
      have hu_lip_pos : ∀ x ∈ Ω, u x ≤ L_bdry * infDist x (frontier Ω) := fun x hx ↦ by
        have h := hu_lip_inf x (subset_closure hx)
        rwa [abs_of_pos (hu_pos x hx)] at h
      have hscale : L_f * (16 * √((m + 1 : ℕ) : ℝ) * r_step) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) := by
        have h16_eq : 16 * √((m + 1 : ℕ) : ℝ) * r_step = (4 / 9 : ℝ) * (κ_step * δ) := by
          dsimp only [r_step, A_step]
          field_simp [hsqrt_d.ne']
          ring
        rw [h16_eq]
        have hkδ : κ_step * δ ≤ 9 / (8 * √(L_f + 1)) := by
          have hm := mul_le_mul_of_nonneg_left hδ_le_Lf hκ_step.le
          have hid : κ_step * (9 / (8 * √(L_f + 1) * κ_step)) = 9 / (8 * √(L_f + 1)) := by
            field_simp [hκ_step.ne', hsqrt_L.ne']
          linarith only [hm, hid]
        have h49 : (4 / 9 : ℝ) * (κ_step * δ) ≤ 1 / (2 * √(L_f + 1)) := by
          have hm := mul_le_mul_of_nonneg_left hkδ (by norm_num : (0 : ℝ) ≤ 4 / 9)
          have hid : (4 / 9 : ℝ) * (9 / (8 * √(L_f + 1))) = 1 / (2 * √(L_f + 1)) := by
            field_simp [hsqrt_L.ne']
            ring
          linarith only [hm, hid]
        have hsq : ((4 / 9 : ℝ) * (κ_step * δ)) ^ 2 ≤ (1 / (2 * √(L_f + 1))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h49 2
        have hsq_eq : (1 / (2 * √(L_f + 1))) ^ 2 = 1 / (4 * (L_f + 1)) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by linarith only [hLf])]
          ring
        rw [hsq_eq] at hsq
        have hm2 := mul_le_mul_of_nonneg_left hsq hLf
        have hfrac : L_f * (1 / (4 * (L_f + 1))) ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith only [hLf]
        linarith only [hm2, hfrac, hm1_ge1]
      have hstep_small : 36 * √((m + 1 : ℕ) : ℝ) * r_step ≤
          min (δ / 2) ((m_c0 * δ) / (2 * L_bdry)) := by
        have h36 : 36 * √((m + 1 : ℕ) : ℝ) * r_step = κ_step * δ := by
          dsimp only [r_step, A_step]
          field_simp [hsqrt_d.ne']
        rw [h36]
        refine le_min ?_ ?_
        · have hm := mul_le_mul_of_nonneg_right hκ_le_half hδ_pos.le
          linarith only [hm]
        · have hm := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (m_c0 / (2 * L_bdry)))
            hδ_pos.le
          have hid : (m_c0 / (2 * L_bdry)) * δ = (m_c0 * δ) / (2 * L_bdry) := by ring
          linarith only [hm, hid]
      have hr_pad_le : 18 * √((m + 1 : ℕ) : ℝ) * r_step ≤ δ := by
        have h18 : 18 * √((m + 1 : ℕ) : ℝ) * r_step = (κ_step / 2) * δ := by
          dsimp only [r_step, A_step]
          field_simp [hsqrt_d.ne']
          ring
        rw [h18]
        have hm := mul_le_mul_of_nonneg_right hκ_le_half hδ_pos.le
        linarith only [hm, hδ_pos]
      have hsum_dir : ∀ {e : EuclideanSpace ℝ (Fin (m + 1))}, ‖e‖ = 1 →
          infInner Ω e - infInner Ω (-e) ≤ 2 * critLevel Ω e + 3 * δ := by
        intro e he
        obtain ⟨y_0, hy0_Ω, hy0_dist, hy0_in, hwy_0⟩ := hseed_dir he
        obtain ⟨_, ha_r_le, _, _, _⟩ := hdir_min he
        have hne_neg : ‖-e‖ = 1 := by rw [norm_neg, he]
        obtain ⟨⟨p_max, _, hp_max_eq, _, hp_max_ball⟩, _, _, _, _⟩ := hdir_min hne_neg
        set lam : ℝ := critLevel Ω e
        have ha_le_lam : infInner Ω e ≤ lam := by linarith only [ha_r_le, hr_ball]
        obtain ⟨hw_nn, hfold_lam, hw_reg, hw_lap⟩ :=
          moving_planes_nonneg_on_crit_cap hΩ_open hΩ_ne hΩ_bdd hLf hu_cd hu_pos hu_zero
            hu_lip_lap he
        have hw_cd_cap : ContDiffOn ℝ 2 (fun x ↦ u (reflectPlane e lam x) - u x)
            (cap Ω e lam) :=
          (hw_reg lam).mono fun z hz ↦ ⟨(mem_cap_iff.mp hz).1, hfold_lam z hz⟩
        have hw_pde_cap : ∀ z ∈ cap Ω e lam,
            |Δ (fun y ↦ u (reflectPlane e lam y) - u y) z| ≤
              L_f * (u (reflectPlane e lam z) - u z) := fun z hz ↦ by
          have hl := hw_lap lam z ⟨(mem_cap_iff.mp hz).1, hfold_lam z hz⟩
          rwa [abs_of_nonneg (hw_nn z hz)] at hl
        have hy0_C : y_0 ∈ C_core := ⟨hy0_Ω, by linarith only [hy0_dist, hδ_le_rb, hr_ball]⟩
        have hy0_pad : ⟪y_0, e⟫_ℝ ≤ lam - 18 * √((m + 1 : ℕ) : ℝ) * r_step := by
          linarith only [hy0_in, hr_pad_le, hδ_le_rb, hr_ball]
        let q_max : EuclideanSpace ℝ (Fin (m + 1)) := p_max - (2 * δ) • e
        have hq_ball : ball q_max (2 * δ) ⊆ Ω := fun z hz ↦ by
          apply hp_max_ball
          rw [mem_ball, dist_eq_norm] at hz ⊢
          rw [smul_neg]
          have hd_z : z - (p_max + -(r_ball • e)) = (z - q_max) + (r_ball - 2 * δ) • e := by
            dsimp only [q_max]
            rw [sub_smul]
            abel
          have htri := norm_add_le (z - q_max) ((r_ball - 2 * δ) • e)
          rw [← hd_z, norm_smul, Real.norm_of_nonneg (by linarith only [hδ_le_rb, hr_ball]),
            he, mul_one] at htri
          linarith only [htri, hz]
        have hq_C : q_max ∈ C_core := ⟨hq_ball (mem_ball_self (by positivity)), by
          have hle := le_infDist_frontier_of_ball_subset hΩ_open hΩ_bdd (by positivity) hq_ball
          linarith only [hle, hδ_pos]⟩
        have hq_inner : ⟪q_max, e⟫_ℝ = -infInner Ω (-e) - 2 * δ := by
          dsimp only [q_max]
          rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow,
            mul_one]
          rw [inner_neg_right] at hp_max_eq
          linarith only [hp_max_eq]
        obtain ⟨_, hfold_right⟩ := hprop hΩ_open hC_open hC_conn hC_bdd hC_sub hC_diam hD
          hδ_pos (mul_pos hm_c0 hδ_pos) hL_bdry hLf hr_step_pos (mul_nonneg hC_seed.le hη_nn) he
          hC_dist hC_ulo hu_lip_pos hw_cd_cap hw_nn hw_pde_cap hscale hstep_small hCH_small
          hy0_C hq_C hy0_pad hwy_0
        by_cases hq_hi : lam + 18 * √((m + 1 : ℕ) : ℝ) * r_step ≤ ⟪q_max, e⟫_ℝ
        · obtain ⟨hrefl_q_Ω, _⟩ := hfold_right hq_hi
          have hmin_refl : infInner Ω e ≤ ⟪reflectPlane e lam q_max, e⟫_ℝ :=
            (infInner_lt_of_mem_open hΩ_open hΩ_bdd he hrefl_q_Ω).le
          rw [reflectPlane_apply, inner_add_left, real_inner_smul_left,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, hq_inner] at hmin_refl
          linarith only [hmin_refl, hδ_pos]
        · push Not at hq_hi
          linarith only [hq_hi, hq_inner, ha_le_lam, hr_pad_le]
      have hgap_all : ∀ e : EuclideanSpace ℝ (Fin (m + 1)), ‖e‖ = 1 →
          -critLevel Ω (-e) - critLevel Ω e ≤ 3 * δ := by
        intro e he
        have h1 := hsum_dir he
        have h2 := hsum_dir (by rw [norm_neg, he] : ‖-e‖ = 1)
        rw [neg_neg] at h2
        linarith only [h1, h2]
      have hbd3 := ballDefect_le_of_critLevel_gap hΩ_open hΩ_ne hΩ_bdd hr_ball
        (by positivity : 0 ≤ 3 * δ) (by linarith only [hδ_le_rb, hr_ball]) hν hballs_in hgap_all
      linarith only [hbd3]
    rcases eq_or_lt_of_le hη_nn with hη0 | hη_pos
    · have hexp_ne : -(1 : ℝ) / (((m + 1 : ℕ) : ℝ)) ≠ 0 :=
        div_ne_zero (by norm_num) hm1_pos.ne'
      have hexp_cast : -(1 : ℝ) / ((m : ℝ) + 1) ≠ 0 := by
        rw [Nat.cast_add, Nat.cast_one] at hexp_ne
        exact hexp_ne
      rw [← hη0, Real.log_zero, abs_zero, Nat.cast_add, Nat.cast_one, Real.zero_rpow hexp_cast,
        mul_zero]
      refine le_of_forall_pos_le_add fun γ hγ ↦ ?_
      rw [zero_add]
      set δ_z : ℝ := min δ_cap (γ / 6)
      have hδ_z_pos : 0 < δ_z := lt_min hδ_cap (by positivity)
      have hbd := hgap_of_δ δ_z hδ_z_pos (min_le_left _ _) (by
        rw [← hη0, mul_zero, mul_zero]
        exact div_nonneg (mul_nonneg hm_c0.le hδ_z_pos.le) zero_le_two)
      have hle6 : 6 * δ_z ≤ γ := by
        have h1 : δ_z ≤ γ / 6 := min_le_right _ _
        linarith only [h1]
      exact hbd.trans hle6
    · have hη_lt_ε1 : η < ε_1 :=
        hη_lt.trans_le ((min_le_left _ _).trans (half_le_self hε_1_pos.le))
      have hη_lt_ε2 : η ≤ ε_2 :=
        hη_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hη_lt1 : η < 1 := hη_lt_ε1.trans hε_1_lt1
      set L_η : ℝ := -Real.log η
      have hL_η_gt_min : L_min < L_η := by
        have hlog := Real.log_lt_log hη_pos hη_lt_ε1
        dsimp only [ε_1] at hlog
        rw [Real.log_exp] at hlog
        dsimp only [L_η]
        linarith only [hlog]
      have hL_η_ge1 : 1 ≤ L_η := hL_min_ge1.trans hL_η_gt_min.le
      have hL_η_pos : 0 < L_η := zero_lt_one.trans_le hL_η_ge1
      have habs_log : |Real.log η| = L_η := by
        have hneg : Real.log η < 0 := by
          dsimp only [L_η] at hL_η_pos
          linarith only [hL_η_pos]
        rw [abs_of_neg hneg]
      set δ_opt : ℝ := c_opt * L_η ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ))
      have hδ_opt_pos : 0 < δ_opt := mul_pos hc_opt (Real.rpow_pos_of_pos hL_η_pos _)
      have hδ_pow : δ_opt ^ (m + 1) = (2 * K_exp * Real.log C_H) / L_η := by
        dsimp only [δ_opt]
        rw [mul_pow, ← Real.rpow_natCast c_opt (m + 1),
          ← Real.rpow_natCast (L_η ^ _) (m + 1)]
        dsimp only [c_opt]
        rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hL_η_pos.le]
        have hc1 : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) = 1 :=
          one_div_mul_cancel hm1_pos.ne'
        have hc2 : -(1 : ℝ) / ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) = -1 := by
          field_simp [hm1_pos.ne']
        rw [hc1, hc2, Real.rpow_one, Real.rpow_neg_one, div_eq_mul_inv]
      have hδ_opt_le_cap : δ_opt ≤ δ_cap := by
        have h1 : (c_opt / δ_cap) ^ (m + 1) ≤ L_η :=
          (le_max_right 1 _).trans hL_η_gt_min.le
        have hpow_le : δ_opt ^ (m + 1) ≤ δ_cap ^ (m + 1) := by
          have hc_pow : c_opt ^ (m + 1) = 2 * K_exp * Real.log C_H := by
            rw [← Real.rpow_natCast c_opt (m + 1)]
            dsimp only [c_opt]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hm1_pos.ne', Real.rpow_one]
          rw [hδ_pow, ← hc_pow, div_le_iff₀ hL_η_pos]
          rw [div_pow, div_le_iff₀ (pow_pos hδ_cap (m + 1))] at h1
          linarith only [h1]
        exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) hδ_cap.le hpow_le
      set N_opt : ℕ := 2 * ⌈(2 * D_max + A_step * δ_opt) / (A_step * δ_opt)⌉₊ ^ (m + 1)
      have hN_opt_le : (N_opt : ℝ) ≤ K_exp / δ_opt ^ (m + 1) := by
        have hδ_le_DA : δ_opt ≤ D_max / A_step :=
          hδ_opt_le_cap.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hAr_le : A_step * δ_opt ≤ D_max := by
          have hm := mul_le_mul_of_nonneg_left hδ_le_DA hA_step.le
          rwa [mul_div_cancel₀ _ hA_step.ne'] at hm
        have hAr_pos : 0 < A_step * δ_opt := mul_pos hA_step hδ_opt_pos
        have hq_le : (2 * D_max + A_step * δ_opt) / (A_step * δ_opt) ≤
            3 * D_max / (A_step * δ_opt) := by
          rw [div_le_div_iff_of_pos_right hAr_pos]
          linarith only [hAr_le]
        have h1_le : 1 ≤ D_max / (A_step * δ_opt) := (one_le_div hAr_pos).mpr hAr_le
        have hceil_le : (⌈(2 * D_max + A_step * δ_opt) / (A_step * δ_opt)⌉₊ : ℝ) ≤
            4 * D_max / (A_step * δ_opt) := by
          rcases eq_or_lt_of_le (Nat.zero_le ⌈(2 * D_max + A_step * δ_opt) / (A_step * δ_opt)⌉₊)
            with h0 | hpos_c
          · rw [← h0, Nat.cast_zero]
            positivity
          · have hlt := Nat.ceil_lt_add_one (by positivity :
              0 ≤ (2 * D_max + A_step * δ_opt) / (A_step * δ_opt))
            have h34 : 3 * D_max / (A_step * δ_opt) + 1 ≤ 4 * D_max / (A_step * δ_opt) := by
              have hid : 4 * D_max / (A_step * δ_opt) - 3 * D_max / (A_step * δ_opt) =
                  D_max / (A_step * δ_opt) := by ring
              linarith only [hid, h1_le]
            linarith only [hlt, hq_le, h34]
        have hpow_c := pow_le_pow_left₀ (Nat.cast_nonneg _) hceil_le (m + 1)
        have hmul2 := mul_le_mul_of_nonneg_left hpow_c zero_le_two
        have hid_N : (2 : ℝ) * (4 * D_max / (A_step * δ_opt)) ^ (m + 1) =
            K_exp / δ_opt ^ (m + 1) := by
          dsimp only [K_exp]
          rw [div_pow, div_pow, mul_pow]
          field_simp [hA_step.ne', hδ_opt_pos.ne']
          ring
        have hN_cast : (N_opt : ℝ) =
            2 * (⌈(2 * D_max + A_step * δ_opt) / (A_step * δ_opt)⌉₊ : ℝ) ^ (m + 1) := by
          dsimp only [N_opt]
          push_cast
          rfl
        linarith only [hmul2, hid_N, hN_cast]
      have hCH_pow_le : C_H ^ N_opt ≤ Real.exp (L_η / 2) := by
        rw [← Real.rpow_natCast C_H N_opt, Real.rpow_def_of_pos hCH_pos]
        refine Real.exp_le_exp.mpr ?_
        have hm := mul_le_mul_of_nonneg_left hN_opt_le hlog_CH.le
        have hid : Real.log C_H * (K_exp / δ_opt ^ (m + 1)) = L_η / 2 := by
          rw [hδ_pow]
          field_simp [hK_exp.ne', hlog_CH.ne', hL_η_pos.ne']
        linarith only [hm, hid]
      have hCH_small : C_H ^ N_opt * (C_seed * η) ≤ (m_c0 * δ_opt) / 2 := by
        have hprod_exp : Real.exp (L_η / 2) * η = Real.exp (-(L_η / 2)) := by
          have hη_eq : η = Real.exp (-L_η) := by
            dsimp only [L_η]
            rw [neg_neg, Real.exp_log hη_pos]
          conv_lhs => rw [hη_eq]
          rw [← Real.exp_add]
          congr 1
          ring
        have hexp_split : Real.exp (-(L_η / 2)) =
            Real.exp (-(L_η / 4)) * Real.exp (-(L_η / 4)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have hlin_exp : (L_η / 4) * Real.exp (-(L_η / 4)) ≤ 1 := by
          have h1 : L_η / 4 ≤ Real.exp (L_η / 4) := by
            have ha := Real.add_one_le_exp (L_η / 4)
            linarith only [ha]
          have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(L_η / 4))).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
        have hexp_inv_le : Real.exp (-(L_η / 4)) ≤ 4 * L_η ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          have h1 : Real.exp (-(L_η / 4)) ≤ 4 / L_η := by
            rw [le_div_iff₀ hL_η_pos]
            linarith only [hlin_exp]
          have h2 : 4 / L_η ≤ 4 * L_η ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
            have hdiv : 4 / L_η = 4 * L_η ^ (-1 : ℝ) := by
              rw [Real.rpow_neg_one, div_eq_mul_inv]
            rw [hdiv]
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hL_η_ge1 ?_) (by norm_num)
            rw [neg_div, neg_le_neg_iff, div_le_one hm1_pos]
            exact hm1_ge1
          exact h1.trans h2
        have hexp_qtr : Real.exp (-(L_η / 4)) ≤ m_c0 * c_opt / (8 * C_seed) := by
          have h4_pow : Real.exp (-(L_η / 4)) ^ 4 = η := by
            rw [← Real.exp_nat_mul]
            have hid : (4 : ℕ) * -(L_η / 4) = Real.log η := by
              dsimp only [L_η]
              push_cast
              ring
            rw [hid, Real.exp_log hη_pos]
          rw [← h4_pow] at hη_lt_ε2
          exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hη_lt_ε2
        have hstep1 : C_H ^ N_opt * (C_seed * η) ≤ C_seed * Real.exp (-(L_η / 2)) := by
          have hm := mul_le_mul_of_nonneg_right hCH_pow_le (mul_nonneg hC_seed.le hη_nn)
          have hid : Real.exp (L_η / 2) * (C_seed * η) = C_seed * (Real.exp (L_η / 2) * η) := by
            ring
          rw [hid, hprod_exp] at hm
          exact hm
        have hstep2 : C_seed * Real.exp (-(L_η / 2)) ≤ (m_c0 * δ_opt) / 2 := by
          rw [hexp_split]
          have hmul_b := mul_le_mul hexp_qtr hexp_inv_le (Real.exp_pos _).le (by positivity)
          have hm := mul_le_mul_of_nonneg_left hmul_b hC_seed.le
          have hid : C_seed * ((m_c0 * c_opt / (8 * C_seed)) *
              (4 * L_η ^ (-(1 : ℝ) / ((m + 1 : ℕ) : ℝ)))) = (m_c0 * δ_opt) / 2 := by
            dsimp only [δ_opt]
            field_simp [hC_seed.ne']
            ring
          linarith only [hm, hid]
        exact hstep1.trans hstep2
      have hbd := hgap_of_δ δ_opt hδ_opt_pos hδ_opt_le_cap hCH_small
      rw [habs_log, Nat.cast_add, Nat.cast_one]
      have hid_C : 6 * δ_opt = C_out * L_η ^ (-(1 : ℝ) / ((m : ℝ) + 1)) := by
        dsimp only [C_out, δ_opt]
        push_cast
        ring
      rwa [← hid_C]

end TauCeti.PDE

end
