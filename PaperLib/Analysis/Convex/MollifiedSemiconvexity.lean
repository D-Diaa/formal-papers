/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Zero-Extension Lipschitz Bounds and Semiconvexity Preservation under Mollification

This module establishes domain-to-global Lipschitz extension across zero boundary values together
with Lipschitz and local semi-convexity preservation under shrinking smooth convolution:

* `LipschitzOnWith.lipschitzWith_indicator_of_continuousOn_closure`: extending an `L`-Lipschitz
  function on an open set `Ω` that is continuous on `closure Ω` and vanishes on `frontier Ω` by
  `0` outside `Ω` preserves the Lipschitz constant `L` globally.
* `Convex.lipschitzWith_convolution_shrinking`: convolving a compactly supported `L`-Lipschitz
  function with a normalized shrinking smooth bump kernel preserves global `L`-Lipschitzness.
* `Convex.convolution_convexOn_ball`: local `C`-semi-convexity of `u` on `ball y r ⊆ Ω` is
  preserved by shrinking mollification on interior sub-balls `ball x (ε₀ / 2)`.
* `Convex.laplacian_ge_of_convexOn_ball` and
  `Convex.laplacian_convolution_ge_of_isSemiConvexOn`: any `C²` function `g` with `g + (C/2)‖·‖²`
  convex on a ball satisfies `-(finrank ℝ E * C) ≤ Δ g`, and in particular the mollified function
  satisfies `-(finrank ℝ E * C) ≤ Δ (ρ_k ⋆ U)` on interior balls.
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory
  MeasureTheory.Measure Metric Set
open scoped Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Global Lipschitz extension of functions vanishing on the boundary -/

namespace LipschitzOnWith

/-- Extending an `L`-Lipschitz function on an open set `Ω` that is continuous on `closure Ω` and
vanishes on `frontier Ω` by `0` outside `Ω` yields a globally `L`-Lipschitz function. -/
theorem lipschitzWith_indicator_of_continuousOn_closure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {u : E → ℝ} {L : ℝ≥0}
    (hu_lip : LipschitzOnWith L u Ω) (hΩ : IsOpen Ω) (hu_cont : ContinuousOn u (closure Ω))
    (hu_bdry : ∀ x ∈ frontier Ω, u x = 0) :
    LipschitzWith L (Ω.indicator u) := by
  let U : E → ℝ := Ω.indicator u
  have hU_eq_closure : EqOn U u (closure Ω) := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact indicator_of_mem hxΩ u
    · have hxf : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
      dsimp only [U]
      rw [indicator_of_notMem hxΩ, hu_bdry x hxf]
  have hU_cl_lip : LipschitzOnWith L U (closure Ω) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [hU_eq_closure hx, hU_eq_closure hy]
    exact (hu_lip.closure hu_cont).dist_le_mul x hx y hy
  have h_half : ∀ x y : E, x ∈ Ω → y ∉ closure Ω → edist (U x) (U y) ≤ L * edist x y := by
    intro x y hxΩ hycl
    let γ : ℝ → E := fun t ↦ x + t • (y - x)
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' closure Ω
    have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)
    have hS_cpt : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
    have hS0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using subset_closure hxΩ⟩
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_cpt.isClosed.csSup_mem ⟨0, hS0⟩ hS_cpt.bddAbove
    have ht₀_nonneg : 0 ≤ t₀ := ht₀_mem.1.1
    have ht₀_le1 : t₀ ≤ 1 := ht₀_mem.1.2
    have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_le1 fun heq ↦ by
      have h1 : (1 : ℝ) ∈ S := heq ▸ ht₀_mem
      have hy_in : y ∈ closure Ω := by simpa [γ] using h1.2
      exact hycl hy_in
    let z : E := γ t₀
    have hz_cl : z ∈ closure Ω := ht₀_mem.2
    have hz_not_mem : z ∉ Ω := by
      intro hzΩ
      have hnh : γ ⁻¹' Ω ∈ 𝓝 t₀ := hγ_cont.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hzΩ)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.1 hnh
      let t₁ := min 1 (t₀ + δ / 2)
      have ht₁_mem : t₁ ∈ S := by
        refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩,
          subset_closure (hδ_sub ?_)⟩
        rw [mem_ball, Real.dist_eq, abs_lt]
        have hlt1 : t₀ < min 1 (t₀ + δ / 2) := lt_min ht₀_lt1 (by linarith)
        have hle2 : min 1 (t₀ + δ / 2) ≤ t₀ + δ / 2 := min_le_right _ _
        constructor <;> linarith
      have ht₁_le : t₁ ≤ t₀ := le_csSup hS_cpt.bddAbove ht₁_mem
      have ht₀_lt_t₁ : t₀ < t₁ := lt_min ht₀_lt1 (by linarith)
      linarith
    have hUz : U z = 0 := indicator_of_notMem hz_not_mem u
    have hUy : U y = 0 := indicator_of_notMem (fun hyΩ ↦ hycl (subset_closure hyΩ)) u
    have hxz : dist x z ≤ dist x y := by
      have hsub : x - z = -(t₀ • (y - x)) := by simp [z, γ]
      rw [dist_eq_norm, hsub, norm_neg, norm_smul, Real.norm_of_nonneg ht₀_nonneg,
        ← dist_eq_norm, dist_comm y x]
      exact mul_le_of_le_one_left dist_nonneg ht₀_le1
    have hUx_cl : x ∈ closure Ω := subset_closure hxΩ
    have h1 := hU_cl_lip hUx_cl hz_cl
    rw [hUy, ← hUz]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal hxz
  intro x y
  by_cases hxcl : x ∈ closure Ω
  · by_cases hycl : y ∈ closure Ω
    · exact hU_cl_lip hxcl hycl
    · by_cases hxΩ : x ∈ Ω
      · exact h_half x y hxΩ hycl
      · rw [indicator_of_notMem hxΩ, indicator_of_notMem (fun hyΩ ↦ hycl (subset_closure hyΩ))]
        simp
  · by_cases hyΩ : y ∈ Ω
    · rw [edist_comm (U x) (U y), edist_comm x y]
      exact h_half y x hyΩ hxcl
    · rw [indicator_of_notMem (fun hxΩ ↦ hxcl (subset_closure hxΩ)), indicator_of_notMem hyΩ]
      simp

end LipschitzOnWith

/-! ### 2. Lipschitz and semi-convexity bounds under shrinking mollification -/

namespace Convex

/-- Convolution with a normalized shrinking smooth bump kernel preserves global `L`-Lipschitz
continuity of any compactly supported `L`-Lipschitz function. -/
theorem lipschitzWith_convolution_shrinking {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) (k : ℕ) {f : E → ℝ} {L : ℝ≥0}
    (hf_lip : LipschitzWith L f) (hf_cpt : HasCompactSupport f) :
    LipschitzWith L
      (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] f) := by
  let b := ContDiffBump.shrinking (c := (0 : E)) hR k
  set ρ := b.normed μ
  have hρ_int : ∫ z, ρ z ∂μ = 1 := b.integral_normed
  have hρ_nn : ∀ z, 0 ≤ ρ z := b.nonneg_normed
  obtain ⟨Cρ, hCρ⟩ :=
    b.continuous_normed.bounded_above_of_compact_support (b.hasCompactSupport_normed (μ := μ))
  have hf_int : Integrable f μ := hf_lip.continuous.integrable_of_hasCompactSupport hf_cpt
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hconv_x : (ρ ⋆[lsmul ℝ ℝ, μ] f) x = ∫ z, ρ z * f (x - z) ∂μ := by
    simp [convolution_def, lsmul_apply, smul_eq_mul]
  have hconv_y : (ρ ⋆[lsmul ℝ ℝ, μ] f) y = ∫ z, ρ z * f (y - z) ∂μ := by
    simp [convolution_def, lsmul_apply, smul_eq_mul]
  have hint_x : Integrable (fun z ↦ ρ z * f (x - z)) μ :=
    (hf_int.comp_sub_left x).bdd_mul (c := Cρ) b.continuous_normed.aestronglyMeasurable
      (Filter.Eventually.of_forall hCρ)
  have hint_y : Integrable (fun z ↦ ρ z * f (y - z)) μ :=
    (hf_int.comp_sub_left y).bdd_mul (c := Cρ) b.continuous_normed.aestronglyMeasurable
      (Filter.Eventually.of_forall hCρ)
  rw [Real.dist_eq, hconv_x, hconv_y, ← integral_sub hint_x hint_y]
  have hdom : Integrable (fun z ↦ ρ z * ((L : ℝ) * dist x y)) μ :=
    b.integrable_normed.mul_const _
  change ‖∫ z, (ρ z * f (x - z) - ρ z * f (y - z)) ∂μ‖ ≤ (L : ℝ) * dist x y
  refine (norm_integral_le_of_norm_le hdom (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq ?_
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hρ_nn z), Real.norm_eq_abs, ← Real.dist_eq]
    refine mul_le_mul_of_nonneg_left ?_ (hρ_nn z)
    calc dist (f (x - z)) (f (y - z)) ≤ (L : ℝ) * dist (x - z) (y - z) :=
          hf_lip.dist_le_mul _ _
      _ = (L : ℝ) * dist x y := by simp [dist_eq_norm]
  · rw [integral_mul_const, hρ_int, one_mul]

/-- If `g` is `C²` at `x` and `w ↦ g w + (C / 2) * ‖w‖²` is convex on `ball x r`, then
`-(finrank ℝ E * C) ≤ Δ g x`. -/
theorem laplacian_ge_of_convexOn_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → ℝ} {x : E} {r C : ℝ}
    (hr : 0 < r) (hg : ContDiffAt ℝ 2 g x)
    (hconv : ConvexOn ℝ (ball x r) (fun w ↦ g w + (C / 2) * ‖w‖ ^ 2)) :
    -((Module.finrank ℝ E : ℝ) * C) ≤ Δ g x := by
  let h : E → ℝ := fun w ↦ g w + (C / 2) * ‖w‖ ^ 2
  have hh_cd : ContDiffAt ℝ 2 h x :=
    hg.add (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  have hv_nonneg : ∀ v : E, 0 ≤ fderiv ℝ (fderiv ℝ h) x v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · by_contra hneg
      push Not at hneg
      obtain ⟨U, hUx, hU_cd⟩ := hh_cd.contDiffOn (m := 2) le_rfl (by simp)
      obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.nhds_basis_ball.mem_iff.1 hUx
      have hneg_cd : ContDiffOn ℝ 2 (-h) (ball x r₁) := (hU_cd.mono hr₁U).neg
      have hfd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ (-h))) x :=
        (hh_cd.neg.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
      have hcont_eval : ContinuousAt (fun z ↦ fderiv ℝ (fderiv ℝ (-h)) z v v) x :=
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).continuous.continuousAt.comp hfd2_cont)
      have hfd_neg : fderiv ℝ (fderiv ℝ (-h)) x v v = -fderiv ℝ (fderiv ℝ h) x v v := by
        have hnh : fderiv ℝ (-h) =ᶠ[𝓝 x] -fderiv ℝ h :=
          Filter.eventually_of_mem (ball_mem_nhds x hr₁) fun z hz ↦ by
            have hd : DifferentiableAt ℝ h z :=
              ((hU_cd.mono hr₁U).differentiableOn (by norm_num) z hz).differentiableAt
                (isOpen_ball.mem_nhds hz)
            exact (hd.hasFDerivAt.neg).fderiv
        have hfd1_diff : DifferentiableAt ℝ (fderiv ℝ h) x :=
          (hh_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        rw [hnh.fderiv_eq, (hfd1_diff.hasFDerivAt.neg).fderiv]
        simp
      set c₀ : ℝ := fderiv ℝ (fderiv ℝ (-h)) x v v / 2
      have hc₀ : 0 < c₀ := by dsimp only [c₀]; rw [hfd_neg]; linarith
      obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.nhds_basis_ball.mem_iff.1
        (Filter.inter_mem (Filter.inter_mem (ball_mem_nhds x hr₁) (ball_mem_nhds x hr))
          (hcont_eval.preimage_mem_nhds
            (Ici_mem_nhds (show c₀ < fderiv ℝ (fderiv ℝ (-h)) x v v by
              change fderiv ℝ (fderiv ℝ (-h)) x v v / 2 < _; linarith))))
      let s : ℝ := (r₂ / 2) / ‖v‖
      have hs : 0 < s := div_pos (half_pos hr₂) (norm_pos_iff.2 hv)
      have hxp : x + s • v ∈ ball x r₂ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
        simp only [s]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]; exact half_lt_self hr₂
      have hxm : x - s • v ∈ ball x r₂ := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hs.le]
        simp only [s]; rw [div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]; exact half_lt_self hr₂
      have hsegp : segment ℝ x (x + s • v) ⊆ ball x r₁ :=
        ((convex_ball x r₂).segment_subset (mem_ball_self hr₂) hxp).trans
          fun z hz ↦ (hr₂_sub hz).1.1
      have hsegm : segment ℝ x (x - s • v) ⊆ ball x r₁ :=
        ((convex_ball x r₂).segment_subset (mem_ball_self hr₂) hxm).trans
          fun z hz ↦ (hr₂_sub hz).1.1
      let κ : ℝ := c₀ / ‖v‖ ^ 2
      have htp := Convex.quadratic_le_taylorRemainder_of_segment isOpen_ball hneg_cd hsegp
        (c := κ) fun z hz ↦ by
          have hz₂ : z ∈ ball x r₂ :=
            (convex_ball x r₂).segment_subset (mem_ball_self hr₂) hxp hz
          have hc_le : c₀ ≤ fderiv ℝ (fderiv ℝ (-h)) z v v := (hr₂_sub hz₂).2
          have hsub : (x + s • v) - x = s • v := add_sub_cancel_left x (s • v)
          rw [hsub, norm_smul, Real.norm_of_nonneg hs.le]
          simp only [map_smul, smul_apply, smul_eq_mul, mul_pow]
          rw [show κ * (s ^ 2 * ‖v‖ ^ 2) = s ^ 2 * c₀ by
              simp only [κ]; field_simp [norm_ne_zero_iff.2 hv]]
          have : s ^ 2 * c₀ ≤ s ^ 2 * fderiv ℝ (fderiv ℝ (-h)) z v v :=
            mul_le_mul_of_nonneg_left hc_le (sq_nonneg s)
          linarith
      have htm := Convex.quadratic_le_taylorRemainder_of_segment isOpen_ball hneg_cd hsegm
        (c := κ) fun z hz ↦ by
          have hz₂ : z ∈ ball x r₂ :=
            (convex_ball x r₂).segment_subset (mem_ball_self hr₂) hxm hz
          have hc_le : c₀ ≤ fderiv ℝ (fderiv ℝ (-h)) z v v := (hr₂_sub hz₂).2
          have hsub : (x - s • v) - x = -(s • v) := sub_sub_cancel_left x (s • v)
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
          simp only [map_neg, _root_.neg_apply, map_smul, smul_apply, smul_eq_mul,
            mul_neg, neg_neg, mul_pow]
          rw [show κ * (s ^ 2 * ‖v‖ ^ 2) = s ^ 2 * c₀ by
              simp only [κ]; field_simp [norm_ne_zero_iff.2 hv]]
          have : s ^ 2 * c₀ ≤ s ^ 2 * fderiv ℝ (fderiv ℝ (-h)) z v v :=
            mul_le_mul_of_nonneg_left hc_le (sq_nonneg s)
          linarith
      have hdx : DifferentiableAt ℝ (-h) x :=
        (hneg_cd.differentiableOn (by norm_num) x (mem_ball_self hr₁)).differentiableAt
          (ball_mem_nhds x hr₁)
      rw [hdx.hasFDerivAt.taylorRemainder_eq] at htp htm
      have hmid : (1 / 2 : ℝ) • (x + s • v) + (1 / 2 : ℝ) • (x - s • v) = x := by module
      have hcv : h ((1 / 2 : ℝ) • (x + s • v) + (1 / 2 : ℝ) • (x - s • v)) ≤
          (1 / 2 : ℝ) • h (x + s • v) + (1 / 2 : ℝ) • h (x - s • v) :=
        hconv.2 (hr₂_sub hxp).1.2 (hr₂_sub hxm).1.2 (by norm_num) (by norm_num) (by norm_num)
      rw [hmid, smul_eq_mul, smul_eq_mul] at hcv
      have hlin : fderiv ℝ (-h) x ((x + s • v) - x) + fderiv ℝ (-h) x ((x - s • v) - x) = 0 := by
        rw [add_sub_cancel_left, sub_sub_cancel_left, map_neg, add_neg_cancel]
      have hκ : 0 < κ := div_pos hc₀ (sq_pos_of_pos (norm_pos_iff.2 hv))
      have hnormp : 0 < κ / 2 * ‖(x + s • v) - x‖ ^ 2 + κ / 2 * ‖(x - s • v) - x‖ ^ 2 := by
        have hpos1 : 0 < ‖(x + s • v) - x‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
          exact mul_pos hs (norm_pos_iff.2 hv)
        positivity
      have hsum : κ / 2 * ‖(x + s • v) - x‖ ^ 2 + κ / 2 * ‖(x - s • v) - x‖ ^ 2 ≤
          2 * h x - h (x + s • v) - h (x - s • v) := by
        have hp : (-h) (x + s • v) = -h (x + s • v) := rfl
        have hm : (-h) (x - s • v) = -h (x - s • v) := rfl
        have hx0 : (-h) x = -h x := rfl
        linarith
      linarith
  have hh_lap : 0 ≤ Δ h x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
    exact Finset.sum_nonneg fun i _ ↦ hv_nonneg (stdOrthonormalBasis ℝ E i)
  have hadd_lap := TauCeti.laplacian_add_const_smul_norm_sq (C / 2) hg
  simp only [smul_eq_mul] at hadd_lap
  have h_eq : (fun y : E ↦ g y + (C / 2) * ‖y‖ ^ 2) = h := rfl
  rw [h_eq] at hadd_lap
  linarith

/-- If `u` is `C`-semi-convex on `ball y r ⊆ Ω`, `U` agrees with `u` on `Ω` and is integrable,
and `ρ_k` is supported inside radius `R / (k + 1) < ε₀ / 2` with `ε₀ ≤ r / 2`, then
`w ↦ (ρ_k ⋆ U)(w) + (C / 2) * ‖w‖²` is convex on `ball x (ε₀ / 2)` for every
`x ∈ ball y (r / 2)`. -/
theorem convolution_convexOn_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) (k : ℕ)
    {Ω : Set E} {u U : E → ℝ} {y x : E} {r C ε₀ : ℝ}
    (hrad : R / ((k : ℝ) + 1) < ε₀ / 2)
    (hx : x ∈ ball y (r / 2)) (hball_Ω : ball y r ⊆ Ω)
    (hsemi : TauCeti.IsSemiConvexOn C (ball y r) u)
    (hU_eq : ∀ w ∈ Ω, U w = u w) (hU_int : Integrable U μ)
    (hdist_eps : ε₀ ≤ r / 2) :
    ConvexOn ℝ (ball x (ε₀ / 2))
      (fun w ↦ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] U) w +
        (C / 2) * ‖w‖ ^ 2) := by
  let b := ContDiffBump.shrinking (c := (0 : E)) hR k
  set ρ := b.normed μ
  have hρ_int : ∫ z, ρ z ∂μ = 1 := b.integral_normed
  have hρ_nn : ∀ z, 0 ≤ ρ z := b.nonneg_normed
  obtain ⟨Mρ, hMρ⟩ :=
    b.continuous_normed.bounded_above_of_compact_support (b.hasCompactSupport_normed (μ := μ))
  have hconv_sub : ConvexOn ℝ (ball y r) (fun w ↦ u w + (C / 2) * ‖w‖ ^ 2) :=
    (TauCeti.isSemiConvexOn_iff_convexOn isOpen_ball (convex_ball y r)).1 hsemi
  refine ⟨convex_ball x (ε₀ / 2), fun w₁ hw₁ w₂ hw₂ a b₀ ha hb₀ hab ↦ ?_⟩
  have hmem_ball : ∀ w ∈ ball x (ε₀ / 2), ∀ z ∈ tsupport ρ, w - z ∈ ball y r := by
    intro w hw z hz
    rw [b.tsupport_normed_eq, ContDiffBump.rOut_shrinking] at hz
    have hz_norm : ‖z‖ ≤ R / ((k : ℝ) + 1) := by simpa [mem_closedBall, dist_zero_right] using hz
    have hzk : ‖z‖ < ε₀ / 2 := hz_norm.trans_lt hrad
    rw [mem_ball, dist_eq_norm]
    calc ‖w - z - y‖ = ‖(w - x) + (x - y) - z‖ := by congr 1; abel
      _ ≤ ‖w - x‖ + ‖x - y‖ + ‖z‖ := by
          calc ‖(w - x) + (x - y) - z‖ ≤ ‖(w - x) + (x - y)‖ + ‖z‖ := norm_sub_le _ _
            _ ≤ ‖w - x‖ + ‖x - y‖ + ‖z‖ := by gcongr; exact norm_add_le _ _
      _ < ε₀ / 2 + r / 2 + ε₀ / 2 := by
          have hwx : ‖w - x‖ < ε₀ / 2 := by simpa [mem_ball, dist_eq_norm] using hw
          have hxy : ‖x - y‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hx
          linarith
      _ ≤ r := by linarith
  have hconv_eval : ∀ w, (ρ ⋆[lsmul ℝ ℝ, μ] U) w + (C / 2) * ‖w‖ ^ 2 =
      ∫ z, ρ z * (U (w - z) + (C / 2) * ‖w‖ ^ 2) ∂μ := fun w ↦ by
    have h1 : (ρ ⋆[lsmul ℝ ℝ, μ] U) w = ∫ z, ρ z * U (w - z) ∂μ := by
      simp [convolution_def, lsmul_apply, smul_eq_mul]
    have h2 : (C / 2) * ‖w‖ ^ 2 = ∫ z, ρ z * ((C / 2) * ‖w‖ ^ 2) ∂μ := by
      rw [integral_mul_const, hρ_int, one_mul]
    have hi1 : Integrable (fun z ↦ ρ z * U (w - z)) μ :=
      (hU_int.comp_sub_left w).bdd_mul (c := Mρ) b.continuous_normed.aestronglyMeasurable
        (Filter.Eventually.of_forall hMρ)
    have hi2 : Integrable (fun z ↦ ρ z * ((C / 2) * ‖w‖ ^ 2)) μ :=
      b.integrable_normed.mul_const _
    rw [h1]
    conv_lhs => rhs; rw [h2]
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  simp only [smul_eq_mul]
  rw [hconv_eval (a • w₁ + b₀ • w₂), hconv_eval w₁, hconv_eval w₂]
  have hi_pt : ∀ w, Integrable (fun z ↦ ρ z * (U (w - z) + (C / 2) * ‖w‖ ^ 2)) μ := fun w ↦ by
    have hi1 : Integrable (fun z ↦ ρ z * U (w - z)) μ :=
      (hU_int.comp_sub_left w).bdd_mul (c := Mρ) b.continuous_normed.aestronglyMeasurable
        (Filter.Eventually.of_forall hMρ)
    have hi2 : Integrable (fun z ↦ ρ z * ((C / 2) * ‖w‖ ^ 2)) μ :=
      b.integrable_normed.mul_const _
    exact (hi1.add hi2).congr (Filter.Eventually.of_forall fun z ↦ by simp; ring)
  have hcomb_int : Integrable (fun z ↦
      a * (ρ z * (U (w₁ - z) + (C / 2) * ‖w₁‖ ^ 2)) +
        b₀ * (ρ z * (U (w₂ - z) + (C / 2) * ‖w₂‖ ^ 2))) μ :=
    ((hi_pt w₁).const_mul a).add ((hi_pt w₂).const_mul b₀)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hi_pt w₁).const_mul a)
    ((hi_pt w₂).const_mul b₀)]
  refine integral_mono (hi_pt _) hcomb_int fun z ↦ ?_
  by_cases hz : z ∈ tsupport ρ
  · have h1 := hmem_ball w₁ hw₁ z hz
    have h2 := hmem_ball w₂ hw₂ z hz
    have hcv := hconv_sub.2 h1 h2 ha hb₀ hab
    have hcomb_z : a • (w₁ - z) + b₀ • (w₂ - z) = (a • w₁ + b₀ • w₂) - z := by
      calc a • (w₁ - z) + b₀ • (w₂ - z) = (a • w₁ + b₀ • w₂) - (a + b₀) • z := by module
        _ = (a • w₁ + b₀ • w₂) - z := by rw [hab, one_smul]
    have hnorm_id : ‖(a • w₁ + b₀ • w₂) - z‖ ^ 2 - ‖a • w₁ + b₀ • w₂‖ ^ 2 =
        a * (‖w₁ - z‖ ^ 2 - ‖w₁‖ ^ 2) + b₀ * (‖w₂ - z‖ ^ 2 - ‖w₂‖ ^ 2) := by
      have hid : ∀ w : E, ‖w - z‖ ^ 2 - ‖w‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪w, z⟫_ℝ := fun w ↦ by
        rw [norm_sub_sq_real]; ring
      rw [hid, hid, hid, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hlin_z : a * ‖z‖ ^ 2 + b₀ * ‖z‖ ^ 2 = ‖z‖ ^ 2 := by rw [← add_mul, hab, one_mul]
      linarith
    have hC_id := congrArg (fun t ↦ (C / 2) * t) hnorm_id
    have hc_mem : a • (w₁ - z) + b₀ • (w₂ - z) ∈ ball y r := (convex_ball y r) h1 h2 ha hb₀ hab
    rw [hcomb_z] at hc_mem hcv
    rw [hU_eq _ (hball_Ω h1), hU_eq _ (hball_Ω h2), hU_eq _ (hball_Ω hc_mem)]
    simp only [smul_eq_mul] at hcv
    have hineq : u ((a • w₁ + b₀ • w₂) - z) + (C / 2) * ‖a • w₁ + b₀ • w₂‖ ^ 2 ≤
        a * (u (w₁ - z) + (C / 2) * ‖w₁‖ ^ 2) + b₀ * (u (w₂ - z) + (C / 2) * ‖w₂‖ ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hineq (hρ_nn z)
    linarith
  · have hρ0 : ρ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [hρ0]

/-- Combined Laplacian lower bound for shrinking mollifications of a locally `C`-semi-convex
function: if `u` is `C`-semi-convex on `ball y r ⊆ Ω`, `U` agrees with `u` on `Ω` and is
integrable, and `R / (k + 1) < ε₀ / 2` with `ε₀ ≤ r / 2`, then at every `x ∈ ball y (r / 2)`,
`-(finrank ℝ E * C) ≤ Δ (ρ_k ⋆ U) x`. -/
theorem laplacian_convolution_ge_of_isSemiConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ} (hR : 0 < R) (k : ℕ)
    {Ω : Set E} {u U : E → ℝ} {y x : E} {r C ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hrad : R / ((k : ℝ) + 1) < ε₀ / 2)
    (hx : x ∈ ball y (r / 2)) (hball_Ω : ball y r ⊆ Ω)
    (hsemi : TauCeti.IsSemiConvexOn C (ball y r) u)
    (hU_eq : ∀ w ∈ Ω, U w = u w) (hU_int : Integrable U μ)
    (hdist_eps : ε₀ ≤ r / 2) :
    -((Module.finrank ℝ E : ℝ) * C) ≤
      Δ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] U) x := by
  have hg_cd : ContDiff ℝ 2
      (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] U) :=
    (ContDiffBump.shrinking (c := (0 : E)) hR k).hasCompactSupport_normed.contDiff_convolution_left
      (lsmul ℝ ℝ) (ContDiffBump.shrinking (c := (0 : E)) hR k).contDiff_normed
      hU_int.locallyIntegrable
  exact laplacian_ge_of_convexOn_ball (half_pos hε₀) hg_cd.contDiffAt
    (convolution_convexOn_ball hR k hrad hx hball_Ω hsemi hU_eq hU_int hdist_eps)

end Convex

end
