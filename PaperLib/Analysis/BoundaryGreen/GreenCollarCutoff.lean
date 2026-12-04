module

public import PaperLib.Analysis.BoundaryGreen.DistanceCollar
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic

import PaperLib.Analysis.EllipticPDE.DomainGeometry
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Boundary-Collar Cutoffs, Strip Volume Bounds, and Green's Identities

This module provides four foundational analytical tools on bounded `C²` domains `Ω ⊆ ℝ^N`
(`EuclideanSpace ℝ (Fin N)`, `1 ≤ N`) used in the construction and regularity theory of the
Dirichlet Green function:

1. **Interior and boundary-strip harmonic gradient bounds**:
   `TauCeti.PDE.norm_fderiv_harmonicOnNhd_le_of_norm_le` (interior gradient estimate on balls) and
   `TauCeti.PDE.IsC2Domain.exists_harmonic_grad_bound_of_eq_zero_frontier` (uniform gradient
   bound on a boundary strip `Metric.boundaryStrip Ω (δ / 2)` for harmonic functions vanishing on
   `frontier Ω`).
2. **Smooth compactly supported collar cutoffs**: `TauCeti.PDE.IsC2Domain.exists_collar_cutoff`
   constructs `C²` functions `χ_δ ∈ C_c²(Ω)` equal to `1` outside `Metric.boundaryStrip Ω δ` with
   `‖Dχ_δ‖ ≤ C_g / δ` and `|Δ χ_δ| ≤ C_Δ / δ²`.
3. **Linear boundary-strip volume bound**:
   `TauCeti.PDE.IsC2Domain.exists_measureReal_boundaryStrip_le` proves
   `volume.real (Metric.boundaryStrip Ω δ) ≤ C_s * δ` for `0 < δ ≤ δ₀` via local `C²`
   boundary-flattening charts and Jacobian determinant estimates.
4. **Green's first and second identities on bounded `C²` domains**:
   `TauCeti.PDE.IsC2Domain.integral_inner_gradient_eq_neg_integral_mul_laplacian` and
   `TauCeti.PDE.IsC2Domain.integral_mul_laplacian_eq_integral_laplacian_mul`.

## Main declarations

* `TauCeti.PDE.norm_fderiv_harmonicOnNhd_le_of_norm_le`
* `TauCeti.PDE.IsC2Domain.exists_harmonic_grad_bound_of_eq_zero_frontier`
* `TauCeti.PDE.IsC2Domain.exists_collar_cutoff`
* `TauCeti.PDE.IsC2Domain.exists_measureReal_boundaryStrip_le`
* `TauCeti.PDE.IsC2Domain.integral_inner_gradient_eq_neg_integral_mul_laplacian`
* `TauCeti.PDE.IsC2Domain.integral_mul_laplacian_eq_integral_laplacian_mul`
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Real Set Topology
open PaperLib.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 1. Interior and Boundary-Strip Harmonic Gradient Bounds -/

section HarmonicGrad

private lemma nontrivial_euclideanSpace {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- **Interior harmonic gradient estimate**: if `u : ℝ^N → ℝ` is harmonic on `ball x₀ (2 * s)`
(`0 < s`) and satisfies `|u y| ≤ M` on `ball x₀ (2 * s)`, then
`‖fderiv ℝ u x₀‖ ≤ 2 ^ N * N * M / s`. -/
theorem norm_fderiv_harmonicOnNhd_le_of_norm_le {N : ℕ}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)} {s M : ℝ}
    (hu : HarmonicOnNhd u (ball x₀ (2 * s))) (hs : 0 < s)
    (hM : ∀ y ∈ ball x₀ (2 * s), |u y| ≤ M) :
    ‖fderiv ℝ u x₀‖ ≤ 2 ^ N * N * M / s := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_ball_self (by positivity)))
  have hu_diff : DifferentiableAt ℝ u x₀ :=
    ((hu x₀ (mem_ball_self (by positivity))).1).differentiableAt two_ne_zero
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : EuclideanSpace ℝ (Fin N) := (1 / ‖v‖) • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hv_pos.ne']
  have hcb_sub : ∀ {y : EuclideanSpace ℝ (Fin N)}, y ∈ ball x₀ s →
      closedBall y s ⊆ ball x₀ (2 * s) := fun {y} hy z hz ↦ by
    rw [mem_ball] at hy ⊢; rw [mem_closedBall] at hz
    linarith [dist_triangle z y x₀]
  have hlip : ∀ t ∈ Ioo (0 : ℝ) s, |u (x₀ + t • w) - u x₀| ≤ (2 ^ N * N * M / s) * t := by
    intro t ht
    have hy_ball : x₀ + t • w ∈ ball x₀ s := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le, hw_norm, mul_one]
      exact ht.2
    have hsub : ‖u (x₀ + t • w) - u x₀‖ ≤
        2 ^ finrank ℝ (EuclideanSpace ℝ (Fin N)) * finrank ℝ (EuclideanSpace ℝ (Fin N)) *
          M * dist (x₀ + t • w) x₀ / s := by
      exact InnerProductSpace.HarmonicOnNhd.norm_sub_le_of_norm_le
        (hu.mono (hcb_sub hy_ball)) (hu.mono (hcb_sub (mem_ball_self hs)))
        (fun z hz ↦ by
          rw [Real.norm_eq_abs]
          rcases hz with hz1 | hz2
          · exact hM z (ball_subset_ball (by linarith)
              (hcb_sub hy_ball (ball_subset_closedBall hz1)))
          · exact hM z (ball_subset_ball (by linarith) hz2)) hs
    rw [finrank_euclideanSpace_fin, Real.norm_eq_abs, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg ht.1.le, hw_norm, mul_one] at hsub
    exact hsub.trans_eq (by ring)
  have hderiv : HasDerivAt (fun t : ℝ ↦ u (x₀ + t • w)) (fderiv ℝ u x₀ w) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x₀
    have hu0 : HasFDerivAt u (fderiv ℝ u x₀) (x₀ + (0 : ℝ) • w) := by
      simpa using hu_diff.hasFDerivAt
    exact hu0.comp_hasDerivAt 0 hline
  have ht_nhds : Ioo (0 : ℝ) s ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs
  have hlim_q : Tendsto (fun t : ℝ ↦ |u (x₀ + t • w) - u x₀| / t) (𝓝[>] 0)
      (𝓝 |fderiv ℝ u x₀ w|) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
    refine hslope.norm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, abs_of_pos ht, div_eq_inv_mul]
  have hbound_w : |fderiv ℝ u x₀ w| ≤ 2 ^ N * N * M / s := by
    refine le_of_tendsto hlim_q (Filter.eventually_of_mem ht_nhds fun t ht ↦ ?_)
    exact (div_le_iff₀ ht.1).mpr (hlip t ht)
  have hv_eq : v = ‖v‖ • w := by
    dsimp only [w]; rw [smul_smul, mul_one_div_cancel hv_pos.ne', one_smul]
  conv_lhs => rw [hv_eq]
  rw [Real.norm_eq_abs, map_smul, smul_eq_mul, abs_mul, abs_of_pos hv_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right hbound_w hv_pos.le

/-- **Uniform boundary-strip gradient bound**: if `v` is continuous on `closure Ω`, harmonic on
`Metric.boundaryStrip Ω δ` (`0 < δ`), and vanishes on `frontier Ω`, and satisfies the linear
boundary decay `|v x| ≤ C * Metric.boundaryDist Ω x` on `closure Ω`, then
`‖fderiv ℝ v y‖ ≤ 4 * 2 ^ N * N * C + 1` for all `y ∈ Metric.boundaryStrip Ω (δ / 2)`. -/
theorem IsC2Domain.exists_harmonic_grad_bound_of_eq_zero_frontier {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) {δ C : ℝ} (_hδ : 0 < δ)
    (hC : 0 < C) {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_harm : HarmonicOnNhd v (Metric.boundaryStrip Ω δ))
    (hlin : ∀ x ∈ closure Ω, |v x| ≤ C * Metric.boundaryDist Ω x) :
    ∃ C_g > 0, ∀ y ∈ Metric.boundaryStrip Ω (δ / 2), ‖fderiv ℝ v y‖ ≤ C_g := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  refine ⟨4 * 2 ^ N * N * C + 1, by positivity, fun y hy ↦ ?_⟩
  rcases Metric.mem_boundaryStrip_iff.mp hy with ⟨hyΩ, hyd⟩
  let d : ℝ := Metric.boundaryDist Ω y
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hΩ.isBounded
  have hd : 0 < d := Metric.boundaryDist_pos_of_isOpen hΩ.isOpen
    ⟨(|R| + 1) • EuclideanSpace.single ⟨0, hN⟩ 1, fun hmem ↦ by
      have := hR _ hmem
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
        at this
      linarith [le_abs_self R]⟩ hyΩ
  have hball_strip : ball y (2 * (d / 2)) ⊆ Metric.boundaryStrip Ω δ := by
    intro z hz
    rw [show 2 * (d / 2) = d by ring, mem_ball] at hz
    have hlip := Metric.abs_boundaryDist_sub_le Ω z y
    have hzΩ : z ∈ Ω := by
      by_contra hzΩ
      have hd0 := Metric.boundaryDist_eq_zero_of_notMem hzΩ
      linarith [(abs_le.mp hlip).1]
    refine Metric.mem_boundaryStrip_iff.mpr ⟨hzΩ, ?_⟩
    linarith [(abs_le.mp hlip).2]
  have hgrad := norm_fderiv_harmonicOnNhd_le_of_norm_le (hv_harm.mono hball_strip) (half_pos hd)
    fun z hz ↦ by
      have hzΩ : z ∈ Ω := (Metric.boundaryStrip_subset Ω δ) (hball_strip hz)
      have hlip := Metric.abs_boundaryDist_sub_le Ω z y
      rw [show 2 * (d / 2) = d by ring, mem_ball] at hz
      have hdz : Metric.boundaryDist Ω z ≤ 2 * d := by linarith [(abs_le.mp hlip).2]
      exact (hlin z (subset_closure hzΩ)).trans (mul_le_mul_of_nonneg_left hdz hC.le)
  have hrew : 2 ^ N * N * (C * (2 * d)) / (d / 2) = 4 * 2 ^ N * N * C := by
    field_simp [hd.ne']; ring
  linarith [hgrad.trans_eq hrew]

end HarmonicGrad

/-! ### 2. Smooth Compactly Supported Boundary-Collar Cutoffs -/

section CollarCutoff

/-- **Smooth boundary-collar cutoffs**: on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`), there
exist `δ₀, C_g, C_Δ > 0` such that for every `0 < δ < δ₀`, there exists `χ : ℝ^N → ℝ` of class
`C²` with compact support in `Ω`, taking values in `[0, 1]`, equal to `1` on
`Ω \ Metric.boundaryStrip Ω δ`, equal to `0` outside `Ω`, and satisfying
`‖fderiv ℝ χ x‖ ≤ C_g / δ` and `|Δ χ x| ≤ C_Δ / δ ^ 2` on `Metric.boundaryStrip Ω δ`. -/
theorem IsC2Domain.exists_collar_cutoff {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ (δ₀ C_g C_Δ : ℝ), 0 < δ₀ ∧ 0 < C_g ∧ 0 < C_Δ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < δ₀ →
        ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ Ω ∧
          (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Ω \ Metric.boundaryStrip Ω δ, χ x = 1) ∧
          (∀ x ∉ Ω, χ x = 0) ∧
          (∀ x ∈ Ω, ‖fderiv ℝ χ x‖ ≤ C_g / δ) ∧
          ∀ x ∈ Metric.boundaryStrip Ω δ,
            ‖fderiv ℝ χ x‖ ≤ C_g / δ ∧ |Δ χ x| ≤ C_Δ / δ ^ 2 := by
  classical
  obtain ⟨δ₀, W, ρ_tilde, c₁, c₂, c₃, c₄, M₀, hδ₀, hW_open, _, hcl_strip_W,
    hρ_cd, _, hc₁_pos, hc₁_le_c₂, hc₃_pos, hc₃_le_c₄, hM₀_nn, hρ_strip⟩ :=
    hΩ.exists_collarDefiningFunction
  obtain ⟨M₁₀, hM₁₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  obtain ⟨M₂₀, hM₂₀⟩ := Real.smoothTransition.exists_forall_norm_deriv_deriv_le
  let M₁ : ℝ := max M₁₀ 1
  let M₂ : ℝ := max M₂₀ 1
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_pos : 0 < M₂ := by positivity
  have hM₁ : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ M₁ := fun τ ↦
    (hM₁₀ τ).trans (le_max_left _ _)
  have hM₂ : ∀ τ, ‖deriv (deriv Real.smoothTransition) τ‖ ≤ M₂ := fun τ ↦
    (hM₂₀ τ).trans (le_max_left _ _)
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁_le_c₂
  have hc₄_pos : 0 < c₄ := hc₃_pos.trans_le hc₃_le_c₄
  let C_g : ℝ := 3 * M₁ * c₄ / c₁ + 1
  have hC_g_pos : 0 < C_g := by dsimp only [C_g]; positivity
  let C_Δ : ℝ := 9 * M₂ * c₄ ^ 2 / c₁ ^ 2 + 3 * M₁ * M₀ * δ₀ / c₁ + 1
  have hC_Δ_pos : 0 < C_Δ := by
    dsimp only [C_Δ]
    have hnn1 : 0 ≤ 9 * M₂ * c₄ ^ 2 / c₁ ^ 2 := by positivity
    have hnn2 : 0 ≤ 3 * M₁ * M₀ * δ₀ / c₁ := by positivity
    linarith
  refine ⟨δ₀, C_g, C_Δ, hδ₀, hC_g_pos, hC_Δ_pos, fun {δ} hδ hδ_lt ↦ ?_⟩
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 3 * ρ_tilde x / (c₁ * δ) - 1
  let s_fn : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ Real.smoothTransition (q x)
  let χ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦
    if x ∈ Metric.boundaryStrip Ω δ₀ then s_fn x else if x ∈ Ω then 1 else 0
  have hχ_out : ∀ x ∉ Ω, χ =ᶠ[𝓝 x] 0 := by
    intro x hx
    let r : ℝ := min (c₁ * δ / (4 * c₂)) (δ₀ / 2)
    have hr_pos : 0 < r :=
      lt_min (div_pos (mul_pos hc₁_pos hδ) (mul_pos (by norm_num) hc₂_pos)) (half_pos hδ₀)
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    by_cases hyΩ : y ∈ Ω
    · have hyd : Metric.boundaryDist Ω y < r := by
        calc Metric.boundaryDist Ω y ≤ dist y x := Metric.boundaryDist_le_dist_of_notMem hx
          _ < r := mem_ball.mp hy
      have hy₀ : y ∈ Metric.boundaryStrip Ω δ₀ :=
        Metric.mem_boundaryStrip_iff.mpr ⟨hyΩ, hyd.trans_le
          ((min_le_right _ _).trans (half_le_self hδ₀.le))⟩
      have hρ_hi := (hρ_strip y hy₀).2.1
      have hq_nonpos : q y ≤ 0 := by
        dsimp only [q]
        have hcδ_pos : 0 < c₁ * δ := by positivity
        have h1 : Metric.boundaryDist Ω y ≤ c₁ * δ / (4 * c₂) :=
          hyd.le.trans (min_le_left _ _)
        have h2 : ρ_tilde y ≤ c₁ * δ / 4 := by
          calc ρ_tilde y ≤ c₂ * Metric.boundaryDist Ω y := hρ_hi
            _ ≤ c₂ * (c₁ * δ / (4 * c₂)) := by gcongr
            _ = c₁ * δ / 4 := by field_simp
        rw [sub_nonpos, div_le_one hcδ_pos]
        linarith
      simp only [χ, hy₀, ↓reduceIte, s_fn, Pi.zero_apply]
      exact Real.smoothTransition.zero_of_nonpos hq_nonpos
    · simp only [χ, hyΩ, ↓reduceIte, Metric.mem_boundaryStrip_iff, false_and, Pi.zero_apply]
  have hχ_in : ∀ x ∈ Ω, 3 * δ / 4 < Metric.boundaryDist Ω x → χ =ᶠ[𝓝 x] 1 := by
    intro x hx hx_dist
    have hx_bd_pos : 0 < Metric.boundaryDist Ω x := by linarith
    let r : ℝ := min (δ / 12) (Metric.boundaryDist Ω x / 2)
    have hr_pos : 0 < r := by dsimp only [r]; positivity
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    have hlip := Metric.abs_boundaryDist_sub_le Ω y x
    have hy_dist : 2 * δ / 3 < Metric.boundaryDist Ω y := by
      have : dist y x < δ / 12 := (mem_ball.mp hy).trans_le (min_le_left _ _)
      linarith [(abs_le.mp hlip).1]
    have hyΩ : y ∈ Ω := by
      by_contra hyΩ
      have hd0 := Metric.boundaryDist_eq_zero_of_notMem hyΩ
      linarith
    by_cases hy₀ : y ∈ Metric.boundaryStrip Ω δ₀
    · have hρ_lo := (hρ_strip y hy₀).1
      have hq_ge : 1 ≤ q y := by
        dsimp only [q]
        have h2 : 2 * c₁ * δ / 3 ≤ ρ_tilde y := by
          calc 2 * c₁ * δ / 3 = c₁ * (2 * δ / 3) := by ring
            _ ≤ c₁ * Metric.boundaryDist Ω y := by gcongr
            _ ≤ ρ_tilde y := hρ_lo
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        linarith
      simp only [χ, hy₀, ↓reduceIte, s_fn, Pi.one_apply]
      exact Real.smoothTransition.one_of_one_le hq_ge
    · simp only [χ, hy₀, hyΩ, ↓reduceIte, Pi.one_apply]
  have hχ_strip_eq : ∀ x ∈ Metric.boundaryStrip Ω δ₀, χ =ᶠ[𝓝 x] s_fn := fun x hx ↦
    Filter.eventuallyEq_of_mem ((hΩ.isOpen.boundaryStrip δ₀).mem_nhds hx) fun y hy ↦ by
      simp only [χ, hy, ↓reduceIte]
  have hχ_cd : ContDiff ℝ 2 χ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxΩ : x ∈ Ω
    · by_cases hx₀ : x ∈ Metric.boundaryStrip Ω δ₀
      · have hs_cd : ContDiffAt ℝ 2 s_fn x :=
          Real.smoothTransition.contDiff.contDiffAt.comp x
            (((contDiffAt_const.mul (hρ_cd.contDiffAt (hW_open.mem_nhds
              (hcl_strip_W (subset_closure hx₀))))).div_const _).sub contDiffAt_const)
        exact hs_cd.congr_of_eventuallyEq (hχ_strip_eq x hx₀)
      · have hge : δ₀ ≤ Metric.boundaryDist Ω x :=
          not_lt.mp fun hlt ↦ hx₀ (Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, hlt⟩)
        exact contDiffAt_const.congr_of_eventuallyEq (hχ_in x hxΩ (by linarith))
    · exact contDiffAt_const.congr_of_eventuallyEq (hχ_out x hxΩ)
  have htsupp_sub : tsupport χ ⊆ Ω := by
    let K_in : Set (EuclideanSpace ℝ (Fin N)) :=
      {x ∈ closure Ω | c₁ * δ / (4 * c₂) ≤ Metric.boundaryDist Ω x}
    have hK_closed : IsClosed K_in :=
      isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_boundaryDist Ω))
    have hK_sub : K_in ⊆ Ω := fun x hx ↦ by
      by_contra hxΩ
      have hd0 : Metric.boundaryDist Ω x = 0 := Metric.boundaryDist_eq_zero_of_notMem hxΩ
      have hpos : 0 < c₁ * δ / (4 * c₂) := by positivity
      linarith [hx.2]
    refine (closure_minimal (fun x hx ↦ ?_) hK_closed).trans hK_sub
    by_contra hxK
    have hxΩ : x ∈ Ω := by
      by_contra hxΩ
      exact hx ((hχ_out x hxΩ).self_of_nhds)
    have hlt : Metric.boundaryDist Ω x < c₁ * δ / (4 * c₂) :=
      not_le.mp fun hle ↦ hxK ⟨subset_closure hxΩ, hle⟩
    have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ :=
      Metric.mem_boundaryStrip_iff.mpr ⟨hxΩ, hlt.trans_le (by
        calc c₁ * δ / (4 * c₂) ≤ c₂ * δ / (4 * c₂) := by gcongr
          _ = δ / 4 := by field_simp
          _ ≤ δ₀ := by linarith)⟩
    have hρ_hi := (hρ_strip x hx₀).2.1
    have hq_nonpos : q x ≤ 0 := by
      dsimp only [q]
      have hcδ_pos : 0 < c₁ * δ := by positivity
      have h2 : ρ_tilde x ≤ c₁ * δ / 4 := by
        calc ρ_tilde x ≤ c₂ * Metric.boundaryDist Ω x := hρ_hi
          _ ≤ c₂ * (c₁ * δ / (4 * c₂)) := by gcongr
          _ = c₁ * δ / 4 := by field_simp
      rw [sub_nonpos, div_le_one hcδ_pos]
      linarith
    apply hx
    simp only [χ, hx₀, ↓reduceIte, s_fn, Real.smoothTransition.zero_of_nonpos hq_nonpos]
  have hcpt : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hΩ.isCompact_closure
      ((subset_tsupport χ).trans (htsupp_sub.trans subset_closure))
  have hgrad_strip0 : ∀ x ∈ Metric.boundaryStrip Ω δ₀, ‖fderiv ℝ χ x‖ ≤ C_g / δ := by
    intro x hx₀
    obtain ⟨_, _, _, hg_hi, _⟩ := hρ_strip x hx₀
    have hρ_at : ContDiffAt ℝ 2 ρ_tilde x :=
      hρ_cd.contDiffAt (hW_open.mem_nhds (hcl_strip_W (subset_closure hx₀)))
    have hq_at : ContDiffAt ℝ 2 q x :=
      ((contDiffAt_const.mul hρ_at).div_const _).sub contDiffAt_const
    have hq_diff : DifferentiableAt ℝ q x := hq_at.differentiableAt two_ne_zero
    have hq_eq : q = fun z ↦ (3 / (c₁ * δ)) * ρ_tilde z + (-1) := funext fun z ↦ by
      dsimp only [q]; ring
    have hfd_q : fderiv ℝ q x = (3 / (c₁ * δ)) • fderiv ℝ ρ_tilde x := by
      rw [hq_eq, fderiv_add_const, fderiv_const_mul (hρ_at.differentiableAt two_ne_zero)]
    have hnorm_fq : ‖fderiv ℝ q x‖ ≤ 3 * c₄ / (c₁ * δ) := by
      rw [hfd_q, norm_smul, Real.norm_of_nonneg (by positivity), ← norm_gradient_eq_norm_fderiv]
      calc (3 / (c₁ * δ)) * ‖∇ ρ_tilde x‖ ≤ (3 / (c₁ * δ)) * c₄ := by gcongr
        _ = 3 * c₄ / (c₁ * δ) := by ring
    rw [(hχ_strip_eq x hx₀).fderiv_eq]
    have hfd_s : fderiv ℝ s_fn x =
        deriv Real.smoothTransition (q x) • fderiv ℝ q x := by
      have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (q x)) (q x) :=
        (Real.smoothTransition.contDiff.contDiffAt.differentiableAt one_ne_zero).hasDerivAt
      change fderiv ℝ (Real.smoothTransition ∘ q) x = _
      exact (hd.comp_hasFDerivAt x hq_diff.hasFDerivAt).fderiv
    rw [hfd_s, norm_smul]
    have hd1 : ‖deriv Real.smoothTransition (q x)‖ ≤ M₁ := hM₁ (q x)
    calc ‖deriv Real.smoothTransition (q x)‖ * ‖fderiv ℝ q x‖
        ≤ M₁ * (3 * c₄ / (c₁ * δ)) := mul_le_mul hd1 hnorm_fq (norm_nonneg _) hM₁_pos.le
      _ = (3 * M₁ * c₄ / c₁) / δ := by ring
      _ ≤ C_g / δ := by dsimp only [C_g]; gcongr; linarith
  refine ⟨χ, hχ_cd, hcpt, htsupp_sub, fun x ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x hxΩ ↦ ?_, fun x hx ↦ ?_⟩
  · dsimp only [χ, s_fn]
    split_ifs
    · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · have hge : δ ≤ Metric.boundaryDist Ω x := not_lt.mp fun hlt ↦ hx.2 ⟨hx.1, hlt⟩
    exact (hχ_in x hx.1 (by linarith)).self_of_nhds
  · exact (hχ_out x hx).self_of_nhds
  · by_cases hx₀ : x ∈ Metric.boundaryStrip Ω δ₀
    · exact hgrad_strip0 x hx₀
    · have hge0 : δ₀ ≤ Metric.boundaryDist Ω x := not_lt.mp fun hlt ↦ hx₀ ⟨hxΩ, hlt⟩
      have heq1 := hχ_in x hxΩ (by linarith)
      rw [heq1.fderiv_eq]
      simp [div_nonneg hC_g_pos.le hδ.le]
  · have hx₀ : x ∈ Metric.boundaryStrip Ω δ₀ := Metric.boundaryStrip_mono_right Ω hδ_lt.le hx
    refine ⟨hgrad_strip0 x hx₀, ?_⟩
    obtain ⟨_, _, _, hg_hi, hΔ_le⟩ := hρ_strip x hx₀
    have hρ_at : ContDiffAt ℝ 2 ρ_tilde x :=
      hρ_cd.contDiffAt (hW_open.mem_nhds (hcl_strip_W (subset_closure hx₀)))
    have hq_at : ContDiffAt ℝ 2 q x :=
      ((contDiffAt_const.mul hρ_at).div_const _).sub contDiffAt_const
    have hnorm_fq : ‖fderiv ℝ q x‖ ≤ 3 * c₄ / (c₁ * δ) := by
      have hq_eq : q = fun z ↦ (3 / (c₁ * δ)) * ρ_tilde z + (-1) := funext fun z ↦ by
        dsimp only [q]; ring
      have hfd_q : fderiv ℝ q x = (3 / (c₁ * δ)) • fderiv ℝ ρ_tilde x := by
        rw [hq_eq, fderiv_add_const, fderiv_const_mul (hρ_at.differentiableAt two_ne_zero)]
      rw [hfd_q, norm_smul, Real.norm_of_nonneg (by positivity), ← norm_gradient_eq_norm_fderiv]
      calc (3 / (c₁ * δ)) * ‖∇ ρ_tilde x‖ ≤ (3 / (c₁ * δ)) * c₄ := by gcongr
        _ = 3 * c₄ / (c₁ * δ) := by ring
    have heq_nhds := hχ_strip_eq x hx₀
    rw [(laplacian_congr_nhds heq_nhds).eq_of_nhds]
    have hlap_s := Real.smoothTransition.contDiff.contDiffAt.laplacian_comp hq_at
    change |Δ (Real.smoothTransition ∘ q) x| ≤ C_Δ / δ ^ 2
    rw [hlap_s]
    have hnorm_gq : ‖∇ q x‖ ≤ 3 * c₄ / (c₁ * δ) :=
      (norm_gradient_eq_norm_fderiv q x).trans_le hnorm_fq
    have hΔ_q : Δ q x = (3 / (c₁ * δ)) * Δ ρ_tilde x := by
      have hq_sub : q = ((3 / (c₁ * δ)) • ρ_tilde) - 1 := funext fun z ↦ by
        dsimp only [q]; rw [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
      have hsmul_at : ContDiffAt ℝ 2 ((3 / (c₁ * δ)) • ρ_tilde) x :=
        hρ_at.const_smul (3 / (c₁ * δ))
      have h1_at : ContDiffAt ℝ 2 (1 : EuclideanSpace ℝ (Fin N) → ℝ) x := contDiffAt_const
      have hΔ1 : Δ (1 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 :=
        congrFun (laplacian_const (c := (1 : ℝ))) x
      rw [hq_sub, hsmul_at.laplacian_sub h1_at, hΔ1,
        sub_zero, laplacian_smul _ hρ_at, smul_eq_mul]
    have hd2 : |deriv (deriv Real.smoothTransition) (q x)| ≤ M₂ := by
      simpa [Real.norm_eq_abs] using hM₂ (q x)
    have hd1 : |deriv Real.smoothTransition (q x)| ≤ M₁ := by
      simpa [Real.norm_eq_abs] using hM₁ (q x)
    generalize hqx : q x = q0 at hd1 hd2 ⊢
    have hterm1 : |deriv (deriv Real.smoothTransition) q0 * ‖∇ q x‖ ^ 2| ≤
        (9 * M₂ * c₄ ^ 2 / c₁ ^ 2) / δ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖∇ q x‖)]
      calc |deriv (deriv Real.smoothTransition) q0| * ‖∇ q x‖ ^ 2
          ≤ M₂ * (3 * c₄ / (c₁ * δ)) ^ 2 := by gcongr
        _ = (9 * M₂ * c₄ ^ 2 / c₁ ^ 2) / δ ^ 2 := by ring
    have hterm2 : |deriv Real.smoothTransition q0 * Δ q x| ≤
        (3 * M₁ * M₀ * δ₀ / c₁) / δ ^ 2 := by
      rw [abs_mul, hΔ_q, abs_mul, abs_of_pos (by positivity : 0 < 3 / (c₁ * δ))]
      calc |deriv Real.smoothTransition q0| * ((3 / (c₁ * δ)) * |Δ ρ_tilde x|)
          ≤ M₁ * ((3 / (c₁ * δ)) * M₀) := by gcongr
        _ = (3 * M₁ * M₀ / c₁) * δ / δ ^ 2 := by field_simp
        _ ≤ (3 * M₁ * M₀ / c₁) * δ₀ / δ ^ 2 := by gcongr
        _ = (3 * M₁ * M₀ * δ₀ / c₁) / δ ^ 2 := by ring
    calc |deriv (deriv Real.smoothTransition) q0 * ‖∇ q x‖ ^ 2 +
          deriv Real.smoothTransition q0 * Δ q x|
        ≤ |deriv (deriv Real.smoothTransition) q0 * ‖∇ q x‖ ^ 2| +
            |deriv Real.smoothTransition q0 * Δ q x| := abs_add_le _ _
      _ ≤ (9 * M₂ * c₄ ^ 2 / c₁ ^ 2) / δ ^ 2 + (3 * M₁ * M₀ * δ₀ / c₁) / δ ^ 2 :=
            add_le_add hterm1 hterm2
      _ ≤ C_Δ / δ ^ 2 := by
            dsimp only [C_Δ]; rw [← add_div]
            exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg δ)

end CollarCutoff

/-! ### 3. Linear Boundary-Strip Volume Bound -/

section StripVolume

/-- **Linear volume bound for boundary strips**: on any bounded `C²` domain `Ω ⊆ ℝ^N` (`1 ≤ N`),
there exist `δ₀ > 0` and `C_s > 0` such that `volume.real (Metric.boundaryStrip Ω δ) ≤ C_s * δ`
for all `0 < δ ≤ δ₀`. -/
theorem IsC2Domain.exists_measureReal_boundaryStrip_le {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω) :
    ∃ δ₀ C_s : ℝ, 0 < δ₀ ∧ 0 < C_s ∧
      ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ → volume.real (Metric.boundaryStrip Ω δ) ≤ C_s * δ := by
  classical
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hα := hΩ.isC2AlphaDomain_zero
  have hchart_ex : ∀ p : frontier Ω, ∃ (c : C2AlphaChart hN Ω 0) (r : ℝ),
      c.x₀ = p.1 ∧ 0 < r ∧ closedBall p.1 (2 * r) ⊆ c.U := by
    intro p
    obtain ⟨c, hc⟩ := exists_c2AlphaChart hα p.2
    obtain ⟨r2, hr2, hr2_sub⟩ := nhds_basis_closedBall.mem_iff.mp (c.hU.mem_nhds (hc ▸ c.hx₀U))
    have h2 : 2 * (r2 / 2) = r2 := by ring
    exact ⟨c, r2 / 2, hc, half_pos hr2, by rw [h2]; exact hr2_sub⟩
  choose chart rad hchart_x0 hrad_pos hrad_sub using hchart_ex
  let r_box : frontier Ω → ℝ := fun p ↦ (chart p).ρ / (N : ℝ)
  have hr_box_pos : ∀ p, 0 < r_box p := fun p ↦ by
    have := (chart p).hρ; positivity
  let U_patch : frontier Ω → Set (EuclideanSpace ℝ (Fin N)) := fun p ↦
    ball p.1 (rad p) ∩ (chart p).subDomain (r_box p)
  have hU_open : ∀ p, IsOpen (U_patch p) := fun p ↦
    isOpen_ball.inter ((chart p).isOpen_subDomain _)
  have hcov : frontier Ω ⊆ ⋃ p, U_patch p := fun x hx ↦ by
    have hmem := (chart ⟨x, hx⟩).mem_subDomain_self (hr_box_pos ⟨x, hx⟩)
    rw [hchart_x0 ⟨x, hx⟩] at hmem
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrad_pos ⟨x, hx⟩), hmem⟩
  obtain ⟨s, hs⟩ := hΩ.isCompact_frontier.elim_finite_subcover U_patch hU_open hcov
  obtain ⟨r_cov, hr_cov, hthick_sub⟩ :=
    hΩ.isCompact_frontier.exists_thickening_subset_open (isOpen_biUnion fun p _ ↦ hU_open p) hs
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hΩ.frontier_nonempty
    obtain ⟨p, hps, _⟩ := mem_iUnion₂.mp (hs hx₀)
    exact ⟨p, hps⟩
  let δ₀ : ℝ := min (r_cov / 2)
    (s.inf' hs_ne fun p ↦ min (rad p) (r_box p / (chart p).M))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (half_pos hr_cov) ((Finset.lt_inf'_iff hs_ne).mpr fun p _ ↦ ?_)
    have h1 : 0 < r_box p := hr_box_pos p
    have h2 : 0 < (chart p).M := by linarith [(chart p).hM]
    have h3 : 0 < rad p := hrad_pos p
    positivity
  let C_s : ℝ :=
    (∑ p ∈ s, (N.factorial : ℝ) * (chart p).M ^ N * (chart p).M * (2 * r_box p) ^ (N - 1)) + 1
  have hC_s_pos : 0 < C_s := by
    dsimp only [C_s]
    have hsum_nn : 0 ≤ ∑ p ∈ s,
        (N.factorial : ℝ) * (chart p).M ^ N * (chart p).M * (2 * r_box p) ^ (N - 1) := by
      refine Finset.sum_nonneg fun p _ ↦ ?_
      have h1 : 0 < (chart p).M := by linarith [(chart p).hM]
      have h2 : 0 < r_box p := hr_box_pos p
      positivity
    linarith
  refine ⟨δ₀, C_s, hδ₀_pos, hC_s_pos, fun {δ} hδ hδ_le ↦ ?_⟩
  have hstrip_cov :
      Metric.boundaryStrip Ω δ ⊆ ⋃ p ∈ s, (Metric.boundaryStrip Ω δ ∩ U_patch p) := by
    intro x hx
    rcases Metric.mem_boundaryStrip_iff.mp hx with ⟨hxΩ, hxd⟩
    have hinf : Metric.infDist x (frontier Ω) < r_cov := by
      rw [← Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hxΩ]
      exact hxd.trans_le (hδ_le.trans ((min_le_left _ _).trans (half_lt_self hr_cov).le))
    obtain ⟨p, hps, hxp⟩ := mem_iUnion₂.mp
      (hthick_sub ((Metric.mem_thickening_iff_infDist_lt hΩ.frontier_nonempty).mpr hinf))
    exact mem_iUnion₂.mpr ⟨p, hps, hx, hxp⟩
  have hpatch_vol : ∀ p ∈ s, volume (Metric.boundaryStrip Ω δ ∩ U_patch p) ≤
      ENNReal.ofReal
        ((N.factorial : ℝ) * (chart p).M ^ N * (chart p).M * (2 * r_box p) ^ (N - 1) * δ) := by
    intro p hps
    let c := chart p
    let rb := r_box p
    have hrb_pos : 0 < rb := hr_box_pos p
    have hcM_pos : 0 < c.M := by linarith [c.hM]
    let i₀ : Fin N := ⟨0, hN⟩
    let box_pi : Set (Fin N → ℝ) := Set.univ.pi fun j ↦
      if j = i₀ then Icc 0 (c.M * δ) else Icc (-rb) rb
    let e := (MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm
    let box_e : Set (EuclideanSpace ℝ (Fin N)) := e ⁻¹' box_pi
    have hbox_pi_meas : MeasurableSet box_pi := MeasurableSet.univ_pi fun j ↦ by
      split_ifs <;> exact measurableSet_Icc
    have hbox_e_meas : MeasurableSet box_e := hbox_pi_meas.preimage e.measurable
    have himg_sub : Metric.boundaryStrip Ω δ ∩ U_patch p ⊆ c.Ψ '' box_e := by
      intro x ⟨hx_strip, hx_rad, hx_sub⟩
      have hx_sub' : x ∈ c.subDomain rb := hx_sub
      have hx_U : x ∈ c.U := (c.subDomain_subset rb) hx_sub'
      have hx_Φ : c.Φ x ∈ ball 0 rb := (c.mapsTo_Φ_subDomain rb) hx_sub'
      obtain ⟨ξ, hξ_fr, hξ_dist⟩ :=
        isClosed_frontier.exists_infDist_eq_dist hΩ.frontier_nonempty x
      have hx_dist_ξ : dist x ξ < δ := by
        rw [← hξ_dist, ← Metric.boundaryDist_eq_infDist_frontier hΩ.ne_univ hx_strip.1]
        exact hx_strip.2
      have hδ_rad : δ ≤ rad p :=
        hδ_le.trans ((min_le_right _ _).trans ((Finset.inf'_le _ hps).trans (min_le_left _ _)))
      have hξ_U : ξ ∈ c.U := hrad_sub p (by
        rw [mem_closedBall, dist_comm]
        calc dist p.1 ξ ≤ dist p.1 x + dist x ξ := dist_triangle p.1 x ξ
          _ = dist x p.1 + dist x ξ := by rw [dist_comm]
          _ ≤ rad p + δ := add_le_add (mem_ball.mp hx_rad).le hx_dist_ξ.le
          _ ≤ 2 * rad p := by linarith)
      have hΦξ0 : c.Φ ξ i₀ = 0 :=
        (c.mem_frontier_iff_Φ_eq_zero hΩ.isOpen hξ_U).mp hξ_fr
      have hy_pos : 0 < c.Φ x i₀ := (c.hmem x hx_U).mp hx_strip.1
      have hy_hi : c.Φ x i₀ ≤ c.M * δ := by
        have hlip := c.hΦ_lip.dist_le_mul x hx_U ξ hξ_U
        rw [Real.coe_toNNReal c.M hcM_pos.le, dist_eq_norm] at hlip
        have hcoord : |c.Φ x i₀ - c.Φ ξ i₀| ≤ ‖c.Φ x - c.Φ ξ‖ :=
          PiLp.norm_apply_le (c.Φ x - c.Φ ξ) i₀
        rw [hΦξ0, sub_zero, abs_of_pos hy_pos] at hcoord
        exact hcoord.trans (hlip.trans (mul_le_mul_of_nonneg_left hx_dist_ξ.le hcM_pos.le))
      refine ⟨c.Φ x, fun j _ ↦ ?_, c.hLeft hx_U⟩
      dsimp only [e]
      split_ifs with hj
      · subst hj; exact ⟨hy_pos.le, hy_hi⟩
      · have hnorm : |c.Φ x j| < rb :=
          (PiLp.norm_apply_le (c.Φ x) j).trans_lt (mem_ball_zero_iff.mp hx_Φ)
        exact abs_le.mp hnorm.le
    have hbox_sub_ball : box_e ⊆ ball 0 (2 * c.ρ) := by
      intro y hy
      rw [mem_ball_zero_iff]
      have hδ_rb : c.M * δ ≤ rb := by
        have h1 : δ ≤ rb / c.M :=
          hδ_le.trans ((min_le_right _ _).trans ((Finset.inf'_le _ hps).trans (min_le_right _ _)))
        calc c.M * δ ≤ c.M * (rb / c.M) := by gcongr
          _ = rb := mul_div_cancel₀ _ hcM_pos.ne'
      have hcoord_sq : ∀ j : Fin N, ‖y j‖ ^ 2 ≤ rb ^ 2 := fun j ↦ by
        have hfj : y.ofLp j ∈ (if j = i₀ then Icc 0 (c.M * δ) else Icc (-rb) rb) :=
          hy j (mem_univ j)
        have habs : |y.ofLp j| ≤ rb := by
          split_ifs at hfj
          · rw [abs_of_nonneg hfj.1]; exact hfj.2.trans hδ_rb
          · exact abs_le.mpr hfj
        rw [Real.norm_eq_abs]; exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hrb_pos]; exact habs)
      have hnorm_sq : ‖y‖ ^ 2 ≤ c.ρ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ j : Fin N, ‖y j‖ ^ 2
            ≤ ∑ _j : Fin N, rb ^ 2 := Finset.sum_le_sum fun j _ ↦ hcoord_sq j
          _ = (N : ℝ) * rb ^ 2 := by simp
          _ ≤ ((N : ℝ) * rb) ^ 2 := by
              have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
              nlinarith [sq_nonneg rb]
          _ = c.ρ ^ 2 := by
              dsimp only [rb, r_box]
              rw [mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)]
      have hnorm_le : ‖y‖ ≤ c.ρ := by
        nlinarith [norm_nonneg y, c.hρ]
      linarith [c.hρ]
    have hbox_vol : volume box_e = ENNReal.ofReal (c.M * δ * (2 * rb) ^ (N - 1)) := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin N)
      have hbox_eq : box_e = ⇑(MeasurableEquiv.toLp 2 (Fin N → ℝ)).symm ⁻¹' box_pi := rfl
      rw [hbox_eq, hmp.measure_preimage hbox_pi_meas.nullMeasurableSet]
      dsimp only [box_pi]
      rw [volume_pi_pi]
      have hprod : (∏ j : Fin N, volume (if j = i₀ then Icc 0 (c.M * δ) else Icc (-rb) rb)) =
          ENNReal.ofReal (c.M * δ) * ∏ _j ∈ Finset.univ.erase i₀, ENNReal.ofReal (2 * rb) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        congr 1
        · simp [Real.volume_Icc]
        · refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          simp [hne, Real.volume_Icc, two_mul]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    have hjac := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume)
      (f := c.Ψ) (f' := fderiv ℝ c.Ψ) hbox_e_meas fun y hy ↦
        ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hbox_sub_ball hy))).differentiableAt
          two_ne_zero).hasFDerivAt.hasFDerivWithinAt
    have hdet_le : ∀ y ∈ box_e,
        ENNReal.ofReal |(fderiv ℝ c.Ψ y).det| ≤ ENNReal.ofReal ((N.factorial : ℝ) * c.M ^ N) := by
      intro y hy
      refine ENNReal.ofReal_le_ofReal ?_
      let b := EuclideanSpace.basisFun (Fin N) ℝ
      have hdet_eq : (fderiv ℝ c.Ψ y).det =
          (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ c.Ψ y).toLinearMap).det := by
        simp
      rw [hdet_eq, Matrix.det_apply]
      have hentry : ∀ i j : Fin N,
          |LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ c.Ψ y).toLinearMap i j| ≤ c.M := by
        intro i j
        have h1 : LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ c.Ψ y).toLinearMap i j =
            ((fderiv ℝ c.Ψ y) (b j)).ofLp i := by
          simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
        rw [h1]
        calc |((fderiv ℝ c.Ψ y) (b j)).ofLp i|
            = ‖((fderiv ℝ c.Ψ y) (b j)).ofLp i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(fderiv ℝ c.Ψ y) (b j)‖ := PiLp.norm_apply_le _ i
          _ ≤ ‖fderiv ℝ c.Ψ y‖ * ‖b j‖ := (fderiv ℝ c.Ψ y).le_opNorm _
          _ ≤ c.M * 1 := by
              rw [b.norm_eq_one]
              exact mul_le_mul_of_nonneg_right (c.hΨ_d1 y (hbox_sub_ball hy)) zero_le_one
          _ = c.M := mul_one _
      calc |∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
              ∏ i : Fin N, LinearMap.toMatrix b.toBasis b.toBasis
                (fderiv ℝ c.Ψ y).toLinearMap (σ i) i|
          ≤ ∑ σ : Equiv.Perm (Fin N), |Equiv.Perm.sign σ •
              ∏ i : Fin N, LinearMap.toMatrix b.toBasis b.toBasis
                (fderiv ℝ c.Ψ y).toLinearMap (σ i) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Equiv.Perm (Fin N), c.M ^ N := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            rw [Units.smul_def, zsmul_eq_mul, abs_mul]
            have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
            rw [hsign, one_mul, Finset.abs_prod]
            have hprod_le : ∀ s' : Finset (Fin N),
                ∏ i ∈ s', |LinearMap.toMatrix b.toBasis b.toBasis
                  (fderiv ℝ c.Ψ y).toLinearMap (σ i) i| ≤ ∏ _i ∈ s', c.M := by
              intro s'
              induction s' using Finset.induction_on with
              | empty => simp
              | @insert a s'' ha ih =>
                  rw [Finset.prod_insert ha, Finset.prod_insert ha]
                  exact mul_le_mul (hentry (σ a) a) ih
                    (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hcM_pos.le
            exact (hprod_le Finset.univ).trans_eq (by simp)
        _ = (N.factorial : ℝ) * c.M ^ N := by simp [Fintype.card_perm]
    calc volume (Metric.boundaryStrip Ω δ ∩ U_patch p)
        ≤ volume (c.Ψ '' box_e) := measure_mono himg_sub
      _ ≤ ∫⁻ y in box_e, ENNReal.ofReal |(fderiv ℝ c.Ψ y).det| := hjac
      _ ≤ ∫⁻ _ in box_e, ENNReal.ofReal ((N.factorial : ℝ) * c.M ^ N) :=
          setLIntegral_mono' hbox_e_meas hdet_le
      _ = ENNReal.ofReal ((N.factorial : ℝ) * c.M ^ N) * volume box_e := by simp
      _ = ENNReal.ofReal ((N.factorial : ℝ) * c.M ^ N * c.M * (2 * rb) ^ (N - 1) * δ) := by
          rw [hbox_vol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have htot : volume (Metric.boundaryStrip Ω δ) ≤ ENNReal.ofReal (C_s * δ) := by
    calc volume (Metric.boundaryStrip Ω δ)
        ≤ volume (⋃ p ∈ s, (Metric.boundaryStrip Ω δ ∩ U_patch p)) := measure_mono hstrip_cov
      _ ≤ ∑ p ∈ s, volume (Metric.boundaryStrip Ω δ ∩ U_patch p) := measure_biUnion_finset_le _ _
      _ ≤ ∑ p ∈ s, ENNReal.ofReal
            ((N.factorial : ℝ) * (chart p).M ^ N * (chart p).M * (2 * r_box p) ^ (N - 1) * δ) :=
          Finset.sum_le_sum hpatch_vol
      _ = ENNReal.ofReal
            ((∑ p ∈ s,
                (N.factorial : ℝ) * (chart p).M ^ N * (chart p).M * (2 * r_box p) ^ (N - 1)) *
              δ) := by
          rw [Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg]
          intro p _; have := (chart p).hM; have := hr_box_pos p; positivity
      _ ≤ ENNReal.ofReal (C_s * δ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C_s]; gcongr; linarith
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htot).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC_s_pos.le hδ.le))

end StripVolume

/-! ### 4. Green's First and Second Identities on Bounded `C²` Domains -/

section GreenIdentities

/-- **Green's first identity on bounded `C²` domains**: if `u, v ∈ C²(Ω)` vanish linearly near
`frontier Ω` with bounded gradient on a boundary strip and `⟪∇u, ∇v⟫`, `v Δu` are integrable on
`Ω`, then `∫ y in Ω, ⟪∇ u y, ∇ v y⟫_ℝ = -∫ y in Ω, v y * Δ u y`. -/
theorem IsC2Domain.integral_inner_gradient_eq_neg_integral_mul_laplacian {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    {δ_b C_v C_gu : ℝ} (hδ_b : 0 < δ_b) (hC_v : 0 < C_v) (hC_gu : 0 < C_gu)
    (hv_lin : ∀ y ∈ Metric.boundaryStrip Ω δ_b, |v y| ≤ C_v * Metric.boundaryDist Ω y)
    (hu_grad : ∀ y ∈ Metric.boundaryStrip Ω δ_b, ‖fderiv ℝ u y‖ ≤ C_gu)
    (hint_gv : IntegrableOn (fun y ↦ ⟪∇ u y, ∇ v y⟫_ℝ) Ω volume)
    (hint_Δ : IntegrableOn (fun y ↦ v y * Δ u y) Ω volume) :
    ∫ y in Ω, ⟪∇ u y, ∇ v y⟫_ℝ = -∫ y in Ω, v y * Δ u y := by
  obtain ⟨δ₀, C_g, _, hδ₀, hC_g, _, hcut⟩ := IsC2Domain.exists_collar_cutoff hΩ
  obtain ⟨δ_s, C_s, hδ_s, hC_s, hvol⟩ := IsC2Domain.exists_measureReal_boundaryStrip_le hΩ
  let δ_top : ℝ := min δ₀ (min (δ_b / 2) (δ_s / 2))
  have hδ_top : 0 < δ_top := lt_min hδ₀ (lt_min (half_pos hδ_b) (half_pos hδ_s))
  let δ : ℕ → ℝ := fun n ↦ δ_top / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lt_top : ∀ n, δ n < δ_top := fun n ↦ by
    dsimp [δ]; exact div_lt_self hδ_top (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ n : ℕ, ∃ χ : EuclideanSpace ℝ (Fin N) → ℝ,
      Continuous χ ∧
      (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y ∈ Ω \ Metric.boundaryStrip Ω (δ n), χ y = 1) ∧
      (∀ y ∈ Ω, ‖∇ χ y‖ ≤ C_g / δ n) ∧
      (∀ y ∈ Ω \ Metric.boundaryStrip Ω (2 * δ n), ∇ χ y = 0) ∧
      (∫ y in Ω, χ y * ⟪∇ u y, ∇ v y⟫_ℝ) +
        (∫ y in Ω, v y * ⟪∇ u y, ∇ χ y⟫_ℝ) =
        -∫ y in Ω, χ y * (v y * Δ u y) := by
    intro n
    obtain ⟨χ, hχ_cd, hχ_cpt, hχ_tsupp, hχ_rng, hχ_one, _, hχ_grad_all, _⟩ :=
      hcut (hδ_pos n) ((hδ_lt_top n).trans_le (min_le_left _ _))
    have hgrad_out : ∀ y ∈ Ω \ Metric.boundaryStrip Ω (2 * δ n), ∇ χ y = 0 := by
      intro y hy
      have hy_ge : 2 * δ n ≤ Metric.boundaryDist Ω y := not_lt.mp fun hlt ↦ hy.2 ⟨hy.1, hlt⟩
      have heq1 : χ =ᶠ[𝓝 y] 1 := by
        filter_upwards [Metric.ball_mem_nhds y (half_pos (hδ_pos n))] with z hz
        have hlip := Metric.abs_boundaryDist_sub_le Ω z y
        have hz_dist : δ n < Metric.boundaryDist Ω z := by
          have : dist z y < δ n / 2 := mem_ball.mp hz
          linarith [(abs_le.mp hlip).1, hδ_pos n]
        have hzΩ : z ∈ Ω := by
          by_contra hzΩ
          linarith [Metric.boundaryDist_eq_zero_of_notMem hzΩ, hδ_pos n]
        exact hχ_one z ⟨hzΩ, fun hs ↦ not_lt_of_ge hz_dist.le hs.2⟩
      simp [gradient, heq1.fderiv_eq]
    obtain ⟨ψ, hψ_cd, _, hψ_one, _, hψ_tsupp⟩ :=
      hχ_cpt.exists_contDiff_cutoff hΩ.isOpen hχ_tsupp
    let u_ext : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ u y * ψ y
    let w : EuclideanSpace ℝ (Fin N) → ℝ := fun y ↦ v y * χ y
    have hu_ext : ContDiff ℝ 2 u_ext :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hu_cd
        (hψ_cd.of_le (by simp)).contDiffOn hΩ.isOpen hψ_tsupp
    have hw_cd : ContDiff ℝ 2 w :=
      (ContinuousLinearMap.mul ℝ ℝ).contDiff_of_tsupport_subset_right hv_cd
        hχ_cd.contDiffOn hΩ.isOpen hχ_tsupp
    have hw_cpt : HasCompactSupport w := hχ_cpt.mul_left
    have hgreen := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
      (μ := volume) hu_ext (hw_cd.of_le (by norm_num)) hw_cpt
    have h_inner_eq : ∀ y : EuclideanSpace ℝ (Fin N), ⟪∇ u_ext y, ∇ w y⟫_ℝ =
        Ω.indicator (fun z ↦ χ z * ⟪∇ u z, ∇ v z⟫_ℝ + v z * ⟪∇ u z, ∇ χ z⟫_ℝ) y := by
      intro y
      by_cases hy : y ∈ tsupport χ
      · have hyΩ : y ∈ Ω := hχ_tsupp hy
        have hψ_nhds : ψ =ᶠ[𝓝 y] 1 :=
          mem_interior_iff_mem_nhds.mp (hψ_one hy)
        have hu_nhds : u_ext =ᶠ[𝓝 y] u := by
          filter_upwards [hψ_nhds] with z hz
          simp [u_ext, hz]
        have hu_at : ContDiffAt ℝ 2 u y := hu_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
        have hv_at : ContDiffAt ℝ 2 v y := hv_cd.contDiffAt (hΩ.isOpen.mem_nhds hyΩ)
        have hχ_at : ContDiffAt ℝ 2 χ y := hχ_cd.contDiffAt
        have hgrad_u : ∇ u_ext y = ∇ u y := by simp [gradient, hu_nhds.fderiv_eq]
        have hgrad_w : ∇ w y = χ y • ∇ v y + v y • ∇ χ y := by
          have hw_eq : w = v * χ := rfl
          have hfd : HasFDerivAt w (χ y • fderiv ℝ v y + v y • fderiv ℝ χ y) y := by
            rw [hw_eq]
            simpa [add_comm] using
              (hv_at.differentiableAt two_ne_zero).hasFDerivAt.mul
                (hχ_at.differentiableAt two_ne_zero).hasFDerivAt
          ext z
          simp [gradient, hfd.fderiv]
        rw [indicator_of_mem hyΩ, hgrad_u, hgrad_w, inner_add_right, inner_smul_right,
          inner_smul_right]
      · have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
        have hw_nhds : w =ᶠ[𝓝 y] 0 := by
          filter_upwards [hχ_nhds] with z hz
          simp [w, hz]
        have hgrad_w0 : ∇ w y = 0 := by simp [gradient, hw_nhds.fderiv_eq]
        have hgrad_χ0 : ∇ χ y = 0 := by simp [gradient, hχ_nhds.fderiv_eq]
        rw [hgrad_w0, inner_zero_right]
        by_cases hyΩ : y ∈ Ω
        · rw [indicator_of_mem hyΩ, hχ_nhds.self_of_nhds, hgrad_χ0]; simp
        · rw [indicator_of_notMem hyΩ]
    have h_lap_eq : ∀ y : EuclideanSpace ℝ (Fin N), w y * Δ u_ext y =
        Ω.indicator (fun z ↦ χ z * (v z * Δ u z)) y := by
      intro y
      by_cases hy : y ∈ tsupport χ
      · have hyΩ : y ∈ Ω := hχ_tsupp hy
        have hψ_nhds : ψ =ᶠ[𝓝 y] 1 :=
          mem_interior_iff_mem_nhds.mp (hψ_one hy)
        have hu_nhds : u_ext =ᶠ[𝓝 y] u := by
          filter_upwards [hψ_nhds] with z hz
          simp [u_ext, hz]
        rw [indicator_of_mem hyΩ, (laplacian_congr_nhds hu_nhds).self_of_nhds]
        dsimp [w]; ring
      · have hχ_nhds : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
        have hχ0 : χ y = 0 := hχ_nhds.self_of_nhds
        by_cases hyΩ : y ∈ Ω
        · rw [indicator_of_mem hyΩ]; dsimp [w]; simp [hχ0]
        · rw [indicator_of_notMem hyΩ]; dsimp [w]; simp [hχ0]
    have hint_1 : IntegrableOn (fun y ↦ χ y * ⟪∇ u y, ∇ v y⟫_ℝ) Ω volume :=
      hint_gv.bdd_mul (hχ_cd.continuous.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hχ_rng y).1]; exact (hχ_rng y).2)
    have hstrip2_sub_b : Metric.boundaryStrip Ω (2 * δ n) ⊆ Metric.boundaryStrip Ω δ_b :=
      Metric.boundaryStrip_mono_right Ω (by
        have h1 : δ n ≤ δ_b / 2 :=
          (hδ_lt_top n).le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith)
    have herr_pt : ∀ y ∈ Metric.boundaryStrip Ω (2 * δ n),
        ‖v y * ⟪∇ u y, ∇ χ y⟫_ℝ‖ ≤ 2 * C_v * C_gu * C_g := by
      intro y hy
      have hy_b : y ∈ Metric.boundaryStrip Ω δ_b := hstrip2_sub_b hy
      have hv_y : |v y| ≤ C_v * (2 * δ n) :=
        (hv_lin y hy_b).trans (mul_le_mul_of_nonneg_left hy.2.le hC_v.le)
      have hu_y : ‖∇ u y‖ ≤ C_gu := by
        rw [norm_gradient_eq_norm_fderiv]; exact hu_grad y hy_b
      have hχ_y : ‖∇ χ y‖ ≤ C_g / δ n := by
        rw [norm_gradient_eq_norm_fderiv]; exact hχ_grad_all y hy.1
      rw [Real.norm_eq_abs, abs_mul]
      calc |v y| * |⟪∇ u y, ∇ χ y⟫_ℝ|
          ≤ |v y| * (‖∇ u y‖ * ‖∇ χ y‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ (C_v * (2 * δ n)) * (C_gu * (C_g / δ n)) := by gcongr
        _ = 2 * C_v * C_gu * C_g := by field_simp [(hδ_pos n).ne']
    have hstrip2_meas : MeasurableSet (Metric.boundaryStrip Ω (2 * δ n)) :=
      (hΩ.isOpen.boundaryStrip (2 * δ n)).measurableSet
    have hstrip2_fin : volume (Metric.boundaryStrip Ω (2 * δ n)) < ⊤ :=
      (measure_mono (Metric.boundaryStrip_subset Ω (2 * δ n))).trans_lt hΩ.isBounded.measure_lt_top
    have hint_2 : IntegrableOn (fun y ↦ v y * ⟪∇ u y, ∇ χ y⟫_ℝ) Ω volume := by
      have h_ind : ∀ y ∈ Ω, v y * ⟪∇ u y, ∇ χ y⟫_ℝ =
          (Metric.boundaryStrip Ω (2 * δ n)).indicator (fun z ↦ v z * ⟪∇ u z, ∇ χ z⟫_ℝ) y := by
        intro y hy
        by_cases hy2 : y ∈ Metric.boundaryStrip Ω (2 * δ n)
        · rw [indicator_of_mem hy2]
        · rw [indicator_of_notMem hy2, hgrad_out y ⟨hy, hy2⟩, inner_zero_right, mul_zero]
      refine IntegrableOn.congr_fun ?_ (fun y hy ↦ (h_ind y hy).symm) hΩ.isOpen.measurableSet
      refine (IntegrableOn.integrable_indicator ?_ hstrip2_meas).integrableOn
      have hmeas_on : AEStronglyMeasurable (fun y ↦ v y * ⟪∇ u y, ∇ χ y⟫_ℝ)
          (volume.restrict (Metric.boundaryStrip Ω (2 * δ n))) := by
        have hgu_ext : Continuous (∇ u_ext) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            (hu_ext.continuous_fderiv two_ne_zero)
        have hgw : Continuous (∇ w) :=
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp
            (hw_cd.continuous_fderiv two_ne_zero)
        have hdiff_meas : AEStronglyMeasurable
            (fun y ↦ ⟪∇ u_ext y, ∇ w y⟫_ℝ - χ y * ⟪∇ u y, ∇ v y⟫_ℝ)
            (volume.restrict (Metric.boundaryStrip Ω (2 * δ n))) :=
          (hgu_ext.inner hgw).aestronglyMeasurable.sub
            (hint_1.mono_set (Metric.boundaryStrip_subset Ω (2 * δ n))).aestronglyMeasurable
        refine hdiff_meas.congr (ae_restrict_of_forall_mem hstrip2_meas fun y hy ↦ ?_)
        have h1 := h_inner_eq y
        rw [indicator_of_mem hy.1] at h1
        linarith
      exact (integrableOn_const hstrip2_fin.ne).mono' hmeas_on
        (ae_restrict_of_forall_mem hstrip2_meas herr_pt)
    have hint_3 : IntegrableOn (fun y ↦ χ y * (v y * Δ u y)) Ω volume :=
      hint_Δ.bdd_mul (hχ_cd.continuous.aestronglyMeasurable) (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hχ_rng y).1]; exact (hχ_rng y).2)
    have h_eq_int : (∫ y in Ω, χ y * ⟪∇ u y, ∇ v y⟫_ℝ) +
        (∫ y in Ω, v y * ⟪∇ u y, ∇ χ y⟫_ℝ) = -∫ y in Ω, χ y * (v y * Δ u y) := by
      rw [← integral_add hint_1 hint_2, ← integral_indicator hΩ.isOpen.measurableSet,
        ← integral_indicator hΩ.isOpen.measurableSet]
      have h1 : (∫ y, Ω.indicator (fun z ↦ χ z * ⟪∇ u z, ∇ v z⟫_ℝ + v z * ⟪∇ u z, ∇ χ z⟫_ℝ) y) =
          ∫ y, ⟪∇ u_ext y, ∇ w y⟫_ℝ :=
        integral_congr_ae (Eventually.of_forall fun y ↦ (h_inner_eq y).symm)
      have h2 : (∫ y, Ω.indicator (fun z ↦ χ z * (v z * Δ u z)) y) =
          ∫ y, w y * Δ u_ext y :=
        integral_congr_ae (Eventually.of_forall fun y ↦ (h_lap_eq y).symm)
      rw [h1, h2, hgreen]
    exact ⟨χ, hχ_cd.continuous, hχ_rng, hχ_one,
      fun y hy ↦ (norm_gradient_eq_norm_fderiv χ y).trans_le (hχ_grad_all y hy),
      hgrad_out, h_eq_int⟩
  choose χ hχ_cont hχ_rng hχ_one hχ_grad_all hgrad_out h_eq_int using hstep
  have hlim_gv : Tendsto (fun n ↦ ∫ y in Ω, χ n y * ⟪∇ u y, ∇ v y⟫_ℝ) atTop
      (𝓝 (∫ y in Ω, ⟪∇ u y, ∇ v y⟫_ℝ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖⟪∇ u y, ∇ v y⟫_ℝ‖)
      (Eventually.of_forall fun n ↦
        (hint_gv.bdd_mul (hχ_cont n).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hχ_rng n y).1]; exact (hχ_rng n y).2)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_rng n y).1, ← Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_rng n y).2)
      hint_gv.norm (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
    have hy_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(tendsto_order.mp hδ_tendsto).2 (Metric.boundaryDist Ω y) hy_pos] with n hn
    rw [hχ_one n y ⟨hy, fun hs ↦ not_lt_of_ge hn.le hs.2⟩, one_mul]
  have hlim_Δ : Tendsto (fun n ↦ ∫ y in Ω, χ n y * (v y * Δ u y)) atTop
      (𝓝 (∫ y in Ω, v y * Δ u y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖v y * Δ u y‖)
      (Eventually.of_forall fun n ↦
        (hint_Δ.bdd_mul (hχ_cont n).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hχ_rng n y).1]; exact (hχ_rng n y).2)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ_rng n y).1, ← Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ_rng n y).2)
      hint_Δ.norm (ae_restrict_of_forall_mem hΩ.isOpen.measurableSet fun y hy ↦ ?_)
    have hy_pos : 0 < Metric.boundaryDist Ω y :=
      Metric.boundaryDist_pos_of_isOpen hΩ.isOpen (Set.nonempty_compl.mpr hΩ.ne_univ) hy
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(tendsto_order.mp hδ_tendsto).2 (Metric.boundaryDist Ω y) hy_pos] with n hn
    rw [hχ_one n y ⟨hy, fun hs ↦ not_lt_of_ge hn.le hs.2⟩, one_mul]
  have hlim_err : Tendsto (fun n ↦ ∫ y in Ω, v y * ⟪∇ u y, ∇ (χ n) y⟫_ℝ) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using (hδ_tendsto.const_mul (4 * C_v * C_gu * C_g * C_s)))
    have hstrip2_meas : MeasurableSet (Metric.boundaryStrip Ω (2 * δ n)) :=
      (hΩ.isOpen.boundaryStrip (2 * δ n)).measurableSet
    have hstrip2_sub_b : Metric.boundaryStrip Ω (2 * δ n) ⊆ Metric.boundaryStrip Ω δ_b :=
      Metric.boundaryStrip_mono_right Ω (by
        have h1 : δ n ≤ δ_b / 2 :=
          (hδ_lt_top n).le.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith)
    have hstrip2_le_s : 2 * δ n ≤ δ_s := by
      have h1 : δ n ≤ δ_s / 2 :=
        (hδ_lt_top n).le.trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    have h_eq_strip : ∫ y in Ω, v y * ⟪∇ u y, ∇ (χ n) y⟫_ℝ =
        ∫ y in Metric.boundaryStrip Ω (2 * δ n), v y * ⟪∇ u y, ∇ (χ n) y⟫_ℝ := by
      rw [← integral_indicator hΩ.isOpen.measurableSet, ← integral_indicator hstrip2_meas]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ Ω
      · rw [indicator_of_mem hy]
        by_cases hy2 : y ∈ Metric.boundaryStrip Ω (2 * δ n)
        · rw [indicator_of_mem hy2]
        · rw [indicator_of_notMem hy2, hgrad_out n y ⟨hy, hy2⟩, inner_zero_right, mul_zero]
      · have hy2 : y ∉ Metric.boundaryStrip Ω (2 * δ n) := fun h ↦ hy h.1
        rw [indicator_of_notMem hy, indicator_of_notMem hy2]
    rw [h_eq_strip]
    calc ‖∫ y in Metric.boundaryStrip Ω (2 * δ n), v y * ⟪∇ u y, ∇ (χ n) y⟫_ℝ‖
        ≤ (2 * C_v * C_gu * C_g) * volume.real (Metric.boundaryStrip Ω (2 * δ n)) := by
          refine norm_setIntegral_le_of_norm_le_const
            ((measure_mono (Metric.boundaryStrip_subset Ω (2 * δ n))).trans_lt
              hΩ.isBounded.measure_lt_top) fun y hy ↦ ?_
          have hy_b : y ∈ Metric.boundaryStrip Ω δ_b := hstrip2_sub_b hy
          have hv_y : |v y| ≤ C_v * (2 * δ n) :=
            (hv_lin y hy_b).trans (mul_le_mul_of_nonneg_left hy.2.le hC_v.le)
          have hu_y : ‖∇ u y‖ ≤ C_gu := by
            rw [norm_gradient_eq_norm_fderiv]; exact hu_grad y hy_b
          have hχ_y : ‖∇ (χ n) y‖ ≤ C_g / δ n := hχ_grad_all n y hy.1
          rw [Real.norm_eq_abs, abs_mul]
          calc |v y| * |⟪∇ u y, ∇ (χ n) y⟫_ℝ|
              ≤ |v y| * (‖∇ u y‖ * ‖∇ (χ n) y‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ (C_v * (2 * δ n)) * (C_gu * (C_g / δ n)) := by gcongr
            _ = 2 * C_v * C_gu * C_g := by field_simp [(hδ_pos n).ne']
      _ ≤ (2 * C_v * C_gu * C_g) * (C_s * (2 * δ n)) :=
          mul_le_mul_of_nonneg_left (hvol (by linarith [hδ_pos n]) hstrip2_le_s) (by positivity)
      _ = 4 * C_v * C_gu * C_g * C_s * δ n := by ring
  simpa using tendsto_nhds_unique ((hlim_gv.add hlim_err).congr fun n ↦ h_eq_int n) hlim_Δ.neg

/-- **Green's second identity on bounded `C²` domains**: under linear boundary vanishing and
bounded gradients on a boundary strip, `∫ y in Ω, u y * Δ v y = ∫ y in Ω, v y * Δ u y`. -/
theorem IsC2Domain.integral_mul_laplacian_eq_integral_laplacian_mul {N : ℕ} {hN : 1 ≤ N}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsC2Domain hN Ω)
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_cd : ContDiffOn ℝ 2 u Ω) (hv_cd : ContDiffOn ℝ 2 v Ω)
    {δ_b C_u C_v C_gu C_gv : ℝ}
    (hδ_b : 0 < δ_b) (hC_u : 0 < C_u) (hC_v : 0 < C_v) (hC_gu : 0 < C_gu) (hC_gv : 0 < C_gv)
    (hu_lin : ∀ y ∈ Metric.boundaryStrip Ω δ_b, |u y| ≤ C_u * Metric.boundaryDist Ω y)
    (hv_lin : ∀ y ∈ Metric.boundaryStrip Ω δ_b, |v y| ≤ C_v * Metric.boundaryDist Ω y)
    (hu_grad : ∀ y ∈ Metric.boundaryStrip Ω δ_b, ‖fderiv ℝ u y‖ ≤ C_gu)
    (hv_grad : ∀ y ∈ Metric.boundaryStrip Ω δ_b, ‖fderiv ℝ v y‖ ≤ C_gv)
    (hint_gv : IntegrableOn (fun y ↦ ⟪∇ u y, ∇ v y⟫_ℝ) Ω volume)
    (hint_uΔv : IntegrableOn (fun y ↦ u y * Δ v y) Ω volume)
    (hint_vΔu : IntegrableOn (fun y ↦ v y * Δ u y) Ω volume) :
    ∫ y in Ω, u y * Δ v y = ∫ y in Ω, v y * Δ u y := by
  have hint_gv_symm : IntegrableOn (fun y ↦ ⟪∇ v y, ∇ u y⟫_ℝ) Ω volume :=
    hint_gv.congr_fun (fun y _ ↦ real_inner_comm _ _) hΩ.isOpen.measurableSet
  have h1 := IsC2Domain.integral_inner_gradient_eq_neg_integral_mul_laplacian hΩ
    hu_cd hv_cd hδ_b hC_v hC_gu hv_lin hu_grad hint_gv hint_vΔu
  have h2 := IsC2Domain.integral_inner_gradient_eq_neg_integral_mul_laplacian hΩ
    hv_cd hu_cd hδ_b hC_u hC_gv hu_lin hv_grad hint_gv_symm hint_uΔv
  have h3 : ∫ y in Ω, ⟪∇ u y, ∇ v y⟫_ℝ = ∫ y in Ω, ⟪∇ v y, ∇ u y⟫_ℝ :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun y _ ↦ real_inner_comm _ _
  linarith

end GreenIdentities

/-! ### 5. Radial Smooth Mollifiers and Approximate Identity -/

section RadialMollifier

/-- Unnormalized smooth radial bump supported in `Metric.closedBall 0 1` on `ℝ^N`. -/
def unitRadialBump (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition (2 - 2 * ‖z‖ ^ 2)

theorem contDiff_unitRadialBump (N : ℕ) : ContDiff ℝ ∞ (unitRadialBump N) := by
  change ContDiff ℝ ∞ (Real.smoothTransition ∘ fun z : EuclideanSpace ℝ (Fin N) ↦ 2 - 2 * ‖z‖ ^ 2)
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ (E := EuclideanSpace ℝ (Fin N)))))

theorem unitRadialBump_nonneg (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ unitRadialBump N z :=
  Real.smoothTransition.nonneg _

theorem unitRadialBump_le_one (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    unitRadialBump N z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem unitRadialBump_eq_one_of_norm_le_half {N : ℕ}
    {z : EuclideanSpace ℝ (Fin N)} (hz : ‖z‖ ≤ 1 / 2) :
    unitRadialBump N z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg z]

theorem unitRadialBump_eq_zero_of_one_le_norm {N : ℕ}
    {z : EuclideanSpace ℝ (Fin N)} (hz : 1 ≤ ‖z‖) :
    unitRadialBump N z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg z]

theorem tsupport_unitRadialBump_subset (N : ℕ) :
    tsupport (unitRadialBump N) ⊆ Metric.closedBall 0 1 := by
  refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hz (unitRadialBump_eq_zero_of_one_le_norm hlt.le)

theorem hasCompactSupport_unitRadialBump (N : ℕ) :
    HasCompactSupport (unitRadialBump N) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1)
    ((subset_tsupport _).trans (tsupport_unitRadialBump_subset N))

theorem unitRadialBump_eq_of_norm_eq {N : ℕ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)} (h : ‖z₁‖ = ‖z₂‖) :
    unitRadialBump N z₁ = unitRadialBump N z₂ := by
  simp [unitRadialBump, h]

theorem integral_unitRadialBump_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < ∫ z, unitRadialBump N z := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := nontrivial_euclideanSpace hN
  have hint : Integrable (unitRadialBump N) volume :=
    (contDiff_unitRadialBump N).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_unitRadialBump N)
  have hball_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ))
      (Metric.ball 0 (1 / 2)) volume := integrableOn_const measure_ball_ne_top
  have hle : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) ≤
      ∫ z, unitRadialBump N z := by
    calc volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2))
        = ∫ _ in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), (1 : ℝ) := by
          simp [Measure.real]
      _ ≤ ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2), unitRadialBump N z := by
          refine setIntegral_mono_on hball_int hint.integrableOn measurableSet_ball fun z hz ↦ ?_
          rw [unitRadialBump_eq_one_of_norm_le_half (mem_ball_zero_iff.mp hz).le]
      _ ≤ ∫ z, unitRadialBump N z :=
          setIntegral_le_integral hint (Eventually.of_forall (unitRadialBump_nonneg N))
  have hpos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (1 / 2)) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin N)) (by norm_num),
      measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin N))) (r := 1 / 2)⟩
  exact hpos.trans_le hle

/-- Normalized smooth radial mollifier `η_ε` supported in `Metric.closedBall 0 ε` on `ℝ^N`. -/
def collarMollifier (N : ℕ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (ε ^ N * ∫ t, unitRadialBump N t)⁻¹ * unitRadialBump N (ε⁻¹ • z)

theorem collarMollifier_nonneg {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin N)) : 0 ≤ collarMollifier N ε z :=
  mul_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg hε.le N)
    (integral_nonneg (unitRadialBump_nonneg N)))) (unitRadialBump_nonneg N _)

theorem collarMollifier_eq_zero_of_le_norm {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    {z : EuclideanSpace ℝ (Fin N)} (hz : ε ≤ ‖z‖) : collarMollifier N ε z = 0 := by
  dsimp only [collarMollifier]
  have hnorm : 1 ≤ ‖ε⁻¹ • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), ← div_eq_inv_mul,
      one_le_div hε]
    exact hz
  rw [unitRadialBump_eq_zero_of_one_le_norm hnorm, mul_zero]

theorem tsupport_collarMollifier_subset {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    tsupport (collarMollifier N ε) ⊆ Metric.closedBall 0 ε := by
  refine closure_minimal (fun z hz ↦ ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hz (collarMollifier_eq_zero_of_le_norm hε hlt.le)

theorem hasCompactSupport_collarMollifier {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (collarMollifier N ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (tsupport_collarMollifier_subset hε))

theorem contDiff_collarMollifier (N : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (collarMollifier N ε) :=
  contDiff_const.mul ((contDiff_unitRadialBump N).comp (contDiff_id.const_smul ε⁻¹))

theorem collarMollifier_eq_of_norm_eq {N : ℕ} (ε : ℝ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)} (h : ‖z₁‖ = ‖z₂‖) :
    collarMollifier N ε z₁ = collarMollifier N ε z₂ := by
  dsimp only [collarMollifier]
  congr 1
  exact unitRadialBump_eq_of_norm_eq (by simp [norm_smul, h])

theorem integral_collarMollifier {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∫ z, collarMollifier N ε z = 1 := by
  dsimp only [collarMollifier]
  rw [integral_const_mul, Measure.integral_comp_inv_smul volume (unitRadialBump N) ε,
    finrank_euclideanSpace_fin, abs_of_pos (pow_pos hε N), smul_eq_mul]
  have hI : 0 < ∫ t, unitRadialBump N t := integral_unitRadialBump_pos hN
  have hden : ε ^ N * ∫ t, unitRadialBump N t ≠ 0 := (mul_pos (pow_pos hε N) hI).ne'
  field_simp [hden]

theorem collarMollifier_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin N)) :
    collarMollifier N ε z ≤ (∫ t, unitRadialBump N t)⁻¹ * ε ^ (-(N : ℝ)) := by
  have hI : 0 < ∫ t, unitRadialBump N t := integral_unitRadialBump_pos hN
  dsimp only [collarMollifier]
  calc (ε ^ N * ∫ t, unitRadialBump N t)⁻¹ * unitRadialBump N (ε⁻¹ • z)
      ≤ (ε ^ N * ∫ t, unitRadialBump N t)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (unitRadialBump_le_one N _) (by positivity)
    _ = (∫ t, unitRadialBump N t)⁻¹ * ε ^ (-(N : ℝ)) := by
        rw [mul_one, mul_inv, mul_comm, Real.rpow_neg hε.le, Real.rpow_natCast]

/-- Approximate identity property of `collarMollifier`: if `f` is continuous at `x₀` and
integrable on `Metric.closedBall x₀ r₀` (`0 < r₀`), then
`∫ y, f y * collarMollifier N (ε n) (x₀ - y)` converges to `f x₀` as `ε n → 0` (`0 < ε n < r₀`). -/
theorem tendsto_integral_mul_collarMollifier {N : ℕ} (hN : 1 ≤ N)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {x₀ : EuclideanSpace ℝ (Fin N)}
    (hf_cont : ContinuousAt f x₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf_int : IntegrableOn f (Metric.closedBall x₀ r₀) volume)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lt : ∀ n, ε n < r₀)
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ y, f y * collarMollifier N (ε n) (x₀ - y)) atTop (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hf_cont (δ / 2) (half_pos hδ)
  let r : ℝ := min r₀ r₁
  have hr_pos : 0 < r := lt_min hr₀ hr₁_pos
  filter_upwards [(tendsto_order.mp hε_tendsto).2 r hr_pos] with n hn
  have hεn_lt_r₀ : ε n < r₀ := hε_lt n
  have hεn_lt_r₁ : ε n < r₁ := hn.trans_le (min_le_right _ _)
  have hrad_cont : Continuous (fun y ↦ collarMollifier N (ε n) (x₀ - y)) :=
    (contDiff_collarMollifier N (ε n)).continuous.comp (continuous_const.sub continuous_id)
  have hrad_cpt : HasCompactSupport (fun y ↦ collarMollifier N (ε n) (x₀ - y)) :=
    (hasCompactSupport_collarMollifier (hε_pos n)).comp_homeomorph (Homeomorph.subLeft x₀)
  have hint_prod : Integrable
      (fun y ↦ collarMollifier N (ε n) (x₀ - y) * (f y - f x₀)) volume := by
    have hsub_int : IntegrableOn (fun y ↦ f y - f x₀) (Metric.closedBall x₀ r₀) volume :=
      hf_int.sub (integrableOn_const (isCompact_closedBall x₀ r₀).measure_lt_top.ne)
    have hrad_sub : IntegrableOn (fun y ↦ f y - f x₀) (Metric.closedBall x₀ (ε n)) volume :=
      hsub_int.mono_set (Metric.closedBall_subset_closedBall hεn_lt_r₀.le)
    have hprod_on : IntegrableOn
        (fun y ↦ collarMollifier N (ε n) (x₀ - y) * (f y - f x₀))
        (Metric.closedBall x₀ (ε n)) volume :=
      hrad_sub.bdd_mul hrad_cont.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (collarMollifier_nonneg (hε_pos n) _)]
        exact collarMollifier_le hN (hε_pos n) _)
    rw [← integrable_indicator_iff measurableSet_closedBall] at hprod_on
    refine hprod_on.congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall x₀ (ε n)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have hgt : ε n < ‖x₀ - y‖ := by
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hy; exact hy
      dsimp only
      rw [collarMollifier_eq_zero_of_le_norm (hε_pos n) hgt.le, zero_mul]
  have hint_one : ∫ y, collarMollifier N (ε n) (x₀ - y) = 1 := by
    rw [integral_sub_left_eq_self (collarMollifier N (ε n)) volume x₀,
      integral_collarMollifier hN (hε_pos n)]
  have hdiff : (∫ y, f y * collarMollifier N (ε n) (x₀ - y)) - f x₀ =
      ∫ y, collarMollifier N (ε n) (x₀ - y) * (f y - f x₀) := by
    have h1 : Integrable (fun y ↦ collarMollifier N (ε n) (x₀ - y) * f x₀) volume :=
      (hrad_cont.integrable_of_hasCompactSupport hrad_cpt).mul_const _
    have h2 : (fun y ↦ f y * collarMollifier N (ε n) (x₀ - y)) =
        fun y ↦ collarMollifier N (ε n) (x₀ - y) * (f y - f x₀) +
          collarMollifier N (ε n) (x₀ - y) * f x₀ := funext fun y ↦ by ring
    rw [h2, integral_add hint_prod h1, integral_mul_const, hint_one, one_mul, add_sub_cancel_right]
  rw [Real.dist_eq, hdiff]
  have hle : ‖∫ y, collarMollifier N (ε n) (x₀ - y) * (f y - f x₀)‖ ≤
      ∫ y, collarMollifier N (ε n) (x₀ - y) * (δ / 2) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((hrad_cont.integrable_of_hasCompactSupport hrad_cpt).mul_const _)
      (Eventually.of_forall fun y ↦ ?_))
    dsimp only
    by_cases hy : ‖x₀ - y‖ < ε n
    · have hy_dist : dist y x₀ < r₁ := by
        rw [dist_comm, dist_eq_norm]; exact hy.trans hεn_lt_r₁
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (collarMollifier_nonneg (hε_pos n) _)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hr₁ hy_dist).le)
        (collarMollifier_nonneg (hε_pos n) _)
    · push Not at hy
      rw [collarMollifier_eq_zero_of_le_norm (hε_pos n) hy, zero_mul, norm_zero, zero_mul]
  rw [integral_mul_const, hint_one, one_mul, Real.norm_eq_abs] at hle
  linarith

end RadialMollifier

end TauCeti.PDE
