/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.PairwiseConditionalGradient.ActiveSet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Blended Pairwise Conditional Gradient (BPCG) Convergence under Localized Smoothness and Growth

Localized smoothness descent, closed-sublevel step-segment invariance bootstrap, active-support
drop-versus-contraction dichotomy, global exponential linear convergence `O(exp (-c * t))` of
exact-line-search Blended Pairwise Conditional Gradient (BPCG) trajectories, unconditional linear
convergence for polyhedral least squares, and non-strongly-convex / quartic sharpness witnesses.

Built on `PaperLib.Optimization.FirstOrder.PairwiseConditionalGradient.ActiveSet`.

## Main definitions

* `PaperLib.Optimization.bpcgGoodSteps`: indices `k ∈ Finset.range t` achieving `(1 - ρ)`
  geometric contraction in a BPCG trajectory.

## Main results

* `PaperLib.Optimization.HasLipschitzGradOn.apply_le_add_inner_add_div_norm_sq`,
  `PaperLib.Optimization.HasLipschitzGradOn.add_inner_le_of_convexOn`,
  `PaperLib.Optimization.HasLipschitzGradOn.mem_sublevel_of_le_min_step`: localized smoothness
  descent, first-order supporting inequality, and closed open-domain sublevel step-segment
  invariance.
* `PaperLib.Optimization.bpcg_one_step_dichotomy`: drop-versus-contraction one-step dichotomy under
  localized `L`-smoothness and `μ`-quadratic growth.
* `PaperLib.Optimization.le_two_mul_card_bpcgGoodSteps`,
  `PaperLib.Optimization.bpcg_sub_le_pow_of_hasLipschitzGradOn`,
  `PaperLib.Optimization.bpcg_sub_le_exp_of_hasLipschitzGradOn`,
  `PaperLib.Optimization.exists_bpcg_linear_convergence_of_hasLipschitzGradOn`,
  `PaperLib.Optimization.exists_bpcg_linear_convergence_of_sublevel`: active-support drop-step
  counting and explicit / existential linear convergence on convex subsets and closed open-domain
  sublevel sets.
* `PaperLib.Optimization.exists_hasQuadraticGrowthOn_leastSquaresObj_convexHull`,
  `PaperLib.Optimization.exists_bpcg_linear_convergence_leastSquaresObj`: unconditional quadratic
  growth and linear convergence for polyhedral least squares.
* `PaperLib.Optimization.not_hasQuadraticGrowthOn_quartic_Icc`: quartic sharpness counterexample
  on `[-1, 1]` (together with a private non-strongly-convex planar simplex witness).

## References

* M. Frank and P. Wolfe, *An algorithm for quadratic programming*, Naval Research Logistics
  Quarterly **3** (1956), no. 1–2, 95–110, `doi:10.1002/nav.3800030109`.
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
* A. Beck, *First-Order Methods in Optimization*, MOS-SIAM Series on Optimization, Society for
  Industrial and Applied Mathematics, 2017, `doi:10.1137/1.9781611974997`.
* Y. Nesterov, *Lectures on Convex Optimization*, Springer Optimization and Its Applications,
  Springer, 2018, `doi:10.1007/978-3-319-91578-4`.
-/

public section

noncomputable section

open Filter Metric Set
open scoped RealInnerProductSpace Topology Pointwise

namespace PaperLib.Optimization

/-! ### 4. Localized Smoothness Descent, Sublevel Bootstrap, and One-Step Dichotomy -/

section SmoothDescentAndDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace HasLipschitzGradOn

/-- **Localized Descent Lemma:** if `(f, grad)` has `L`-Lipschitz gradient on a convex set `C₀`,
then `f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2` for all `x, y ∈ C₀`. -/
theorem apply_le_add_inner_add_div_norm_sq {L : ℝ} {f : E → ℝ} {grad : E → E} {C₀ : Set E}
    (h : HasLipschitzGradOn L f grad C₀) (hC : Convex ℝ C₀) {x y : E}
    (hx : x ∈ C₀) (hy : y ∈ C₀) :
    f y ≤ f x + ⟪grad x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ f (γ t) - f x - t * ⟪grad x, y - x⟫ - L / 2 * t ^ 2 * ‖y - x‖ ^ 2
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C₀ := fun t ht ↦ by
    have hcomb : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [hcomb]
    exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt ψ (⟪grad (γ t) - grad x, y - x⟫ - L * t * ‖y - x‖ ^ 2) t := fun t ht ↦ by
    have hγd : HasDerivAt γ (y - x) t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hfγ : HasDerivAt (fun s ↦ f (γ s)) (⟪grad (γ t), y - x⟫) t := by
      simpa [Function.comp_def] using (h.hasFDerivAt (hγ_mem t ht)).comp_hasDerivAt t hγd
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪grad x, y - x⟫) ⟪grad x, y - x⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪grad x, y - x⟫
    have hquad : HasDerivAt (fun s : ℝ ↦ L / 2 * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert (hsq.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2) using 1
      ring
    convert ((hfγ.sub_const (f x)).sub hlin).sub hquad using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn ψ (Icc (0 : ℝ) 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t ht ↦ ?_
    have htIcc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    have hlip : ‖grad (γ t) - grad x‖ ≤ L * ‖γ t - x‖ := h.grad_lip (hγ_mem t htIcc) hx
    have hdist : ‖γ t - x‖ = t * ‖y - x‖ := by
      simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htIcc.1]
    have hcs : ⟪grad (γ t) - grad x, y - x⟫ ≤ ‖grad (γ t) - grad x‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hmul : ‖grad (γ t) - grad x‖ * ‖y - x‖ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right (hdist ▸ hlip) (norm_nonneg _)
    linarith [show (L * (t * ‖y - x‖)) * ‖y - x‖ = L * t * ‖y - x‖ ^ 2 by ring]
  have h10 := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hψ0 : ψ 0 = 0 := by simp [ψ, γ]
  have hψ1 : ψ 1 = f y - f x - ⟪grad x, y - x⟫ - L / 2 * ‖y - x‖ ^ 2 := by simp [ψ, γ]
  linarith

/-- First-order supporting hyperplane inequality on `C₀`: if `f` is convex on `C₀` and
`HasFDerivAt f (innerSL ℝ (grad x)) x` at `x ∈ C₀`, then
`f x + ⟪grad x, y - x⟫ ≤ f y` for all `y ∈ C₀`. -/
theorem add_inner_le_of_convexOn {L : ℝ} {f : E → ℝ} {grad : E → E} {C₀ : Set E}
    (h : HasLipschitzGradOn L f grad C₀) (hf_conv : ConvexOn ℝ C₀ f) {x y : E}
    (hx : x ∈ C₀) (hy : y ∈ C₀) :
    f x + ⟪grad x, y - x⟫ ≤ f y := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (γ t)) ⟪grad x, y - x⟫ 0 := by
    have hγd : HasDerivAt γ (y - x) 0 := by
      simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hf0 : HasFDerivAt f (innerSL ℝ (grad x)) (γ 0) := by
      simpa [γ] using h.hasFDerivAt hx
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hγd
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (γ t) - f x)) (𝓝[>] 0) (𝓝 ⟪grad x, y - x⟫) := by
    have ht := hderiv.tendsto_slope_zero_right
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp [γ, smul_eq_mul]
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (γ t) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcomb : γ t = (1 - t) • x + t • y := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    have hcv := hf_conv.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [← hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    have hsub : f (γ t) - f x ≤ t * (f y - f x) := by linarith
    calc t⁻¹ * (f (γ t) - f x) ≤ t⁻¹ * (t * (f y - f x)) :=
          mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr ht.1.le)
      _ = f y - f x := by field_simp [ht.1.ne']
  linarith [le_of_tendsto hslope hbound]

/-- **Closed-sublevel segment bootstrap:** if `C₀ = {z ∈ P ∩ U | f z ≤ M}` is closed and convex
with `U` open and `P` convex, `(f, grad)` has `L`-Lipschitz gradient on `C₀` (`L > 0`), `x ∈ C₀`,
`x - γMax • dir ∈ P` (`γMax > 0`), and `0 < ⟪grad x, dir⟫`, then the step segment
`x - β • dir` stays inside `C₀` for all `β ∈ [0, min γMax (⟪grad x, dir⟫ / (L * ‖dir‖ ^ 2))]`. -/
theorem mem_sublevel_of_le_min_step {L : ℝ} {f : E → ℝ} {grad : E → E} {P U : Set E} {M : ℝ}
    (hL : 0 < L) (hP : Convex ℝ P) (hU : IsOpen U)
    (hC_closed : IsClosed {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ M})
    (hC_conv : Convex ℝ {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ M})
    (hsmooth : HasLipschitzGradOn L f grad {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ M})
    {x dir : E} (hx : x ∈ {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ M})
    {γMax : ℝ} (hγMax : 0 < γMax) (hend : x - γMax • dir ∈ P)
    (hslope : 0 < ⟪grad x, dir⟫) :
    ∀ β ∈ Icc (0 : ℝ) (min γMax (⟪grad x, dir⟫ / (L * ‖dir‖ ^ 2))),
      x - β • dir ∈ {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ M} := by
  let C₀ : Set E := {z : E | z ∈ P ∧ z ∈ U ∧ f z ≤ M}
  have hdir_ne : dir ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hslope; exact lt_irrefl 0 hslope
  have hdir_sq_pos : 0 < ‖dir‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdir_ne)
  let γOpt : ℝ := ⟪grad x, dir⟫ / (L * ‖dir‖ ^ 2)
  have hγOpt_pos : 0 < γOpt := div_pos hslope (mul_pos hL hdir_sq_pos)
  let γBar : ℝ := min γMax γOpt
  have hγBar_pos : 0 < γBar := lt_min hγMax hγOpt_pos
  have hP_seg : ∀ τ ∈ Icc (0 : ℝ) γBar, x - τ • dir ∈ P := fun τ hτ ↦ by
    have hτ_le_max : τ ≤ γMax := hτ.2.trans (min_le_left _ _)
    have hcomb : x - τ • dir = (1 - τ / γMax) • x + (τ / γMax) • (x - γMax • dir) := by
      rw [smul_sub, sub_smul, one_smul, smul_smul, div_mul_cancel₀ _ hγMax.ne']
      abel
    rw [hcomb]
    exact hP hx.1 hend (sub_nonneg.mpr ((div_le_one hγMax).mpr hτ_le_max))
      (div_nonneg hτ.1 hγMax.le) (sub_add_cancel 1 _)
  let I : Set ℝ := {β ∈ Icc (0 : ℝ) γBar | ∀ τ ∈ Icc (0 : ℝ) β, x - τ • dir ∈ C₀}
  have h0I : (0 : ℝ) ∈ I := ⟨⟨le_rfl, hγBar_pos.le⟩, fun τ hτ ↦ by
    have hτ0 : τ = 0 := le_antisymm hτ.2 hτ.1
    simpa [hτ0, C₀] using hx⟩
  have hIbdd : BddAbove I := ⟨γBar, fun _ hβ ↦ hβ.1.2⟩
  let βStar : ℝ := sSup I
  have hβStar_nonneg : 0 ≤ βStar := le_csSup hIbdd h0I
  have hβStar_le : βStar ≤ γBar := csSup_le ⟨0, h0I⟩ fun _ hβ ↦ hβ.1.2
  have hcont_line : Continuous (fun τ : ℝ ↦ x - τ • dir) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hβStar_mem : βStar ∈ I := by
    refine ⟨⟨hβStar_nonneg, hβStar_le⟩, fun τ hτ ↦ ?_⟩
    rcases hτ.2.eq_or_lt with rfl | hτ_lt
    · have hmem_clos : βStar ∈ closure I := csSup_mem_closure ⟨0, h0I⟩ hIbdd
      have hmap_mem : x - βStar • dir ∈ closure ((fun b ↦ x - b • dir) '' I) :=
        image_closure_subset_closure_image hcont_line (mem_image_of_mem _ hmem_clos)
      have himg_sub : (fun b ↦ x - b • dir) '' I ⊆ C₀ := by
        rintro _ ⟨b, hbI, rfl⟩
        exact hbI.2 b ⟨hbI.1.1, le_rfl⟩
      exact hC_closed.closure_subset_iff.mpr himg_sub hmap_mem
    · obtain ⟨b, hbI, hτb⟩ := exists_lt_of_lt_csSup ⟨0, h0I⟩ hτ_lt
      exact hbI.2 τ ⟨hτ.1, hτb.le⟩
  have hβStar_eq : βStar = γBar := by
    by_contra hne
    have hlt : βStar < γBar := lt_of_le_of_ne hβStar_le hne
    have hxβ : x - βStar • dir ∈ C₀ := hβStar_mem.2 βStar ⟨hβStar_nonneg, le_rfl⟩
    have hderiv_at :
        HasDerivAt (fun τ : ℝ ↦ f (x - τ • dir)) (-⟪grad (x - βStar • dir), dir⟫) βStar := by
      have hld : HasDerivAt (fun τ : ℝ ↦ x - τ • dir) (-dir) βStar := by
        simpa using ((hasDerivAt_id βStar).smul_const dir).const_sub x
      simpa [Function.comp_def, inner_neg_right] using
        (hsmooth.hasFDerivAt hxβ).comp_hasDerivAt βStar hld
    have hU_ev : ∀ᶠ τ in 𝓝[>] βStar, x - τ • dir ∈ U := by
      have hnhds : (fun τ : ℝ ↦ x - τ • dir) ⁻¹' U ∈ 𝓝 βStar :=
        hcont_line.continuousAt.preimage_mem_nhds (hU.mem_nhds hxβ.2.1)
      exact Filter.Eventually.filter_mono nhdsWithin_le_nhds hnhds
    have hf_ev : ∀ᶠ τ in 𝓝[>] βStar, f (x - τ • dir) ≤ M := by
      rcases hβStar_nonneg.eq_or_lt with h0 | hpos
      · rw [← h0] at hderiv_at ⊢
        have hlt_slope : -⟪grad (x - (0 : ℝ) • dir), dir⟫ < 0 := by
          simpa using hslope
        have hgrad_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
            t⁻¹ * (f (x - t • dir) - f (x - (0 : ℝ) • dir)) < 0 := by
          have ht := (hderiv_at.tendsto_slope_zero_right).eventually (eventually_lt_nhds hlt_slope)
          filter_upwards [ht] with t ht_val
          simpa [smul_eq_mul] using ht_val
        filter_upwards [hgrad_ev, self_mem_nhdsWithin] with τ hτ (hτpos : 0 < τ)
        have hsub_neg : f (x - τ • dir) - f (x - (0 : ℝ) • dir) < 0 := by
          have hmul := mul_lt_mul_of_pos_left hτ hτpos
          rwa [mul_zero, ← mul_assoc, mul_inv_cancel₀ hτpos.ne', one_mul] at hmul
        have hfx : f (x - (0 : ℝ) • dir) ≤ M := by simpa using hx.2.2
        linarith
      · have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq hC_conv hx hxβ
        have hstep : f (x - βStar • dir) < f x := by
          have hx_sub : (x - βStar • dir) - x = -βStar • dir := by
            rw [neg_smul]; abel
          rw [hx_sub, inner_smul_right, norm_smul, norm_neg,
            Real.norm_of_nonneg hpos.le, mul_pow] at hdesc
          have hβ_lt_opt : βStar < γOpt := hlt.trans_le (min_le_right _ _)
          have h1 : βStar * (L * ‖dir‖ ^ 2) < ⟪grad x, dir⟫ :=
            (lt_div_iff₀ (mul_pos hL hdir_sq_pos)).mp hβ_lt_opt
          have hlin : L / 2 * (βStar ^ 2 * ‖dir‖ ^ 2) < βStar * ⟪grad x, dir⟫ := by nlinarith
          have hdesc' : f (x - βStar • dir) ≤
              f x + (-(βStar * ⟪grad x, dir⟫)) + L / 2 * (βStar ^ 2 * ‖dir‖ ^ 2) := by
            linarith
          linarith [hdesc', hlin]
        have hlt_step : f (x - βStar • dir) < M := hstep.trans_le hx.2.2
        have hev : ∀ᶠ τ in 𝓝 βStar, f (x - τ • dir) < M :=
          hderiv_at.continuousAt.eventually (Iio_mem_nhds hlt_step)
        exact (hev.mono fun _ h ↦ h.le).filter_mono nhdsWithin_le_nhds
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhdsWithin_iff.mp (hU_ev.and hf_ev)
    let βNext : ℝ := min γBar (βStar + δ / 2)
    have hβNext_gt : βStar < βNext := lt_min hlt (by linarith)
    have hβNext_Icc : βNext ∈ Icc (0 : ℝ) γBar :=
      ⟨hβStar_nonneg.trans hβNext_gt.le, min_le_left _ _⟩
    have hβNext_mem : βNext ∈ I := by
      refine ⟨hβNext_Icc, fun τ hτ ↦ ?_⟩
      by_cases hτ_le : τ ≤ βStar
      · exact hβStar_mem.2 τ ⟨hτ.1, hτ_le⟩
      · have hτ_gt : βStar < τ := not_le.mp hτ_le
        have hτ_dist : dist τ βStar < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ_gt)]
          have := hτ.2.trans (min_le_right _ _)
          linarith
        have hτ_ev := hδ_ball ⟨hτ_dist, hτ_gt⟩
        exact ⟨hP_seg τ ⟨hτ.1, hτ.2.trans hβNext_Icc.2⟩, hτ_ev.1, hτ_ev.2⟩
    exact absurd (le_csSup hIbdd hβNext_mem) (not_le.mpr hβNext_gt)
  intro β hβ
  have hβ_le : β ≤ βStar := hβStar_eq ▸ hβ.2
  exact hβStar_mem.2 β ⟨hβ.1, hβ_le⟩

end HasLipschitzGradOn

/-- **One-step BPCG drop-versus-contraction dichotomy.** On a convex subset `C₀ ⊆ convexHull ℝ V`
where `f` is convex, `(f, grad)` has `L`-Lipschitz gradient (`L > 0`), and `f` satisfies
`μ`-quadratic growth (`μ > 0`), every exact-line-search BPCG step `(d, d')` on `D_dom` with
`d.point ∈ C₀`, `d'.point ∈ C₀`, and segment invariance along the active step direction on
`[0, min γ_max (⟪grad d.point, dir⟫ / (L * ‖dir‖ ^ 2))]` either is a strict-support drop step
(`d'.support.card + 1 ≤ d.support.card ∧ f d'.point ≤ f d.point`) or achieves the geometric
contraction `f d'.point - f xStar ≤ (1 - ρ) * (f d.point - f xStar)` with `d'.support.card ≤
d.support.card + 1`, where `ρ = min (1 / 2) (μ * δ ^ 2 / (4 * L * D ^ 2))`. -/
theorem bpcg_one_step_dichotomy {V : Finset E} {C₀ D_dom : Set E} {f : E → ℝ} {grad : E → E}
    {L μ D δ : ℝ} (hL : 0 < L) (hD_pos : 0 < D) (hδ_pos : 0 < δ)
    (hC₀_sub : C₀ ⊆ convexHull ℝ (V : Set E)) (hf_conv : ConvexOn ℝ C₀ f)
    (hsmooth : HasLipschitzGradOn L f grad C₀) (hqg : HasQuadraticGrowthOn f C₀ μ)
    (hD : ∀ u ∈ V, ∀ v ∈ V, ‖u - v‖ ≤ D)
    (hδ : ∀ (d : VertexDecomposition V) {y g a s w : E},
      y ∈ convexHull ℝ (V : Set E) → 0 ≤ ⟪g, d.point - y⟫ → IsBPCGTriple d g a s w →
      δ * ⟪g, d.point - y⟫ ≤ ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫)
    {d d' : VertexDecomposition V} (hstep : IsBPCGStepOn D_dom f grad d d')
    (hd : d.point ∈ C₀) (hd' : d'.point ∈ C₀)
    (hseg_pw : ∀ (a s w : E), IsBPCGTriple d (grad d.point) a s w →
      ⟪grad d.point, d.point - w⟫ ≤ ⟪grad d.point, a - s⟫ →
      0 < ⟪grad d.point, a - s⟫ →
      ∀ β ∈ Icc (0 : ℝ) (min (d.weight a) (⟪grad d.point, a - s⟫ / (L * ‖a - s‖ ^ 2))),
        d.point - β • (a - s) ∈ C₀ ∩ D_dom)
    (hseg_fw : ∀ (a s w : E), IsBPCGTriple d (grad d.point) a s w →
      ⟪grad d.point, a - s⟫ < ⟪grad d.point, d.point - w⟫ →
      0 < ⟪grad d.point, d.point - w⟫ →
      ∀ β ∈ Icc (0 : ℝ) (min 1 (⟪grad d.point, d.point - w⟫ / (L * ‖d.point - w‖ ^ 2))),
        d.point - β • (d.point - w) ∈ C₀ ∩ D_dom)
    {xStar : E} (hxStar : xStar ∈ C₀) (hxStar_min : ∀ y ∈ C₀, f xStar ≤ f y) :
    let ρ := min (1 / 2 : ℝ) (μ * δ ^ 2 / (4 * L * D ^ 2))
    (d'.support.card + 1 ≤ d.support.card ∧ f d'.point ≤ f d.point) ∨
      (d'.support.card ≤ d.support.card + 1 ∧
        f d'.point - f xStar ≤ (1 - ρ) * (f d.point - f xStar)) := by
  intro ρ
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (div_pos (mul_pos hqg.pos (sq_pos_of_pos hδ_pos))
    (mul_pos (mul_pos (by norm_num) hL) (sq_pos_of_pos hD_pos)))
  have hρ_le : ρ ≤ 1 / 2 := min_le_left _ _
  have hmono : f d'.point ≤ f d.point := hstep.apply_le
  have hcard : d'.support.card ≤ d.support.card + 1 := hstep.card_support_le_succ
  by_cases hopt : f d.point ≤ f xStar
  · refine Or.inr ⟨hcard, ?_⟩
    have h1 : f d'.point - f xStar ≤ 0 := by linarith
    have h2 : 0 ≤ (1 - ρ) * (f d.point - f xStar) := by
      have hdiff0 : f d.point - f xStar = 0 :=
        le_antisymm (by linarith) (by linarith [hxStar_min d.point hd])
      rw [hdiff0, mul_zero]
    linarith [h1, h2]
  · push Not at hopt
    obtain ⟨xBar, hxBar_mem, hxBar_min, hgrowth⟩ := hqg.exists_isMinOn hd
    have hgap_pos : 0 < f d.point - f xStar := sub_pos.mpr hopt
    have hfx_eq : f xBar = f xStar :=
      le_antisymm (hxBar_min xStar hxStar) (hxStar_min xBar hxBar_mem)
    have hgrowth_star : μ / 2 * ‖d.point - xBar‖ ^ 2 ≤ f d.point - f xStar := by
      linarith
    have hsupp : f d.point - f xBar ≤ ⟪grad d.point, d.point - xBar⟫ := by
      have h1 := hsmooth.add_inner_le_of_convexOn hf_conv hd hxBar_mem
      have hneg : ⟪grad d.point, xBar - d.point⟫ = -⟪grad d.point, d.point - xBar⟫ := by
        rw [← inner_neg_right, neg_sub]
      linarith
    have hgap_le_inner : f d.point - f xStar ≤ ⟪grad d.point, d.point - xBar⟫ := by
      linarith
    have hinner_nonneg : 0 ≤ ⟪grad d.point, d.point - xBar⟫ := hgap_pos.le.trans hgap_le_inner
    rw [isBPCGStepOn_def] at hstep
    rcases hstep with ⟨hdD, hd'D, a, s, w, htrip, ha, hs, hw, hbranch⟩
    have hscal := hδ d (hC₀_sub hxBar_mem) hinner_nonneg htrip
    have hdir_pos : 0 < ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ := by
      by_contra hle
      push Not at hle
      have hprod_le : ‖d.point - xBar‖ * ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hle
      have hmul_pos : 0 < δ * ⟪grad d.point, d.point - xBar⟫ :=
        mul_pos hδ_pos (lt_of_lt_of_le hgap_pos hgap_le_inner)
      linarith
    have hdir_ne : bpcgDir d (grad d.point) a s w ≠ 0 := by
      intro h0; rw [h0, inner_zero_right] at hdir_pos; exact lt_irrefl 0 hdir_pos
    have hdir_norm_pos : 0 < ‖bpcgDir d (grad d.point) a s w‖ := norm_pos_iff.mpr hdir_ne
    have hdir_norm_le : ‖bpcgDir d (grad d.point) a s w‖ ≤ D := htrip.norm_bpcgDir_le hD
    have hsq_scal :
        (δ * (f d.point - f xStar)) ^ 2 ≤
          (‖d.point - xBar‖ * ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hδ_pos.le hgap_pos.le)
        ((mul_le_mul_of_nonneg_left hgap_le_inner hδ_pos.le).trans hscal) 2
    have hgrad_dir_sq :
        μ * δ ^ 2 / 2 * (f d.point - f xStar) ≤
          ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 := by
      have hmul : μ / 2 * (δ ^ 2 * (f d.point - f xStar) ^ 2) ≤
          (f d.point - f xStar) * ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 := by
        calc μ / 2 * (δ ^ 2 * (f d.point - f xStar) ^ 2)
            = μ / 2 * (δ * (f d.point - f xStar)) ^ 2 := by ring
          _ ≤ μ / 2 * (‖d.point - xBar‖ * ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_scal (by linarith [hqg.pos])
          _ = (μ / 2 * ‖d.point - xBar‖ ^ 2) *
                ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 := by ring
          _ ≤ (f d.point - f xStar) * ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 :=
              mul_le_mul_of_nonneg_right hgrowth_star (sq_nonneg _)
      have hdiv : μ * δ ^ 2 / 2 * (f d.point - f xStar) ≤
          ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 := by
        refine (le_of_mul_le_mul_left ?_ hgap_pos)
        linarith [show (f d.point - f xStar) * (μ * δ ^ 2 / 2 * (f d.point - f xStar)) =
          μ / 2 * (δ ^ 2 * (f d.point - f xStar) ^ 2) by ring]
      exact hdiv
    have hρ_bound :
        ρ * (f d.point - f xStar) ≤
          ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 /
            (2 * L * ‖bpcgDir d (grad d.point) a s w‖ ^ 2) := by
      have hden1 : 0 < 2 * L * ‖bpcgDir d (grad d.point) a s w‖ ^ 2 := by positivity
      have hden2 : 2 * L * ‖bpcgDir d (grad d.point) a s w‖ ^ 2 ≤ 2 * L * D ^ 2 := by
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdir_norm_le 2
        nlinarith
      have h1 : μ * δ ^ 2 / (4 * L * D ^ 2) * (f d.point - f xStar) ≤
          ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 / (2 * L * D ^ 2) := by
        have hdiv := div_le_div_of_nonneg_right hgrad_dir_sq (by positivity : 0 ≤ 2 * L * D ^ 2)
        linarith [show μ * δ ^ 2 / 2 * (f d.point - f xStar) / (2 * L * D ^ 2) =
            μ * δ ^ 2 / (4 * L * D ^ 2) * (f d.point - f xStar) by ring]
      have h2 : ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 / (2 * L * D ^ 2) ≤
          ⟪grad d.point, bpcgDir d (grad d.point) a s w⟫ ^ 2 /
            (2 * L * ‖bpcgDir d (grad d.point) a s w‖ ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hden1 hden2
      have h3 : ρ * (f d.point - f xStar) ≤ μ * δ ^ 2 / (4 * L * D ^ 2) * (f d.point - f xStar) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hgap_pos.le
      linarith
    have hno_overshoot :
        ∀ {dir : E} {γMax γ : ℝ},
          dir = bpcgDir d (grad d.point) a s w →
          0 < γMax → γ ∈ Icc (0 : ℝ) γMax → d'.point = d.point - γ • dir →
          (∀ β ∈ Icc (0 : ℝ) γMax, d.point - β • dir ∈ D_dom → f d'.point ≤ f (d.point - β • dir)) →
          (∀ β ∈ Icc (0 : ℝ) (min γMax (⟪grad d.point, dir⟫ / (L * ‖dir‖ ^ 2))),
            d.point - β • dir ∈ C₀ ∩ D_dom) →
          γMax < ⟪grad d.point, dir⟫ / (L * ‖dir‖ ^ 2) → γ = γMax := by
      intro dir γMax γ hdir_eq _hγMax hγIcc hd'_eq hmin hseg hopt_gt
      by_contra hne
      have hγ_lt : γ < γMax := lt_of_le_of_ne hγIcc.2 hne
      have hmin_eq : min γMax (⟪grad d.point, dir⟫ / (L * ‖dir‖ ^ 2)) = γMax :=
        min_eq_left hopt_gt.le
      have hseg' : ∀ β ∈ Icc (0 : ℝ) γMax, d.point - β • dir ∈ C₀ ∩ D_dom := by
        simpa [hmin_eq] using hseg
      have hslope_le : ⟪grad d'.point, dir⟫ ≤ 0 := by
        have hderiv :
            HasDerivAt (fun t : ℝ ↦ f (d'.point - t • dir)) (-⟪grad d'.point, dir⟫) 0 := by
          have hld : HasDerivAt (fun t : ℝ ↦ d'.point - t • dir) (-dir) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_sub d'.point
          have hf0 : HasFDerivAt f (innerSL ℝ (grad d'.point)) (d'.point - (0 : ℝ) • dir) := by
            simpa using hsmooth.hasFDerivAt hd'
          simpa [Function.comp_def, inner_neg_right] using hf0.comp_hasDerivAt (0 : ℝ) hld
        have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (d'.point - t • dir) - f d'.point))
            (𝓝[>] 0) (𝓝 (-⟪grad d'.point, dir⟫)) := by
          have ht := hderiv.tendsto_slope_zero_right
          refine ht.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t _
          simp [smul_eq_mul]
        have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0,
            0 ≤ t⁻¹ * (f (d'.point - t • dir) - f d'.point) := by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hγ_lt)] with t ht
          have hγt_mem : γ + t ∈ Icc (0 : ℝ) γMax :=
            ⟨add_nonneg hγIcc.1 ht.1.le, by linarith [ht.2]⟩
          have hsub_eq : d'.point - t • dir = d.point - (γ + t) • dir := by
            rw [hd'_eq, add_smul]; abel
          have hD : d.point - (γ + t) • dir ∈ D_dom := (hseg' (γ + t) hγt_mem).2
          have hge := hmin (γ + t) hγt_mem hD
          rw [← hsub_eq] at hge
          exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr hge)
        linarith [ge_of_tendsto hlim hnonneg]
      have hlip := hsmooth.grad_lip hd hd'
      have hdist : d.point - d'.point = γ • dir := by rw [hd'_eq]; abel
      have hgrad_le : ⟪grad d.point, dir⟫ ≤ γ * (L * ‖dir‖ ^ 2) := by
        have hcs : ⟪grad d.point - grad d'.point, dir⟫ ≤ ‖grad d.point - grad d'.point‖ * ‖dir‖ :=
          real_inner_le_norm _ _
        have hnorm : ‖grad d.point - grad d'.point‖ ≤ L * (γ * ‖dir‖) := by
          simpa [hdist, norm_smul, Real.norm_of_nonneg hγIcc.1] using hlip
        have hmul := mul_le_mul_of_nonneg_right hnorm (norm_nonneg dir)
        have hin : ⟪grad d.point, dir⟫ =
            ⟪grad d'.point, dir⟫ + ⟪grad d.point - grad d'.point, dir⟫ := by
          rw [inner_sub_left]; ring
        nlinarith [show L * (γ * ‖dir‖) * ‖dir‖ = γ * (L * ‖dir‖ ^ 2) by ring]
      have hdir_sq_pos' : 0 < L * ‖dir‖ ^ 2 := by
        rw [hdir_eq]; exact mul_pos hL (sq_pos_of_pos hdir_norm_pos)
      have hopt_le_γ : ⟪grad d.point, dir⟫ / (L * ‖dir‖ ^ 2) ≤ γ :=
        (div_le_iff₀ hdir_sq_pos').mpr hgrad_le
      linarith
    rcases hbranch with ⟨hpw, γ, hγIcc, rfl, hmin⟩ | ⟨hfw, γ, hγIcc, rfl, hmin⟩
    · have hdir_eq : a - s = bpcgDir d (grad d.point) a s w := by simp [bpcgDir_def, hpw]
      have has_pos : 0 < ⟪grad d.point, a - s⟫ := by rwa [hdir_eq]
      have ha_pos : 0 < d.weight a := (VertexDecomposition.mem_support_iff.mp ha).2
      have hane : a ≠ s := by
        intro heq; rw [heq, sub_self, inner_zero_right] at has_pos; exact lt_irrefl 0 has_pos
      let γOpt : ℝ := ⟪grad d.point, a - s⟫ / (L * ‖a - s‖ ^ 2)
      by_cases hle_max : γOpt ≤ d.weight a
      · refine Or.inr ⟨hcard, ?_⟩
        have hγOpt_mem : γOpt ∈ Icc (0 : ℝ) (min (d.weight a) γOpt) :=
          ⟨div_nonneg has_pos.le (by positivity), le_min hle_max le_rfl⟩
        have hseg_mem := hseg_pw a s w htrip hpw has_pos γOpt hγOpt_mem
        have hγOpt_Icc : γOpt ∈ Icc (0 : ℝ) (d.weight a) := ⟨hγOpt_mem.1, hle_max⟩
        have hopt_le := hmin γOpt hγOpt_Icc hseg_mem.2
        have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq hqg.convex hd hseg_mem.1
        have hx_sub : (d.point - γOpt • (a - s)) - d.point = -γOpt • (a - s) := by
          rw [neg_smul]; abel
        rw [hx_sub, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg hγOpt_mem.1,
          mul_pow] at hdesc
        have hquad_desc : f (d.point - γOpt • (a - s)) ≤
            f d.point - γOpt * ⟪grad d.point, a - s⟫ + L / 2 * (γOpt ^ 2 * ‖a - s‖ ^ 2) := by
          linarith
        have hdir_sq_pos' : 0 < ‖a - s‖ ^ 2 := by
          rw [hdir_eq]; exact sq_pos_of_pos hdir_norm_pos
        have hquad :
            -(γOpt * ⟪grad d.point, a - s⟫) + L / 2 * (γOpt ^ 2 * ‖a - s‖ ^ 2) =
              -(⟪grad d.point, a - s⟫ ^ 2 / (2 * L * ‖a - s‖ ^ 2)) := by
          dsimp only [γOpt]; field_simp [hL.ne', hdir_sq_pos'.ne']; ring
        have hdec : f (d.pairwiseUpdate ha hs hγIcc).point ≤
            f d.point - ⟪grad d.point, a - s⟫ ^ 2 / (2 * L * ‖a - s‖ ^ 2) := by
          linarith [hquad_desc]
        rw [hdir_eq] at hdec
        linarith
      · push Not at hle_max
        have hdrop : γ = d.weight a := hno_overshoot hdir_eq ha_pos hγIcc
          (d.point_pairwiseUpdate ha hs hγIcc) hmin (hseg_pw a s w htrip hpw has_pos) hle_max
        exact Or.inl ⟨d.card_support_pairwiseUpdate_drop ha hs hγIcc hane hdrop, hmono⟩
    · have hdir_eq : d.point - w = bpcgDir d (grad d.point) a s w := by
        simp [bpcgDir_def, not_le.mpr hfw]
      have hfw_pos : 0 < ⟪grad d.point, d.point - w⟫ := by rwa [hdir_eq]
      let γOpt : ℝ := ⟪grad d.point, d.point - w⟫ / (L * ‖d.point - w‖ ^ 2)
      refine Or.inr ⟨hcard, ?_⟩
      by_cases hle_one : γOpt ≤ 1
      · have hγOpt_mem : γOpt ∈ Icc (0 : ℝ) (min 1 γOpt) :=
          ⟨div_nonneg hfw_pos.le (by positivity), le_min hle_one le_rfl⟩
        have hseg_mem := hseg_fw a s w htrip hfw hfw_pos γOpt hγOpt_mem
        have hopt_le := hmin γOpt ⟨hγOpt_mem.1, hle_one⟩ hseg_mem.2
        have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq hqg.convex hd hseg_mem.1
        have hx_sub : (d.point - γOpt • (d.point - w)) - d.point = -γOpt • (d.point - w) := by
          rw [neg_smul]; abel
        rw [hx_sub, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg hγOpt_mem.1,
          mul_pow] at hdesc
        have hquad_desc : f (d.point - γOpt • (d.point - w)) ≤
            f d.point - γOpt * ⟪grad d.point, d.point - w⟫ +
              L / 2 * (γOpt ^ 2 * ‖d.point - w‖ ^ 2) := by
          linarith
        have hdir_sq_pos' : 0 < ‖d.point - w‖ ^ 2 := by
          rw [hdir_eq]; exact sq_pos_of_pos hdir_norm_pos
        have hquad :
            -(γOpt * ⟪grad d.point, d.point - w⟫) + L / 2 * (γOpt ^ 2 * ‖d.point - w‖ ^ 2) =
              -(⟪grad d.point, d.point - w⟫ ^ 2 / (2 * L * ‖d.point - w‖ ^ 2)) := by
          dsimp only [γOpt]; field_simp [hL.ne', hdir_sq_pos'.ne']; ring
        have hdec : f (d.fwUpdate hw hγIcc).point ≤
            f d.point - ⟪grad d.point, d.point - w⟫ ^ 2 / (2 * L * ‖d.point - w‖ ^ 2) := by
          linarith [hquad_desc]
        rw [hdir_eq] at hdec
        linarith
      · push Not at hle_one
        have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) (min 1 γOpt) := ⟨zero_le_one, le_min le_rfl hle_one.le⟩
        have hseg_mem := hseg_fw a s w htrip hfw hfw_pos 1 h1_mem
        have hopt_le := hmin 1 (right_mem_Icc.mpr zero_le_one) hseg_mem.2
        have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq hqg.convex hd hseg_mem.1
        have hx_sub : (d.point - (1 : ℝ) • (d.point - w)) - d.point = -(d.point - w) := by
          rw [one_smul]; abel
        rw [hx_sub, inner_neg_right, norm_neg] at hdesc
        have hdir_sq_pos' : 0 < ‖d.point - w‖ ^ 2 := by
          rw [hdir_eq]; exact sq_pos_of_pos hdir_norm_pos
        have hL_lt : L * ‖d.point - w‖ ^ 2 < ⟪grad d.point, d.point - w⟫ :=
          (one_lt_div (mul_pos hL hdir_sq_pos')).mp hle_one
        have hgap_fw : f d.point - f xStar ≤ ⟪grad d.point, d.point - w⟫ := by
          have hw_le_bar : ⟪grad d.point, w⟫ ≤ ⟪grad d.point, xBar⟫ := by
            obtain ⟨μ, hμ0, hμ1, hμ_eq⟩ := Finset.mem_convexHull'.mp (hC₀_sub hxBar_mem)
            rw [← hμ_eq, inner_sum]
            calc ⟪grad d.point, w⟫
                = ∑ _v ∈ V, μ _v * ⟪grad d.point, w⟫ := by
                  rw [← Finset.sum_mul, hμ1, one_mul]
              _ ≤ ∑ v ∈ V, μ v * ⟪grad d.point, v⟫ := Finset.sum_le_sum fun v hv ↦
                  mul_le_mul_of_nonneg_left (htrip.lmo_min v hv) (hμ0 v hv)
              _ = ∑ v ∈ V, ⟪grad d.point, μ v • v⟫ :=
                  Finset.sum_congr rfl fun v _ ↦ (real_inner_smul_right _ _ _).symm
          rw [inner_sub_right] at hgap_le_inner ⊢
          linarith
        have hdec : f (d.fwUpdate hw hγIcc).point ≤
            f d.point - (1 / 2 : ℝ) * (f d.point - f xStar) := by
          nlinarith
        nlinarith [hdec]

end SmoothDescentAndDichotomy

/-! ### 5. Global Linear Convergence of BPCG and Polyhedral Least Squares -/

section LinearConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Indices `k ∈ Finset.range t` achieving `(1 - ρ)` geometric contraction in a BPCG trajectory. -/
def bpcgGoodSteps (f : E → ℝ) {V : Finset E} (d : ℕ → VertexDecomposition V)
    (xStar : E) (ρ : ℝ) (t : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range t).filter fun k ↦
    f (d (k + 1)).point - f xStar ≤ (1 - ρ) * (f (d k).point - f xStar)

/-- Definitional unfolding of `PaperLib.Optimization.bpcgGoodSteps`. -/
theorem bpcgGoodSteps_def (f : E → ℝ) {V : Finset E} (d : ℕ → VertexDecomposition V)
    (xStar : E) (ρ : ℝ) (t : ℕ) :
    bpcgGoodSteps f d xStar ρ t = @Finset.filter ℕ
      (fun k ↦ f (d (k + 1)).point - f xStar ≤ (1 - ρ) * (f (d k).point - f xStar))
      (Classical.decPred _) (Finset.range t) := by rfl

/-- Active-support drop-step counting bound: whenever every step `k < t` either drops the active
support (`(d (k + 1)).support.card + 1 ≤ (d k).support.card`) or satisfies the `(1 - ρ)`
contraction with `(d (k + 1)).support.card ≤ (d k).support.card + 1`, the good-step count satisfies
`t + 1 ≤ (d 0).support.card + 2 * (bpcgGoodSteps f d xStar ρ t).card`. -/
theorem le_two_mul_card_bpcgGoodSteps {f : E → ℝ} {V : Finset E}
    {d : ℕ → VertexDecomposition V} {xStar : E} {ρ : ℝ} (t : ℕ)
    (hdich : ∀ k < t,
      ((d (k + 1)).support.card + 1 ≤ (d k).support.card ∧ f (d (k + 1)).point ≤ f (d k).point) ∨
      ((d (k + 1)).support.card ≤ (d k).support.card + 1 ∧
        f (d (k + 1)).point - f xStar ≤ (1 - ρ) * (f (d k).point - f xStar))) :
    t + 1 ≤ (d 0).support.card + 2 * (bpcgGoodSteps f d xStar ρ t).card := by
  classical
  let G : Finset ℕ := bpcgGoodSteps f d xStar ρ t
  let Dr : Finset ℕ := Finset.range t \ G
  have hG_sub : G ⊆ Finset.range t := Finset.filter_subset _ _
  have hcard_sum : Dr.card + G.card = t := by
    rw [Finset.card_sdiff_of_subset hG_sub, Finset.card_range]
    have hle : G.card ≤ t := (Finset.card_le_card hG_sub).trans (Finset.card_range t).le
    omega
  have hdisj : Disjoint Dr G := Finset.sdiff_disjoint
  have hunion : Dr ∪ G = Finset.range t := Finset.sdiff_union_of_subset hG_sub
  let diff : ℕ → ℤ := fun k ↦
    ((d (k + 1)).support.card : ℤ) - ((d k).support.card : ℤ)
  have hteles : ∀ m : ℕ, ((d m).support.card : ℤ) - ((d 0).support.card : ℤ) =
      ∑ k ∈ Finset.range m, diff k := fun m ↦ by
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [diff]
      ring
  have hDr_sum : ∑ k ∈ Dr, diff k ≤ -(Dr.card : ℤ) := by
    calc ∑ k ∈ Dr, diff k ≤ ∑ _k ∈ Dr, (-1 : ℤ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hmem := Finset.mem_sdiff.mp hk
          have hkt : k < t := Finset.mem_range.mp hmem.1
          have hnot : ¬ f (d (k + 1)).point - f xStar ≤ (1 - ρ) * (f (d k).point - f xStar) :=
            fun hcon ↦ hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hcon⟩)
          rcases hdich k hkt with ⟨hdrop, _⟩ | ⟨_, hcon⟩
          · dsimp only [diff]; omega
          · exact absurd hcon hnot
      _ = -(Dr.card : ℤ) := by simp
  have hG_sum : ∑ k ∈ G, diff k ≤ (G.card : ℤ) := by
    calc ∑ k ∈ G, diff k ≤ ∑ _k ∈ G, (1 : ℤ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkt : k < t := Finset.mem_range.mp (hG_sub hk)
          rcases hdich k hkt with ⟨hdrop, _⟩ | ⟨hinc, _⟩
          · dsimp only [diff]; omega
          · dsimp only [diff]; omega
      _ = (G.card : ℤ) := by simp
  have hsum_le : ((d t).support.card : ℤ) - ((d 0).support.card : ℤ) ≤
      (G.card : ℤ) - (Dr.card : ℤ) := by
    rw [hteles t, ← hunion, Finset.sum_union hdisj]
    linarith
  have h1_le : (1 : ℤ) ≤ (d t).support.card := Int.ofNat_le.mpr (d t).one_le_card_support
  have hZ : (t : ℤ) + 1 ≤ ((d 0).support.card : ℤ) + 2 * (G.card : ℤ) := by
    have hc : (Dr.card : ℤ) + (G.card : ℤ) = (t : ℤ) := by exact_mod_cast hcard_sum
    linarith [hc]
  exact_mod_cast hZ

/-- Geometric good-step decay bound for BPCG under localized smoothness and quadratic growth. -/
theorem bpcg_sub_le_pow_of_hasLipschitzGradOn {V : Finset E} {C₀ D_dom : Set E}
    {f : E → ℝ} {grad : E → E} {L μ D δ : ℝ} (hL : 0 < L) (hD_pos : 0 < D) (hδ_pos : 0 < δ)
    (hC₀_sub : C₀ ⊆ convexHull ℝ (V : Set E)) (hf_conv : ConvexOn ℝ C₀ f)
    (hsmooth : HasLipschitzGradOn L f grad C₀) (hqg : HasQuadraticGrowthOn f C₀ μ)
    (hD : ∀ u ∈ V, ∀ v ∈ V, ‖u - v‖ ≤ D)
    (hδ : ∀ (d : VertexDecomposition V) {y g a s w : E},
      y ∈ convexHull ℝ (V : Set E) → 0 ≤ ⟪g, d.point - y⟫ → IsBPCGTriple d g a s w →
      δ * ⟪g, d.point - y⟫ ≤ ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫)
    (d : ℕ → VertexDecomposition V) (hdC : ∀ k, (d k).point ∈ C₀)
    (hstep : ∀ k, IsBPCGStepOn D_dom f grad (d k) (d (k + 1)))
    (hseg : ∀ k,
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, (d k).point - w⟫ ≤ ⟪grad (d k).point, a - s⟫ →
        0 < ⟪grad (d k).point, a - s⟫ →
        ∀ β ∈ Icc (0 : ℝ) (min ((d k).weight a)
          (⟪grad (d k).point, a - s⟫ / (L * ‖a - s‖ ^ 2))),
          (d k).point - β • (a - s) ∈ C₀ ∩ D_dom) ∧
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, a - s⟫ < ⟪grad (d k).point, (d k).point - w⟫ →
        0 < ⟪grad (d k).point, (d k).point - w⟫ →
        ∀ β ∈ Icc (0 : ℝ)
          (min 1 (⟪grad (d k).point, (d k).point - w⟫ / (L * ‖(d k).point - w‖ ^ 2))),
          (d k).point - β • ((d k).point - w) ∈ C₀ ∩ D_dom))
    {xStar : E} (hxStar : xStar ∈ C₀) (hxStar_min : ∀ y ∈ C₀, f xStar ≤ f y) (t : ℕ) :
    let ρ := min (1 / 2 : ℝ) (μ * δ ^ 2 / (4 * L * D ^ 2))
    f (d t).point - f xStar ≤
      (1 - ρ) ^ (bpcgGoodSteps f d xStar ρ t).card * (f (d 0).point - f xStar) := by
  classical
  intro ρ
  have hρ_le : ρ ≤ 1 / 2 := min_le_left _ _
  have h1mρ_nonneg : 0 ≤ 1 - ρ := by linarith
  induction t with
  | zero => simp [bpcgGoodSteps]
  | succ n ih =>
    have hdich_n := bpcg_one_step_dichotomy hL hD_pos hδ_pos hC₀_sub hf_conv hsmooth hqg hD hδ
      (hstep n) (hdC n) (hdC (n + 1)) (hseg n).1 (hseg n).2 hxStar hxStar_min
    have hsplit_pos :
        f (d (n + 1)).point - f xStar ≤ (1 - ρ) * (f (d n).point - f xStar) →
          bpcgGoodSteps f d xStar ρ (n + 1) = insert n (bpcgGoodSteps f d xStar ρ n) := by
      intro hn
      ext k
      simp only [bpcgGoodSteps, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
        Finset.mem_insert]
      constructor
      · rintro ⟨hk, hcond⟩
        rcases hk.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt, hcond⟩
      · rintro (rfl | ⟨hlt, hcond⟩)
        · exact ⟨le_rfl, hn⟩
        · exact ⟨hlt.le, hcond⟩
    have hsplit_neg :
        ¬ f (d (n + 1)).point - f xStar ≤ (1 - ρ) * (f (d n).point - f xStar) →
          bpcgGoodSteps f d xStar ρ (n + 1) = bpcgGoodSteps f d xStar ρ n := by
      intro hn
      ext k
      simp only [bpcgGoodSteps, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨hk, hcond⟩
        rcases hk.eq_or_lt with rfl | hlt
        · exact absurd hcond hn
        · exact ⟨hlt, hcond⟩
      · rintro ⟨hlt, hcond⟩
        exact ⟨hlt.le, hcond⟩
    have hnot_mem : n ∉ bpcgGoodSteps f d xStar ρ n := by
      simp [bpcgGoodSteps]
    by_cases hn : f (d (n + 1)).point - f xStar ≤ (1 - ρ) * (f (d n).point - f xStar)
    · rw [hsplit_pos hn, Finset.card_insert_of_notMem hnot_mem, pow_succ', mul_assoc]
      exact hn.trans (mul_le_mul_of_nonneg_left ih h1mρ_nonneg)
    · rw [hsplit_neg hn]
      rcases hdich_n with ⟨_, hmono⟩ | ⟨_, hcon⟩
      · exact (by linarith : f (d (n + 1)).point - f xStar ≤ f (d n).point - f xStar).trans ih
      · exact absurd hcon hn

/-- **Explicit exponential linear convergence of exact-line-search BPCG.** Under localized
`L`-smoothness (`L > 0`) and `μ`-quadratic growth (`μ > 0`) on a convex invariant set
`C₀ ⊆ convexHull ℝ V`, every exact-line-search BPCG trajectory satisfies
`f (d t).point - f xStar ≤ exp (c * ((d 0).support.card - 1)) * (f (d 0).point - f xStar) *
exp (-c * t)` with `c = min (1 / 2) (μ * δ ^ 2 / (4 * L * D ^ 2)) / 2`. -/
theorem bpcg_sub_le_exp_of_hasLipschitzGradOn {V : Finset E} {C₀ D_dom : Set E}
    {f : E → ℝ} {grad : E → E} {L μ D δ : ℝ} (hL : 0 < L) (hD_pos : 0 < D) (hδ_pos : 0 < δ)
    (hC₀_sub : C₀ ⊆ convexHull ℝ (V : Set E)) (hf_conv : ConvexOn ℝ C₀ f)
    (hsmooth : HasLipschitzGradOn L f grad C₀) (hqg : HasQuadraticGrowthOn f C₀ μ)
    (hD : ∀ u ∈ V, ∀ v ∈ V, ‖u - v‖ ≤ D)
    (hδ : ∀ (d : VertexDecomposition V) {y g a s w : E},
      y ∈ convexHull ℝ (V : Set E) → 0 ≤ ⟪g, d.point - y⟫ → IsBPCGTriple d g a s w →
      δ * ⟪g, d.point - y⟫ ≤ ‖d.point - y‖ * ⟪g, bpcgDir d g a s w⟫)
    (d : ℕ → VertexDecomposition V) (hdC : ∀ k, (d k).point ∈ C₀)
    (hstep : ∀ k, IsBPCGStepOn D_dom f grad (d k) (d (k + 1)))
    (hseg : ∀ k,
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, (d k).point - w⟫ ≤ ⟪grad (d k).point, a - s⟫ →
        0 < ⟪grad (d k).point, a - s⟫ →
        ∀ β ∈ Icc (0 : ℝ) (min ((d k).weight a)
          (⟪grad (d k).point, a - s⟫ / (L * ‖a - s‖ ^ 2))),
          (d k).point - β • (a - s) ∈ C₀ ∩ D_dom) ∧
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, a - s⟫ < ⟪grad (d k).point, (d k).point - w⟫ →
        0 < ⟪grad (d k).point, (d k).point - w⟫ →
        ∀ β ∈ Icc (0 : ℝ)
          (min 1 (⟪grad (d k).point, (d k).point - w⟫ / (L * ‖(d k).point - w‖ ^ 2))),
          (d k).point - β • ((d k).point - w) ∈ C₀ ∩ D_dom))
    {xStar : E} (hxStar : xStar ∈ C₀) (hxStar_min : ∀ y ∈ C₀, f xStar ≤ f y) (t : ℕ) :
    let c := min (1 / 2 : ℝ) (μ * δ ^ 2 / (4 * L * D ^ 2)) / 2
    f (d t).point - f xStar ≤
      Real.exp (c * (((d 0).support.card : ℝ) - 1)) * (f (d 0).point - f xStar) *
        Real.exp (-c * (t : ℝ)) := by
  intro c
  let ρ := min (1 / 2 : ℝ) (μ * δ ^ 2 / (4 * L * D ^ 2))
  have hc_eq : c = ρ / 2 := rfl
  have hρ_pos : 0 < ρ := lt_min (by norm_num) (div_pos (mul_pos hqg.pos (sq_pos_of_pos hδ_pos))
    (mul_pos (mul_pos (by norm_num) hL) (sq_pos_of_pos hD_pos)))
  have hρ_le : ρ ≤ 1 / 2 := min_le_left _ _
  have hpow := bpcg_sub_le_pow_of_hasLipschitzGradOn hL hD_pos hδ_pos hC₀_sub hf_conv hsmooth hqg
    hD hδ d hdC hstep hseg hxStar hxStar_min t
  have hdich_all : ∀ k < t,
      (((d (k + 1)).support.card + 1 ≤ (d k).support.card ∧ f (d (k + 1)).point ≤ f (d k).point) ∨
       ((d (k + 1)).support.card ≤ (d k).support.card + 1 ∧
        f (d (k + 1)).point - f xStar ≤ (1 - ρ) * (f (d k).point - f xStar))) := fun k _ ↦
    bpcg_one_step_dichotomy hL hD_pos hδ_pos hC₀_sub hf_conv hsmooth hqg hD hδ
      (hstep k) (hdC k) (hdC (k + 1)) (hseg k).1 (hseg k).2 hxStar hxStar_min
  have hcount := le_two_mul_card_bpcgGoodSteps t hdich_all
  have h1mρ_exp : 1 - ρ ≤ Real.exp (-ρ) := by
    linarith [Real.add_one_le_exp (-ρ)]
  have hpow_le : (1 - ρ) ^ (bpcgGoodSteps f d xStar ρ t).card ≤
      Real.exp (-ρ * ((bpcgGoodSteps f d xStar ρ t).card : ℝ)) := by
    calc (1 - ρ) ^ (bpcgGoodSteps f d xStar ρ t).card
        ≤ (Real.exp (-ρ)) ^ (bpcgGoodSteps f d xStar ρ t).card :=
          pow_le_pow_left₀ (by linarith) h1mρ_exp _
      _ = Real.exp (((bpcgGoodSteps f d xStar ρ t).card : ℝ) * (-ρ)) :=
          (Real.exp_nat_mul (-ρ) _).symm
      _ = Real.exp (-ρ * ((bpcgGoodSteps f d xStar ρ t).card : ℝ)) := by ring_nf
  have hexp_le : Real.exp (-ρ * ((bpcgGoodSteps f d xStar ρ t).card : ℝ)) ≤
      Real.exp (c * (((d 0).support.card : ℝ) - 1)) * Real.exp (-c * (t : ℝ)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcountR : (t : ℝ) + 1 ≤ ((d 0).support.card : ℝ) +
        2 * ((bpcgGoodSteps f d xStar ρ t).card : ℝ) := by exact_mod_cast hcount
    rw [hc_eq]
    nlinarith
  have hgap0 : 0 ≤ f (d 0).point - f xStar := sub_nonneg.mpr (hxStar_min _ (hdC 0))
  calc f (d t).point - f xStar
      ≤ (1 - ρ) ^ (bpcgGoodSteps f d xStar ρ t).card * (f (d 0).point - f xStar) := hpow
    _ ≤ (Real.exp (c * (((d 0).support.card : ℝ) - 1)) * Real.exp (-c * (t : ℝ))) *
          (f (d 0).point - f xStar) := mul_le_mul_of_nonneg_right (hpow_le.trans hexp_le) hgap0
    _ = Real.exp (c * (((d 0).support.card : ℝ) - 1)) * (f (d 0).point - f xStar) *
          Real.exp (-c * (t : ℝ)) := by ring

/-- **Unconditional linear convergence of BPCG on `C₀ = convexHull ℝ V`.** Works for every
`L ≥ 0` (including linear objectives with `L = 0`) and every `V : Finset E` (including singletons)
with rate `c > 0` depending only on `(V, L, μ)`. -/
theorem exists_bpcg_linear_convergence_of_hasLipschitzGradOn {V : Finset E} {D_dom : Set E}
    {f : E → ℝ} {grad : E → E} {L μ : ℝ}
    (hsub : convexHull ℝ (V : Set E) ⊆ D_dom)
    (hf_conv : ConvexOn ℝ (convexHull ℝ (V : Set E)) f)
    (hsmooth : HasLipschitzGradOn L f grad (convexHull ℝ (V : Set E)))
    (hqg : HasQuadraticGrowthOn f (convexHull ℝ (V : Set E)) μ) :
    ∃ c > 0, ∀ (d : ℕ → VertexDecomposition V)
      (_hstep : ∀ k, IsBPCGStepOn D_dom f grad (d k) (d (k + 1)))
      {xStar : E} (_hxStar : xStar ∈ convexHull ℝ (V : Set E))
      (_hxStar_min : ∀ y ∈ convexHull ℝ (V : Set E), f xStar ≤ f y) (t : ℕ),
      f (d t).point - f xStar ≤
        Real.exp (c * (((d 0).support.card : ℝ) - 1)) * (f (d 0).point - f xStar) *
          Real.exp (-c * (t : ℝ)) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_bpcg_directional_scaling V
  let L' : ℝ := max L 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmooth' : HasLipschitzGradOn L' f grad (convexHull ℝ (V : Set E)) :=
    hsmooth.mono Subset.rfl (le_max_left _ _)
  let D : ℝ := max 1 (Metric.diam (V : Set E))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD : ∀ u ∈ V, ∀ v ∈ V, ‖u - v‖ ≤ D := fun u hu v hv ↦ by
    calc ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
      _ ≤ Metric.diam (V : Set E) := Metric.dist_le_diam_of_mem V.finite_toSet.isBounded hu hv
      _ ≤ D := le_max_right _ _
  let c : ℝ := min (1 / 2 : ℝ) (μ * δ ^ 2 / (4 * L' * D ^ 2)) / 2
  have hc_pos : 0 < c := div_pos
    (lt_min (by norm_num) (div_pos (mul_pos hqg.pos (sq_pos_of_pos hδ_pos))
      (mul_pos (mul_pos (by norm_num) hL'_pos) (sq_pos_of_pos hD_pos)))) two_pos
  refine ⟨c, hc_pos, fun d hstep xStar hxStar hxStar_min t ↦ ?_⟩
  have hdC : ∀ k, (d k).point ∈ convexHull ℝ (V : Set E) := fun k ↦ (d k).point_mem_convexHull
  have hseg : ∀ k,
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, (d k).point - w⟫ ≤ ⟪grad (d k).point, a - s⟫ →
        0 < ⟪grad (d k).point, a - s⟫ →
        ∀ β ∈ Icc (0 : ℝ) (min ((d k).weight a)
          (⟪grad (d k).point, a - s⟫ / (L' * ‖a - s‖ ^ 2))),
          (d k).point - β • (a - s) ∈ convexHull ℝ (V : Set E) ∩ D_dom) ∧
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, a - s⟫ < ⟪grad (d k).point, (d k).point - w⟫ →
        0 < ⟪grad (d k).point, (d k).point - w⟫ →
        ∀ β ∈ Icc (0 : ℝ)
          (min 1 (⟪grad (d k).point, (d k).point - w⟫ / (L' * ‖(d k).point - w‖ ^ 2))),
          (d k).point - β • ((d k).point - w) ∈ convexHull ℝ (V : Set E) ∩ D_dom) := fun k ↦ by
    refine ⟨fun a s w htrip _ _ β hβ ↦ ?_, fun a s w htrip _ _ β hβ ↦ ?_⟩
    · have hβ_max : β ∈ Icc (0 : ℝ) ((d k).weight a) := ⟨hβ.1, hβ.2.trans (min_le_left _ _)⟩
      have hpt : (d k).point - β • (a - s) ∈ convexHull ℝ (V : Set E) := by
        rw [← (d k).point_pairwiseUpdate htrip.away_mem htrip.local_mem hβ_max]
        exact ((d k).pairwiseUpdate htrip.away_mem htrip.local_mem hβ_max).point_mem_convexHull
      exact ⟨hpt, hsub hpt⟩
    · have hβ_max : β ∈ Icc (0 : ℝ) 1 := ⟨hβ.1, hβ.2.trans (min_le_left _ _)⟩
      have hpt : (d k).point - β • ((d k).point - w) ∈ convexHull ℝ (V : Set E) := by
        rw [← (d k).point_fwUpdate htrip.lmo_mem hβ_max]
        exact ((d k).fwUpdate htrip.lmo_mem hβ_max).point_mem_convexHull
      exact ⟨hpt, hsub hpt⟩
  exact bpcg_sub_le_exp_of_hasLipschitzGradOn hL'_pos hD_pos hδ_pos Subset.rfl hf_conv hsmooth'
    hqg hD hδ d hdC hstep hseg hxStar hxStar_min t

/-- **Localized BPCG linear convergence on closed open-domain sublevel sets.** If `U` is open in
`E`, `C₀ = {z ∈ convexHull ℝ V ∩ U | f z ≤ M}` is closed in `E`, `f` is convex on `C₀`, `(f, grad)`
has `L`-Lipschitz gradient on `C₀`, and `f` satisfies `μ`-quadratic growth on `C₀`, then every
exact-line-search BPCG trajectory on `U` starting inside `C₀` remains in `C₀` and converges
linearly at rate `c > 0`. -/
theorem exists_bpcg_linear_convergence_of_sublevel {V : Finset E} {U : Set E}
    {f : E → ℝ} {grad : E → E} {L μ M : ℝ}
    (hU : IsOpen U)
    (hC_closed : IsClosed {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M})
    (hf_conv : ConvexOn ℝ {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M} f)
    (hsmooth : HasLipschitzGradOn L f grad {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M})
    (hqg : HasQuadraticGrowthOn f {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M} μ) :
    ∃ c > 0, ∀ (d : ℕ → VertexDecomposition V),
      (d 0).point ∈ {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M} →
      (∀ k, IsBPCGStepOn U f grad (d k) (d (k + 1))) →
      ∀ {xStar : E}, xStar ∈ {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M} →
      (∀ y ∈ {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M}, f xStar ≤ f y) →
      ∀ t : ℕ,
        (d t).point ∈ {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M} ∧
        f (d t).point - f xStar ≤
          Real.exp (c * (((d 0).support.card : ℝ) - 1)) * (f (d 0).point - f xStar) *
            Real.exp (-c * (t : ℝ)) := by
  let C₀ : Set E := {z : E | z ∈ convexHull ℝ (V : Set E) ∧ z ∈ U ∧ f z ≤ M}
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_bpcg_directional_scaling V
  let L' : ℝ := max L 1
  have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmooth' : HasLipschitzGradOn L' f grad C₀ := hsmooth.mono Subset.rfl (le_max_left _ _)
  let D : ℝ := max 1 (Metric.diam (V : Set E))
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hD : ∀ u ∈ V, ∀ v ∈ V, ‖u - v‖ ≤ D := fun u hu v hv ↦ by
    calc ‖u - v‖ = dist u v := (dist_eq_norm u v).symm
      _ ≤ Metric.diam (V : Set E) := Metric.dist_le_diam_of_mem V.finite_toSet.isBounded hu hv
      _ ≤ D := le_max_right _ _
  let c : ℝ := min (1 / 2 : ℝ) (μ * δ ^ 2 / (4 * L' * D ^ 2)) / 2
  have hc_pos : 0 < c := div_pos
    (lt_min (by norm_num) (div_pos (mul_pos hqg.pos (sq_pos_of_pos hδ_pos))
      (mul_pos (mul_pos (by norm_num) hL'_pos) (sq_pos_of_pos hD_pos)))) two_pos
  refine ⟨c, hc_pos, fun d hd0 hstep xStar hxStar hxStar_min t ↦ ?_⟩
  have hdC : ∀ k, (d k).point ∈ C₀ := by
    intro k
    induction k with
    | zero => exact hd0
    | succ n ih =>
      have hle : f (d (n + 1)).point ≤ f (d n).point := (hstep n).apply_le
      have hU_next : (d (n + 1)).point ∈ U := by
        have hsn := hstep n
        rw [isBPCGStepOn_def] at hsn
        exact hsn.2.1
      exact ⟨(d (n + 1)).point_mem_convexHull, hU_next, hle.trans ih.2.2⟩
  have hseg : ∀ k,
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, (d k).point - w⟫ ≤ ⟪grad (d k).point, a - s⟫ →
        0 < ⟪grad (d k).point, a - s⟫ →
        ∀ β ∈ Icc (0 : ℝ) (min ((d k).weight a)
          (⟪grad (d k).point, a - s⟫ / (L' * ‖a - s‖ ^ 2))),
          (d k).point - β • (a - s) ∈ C₀ ∩ U) ∧
      (∀ (a s w : E), IsBPCGTriple (d k) (grad (d k).point) a s w →
        ⟪grad (d k).point, a - s⟫ < ⟪grad (d k).point, (d k).point - w⟫ →
        0 < ⟪grad (d k).point, (d k).point - w⟫ →
        ∀ β ∈ Icc (0 : ℝ)
          (min 1 (⟪grad (d k).point, (d k).point - w⟫ / (L' * ‖(d k).point - w‖ ^ 2))),
          (d k).point - β • ((d k).point - w) ∈ C₀ ∩ U) := fun k ↦ by
    refine ⟨fun a s w htrip _ hpos β hβ ↦ ?_, fun a s w htrip _ hpos β hβ ↦ ?_⟩
    · have ha_pos : 0 < (d k).weight a :=
        (VertexDecomposition.mem_support_iff.mp htrip.away_mem).2
      have hend : (d k).point - (d k).weight a • (a - s) ∈ convexHull ℝ (V : Set E) := by
        rw [← (d k).point_pairwiseUpdate htrip.away_mem htrip.local_mem
          ⟨ha_pos.le, le_rfl⟩]
        exact ((d k).pairwiseUpdate htrip.away_mem htrip.local_mem
          ⟨ha_pos.le, le_rfl⟩).point_mem_convexHull
      have hmem := hsmooth'.mem_sublevel_of_le_min_step hL'_pos (convex_convexHull ℝ (V : Set E))
        hU hC_closed hqg.convex (hdC k) ha_pos hend hpos β hβ
      exact ⟨hmem, hmem.2.1⟩
    · have hend : (d k).point - (1 : ℝ) • ((d k).point - w) ∈ convexHull ℝ (V : Set E) := by
        rw [← (d k).point_fwUpdate htrip.lmo_mem (right_mem_Icc.mpr zero_le_one)]
        exact ((d k).fwUpdate htrip.lmo_mem (right_mem_Icc.mpr zero_le_one)).point_mem_convexHull
      have hmem := hsmooth'.mem_sublevel_of_le_min_step hL'_pos (convex_convexHull ℝ (V : Set E))
        hU hC_closed hqg.convex (hdC k) zero_lt_one hend hpos β hβ
      exact ⟨hmem, hmem.2.1⟩
  refine ⟨hdC t, ?_⟩
  exact bpcg_sub_le_exp_of_hasLipschitzGradOn hL'_pos hD_pos hδ_pos (fun z (hz : z ∈ C₀) ↦ hz.1)
    hf_conv hsmooth' hqg hD hδ d hdC hstep hseg hxStar hxStar_min t

section PolyhedralLeastSquaresBPCG

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Quadratic growth of polyhedral least squares on finite convex hulls.** For any nonempty
finite vertex set `V : Finset E` in a finite-dimensional real inner product space `E`, continuous
linear map `A : E →L[ℝ] F` into finite-dimensional `F`, and `b : F`, `leastSquaresObj A b`
satisfies `μ`-quadratic growth on `convexHull ℝ (V : Set E)` for some `μ > 0`. -/
theorem exists_hasQuadraticGrowthOn_leastSquaresObj_convexHull [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {V : Finset E} (hV : V.Nonempty) (A : E →L[ℝ] F) (b : F) :
    ∃ μ > 0, HasQuadraticGrowthOn (leastSquaresObj A b) (convexHull ℝ (V : Set E)) μ := by
  let P : Set E := convexHull ℝ (V : Set E)
  have hP_poly : TauCeti.IsConvexPolyhedron P := isConvexPolyhedron_convexHull_finset V
  have hP_conv : Convex ℝ P := convex_convexHull ℝ (V : Set E)
  have hP_comp : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  have hP_closed : IsClosed P := hP_comp.isClosed
  obtain ⟨v₀, hv₀⟩ := hV
  have hP_ne : P.Nonempty := ⟨v₀, subset_convexHull ℝ (V : Set E) hv₀⟩
  obtain ⟨x₀, hx₀P, hx₀_min⟩ :=
    hP_comp.exists_isMinOn hP_ne (continuous_leastSquaresObj A b).continuousOn
  have hx₀_opt : x₀ ∈ TauCeti.polyhedralLeastSquaresOptSet A b P := by
    refine ⟨hx₀P, fun y hy ↦ ?_⟩
    have hle := hx₀_min hy
    change (1 / 2 : ℝ) * ‖A x₀ - b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖A y - b‖ ^ 2 at hle
    linarith
  have hS_ne : ({x ∈ P | A x = A x₀}).Nonempty := ⟨x₀, hx₀P, rfl⟩
  obtain ⟨θ, hθ_pos, hθ⟩ := TauCeti.exists_hoffman_bound_inter_affine hP_poly A (A x₀) hS_ne
  refine ⟨1 / θ ^ 2, by positivity, hasQuadraticGrowthOn_leastSquaresObj_of_hoffman
    hP_conv hP_closed hθ_pos ⟨x₀, hx₀P, fun y hy ↦ hx₀_min hy⟩ ?_⟩
  · intro x hx xStar hxStar hxStar_min
    have hxStar_opt : xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P := by
      refine ⟨hxStar, fun y hy ↦ ?_⟩
      have hle := hxStar_min y hy
      change (1 / 2 : ℝ) * ‖A xStar - b‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖A y - b‖ ^ 2 at hle
      linarith
    have hAxStar : A xStar = A x₀ :=
      TauCeti.map_eq_of_mem_polyhedralLeastSquaresOptSet hP_conv hxStar_opt hx₀_opt
    let S : Set E := {z ∈ P | A z = A x₀}
    have hS_poly : TauCeti.IsConvexPolyhedron S :=
      TauCeti.isConvexPolyhedron_inter_affine hP_poly A (A x₀)
    let p : E := GameTheory.hilbertProjection S hS_ne hS_poly.isClosed.isComplete hS_poly.convex x
    have hpS : p ∈ S :=
      GameTheory.hilbertProjection_mem S hS_ne hS_poly.isClosed.isComplete hS_poly.convex x
    refine ⟨p, hpS.1, hpS.2.trans hAxStar.symm, ?_⟩
    simpa [p, hAxStar] using hθ x hx

/-- **Unconditional linear convergence of exact-line-search BPCG for polyhedral least squares.**
For any nonempty finite vertex set `V : Finset E`, continuous linear map `A : E →L[ℝ] F`, and
`b : F` (`[FiniteDimensional ℝ E] [FiniteDimensional ℝ F]`), there exists `c > 0` such that
every exact-line-search BPCG trajectory initialized at any vertex `v₀ ∈ V` converges at rate
`exp (-c * t)` to the global polyhedral least-squares minimum. -/
theorem exists_bpcg_linear_convergence_leastSquaresObj [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] {V : Finset E} (hV : V.Nonempty) (A : E →L[ℝ] F) (b : F) :
    ∃ (c : ℝ) (xStar : E), 0 < c ∧ xStar ∈ convexHull ℝ (V : Set E) ∧
      (∀ y ∈ convexHull ℝ (V : Set E), leastSquaresObj A b xStar ≤ leastSquaresObj A b y) ∧
      ∀ (v₀ : E) (hv₀ : v₀ ∈ V) (d : ℕ → VertexDecomposition V),
        d 0 = VertexDecomposition.singleton hv₀ →
        (∀ k, IsBPCGStepOn univ (leastSquaresObj A b)
          (fun x ↦ A.adjoint (A x - b)) (d k) (d (k + 1))) →
        ∀ t : ℕ,
          leastSquaresObj A b (d t).point - leastSquaresObj A b xStar ≤
            (leastSquaresObj A b v₀ - leastSquaresObj A b xStar) * Real.exp (-c * (t : ℝ)) := by
  let P : Set E := convexHull ℝ (V : Set E)
  obtain ⟨μ, _hμ_pos, hqg⟩ := exists_hasQuadraticGrowthOn_leastSquaresObj_convexHull hV A b
  have hsmooth : HasLipschitzGradOn (‖A‖ ^ 2) (leastSquaresObj A b)
      (fun x ↦ A.adjoint (A x - b)) P :=
    hasLipschitzGradOn_of_hasLipschitzGrad (hasLipschitzGrad_leastSquaresObj A b) P
  have hconv : ConvexOn ℝ P (leastSquaresObj A b) :=
    (convexOn_leastSquaresObj A b).subset (subset_univ _) (convex_convexHull ℝ (V : Set E))
  obtain ⟨c, hc_pos, hrate⟩ :=
    exists_bpcg_linear_convergence_of_hasLipschitzGradOn (subset_univ _) hconv hsmooth hqg
  obtain ⟨v₁, hv₁⟩ := hV
  have hcomp : IsCompact P := V.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hcomp.exists_isMinOn ⟨v₁, subset_convexHull ℝ (V : Set E) hv₁⟩
      (continuous_leastSquaresObj A b).continuousOn
  refine ⟨c, xStar, hc_pos, hxStar_mem, fun y hy ↦ hxStar_min hy, fun v₀ hv₀ d hd0 hstep t ↦ ?_⟩
  have hbound := hrate d hstep hxStar_mem (fun y hy ↦ hxStar_min hy) t
  have hcard1 : (d 0).support.card = 1 := by
    rw [hd0, VertexDecomposition.support_singleton hv₀, Finset.card_singleton]
  have hpt0 : (d 0).point = v₀ := by
    rw [hd0, VertexDecomposition.point_singleton hv₀]
  rw [hcard1, hpt0] at hbound
  simpa using hbound

end PolyhedralLeastSquaresBPCG

end LinearConvergence

/-! ### 6. Rank-Deficient Planar Simplex Witness and Quartic Sharpness Counterexample -/

section Witnesses

/-- **Non-strongly-convex planar simplex BPCG witness:** on `EuclideanSpace ℝ (Fin 2)` with
vertices `{e₀, e₁}` and rank-one projection `A = EuclideanSpace.proj 0`, the objective
`x ↦ (1 / 2) * (x 0) ^ 2` is not strongly convex on `univ`, yet admits an exact-line-search BPCG
trajectory from `e₀` that converges linearly at rate `exp (-c * t)`. -/
private theorem exists_bpcg_degenerate_leastSquares_finTwo_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let V : Finset (EuclideanSpace ℝ (Fin 2)) := {e₀, e₁}
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := leastSquaresObj A 0
    (∀ μ > 0, ¬ StrongConvexOn univ μ f) ∧
      ∃ (c : ℝ) (d : ℕ → VertexDecomposition V),
        0 < c ∧ d 0 = VertexDecomposition.singleton (Finset.mem_insert_self e₀ {e₁}) ∧
        (∀ k, IsBPCGStepOn univ f (fun x ↦ A.adjoint (A x - 0)) (d k) (d (k + 1))) ∧
        ∀ t : ℕ, f (d t).point ≤ f e₀ * Real.exp (-c * (t : ℝ)) := by
  intro e₀ e₁ V A f
  have hnot_sc : ∀ μ > 0, ¬ StrongConvexOn univ μ f := by
    intro μ hμ_pos hsc
    have hmid := hsc.2 (mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (mem_univ e₁)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hf0 : f 0 = 0 := by simp [f, leastSquaresObj_apply]
    have hfe1 : f e₁ = 0 := by
      simp [f, leastSquaresObj_apply, A, e₁]
    have hfmid : f ((1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • e₁) = 0 := by
      simp [f, leastSquaresObj_apply, A, e₁]
    have hnorm : ‖(0 : EuclideanSpace ℝ (Fin 2)) - e₁‖ = 1 := by
      simp [e₁, PiLp.norm_single]
    rw [hf0, hfe1, hfmid, hnorm] at hmid
    simp only [smul_eq_mul, mul_zero, add_zero, one_pow, mul_one, zero_sub, neg_nonneg] at hmid
    nlinarith
  have hV : V.Nonempty := ⟨e₀, Finset.mem_insert_self e₀ {e₁}⟩
  obtain ⟨c, xStar, hc_pos, _hxStar_mem, hxStar_min, hrate⟩ :=
    exists_bpcg_linear_convergence_leastSquaresObj hV A 0
  have he0_mem : e₀ ∈ V := Finset.mem_insert_self e₀ {e₁}
  have hstep_exists : ∀ d : VertexDecomposition V,
      ∃ d' : VertexDecomposition V,
        IsBPCGStepOn univ f (fun x ↦ A.adjoint (A x - 0)) d d' := fun d ↦
    exists_isBPCGStepOn_of_convexHull_subset (fun x ↦ A.adjoint (A x - 0)) (subset_univ _)
      (continuous_leastSquaresObj A 0).continuousOn d
  choose next hnext using hstep_exists
  let d : ℕ → VertexDecomposition V :=
    Nat.rec (VertexDecomposition.singleton he0_mem) fun _ cur ↦ next cur
  have hd0 : d 0 = VertexDecomposition.singleton he0_mem := rfl
  have hstep_traj : ∀ k, IsBPCGStepOn univ f (fun x ↦ A.adjoint (A x - 0)) (d k) (d (k + 1)) :=
    fun k ↦ hnext (d k)
  have hxStar_zero : f xStar = 0 := by
    have he1_hull : e₁ ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2))) :=
      subset_convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 2)))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₁))
    have hle : f xStar ≤ f e₁ := hxStar_min e₁ he1_hull
    have hfe1 : f e₁ = 0 := by simp [f, leastSquaresObj_apply, A, e₁]
    exact le_antisymm (hle.trans hfe1.le) (leastSquaresObj_nonneg A 0 xStar)
  refine ⟨hnot_sc, c, d, hc_pos, hd0, hstep_traj, fun t ↦ ?_⟩
  have hb := hrate e₀ he0_mem d hd0 hstep_traj t
  change f (d t).point - f xStar ≤ (f e₀ - f xStar) * Real.exp (-c * (t : ℝ)) at hb
  rwa [hxStar_zero, sub_zero, sub_zero] at hb

/-- **Sharpness counterexample:** on `[-1, 1] = convexHull ℝ ({-1, 1} : Set ℝ)`, the `C^∞` convex
objective `f x = x ^ 4 / 4` has `3`-Lipschitz derivative on `[-1, 1]` yet fails
`HasQuadraticGrowthOn` for every `μ : ℝ`. -/
theorem not_hasQuadraticGrowthOn_quartic_Icc :
    let f : ℝ → ℝ := fun x ↦ x ^ 4 / 4
    let P : Set ℝ := convexHull ℝ ({(-1 : ℝ), 1} : Set ℝ)
    HasLipschitzGradOn 3 f (fun x ↦ x ^ 3) P ∧ ∀ μ : ℝ, ¬ HasQuadraticGrowthOn f P μ := by
  intro f P
  have hP_eq : P = Icc (-1 : ℝ) 1 := by
    dsimp only [P]
    rw [convexHull_pair, segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsmooth : HasLipschitzGradOn 3 f (fun x ↦ x ^ 3) P := by
    rw [hasLipschitzGradOn_def]
    refine ⟨by norm_num, fun x _ ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hd : HasDerivAt f (x ^ 3) x := by
        have h := (hasDerivAt_pow 4 x).div_const 4
        convert h using 1
        ring
      have hfd := hd.hasFDerivAt
      convert hfd using 1
      apply ContinuousLinearMap.ext
      intro v
      simp [smul_eq_mul]
    · rw [hP_eq] at hx hy
      have hxabs : |x| ≤ 1 := abs_le.mpr hx
      have hyabs : |y| ≤ 1 := abs_le.mpr hy
      have hdiff : x ^ 3 - y ^ 3 = (x - y) * (x ^ 2 + x * y + y ^ 2) := by ring
      have hbd : |x ^ 2 + x * y + y ^ 2| ≤ 3 := by
        calc |x ^ 2 + x * y + y ^ 2|
            ≤ |x ^ 2| + |x * y| + |y ^ 2| := (abs_add_three _ _ _).trans_eq (by ring)
          _ = |x| ^ 2 + |x| * |y| + |y| ^ 2 := by simp [abs_mul, sq_abs]
          _ ≤ 1 ^ 2 + 1 * 1 + 1 ^ 2 := by nlinarith [abs_nonneg x, abs_nonneg y]
          _ = 3 := by norm_num
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_mul, mul_comm 3 |x - y|]
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  refine ⟨hsmooth, fun μ hqg ↦ ?_⟩
  have hμ_pos : 0 < μ := hqg.pos
  let x : ℝ := min 1 (Real.sqrt μ)
  have hx_pos : 0 < x := lt_min zero_lt_one (Real.sqrt_pos.mpr hμ_pos)
  have hx_mem : x ∈ P := by
    rw [hP_eq]
    exact ⟨by linarith, min_le_left _ _⟩
  obtain ⟨xBar, _, hxBar_min, hgrowth⟩ := hqg.exists_isMinOn hx_mem
  have h0_mem : (0 : ℝ) ∈ P := by rw [hP_eq]; exact ⟨by norm_num, zero_le_one⟩
  have hxBar_le : xBar ^ 4 / 4 ≤ 0 := by simpa [f] using hxBar_min 0 h0_mem
  have hxBar0 : xBar = 0 := by
    have hsq : xBar ^ 2 = 0 := by nlinarith [sq_nonneg xBar, show xBar ^ 4 = (xBar ^ 2) ^ 2 by ring]
    exact sq_eq_zero_iff.mp hsq
  rw [hxBar0, sub_zero, Real.norm_eq_abs, sq_abs] at hgrowth
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    sub_zero] at hgrowth
  have hx_sq_le : x ^ 2 ≤ μ := by
    calc x ^ 2 ≤ (Real.sqrt μ) ^ 2 := pow_le_pow_left₀ hx_pos.le (min_le_right _ _) 2
      _ = μ := Real.sq_sqrt hμ_pos.le
  have hmul : μ / 2 * x ^ 2 ≤ x ^ 4 / 4 := hgrowth
  have h2μ : 2 * μ ≤ x ^ 2 := by
    have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
    nlinarith [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
  linarith [hmul]

end Witnesses

end PaperLib.Optimization

end
