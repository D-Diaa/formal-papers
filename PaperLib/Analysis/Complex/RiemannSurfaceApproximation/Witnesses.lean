/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.RiemannSurfaceApproximation.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import PaperLib.Analysis.Complex.Mergelyan
import PaperLib.Analysis.Complex.MergelyanKernel
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.RiemannSurface.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.OpenMapping
import TauCeti.Analysis.Contour.Primitive

/-!
# Planar Base Cases and Hypothesis-Sharpness Counterexamples for Riemann Surface Approximation

This module establishes planar (`ℂ`) base cases of holomorphic and non-critical approximation in
Lean under standard Lean axioms, together with sharpness counterexamples showing that none of the
topological or complex-analytic hypotheses in the open Riemann surface approximation pillars can be
omitted:

1. **Unconditional planar Mergelyan and convex non-critical Runge theorems**:
   * `planar_mergelyan_nhds_approx`, `planar_mergelyan_polynomial_approx`,
     `planar_mergelyan_approx`, and `isUniformApproxSet_of_isCompact_holes_eq_empty` deduce
     neighborhood holomorphization, polynomial approximation, and global holomorphic approximation
     on any hole-free compact set `K ⊆ ℂ` from `holes_eq_empty_iff_filledHull_eq_self` and
     `Complex.mergelyan_polynomial_approx`.
   * `holes_eq_empty_of_isCompact_convex` and `planar_convex_noncritical_runge` establish
     Forstnerič's non-critical Runge theorem unconditionally on any compact convex subset `K ⊆ ℂ`
     by approximating `deriv f` on `K` via `Complex.mergelyan_exp_polynomial_approx` and
     integrating the nowhere-vanishing entire function `z ↦ exp (P.eval z)`.
2. **Hypothesis-sharpness counterexamples**:
   * **Compactness sharpness**: `eq_of_mdifferentiable_of_compactSpace`,
     `isCriticalPointAt_of_mdifferentiable_of_compactSpace`,
     `not_exists_isNonCritical_of_compactSpace`, and
     `compactSpace_and_not_exists_isNonCritical_onePoint_complex` show via the open mapping and
     identity theorems on Riemann surfaces that every global holomorphic function on a compact
     connected Riemann surface (in particular on the Riemann sphere `OnePoint ℂ`) is constant and
     critical everywhere, so no globally non-critical holomorphic function exists.
   * **Hole-free sharpness**: `holes_sphere_zero_one`, `holes_sphere_zero_one_nonempty`,
     `isNonCriticalOnNhd_inv_sphere`, `memClassA_inv_sphere`,
     `not_exists_mdifferentiable_norm_sub_inv_lt_one_sphere`,
     `not_isUniformApproxSet_sphere_zero_one`, and `not_isCarlemanApproxSet_sphere_zero_one` show
     that on the unit circle `Metric.sphere (0 : ℂ) 1` (whose hole union is `Metric.ball 0 1 ≠ ∅`),
     `z ↦ z⁻¹` is non-critical on `{0}ᶜ` yet cannot be approximated within error `1` by any entire
     function.
   * **BEH counterexample**: `oscGraphSet`, `oscGraphClosure`, `isClosed_oscGraphClosure`,
     `holes_oscGraphClosure`, `not_isBounded_holes_oscGraphClosure_union_Icc`, and
     `not_hasBEHProperty_oscGraphClosure` show that the closure of the oscillating graph
     `{x + i x⁻¹ sin x⁻¹ : x > 0}` is closed and hole-free (`holes oscGraphClosure = ∅`), yet
     attaching the compact segment `[0, 1] ⊂ ℂ` creates infinitely many bounded complementary
     components whose union is unbounded, refuting `HasBEHProperty oscGraphClosure`.

## Main declarations

* `RiemannSurface.planar_mergelyan_nhds_approx`,
  `RiemannSurface.planar_mergelyan_polynomial_approx`,
  `RiemannSurface.planar_mergelyan_approx`,
  `RiemannSurface.isUniformApproxSet_of_isCompact_holes_eq_empty`
* `RiemannSurface.holes_eq_empty_of_isCompact_convex`,
  `RiemannSurface.planar_convex_noncritical_runge`
* `RiemannSurface.eq_of_mdifferentiable_of_compactSpace`,
  `RiemannSurface.isCriticalPointAt_of_mdifferentiable_of_compactSpace`,
  `RiemannSurface.not_exists_isNonCritical_of_compactSpace`,
  `RiemannSurface.not_exists_isNonCritical_onePoint_complex`,
  `RiemannSurface.compactSpace_and_not_exists_isNonCritical_onePoint_complex`
* `RiemannSurface.holes_sphere_zero_one`,
  `RiemannSurface.holes_sphere_zero_one_nonempty`,
  `RiemannSurface.isNonCriticalOnNhd_inv_sphere`,
  `RiemannSurface.memClassA_inv_sphere`,
  `RiemannSurface.not_exists_mdifferentiable_norm_sub_inv_lt_one_sphere`,
  `RiemannSurface.not_isUniformApproxSet_sphere_zero_one`,
  `RiemannSurface.not_isCarlemanApproxSet_sphere_zero_one`
* `RiemannSurface.oscGraphSet`, `RiemannSurface.oscGraphClosure`,
  `RiemannSurface.isClosed_oscGraphClosure`,
  `RiemannSurface.holes_oscGraphClosure`,
  `RiemannSurface.not_isBounded_holes_oscGraphClosure_union_Icc`,
  `RiemannSurface.not_hasBEHProperty_oscGraphClosure`
-/

public section

open Bornology Filter Metric Polynomial Set Topology
open scoped Manifold

namespace RiemannSurface

/-! ### 1. Unconditional planar Mergelyan and convex non-critical Runge base cases -/

section PlanarBaseCases

/-- **Planar Mergelyan neighborhood holomorphization**: if `K ⊆ ℂ` is compact with `holes K = ∅`
and `f : ℂ → ℂ` belongs to `A(K)` (`MemClassA f K`), then for every `ε > 0` there exist an open
neighborhood `Ω ⊇ K` and a holomorphic function `g` on `Ω` with `‖g z - f z‖ < ε` on `K`. -/
theorem planar_mergelyan_nhds_approx {K : Set ℂ} (hK : IsCompact K) (hholes : holes K = ∅)
    {f : ℂ → ℂ} (hf : MemClassA f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ω : Set ℂ) (g : ℂ → ℂ), IsOpen Ω ∧ K ⊆ Ω ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g Ω ∧
      ∀ z ∈ K, ‖g z - f z‖ < ε := by
  have hfill : TauCeti.filledHull K = K := (holes_eq_empty_iff_filledHull_eq_self K).mp hholes
  obtain ⟨hfc, hfd⟩ := memClassA_iff.mp hf
  obtain ⟨Ω, g, hΩ, hKΩ, hgd, hfg⟩ := Complex.exists_differentiableOn_open_nhds_norm_sub_lt
    hK hfill hfc (mdifferentiableOn_iff_differentiableOn.mp hfd) hε
  refine ⟨Ω, g, hΩ, hKΩ, mdifferentiableOn_iff_differentiableOn.mpr hgd, fun z hz ↦ ?_⟩
  rw [norm_sub_rev]
  exact hfg z hz

/-- **Planar Mergelyan polynomial approximation**: if `K ⊆ ℂ` is compact with `holes K = ∅` and
`f : ℂ → ℂ` belongs to `A(K)` (`MemClassA f K`), then for every `ε > 0` there exists a complex
polynomial `P : ℂ[X]` such that `‖P.eval z - f z‖ < ε` for all `z ∈ K`. -/
theorem planar_mergelyan_polynomial_approx {K : Set ℂ} (hK : IsCompact K) (hholes : holes K = ∅)
    {f : ℂ → ℂ} (hf : MemClassA f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], ∀ z ∈ K, ‖P.eval z - f z‖ < ε := by
  have hfill : TauCeti.filledHull K = K := (holes_eq_empty_iff_filledHull_eq_self K).mp hholes
  obtain ⟨hfc, hfd⟩ := memClassA_iff.mp hf
  obtain ⟨P, hP⟩ := Complex.mergelyan_polynomial_approx hK hfill hfc
    (mdifferentiableOn_iff_differentiableOn.mp hfd) hε
  refine ⟨P, fun z hz ↦ ?_⟩
  rw [norm_sub_rev]
  exact hP z hz

private lemma differentiable_eval_polynomial (P : ℂ[X]) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z) :=
  fun z ↦ (AnalyticOnNhd.eval_polynomial P z trivial).differentiableAt

/-- **Planar Bishop–Mergelyan base case**: if `K ⊆ ℂ` is compact with `holes K = ∅` and
`f : ℂ → ℂ` belongs to `A(K)` (`MemClassA f K`), then for every `ε > 0` there exists an entire
function `F : ℂ → ℂ` (`MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F`) such that `‖F z - f z‖ < ε` on `K`. -/
theorem planar_mergelyan_approx {K : Set ℂ} (hK : IsCompact K) (hholes : holes K = ∅)
    {f : ℂ → ℂ} (hf : MemClassA f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ ∀ z ∈ K, ‖F z - f z‖ < ε := by
  obtain ⟨P, hP⟩ := planar_mergelyan_polynomial_approx hK hholes hf hε
  exact ⟨fun z ↦ P.eval z,
    mdifferentiable_iff_differentiable.mpr (differentiable_eval_polynomial P), hP⟩

/-- Every compact subset `K ⊆ ℂ` with `holes K = ∅` is a uniform approximation set. -/
theorem isUniformApproxSet_of_isCompact_holes_eq_empty {K : Set ℂ} (hK : IsCompact K)
    (hholes : holes K = ∅) : IsUniformApproxSet K :=
  isUniformApproxSet_iff.mpr ⟨hK.isClosed, fun _ hf _ hε ↦ planar_mergelyan_approx hK hholes hf hε⟩

/-- Every compact convex subset `K ⊆ ℂ` has no holes (`holes K = ∅`). -/
theorem holes_eq_empty_of_isCompact_convex {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K) :
    holes K = ∅ := by
  rw [holes_eq_empty_iff_filledHull_eq_self]
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact TauCeti.filledHull_eq_self (by simp [isPreconnected_univ])
      (by simpa using NormedSpace.unbounded_univ ℝ ℂ)
  refine Subset.antisymm (fun w hw ↦ ?_) TauCeti.subset_filledHull
  by_contra hwK
  have hw_pos : 0 < ‖w - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hwK (h ▸ hz₀))
  let ray : Set ℂ := (fun t : ℝ ↦ z₀ + t • (w - z₀)) '' Ici (1 : ℝ)
  have hw_ray : w ∈ ray := ⟨1, le_rfl, by simp⟩
  have hray_pre : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
  have hray_compl : ray ⊆ Kᶜ := by
    rintro _ ⟨t, ht1, rfl⟩ hmem
    have ht_pos : 0 < t := zero_lt_one.trans_le ht1
    have ht_inv_le : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
    have hw_eq : (1 - t⁻¹) • z₀ + t⁻¹ • (z₀ + t • (w - z₀)) = w := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul, sub_smul, one_smul]
      abel
    exact hwK (hw_eq ▸ hconv hz₀ hmem (sub_nonneg.mpr ht_inv_le) (inv_nonneg.mpr ht_pos.le)
      (sub_add_cancel 1 t⁻¹))
  have hray_bdd : IsBounded ray := (TauCeti.mem_filledHull_iff.mp hw).subset
    (hray_pre.subset_connectedComponentIn hw_ray hray_compl)
  obtain ⟨B, hB⟩ := hray_bdd.subset_closedBall z₀
  let t : ℝ := max 1 ((B + 1) / ‖w - z₀‖)
  have ht1 : (1 : ℝ) ≤ t := le_max_left _ _
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have hle : ‖(z₀ + t • (w - z₀)) - z₀‖ ≤ B := mem_closedBall_iff_norm.mp (hB ⟨t, ht1, rfl⟩)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos] at hle
  have hge : B + 1 ≤ t * ‖w - z₀‖ :=
    (div_le_iff₀ hw_pos).mp (le_max_right 1 ((B + 1) / ‖w - z₀‖))
  linarith

/-- **Planar convex Forstnerič non-critical Runge theorem**: if `K ⊆ ℂ` is compact and convex and
`f : ℂ → ℂ` is non-critical on an open neighborhood of `K` (`IsNonCriticalOnNhd f K`), then for
every `ε > 0` there exists a globally non-critical entire function `F : ℂ → ℂ` (`IsNonCritical F`)
such that `‖F z - f z‖ < ε` for all `z ∈ K`. -/
theorem planar_convex_noncritical_runge {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K)
    {f : ℂ → ℂ} (hf : IsNonCriticalOnNhd f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, IsNonCritical F ∧ ∀ z ∈ K, ‖F z - f z‖ < ε := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨id, isNonCritical_id_complex, fun _ hz ↦ hz.elim⟩
  obtain ⟨U, hU, hKU, hnc⟩ := isNonCriticalOnNhd_iff.mp hf
  obtain ⟨hfd, hdf_ne⟩ := (isNonCriticalOn_complex_iff_of_isOpen hU).mp hnc
  have hdfd : DifferentiableOn ℂ (deriv f) U := hfd.deriv hU
  have hK_fill : TauCeti.filledHull K = K :=
    (holes_eq_empty_iff_filledHull_eq_self K).mp (holes_eq_empty_of_isCompact_convex hK hconv)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z₀
  set L : ℝ := max R 0 + 1
  have hL_pos : 0 < L := by positivity
  obtain ⟨P, hP⟩ := Complex.mergelyan_exp_polynomial_approx hK hK_fill
    (hdfd.continuousOn.mono hKU) (hdfd.mono (interior_subset.trans hKU))
    (fun z hz ↦ hdf_ne z (hKU hz)) (div_pos hε hL_pos)
  let g : ℂ → ℂ := fun z ↦ Complex.exp (P.eval z)
  have hg_diff : Differentiable ℂ g :=
    Complex.differentiable_exp.comp (differentiable_eval_polynomial P)
  obtain ⟨F₀, hF₀⟩ := TauCeti.Contour.isExactOn_of_starConvex isOpen_univ
    (convex_univ.starConvex (mem_univ (0 : ℂ))) hg_diff.differentiableOn
  let F : ℂ → ℂ := fun z ↦ f z₀ + (F₀ z - F₀ z₀)
  have hF_deriv : ∀ w : ℂ, HasDerivAt F (g w) w :=
    fun w ↦ ((hF₀ w (mem_univ w)).sub_const (F₀ z₀)).const_add (f z₀)
  refine ⟨F, isNonCritical_complex_iff.mpr ⟨fun w ↦ (hF_deriv w).differentiableAt, fun w ↦ ?_⟩,
    fun z hz ↦ ?_⟩
  · rw [(hF_deriv w).deriv]
    exact Complex.exp_ne_zero _
  · let H : ℂ → ℂ := fun w ↦ F w - f w
    have hH_deriv : ∀ w ∈ K, HasDerivWithinAt H (g w - deriv f w) K w := fun w hw ↦
      ((hF_deriv w).sub
        (hfd.differentiableAt (hU.mem_nhds (hKU hw))).hasDerivAt).hasDerivWithinAt
    have hH_bound : ∀ w ∈ K, ‖g w - deriv f w‖ ≤ ε / L := fun w hw ↦ by
      rw [norm_sub_rev]
      exact (hP w hw).le
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hH_deriv hH_bound hz₀ hz
    have hHz₀ : H z₀ = 0 := by simp [H, F]
    rw [hHz₀, sub_zero] at hmvt
    have hzz₀ : ‖z - z₀‖ < L := by
      have hle : ‖z - z₀‖ ≤ R := mem_closedBall_iff_norm.mp (hR hz)
      have hmax : R ≤ max R 0 := le_max_left R 0
      dsimp [L]
      linarith
    calc ‖F z - f z‖
        ≤ (ε / L) * ‖z - z₀‖ := hmvt
      _ < (ε / L) * L := mul_lt_mul_of_pos_left hzz₀ (div_pos hε hL_pos)
      _ = ε := div_mul_cancel₀ ε hL_pos.ne'

end PlanarBaseCases

/-! ### 2. Compactness sharpness on compact connected Riemann surfaces -/

section CompactSharpness

/-- Every global holomorphic function `F : X → ℂ` on a compact preconnected Riemann surface `X` is
constant. -/
theorem eq_of_mdifferentiable_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [PreconnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {F : X → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (x y : X) : F x = F y := by
  by_contra hne
  have : Nonempty X := ⟨x⟩
  have hnc := TauCeti.RiemannSurface.not_eventuallyConst_of_ne hF hne
  have hsurj : Function.Surjective F :=
    TauCeti.RiemannSurface.surjective_of_forall_not_eventuallyConst hF hnc
  have hcomp : IsCompact (univ : Set ℂ) :=
    hsurj.range_eq ▸ isCompact_range hF.continuous
  exact NormedSpace.unbounded_univ ℝ ℂ hcomp.isBounded

/-- Every global holomorphic function `F : X → ℂ` on a compact preconnected Riemann surface `X` is
critical at every point of `X`. -/
theorem isCriticalPointAt_of_mdifferentiable_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [PreconnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] {F : X → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (p : X) : IsCriticalPointAt F p := by
  rw [isCriticalPointAt_iff]
  have hconst : F = fun _ : X ↦ F p := funext fun q ↦ eq_of_mdifferentiable_of_compactSpace hF q p
  rw [hconst]
  exact mfderiv_const

/-- **Compactness sharpness**: no compact connected Riemann surface `X` admits a globally
non-critical holomorphic function `X → ℂ`. -/
theorem not_exists_isNonCritical_of_compactSpace {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ConnectedSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] :
    ¬ ∃ F : X → ℂ, IsNonCritical F := by
  rintro ⟨F, hF⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  exact (isNonCriticalAt_iff.mp (isNonCritical_iff.mp hF p)).2
    (isCriticalPointAt_iff.mp (isCriticalPointAt_of_mdifferentiable_of_compactSpace
      hF.mdifferentiable p))

/-- The Riemann sphere `OnePoint ℂ` admits no globally non-critical holomorphic function
`OnePoint ℂ → ℂ`. -/
theorem not_exists_isNonCritical_onePoint_complex :
    ¬ ∃ F : OnePoint ℂ → ℂ, IsNonCritical F :=
  not_exists_isNonCritical_of_compactSpace

/-- Concrete compactness-sharpness witness on the Riemann sphere `OnePoint ℂ`: `OnePoint ℂ` is a
compact connected Riemann surface admitting no globally non-critical holomorphic function to `ℂ`. -/
theorem compactSpace_and_not_exists_isNonCritical_onePoint_complex :
    CompactSpace (OnePoint ℂ) ∧ ¬ ∃ F : OnePoint ℂ → ℂ, IsNonCritical F :=
  ⟨inferInstance, not_exists_isNonCritical_onePoint_complex⟩

end CompactSharpness

/-! ### 3. Hole-free sharpness on the unit circle `Metric.sphere (0 : ℂ) 1` -/

section HoleSharpness

/-- The hole union of the unit circle `Metric.sphere (0 : ℂ) 1` is the open unit disc
`Metric.ball (0 : ℂ) 1`. -/
theorem holes_sphere_zero_one :
    holes (Metric.sphere (0 : ℂ) 1) = Metric.ball (0 : ℂ) 1 := by
  have hunion := union_holes_eq_filledHull (Metric.sphere (0 : ℂ) 1)
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) 1 := (mem_holes_iff.mp hz).1
    have hz_fill : z ∈ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) := hunion ▸ Or.inr hz
    rw [mem_ball_zero_iff]
    by_contra hnot_lt
    have hz_gt : 1 < ‖z‖ := lt_of_le_of_ne (not_lt.mp hnot_lt) fun h1 ↦
      hz_not_sph (mem_sphere_zero_iff_norm.mpr h1.symm)
    have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hz_gt
    let ray : Set ℂ := (fun t : ℝ ↦ (t : ℂ) * z) '' Ici (1 : ℝ)
    have hz_ray : z ∈ ray := ⟨1, le_rfl, by simp⟩
    have hray_pre : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
    have hray_compl : ray ⊆ (Metric.sphere (0 : ℂ) 1)ᶜ := by
      rintro _ ⟨t, ht1, rfl⟩ hmem
      have ht1' : 1 ≤ t := mem_Ici.mp ht1
      have hnorm : ‖(t : ℂ) * z‖ = 1 := mem_sphere_zero_iff_norm.mp hmem
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (zero_lt_one.trans_le ht1')] at hnorm
      nlinarith
    have hray_bdd : IsBounded ray := (TauCeti.mem_filledHull_iff.mp hz_fill).subset
      (hray_pre.subset_connectedComponentIn hz_ray hray_compl)
    obtain ⟨B, hB⟩ := hray_bdd.subset_closedBall 0
    let t : ℝ := max 1 ((B + 1) / ‖z‖)
    have ht1 : (1 : ℝ) ≤ t := le_max_left _ _
    have hle : ‖(t : ℂ) * z‖ ≤ B := mem_closedBall_zero_iff.mp (hB ⟨t, ht1, rfl⟩)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le ht1)] at hle
    have hge : B + 1 ≤ t * ‖z‖ := (div_le_iff₀ hz_pos).mp (le_max_right 1 ((B + 1) / ‖z‖))
    linarith
  · have hball_fill : Metric.ball (0 : ℂ) 1 ⊆ TauCeti.filledHull (Metric.sphere (0 : ℂ) 1) :=
      TauCeti.subset_filledHull_of_frontier_subset isBounded_ball
        (frontier_ball (0 : ℂ) one_ne_zero).subset
    have hz_not_sph : z ∉ Metric.sphere (0 : ℂ) 1 := fun hsph ↦
      (mem_ball_zero_iff.mp hz).ne (mem_sphere_zero_iff_norm.mp hsph)
    rcases (hunion.symm ▸ hball_fill hz) with hsph | hhole
    · exact (hz_not_sph hsph).elim
    · exact hhole

/-- The unit circle `Metric.sphere (0 : ℂ) 1` has nonempty hole union (`0 ∈ holes (sphere 0 1)`). -/
theorem holes_sphere_zero_one_nonempty : (holes (Metric.sphere (0 : ℂ) 1)).Nonempty :=
  ⟨0, holes_sphere_zero_one.symm ▸ mem_ball_self one_pos⟩

/-- The reciprocal function `z ↦ z⁻¹` is non-critical on an open neighborhood of the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem isNonCriticalOnNhd_inv_sphere :
    IsNonCriticalOnNhd (fun z : ℂ ↦ z⁻¹) (Metric.sphere (0 : ℂ) 1) := by
  refine isNonCriticalOnNhd_iff.mpr ⟨({0}ᶜ : Set ℂ), isOpen_compl_singleton, ?_, ?_⟩
  · intro z hz h0
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simp [mem_singleton_iff.mp h0] at hz1
  · refine (isNonCriticalOn_complex_iff_of_isOpen isOpen_compl_singleton).mpr ⟨?_, ?_⟩
    · exact fun z hz ↦ (differentiableAt_inv (mem_compl_singleton_iff.mp hz)).differentiableWithinAt
    · intro z hz
      have hzne : z ≠ 0 := mem_compl_singleton_iff.mp hz
      rw [deriv_inv]
      exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hzne))

/-- The reciprocal function `z ↦ z⁻¹` belongs to `A(Metric.sphere (0 : ℂ) 1)`. -/
theorem memClassA_inv_sphere : MemClassA (fun z : ℂ ↦ z⁻¹) (Metric.sphere (0 : ℂ) 1) :=
  isNonCriticalOnNhd_inv_sphere.isHolomorphicOnNhd.memClassA

/-- **Hole-free sharpness on `Metric.sphere (0 : ℂ) 1`**: no entire function `F : ℂ → ℂ`
(`MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F`) approximates `z ↦ z⁻¹` within uniform error `1` on the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
theorem not_exists_mdifferentiable_norm_sub_inv_lt_one_sphere :
    ¬ ∃ F : ℂ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖F z - z⁻¹‖ < 1 := by
  rintro ⟨F, hF, hlt⟩
  have hFd : Differentiable ℂ F := mdifferentiable_iff_differentiable.mp hF
  let G : ℂ → ℂ := fun w ↦ 1 - w * F w
  have hGd : Differentiable ℂ G := (differentiable_const 1).sub (differentiable_id.mul hFd)
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖G z‖ < 1 := by
    intro z hz
    have hz1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (hz1.symm ▸ one_pos)
    have hGz : G z = -z * (F z - z⁻¹) := by
      dsimp [G]
      field_simp [hzne]
      ring
    rw [hGz, norm_mul, norm_neg, hz1, one_mul]
    exact hlt z hz
  obtain ⟨z₀, hz₀_sph, hz₀_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ hGd.continuous.norm.continuousOn
  have h0_le : ‖G 0‖ ≤ ‖G z₀‖ :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      hGd.differentiableOn.diffContOnCl
      (fun z hz ↦ hz₀_max (by rwa [frontier_ball (0 : ℂ) one_ne_zero] at hz))
      (subset_closure (mem_ball_self one_pos))
  have h0_eq : ‖G 0‖ = 1 := by simp [G]
  linarith [hsph z₀ hz₀_sph]

/-- The unit circle `Metric.sphere (0 : ℂ) 1` is not a uniform approximation set in `ℂ`. -/
theorem not_isUniformApproxSet_sphere_zero_one :
    ¬ IsUniformApproxSet (Metric.sphere (0 : ℂ) 1) := fun h ↦
  not_exists_mdifferentiable_norm_sub_inv_lt_one_sphere
    ((isUniformApproxSet_iff.mp h).2 _ memClassA_inv_sphere 1 one_pos)

/-- The unit circle `Metric.sphere (0 : ℂ) 1` is not a Carleman approximation set in `ℂ`. -/
theorem not_isCarlemanApproxSet_sphere_zero_one :
    ¬ IsCarlemanApproxSet (Metric.sphere (0 : ℂ) 1) := fun h ↦
  not_isUniformApproxSet_sphere_zero_one h.isUniformApproxSet

end HoleSharpness

/-! ### 4. BEH failure on the oscillating graph closure -/

section BEHCounterexample

/-- The oscillating graph `{x + i (x⁻¹ sin x⁻¹) : x > 0}` in the right half-plane of `ℂ`. -/
def oscGraphSet : Set ℂ :=
  {z : ℂ | ∃ x : ℝ, 0 < x ∧ z = (x : ℂ) + ((x⁻¹ * Real.sin x⁻¹ : ℝ) : ℂ) * Complex.I}

/-- Definitional unfolding of `RiemannSurface.oscGraphSet`. -/
theorem oscGraphSet_def :
    oscGraphSet =
      {z : ℂ | ∃ x : ℝ, 0 < x ∧ z = (x : ℂ) + ((x⁻¹ * Real.sin x⁻¹ : ℝ) : ℂ) * Complex.I} := by
  rw [oscGraphSet]

/-- Membership characterization of `RiemannSurface.oscGraphSet`. -/
@[simp, grind =]
theorem mem_oscGraphSet_iff {z : ℂ} :
    z ∈ oscGraphSet ↔
      ∃ x : ℝ, 0 < x ∧ z = (x : ℂ) + ((x⁻¹ * Real.sin x⁻¹ : ℝ) : ℂ) * Complex.I :=
  Iff.rfl

/-- The closure in `ℂ` of the oscillating graph `oscGraphSet`. -/
noncomputable def oscGraphClosure : Set ℂ :=
  closure oscGraphSet

/-- Definitional unfolding of `RiemannSurface.oscGraphClosure`. -/
theorem oscGraphClosure_def : oscGraphClosure = closure oscGraphSet := by
  rw [oscGraphClosure]

/-- `oscGraphClosure` is a closed subset of `ℂ`. -/
theorem isClosed_oscGraphClosure : IsClosed oscGraphClosure := by
  rw [oscGraphClosure_def]
  exact isClosed_closure

private lemma add_ofReal_mul_I_re (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
  simp

private lemma add_ofReal_mul_I_im (x y : ℝ) : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
  simp

private lemma eq_re_add_im_mul_I {z : ℂ} {y : ℝ} (hy : z.im = y) :
    z = (z.re : ℂ) + (y : ℂ) * Complex.I := by
  apply Complex.ext
  · exact (add_ofReal_mul_I_re z.re y).symm
  · exact hy.trans (add_ofReal_mul_I_im z.re y).symm

private lemma continuousAt_im_sub_osc_of_re_ne_zero {w : ℂ} (hw : w.re ≠ 0) :
    ContinuousAt (fun u : ℂ ↦ u.im - u.re⁻¹ * Real.sin u.re⁻¹) w := by
  have hinv : ContinuousAt (fun u : ℂ ↦ u.re⁻¹) w :=
    Complex.continuous_re.continuousAt.inv₀ hw
  exact Complex.continuous_im.continuousAt.sub
    (hinv.mul (Real.continuous_sin.continuousAt.comp hinv))

private lemma isOpen_re_pos_and_im_ne_osc :
    IsOpen {w : ℂ | 0 < w.re ∧ w.im ≠ w.re⁻¹ * Real.sin w.re⁻¹} := by
  refine isOpen_iff_mem_nhds.mpr fun w ⟨hw_re, hw_im⟩ ↦ ?_
  have hev_re : ∀ᶠ u in 𝓝 w, 0 < u.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw_re
  have hne : w.im - w.re⁻¹ * Real.sin w.re⁻¹ ≠ 0 := sub_ne_zero.mpr hw_im
  have hev_im : ∀ᶠ u in 𝓝 w, u.im - u.re⁻¹ * Real.sin u.re⁻¹ ≠ 0 :=
    (continuousAt_im_sub_osc_of_re_ne_zero hw_re.ne').eventually_ne hne
  exact hev_re.and (hev_im.mono fun _ hu ↦ sub_ne_zero.mp hu)

private lemma notMem_oscGraphClosure_of_re_pos_im_ne {z : ℂ} (hz_re : 0 < z.re)
    (hz_im : z.im ≠ z.re⁻¹ * Real.sin z.re⁻¹) : z ∉ oscGraphClosure := by
  rw [oscGraphClosure_def]
  have hsub : oscGraphSet ⊆ {w : ℂ | 0 < w.re ∧ w.im ≠ w.re⁻¹ * Real.sin w.re⁻¹}ᶜ := by
    rintro w ⟨x, _, rfl⟩ ⟨_, hw_ne⟩
    exact hw_ne (by rw [add_ofReal_mul_I_re, add_ofReal_mul_I_im])
  exact fun hz ↦ closure_minimal hsub isOpen_re_pos_and_im_ne_osc.isClosed_compl hz ⟨hz_re, hz_im⟩

private lemma notMem_oscGraphClosure_of_re_lt_zero {z : ℂ} (hz_re : z.re < 0) :
    z ∉ oscGraphClosure := by
  have hsub : oscGraphSet ⊆ {w : ℂ | 0 ≤ w.re} := by
    rintro w ⟨x, hx, rfl⟩
    change 0 ≤ ((x : ℂ) + ((x⁻¹ * Real.sin x⁻¹ : ℝ) : ℂ) * Complex.I).re
    rw [add_ofReal_mul_I_re]
    exact hx.le
  have hcl : oscGraphClosure ⊆ {w : ℂ | 0 ≤ w.re} := by
    rw [oscGraphClosure_def]
    exact closure_minimal hsub (isClosed_le continuous_const Complex.continuous_re)
  exact fun hz ↦ hz_re.not_ge (hcl hz)

private lemma mem_oscGraphClosure_of_re_eq_zero {z : ℂ} (hz_re : z.re = 0) :
    z ∈ oscGraphClosure := by
  rw [oscGraphClosure_def, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (max (|z.im| / (2 * Real.pi)) (1 / (ε * Real.pi)))
  let n : ℕ := N + 1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hN_le_n : (N : ℝ) < n := by dsimp [n]; push_cast; linarith
  have hy_lt : |z.im| < 2 * Real.pi * n := by
    have h1 : |z.im| / (2 * Real.pi) < n := ((le_max_left _ _).trans_lt hN).trans hN_le_n
    rw [div_lt_iff₀ (by positivity)] at h1
    linarith
  let u₁ : ℝ := 2 * Real.pi * n + Real.pi / 2
  let u₂ : ℝ := 2 * Real.pi * n + 3 * Real.pi / 2
  have hu₁_pos : 0 < u₁ := by dsimp [u₁]; positivity
  have hu₁_lt_u₂ : u₁ < u₂ := by dsimp [u₁, u₂]; linarith [Real.pi_pos]
  have hu₂_pos : 0 < u₂ := hu₁_pos.trans hu₁_lt_u₂
  let x₁ : ℝ := u₂⁻¹
  let x₂ : ℝ := u₁⁻¹
  have hx₁_pos : 0 < x₁ := inv_pos.mpr hu₂_pos
  have hx₁_le_x₂ : x₁ ≤ x₂ := (inv_strictAnti₀ hu₁_pos hu₁_lt_u₂).le
  let g : ℝ → ℝ := fun x ↦ x⁻¹ * Real.sin x⁻¹
  have hg_cont : ContinuousOn g (Icc x₁ x₂) := by
    intro x hx
    have hx_ne : x ≠ 0 := (hx₁_pos.trans_le hx.1).ne'
    exact ((continuousAt_id.inv₀ hx_ne).mul
      (Real.continuous_sin.continuousAt.comp (continuousAt_id.inv₀ hx_ne))).continuousWithinAt
  have hsin_u₁ : Real.sin u₁ = 1 := by
    have heq : u₁ = Real.pi / 2 + n * (2 * Real.pi) := by dsimp [u₁]; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hsin_u₂ : Real.sin u₂ = -1 := by
    have heq : u₂ = Real.pi / 2 + Real.pi + n * (2 * Real.pi) := by dsimp [u₂]; ring
    rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
  have hgx₁ : g x₁ = -u₂ := by
    dsimp [g, x₁]
    rw [inv_inv, hsin_u₂, mul_neg_one]
  have hgx₂ : g x₂ = u₁ := by
    dsimp [g, x₂]
    rw [inv_inv, hsin_u₁, mul_one]
  have hz_im_mem : z.im ∈ Icc (g x₁) (g x₂) := by
    rw [hgx₁, hgx₂]
    have habs := abs_lt.mp hy_lt
    refine ⟨?_, ?_⟩ <;> dsimp [u₁, u₂] <;> linarith [Real.pi_pos]
  obtain ⟨x, hx_mem, hgx⟩ := intermediate_value_Icc hx₁_le_x₂ hg_cont hz_im_mem
  have hx_pos : 0 < x := hx₁_pos.trans_le hx_mem.1
  let w : ℂ := (x : ℂ) + ((g x : ℝ) : ℂ) * Complex.I
  refine ⟨w, ⟨x, hx_pos, rfl⟩, ?_⟩
  have hwz : z - w = -(x : ℂ) := by
    apply Complex.ext
    · simp [w, hz_re]
    · simp [w, hgx]
  rw [dist_eq_norm, hwz, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx_pos]
  have hx₂_lt_ε : x₂ < ε := by
    have h2 : 1 / (ε * Real.pi) < n := ((le_max_right _ _).trans_lt hN).trans hN_le_n
    have h3 : 1 < n * (ε * Real.pi) := (div_lt_iff₀ (mul_pos hε Real.pi_pos)).mp h2
    have h4 : 1 / u₁ < ε := by
      rw [div_lt_iff₀ hu₁_pos]
      dsimp [u₁]
      nlinarith [Real.pi_pos]
    simpa [x₂, one_div] using h4
  exact hx_mem.2.trans_lt hx₂_lt_ε

/-- The oscillating graph closure `oscGraphClosure` has no holes in `ℂ`
(`holes oscGraphClosure = ∅`). -/
theorem holes_oscGraphClosure : holes oscGraphClosure = ∅ := by
  rw [holes_eq_empty_iff_filledHull_eq_self]
  refine Subset.antisymm (fun z hz ↦ ?_) TauCeti.subset_filledHull
  by_contra hzE
  rcases lt_trichotomy z.re 0 with hz_neg | hz_zero | hz_pos
  · let ray : Set ℂ := (fun t : ℝ ↦ z - (t : ℂ)) '' Ici (0 : ℝ)
    have hz_ray : z ∈ ray := ⟨0, le_rfl, by simp⟩
    have hray_pre : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
    have hray_compl : ray ⊆ oscGraphClosureᶜ := by
      rintro _ ⟨t, ht, rfl⟩ hmem
      refine notMem_oscGraphClosure_of_re_lt_zero (z := z - (t : ℂ)) ?_ hmem
      simp only [Complex.sub_re, Complex.ofReal_re]
      linarith [mem_Ici.mp ht]
    have hray_bdd : IsBounded ray := (TauCeti.mem_filledHull_iff.mp hz).subset
      (hray_pre.subset_connectedComponentIn hz_ray hray_compl)
    obtain ⟨B, hB⟩ := hray_bdd.subset_closedBall z
    let t : ℝ := max 0 (B + 1)
    have ht0 : (0 : ℝ) ≤ t := le_max_left _ _
    have hle : ‖(z - (t : ℂ)) - z‖ ≤ B := mem_closedBall_iff_norm.mp (hB ⟨t, ht0, rfl⟩)
    rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0] at hle
    linarith [le_max_right (0 : ℝ) (B + 1)]
  · exact hzE (mem_oscGraphClosure_of_re_eq_zero hz_zero)
  · have hz_im_ne : z.im ≠ z.re⁻¹ * Real.sin z.re⁻¹ := by
      intro heq
      apply hzE
      rw [oscGraphClosure_def]
      exact subset_closure ⟨z.re, hz_pos, eq_re_add_im_mul_I heq⟩
    rcases lt_or_gt_of_ne hz_im_ne with hz_lt | hz_gt
    · let ray : Set ℂ := (fun t : ℝ ↦ z - (t : ℂ) * Complex.I) '' Ici (0 : ℝ)
      have hz_ray : z ∈ ray := ⟨0, le_rfl, by simp⟩
      have hray_pre : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
      have hray_compl : ray ⊆ oscGraphClosureᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hmem
        have hre : (z - (t : ℂ) * Complex.I).re = z.re := by simp
        have him : (z - (t : ℂ) * Complex.I).im = z.im - t := by simp
        exact notMem_oscGraphClosure_of_re_pos_im_ne (by rw [hre]; exact hz_pos)
          (by rw [hre, him]; linarith [mem_Ici.mp ht]) hmem
      have hray_bdd : IsBounded ray := (TauCeti.mem_filledHull_iff.mp hz).subset
        (hray_pre.subset_connectedComponentIn hz_ray hray_compl)
      obtain ⟨B, hB⟩ := hray_bdd.subset_closedBall z
      let t : ℝ := max 0 (B + 1)
      have ht0 : (0 : ℝ) ≤ t := le_max_left _ _
      have hle : ‖(z - (t : ℂ) * Complex.I) - z‖ ≤ B :=
        mem_closedBall_iff_norm.mp (hB ⟨t, ht0, rfl⟩)
      rw [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] at hle
      linarith [le_max_right (0 : ℝ) (B + 1)]
    · let ray : Set ℂ := (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) '' Ici (0 : ℝ)
      have hz_ray : z ∈ ray := ⟨0, le_rfl, by simp⟩
      have hray_pre : IsPreconnected ray := isPreconnected_Ici.image _ (by fun_prop)
      have hray_compl : ray ⊆ oscGraphClosureᶜ := by
        rintro _ ⟨t, ht, rfl⟩ hmem
        have hre : (z + (t : ℂ) * Complex.I).re = z.re := by simp
        have him : (z + (t : ℂ) * Complex.I).im = z.im + t := by simp
        exact notMem_oscGraphClosure_of_re_pos_im_ne (by rw [hre]; exact hz_pos)
          (by rw [hre, him]; linarith [mem_Ici.mp ht]) hmem
      have hray_bdd : IsBounded ray := (TauCeti.mem_filledHull_iff.mp hz).subset
        (hray_pre.subset_connectedComponentIn hz_ray hray_compl)
      obtain ⟨B, hB⟩ := hray_bdd.subset_closedBall z
      let t : ℝ := max 0 (B + 1)
      have ht0 : (0 : ℝ) ≤ t := le_max_left _ _
      have hle : ‖(z + (t : ℂ) * Complex.I) - z‖ ≤ B :=
        mem_closedBall_iff_norm.mp (hB ⟨t, ht0, rfl⟩)
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0] at hle
      linarith [le_max_right (0 : ℝ) (B + 1)]

private lemma exists_mem_holes_oscGraphClosure_union_Icc (n : ℕ) :
    ∃ w ∈ holes (oscGraphClosure ∪ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1),
      ((n : ℝ) + 1) * Real.pi ≤ ‖w‖ := by
  let K : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1
  have hmem_K : ∀ {z : ℂ}, z.im = 0 → z.re ∈ Icc 0 1 → z ∈ K := fun {z} him hre ↦
    ⟨z.re, hre, Complex.ext rfl (by simp [him])⟩
  let m : ℝ := (n : ℝ) + 1
  have hm_ge_one : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge_one
  let a : ℝ := (2 * m * Real.pi + Real.pi)⁻¹
  let x₀ : ℝ := (2 * m * Real.pi + Real.pi / 2)⁻¹
  let b : ℝ := (2 * m * Real.pi)⁻¹
  have h2mpi_pos : 0 < 2 * m * Real.pi := by positivity
  have h2mpi_gt_one : 1 < 2 * m * Real.pi := by nlinarith [Real.two_le_pi]
  have ha_pos : 0 < a := inv_pos.mpr (by linarith [Real.pi_pos])
  have ha_lt_x₀ : a < x₀ := inv_strictAnti₀ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hx₀_lt_b : x₀ < b := inv_strictAnti₀ h2mpi_pos (by linarith [Real.pi_pos])
  have hb_lt_one : b < 1 := inv_lt_one_of_one_lt₀ h2mpi_gt_one
  let g : ℝ → ℝ := fun x ↦ x⁻¹ * Real.sin x⁻¹
  have hga : g a = 0 := by
    have ha_inv : a⁻¹ = ((2 * (n + 1) + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [a, m]
      rw [inv_inv]
      push_cast
      ring
    change a⁻¹ * Real.sin a⁻¹ = 0
    rw [ha_inv, Real.sin_nat_mul_pi, mul_zero]
  have hgb : g b = 0 := by
    have hb_inv : b⁻¹ = ((2 * (n + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [b, m]
      rw [inv_inv]
      push_cast
      ring
    change b⁻¹ * Real.sin b⁻¹ = 0
    rw [hb_inv, Real.sin_nat_mul_pi, mul_zero]
  have hgx₀ : g x₀ = 2 * m * Real.pi + Real.pi / 2 := by
    have hx₀_inv : x₀⁻¹ = Real.pi / 2 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [x₀, m]
      rw [inv_inv]
      push_cast
      ring
    change x₀⁻¹ * Real.sin x₀⁻¹ = 2 * m * Real.pi + Real.pi / 2
    rw [hx₀_inv, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
    dsimp [m]
    push_cast
    ring
  let Ω : Set ℂ := {z : ℂ | z.re ∈ Ioo a b ∧ 0 < z.im ∧ z.im < g z.re}
  let w : ℂ := (x₀ : ℂ) + ((m * Real.pi : ℝ) : ℂ) * Complex.I
  have hw_re : w.re = x₀ := add_ofReal_mul_I_re x₀ (m * Real.pi)
  have hw_im : w.im = m * Real.pi := add_ofReal_mul_I_im x₀ (m * Real.pi)
  have hwΩ : w ∈ Ω := by
    refine ⟨⟨by rw [hw_re]; exact ha_lt_x₀, by rw [hw_re]; exact hx₀_lt_b⟩,
      by rw [hw_im]; positivity, ?_⟩
    rw [hw_re, hw_im, hgx₀]
    linarith [Real.pi_pos]
  have hΩ_open : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.mpr fun z ⟨⟨hza, hzb⟩, hz0, hzg⟩ ↦ ?_
    have hz_pos : 0 < z.re := ha_pos.trans hza
    have hev_a : ∀ᶠ u in 𝓝 z, a < u.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hza
    have hev_b : ∀ᶠ u in 𝓝 z, u.re < b :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds hzb
    have hev_im : ∀ᶠ u in 𝓝 z, 0 < u.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz0
    have hlt_zero : z.im - g z.re < 0 := sub_lt_zero.mpr hzg
    have hev_g : ∀ᶠ u in 𝓝 z, u.im - g u.re < 0 :=
      (continuousAt_im_sub_osc_of_re_ne_zero hz_pos.ne').eventually (isOpen_Iio.mem_nhds hlt_zero)
    filter_upwards [hev_a, hev_b, hev_im, hev_g] with u hua hub hu0 hug
    exact ⟨⟨hua, hub⟩, hu0, sub_lt_zero.mp hug⟩
  have hΩ_bdd : IsBounded Ω := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + a⁻¹)).subset
      fun z ⟨⟨hza, hzb⟩, hz0, hzg⟩ ↦ ?_
    rw [mem_closedBall_zero_iff]
    have hz_pos : 0 < z.re := ha_pos.trans hza
    have hre_abs : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, (hzb.trans hb_lt_one).le⟩
    have him_le : z.im ≤ a⁻¹ := by
      have hsin : g z.re ≤ z.re⁻¹ := by
        dsimp [g]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hz_pos.le) (Real.sin_le_one _)
      exact (hzg.le.trans hsin).trans (inv_anti₀ ha_pos hza.le)
    have him_abs : |z.im| ≤ a⁻¹ := by rw [abs_of_pos hz0]; exact him_le
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hre_abs him_abs)
  have hΩ_disj : ∀ z ∈ Ω, z ∉ oscGraphClosure ∪ K := by
    rintro z ⟨⟨hza, _⟩, hz0, hzg⟩ (hzE | ⟨t, _, htEq⟩)
    · exact notMem_oscGraphClosure_of_re_pos_im_ne (ha_pos.trans hza) hzg.ne hzE
    · have him0 : z.im = 0 := by rw [← htEq]; simp
      linarith
  have hΩ_fr : frontier Ω ⊆ oscGraphClosure ∪ K := by
    let gClamp : ℝ → ℝ := fun x ↦ (max a x)⁻¹ * Real.sin (max a x)⁻¹
    have hgClamp_cont : Continuous gClamp := by
      have hmax_cont : Continuous (fun x : ℝ ↦ max a x) := continuous_const.max continuous_id
      have hmax_ne : ∀ x : ℝ, max a x ≠ 0 := fun x ↦ (ha_pos.trans_le (le_max_left a x)).ne'
      have hinv_cont : Continuous (fun x : ℝ ↦ (max a x)⁻¹) := hmax_cont.inv₀ hmax_ne
      exact hinv_cont.mul (Real.continuous_sin.comp hinv_cont)
    let B : Set ℂ := {u : ℂ | a ≤ u.re ∧ u.re ≤ b ∧ 0 ≤ u.im ∧ u.im ≤ gClamp u.re}
    have hB_closed : IsClosed B :=
      (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le Complex.continuous_re continuous_const).inter
          ((isClosed_le continuous_const Complex.continuous_im).inter
            (isClosed_le Complex.continuous_im
              (show Continuous (fun u : ℂ ↦ gClamp u.re) from
                hgClamp_cont.comp Complex.continuous_re))))
    have hΩ_sub_B : Ω ⊆ B := fun u ⟨⟨hua, hub⟩, hu0, hug⟩ ↦
      ⟨hua.le, hub.le, hu0.le, by simpa [gClamp, max_eq_right hua.le] using hug.le⟩
    intro z hz
    rw [frontier, hΩ_open.interior_eq] at hz
    obtain ⟨hz_cl, hz_not_Ω⟩ := hz
    obtain ⟨hza, hzb, hz0, hzg_clamp⟩ := closure_minimal hΩ_sub_B hB_closed hz_cl
    have hzg : z.im ≤ g z.re := by simpa [gClamp, max_eq_right hza] using hzg_clamp
    have hz_Icc : z.re ∈ Icc 0 1 := ⟨ha_pos.le.trans hza, hzb.trans hb_lt_one.le⟩
    rcases hza.eq_or_lt with hre_a | hza_lt
    · have him0 : z.im = 0 := le_antisymm (by rwa [← hre_a, hga] at hzg) hz0
      exact Or.inr (hmem_K him0 hz_Icc)
    · rcases hzb.eq_or_lt with hre_b | hzb_lt
      · have him0 : z.im = 0 := le_antisymm (by rwa [hre_b, hgb] at hzg) hz0
        exact Or.inr (hmem_K him0 hz_Icc)
      · rcases hz0.eq_or_lt with him0 | hz0_lt
        · exact Or.inr (hmem_K him0.symm hz_Icc)
        · rcases hzg.eq_or_lt with him_g | hzg_lt
          · refine Or.inl ?_
            rw [oscGraphClosure_def]
            exact subset_closure ⟨z.re, ha_pos.trans hza_lt, eq_re_add_im_mul_I him_g⟩
          · exact (hz_not_Ω ⟨⟨hza_lt, hzb_lt⟩, hz0_lt, hzg_lt⟩).elim
  have hw_fill : w ∈ TauCeti.filledHull (oscGraphClosure ∪ K) :=
    TauCeti.subset_filledHull_of_frontier_subset hΩ_bdd hΩ_fr hwΩ
  have hw_holes : w ∈ holes (oscGraphClosure ∪ K) := by
    rcases (union_holes_eq_filledHull (oscGraphClosure ∪ K)).symm ▸ hw_fill with hwEK | hwH
    · exact (hΩ_disj w hwΩ hwEK).elim
    · exact hwH
  refine ⟨w, hw_holes, ?_⟩
  calc ((n : ℝ) + 1) * Real.pi
      = |w.im| := by rw [hw_im, abs_of_pos (by positivity)]
    _ ≤ ‖w‖ := Complex.abs_im_le_norm w

/-- Attaching the compact unit interval `[0, 1] ⊂ ℂ` to `oscGraphClosure` produces an unbounded
hole union `holes (oscGraphClosure ∪ ((↑) '' Icc 0 1))`. -/
theorem not_isBounded_holes_oscGraphClosure_union_Icc :
    ¬ IsBounded (holes (oscGraphClosure ∪ (fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1)) := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_gt (R / Real.pi)
  obtain ⟨w, hw_holes, hw_norm⟩ := exists_mem_holes_oscGraphClosure_union_Icc n
  have hle : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp (hR hw_holes)
  have hgt : R < ((n : ℝ) + 1) * Real.pi := by
    have h1 : R < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    linarith [Real.pi_pos]
  linarith

/-- **BEH counterexample**: the closed oscillating graph closure `oscGraphClosure` does not satisfy
the bounded exhaustion hull property (`¬ HasBEHProperty oscGraphClosure`). -/
theorem not_hasBEHProperty_oscGraphClosure : ¬ HasBEHProperty oscGraphClosure := by
  intro hBEH
  have hK : IsCompact ((fun t : ℝ ↦ (t : ℂ)) '' Icc 0 1) :=
    isCompact_Icc.image Complex.continuous_ofReal
  have hcomp := (hasBEHProperty_iff.mp hBEH).2 _ hK
  exact not_isBounded_holes_oscGraphClosure_union_Icc (hcomp.isBounded.subset subset_closure)

end BEHCounterexample

end RiemannSurface

end
