/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.BesselWolff
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Solution
public import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedPLaplacian.Truncation

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Regular

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

/-!
# Smooth Mollification, Capacity Covers, and Master Capacity-Chebyshev Inequality

Foundational mollification and relative Sobolev $p$-capacity infrastructure for
`HasWeakDirichletGrad` functions and $p$-capacity diffuse measures on open subsets of
$\mathbb{R}^N$:

1. Smooth mollification of compactly supported $C^1(\Omega)$ functions into smooth test functions
   $\mathcal{D}(\Omega, \mathbb{R})$ in uniform $C^1$ norm, and global $C_b^\infty(\mathbb{R}^N)$
   approximation of bounded continuous functions uniformly on compact sets while preserving
   pointwise bounds and global gradient bounds.
2. Compact-cover Minkowski capacity estimates via smooth transition cutoffs, inner-regularity
   reduction from compact capacity-null sets to finite $p$-capacity diffuse measures, smooth test
   function upgrades, and the master capacity-Chebyshev covering lemma for `HasWeakDirichletGrad`
   functions, yielding $\nu$-a.e. vanishing of zero-gradient elements, fast-convergence $\nu$-a.e.
   stability, and pointwise Cauchy convergence of fast test-function sequences outside a
   capacity-null exceptional set.

## Main declarations

* `TauCeti.PDE.opens_interior_eq_mk`: identifies `Opens.interior Ω` with `⟨Ω, hΩ⟩` for open `Ω`.
* `TauCeti.PDE.exists_testFunction_approx_of_contDiff_one`: uniform $C^1$ mollification of
  compactly supported $C^1(\Omega)$ functions by smooth test functions `𝓓(⟨Ω, hΩ⟩, ℝ)`.
* `TauCeti.PDE.exists_contDiff_bounded_approx_on_compact`: smooth global approximation of bounded
  continuous functions uniformly on a compact set with preserved bound and bounded gradient.
* `TauCeti.PDE.exists_evenSmoothCutoff`: constructs a nonnegative $C^\infty$ transition cutoff
  vanishing on $[-1/2, 1/2]$ and equal to $1$ on $(-\infty, -1] \cup [1, \infty)$ with bounded
  derivative.
* `TauCeti.PDE.exists_relSobolevCapacity_compact_le_const`: compact-cover Minkowski estimate
  bounding `relSobolevCapacity volume p K ⟨Ω, hΩ⟩` by partial sums of gradient $L^p$ norms.
* `TauCeti.PDE.measure_eq_zero_of_forall_compact_relSobolevCapacity_zero`: inner-regularity
  reduction showing a finite $p$-capacity diffuse measure vanishes on any measurable
  $E \subseteq \Omega$ all of whose compact subsets have zero relative Sobolev $p$-capacity.
* `TauCeti.PDE.exists_testFunctionSeq_of_hasWeakDirichletGrad`: upgrades `HasWeakDirichletGrad`
  approximations from $C_c^1(\Omega)$ to smooth test functions `𝓓(⟨Ω, hΩ⟩, ℝ)`.
* `TauCeti.PDE.exists_open_cover_of_hasWeakDirichletGrad`: master capacity-Chebyshev open covering
  of `{x ∈ Ω | t < |w x|}` up to $\nu$-null sets for every finite $p$-capacity diffuse measure
  $\nu$.
* `TauCeti.PDE.ae_eq_zero_of_hasWeakDirichletGrad_zero`: a `HasWeakDirichletGrad` function with
  zero weak gradient vanishes $\nu$-a.e. on $\Omega$ for every finite $p$-capacity diffuse measure.
* `TauCeti.PDE.ae_tendsto_zero_of_hasWeakDirichletGrad_fast`: geometric $4^{-n}$ decay of gradient
  $L^p(\Omega)$ norms implies $\nu$-a.e. convergence to $0$ on $\Omega$.
* `TauCeti.PDE.ae_cauchy_of_testFunctionSeq_fast`: fast Cauchy test-function sequences are
  pointwise Cauchy outside a measurable subset of $\Omega$ whose compact subsets have zero
  relative Sobolev $p$-capacity.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Pointwise
open scoped Topology

namespace TauCeti.PDE

/-! ### 1. Smooth Mollification Helpers -/

section Mollification

variable {N : ℕ}

/-- When `Ω` is open, `Opens.interior Ω` equals `⟨Ω, hΩ⟩`. -/
theorem opens_interior_eq_mk {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) :
    Opens.interior Ω = ⟨Ω, hΩ⟩ := by
  ext x; simp [hΩ.interior_eq]

/-- Uniform `C¹` mollification of a compactly supported `C¹` function on an open set `Ω` by a
smooth test function `ψ ∈ 𝓓(Ω, ℝ)`. -/
theorem exists_testFunction_approx_of_contDiff_one
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (htsub : tsupport φ ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∀ x, |ψ x - φ x| ≤ ε) ∧
      ∀ x, ‖gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient φ x‖ ≤ ε := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hsupp.exists_thickening_subset_open hΩ htsub
    have huc_φ : UniformContinuous φ := hsupp.uniformContinuous_of_continuous hφ.continuous
    have huc_df : UniformContinuous (fderiv ℝ φ) :=
      (hsupp.fderiv ℝ).uniformContinuous_of_continuous (hφ.continuous_fderiv one_ne_zero)
    obtain ⟨δ₁, hδ₁, hφ_uc⟩ := Metric.uniformContinuous_iff.mp huc_φ ε hε
    obtain ⟨δ₂, hδ₂, hdf_uc⟩ := Metric.uniformContinuous_iff.mp huc_df ε hε
    set δ : ℝ := min (r₀ / 2) (min δ₁ δ₂)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₀_pos) (lt_min hδ₁ hδ₂)
    have hδ_lt_r₀ : δ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
    let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
      ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let ψf : EuclideanSpace ℝ (Fin N) → ℝ := (ρ.normed volume) ⋆[L, volume] φ
    have hψ_cd : ContDiff ℝ ∞ ψf :=
      ρ.hasCompactSupport_normed.contDiff_convolution_left L ρ.contDiff_normed
        hφ.continuous.locallyIntegrable
    have hK_add : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin N)) δ + tsupport φ) :=
      (isCompact_closedBall 0 δ).add hsupp
    have hsupp_sub : Function.support ψf ⊆ closedBall 0 δ + tsupport φ := by
      refine (support_convolution_subset (L := L)).trans ?_
      refine Set.add_subset_add ?_ subset_closure
      rw [ρ.support_normed_eq]
      exact Metric.ball_subset_closedBall
    have hψ_supp : HasCompactSupport ψf :=
      HasCompactSupport.of_support_subset_isCompact hK_add hsupp_sub
    have hψ_tsub : tsupport ψf ⊆ Ω := by
      refine (closure_minimal hsupp_sub hK_add.isClosed).trans ?_
      rintro z ⟨u, hu, v, hv, rfl⟩
      refine hr₀_sub (Metric.mem_thickening_iff.mpr ⟨v, hv, ?_⟩)
      simpa [dist_eq_norm] using (mem_closedBall_zero_iff.mp hu).trans_lt hδ_lt_r₀
    refine ⟨⟨ψf, hψ_cd, hψ_supp, hψ_tsub⟩, fun x ↦ ?_, fun x ↦ ?_⟩
    · have h1 : dist (ψf x) (φ x) ≤ ε :=
        ρ.dist_normed_convolution_le hφ.continuous.aestronglyMeasurable fun y hy ↦
          (hφ_uc ((Metric.mem_ball.mp hy).trans_le
            ((min_le_right _ _).trans (min_le_left _ _)))).le
      simpa [Real.dist_eq] using h1
    · have hfd : fderiv ℝ ψf x =
          ((ρ.normed volume) ⋆[L.precompR (EuclideanSpace ℝ (Fin N)), volume] (fderiv ℝ φ)) x :=
        (hsupp.hasFDerivAt_convolution_right L ρ.continuous_normed.locallyIntegrable hφ x).fderiv
      have hfd_eq : fderiv ℝ ψf x =
          ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (fderiv ℝ φ)) x := by
        rw [hfd]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        ext v; rfl
      have hdist : dist (fderiv ℝ ψf x) (fderiv ℝ φ x) ≤ ε := by
        rw [hfd_eq]
        exact ρ.dist_normed_convolution_le
          (hφ.continuous_fderiv one_ne_zero).aestronglyMeasurable fun y hy ↦
            (hdf_uc ((Metric.mem_ball.mp hy).trans_le
              ((min_le_right _ _).trans (min_le_right _ _)))).le
      have hgrad_sub : gradient ψf x - gradient φ x =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm
            (fderiv ℝ ψf x - fderiv ℝ φ x) := by
        simp [gradient, map_sub]
      change ‖gradient ψf x - gradient φ x‖ ≤ ε
      rw [hgrad_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm]
      exact hdist
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hφ0 : φ = 0 := funext fun x ↦ by
      by_contra hx
      have : x ∈ tsupport φ := subset_closure hx
      rw [hne] at this; exact this
    refine ⟨0, fun x ↦ by simp [hφ0, hε.le], fun x ↦ ?_⟩
    have hg0 : gradient (0 : EuclideanSpace ℝ (Fin N) → ℝ) x = 0 := by simp [gradient]
    change ‖gradient (0 : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient φ x‖ ≤ ε
    rw [hφ0, hg0, sub_self, norm_zero]; exact hε.le

/-- Smooth bounded global approximation of a bounded continuous function uniformly within `ε > 0`
on a compact set `K`, preserving the global pointwise bound `|η x| ≤ M` and having globally
bounded gradient. -/
theorem exists_contDiff_bounded_approx_on_compact
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : Continuous ψ) {M : ℝ}
    (hψM : ∀ x, |ψ x| ≤ M) {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ ∞ η ∧ (∀ x, |η x| ≤ M) ∧
      (∃ G : ℝ, ∀ x, ‖gradient η x‖ ≤ G) ∧
      ∀ x ∈ K, |η x - ψ x| ≤ ε := by
  have huc : UniformContinuousOn ψ (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hψ.continuousOn
  obtain ⟨δ₀, hδ₀, hψ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  set δ : ℝ := min 1 δ₀
  have hδ_pos : 0 < δ := lt_min one_pos hδ₀
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin N)) :=
    ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let η : EuclideanSpace ℝ (Fin N) → ℝ := (ρ.normed volume) ⋆[L, volume] ψ
  have hη_cd : ContDiff ℝ ∞ η :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left L ρ.contDiff_normed hψ.locallyIntegrable
  have hη_bdd : ∀ x, |η x| ≤ M := fun x ↦ by
    change ‖∫ t, (ρ.normed volume t) * ψ (x - t) ∂volume‖ ≤ M
    calc ‖∫ t, (ρ.normed volume t) * ψ (x - t) ∂volume‖
        ≤ ∫ t, ‖(ρ.normed volume t) * ψ (x - t)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ρ.normed volume t * M ∂volume := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((ρ.integrable_normed).mul_const M) (Eventually.of_forall fun t ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left (hψM (x - t)) (ρ.nonneg_normed t)
      _ = M := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  have hη_grad : ∃ G : ℝ, ∀ x, ‖gradient η x‖ ≤ G := by
    have hfd_int : Integrable (fun t ↦ ‖fderiv ℝ (ρ.normed volume) t‖) volume :=
      (((ρ.contDiff_normed (n := 1)).continuous_fderiv
        one_ne_zero).norm).integrable_of_hasCompactSupport
          ((ρ.hasCompactSupport_normed.fderiv ℝ).norm)
    refine ⟨(∫ t, ‖fderiv ℝ (ρ.normed volume) t‖ ∂volume) * M, fun x ↦ ?_⟩
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    have hfd := ((ρ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left L
      (ρ.contDiff_normed (μ := volume) (n := 1)) (hψ.locallyIntegrable (μ := volume)) x).fderiv
    rw [hfd]
    change ‖∫ t, (L.precompL (EuclideanSpace ℝ (Fin N)))
      (fderiv ℝ (ρ.normed volume) t) (ψ (x - t)) ∂volume‖ ≤ _
    calc ‖∫ t, (L.precompL (EuclideanSpace ℝ (Fin N)))
            (fderiv ℝ (ρ.normed volume) t) (ψ (x - t)) ∂volume‖
        ≤ ∫ t, ‖(L.precompL (EuclideanSpace ℝ (Fin N)))
            (fderiv ℝ (ρ.normed volume) t) (ψ (x - t))‖ ∂volume :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖fderiv ℝ (ρ.normed volume) t‖ * M ∂volume := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (hfd_int.mul_const M) (Eventually.of_forall fun t ↦ ?_)
          have hnorm_sm : ‖(L.precompL (EuclideanSpace ℝ (Fin N)))
              (fderiv ℝ (ρ.normed volume) t) (ψ (x - t))‖ =
              |ψ (x - t)| * ‖fderiv ℝ (ρ.normed volume) t‖ := by
            have hsm : (L.precompL (EuclideanSpace ℝ (Fin N)))
                (fderiv ℝ (ρ.normed volume) t) (ψ (x - t)) =
                ψ (x - t) • fderiv ℝ (ρ.normed volume) t := by
              ext v; simp [L, mul_comm]
            rw [hsm, norm_smul, Real.norm_eq_abs]
          dsimp only
          rw [hnorm_sm, mul_comm]
          exact mul_le_mul_of_nonneg_left (hψM (x - t)) (norm_nonneg _)
      _ = (∫ t, ‖fderiv ℝ (ρ.normed volume) t‖ ∂volume) * M := integral_mul_const M _
  refine ⟨η, hη_cd, hη_bdd, hη_grad, fun x hx ↦ ?_⟩
  have hdist : dist (η x) (ψ x) ≤ ε :=
    ρ.dist_normed_convolution_le hψ.aestronglyMeasurable fun y hy ↦ by
      have hy_lt : dist y x < δ := by simpa [ρ] using hy
      have hy_cth : y ∈ cthickening 1 K :=
        mem_cthickening_of_dist_le y x 1 K hx (hy_lt.le.trans (min_le_left _ _))
      exact (hψ_uc y hy_cth x (self_subset_cthickening _ hx)
        (hy_lt.trans_le (min_le_right _ _))).le
  simpa [Real.dist_eq] using hdist

end Mollification

/-! ### 2. Capacity Covers and Master Capacity-Chebyshev Inequality -/

section CapacityTheory

variable {N : ℕ}

private lemma sum_half_pow_le_two (M : ℕ) : ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num)]
  have h : ((1 / 2 : ℝ) ^ M - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ M := by ring
  rw [h]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
  linarith

private lemma tendsto_ofReal_rpow_zero {p : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun m ↦ ENNReal.ofReal ((a m) ^ p)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m ↦ (a m) ^ p) atTop (𝓝 0) := by
    have hc := (Real.continuous_rpow_const hp.le).continuousAt (x := 0) |>.tendsto.comp ha
    rw [Real.zero_rpow hp.ne'] at hc
    exact hc
  have h1 := ENNReal.continuous_ofReal.continuousAt (x := 0) |>.tendsto.comp h0
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1

/-- A nonnegative `C^∞` transition function vanishing on `[-1/2, 1/2]` and equal to `1` on
`(-∞, -1] ∪ [1, ∞)` with derivative globally bounded by some `M₀ > 0`. -/
theorem exists_evenSmoothCutoff :
    ∃ (θ : ℝ → ℝ) (M₀ : ℝ), 0 < M₀ ∧ ContDiff ℝ ∞ θ ∧ (∀ t, 0 ≤ θ t) ∧
      (∀ t, |t| ≤ 1 / 2 → θ t = 0) ∧ (∀ t, 1 ≤ |t| → θ t = 1) ∧
      ∀ t, ‖deriv θ t‖ ≤ M₀ := by
  let θ : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 * t - 1) + Real.smoothTransition (-2 * t - 1)
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hθ_cd : ContDiff ℝ ∞ θ :=
    (hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).add
      (hst.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hθ_cd.continuous_deriv (by simp)).continuousOn
  refine ⟨θ, max M 0 + 1, by positivity, hθ_cd,
    fun t ↦ add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have h1 : 2 * t - 1 ≤ 0 := by linarith [(abs_le.mp ht).2]
    have h2 : -2 * t - 1 ≤ 0 := by linarith [(abs_le.mp ht).1]
    dsimp only [θ]
    rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2, add_zero]
  · rcases le_abs.mp ht with hpos | hneg
    · have h1 : 1 ≤ 2 * t - 1 := by linarith
      have h2 : -2 * t - 1 ≤ 0 := by linarith
      dsimp only [θ]
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2, add_zero]
    · have h1 : 2 * t - 1 ≤ 0 := by linarith
      have h2 : 1 ≤ -2 * t - 1 := by linarith
      dsimp only [θ]
      rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.one_of_one_le h2, zero_add]
  · by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · exact (hM t ht).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
    · have hzero : deriv θ t = 0 := by
        simp only [mem_Icc, not_and_or, not_le] at ht
        rcases ht with hlt | hgt
        · exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
            (Iio_mem_nhds hlt) fun s hs ↦ by
              have h1 : 2 * s - 1 ≤ 0 := by linarith [mem_Iio.mp hs]
              have h2 : 1 ≤ -2 * s - 1 := by linarith [mem_Iio.mp hs]
              dsimp only [θ]
              rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.one_of_one_le h2,
                zero_add])).deriv
        · exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq (eventually_of_mem
            (Ioi_mem_nhds hgt) fun s hs ↦ by
              have h1 : 1 ≤ 2 * s - 1 := by linarith [mem_Ioi.mp hs]
              have h2 : -2 * s - 1 ≤ 0 := by linarith [mem_Ioi.mp hs]
              dsimp only [θ]
              rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2,
                add_zero])).deriv
      rw [hzero, norm_zero]; positivity

/-- Compact-cover Minkowski capacity bound: there is a universal constant `M₀ > 0` such that for
every `1 ≤ p`, open set `Ω`, compact set `K`, `B ≥ 0`, and test functions `f : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)`
covering `K ⊆ ⋃ i, {x | 1 < |f i x|}` whose gradient `L^p(Ω)` norms have finite partial sums
bounded by `B`, one has `relSobolevCapacity volume p K ⟨Ω, hΩ⟩ ≤ ENNReal.ofReal ((M₀ * B) ^ p)`. -/
theorem exists_relSobolevCapacity_compact_le_const :
    ∃ M₀ : ℝ, 0 < M₀ ∧
      ∀ {p : ℝ}, 1 ≤ p → ∀ {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
        {K : Set (EuclideanSpace ℝ (Fin N))}, IsCompact K →
        ∀ (f : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)) {B : ℝ}, 0 ≤ B →
          K ⊆ ⋃ i, {x | 1 < |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x|} →
          (∀ S : Finset ℕ,
            ∑ i ∈ S, (eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ B) →
          MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ ≤
            ENNReal.ofReal ((M₀ * B) ^ p) := by
  obtain ⟨θ, M₀, hM₀_pos, hθ_cd, hθ_nn, hθ_zero, hθ_one, hθ_deriv⟩ := exists_evenSmoothCutoff
  refine ⟨M₀, hM₀_pos, fun {p} hp {Ω} hΩ {K} hK f {B} hB hcov hsum ↦ ?_⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hpE_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hpE_neTop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hopen : ∀ i, IsOpen {x | 1 < |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x|} := fun i ↦
    isOpen_lt continuous_const (f i).contDiff.continuous.abs
  obtain ⟨S, hSK⟩ := hK.elim_finite_subcover
    (fun i ↦ {x | 1 < |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x|}) hopen hcov
  have hmk : ∀ i, ∃ g : 𝓓(⟨Ω, hΩ⟩, ℝ), (∀ x, g x = θ (f i x)) ∧
      ∀ x, ‖gradient (g : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤
        M₀ * ‖gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ) x‖ := fun i ↦ by
    have hsupp : Function.support (fun x ↦ θ (f i x)) ⊆
        Function.support (f i : EuclideanSpace ℝ (Fin N) → ℝ) := fun x hx ↦ by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      exact fun h0 ↦ hx (by rw [h0]; exact hθ_zero 0 (by norm_num))
    refine ⟨⟨_, hθ_cd.comp (f i).contDiff,
      (f i).hasCompactSupport.mono' (hsupp.trans subset_closure),
      (closure_mono hsupp).trans (f i).tsupport_subset⟩, fun _ ↦ rfl, fun x ↦ ?_⟩
    have hfd : fderiv ℝ (fun y ↦ θ (f i y)) x =
        (deriv θ (f i x)) • fderiv ℝ (f i : EuclideanSpace ℝ (Fin N) → ℝ) x :=
      ((hθ_cd.differentiable (by simp) (f i x)).hasDerivAt.comp_hasFDerivAt
        x ((f i).contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv]
    change ‖fderiv ℝ (fun y ↦ θ (f i y)) x‖ ≤ _
    rw [hfd, norm_smul]
    exact mul_le_mul_of_nonneg_right (hθ_deriv (f i x)) (norm_nonneg _)
  choose g hg_eq hg_grad using hmk
  let ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) := ∑ i ∈ S, g i
  have hsum_eval : ∀ (T : Finset ℕ) (x : EuclideanSpace ℝ (Fin N)),
      ((∑ i ∈ T, g i : 𝓓(⟨Ω, hΩ⟩, ℝ)) : EuclideanSpace ℝ (Fin N) → ℝ) x =
        ∑ i ∈ T, g i x := fun T x ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
  have hψ_eval : ∀ x, (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x = ∑ i ∈ S, g i x := hsum_eval S
  have hψ_ge : ∀ x ∈ K, 1 ≤ ψ x := fun x hx ↦ by
    rcases mem_iUnion₂.mp (hSK hx) with ⟨i, hiS, hi⟩
    rw [hψ_eval x]
    calc (1 : ℝ) = g i x := (hg_eq i x ▸ hθ_one _ hi.le).symm
      _ ≤ ∑ j ∈ S, g j x :=
        Finset.single_le_sum (fun j _ ↦ hg_eq j x ▸ hθ_nn _) hiS
  have hgrad_sum : ∀ x, gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x =
      ∑ i ∈ S, gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ) x := fun x ↦ by
    have hfun : (ψ : EuclideanSpace ℝ (Fin N) → ℝ) =
        ∑ i ∈ S, (g i : EuclideanSpace ℝ (Fin N) → ℝ) := funext fun y ↦ by
      rw [hψ_eval y, Finset.sum_apply]
    rw [hfun]
    simp only [gradient, fderiv_sum fun i _ ↦ (g i).contDiff.differentiable (by simp) x, map_sum]
  have hgi_mem : ∀ i, MemLp (gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
      (volume.restrict Ω) := fun i ↦
    (((g i).contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      (((g i).hasCompactSupport.fderiv ℝ).comp_left (map_zero _))).restrict Ω
  have hfi_mem : ∀ i, MemLp (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
      (volume.restrict Ω) := fun i ↦
    (((f i).contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      (((f i).hasCompactSupport.fderiv ℝ).comp_left (map_zero _))).restrict Ω
  have heLp_le : eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
      (volume.restrict Ω) ≤ ENNReal.ofReal (M₀ * B) := by
    have h1 : eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤
        ∑ i ∈ S, eLpNorm (gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω) := by
      have heq : gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) =
          ∑ i ∈ S, gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ) := funext fun x ↦ by
        rw [hgrad_sum x, Finset.sum_apply]
      rw [heq]
      exact eLpNorm_sum_le hpE_ge
    have h2 : ∀ i, eLpNorm (gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
        (volume.restrict Ω) ≤ ENNReal.ofReal M₀ *
          eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
            (volume.restrict Ω) := fun i ↦ by
      calc eLpNorm (gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
              (volume.restrict Ω)
          ≤ eLpNorm (M₀ • gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω) :=
            eLpNorm_mono (hgi_mem i).aestronglyMeasurable fun x ↦ by
              change ‖gradient (g i : EuclideanSpace ℝ (Fin N) → ℝ) x‖ ≤
                ‖M₀ • gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ) x‖
              rw [norm_smul, Real.norm_of_nonneg hM₀_pos.le]; exact hg_grad i x
        _ = ENNReal.ofReal M₀ * eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω) := by
            rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hM₀_pos.le]
    refine h1.trans ((Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_)
    rw [← Finset.mul_sum]
    have hfin_sum : ∑ i ∈ S, eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.sum_ne_top.mpr fun i _ ↦ (hfi_mem i).eLpNorm_ne_top
    have htoReal : (∑ i ∈ S, eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ B := by
      rw [ENNReal.toReal_sum fun i _ ↦ (hfi_mem i).eLpNorm_ne_top]; exact hsum S
    rw [ENNReal.ofReal_mul hM₀_pos.le]
    exact mul_le_mul_of_nonneg_left ((ENNReal.le_ofReal_iff_toReal_le hfin_sum hB).mpr htoReal)
      zero_le
  calc MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩
      ≤ ∫⁻ x in (⟨Ω, hΩ⟩ : Opens _),
          ‖gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x‖ₑ ^ p ∂volume :=
        MeasureTheory.relSobolevCapacity_le_lintegral volume p hψ_ge
    _ = (eLpNorm (gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p)
          (volume.restrict Ω)) ^ p := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE_ne0 hpE_neTop
            (ψ.contDiff.continuous_gradient (by simp)).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne',
          ENNReal.rpow_one]
        rfl
    _ ≤ (ENNReal.ofReal (M₀ * B)) ^ p := ENNReal.rpow_le_rpow heLp_le hp_pos.le
    _ = ENNReal.ofReal ((M₀ * B) ^ p) :=
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM₀_pos.le hB) hp_pos.le

/-- Inner-regularity reduction: if every compact subset of a measurable set `E ⊆ Ω` has zero
relative Sobolev `p`-capacity in `Ω`, then every finite `p`-capacity diffuse measure on `Ω`
assigns zero mass to `E`. -/
theorem measure_eq_zero_of_forall_compact_relSobolevCapacity_zero
    {p : ℝ} {Ω E : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) (hEm : MeasurableSet E) (hEΩ : E ⊆ Ω)
    (hcap : ∀ K ⊆ E, IsCompact K →
      MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ = 0) :
    ν E = 0 := by
  have hμ : (ν.restrict Ω) E = 0 := by
    rw [hEm.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top (ν.restrict Ω) E)]
    refine iSup₂_eq_bot.mpr fun K hKE ↦ iSup_eq_bot.mpr fun hK ↦ ?_
    rw [Measure.restrict_apply hK.measurableSet, inter_eq_left.mpr (hKE.trans hEΩ)]
    exact isPCapDiffuseOn_iff.mp hν K hK.measurableSet (hKE.trans hEΩ) (by
      rw [opens_interior_eq_mk hΩ]
      exact le_antisymm ((MeasureTheory.relSobolevOuterCapacity_le_relSobolevCapacity volume p
        K ⟨Ω, hΩ⟩).trans_eq (hcap K hKE hK)) zero_le)
  rwa [Measure.restrict_apply hEm, inter_eq_left.mpr hEΩ] at hμ

/-- Upgrade a `HasWeakDirichletGrad` function's `C_c^1(Ω)` approximating sequence to smooth test
functions `ψSeq : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)`. -/
theorem exists_testFunctionSeq_of_hasWeakDirichletGrad
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) :
    ∃ ψSeq : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ),
      Tendsto (fun j ↦ eLpNorm (fun x ↦ ψSeq j x - w x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun j ↦ eLpNorm (fun x ↦ gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
        IsPCapDiffuseOn p Ω ν →
        ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun j ↦ (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x)
          atTop (𝓝 (w x)) := by
  rcases hasWeakDirichletGrad_iff.mp hw with
    ⟨_, _, _, _, φSeq, hφ_reg, hφ_val, hφ_grad, hφ_ae⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hvol_fin : volume Ω ≠ (∞ : ℝ≥0∞) := hΩb.measure_lt_top.ne
  have hmk : ∀ j : ℕ, ∃ ψ : 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∀ x, |ψ x - φSeq j x| ≤ 1 / ((j : ℝ) + 1)) ∧
      ∀ x, ‖gradient (ψ : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient (φSeq j) x‖ ≤
        1 / ((j : ℝ) + 1) := fun j ↦
    exists_testFunction_approx_of_contDiff_one hΩ (hφ_reg j).1 (hφ_reg j).2.1 (hφ_reg j).2.2
      (by positivity)
  choose ψSeq hψ_v hψ_g using hmk
  have hconst_tend : Tendsto (fun j : ℕ ↦ (volume.restrict Ω Set.univ) ^ p⁻¹ *
      ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.continuousAt (x := 0)).tendsto.comp
          tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (by simpa [Measure.restrict_apply_univ] using hvol_fin)))
  refine ⟨ψSeq, ?_, ?_, fun ν hνf hνd ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hconst_tend.add hφ_val) (fun _ ↦ zero_le) fun j ↦ ?_
    have hsplit : (fun x ↦ ψSeq j x - w x) =
        (fun x ↦ ψSeq j x - φSeq j x) + fun x ↦ φSeq j x - w x := by ext x; simp
    rw [hsplit]
    refine (eLpNorm_add_le hpE_ge).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_le_of_ae_bound
      ((ψSeq j).contDiff.continuous.sub (hφ_reg j).1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hψ_v j x)).trans ?_
    simp [ENNReal.toReal_ofReal hp_pos.le, one_div]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hconst_tend.add hφ_grad) (fun _ ↦ zero_le) fun j ↦ ?_
    have hsplit : (fun x ↦ gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x) =
        (fun x ↦ gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gradient (φSeq j) x) +
        fun x ↦ gradient (φSeq j) x - gw x := by funext x; simp
    rw [hsplit]
    refine (eLpNorm_add_le hpE_ge).trans (add_le_add ?_ le_rfl)
    refine (eLpNorm_le_of_ae_bound
      (((ψSeq j).contDiff.continuous_gradient (by simp)).sub
        ((hφ_reg j).1.continuous_gradient one_ne_zero)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ hψ_g j x)).trans ?_
    simp [ENNReal.toReal_ofReal hp_pos.le, one_div]
  · filter_upwards [hφ_ae ν hνf hνd] with x hx
    have hdiff : Tendsto (fun j ↦ (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - φSeq j x)
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ hψ_v j x) tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hdiff.add hx

/-- **Master Capacity-Chebyshev Lemma**: for any `HasWeakDirichletGrad p Ω w gw`, threshold `t > 0`,
and slack `ε > 0`, there is a sequence of test functions `f : ℕ → 𝓓(Ω, ℝ)` whose gradient `L^p`
norms have partial sums bounded by `(2 / t) ‖gw‖_{L^p(Ω)} + ε` and whose open union
`⋃ i, {|f i| > 1}` covers `{x ∈ Ω | t < |w x|}` up to a `ν`-null set for every finite `p`-capacity
diffuse measure `ν`. -/
theorem exists_open_cover_of_hasWeakDirichletGrad
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {w : EuclideanSpace ℝ (Fin N) → ℝ}
    {gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hw : HasWeakDirichletGrad p Ω w gw) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ f : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∀ S : Finset ℕ,
        ∑ i ∈ S, (eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (2 / t) * (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal + ε) ∧
      ∀ ν : Measure (EuclideanSpace ℝ (Fin N)), IsFiniteMeasure (ν.restrict Ω) →
        IsPCapDiffuseOn p Ω ν →
        ν ({x ∈ Ω | t < |w x|} \
          ⋃ i, {x | 1 < |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x|}) = 0 := by
  have hpE_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hgw_mem : MemLp gw (ENNReal.ofReal p) (volume.restrict Ω) :=
    (hasWeakDirichletGrad_iff.mp hw).2.2.1
  obtain ⟨ψSeq, _, hψ_grad, hψ_ae⟩ := exists_testFunctionSeq_of_hasWeakDirichletGrad hp hΩ hΩb hw
  set δ : ℝ := ε * t / 10
  have hδ_pos : 0 < δ := by positivity
  have hex_seq : ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ k : ℕ,
      eLpNorm (fun x ↦ gradient (ψSeq (idx k) : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x)
        (ENNReal.ofReal p) (volume.restrict Ω) < ENNReal.ofReal (δ / 2 * (1 / 4 : ℝ) ^ k) := by
    have hstep : ∀ k m : ℕ, ∃ j > m,
        eLpNorm (fun x ↦ gradient (ψSeq j : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x)
          (ENNReal.ofReal p) (volume.restrict Ω) < ENNReal.ofReal (δ / 2 * (1 / 4 : ℝ) ^ k) := by
      intro k m
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ / 2 * (1 / 4 : ℝ) ^ k) :=
        ENNReal.ofReal_pos.mpr (by positivity)
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hψ_grad.eventually (Iio_mem_nhds hpos))
      exact ⟨max N₀ (m + 1), by omega, hN₀ _ (le_max_left _ _)⟩
    choose next hnext_gt hnext_lt using hstep
    let idx : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
    refine ⟨idx, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (idx k), fun k ↦ ?_⟩
    cases k with
    | zero => exact hnext_lt 0 0
    | succ k => exact hnext_lt (k + 1) (idx k)
  obtain ⟨idx, hidx_mono, hidx_lt⟩ := hex_seq
  let f : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun i ↦
    match i with
    | 0 => (2 / t) • ψSeq (idx 0)
    | k + 1 => ((2 : ℝ) ^ (k + 2) / t) • (ψSeq (idx (k + 1)) - ψSeq (idx k))
  have hgrad_smul : ∀ (c : ℝ) (φ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      gradient ((c • φ : 𝓓(⟨Ω, hΩ⟩, ℝ)) : EuclideanSpace ℝ (Fin N) → ℝ) =
        fun x ↦ c • gradient (φ : EuclideanSpace ℝ (Fin N) → ℝ) x := fun c φ ↦ by
    funext x
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ (fun y ↦ c * φ y) x) = _
    have hd : HasFDerivAt (fun y ↦ c * φ y) (c • fderiv ℝ (φ : EuclideanSpace ℝ (Fin N) → ℝ) x) x :=
      ((φ.contDiff.differentiable (by simp) x).hasFDerivAt).const_smul c
    rw [hd.fderiv, map_smul]; rfl
  have hgrad_sub : ∀ (φ₁ φ₂ : 𝓓(⟨Ω, hΩ⟩, ℝ)),
      gradient ((φ₁ - φ₂ : 𝓓(⟨Ω, hΩ⟩, ℝ)) : EuclideanSpace ℝ (Fin N) → ℝ) =
        fun x ↦ gradient (φ₁ : EuclideanSpace ℝ (Fin N) → ℝ) x -
          gradient (φ₂ : EuclideanSpace ℝ (Fin N) → ℝ) x := fun φ₁ φ₂ ↦ by
    funext x
    change (InnerProductSpace.toDual ℝ _).symm
      (fderiv ℝ ((φ₁ : EuclideanSpace ℝ (Fin N) → ℝ) - (φ₂ : EuclideanSpace ℝ (Fin N) → ℝ)) x) = _
    have hd := (φ₁.contDiff.differentiable (by simp) x).hasFDerivAt.sub
      (φ₂.contDiff.differentiable (by simp) x).hasFDerivAt
    rw [hd.fderiv, map_sub]; rfl
  have hf0_le : (eLpNorm (gradient (f 0 : EuclideanSpace ℝ (Fin N) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      (2 / t) * ((eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal + δ / 2) := by
    have hsplit : gradient (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ) =
        (fun x ↦ gradient (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x) + gw := by
      funext x; simp
    have htri : eLpNorm (gradient (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (δ / 2) + eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω) := by
      rw [hsplit]
      exact (eLpNorm_add_le hpE_ge).trans (add_le_add (by simpa using (hidx_lt 0).le) le_rfl)
    have heq : eLpNorm (gradient (f 0 : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) =
        ENNReal.ofReal (2 / t) * eLpNorm (gradient (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω) := by
      change eLpNorm (gradient (((2 / t) • ψSeq (idx 0) : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
          EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p) (volume.restrict Ω) = _
      rw [hgrad_smul]
      change eLpNorm ((2 / t) • gradient (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) = _
      rw [eLpNorm_const_smul, ← ofReal_norm,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t)]
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hfin : ENNReal.ofReal (δ / 2) + eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω) ≠
        (∞ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hgw_mem.eLpNorm_ne_top⟩
    calc (eLpNorm (gradient (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ (ENNReal.ofReal (δ / 2) + eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal :=
          ENNReal.toReal_mono hfin htri
      _ = (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal + δ / 2 := by
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hgw_mem.eLpNorm_ne_top,
            ENNReal.toReal_ofReal (by positivity), add_comm]
  have hfs_le : ∀ k : ℕ, (eLpNorm (gradient (f (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ (4 * δ / t) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    have hsplit : (fun x ↦ gradient (ψSeq (idx (k + 1)) : EuclideanSpace ℝ (Fin N) → ℝ) x -
          gradient (ψSeq (idx k) : EuclideanSpace ℝ (Fin N) → ℝ) x) =
        (fun x ↦ gradient (ψSeq (idx (k + 1)) : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x) +
        -(fun x ↦ gradient (ψSeq (idx k) : EuclideanSpace ℝ (Fin N) → ℝ) x - gw x) := by
      funext x; simp only [Pi.add_apply, Pi.neg_apply]; abel
    have htri : eLpNorm (gradient ((ψSeq (idx (k + 1)) - ψSeq (idx k) : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
          EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p) (volume.restrict Ω) ≤
        ENNReal.ofReal (δ * (1 / 4 : ℝ) ^ k) := by
      rw [hgrad_sub, hsplit]
      refine (eLpNorm_add_le hpE_ge).trans ?_
      rw [eLpNorm_neg]
      have hpow : δ / 2 * (1 / 4 : ℝ) ^ (k + 1) + δ / 2 * (1 / 4 : ℝ) ^ k ≤
          δ * (1 / 4 : ℝ) ^ k := by
        have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := by positivity
        rw [pow_succ]; nlinarith
      exact (add_le_add (hidx_lt (k + 1)).le (hidx_lt k).le).trans
        (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal hpow)
    have heq : eLpNorm (gradient (f (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ))
        (ENNReal.ofReal p) (volume.restrict Ω) =
        ENNReal.ofReal ((2 : ℝ) ^ (k + 2) / t) *
          eLpNorm (gradient ((ψSeq (idx (k + 1)) - ψSeq (idx k) : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
            EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p) (volume.restrict Ω) := by
      change eLpNorm (gradient ((((2 : ℝ) ^ (k + 2) / t) •
          (ψSeq (idx (k + 1)) - ψSeq (idx k)) : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
            EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p) (volume.restrict Ω) = _
      rw [hgrad_smul]
      change eLpNorm (((2 : ℝ) ^ (k + 2) / t) •
          gradient ((ψSeq (idx (k + 1)) - ψSeq (idx k) : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
            EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p) (volume.restrict Ω) = _
      rw [eLpNorm_const_smul, ← ofReal_norm,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) / t)]
    rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top htri
    rw [ENNReal.toReal_ofReal (by positivity)] at hle
    calc ((2 : ℝ) ^ (k + 2) / t) *
            (eLpNorm (gradient ((ψSeq (idx (k + 1)) - ψSeq (idx k) : 𝓓(⟨Ω, hΩ⟩, ℝ)) :
              EuclideanSpace ℝ (Fin N) → ℝ)) (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ ((2 : ℝ) ^ (k + 2) / t) * (δ * (1 / 4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (4 * δ / t) * (1 / 2 : ℝ) ^ k := by
          have hpow : (2 : ℝ) ^ (k + 2) * (1 / 4 : ℝ) ^ k = 4 * (1 / 2 : ℝ) ^ k := by
            rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm ((2 : ℝ) ^ k) 4, mul_assoc,
              ← mul_pow]; norm_num
          linear_combination (δ / t) * hpow
  refine ⟨f, fun S ↦ ?_, fun ν hνf hνd ↦ ?_⟩
  · have hSsub : S ⊆ Finset.range (S.sup id + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
    set M := S.sup id
    calc ∑ i ∈ S, (eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ ∑ i ∈ Finset.range (M + 1), (eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ ↦ ENNReal.toReal_nonneg
      _ = (eLpNorm (gradient (f 0 : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal +
            ∑ k ∈ Finset.range M, (eLpNorm (gradient (f (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal :=
          (Finset.sum_range_succ' _ M).trans (add_comm _ _)
      _ ≤ (2 / t) * ((eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal + δ / 2) +
            ∑ k ∈ Finset.range M, (4 * δ / t) * (1 / 2 : ℝ) ^ k :=
          add_le_add hf0_le (Finset.sum_le_sum fun k _ ↦ hfs_le k)
      _ ≤ (2 / t) * ((eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal + δ / 2) +
            (4 * δ / t) * 2 := by
          rw [← Finset.mul_sum]
          gcongr
          exact sum_half_pow_le_two M
      _ = (2 / t) * (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal +
            9 * δ / t := by ring
      _ ≤ (2 / t) * (eLpNorm gw (ENNReal.ofReal p) (volume.restrict Ω)).toReal + ε := by
          have h9 : 9 * δ / t ≤ ε := by
            dsimp only [δ]
            rw [show 9 * (ε * t / 10) / t = (9 / 10) * ε by field_simp]
            linarith
          linarith
  · have hnull : (ν.restrict Ω) {x | ¬ Tendsto (fun k ↦ (ψSeq (idx k) :
        EuclideanSpace ℝ (Fin N) → ℝ) x) atTop (𝓝 (w x))} = 0 := by
      rw [← ae_iff]
      filter_upwards [hψ_ae ν hνf hνd] with x hx
      exact hx.comp hidx_mono.tendsto_atTop
    rw [Measure.restrict_apply' hΩ.measurableSet] at hnull
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    refine ⟨fun hlim ↦ ?_, hx.1.1⟩
    have hnot : ∀ i, |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x| ≤ 1 := fun i ↦
      not_lt.mp fun hlt ↦ hx.2 (mem_iUnion.mpr ⟨i, hlt⟩)
    have h0 : |(ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ) x| ≤ t / 2 := by
      have h := hnot 0
      simp only [f, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t)] at h
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ t / 2)
      rw [← mul_assoc, show (t / 2) * (2 / t) = 1 by field_simp, one_mul, mul_one] at h'
      exact h'
    have hs : ∀ k, |(ψSeq (idx (k + 1)) : EuclideanSpace ℝ (Fin N) → ℝ) x -
        (ψSeq (idx k) : EuclideanSpace ℝ (Fin N) → ℝ) x| ≤ t / (2 : ℝ) ^ (k + 2) := fun k ↦ by
      have h := hnot (k + 1)
      simp only [f, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2) / t)] at h
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ t / (2 : ℝ) ^ (k + 2))
      rw [← mul_assoc, show (t / (2 : ℝ) ^ (k + 2)) * ((2 : ℝ) ^ (k + 2) / t) = 1 by field_simp,
        one_mul, mul_one] at h'
      exact h'
    have hbd : ∀ m : ℕ, |(ψSeq (idx m) : EuclideanSpace ℝ (Fin N) → ℝ) x| ≤ t := fun m ↦ by
      have htel : (ψSeq (idx m) : EuclideanSpace ℝ (Fin N) → ℝ) x =
          (ψSeq (idx 0) : EuclideanSpace ℝ (Fin N) → ℝ) x +
          ∑ k ∈ Finset.range m, ((ψSeq (idx (k + 1)) : EuclideanSpace ℝ (Fin N) → ℝ) x -
            (ψSeq (idx k) : EuclideanSpace ℝ (Fin N) → ℝ) x) := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
      rw [htel]
      refine (abs_add_le _ _).trans ((add_le_add h0
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ hs k))).trans ?_)
      have hsum_t : ∑ k ∈ Finset.range m, t / (2 : ℝ) ^ (k + 2) ≤ t / 2 := by
        have heq : ∀ k, t / (2 : ℝ) ^ (k + 2) = (t / 4) * (1 / 2 : ℝ) ^ k := fun k ↦ by
          rw [pow_add, one_div_pow]; ring
        simp_rw [heq, ← Finset.mul_sum]
        calc (t / 4) * ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k
            ≤ (t / 4) * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two m) (by positivity)
          _ = t / 2 := by ring
      linarith
    have hw_le : |w x| ≤ t :=
      le_of_tendsto (continuous_abs.continuousAt.tendsto.comp hlim) (Eventually.of_forall hbd)
    exact (not_lt_of_ge hw_le) hx.1.2

/-- If `HasWeakDirichletGrad p Ω z 0`, then `z = 0` `ν`-a.e. on `Ω` for every finite `p`-capacity
diffuse measure `ν`. -/
theorem ae_eq_zero_of_hasWeakDirichletGrad_zero
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {z : EuclideanSpace ℝ (Fin N) → ℝ}
    (hz : HasWeakDirichletGrad p Ω z 0)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    z =ᵐ[ν.restrict Ω] 0 := by
  obtain ⟨M₀, hM₀_pos, hcap_cov⟩ := exists_relSobolevCapacity_compact_le_const (N := N)
  have hgt_zero : ∀ t : ℝ, 0 < t → ν {x ∈ Ω | t < |z x|} = 0 := fun t ht ↦ by
    have hcov : ∀ m : ℕ, ∃ f : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ),
        (∀ S : Finset ℕ,
          ∑ i ∈ S, (eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 / ((m : ℝ) + 1)) ∧
        ν ({x ∈ Ω | t < |z x|} \
          ⋃ i, {x | 1 < |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x|}) = 0 := fun m ↦ by
      obtain ⟨f, hf_sum, hf_null⟩ := exists_open_cover_of_hasWeakDirichletGrad hp hΩ hΩb hz ht
        (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
      refine ⟨f, fun S ↦ ?_, hf_null ν ‹_› hν⟩
      simpa using hf_sum S
    choose f hf_sum hf_null using hcov
    let U : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
      ⋃ i, {x | 1 < |(f m i : EuclideanSpace ℝ (Fin N) → ℝ) x|}
    have hU_open : ∀ m, IsOpen (U m) := fun m ↦
      isOpen_iUnion fun i ↦ isOpen_lt continuous_const (f m i).contDiff.continuous.abs
    let I : Set (EuclideanSpace ℝ (Fin N)) := (⋂ m, U m) ∩ Ω
    have hI_meas : MeasurableSet I :=
      (MeasurableSet.iInter fun m ↦ (hU_open m).measurableSet).inter hΩ.measurableSet
    have hI_zero : ν I = 0 := by
      refine measure_eq_zero_of_forall_compact_relSobolevCapacity_zero hΩ hν hI_meas
        inter_subset_right fun K hKI hK ↦ ?_
      have hle : ∀ m : ℕ, MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ ≤
          ENNReal.ofReal ((M₀ * (1 / ((m : ℝ) + 1))) ^ p) := fun m ↦
        hcap_cov hp hΩ hK (f m) (by positivity)
          (hKI.trans (inter_subset_left.trans (iInter_subset U m))) (hf_sum m)
      have hm : Tendsto (fun m : ℕ ↦ M₀ * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := M₀)).mul tendsto_one_div_add_atTop_nhds_zero_nat
      exact nonpos_iff_eq_zero.mp
        (ge_of_tendsto' (tendsto_ofReal_rpow_zero (zero_lt_one.trans_le hp) hm) hle)
    have hsub : {x ∈ Ω | t < |z x|} ⊆ I ∪ ⋃ m, ({x ∈ Ω | t < |z x|} \ U m) := fun x hx ↦ by
      by_cases hxm : ∀ m, x ∈ U m
      · exact Or.inl ⟨mem_iInter.mpr hxm, hx.1⟩
      · push Not at hxm; rcases hxm with ⟨m, hm⟩
        exact Or.inr (mem_iUnion.mpr ⟨m, hx, hm⟩)
    exact measure_mono_null hsub
      (measure_union_null hI_zero (measure_iUnion_null hf_null))
  rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hΩ.measurableSet]
  have hsub : {x | z x ≠ 0} ∩ Ω ⊆ ⋃ n : ℕ, {x ∈ Ω | 1 / ((n : ℝ) + 1) < |z x|} := by
    rintro x ⟨hxz, hxΩ⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hxz)
    exact mem_iUnion.mpr ⟨n, hxΩ, hn⟩
  exact measure_mono_null hsub (measure_iUnion_null fun n ↦ hgt_zero _ (by positivity))

/-- Fast `L^p` gradient decay (`≤ C * 4^{-n}`) of `HasWeakDirichletGrad` functions implies
`ν`-almost-everywhere convergence to `0` on `Ω` for every finite `p`-capacity diffuse measure `ν`.
-/
theorem ae_tendsto_zero_of_hasWeakDirichletGrad_fast
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {zSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gzSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hz : ∀ n, HasWeakDirichletGrad p Ω (zSeq n) (gzSeq n))
    {C : ℝ} (hC : 0 ≤ C)
    (hfast : ∀ n, (eLpNorm (gzSeq n) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      C * (1 / 4 : ℝ) ^ n)
    {ν : Measure (EuclideanSpace ℝ (Fin N))} [IsFiniteMeasure (ν.restrict Ω)]
    (hν : IsPCapDiffuseOn p Ω ν) :
    ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun n ↦ zSeq n x) atTop (𝓝 0) := by
  obtain ⟨M₀, hM₀_pos, hcap_cov⟩ := exists_relSobolevCapacity_compact_le_const (N := N)
  have hcov : ∀ n : ℕ, ∃ f : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ),
      (∀ S : Finset ℕ,
        ∑ i ∈ S, (eLpNorm (gradient (f i : EuclideanSpace ℝ (Fin N) → ℝ))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (2 * C + 1) * (1 / 2 : ℝ) ^ n) ∧
      ν ({x ∈ Ω | (1 / 2 : ℝ) ^ n < |zSeq n x|} \
        ⋃ i, {x | 1 < |(f i : EuclideanSpace ℝ (Fin N) → ℝ) x|}) = 0 := fun n ↦ by
    obtain ⟨f, hf_sum, hf_null⟩ := exists_open_cover_of_hasWeakDirichletGrad hp hΩ hΩb (hz n)
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n) (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
    refine ⟨f, fun S ↦ (hf_sum S).trans ?_, hf_null ν ‹_› hν⟩
    have hpow : (2 / (1 / 2 : ℝ) ^ n) * (C * (1 / 4 : ℝ) ^ n) = 2 * C * (1 / 2 : ℝ) ^ n := by
      have h1 : (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]; norm_num
      rw [h1]; field_simp
    have hle := mul_le_mul_of_nonneg_left (hfast n) (by positivity : (0 : ℝ) ≤ 2 / (1 / 2 : ℝ) ^ n)
    linarith
  choose f hf_sum hf_null using hcov
  let U : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun n ↦
    ⋃ i, {x | 1 < |(f n i : EuclideanSpace ℝ (Fin N) → ℝ) x|}
  let V : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦ ⋃ k : ℕ, U (m + k)
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦
    isOpen_iUnion fun k ↦ isOpen_iUnion fun i ↦
      isOpen_lt continuous_const (f (m + k) i).contDiff.continuous.abs
  let B : Set (EuclideanSpace ℝ (Fin N)) := (⋂ m, V m) ∩ Ω
  have hB_meas : MeasurableSet B :=
    (MeasurableSet.iInter fun m ↦ (hV_open m).measurableSet).inter hΩ.measurableSet
  have hB_zero : ν B = 0 := by
    refine measure_eq_zero_of_forall_compact_relSobolevCapacity_zero hΩ hν hB_meas
      inter_subset_right fun K hKB hK ↦ ?_
    have hle : ∀ m : ℕ, MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ ≤
        ENNReal.ofReal ((M₀ * (2 * (2 * C + 1) * (1 / 2 : ℝ) ^ m)) ^ p) := fun m ↦ by
      let pair := Nat.unpair
      let g : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun r ↦ f (m + (pair r).1) (pair r).2
      refine hcap_cov hp hΩ hK g (by positivity) ?_ fun S ↦ ?_
      · intro x hx
        rcases mem_iUnion.mp (mem_iInter.mp (hKB hx).1 m) with ⟨k, hk⟩
        rcases mem_iUnion.mp hk with ⟨i, hi⟩
        exact mem_iUnion.mpr ⟨Nat.pair k i, by simpa [g, pair, Nat.unpair_pair] using hi⟩
      · set Kmax := S.sup (fun r ↦ (pair r).1) + 1
        set Imax := S.sup (fun r ↦ (pair r).2) + 1
        have hS_inj : ∀ r ∈ S, pair r ∈ Finset.range Kmax ×ˢ Finset.range Imax := fun r hr ↦
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Finset.le_sup (f := fun r ↦ (pair r).1) hr)),
            Finset.mem_range.mpr (Nat.lt_succ_of_le
            (Finset.le_sup (f := fun r ↦ (pair r).2) hr))⟩
        calc ∑ r ∈ S, (eLpNorm (gradient (g r : EuclideanSpace ℝ (Fin N) → ℝ))
                (ENNReal.ofReal p) (volume.restrict Ω)).toReal
            ≤ ∑ q ∈ Finset.range Kmax ×ˢ Finset.range Imax,
                (eLpNorm (gradient (f (m + q.1) q.2 : EuclideanSpace ℝ (Fin N) → ℝ))
                  (ENNReal.ofReal p) (volume.restrict Ω)).toReal := by
              have hmap : ∑ r ∈ S, (eLpNorm (gradient (g r : EuclideanSpace ℝ (Fin N) → ℝ))
                  (ENNReal.ofReal p) (volume.restrict Ω)).toReal =
                  ∑ q ∈ S.image pair,
                    (eLpNorm (gradient (f (m + q.1) q.2 : EuclideanSpace ℝ (Fin N) → ℝ))
                      (ENNReal.ofReal p) (volume.restrict Ω)).toReal :=
                (Finset.sum_image
                  (f := fun q : ℕ × ℕ ↦
                    (eLpNorm (gradient (f (m + q.1) q.2 : EuclideanSpace ℝ (Fin N) → ℝ))
                      (ENNReal.ofReal p) (volume.restrict Ω)).toReal)
                  (g := pair) fun a _ b _ hab ↦
                    (Nat.pair_unpair a).symm.trans
                      ((congrArg (fun q : ℕ × ℕ ↦ Nat.pair q.1 q.2) hab).trans
                        (Nat.pair_unpair b))).symm
              rw [hmap]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hS_inj)
                fun _ _ _ ↦ ENNReal.toReal_nonneg
          _ = ∑ k ∈ Finset.range Kmax, ∑ i ∈ Finset.range Imax,
                (eLpNorm (gradient (f (m + k) i : EuclideanSpace ℝ (Fin N) → ℝ))
                  (ENNReal.ofReal p) (volume.restrict Ω)).toReal := Finset.sum_product _ _ _
          _ ≤ ∑ k ∈ Finset.range Kmax, (2 * C + 1) * (1 / 2 : ℝ) ^ (m + k) :=
              Finset.sum_le_sum fun k _ ↦ hf_sum (m + k) (Finset.range Imax)
          _ = (2 * C + 1) * (1 / 2 : ℝ) ^ m * ∑ k ∈ Finset.range Kmax, (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_add]; ring
          _ ≤ (2 * C + 1) * (1 / 2 : ℝ) ^ m * 2 := by
              gcongr; exact sum_half_pow_le_two Kmax
          _ = 2 * (2 * C + 1) * (1 / 2 : ℝ) ^ m := by ring
    have hm : Tendsto (fun m : ℕ ↦ M₀ * (2 * (2 * C + 1) * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M₀)).mul
        ((tendsto_const_nhds (x := 2 * (2 * C + 1))).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    exact nonpos_iff_eq_zero.mp
      (ge_of_tendsto' (tendsto_ofReal_rpow_zero (zero_lt_one.trans_le hp) hm) hle)
  rw [ae_iff, Measure.restrict_apply' hΩ.measurableSet]
  have hsub : {x | ¬ Tendsto (fun n ↦ zSeq n x) atTop (𝓝 0)} ∩ Ω ⊆
      B ∪ ⋃ n, ({x ∈ Ω | (1 / 2 : ℝ) ^ n < |zSeq n x|} \ U n) := by
    rintro x ⟨hnt, hxΩ⟩
    by_cases hxB : ∀ m, x ∈ V m
    · exact Or.inl ⟨mem_iInter.mpr hxB, hxΩ⟩
    · push Not at hxB; rcases hxB with ⟨m, hm⟩
      have hnotU : ∀ k, x ∉ U (m + k) := fun k hU ↦ hm (mem_iUnion.mpr ⟨k, hU⟩)
      by_contra hnot
      have hle_tail : ∀ k, |zSeq (m + k) x| ≤ (1 / 2 : ℝ) ^ (m + k) := fun k ↦ by
        by_contra hgt
        push Not at hgt
        exact hnot (Or.inr (mem_iUnion.mpr ⟨m + k, ⟨hxΩ, hgt⟩, hnotU k⟩))
      have hlim : Tendsto (fun n ↦ zSeq n x) atTop (𝓝 0) := by
        refine (tendsto_add_atTop_iff_nat m).mp ?_
        exact squeeze_zero_norm (fun k ↦ by simpa [add_comm] using hle_tail k)
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
            (by norm_num)).comp (tendsto_add_atTop_nat m))
      exact hnt hlim
  exact measure_mono_null hsub (measure_union_null hB_zero (measure_iUnion_null hf_null))

/-- For `1 ≤ p`, an open set `Ω`, and `C ≥ 0`, a fast Cauchy sequence of smooth test functions
`ψSeq : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)` with `‖∇(ψSeq (n + 1) - ψSeq n)‖_{L^p(Ω)} ≤ C * 4^{-n}` is pointwise
Cauchy on `Ω \ B` outside a measurable set `B ⊆ Ω` whose compact subsets all have zero relative
Sobolev `p`-capacity. -/
theorem ae_cauchy_of_testFunctionSeq_fast
    {p : ℝ} (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {ψSeq : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ)} {C : ℝ} (hC : 0 ≤ C)
    (hfast : ∀ n, (eLpNorm (fun x ↦
      gradient (ψSeq (n + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
      gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ C * (1 / 4 : ℝ) ^ n) :
    ∃ B : Set (EuclideanSpace ℝ (Fin N)), MeasurableSet B ∧ B ⊆ Ω ∧
      (∀ K ⊆ B, IsCompact K → MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ = 0) ∧
      ∀ x ∈ Ω \ B, CauchySeq (fun n ↦ (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x) := by
  obtain ⟨M₀, hM₀_pos, hcap_cov⟩ := exists_relSobolevCapacity_compact_le_const (N := N)
  let g : ℕ → 𝓓(⟨Ω, hΩ⟩, ℝ) := fun n ↦ ((2 : ℝ) ^ n) • (ψSeq (n + 1) - ψSeq n)
  let V : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun m ↦
    ⋃ k : ℕ, {x | 1 < |(g (m + k) : EuclideanSpace ℝ (Fin N) → ℝ) x|}
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦
    isOpen_iUnion fun k ↦ isOpen_lt continuous_const (g (m + k)).contDiff.continuous.abs
  let B : Set (EuclideanSpace ℝ (Fin N)) := (⋂ m, V m) ∩ Ω
  have hB_meas : MeasurableSet B :=
    (MeasurableSet.iInter fun m ↦ (hV_open m).measurableSet).inter hΩ.measurableSet
  have hgn_le : ∀ n, (eLpNorm (gradient (g n : EuclideanSpace ℝ (Fin N) → ℝ))
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ C * (1 / 2 : ℝ) ^ n := fun n ↦ by
    have hgrad : gradient (g n : EuclideanSpace ℝ (Fin N) → ℝ) =
        ((2 : ℝ) ^ n) • fun x ↦ gradient (ψSeq (n + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
          gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x := by
      funext x
      change (InnerProductSpace.toDual ℝ _).symm
        (fderiv ℝ (((2 : ℝ) ^ n) • ((ψSeq (n + 1) : EuclideanSpace ℝ (Fin N) → ℝ) -
          (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ))) x) = _
      have hd := (((ψSeq (n + 1)).contDiff.differentiable (by simp) x).hasFDerivAt.sub
        ((ψSeq n).contDiff.differentiable (by simp) x).hasFDerivAt).const_smul ((2 : ℝ) ^ n)
      rw [hd.fderiv, map_smul, map_sub]; rfl
    rw [hgrad, eLpNorm_const_smul, ← ofReal_norm,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    calc (2 : ℝ) ^ n * (eLpNorm (fun x ↦
            gradient (ψSeq (n + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x -
            gradient (ψSeq n : EuclideanSpace ℝ (Fin N) → ℝ) x)
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ (2 : ℝ) ^ n * (C * (1 / 4 : ℝ) ^ n) := mul_le_mul_of_nonneg_left (hfast n) (by positivity)
      _ = C * (1 / 2 : ℝ) ^ n := by
          rw [mul_left_comm, ← mul_pow]; norm_num
  refine ⟨B, hB_meas, inter_subset_right, fun K hKB hK ↦ ?_, fun x hx ↦ ?_⟩
  · have hle : ∀ m : ℕ, MeasureTheory.relSobolevCapacity volume p K ⟨Ω, hΩ⟩ ≤
        ENNReal.ofReal ((M₀ * (2 * C * (1 / 2 : ℝ) ^ m)) ^ p) := fun m ↦ by
      refine hcap_cov hp hΩ hK (fun k ↦ g (m + k)) (by positivity)
        (hKB.trans (inter_subset_left.trans (iInter_subset V m))) fun S ↦ ?_
      set M := S.sup id + 1
      calc ∑ k ∈ S, (eLpNorm (gradient (g (m + k) : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal
          ≤ ∑ k ∈ Finset.range M, (eLpNorm (gradient (g (m + k) : EuclideanSpace ℝ (Fin N) → ℝ))
              (ENNReal.ofReal p) (volume.restrict Ω)).toReal :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)))
              fun _ _ _ ↦ ENNReal.toReal_nonneg
        _ ≤ ∑ k ∈ Finset.range M, C * (1 / 2 : ℝ) ^ (m + k) :=
            Finset.sum_le_sum fun k _ ↦ hgn_le (m + k)
        _ = C * (1 / 2 : ℝ) ^ m * ∑ k ∈ Finset.range M, (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_add]; ring
        _ ≤ C * (1 / 2 : ℝ) ^ m * 2 := by
            gcongr; exact sum_half_pow_le_two M
        _ = 2 * C * (1 / 2 : ℝ) ^ m := by ring
    have hm : Tendsto (fun m : ℕ ↦ M₀ * (2 * C * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M₀)).mul ((tendsto_const_nhds (x := 2 * C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)))
    exact nonpos_iff_eq_zero.mp
      (ge_of_tendsto' (tendsto_ofReal_rpow_zero (zero_lt_one.trans_le hp) hm) hle)
  · have hnotB : ¬ ∀ m, x ∈ V m := fun hall ↦ hx.2 ⟨mem_iInter.mpr hall, hx.1⟩
    push Not at hnotB
    rcases hnotB with ⟨m, hm⟩
    have hstep : ∀ k ≥ m, dist ((ψSeq k : EuclideanSpace ℝ (Fin N) → ℝ) x)
        ((ψSeq (k + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x) ≤ (1 / 2 : ℝ) ^ k := fun k hk ↦ by
      have hnot : ¬ (1 < |(g k : EuclideanSpace ℝ (Fin N) → ℝ) x|) := fun hlt ↦
        hm (mem_iUnion.mpr ⟨k - m, by rwa [Nat.add_sub_cancel' hk]⟩)
      push Not at hnot
      simp only [g, FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)] at hnot
      rw [Real.dist_eq, abs_sub_comm]
      have h' := mul_le_mul_of_nonneg_left hnot (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
      rw [← mul_assoc, ← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, one_mul,
        mul_one] at h'
      exact h'
    have hshift : CauchySeq (fun k ↦ (ψSeq (m + k) : EuclideanSpace ℝ (Fin N) → ℝ) x) :=
      cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun k ↦ by
        calc dist ((ψSeq (m + k) : EuclideanSpace ℝ (Fin N) → ℝ) x)
              ((ψSeq (m + k + 1) : EuclideanSpace ℝ (Fin N) → ℝ) x)
            ≤ (1 / 2 : ℝ) ^ (m + k) := hstep (m + k) (Nat.le_add_right m k)
          _ ≤ 1 * (1 / 2 : ℝ) ^ k := by
              rw [one_mul, pow_add]
              exact mul_le_of_le_one_left (by positivity)
                (pow_le_one₀ (by norm_num) (by norm_num))
    rw [Metric.cauchySeq_iff] at hshift ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hshift ε hε
    refine ⟨m + K, fun a ha b hb ↦ ?_⟩
    simpa [Nat.add_sub_cancel' (le_trans (Nat.le_add_right m K) ha),
      Nat.add_sub_cancel' (le_trans (Nat.le_add_right m K) hb)] using
      hK (a - m) (by omega) (b - m) (by omega)

end CapacityTheory

end TauCeti.PDE
