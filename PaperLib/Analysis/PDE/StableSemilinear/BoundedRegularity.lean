/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.StableSemilinear.Basic
public import PaperLib.Analysis.PDE.StableSemilinear.MovingPlanes
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.PDE.MaximumPrinciple.Weak
public import TauCeti.Analysis.Sobolev.W1p.Zero

import PaperLib.Analysis.EllipticBoundaryContinuity.Modulus.BoundaryRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.PDE.MaximumPrinciple.GlobalBoundedness
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Mollification
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Smooth Truncations and Bounded Regularity for Weak Stable Semilinear Solutions

This module provides the monotone smooth truncation sequence `smoothTruncSeq` and establishes
interior `C²(Ω) ∩ C⁰(closure Ω)` classical regularity, the strong-maximum-principle positivity
dichotomy, and monotone subsolution iteration for weak stable solutions `u ∈ W^{1,2}_0(Ω)` of
`-Δ u = f(u)` on bounded smooth convex domains `Ω ⊆ ℝⁿ` (`n ≥ 2`).

## Main declarations

* `TauCeti.PDE.smoothTruncSeq`: smooth, bounded, nonnegative, nondecreasing, convex-dominated
  truncations `f_k` increasing pointwise to `f` with `lowerDeriv (f_k) ≤ lowerDeriv f`.
* `TauCeti.PDE.smoothTruncSeq_def`, `TauCeti.PDE.smoothTruncSeq_contDiff`,
  `TauCeti.PDE.smoothTruncSeq_mem_Icc`, `TauCeti.PDE.smoothTruncSeq_nonneg`,
  `TauCeti.PDE.smoothTruncSeq_le_add_one`, `TauCeti.PDE.smoothTruncSeq_monotone`,
  `TauCeti.PDE.smoothTruncSeq_le`, `TauCeti.PDE.smoothTruncSeq_mono_index`,
  `TauCeti.PDE.smoothTruncSeq_tendsto`, `TauCeti.PDE.lowerDeriv_smoothTruncSeq_le`.
* `TauCeti.PDE.energyFormH1_one_zero_zero_ofTestFunctionₗ`,
  `TauCeti.PDE.memLp_energyIntegrand_laplacian`,
  `TauCeti.PDE.norm_value_le_poincare_of_isBounded`,
  `TauCeti.PDE.exists_coercive_laplacian_of_isBounded`,
  `TauCeti.PDE.ae_nonneg_of_isWeakSolutionDirichlet_nonneg`,
  `TauCeti.PDE.exists_testFunction_approx_of_compact_bdd`,
  `TauCeti.PDE.energyFormH1_nonneg_of_forall_testFunction_nonneg`: weak-solution coercivity,
  positivity, and compactly supported mollification helpers on `W^{1,2}_0(Ω)`.
* `TauCeti.PDE.exists_classical_eq_ae_of_isWeakStableSolution_bounded`: interior `C²(Ω) ∩
  C⁰(closure Ω)` classical regularity and positivity dichotomy for essentially bounded weak stable
  solutions in `W^{1,2}_0(Ω)`.
* `TauCeti.PDE.exists_weak_monotone_solution`: monotone subsolution iteration producing an
  essentially bounded weak solution `w ∈ W^{1,2}_0(Ω)` to `-Δ w = g(w)` with `0 ≤ w ≤ u` a.e.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal Gradient NNReal Topology

namespace TauCeti.PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### 1. Monotone Truncation and Convex-Dominated Mollification -/

section SmoothTruncation

/-- Smooth, bounded, nonnegative, nondecreasing, convex-dominated truncation sequence `f_k` of
`f : ℝ → ℝ`, obtained by clamping `f` at `k + 1`, shifting left by `3 * 2^{-(k+2)}`, and
mollifying at scale `2^{-(k+2)}`. -/
def smoothTruncSeq (f : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  let hε : 0 < ε := zpow_pos two_pos _
  let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  let g : ℝ → ℝ := fun s ↦ min (f s) ((k : ℝ) + 1)
  (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (t - 3 * ε)

/-- Unfolding equation for `TauCeti.PDE.smoothTruncSeq`. -/
theorem smoothTruncSeq_def (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    smoothTruncSeq f k t =
      let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
      let hε : 0 < ε := zpow_pos two_pos _
      let b : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
      let g : ℝ → ℝ := fun s ↦ min (f s) ((k : ℝ) + 1)
      (b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) (t - 3 * ε) :=
  rfl

private def realBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩

private lemma realBump_normed_eq_zero {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : ¬ |s| < ε) :
    (realBump ε hε).normed volume s = 0 := by
  rw [ContDiffBump.normed_def,
    (realBump ε hε).zero_of_le_dist (by simpa [realBump, Real.dist_eq] using not_lt.mp hs),
    zero_div]

private lemma smoothTruncSeq_eq_integral (f : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
    let hε : 0 < ε := zpow_pos two_pos _
    smoothTruncSeq f k t =
      ∫ s : ℝ, (realBump ε hε).normed volume s * min (f (t - 3 * ε - s)) ((k : ℝ) + 1) := by
  simp only [smoothTruncSeq_def, realBump, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul]

private lemma integrable_bump_mul_trunc {f : ℝ → ℝ} (hf_cont : Continuous f) (k : ℕ) (t : ℝ) :
    let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
    let hε : 0 < ε := zpow_pos two_pos _
    Integrable (fun s : ℝ ↦
      (realBump ε hε).normed volume s * min (f (t - 3 * ε - s)) ((k : ℝ) + 1)) volume := by
  intro ε hε
  have hc : Continuous (fun s : ℝ ↦ min (f (t - 3 * ε - s)) ((k : ℝ) + 1)) :=
    (hf_cont.comp (continuous_const.sub continuous_id)).min continuous_const
  exact ((realBump ε hε).continuous_normed.mul hc).integrable_of_hasCompactSupport
    (realBump ε hε).hasCompactSupport_normed.mul_right

/-- Each `smoothTruncSeq f k` is `C^∞` on `ℝ` when `f` is continuous. -/
theorem smoothTruncSeq_contDiff {f : ℝ → ℝ} (hf_cont : Continuous f) (k : ℕ) :
    ContDiff ℝ ∞ (smoothTruncSeq f k) := by
  let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  have hε : 0 < ε := zpow_pos two_pos _
  exact ((realBump ε hε).hasCompactSupport_normed.contDiff_convolution_left _
    (realBump ε hε).contDiff_normed (hf_cont.min continuous_const).locallyIntegrable).comp
    (contDiff_id.sub contDiff_const)

/-- Each `smoothTruncSeq f k` takes values in `[0, k + 1]` when `0 ≤ f`. -/
theorem smoothTruncSeq_mem_Icc {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ t, 0 ≤ f t) (k : ℕ) (t : ℝ) :
    smoothTruncSeq f k t ∈ Set.Icc (0 : ℝ) ((k : ℝ) + 1) := by
  let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  have hε : 0 < ε := zpow_pos two_pos _
  simpa only [smoothTruncSeq_def, realBump] using
    (realBump ε hε).normed_convolution_mem_Icc (μ := volume)
      (w := fun s ↦ min (f s) ((k : ℝ) + 1)) (a := 0) (b := (k : ℝ) + 1)
      (hf_cont.min continuous_const).locallyIntegrable
      (fun s ↦ ⟨le_min (hf_nonneg s) (by positivity), min_le_right _ _⟩) (t - 3 * ε)

/-- Each `smoothTruncSeq f k` is nonnegative when `0 ≤ f`. -/
theorem smoothTruncSeq_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ t, 0 ≤ f t) (k : ℕ) (t : ℝ) : 0 ≤ smoothTruncSeq f k t :=
  (smoothTruncSeq_mem_Icc hf_cont hf_nonneg k t).1

/-- Each `smoothTruncSeq f k` is bounded above by `k + 1` when `0 ≤ f`. -/
theorem smoothTruncSeq_le_add_one {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nonneg : ∀ t, 0 ≤ f t) (k : ℕ) (t : ℝ) : smoothTruncSeq f k t ≤ (k : ℝ) + 1 :=
  (smoothTruncSeq_mem_Icc hf_cont hf_nonneg k t).2

/-- Each `smoothTruncSeq f k` is monotone when `f` is continuous and monotone. -/
theorem smoothTruncSeq_monotone {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (k : ℕ) : Monotone (smoothTruncSeq f k) := fun t₁ t₂ hle ↦ by
  rw [smoothTruncSeq_eq_integral, smoothTruncSeq_eq_integral]
  exact integral_mono (integrable_bump_mul_trunc hf_cont k t₁)
    (integrable_bump_mul_trunc hf_cont k t₂) fun s ↦
      mul_le_mul_of_nonneg_left (min_le_min_right _ (hf_mono (by linarith)))
        ((realBump _ _).nonneg_normed s)

private lemma smoothTruncSeq_bound {f : ℝ → ℝ} (hf_cont : Continuous f) (k : ℕ) (t M : ℝ)
    (hup : ∀ s, |s| < (2 : ℝ) ^ (-(k + 2 : ℤ)) →
      min (f (t - 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - s)) ((k : ℝ) + 1) ≤ M) :
    smoothTruncSeq f k t ≤ M := by
  let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  have hε : 0 < ε := zpow_pos two_pos _
  rw [smoothTruncSeq_eq_integral]
  calc ∫ s : ℝ, (realBump ε hε).normed volume s * min (f (t - 3 * ε - s)) ((k : ℝ) + 1)
      ≤ ∫ s : ℝ, (realBump ε hε).normed volume s * M := by
        refine integral_mono (integrable_bump_mul_trunc hf_cont k t)
          ((realBump ε hε).integrable_normed.mul_const M) fun s ↦ ?_
        by_cases hs : |s| < ε
        · exact mul_le_mul_of_nonneg_left (hup s hs) ((realBump ε hε).nonneg_normed s)
        · simp [realBump_normed_eq_zero hε hs]
    _ = M := by rw [integral_mul_const, (realBump ε hε).integral_normed, one_mul]

private lemma le_smoothTruncSeq_bound {f : ℝ → ℝ} (hf_cont : Continuous f) (k : ℕ) (t M : ℝ)
    (hlo : ∀ s, |s| < (2 : ℝ) ^ (-(k + 2 : ℤ)) →
      M ≤ min (f (t - 3 * (2 : ℝ) ^ (-(k + 2 : ℤ)) - s)) ((k : ℝ) + 1)) :
    M ≤ smoothTruncSeq f k t := by
  let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  have hε : 0 < ε := zpow_pos two_pos _
  rw [smoothTruncSeq_eq_integral]
  calc M = ∫ s : ℝ, (realBump ε hε).normed volume s * M := by
        rw [integral_mul_const, (realBump ε hε).integral_normed, one_mul]
    _ ≤ ∫ s : ℝ, (realBump ε hε).normed volume s * min (f (t - 3 * ε - s)) ((k : ℝ) + 1) := by
        refine integral_mono ((realBump ε hε).integrable_normed.mul_const M)
          (integrable_bump_mul_trunc hf_cont k t) fun s ↦ ?_
        by_cases hs : |s| < ε
        · exact mul_le_mul_of_nonneg_left (hlo s hs) ((realBump ε hε).nonneg_normed s)
        · simp [realBump_normed_eq_zero hε hs]

/-- Each `smoothTruncSeq f k` is dominated by `f` when `f` is continuous and monotone. -/
theorem smoothTruncSeq_le {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (k : ℕ) (t : ℝ) : smoothTruncSeq f k t ≤ f t := by
  refine smoothTruncSeq_bound hf_cont k t (f t) fun s hs ↦ ?_
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k + 2 : ℤ)) := zpow_pos two_pos _
  exact (min_le_left _ _).trans (hf_mono (by linarith [(abs_lt.mp hs).1]))

/-- The sequence `k ↦ smoothTruncSeq f k t` is monotone increasing in `k`. -/
theorem smoothTruncSeq_mono_index {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (t : ℝ) : Monotone (fun k ↦ smoothTruncSeq f k t) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  let ε₁ : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  let ε₂ : ℝ := (2 : ℝ) ^ (-(k + 1 + 2 : ℤ))
  have hε₂_eq : (2 : ℝ) ^ (-((k + 1 : ℕ) + 2 : ℤ)) = ε₂ := by dsimp only [ε₂]; push_cast; rfl
  have hε_eq : ε₁ = 2 * ε₂ := by
    dsimp only [ε₁, ε₂]
    rw [show -(k + 2 : ℤ) = 1 + -(k + 1 + 2 : ℤ) by omega, zpow_add₀ two_ne_zero, zpow_one]
  refine (smoothTruncSeq_bound hf_cont k t (min (f (t - 2 * ε₁)) ((k : ℝ) + 1)) fun s hs ↦
    min_le_min_right _ (hf_mono (by linarith [(abs_lt.mp hs).1]))).trans
    (le_smoothTruncSeq_bound hf_cont (k + 1) t _ fun s hs ↦ ?_)
  rw [hε₂_eq] at hs ⊢
  exact min_le_min (hf_mono (by linarith [(abs_lt.mp hs).2])) (by push_cast; linarith)

/-- The sequence `smoothTruncSeq f k t` converges pointwise to `f t`. -/
theorem smoothTruncSeq_tendsto {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (t : ℝ) : Tendsto (fun k ↦ smoothTruncSeq f k t) atTop (𝓝 (f t)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℕ ↦
      min (f (t - 4 * (2 : ℝ) ^ (-(k + 2 : ℤ)))) ((k : ℝ) + 1)) (h := fun _ ↦ f t) ?_
    tendsto_const_nhds (Eventually.of_forall fun k ↦ le_smoothTruncSeq_bound hf_cont k t _
      fun s hs ↦ min_le_min_right _ (hf_mono (by linarith [(abs_lt.mp hs).2])))
    (Eventually.of_forall fun k ↦ smoothTruncSeq_le hf_cont hf_mono k t)
  have hε0 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k + 2 : ℤ))) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by positivity) (by norm_num)).const_mul (1 / 4 : ℝ)
    simp only [mul_zero] at h1
    refine h1.congr fun k ↦ ?_
    rw [show -(k + 2 : ℤ) = -((k + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, pow_add, pow_two, one_div, one_div, inv_pow]; ring
  have hft : Tendsto (fun k : ℕ ↦ f (t - 4 * (2 : ℝ) ^ (-(k + 2 : ℤ)))) atTop (𝓝 (f t)) :=
    (hf_cont.tendsto t).comp (by simpa only [mul_zero, sub_zero] using
      (tendsto_const_nhds (x := t)).sub (hε0.const_mul (4 : ℝ)))
  obtain ⟨N, hN⟩ := exists_nat_gt (f t + 1)
  refine hft.congr' ?_
  filter_upwards [eventually_ge_atTop N, hft.eventually (Iio_mem_nhds (lt_add_one (f t)))]
    with k hkN hklt
  have hkN' : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkN
  exact (min_eq_left (by linarith)).symm

/-- When `f` is continuous, nondecreasing, and convex on `ℝ`, the derivative of every
`smoothTruncSeq f k` is pointwise dominated by `lowerDeriv f`. -/
theorem lowerDeriv_smoothTruncSeq_le {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_mono : Monotone f)
    (hf_conv : ConvexOn ℝ Set.univ f) (k : ℕ) (t : ℝ) :
    lowerDeriv (smoothTruncSeq f k) t ≤ lowerDeriv f t := by
  let ε : ℝ := (2 : ℝ) ^ (-(k + 2 : ℤ))
  have hε : 0 < ε := zpow_pos two_pos _
  have hdiff : DifferentiableAt ℝ (smoothTruncSeq f k) t :=
    (smoothTruncSeq_contDiff hf_cont k).differentiable (by simp) t
  rw [lowerDeriv_eq_deriv hdiff]
  have h2 : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) (𝓝[≠] t) :=
    tendsto_nhdsWithin_iff.2
      ⟨((continuous_const_add t).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans
          (by rw [add_zero]),
        eventually_nhdsWithin_of_forall fun h hh ↦ by simp [(mem_Ioi.mp hh).ne']⟩
  have hslope : Tendsto (fun h : ℝ ↦ (smoothTruncSeq f k (t + h) - smoothTruncSeq f k t) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (smoothTruncSeq f k) t)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).comp h2).congr
      fun h ↦ by simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with h hh
  refine (div_le_iff₀ hh.1).mpr ?_
  rw [smoothTruncSeq_eq_integral, smoothTruncSeq_eq_integral,
    ← integral_sub (integrable_bump_mul_trunc hf_cont k (t + h))
      (integrable_bump_mul_trunc hf_cont k t)]
  calc ∫ s : ℝ, ((realBump ε hε).normed volume s * min (f (t + h - 3 * ε - s)) ((k : ℝ) + 1) -
          (realBump ε hε).normed volume s * min (f (t - 3 * ε - s)) ((k : ℝ) + 1))
      ≤ ∫ s : ℝ, (realBump ε hε).normed volume s * (lowerDeriv f t * h) := by
        refine integral_mono
          ((integrable_bump_mul_trunc hf_cont k (t + h)).sub
            (integrable_bump_mul_trunc hf_cont k t))
          ((realBump ε hε).integrable_normed.mul_const _) fun s ↦ ?_
        rw [← mul_sub]
        by_cases hs : |s| < ε
        · refine mul_le_mul_of_nonneg_left ?_ ((realBump ε hε).nonneg_normed s)
          have hmin : min (f (t + h - 3 * ε - s)) ((k : ℝ) + 1) -
              min (f (t - 3 * ε - s)) ((k : ℝ) + 1) ≤
              f (t + h - 3 * ε - s) - f (t - 3 * ε - s) := by
            have hle := hf_mono (by linarith [hh.1] : t - 3 * ε - s ≤ t + h - 3 * ε - s)
            rcases le_total (f (t + h - 3 * ε - s)) ((k : ℝ) + 1) with h1 | h1
            · rw [min_eq_left h1, min_eq_left (hle.trans h1)]
            · rcases le_total (f (t - 3 * ε - s)) ((k : ℝ) + 1) with h2 | h2
              · rw [min_eq_right h1, min_eq_left h2]; linarith
              · rw [min_eq_right h1, min_eq_right h2]; linarith
          calc min (f (t + h - 3 * ε - s)) ((k : ℝ) + 1) -
                min (f (t - 3 * ε - s)) ((k : ℝ) + 1)
              ≤ f (t + h - 3 * ε - s) - f (t - 3 * ε - s) := hmin
            _ ≤ lowerDeriv f (t + h - 3 * ε - s) * ((t + h - 3 * ε - s) - (t - 3 * ε - s)) :=
                sub_le_lowerDeriv_mul_of_convex hf_conv (by linarith [hh.1])
            _ = lowerDeriv f (t + h - 3 * ε - s) * h := by ring
            _ ≤ lowerDeriv f t * h := mul_le_mul_of_nonneg_right
                (lowerDeriv_mono_of_convex hf_conv (by linarith [(abs_lt.mp hs).1, hh.2])) hh.1.le
        · simp [realBump_normed_eq_zero hε hs]
    _ = lowerDeriv f t * h := by rw [integral_mul_const, (realBump ε hε).integral_normed, one_mul]

end SmoothTruncation

/-! ### 2. Weak Solution Positivity and Coercivity Helpers -/

section WeakHelpers

variable {n : ℕ}

private local instance instIsAddHaarMeasureRestrictTop :
    (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure := by
  rw [Opens.coe_top, Measure.restrict_univ]; infer_instance

private lemma aesm_comp_val {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {g : ℝ → ℝ} (hg : Continuous g) (v : W1p volume Ω 2) :
    AEStronglyMeasurable (fun x ↦ g (W1p.value v x)) (volume.restrict (Ω : Set _)) :=
  hg.comp_aestronglyMeasurable (Lp.memLp (W1p.value v)).aestronglyMeasurable

private lemma memLp_comp_of_bounds {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G)
    (p : ℝ≥0∞) (v : W1p volume Ω 2) :
    MemLp (fun x ↦ g (W1p.value v x)) p (volume.restrict (Ω : Set _)) :=
  MemLp.of_bound (aesm_comp_val hg_cont v) G
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn _)]; exact hg_bdd _)

private lemma integrableOn_mul_of_locallyIntegrableOn {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {g h : EuclideanSpace ℝ (Fin n) → ℝ} (hg : LocallyIntegrableOn g (Ω : Set _) volume)
    (hh_cont : Continuous h) (hh_supp : HasCompactSupport h) (hh_sub : tsupport h ⊆ (Ω : Set _)) :
    IntegrableOn (fun x ↦ g x * h x) (Ω : Set _) volume := by
  have hloc := hg.integrableOn_compact_subset hh_sub hh_supp.isCompact
  obtain ⟨S, hS⟩ := hh_cont.bounded_above_of_compact_support hh_supp
  have hts : IntegrableOn (fun x ↦ g x * h x) (tsupport h) volume :=
    (hloc.norm.mul_const (max S 0)).mono'
      (hloc.aestronglyMeasurable.mul hh_cont.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((hS x).trans (le_max_left _ _)) (norm_nonneg _))
  have heq : (fun x ↦ g x * h x) = (tsupport h).indicator (fun x ↦ g x * h x) := by
    ext x; by_cases hx : x ∈ tsupport h
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [IntegrableOn, heq, integrable_indicator_iff (isClosed_tsupport _).measurableSet,
    IntegrableOn, Measure.restrict_restrict (isClosed_tsupport _).measurableSet,
    inter_eq_self_of_subset_left hh_sub]
  exact hts

/-- The Dirichlet energy form for `-Δ` agrees with the gradient integral against any test
function `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem energyFormH1_one_zero_zero_ofTestFunctionₗ
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (u : W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ ↦ 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient u x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
  rw [energyFormH1_one_zero_zero_eq_inner, L2.inner_def]
  exact integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ).mono
    fun x hx ↦ by dsimp only; rw [W1p.gradient_ofTestFunctionₗ, hx])

/-- The coefficient integrand for the pure Laplacian (`a = 1`, `b = 0`, `c = 0`) belongs to
`L^∞(Ω)`. -/
theorem memLp_energyIntegrand_laplacian (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) x)
        ((0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x)
        ((0 : EuclideanSpace ℝ (Fin n) → ℝ) x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h1 := uniformlyEllipticOn_const_one_one (n := Fin n) (Ω : Set (EuclideanSpace ℝ (Fin n)))
  exact memLp_energyIntegrand_of_bounds (mu := volume) (b := 0) (c := 0) (beta := 0) (gamma := 0)
    h1.upper_nonneg aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
    (fun _ hx η ξ ↦ h1.upper_bound hx η ξ) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

/-- Poincaré inequality on a bounded open set `Ω ⊆ ℝⁿ` (`n ≥ 1`) in `W^{1,2}_0(Ω)`. -/
theorem norm_value_le_poincare_of_isBounded [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ v : W1p0 volume Ω 2,
      ‖W1p.value (v : W1p volume Ω 2)‖ ≤ P * ‖W1p.gradient (v : W1p volume Ω 2)‖ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (NeZero.pos n)).symm⟩
  obtain ⟨R, _, hball⟩ := hΩb.subset_ball_lt 0 0
  exact ⟨2 * R, by positivity, fun v ↦
    W1p.norm_value_le_mul_norm_gradient_of_subset_ball hball v.2⟩

/-- Coercivity of the Dirichlet energy form for `-Δ` on `W^{1,2}_0(Ω)` over a bounded open
domain `Ω ⊆ ℝⁿ` (`n ≥ 1`). -/
theorem exists_coercive_laplacian_of_isBounded [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2) := by
  obtain ⟨P, _, hpoin⟩ := norm_value_le_poincare_of_isBounded hΩb
  refine ⟨1 / (P ^ 2 + 1), by positivity, fun w ↦ ?_⟩
  rw [energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq]
  change 1 / (P ^ 2 + 1) * ‖(w : W1p volume Ω 2)‖ ^ 2 ≤ ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, one_div, inv_mul_le_iff₀ (by positivity)]
  have hv := pow_le_pow_left₀ (norm_nonneg _) (hpoin w) 2
  rw [mul_pow] at hv; nlinarith

/-- Weak maximum principle: any weak Dirichlet solution `u ∈ W^{1,2}_0(Ω)` to `-Δ u = rhs` with
`rhs ≥ 0` a.e. satisfies `u ≥ 0` a.e. on `Ω`. -/
theorem ae_nonneg_of_isWeakSolutionDirichlet_nonneg [NeZero n]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {rhs : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {u : W1p0 volume Ω 2} (hdir : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 rhs u)
    (hrhs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 ≤ rhs x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      0 ≤ W1p.value (u : W1p volume Ω 2) x := by
  obtain ⟨C, hC, hlow⟩ := exists_coercive_laplacian_of_isBounded hΩb
  have hneg : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (-rhs) (-u) := by
    rw [isWeakSolutionDirichlet_iff]; intro w
    rw [Submodule.coe_neg, energyFormH1_neg_left, (isWeakSolutionDirichlet_iff rhs u).mp hdir w,
      ← integral_neg]
    exact integral_congr_ae ((Lp.coeFn_neg rhs).mono fun x hx ↦ by
      dsimp only; rw [hx, Pi.neg_apply, neg_mul])
  have hle0 := hneg.value_nonpos_of_energy_bound hC hlow (by
    filter_upwards [Lp.coeFn_neg rhs, hrhs] with x h1 h2
    rw [h1, Pi.neg_apply, neg_nonpos]; exact h2)
  filter_upwards [hle0, W1p.value_neg_ae (u : W1p volume Ω 2)] with x h1 h2
  change W1p.value (-(u : W1p volume Ω 2)) x ≤ 0 at h1
  rwa [h2, Pi.neg_apply, neg_nonpos] at h1

private lemma continuous_le_of_ae_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) {c : ℝ}
    (hae : ∀ᵐ x ∂volume.restrict Ω, f x ≤ c) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    f x ≤ c := by
  by_contra hgt; push Not at hgt
  obtain ⟨r₁, hr₁, hr₁Ω⟩ := Metric.isOpen_iff.mp hΩ x hx
  obtain ⟨r₂, hr₂, hr₂gt⟩ := Metric.eventually_nhds_iff.mp
    ((hf.continuousAt (hΩ.mem_nhds hx)).eventually (Ioi_mem_nhds hgt))
  have hr₃ : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  have : (ae (volume.restrict (ball x (min r₁ r₂)))).NeBot :=
    ae_restrict_neBot.mpr (measure_ball_pos volume x hr₃).ne'
  obtain ⟨y, hy_le, hy_b⟩ := ((ae_restrict_of_ae_restrict_of_subset
    ((ball_subset_ball (min_le_left r₁ r₂)).trans hr₁Ω) hae).and
    (ae_restrict_mem (μ := volume) (s := ball x (min r₁ r₂)) measurableSet_ball)).exists
  have hlt := hr₂gt (by simpa [dist_eq_norm] using (mem_ball.mp hy_b).trans_le (min_le_right _ _))
  linarith

private lemma continuous_eq_of_ae_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω)
    (hae : f =ᵐ[volume.restrict Ω] g) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : f x = g x :=
  le_antisymm
    (sub_nonpos.mp (continuous_le_of_ae_le hΩ (hf.sub hg) (hae.mono fun _ h ↦ by simp [h]) hx))
    (sub_nonpos.mp (continuous_le_of_ae_le hΩ (hg.sub hf) (hae.mono fun _ h ↦ by simp [h]) hx))

/-- Mollifies a compactly supported bounded nonnegative `v ∈ W^{1,2}_0(Ω)` into test functions
`χ_m ∈ 𝓓(Ω, ℝ)` with uniform compact support `L ⊆ Ω`, `0 ≤ χ_m ≤ M`, and `χ_m → v` in
`W^{1,2}(Ω)`. -/
theorem exists_testFunction_approx_of_compact_bdd
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {v : W1p0 volume Ω 2}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set _))
    (hv_supp : ∀ᵐ x ∂volume.restrict (Ω : Set _), x ∉ K → W1p.value (v : W1p volume Ω 2) x = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hv_bd : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      0 ≤ W1p.value (v : W1p volume Ω 2) x ∧ W1p.value (v : W1p volume Ω 2) x ≤ M) :
    ∃ (L : Set (EuclideanSpace ℝ (Fin n))) (χ : ℕ → 𝓓(Ω, ℝ)),
      IsCompact L ∧ L ⊆ (Ω : Set _) ∧ (∀ m, tsupport (χ m : _ → ℝ) ⊆ L) ∧
      (∀ m x, 0 ≤ χ m x ∧ χ m x ≤ M) ∧
      Tendsto (fun m ↦ W1p.ofTestFunctionₗ volume Ω 2 (χ m)) atTop (𝓝 (v : W1p volume Ω 2)) := by
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  set L : Set (EuclideanSpace ℝ (Fin n)) := cthickening δ K
  have hL : IsCompact L := hK.cthickening
  have htop : ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) = univ :=
    Opens.coe_top
  have hnu : volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = volume := by rw [htop, Measure.restrict_univ]
  set Vext : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 :=
    (W1p0.extendByZeroL (le_top : Ω ≤ ⊤) v : W1p0 volume (⊤ : Opens _) 2).1
  have hVext_val : ⇑(W1p.value Vext) =ᵐ[volume]
      (Ω : Set _).indicator (W1p.value (v : W1p volume Ω 2) : _ → ℝ) := by
    rw [W1p0.value_extendByZeroL le_top v]
    simpa only [hnu] using coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) (W1p.value (v : W1p volume Ω 2))
  let gExt : EuclideanSpace ℝ (Fin n) → ℝ := K.indicator (W1p.value (v : W1p volume Ω 2) : _ → ℝ)
  have hgExt_ae : ⇑(W1p.value Vext) =ᵐ[volume] gExt := by
    have hsupp' : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) → x ∉ K →
        W1p.value (v : W1p volume Ω 2) x = 0 :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp hv_supp
    filter_upwards [hVext_val, hsupp'] with x hx hsupp
    rw [hx]; by_cases hxK : x ∈ K
    · simp [gExt, hxK, hKΩ hxK]
    · by_cases hxΩ : x ∈ (Ω : Set _)
      · simp [gExt, hxK, hxΩ, hsupp hxΩ hxK]
      · simp [gExt, hxK, hxΩ]
  have hVext_memL2 : MemLp (W1p.value Vext) 2 volume :=
    (Lp.memLp (W1p.value Vext)).mono_measure hnu.symm.le
  have hgExt_memL2_vol : MemLp gExt 2 volume := hVext_memL2.ae_eq hgExt_ae
  have hgExt_memL2 : MemLp gExt 2 (volume.restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))) :=
    hgExt_memL2_vol.mono_measure hnu.le
  have hgExt_bd : ∀ᵐ x ∂volume, 0 ≤ gExt x ∧ gExt x ≤ M := by
    have hbd' : ∀ᵐ x ∂volume, x ∈ (Ω : Set _) →
        0 ≤ W1p.value (v : W1p volume Ω 2) x ∧ W1p.value (v : W1p volume Ω 2) x ≤ M :=
      (ae_restrict_iff' Ω.isOpen.measurableSet).mp hv_bd
    filter_upwards [hbd'] with x hx
    by_cases hxK : x ∈ K
    · simpa [gExt, hxK] using hx (hKΩ hxK)
    · simp [gExt, hxK, hM]
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking hδ
  let χFun : ℕ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun m ↦ (ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gExt
  have hχ_supp : ∀ m, tsupport (χFun m) ⊆ L := fun m ↦ by
    have h1 : Function.support (χFun m) ⊆ thickening (ρ m).rOut K := by
      refine (support_convolution_subset _).trans ?_
      rw [(ρ m).support_normed_eq, ← ball_add_zero]
      exact add_subset_add_left Set.support_indicator_subset
    have hle : (ρ m).rOut ≤ δ := by
      rw [ContDiffBump.rOut_shrinking]; exact div_le_self hδ.le (by linarith)
    exact (closure_mono h1).trans ((closure_thickening_subset_cthickening _ _).trans
      (cthickening_mono hle _))
  let χ : ℕ → 𝓓(Ω, ℝ) := fun m ↦
    ⟨χFun m, (ρ m).hasCompactSupport_normed.contDiff_convolution_left _ (ρ m).contDiff_normed
        (hgExt_memL2_vol.locallyIntegrable one_le_two),
      hL.of_isClosed_subset (isClosed_tsupport _) (hχ_supp m), (hχ_supp m).trans hδΩ⟩
  have hχ_eq_bump : ∀ m, W1p.ofTestFunctionₗ volume Ω 2 (χ m) =
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ m) Vext) := fun m ↦ by
    refine W1p.ext_value (Lp.ext ?_)
    have hVext_eq : hgExt_memL2.toLp gExt = W1p.value Vext :=
      Lp.ext (hgExt_memL2.coeFn_toLp.trans (ae_restrict_of_ae hgExt_ae.symm))
    have hV_ae : ⇑(W1p.value (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ m) Vext)) =ᵐ[
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))] χFun m := by
      rw [W1p.value_normedBumpL, ← hVext_eq]
      have hconv := normedBumpLp_ae_eq_convolution ENNReal.ofNat_ne_top (ρ m) hgExt_memL2
      rw [show (ρ m).normed (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
            volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
            Set (EuclideanSpace ℝ (Fin n)))] gExt = χFun m by simp only [χFun, hnu]] at hconv
      exact hconv
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) (χ m),
      W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) (W1p.normedBumpL ENNReal.ofNat_ne_top (ρ m) Vext),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (le_top : Ω ≤ ⊤)) hV_ae]
      with x h1 h2 h3
    rw [h1, h2, h3]; rfl
  refine ⟨L, χ, hL, hδΩ, hχ_supp, fun m x ↦ ?_, ?_⟩
  · change 0 ≤ ((ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gExt) x ∧
      ((ρ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gExt) x ≤ M
    rw [convolution_def]
    have hsub_ae : ∀ᵐ y ∂volume, 0 ≤ gExt (x - y) ∧ gExt (x - y) ≤ M :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae hgExt_bd
    have hint : Integrable (fun y ↦ (ρ m).normed volume y * gExt (x - y)) volume :=
      ((ρ m).integrable_normed.mul_const M).mono'
        ((ρ m).continuous_normed.aestronglyMeasurable.mul
          ((hnu ▸ hgExt_memL2).aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving))
        (hsub_ae.mono fun y ⟨h0, hle⟩ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((ρ m).nonneg_normed y), abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left hle ((ρ m).nonneg_normed y))
    refine ⟨integral_nonneg_of_ae (hsub_ae.mono fun y hy ↦
      mul_nonneg ((ρ m).nonneg_normed y) hy.1), ?_⟩
    calc ∫ y, (ρ m).normed volume y * gExt (x - y)
        ≤ ∫ y, (ρ m).normed volume y * M :=
          integral_mono_ae hint ((ρ m).integrable_normed.mul_const M)
            (hsub_ae.mono fun y hy ↦ mul_le_mul_of_nonneg_left hy.2 ((ρ m).nonneg_normed y))
      _ = M := by rw [integral_mul_const, (ρ m).integral_normed, one_mul]
  · simp_rw [hχ_eq_bump]
    rw [show (v : W1p volume Ω 2) = W1p.restrictL (le_top : Ω ≤ ⊤) Vext from
      (W1p0.restrictL_extendByZeroL le_top v).symm]
    exact ((W1p.restrictL (le_top : Ω ≤ ⊤)).continuous.tendsto Vext).comp
      (W1p.tendsto_normedBumpL ENNReal.ofNat_ne_top (ContDiffBump.tendsto_rOut_shrinking hδ) Vext)

/-- If `-Δ w ≥ 0` weakly against all nonnegative test functions `φ ∈ 𝓓(Ω, ℝ)`, then
`energyFormH1 1 0 0 w v ≥ 0` for every nonnegative `v ∈ W^{1,2}_0(Ω)`. -/
theorem energyFormH1_nonneg_of_forall_testFunction_nonneg
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {w : W1p volume Ω 2}
    (hw : ∀ φ : 𝓓(Ω, ℝ), (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ⟪W1p.gradient w x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)
    {v : W1p0 volume Ω 2}
    (hv : ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (v : W1p volume Ω 2) x) :
    0 ≤ energyFormH1 (fun _ ↦ 1) 0 0 w (v : W1p volume Ω 2) := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hv_mem : (v : W1p volume Ω 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω 2)) := by
    rw [← coe_w1p0Submodule]; exact v.2
  obtain ⟨uSeq, huSeq_mem, huSeq_tend⟩ := mem_closure_iff_seq_limit.mp hv_mem
  choose φSeq hφSeq using fun j ↦ huSeq_mem j
  have hφ_tend : Tendsto (fun j ↦ W1p.ofTestFunctionₗ volume Ω 2 (φSeq j)) atTop
      (𝓝 (v : W1p volume Ω 2)) := by simpa only [hφSeq] using huSeq_tend
  have hpos_nonneg : ∀ ψ : 𝓓(Ω, ℝ),
      0 ≤ energyFormH1 (fun _ ↦ 1) 0 0 w (W1p.posPart (by norm_num)
        (W1p.ofTestFunctionₗ volume Ω 2 ψ)) := fun ψ ↦ by
    let ψpos : W1p0 volume Ω 2 :=
      ⟨W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 ψ),
        W1p.posPart_mem_w1p0Submodule (by norm_num) (W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)⟩
    obtain ⟨S, hS⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    have hψpos_val : ∀ᵐ x ∂volume.restrict (Ω : Set _),
        W1p.value (ψpos : W1p volume Ω 2) x = max (ψ x) 0 := by
      filter_upwards [Lp.coeFn_posPart (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ)),
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) ψ] with x hp hval
      change W1p.value (W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 ψ)) x = _
      rw [W1p.value_posPart, hp, hval]
    obtain ⟨_, χ, _, _, _, hχ_bd, hχ_tend⟩ := exists_testFunction_approx_of_compact_bdd
      (v := ψpos) ψ.hasCompactSupport.isCompact ψ.tsupport_subset
      (hψpos_val.mono fun x hx hxK ↦ by rw [hx, image_eq_zero_of_notMem_tsupport hxK, max_self])
      (le_max_right S 0)
      (hψpos_val.mono fun x hx ↦ by
        rw [hx]
        have hxS : |ψ x| ≤ max S 0 :=
          (show |ψ x| ≤ S by simpa [Real.norm_eq_abs] using hS x).trans (le_max_left _ _)
        exact ⟨le_max_right _ _, max_le ((le_abs_self _).trans hxS) (le_max_right _ _)⟩)
    have he : Tendsto (fun m ↦ energyFormH1 (fun _ ↦ 1) 0 0 w
        (W1p.ofTestFunctionₗ volume Ω 2 (χ m)))
        atTop (𝓝 (energyFormH1 (fun _ ↦ 1) 0 0 w (ψpos : W1p volume Ω 2))) := by
      simpa only [Function.comp_def, energyFormH1L_apply hcoeff] using
        ((energyFormH1L hcoeff w).continuous.tendsto _).comp hχ_tend
    exact ge_of_tendsto he (Eventually.of_forall fun m ↦ by
      rw [energyFormH1_one_zero_zero_ofTestFunctionₗ]; exact hw (χ m) fun x ↦ (hχ_bd m x).1)
  have hpos_tend : Tendsto (fun j ↦ W1p.posPart (by norm_num)
      (W1p.ofTestFunctionₗ volume Ω 2 (φSeq j))) atTop (𝓝 (v : W1p volume Ω 2)) := by
    rw [← W1p.posPart_eq_self_of_ae_nonneg (by norm_num) hv]
    exact ((W1p.continuous_posPart (mu := volume) (Omega := Ω) (by norm_num)).tendsto _).comp
      hφ_tend
  have he_tend : Tendsto (fun j ↦ energyFormH1 (fun _ ↦ 1) 0 0 w
      (W1p.posPart (by norm_num) (W1p.ofTestFunctionₗ volume Ω 2 (φSeq j)))) atTop
      (𝓝 (energyFormH1 (fun _ ↦ 1) 0 0 w (v : W1p volume Ω 2))) := by
    simpa only [Function.comp_def, energyFormH1L_apply hcoeff] using
      ((energyFormH1L hcoeff w).continuous.tendsto _).comp hpos_tend
  exact ge_of_tendsto he_tend (Eventually.of_forall fun j ↦ hpos_nonneg (φSeq j))

end WeakHelpers

/-! ### 3. Bounded Regularity and Positivity Dichotomy -/

section BoundedRegularity

variable {n : ℕ}

private lemma memLp_comp_of_ae_abs_le
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {f : ℝ → ℝ} (hf_cont : Continuous f) {u : W1p volume Ω 2} {M : ℝ}
    (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value u x| ≤ M)
    (B : ℝ) (hB : ∀ t ∈ Icc (-M) M, |f t| ≤ B) (p : ℝ≥0∞) :
    MemLp (fun x ↦ f (W1p.value u x)) p (volume.restrict (Ω : Set _)) :=
  MemLp.of_bound (aesm_comp_val hf_cont u) B
    (hu_bdd.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hB _ (abs_le.mp hx))

private lemma isWeakSolutionDirichlet_of_isWeakStableSolution_bounded
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {f : ℝ → ℝ} (hf_cont : Continuous f) {u : W1p0 volume Ω 2}
    (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    {M : ℝ} (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (u : W1p volume Ω 2) x| ≤ M)
    (B : ℝ) (hB : ∀ t ∈ Icc (-M) M, |f t| ≤ B) :
    ∃ (hf_memL2 : MemLp (fun x ↦ f (W1p.value (u : W1p volume Ω 2) x)) 2
        (volume.restrict (Ω : Set _))),
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (hf_memL2.toLp _) u ∧
      (∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set _),
            f (W1p.value (u : W1p volume Ω 2) x) * W1p.value (v : W1p volume Ω 2) x) := by
  have hf_memL2 : MemLp (fun x ↦ f (W1p.value (u : W1p volume Ω 2) x)) 2
      (volume.restrict (Ω : Set _)) :=
    memLp_comp_of_ae_abs_le hf_cont hu_bdd B hB 2
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hdir : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (hf_memL2.toLp _) u := by
    rw [isWeakSolutionDirichlet_iff_forall_testFunction hcoeff]; intro φ
    rw [energyFormH1_one_zero_zero_ofTestFunctionₗ, hu.weak_eq φ]
    exact integral_congr_ae (hf_memL2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨hf_memL2, hdir, fun v ↦ ((isWeakSolutionDirichlet_iff _ _).mp hdir v).trans ?_⟩
  exact integral_congr_ae (hf_memL2.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma holderOnWith_preciseRepresentative_of_bounded (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : ℝ → ℝ} (hf_cont : Continuous f) {u : W1p0 volume Ω 2}
    (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    {M : ℝ} (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (u : W1p volume Ω 2) x| ≤ M)
    (B : ℝ) (hB : ∀ t ∈ Icc (-M) M, |f t| ≤ B) :
    ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)]
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)) ∧
      (∀ x ∈ (Ω : Set _), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0,
        HolderOnWith K α
          (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)))
          T) ∧
      ContinuousOn
        (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)))
        (Ω : Set _) ∧
      ∀ x ∈ (Ω : Set _),
        |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2)) x| ≤
          M := by
  have : NeZero n := ⟨by omega⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨r, hr1, hrn⟩ : ∃ r : ℝ≥0, 1 < r ∧ (Fintype.card (Fin n) : ℝ) < 2 * (r : ℝ) := by
    refine ⟨((n + 2 : ℕ) : ℝ≥0), ?_, ?_⟩
    · exact_mod_cast (by omega : 1 < n + 2)
    · rw [Fintype.card_fin, NNReal.coe_natCast, Nat.cast_add, Nat.cast_ofNat]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  have hf_memLr : MemLp (fun x ↦ f (W1p.value (u : W1p volume Ω 2) x)) r
      (volume.restrict (Ω : Set _)) :=
    memLp_comp_of_ae_abs_le hf_cont hu_bdd B hB r
  obtain ⟨_, _, hweak_all⟩ :=
    isWeakSolutionDirichlet_of_isWeakStableSolution_bounded hf_cont hu hu_bdd B hB
  obtain ⟨α₀, _, hα₀, _, _, hhol⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp (mu := volume) (lam := 1) (Lam := 1) hr1 hrn
  obtain ⟨α, hα_pos, hα_lt1, hα_le⟩ : ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧ α ≤ α₀ :=
    ⟨min α₀ (1 / 2 : ℝ≥0), lt_min hα₀ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
  let pu : EuclideanSpace ℝ (Fin n) → ℝ :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2))
  have hpu_ae : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] pu :=
    W1p.ae_eq_preciseRepresentative (u : W1p volume Ω 2)
  have hpu_hol : ∀ x ∈ (Ω : Set _), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α pu T := fun x hx ↦ by
    obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    have hcth : cthickening (ρ / 4) (closedBall x (ρ / 2)) ⊆ (Ω : Set _) := by
      rw [cthickening_closedBall (by positivity) (by positivity)]
      exact (closedBall_subset_ball (by linarith)).trans hρΩ
    have hH0 := hhol (Omega := Ω) (a := fun _ ↦ 1) (uniformlyEllipticOn_const_one_one _)
      aestronglyMeasurable_const hf_memLr hweak_all (by positivity : 0 < ρ / 4) hcth
    refine ⟨closedBall x (ρ / 2), closedBall_mem_nhds x (half_pos hρ), _,
      HolderOnWith.of_le (D := ρ.toNNReal) (fun y hy z hz ↦ ?_) hH0 hα_le⟩
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal ((dist_triangle y x z).trans (by
      have hy' := mem_closedBall.mp hy
      have hz' := mem_closedBall.mp hz
      rw [dist_comm] at hz'
      linarith))
  have hpu_cont : ContinuousOn pu (Ω : Set _) := fun y hy ↦ by
    obtain ⟨T, hT, K, hK⟩ := hpu_hol y hy
    exact ((hK.continuousOn hα_pos).continuousAt hT).continuousWithinAt
  have hpu_bd : ∀ x ∈ (Ω : Set _), |pu x| ≤ M := fun x hx ↦
    continuous_le_of_ae_le Ω.isOpen (continuous_abs.comp_continuousOn hpu_cont)
      (by filter_upwards [hu_bdd, hpu_ae] with y h1 h2; rwa [Function.comp_apply, ← h2]) hx
  refine ⟨α, hα_pos, hα_lt1, hpu_ae, hpu_hol, hpu_cont, hpu_bd⟩

private lemma holderOnWith_neg_comp_of_locallyLipschitz
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f)
    {pu : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ≥0} {M : ℝ}
    (hpu_hol : ∀ x ∈ (Ω : Set _), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α pu T)
    (hpu_bd : ∀ x ∈ (Ω : Set _), |pu x| ≤ M) :
    ∀ x ∈ (Ω : Set _), ∃ T ∈ 𝓝 x, ∃ K : ℝ≥0, HolderOnWith K α (fun y ↦ -f (pu y)) T := by
  intro x hx
  obtain ⟨T, hT, K, hK⟩ := hpu_hol x hx
  obtain ⟨r₁, hr₁, hr₁T⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hT (Ω.isOpen.mem_nhds hx))
  obtain ⟨Lf, hLf⟩ := hf_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -M) (b := M))
  refine ⟨ball x r₁, ball_mem_nhds x hr₁, Lf * K, ?_⟩
  have hneg_lip : LipschitzOnWith Lf (fun t ↦ -f t) (Icc (-M) M) :=
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      simpa [Real.dist_eq, abs_sub_comm] using hLf.dist_le_mul a ha b hb
  have hcomp := (holderOnWith_one.mpr hneg_lip).comp (hK.mono (hr₁T.trans inter_subset_left))
    (fun y hy ↦ abs_le.mp (hpu_bd y (hr₁T hy).2))
  simpa only [NNReal.coe_one, NNReal.rpow_one, one_mul, Function.comp_def] using hcomp

private theorem exists_classical_eq_ae_aux (hn : 2 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    {M : ℝ} (hu_bdd : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (u : W1p volume Ω 2) x| ≤ M) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] v ∧
      ContDiffOn ℝ 2 v (Ω : Set _) ∧ ContinuousOn v (closure (Ω : Set _)) ∧
      (∀ x ∈ frontier (Ω : Set _), v x = 0) ∧ (∀ x ∈ (Ω : Set _), 0 ≤ v x) ∧
      ((∀ x ∈ (Ω : Set _), v x = 0) ∨ (∀ x ∈ (Ω : Set _), 0 < v x)) ∧
      IsClassicalStableSolution Ω f v := by
  have : NeZero n := ⟨by omega⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hf_lip.continuous.continuousOn
  set B : ℝ := max B₀ 0
  have hB : ∀ t ∈ Icc (-M) M, |f t| ≤ B := fun t ht ↦
    (show |f t| ≤ B₀ by simpa [Real.norm_eq_abs] using hB₀ t ht).trans (le_max_left _ _)
  obtain ⟨α, hα_pos, hα_lt1, hpu_ae, hpu_hol, hpu_cont, hpu_bd⟩ :=
    holderOnWith_preciseRepresentative_of_bounded hn hΩ hf_lip.continuous hu hu_bdd B hB
  let pu : EuclideanSpace ℝ (Fin n) → ℝ :=
    TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value (u : W1p volume Ω 2))
  have hnegf_bd : Bornology.IsBounded ((fun x ↦ -f (pu x)) '' (Ω : Set _)) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_neg]
    exact hB (pu x) (abs_le.mp (hpu_bd x hx))
  have hnegf_hol := holderOnWith_neg_comp_of_locallyLipschitz hf_lip hpu_hol hpu_bd
  obtain ⟨v, hv_c2, hv_cont, hv_lap, hv_fr, _, _⟩ :=
    existsUnique_poisson_dirichlet_of_exterior_cone hn hα_pos hα_lt1 Ω.isOpen hΩ.isBounded
      hΩ.forall_mem_frontier_exists_hasExteriorConeAt hnegf_bd hnegf_hol (g := 0) continuousOn_const
  obtain ⟨hf_memL2, hdir, _⟩ :=
    isWeakSolutionDirichlet_of_isWeakStableSolution_bounded hf_lip.continuous hu hu_bdd B hB
  have huv : W1p.value (u : W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set _)] v := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    obtain ⟨R, _, hball⟩ := hΩ.isBounded.subset_ball_lt 0 0
    refine hdir.value_ae_eq_of_contDiffOn hball hv_c2 hv_cont (fun x hx ↦ hv_fr hx) ?_
    filter_upwards [hf_memL2.coeFn_toLp, hpu_ae, ae_restrict_mem Ω.isOpen.measurableSet]
      with x h1 h2 hxΩ
    rw [h1, h2, Pi.neg_apply, hv_lap x hxΩ, neg_neg]
  have hv_pde : ∀ x ∈ (Ω : Set _), -Δ v x = f (v x) := fun x hx ↦ by
    dsimp only [pu] at hv_lap
    rw [hv_lap x hx, neg_neg,
      continuous_eq_of_ae_eq Ω.isOpen hpu_cont hv_c2.continuousOn (hpu_ae.symm.trans huv) hx]
  have hv_nonneg : ∀ x ∈ (Ω : Set _), 0 ≤ v x := by
    have hnonneg_ae := ae_nonneg_of_isWeakSolutionDirichlet_nonneg (Ω := Ω) hΩ.isBounded hdir
      (hf_memL2.coeFn_toLp.mono fun x hx ↦ hx ▸ hf_nonneg _)
    refine fun x hx ↦ neg_nonpos.mp (continuous_le_of_ae_le Ω.isOpen hv_c2.continuousOn.neg (c := 0)
      ?_ hx)
    filter_upwards [hnonneg_ae, huv] with y h1 h2
    rw [Pi.neg_apply, ← h2, neg_nonpos]; exact h1
  have hv_dich : (∀ x ∈ (Ω : Set _), v x = 0) ∨ (∀ x ∈ (Ω : Set _), 0 < v x) := by
    by_cases hzero : ∃ x₀ ∈ (Ω : Set _), v x₀ = 0
    · left; obtain ⟨x₀, hx₀, hvx₀⟩ := hzero
      have hconst := TauCeti.eqOn_const_of_laplacian_nonpos_of_isMinOn Ω.isOpen hx₀
        hΩ.isPreconnected (fun y hy ↦ hv_c2.contDiffAt (Ω.isOpen.mem_nhds hy))
        (fun y hy ↦ by linarith [hv_pde y hy, hf_nonneg (v y)])
        (fun y hy ↦ hvx₀.symm ▸ hv_nonneg y hy)
      exact fun y hy ↦ by simpa [hvx₀] using hconst hy
    · right; push Not at hzero
      exact fun x hx ↦ lt_of_le_of_ne (hv_nonneg x hx) (Ne.symm (hzero x hx))
  refine ⟨v, huv, hv_c2, hv_cont, fun x hx ↦ hv_fr hx, hv_nonneg, hv_dich, hv_c2, hv_pde,
    fun φ ↦ ?_⟩
  calc ∫ x in (Ω : Set _), lowerDeriv f (v x) * (φ x) ^ 2
      = ∫ x in (Ω : Set _),
          lowerDeriv f (W1p.value (u : W1p volume Ω 2) x) * (φ x) ^ 2 :=
        integral_congr_ae (huv.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    _ ≤ ∫ x in (Ω : Set _),
          ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ 2 := hu.stability φ

/-- **Classical regularity and positivity dichotomy for bounded weak stable solutions.**
On a bounded smooth convex domain `Ω ⊆ ℝⁿ` (`n ≥ 2`), if `f : ℝ → ℝ` is locally Lipschitz and
nonnegative, and `u ∈ W^{1,2}_0(Ω)` is an essentially bounded weak stable solution to
`-Δ u = f(u)` on `Ω`, then `u` agrees a.e. with a classical stable solution
`v ∈ C²(Ω) ∩ C⁰(closure Ω)` vanishing on `frontier Ω`, nonnegative on `Ω`, and satisfying the
strong-maximum-principle dichotomy `(∀ x ∈ Ω, v x = 0) ∨ (∀ x ∈ Ω, 0 < v x)`. -/
theorem exists_classical_eq_ae_of_isWeakStableSolution_bounded (hn : 2 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω)
    {f : ℝ → ℝ} (hf_lip : LocallyLipschitz f) (hf_nonneg : ∀ t, 0 ≤ f t)
    {u : W1p0 volume ⟨Ω, hΩ.isOpen⟩ 2}
    (hu : IsWeakStableSolution ⟨Ω, hΩ.isOpen⟩ f (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2))
    {M : ℝ}
    (hu_bdd : ∀ᵐ x ∂volume.restrict Ω, |W1p.value (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2) x| ≤ M) :
    ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      W1p.value (u : W1p volume ⟨Ω, hΩ.isOpen⟩ 2) =ᵐ[volume.restrict Ω] v ∧
      ContDiffOn ℝ 2 v Ω ∧ ContinuousOn v (closure Ω) ∧ (∀ x ∈ frontier Ω, v x = 0) ∧
      (∀ x ∈ Ω, 0 ≤ v x) ∧ ((∀ x ∈ Ω, v x = 0) ∨ (∀ x ∈ Ω, 0 < v x)) ∧
      IsClassicalStableSolution ⟨Ω, hΩ.isOpen⟩ f v :=
  exists_classical_eq_ae_aux (Ω := ⟨Ω, hΩ.isOpen⟩) hn hΩ hf_lip hf_nonneg hu hu_bdd

end BoundedRegularity

/-! ### 4. Monotone Subsolution Iteration -/

section MonotoneIteration

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private lemma exists_w1p0_coe_sub (a b : W1p0 volume Ω 2) :
    ∃ c : W1p0 volume Ω 2, c = a - b ∧
      (c : W1p volume Ω 2) = (a : W1p volume Ω 2) - (b : W1p volume Ω 2) :=
  ⟨a - b, rfl, Submodule.coe_sub (p := (w1p0Submodule volume Ω 2).toSubmodule) a b⟩

private lemma monotone_iter_le_u
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {f g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) (hglef : ∀ t, g t ≤ f t)
    {u wm twm : W1p volume Ω 2} (hu : IsWeakStableSolution Ω f u)
    {C : ℝ} (hC : 0 < C)
    (hlow : ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    (hmem : W1p.posPart (by norm_num) (twm - u) ∈ w1p0Submodule volume Ω 2)
    (htwm_eq : ∀ φ : 𝓓(Ω, ℝ),
      energyFormH1 (fun _ ↦ 1) 0 0 twm (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), g (W1p.value wm x) * φ x)
    (hih : ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value wm x ≤ W1p.value u x) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), W1p.value twm x ≤ W1p.value u x := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  refine value_le_of_energyFormH1_le hcoeff hmem hC hlow fun v hv ↦ ?_
  rw [← sub_nonneg, ← energyFormH1_sub_left hcoeff]
  refine energyFormH1_nonneg_of_forall_testFunction_nonneg (fun φ hφ ↦ ?_) hv
  rw [← energyFormH1_one_zero_zero_ofTestFunctionₗ, energyFormH1_sub_left hcoeff,
    energyFormH1_one_zero_zero_ofTestFunctionₗ, hu.weak_eq φ, htwm_eq φ]
  have hloc_g : IntegrableOn (fun x ↦ g (W1p.value wm x)) (Ω : Set _) volume :=
    (memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2 wm).integrable one_le_two
  exact sub_nonneg.mpr (integral_mono_ae
    (integrableOn_mul_of_locallyIntegrableOn hloc_g.locallyIntegrableOn
      φ.continuous φ.hasCompactSupport φ.tsupport_subset)
    (integrableOn_mul_of_locallyIntegrableOn hu.locallyIntegrableOn_comp
      φ.continuous φ.hasCompactSupport φ.tsupport_subset)
    (hih.mono fun x hx ↦ mul_le_mul_of_nonneg_right ((hg_mono hx).trans (hglef _)) (hφ x)))

private lemma ae_nonneg_of_isWeakStableSolution_nonneg
    {f : ℝ → ℝ} (hf_nonneg : ∀ t, 0 ≤ f t)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    {C : ℝ} (hC : 0 < C)
    (hlow : ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (u : W1p volume Ω 2) x := by
  obtain ⟨nu, hnu_mem, hnu_coe⟩ : ∃ nu : W1p volume Ω 2,
      nu ∈ w1p0Submodule volume Ω 2 ∧ nu = -(u : W1p volume Ω 2) :=
    ⟨-(u : W1p volume Ω 2), (w1p0Submodule volume Ω 2).neg_mem u.2, rfl⟩
  have hle0 := value_nonpos_of_energyFormH1_nonpos
    (W1p.posPart_mem_w1p0Submodule (by norm_num) hnu_mem) hC hlow fun v hv ↦ by
      rw [hnu_coe, energyFormH1_neg_left, neg_nonpos]
      refine energyFormH1_nonneg_of_forall_testFunction_nonneg (fun φ hφ ↦ ?_) hv
      rw [hu.weak_eq φ]
      exact setIntegral_nonneg Ω.isOpen.measurableSet fun x _ ↦
        mul_nonneg (hf_nonneg _) (hφ x)
  filter_upwards [hle0, W1p.value_neg_ae (u : W1p volume Ω 2)] with x h1 h2
  rwa [hnu_coe, h2, Pi.neg_apply, neg_nonpos] at h1

private lemma monotone_iter_bounds [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {f g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) (hglef : ∀ t, g t ≤ f t)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
    (T : W1p0 volume Ω 2 → W1p0 volume Ω 2)
    (hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v))
    (hT_test : ∀ (v : W1p0 volume Ω 2) (φ : 𝓓(Ω, ℝ)),
      energyFormH1 (fun _ ↦ 1) 0 0 (T v : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), g (W1p.value (v : W1p volume Ω 2) x) * φ x)
    (wSeq : ℕ → W1p0 volume Ω 2) (hw0 : (wSeq 0 : W1p volume Ω 2) = 0)
    (hws : ∀ m, wSeq (m + 1) = T (wSeq m)) :
    (∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (wSeq m : W1p volume Ω 2) x) ∧
    (∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wSeq m : W1p volume Ω 2) x ≤ W1p.value (wSeq (m + 1) : W1p volume Ω 2) x) ∧
    (∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wSeq m : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x) := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  obtain ⟨C, hC, hlow⟩ := exists_coercive_laplacian_of_isBounded (Ω := Ω) hΩ.isBounded
  have hzero_ae := Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))
  have hw_nonneg : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      0 ≤ W1p.value (wSeq m : W1p volume Ω 2) x := fun m ↦ by
    cases m with
    | zero =>
      filter_upwards [hzero_ae] with x hx
      rw [hw0, ← W1p.valueL_apply, map_zero, hx, Pi.zero_apply]
    | succ m =>
      rw [hws]
      exact ae_nonneg_of_isWeakSolutionDirichlet_nonneg (Ω := Ω) hΩ.isBounded (hT_sol (wSeq m))
        ((hrhs_ae (wSeq m)).mono fun x hx ↦ by rw [hx]; exact hg_nonneg _)
  have hw_mono : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wSeq m : W1p volume Ω 2) x ≤ W1p.value (wSeq (m + 1) : W1p volume Ω 2) x := by
    intro m; induction m with
    | zero =>
      filter_upwards [hw_nonneg 1, hzero_ae] with x h1 h0
      rw [hw0, ← W1p.valueL_apply, map_zero, h0, Pi.zero_apply]; exact h1
    | succ m ih =>
      rw [hws (m + 1), hws m]
      refine (hT_sol (wSeq m)).value_le_of_energy_bound (hT_sol (T (wSeq m))) hcoeff hC hlow ?_
      filter_upwards [hrhs_ae (wSeq m), hrhs_ae (T (wSeq m)), ih] with x h1 h2 hle
      rw [h1, h2, ← hws m]; exact hg_mono hle
  have hu_nonneg := ae_nonneg_of_isWeakStableSolution_nonneg
    (fun t ↦ (hg_nonneg t).trans (hglef t)) hu hC hlow
  have hw_le_u : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wSeq m : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x := by
    intro m; induction m with
    | zero =>
      filter_upwards [hu_nonneg, hzero_ae] with x hu0 h0
      rw [hw0, ← W1p.valueL_apply, map_zero, h0, Pi.zero_apply]; exact hu0
    | succ m ih =>
      rw [hws]
      exact monotone_iter_le_u hg_cont hg_mono hg_nonneg hg_bdd hglef hu hC hlow
        (W1p.posPart_mem_w1p0Submodule (by norm_num)
          ((w1p0Submodule volume Ω 2).sub_mem (T (wSeq m)).2 u.2))
        (hT_test (wSeq m)) ih
  exact ⟨hw_nonneg, hw_mono, hw_le_u⟩

private lemma monotone_iter_unif_bdd [Nonempty (Fin n)]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    {G : ℝ} (hg_bdd : ∀ t, g t ≤ G)
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
    (T : W1p0 volume Ω 2 → W1p0 volume Ω 2)
    (hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v))
    (wSeq : ℕ → W1p0 volume Ω 2) (hw0 : (wSeq 0 : W1p volume Ω 2) = 0)
    (hws : ∀ m, wSeq (m + 1) = T (wSeq m)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (wSeq m : W1p volume Ω 2) x| ≤ M := by
  have hG0 : 0 ≤ G := (hg_nonneg 0).trans (hg_bdd 0)
  obtain ⟨r, hr1, hrn⟩ : ∃ r : ℝ≥0, 1 < r ∧ (Fintype.card (Fin n) : ℝ) < 2 * (r : ℝ) := by
    refine ⟨((n + 2 : ℕ) : ℝ≥0), by exact_mod_cast (by omega : 1 < n + 2), ?_⟩
    rw [Fintype.card_fin, NNReal.coe_natCast, Nat.cast_add, Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨Cs, _, hstamp⟩ := exists_ae_abs_value_le_mul_div_mul_rpow (ι := Fin n) (mu := volume)
    hr1 hrn
  let M_unif : ℝ := Cs * (G * (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal ^
    (1 / (r : ℝ))) / 1 *
    volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) ^ (2 / (Fintype.card (Fin n) : ℝ) - (r : ℝ)⁻¹)
  refine ⟨max M_unif 0, le_max_right _ _, fun m ↦ ?_⟩
  cases m with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
      with x h0
    rw [hw0, ← W1p.valueL_apply, map_zero, h0, Pi.zero_apply, abs_zero]; exact le_max_right _ _
  | succ m =>
    rw [hws]
    have hg_memr := memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd r (wSeq m : W1p volume Ω 2)
    have hsol_m : ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (T (wSeq m) : W1p volume Ω 2) (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set _), g (W1p.value (wSeq m : W1p volume Ω 2) x) *
            W1p.value (v : W1p volume Ω 2) x :=
      fun v ↦ ((isWeakSolutionDirichlet_iff _ _).mp (hT_sol (wSeq m)) v).trans
        (integral_congr_ae ((hrhs_ae (wSeq m)).mono fun x hx ↦ by dsimp only; rw [hx]))
    have hst := hstamp (Omega := Ω) (a := fun _ ↦ 1) (c := 0) (lam := 1) (Lam := 1) (gamma := 0)
      hΩ.isBounded.measure_lt_top.ne (uniformlyEllipticOn_const_one_one _)
      aestronglyMeasurable_const aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      hg_memr hsol_m
    have heLp_le : (eLpNorm (fun x ↦ g (W1p.value (wSeq m : W1p volume Ω 2) x)) r
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).toReal ≤
        G * (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ (1 / (r : ℝ)) := by
      have hbd := eLpNorm_le_of_ae_bound (p := (r : ℝ≥0∞)) hg_memr.aestronglyMeasurable (C := G)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _)]; exact hg_bdd _)
      have hne : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) Set.univ ≠ ⊤ := by
        simpa [Measure.restrict_apply_univ] using hΩ.isBounded.measure_lt_top.ne
      refine (ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hne) ENNReal.ofReal_ne_top) hbd).trans_eq ?_
      rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hG0,
        ← ENNReal.toReal_rpow, ENNReal.coe_toReal, one_div, mul_comm]
    filter_upwards [hst] with x hx
    refine (hx.trans ?_).trans (le_max_left _ _); dsimp only [M_unif]; gcongr

private lemma monotone_iter_rhs_cauchy
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    {G : ℝ} (hg_bdd : ∀ t, g t ≤ G)
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
    (wSeq : ℕ → W1p0 volume Ω 2)
    (hw_mono : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wSeq m : W1p volume Ω 2) x ≤ W1p.value (wSeq (m + 1) : W1p volume Ω 2) x)
    {M : ℝ} (hw_unif_bdd : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (wSeq m : W1p volume Ω 2) x| ≤ M) :
    CauchySeq (fun m ↦ rhs (wSeq m)) := by
  let wLim : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ⨆ m : ℕ, W1p.value (wSeq m : W1p volume Ω 2) x
  have hlim_ae : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun m ↦ g (W1p.value (wSeq m : W1p volume Ω 2) x)) atTop (𝓝 (g (wLim x))) := by
    filter_upwards [ae_all_iff.2 hw_mono, ae_all_iff.2 hw_unif_bdd] with x hm hb
    exact (hg_cont.tendsto _).comp (tendsto_atTop_ciSup (monotone_nat_of_le_succ hm)
      ⟨M, by rintro _ ⟨m, rfl⟩; exact (le_abs_self _).trans (hb m)⟩)
  have hgLim_mem : MemLp (fun x ↦ g (wLim x)) 2 (volume.restrict (Ω : Set _)) :=
    MemLp.of_bound (aestronglyMeasurable_of_tendsto_ae atTop
      (fun m ↦ (memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2
        (wSeq m : W1p volume Ω 2)).aestronglyMeasurable) hlim_ae) G
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg _)]; exact hg_bdd _)
  have hsq : Tendsto (fun m ↦ ∫ x in (Ω : Set _),
      (g (W1p.value (wSeq m : W1p volume Ω 2) x) - g (wLim x)) ^ 2) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ in (Ω : Set (EuclideanSpace ℝ (Fin n))), (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * G) ^ 2)
      (fun m ↦ (((memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2
        (wSeq m : W1p volume Ω 2)).aestronglyMeasurable.sub
        hgLim_mem.aestronglyMeasurable).pow 2)) (integrable_const _)
      (fun m ↦ ae_of_all _ fun x ↦ ?_)
      (hlim_ae.mono fun x hx ↦ by
        simpa only [sub_self, zero_pow two_ne_zero] using (hx.sub_const (g (wLim x))).pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨?_, ?_⟩) 2 <;>
      linarith [hg_nonneg (W1p.value (wSeq m : W1p volume Ω 2) x),
        hg_bdd (W1p.value (wSeq m : W1p volume Ω 2) x), hg_nonneg (wLim x), hg_bdd (wLim x)]
  have htend : Tendsto (fun m ↦ rhs (wSeq m)) atTop (𝓝 (hgLim_mem.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (hsq.sqrt.congr fun m ↦ ?_).trans (by simp)
    symm; rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1
    rw [← Lp.integral_norm_sq_eq_norm_sq (rhs (wSeq m) - hgLim_mem.toLp _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (rhs (wSeq m)) (hgLim_mem.toLp _), hrhs_ae (wSeq m),
      hgLim_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Real.norm_eq_abs, sq_abs]
  exact htend.cauchySeq

private lemma isWeakSolutionDirichlet_sub_of_laplacian
    {f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))}
    {u₁ u₂ d : W1p0 volume Ω 2}
    (hd_coe : (d : W1p volume Ω 2) = (u₁ : W1p volume Ω 2) - (u₂ : W1p volume Ω 2))
    (hu₁ : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f₁ u₁)
    (hu₂ : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 f₂ u₂) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (f₁ - f₂) d := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  rw [isWeakSolutionDirichlet_iff]; intro v
  have h1 := (isWeakSolutionDirichlet_iff f₁ u₁).mp hu₁ v
  have h2 := (isWeakSolutionDirichlet_iff f₂ u₂).mp hu₂ v
  have hint1 : Integrable (fun x ↦ f₁ x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp f₁).integrable_mul (Lp.memLp (W1p.value (v : W1p volume Ω 2)))
  have hint2 : Integrable (fun x ↦ f₂ x * W1p.value (v : W1p volume Ω 2) x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp f₂).integrable_mul (Lp.memLp (W1p.value (v : W1p volume Ω 2)))
  rw [hd_coe, energyFormH1_sub_left hcoeff, h1, h2, ← integral_sub hint1 hint2]
  exact integral_congr_ae ((Lp.coeFn_sub f₁ f₂).mono fun x hx ↦ by
    dsimp only; rw [hx, Pi.sub_apply, sub_mul])

private lemma monotone_iter_cauchy
    {C : ℝ} (hC : 0 < C)
    (hlow : ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (T : W1p0 volume Ω 2 → W1p0 volume Ω 2)
    (hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v))
    (wSeq : ℕ → W1p0 volume Ω 2) (hws : ∀ m, wSeq (m + 1) = T (wSeq m))
    (hrhs_cauchy : CauchySeq (fun m ↦ rhs (wSeq m))) :
    CauchySeq wSeq := by
  rw [Metric.cauchySeq_iff] at hrhs_cauchy ⊢
  intro ε hε; obtain ⟨N, hN⟩ := hrhs_cauchy (ε * C) (mul_pos hε hC)
  refine ⟨N + 1, fun m hm l hl ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain ⟨d, hd_eq, hd_coe⟩ := exists_w1p0_coe_sub (T (wSeq m')) (T (wSeq l'))
  have hdiff_sol := isWeakSolutionDirichlet_sub_of_laplacian hd_coe (hT_sol (wSeq m'))
    (hT_sol (wSeq l'))
  have hdist : dist (wSeq (m' + 1)) (wSeq (l' + 1)) ≤
      dist (rhs (wSeq m')) (rhs (wSeq l')) / C := by
    rw [hws m', hws l', dist_eq_norm, ← hd_eq, dist_eq_norm]
    exact norm_le_of_isWeakSolutionDirichlet hC hlow hdiff_sol
  exact (hdist.trans_lt (div_lt_div_of_pos_right (hN m' (by omega) l' (by omega)) hC)).trans_eq
    (mul_div_cancel_right₀ ε hC.ne')

private lemma monotone_iter_limit_eq
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    {G : ℝ} (hg_bdd : ∀ t, g t ≤ G)
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
    (T : W1p0 volume Ω 2 → W1p0 volume Ω 2)
    (hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v))
    (wSeq : ℕ → W1p0 volume Ω 2) (hws : ∀ m, wSeq (m + 1) = T (wSeq m))
    {w : W1p0 volume Ω 2} (hw_tend : Tendsto wSeq atTop (𝓝 w))
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    (hns_ae : ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun m ↦ W1p.value (wSeq (ns m) : W1p volume Ω 2) x) atTop
        (𝓝 (W1p.value (w : W1p volume Ω 2) x)))
    (v : W1p0 volume Ω 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (v : W1p volume Ω 2) =
      ∫ x in (Ω : Set _), g (W1p.value (w : W1p volume Ω 2) x) *
        W1p.value (v : W1p volume Ω 2) x := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hlhs : Tendsto (fun m ↦ energyFormH1 (fun _ ↦ 1) 0 0
      (wSeq (ns m + 1) : W1p volume Ω 2) (v : W1p volume Ω 2)) atTop
      (𝓝 (energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (v : W1p volume Ω 2))) := by
    have h1 := ((w1p0Submodule volume Ω 2).toSubmodule.subtypeL.continuous.tendsto w).comp
      (hw_tend.comp ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop))
    exact ((((energyFormH1L hcoeff).flip (v : W1p volume Ω 2)).continuous.congr fun z ↦
      energyFormH1L_apply hcoeff z (v : W1p volume Ω 2)).tendsto _).comp h1
  have hrhs : Tendsto (fun m ↦ ∫ x in (Ω : Set _),
      g (W1p.value (wSeq (ns m) : W1p volume Ω 2) x) * W1p.value (v : W1p volume Ω 2) x) atTop
      (𝓝 (∫ x in (Ω : Set _), g (W1p.value (w : W1p volume Ω 2) x) *
        W1p.value (v : W1p volume Ω 2) x)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ G * |W1p.value (v : W1p volume Ω 2) x|)
      (fun m ↦ (memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2
        (wSeq (ns m) : W1p volume Ω 2)).aestronglyMeasurable.mul
        (Lp.memLp (W1p.value (v : W1p volume Ω 2))).aestronglyMeasurable)
      (((Lp.memLp (W1p.value (v : W1p volume Ω 2))).integrable one_le_two).abs.const_mul G)
      (fun m ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hg_bdd _) (abs_nonneg _))
      (hns_ae.mono fun x hx ↦ ((hg_cont.tendsto _).comp hx).mul tendsto_const_nhds)
  have heq_m : ∀ m, energyFormH1 (fun _ ↦ 1) 0 0 (wSeq (ns m + 1) : W1p volume Ω 2)
      (v : W1p volume Ω 2) =
      ∫ x in (Ω : Set _), g (W1p.value (wSeq (ns m) : W1p volume Ω 2) x) *
        W1p.value (v : W1p volume Ω 2) x := fun m ↦ by
    rw [hws (ns m)]
    exact ((isWeakSolutionDirichlet_iff _ _).mp (hT_sol (wSeq (ns m))) v).trans
      (integral_congr_ae ((hrhs_ae (wSeq (ns m))).mono fun x hx ↦ by dsimp only; rw [hx]))
  exact tendsto_nhds_unique hlhs (hrhs.congr fun m ↦ (heq_m m).symm)

private lemma exists_rhs_and_operator
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G)
    {C : ℝ} (hC : 0 < C)
    (hlow : ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2)) :
    ∃ (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
      (T : W1p0 volume Ω 2 → W1p0 volume Ω 2),
      (∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
        fun x ↦ g (W1p.value (v : W1p volume Ω 2) x)) ∧
      (∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v)) ∧
      (∀ (v : W1p0 volume Ω 2) (φ : 𝓓(Ω, ℝ)),
        energyFormH1 (fun _ ↦ 1) 0 0 (T v : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          ∫ x in (Ω : Set _), g (W1p.value (v : W1p volume Ω 2) x) * φ x) := by
  have hcoeff := memLp_energyIntegrand_laplacian Ω
  have hcoerc : IsCoercive (energyFormH1L0 hcoeff) := isCoercive_energyFormH1L0 hcoeff hC hlow
  let rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set _)) := fun v ↦
    (memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2 (v : W1p volume Ω 2)).toLp
      (fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
  have hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x) := fun v ↦
    (memLp_comp_of_bounds hg_cont hg_nonneg hg_bdd 2 (v : W1p volume Ω 2)).coeFn_toLp
  let T : W1p0 volume Ω 2 → W1p0 volume Ω 2 := fun v ↦ weakSolutionDirichlet hcoeff hcoerc (rhs v)
  have hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v) :=
    fun v ↦ isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoerc (rhs v)
  refine ⟨rhs, T, hrhs_ae, hT_sol, fun v φ ↦ ?_⟩
  exact ((hT_sol v).energyFormH1_ofTestFunctionₗ φ).trans
    (integral_congr_ae ((hrhs_ae v).mono fun x hx ↦ by dsimp only; rw [hx]))

private lemma exists_limit_of_cauchy_w1p0
    {wSeq : ℕ → W1p0 volume Ω 2} (hw_cauchy : CauchySeq wSeq) :
    ∃ w : W1p0 volume Ω 2, Tendsto wSeq atTop (𝓝 w) := by
  have : CompleteSpace (W1p0 volume Ω 2) :=
    (w1p0Submodule volume Ω 2).isClosed.completeSpace_coe
  exact cauchySeq_tendsto_of_complete hw_cauchy

private lemma ae_tendsto_of_tendsto_w1p0
    {wSeq : ℕ → W1p0 volume Ω 2} {w : W1p0 volume Ω 2} (hw_tend : Tendsto wSeq atTop (𝓝 w)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂volume.restrict (Ω : Set _),
      Tendsto (fun m ↦ W1p.value (wSeq (ns m) : W1p volume Ω 2) x) atTop
        (𝓝 (W1p.value (w : W1p volume Ω 2) x)) := by
  have h1 : Tendsto (fun m ↦ (wSeq m : W1p volume Ω 2)) atTop (𝓝 (w : W1p volume Ω 2)) :=
    ((w1p0Submodule volume Ω 2).toSubmodule.subtypeL.continuous.tendsto w).comp hw_tend
  have h2 : Tendsto (fun m ↦ W1p.value (wSeq m : W1p volume Ω 2)) atTop
      (𝓝 (W1p.value (w : W1p volume Ω 2))) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto (w : W1p volume Ω 2)).comp h1
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp h2).exists_seq_tendsto_ae
  exact ⟨ns, hns, hns_ae⟩

private lemma exists_weak_monotone_limit
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ t, 0 ≤ g t)
    {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) {u : W1p0 volume Ω 2}
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
    (T : W1p0 volume Ω 2 → W1p0 volume Ω 2)
    (hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v))
    (wSeq : ℕ → W1p0 volume Ω 2) (hws : ∀ m, wSeq (m + 1) = T (wSeq m))
    (hw_nonneg : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      0 ≤ W1p.value (wSeq m : W1p volume Ω 2) x)
    (hw_le_u : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      W1p.value (wSeq m : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x)
    {M_unif : ℝ} (hw_unif_bdd : ∀ m, ∀ᵐ x ∂volume.restrict (Ω : Set _),
      |W1p.value (wSeq m : W1p volume Ω 2) x| ≤ M_unif)
    (hw_cauchy : CauchySeq wSeq) :
    ∃ w : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (w : W1p volume Ω 2) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _),
        W1p.value (w : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x) ∧
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (w : W1p volume Ω 2) x| ≤ M) ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set _), g (W1p.value (w : W1p volume Ω 2) x) *
            W1p.value (v : W1p volume Ω 2) x := by
  obtain ⟨w, hw_tend⟩ := exists_limit_of_cauchy_w1p0 hw_cauchy
  obtain ⟨ns, hns, hns_ae⟩ := ae_tendsto_of_tendsto_w1p0 hw_tend
  refine ⟨w, ?_, ?_, ⟨M_unif, ?_⟩, monotone_iter_limit_eq hg_cont hg_nonneg hg_bdd rhs hrhs_ae T
    hT_sol wSeq hws hw_tend hns hns_ae⟩
  · filter_upwards [hns_ae, ae_all_iff.2 hw_nonneg] with x hx h0
    exact ge_of_tendsto hx (Eventually.of_forall fun m ↦ h0 (ns m))
  · filter_upwards [hns_ae, ae_all_iff.2 hw_le_u] with x hx hle
    exact le_of_tendsto hx (Eventually.of_forall fun m ↦ hle (ns m))
  · filter_upwards [hns_ae, ae_all_iff.2 hw_unif_bdd] with x hx hb
    exact le_of_tendsto hx.abs (Eventually.of_forall fun m ↦ hb (ns m))

private lemma exists_weak_monotone_solution_of_operator [NeZero n] [Nonempty (Fin n)]
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) (hglef : ∀ t, g t ≤ f t)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2))
    {C : ℝ} (hC : 0 < C)
    (hlow : ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (w : W1p volume Ω 2))
    (rhs : W1p0 volume Ω 2 → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hrhs_ae : ∀ v : W1p0 volume Ω 2, ⇑(rhs v) =ᵐ[volume.restrict (Ω : Set _)]
      fun x ↦ g (W1p.value (v : W1p volume Ω 2) x))
    (T : W1p0 volume Ω 2 → W1p0 volume Ω 2)
    (hT_sol : ∀ v : W1p0 volume Ω 2, IsWeakSolutionDirichlet (fun _ ↦ 1) 0 0 (rhs v) (T v))
    (hT_test : ∀ (v : W1p0 volume Ω 2) (φ : 𝓓(Ω, ℝ)),
      energyFormH1 (fun _ ↦ 1) 0 0 (T v : W1p volume Ω 2) (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x in (Ω : Set _), g (W1p.value (v : W1p volume Ω 2) x) * φ x)
    (wSeq : ℕ → W1p0 volume Ω 2) (hw0 : (wSeq 0 : W1p volume Ω 2) = 0)
    (hws : ∀ m, wSeq (m + 1) = T (wSeq m)) :
    ∃ w : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (w : W1p volume Ω 2) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _),
        W1p.value (w : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x) ∧
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (w : W1p volume Ω 2) x| ≤ M) ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set _), g (W1p.value (w : W1p volume Ω 2) x) *
            W1p.value (v : W1p volume Ω 2) x := by
  obtain ⟨hw_nonneg, hw_mono, hw_le_u⟩ :=
    monotone_iter_bounds hΩ hg_cont hg_mono hg_nonneg hg_bdd hglef hu rhs hrhs_ae T hT_sol hT_test
      wSeq hw0 hws
  obtain ⟨M_unif, _, hw_unif_bdd⟩ :=
    monotone_iter_unif_bdd hΩ hg_cont hg_nonneg hg_bdd rhs hrhs_ae T hT_sol wSeq hw0 hws
  have hw_cauchy := monotone_iter_cauchy hC hlow rhs T hT_sol wSeq hws
    (monotone_iter_rhs_cauchy hg_cont hg_nonneg hg_bdd rhs hrhs_ae wSeq hw_mono hw_unif_bdd)
  exact exists_weak_monotone_limit hg_cont hg_nonneg hg_bdd rhs hrhs_ae T hT_sol wSeq hws
    hw_nonneg hw_le_u hw_unif_bdd hw_cauchy

/-- Monotone subsolution iteration for a bounded continuous monotone nonnegative nonlinearity `g`
dominated by `f` on `Ω`: produces `w ∈ W^{1,2}_0(Ω)` solving `-Δ w = g(w)` weakly with
`0 ≤ w ≤ u` a.e. and `|w| ≤ M` a.e. -/
theorem exists_weak_monotone_solution [NeZero n]
    (hΩ : IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {f g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : Monotone g)
    (hg_nonneg : ∀ t, 0 ≤ g t) {G : ℝ} (hg_bdd : ∀ t, g t ≤ G) (hglef : ∀ t, g t ≤ f t)
    {u : W1p0 volume Ω 2} (hu : IsWeakStableSolution Ω f (u : W1p volume Ω 2)) :
    ∃ w : W1p0 volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set _), 0 ≤ W1p.value (w : W1p volume Ω 2) x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set _),
        W1p.value (w : W1p volume Ω 2) x ≤ W1p.value (u : W1p volume Ω 2) x) ∧
      (∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set _), |W1p.value (w : W1p volume Ω 2) x| ≤ M) ∧
      ∀ v : W1p0 volume Ω 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (w : W1p volume Ω 2) (v : W1p volume Ω 2) =
          ∫ x in (Ω : Set _), g (W1p.value (w : W1p volume Ω 2) x) *
            W1p.value (v : W1p volume Ω 2) x := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨C, hC, hlow⟩ := exists_coercive_laplacian_of_isBounded (Ω := Ω) hΩ.isBounded
  obtain ⟨rhs, T, hrhs_ae, hT_sol, hT_test⟩ :=
    exists_rhs_and_operator hg_cont hg_nonneg hg_bdd hC hlow
  exact exists_weak_monotone_solution_of_operator hΩ hg_cont hg_mono hg_nonneg hg_bdd hglef hu
    hC hlow rhs hrhs_ae T hT_sol hT_test
    (fun m ↦ Nat.recOn m (0 : W1p0 volume Ω 2) (fun _ prev ↦ T prev))
    (Submodule.coe_zero (p := (w1p0Submodule volume Ω 2).toSubmodule))
    (fun _ ↦ rfl)

end MonotoneIteration

end TauCeti.PDE
