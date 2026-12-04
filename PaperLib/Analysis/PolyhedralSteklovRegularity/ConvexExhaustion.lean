/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SmoothConvexGeometry

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Calculus.Rademacher

/-!
# Smooth Convex Exhaustions and Simultaneous Radial Boundary Charts

This module constructs smooth strictly-inner convex exhaustions `Ω_k ↗ Ω` of a bounded open
convex domain `Ω ⊆ WithLp 2 (ℝ × E)` satisfying `B(0, r) ⊆ Ω ⊆ B(0, R)`, together with
simultaneous radial Lipschitz boundary charts around every frontier point `x₀ ∈ frontier Ω`:

1. `SmoothConvexExhaustion` and `exists_smoothConvexExhaustion`: mollifying the Minkowski gauge
   `p = gauge Ω` with radial bump kernels yields `C^∞` convex sublevel domains
   `Ω_k = {ψ_k < 0}` satisfying `IsSmoothConvexDomain Ω_k ψ_k (r / 2) R`, `closure Ω_k ⊆ Ω`,
   and `λ_k • Ω ⊆ Ω_k` with `λ_k → 1`.
2. `SimultaneousChart` and `SmoothConvexExhaustion.exists_simultaneousChart`: at every
   `x₀ ∈ frontier Ω`, a Householder rigid coordinate frame represents both `Ω` and all `Ω_k`
   (`k ≥ K₀`) inside a fixed cylinder as epigraphs of convex `L₀`-Lipschitz graphs
   `g ≤ g_k ≤ g + c_k` with `c_k → 0`, together with a.e. convergence of the boundary
   Jacobians via Rademacher's theorem and convex directional-slope squeezing.
-/

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology ContDiff Convolution Pointwise
open scoped InnerProductSpace

namespace TauCeti

section SmoothExhaustion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A smooth convex inner exhaustion of a bounded open convex domain `Ω` satisfying
`B(0, r) ⊆ Ω ⊆ B(0, R)`. -/
public structure SmoothConvexExhaustion (Ω : Opens (WithLp 2 (ℝ × E))) (r R : ℝ) where
  /-- The `k`-th smooth convex approximating open domain. -/
  domain : ℕ → Opens (WithLp 2 (ℝ × E))
  /-- The `k`-th smooth globally convex defining function. -/
  definingFun : ℕ → WithLp 2 (ℝ × E) → ℝ
  /-- The inner scaling factor `λ_k ∈ [1/2, 1)` with `λ_k • Ω ⊆ domain k`. -/
  scale : ℕ → ℝ
  /-- Each approximating domain is a smooth convex domain with uniform radii `r / 2` and `R`. -/
  isSmoothConvex : ∀ k, IsSmoothConvexDomain (domain k) (definingFun k) (r / 2) R
  /-- Each approximating domain is contained in `Ω`. -/
  subsetDomain : ∀ k, (domain k : Set (WithLp 2 (ℝ × E))) ⊆ (Ω : Set (WithLp 2 (ℝ × E)))
  /-- The closure of each approximating domain lies inside `Ω`. -/
  closureSubset : ∀ k,
    closure (domain k : Set (WithLp 2 (ℝ × E))) ⊆ (Ω : Set (WithLp 2 (ℝ × E)))
  /-- Uniform lower bound `1 / 2 ≤ scale k`. -/
  halfLeScale : ∀ k, (1 / 2 : ℝ) ≤ scale k
  /-- Strict upper bound `scale k < 1`. -/
  scaleLtOne : ∀ k, scale k < 1
  /-- The scaling factors converge to `1`. -/
  tendstoScale : Tendsto scale atTop (𝓝 1)
  /-- Scaled inner inclusion `scale k • Ω ⊆ domain k`. -/
  smulSubset : ∀ k,
    scale k • (Ω : Set (WithLp 2 (ℝ × E))) ⊆ (domain k : Set (WithLp 2 (ℝ × E)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Minkowski gauge of an open convex set containing `B(0, r)` is globally convex. -/
private theorem convexOn_gauge {Ω : Opens (WithLp 2 (ℝ × E))} {r : ℝ}
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E)))) (hr : 0 < r)
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E)))) :
    ConvexOn ℝ Set.univ (gauge (Ω : Set (WithLp 2 (ℝ × E)))) := by
  have habs : Absorbent ℝ (Ω : Set (WithLp 2 (ℝ × E))) :=
    absorbent_nhds_zero (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball)
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  calc gauge (Ω : Set (WithLp 2 (ℝ × E))) (a • x + b • y)
      ≤ gauge (Ω : Set (WithLp 2 (ℝ × E))) (a • x) +
          gauge (Ω : Set (WithLp 2 (ℝ × E))) (b • y) := gauge_add_le hconv habs _ _
    _ = a * gauge (Ω : Set (WithLp 2 (ℝ × E))) x +
          b * gauge (Ω : Set (WithLp 2 (ℝ × E))) y := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]
        simp only [smul_eq_mul]

/-- Convolution of a continuous convex function with a nonnegative normalized bump kernel is
globally convex. -/
private theorem convexOn_normed_convolution
    {p : WithLp 2 (ℝ × E) → ℝ} (hp_conv : ConvexOn ℝ Set.univ p) (hp_cont : Continuous p)
    (φ : ContDiffBump (0 : WithLp 2 (ℝ × E))) :
    ConvexOn ℝ Set.univ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hint : ∀ z : WithLp 2 (ℝ × E),
      Integrable (fun t ↦ φ.normed volume t * p (z - t)) volume := fun z ↦ by
    have hcont : Continuous (fun t ↦ φ.normed volume t * p (z - t)) :=
      φ.continuous_normed.mul (hp_cont.comp (continuous_const.sub continuous_id))
    exact hcont.integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right)
  have hconv_pt : ∀ t : WithLp 2 (ℝ × E),
      φ.normed volume t * p (a • x + b • y - t) ≤
        a * (φ.normed volume t * p (x - t)) + b * (φ.normed volume t * p (y - t)) := fun t ↦ by
    have hcomb : a • x + b • y - t = a • (x - t) + b • (y - t) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    rw [hcomb]
    have h1 := hp_conv.2 (Set.mem_univ (x - t)) (Set.mem_univ (y - t)) ha hb hab
    have h2 := mul_le_mul_of_nonneg_left h1 (φ.nonneg_normed (μ := volume) t)
    simp only [smul_eq_mul] at h2
    linarith [h2]
  simp only [MeasureTheory.convolution_lsmul, smul_eq_mul]
  calc ∫ t, φ.normed volume t * p (a • x + b • y - t)
      ≤ ∫ t, (a * (φ.normed volume t * p (x - t)) +
          b * (φ.normed volume t * p (y - t))) :=
        integral_mono (hint _) (((hint x).const_mul a).add ((hint y).const_mul b)) hconv_pt
    _ = a * (∫ t, φ.normed volume t * p (x - t)) +
          b * (∫ t, φ.normed volume t * p (y - t)) := by
        rw [integral_add ((hint x).const_mul a) ((hint y).const_mul b),
          integral_const_mul, integral_const_mul]

/-- **Existence of a smooth convex exhaustion** for any bounded open convex domain `Ω` satisfying
`B(0, r) ⊆ Ω ⊆ B(0, R)`. -/
public theorem exists_smoothConvexExhaustion
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ}
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (hr : 0 < r) (hR : r ≤ R)
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R) :
    Nonempty (SmoothConvexExhaustion Ω r R) := by
  let X := WithLp 2 (ℝ × E)
  let p : X → ℝ := gauge (Ω : Set X)
  have hΩ0 : (Ω : Set X) ∈ 𝓝 (0 : X) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball
  have hp_conv : ConvexOn ℝ Set.univ p := convexOn_gauge hconv hr hball
  have hp_cont : Continuous p := continuous_gauge hconv hΩ0
  let rNN : ℝ≥0 := ⟨r, hr.le⟩
  have hrNN : (0 : ℝ≥0) < rNN := hr
  have hp_lip : LipschitzWith rNN⁻¹ p := hconv.lipschitzWith_gauge hrNN hball
  have hmem_iff : ∀ x : X, x ∈ (Ω : Set X) ↔ p x < 1 := fun x ↦ by
    rw [← Ω.isOpen.interior_eq]
    exact (gauge_lt_one_iff_mem_interior hconv hΩ0).symm
  let δ : ℕ → ℝ := fun k ↦ 1 / (8 * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  have hδ_le : ∀ k, δ k ≤ 1 / 8 := fun k ↦ by
    dsimp only [δ]
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let φ : ℕ → ContDiffBump (0 : X) := fun k ↦
    ⟨r * δ k / 2, r * δ k, by have := hδ_pos k; positivity,
      half_lt_self (mul_pos hr (hδ_pos k))⟩
  let pk : ℕ → X → ℝ := fun k ↦ (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] p
  let ψk : ℕ → X → ℝ := fun k x ↦ pk k x - (1 - 2 * δ k)
  have hpk_dist : ∀ k x, |pk k x - p x| ≤ δ k := fun k x ↦ by
    rw [← Real.dist_eq]
    refine (φ k).dist_normed_convolution_le hp_cont.aestronglyMeasurable fun y hy ↦ ?_
    have h1 := hp_lip.dist_le_mul y x
    have h2 : dist y x < r * δ k := Metric.mem_ball.1 hy
    have hinv : ((rNN⁻¹ : ℝ≥0) : ℝ) = r⁻¹ := by rw [NNReal.coe_inv]; rfl
    rw [hinv] at h1
    calc dist (p y) (p x)
        ≤ r⁻¹ * dist y x := h1
      _ ≤ r⁻¹ * (r * δ k) := by gcongr
      _ = δ k := by field_simp [hr.ne']
  have hψ_cd : ∀ k, ContDiff ℝ ∞ (ψk k) := fun k ↦
    ((φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ k).contDiff_normed hp_cont.locallyIntegrable).sub contDiff_const
  have hψ_conv : ∀ k, ConvexOn ℝ Set.univ (ψk k) := fun k ↦ by
    refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have h1 := (convexOn_normed_convolution hp_conv hp_cont (φ k)).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    dsimp only [ψk, pk] at *
    have hconst : a * (1 - 2 * δ k) + b * (1 - 2 * δ k) = 1 - 2 * δ k := by
      rw [← add_mul, hab, one_mul]
    linarith
  let Ωk : ℕ → Opens X := fun k ↦
    ⟨{x : X | ψk k x < 0}, isOpen_lt (hψ_cd k).continuous continuous_const⟩
  let lamK : ℕ → ℝ := fun k ↦ 1 - 3 * δ k
  have hΩk_cl_sub : ∀ k, closure (Ωk k : Set X) ⊆ (Ω : Set X) := fun k x hx ↦ by
    have hψ_le : ψk k x ≤ 0 := by
      have hcl : closure (Ωk k : Set X) ⊆ {y : X | ψk k y ≤ 0} :=
        closure_minimal (fun y hy ↦ by change ψk k y ≤ 0; exact le_of_lt hy)
          (isClosed_le (hψ_cd k).continuous continuous_const)
      exact hcl hx
    have hd := (abs_le.1 (hpk_dist k x)).1
    have hp_lt : p x < 1 := by
      dsimp only [ψk] at hψ_le
      linarith [hδ_pos k]
    exact (hmem_iff x).2 hp_lt
  have hΩk_sub : ∀ k, (Ωk k : Set X) ⊆ (Ω : Set X) := fun k ↦
    subset_closure.trans (hΩk_cl_sub k)
  have hball_sub : ∀ k, Metric.ball (0 : X) (r / 2) ⊆ (Ωk k : Set X) := fun k x hx ↦ by
    have hnorm : ‖x‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hp_le : p x ≤ ‖x‖ / r := by
      have hm := mul_gauge_le_norm (s := (Ω : Set X)) hball (x := x)
      rw [le_div_iff₀ hr, mul_comm]
      exact hm
    have hd := (abs_le.1 (hpk_dist k x)).2
    have hpk_lt : pk k x < 1 - 2 * δ k := by
      have h1 : ‖x‖ / r < 1 / 2 := by rw [div_lt_iff₀ hr]; linarith
      linarith [hδ_le k]
    change ψk k x < 0
    dsimp only [ψk]
    linarith
  have hsmul_sub : ∀ k, lamK k • (Ω : Set X) ⊆ (Ωk k : Set X) := fun k y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hy
    have hlam_nn : 0 ≤ lamK k := by dsimp only [lamK]; linarith [hδ_le k]
    have hpx : p x < 1 := (hmem_iff x).1 hx
    have hp_smul : p (lamK k • x) < 1 - 3 * δ k := by
      dsimp only [p]
      rw [gauge_smul_of_nonneg hlam_nn]
      simp only [smul_eq_mul]
      have hlam_pos : 0 < lamK k := by dsimp only [lamK]; linarith [hδ_le k]
      nlinarith
    have hd := (abs_le.1 (hpk_dist k (lamK k • x))).2
    change ψk k (lamK k • x) < 0
    dsimp only [ψk]
    linarith
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 8 * ((k : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
    exact (tendsto_inv_atTop_zero.comp h1).congr fun k ↦ by simp [δ]
  refine ⟨⟨Ωk, ψk, lamK, fun k ↦ ?_, hΩk_sub, hΩk_cl_sub,
    fun k ↦ by dsimp only [lamK]; linarith [hδ_le k],
    fun k ↦ by dsimp only [lamK]; linarith [hδ_pos k], ?_, hsmul_sub⟩⟩
  · exact ⟨by positivity, by linarith, hψ_cd k, hψ_conv k, fun _ ↦ Iff.rfl,
      hball_sub k, (hΩk_sub k).trans hsub⟩
  · have h3 : Tendsto (fun k ↦ 3 * δ k) atTop (𝓝 (3 * 0)) := hδ_tendsto.const_mul 3
    simpa [lamK] using tendsto_const_nhds.sub h3

end SmoothExhaustion

section SimultaneousCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex function bounded on `ball 0 (2 * ρ)` is uniformly Lipschitz on `ball 0 ρ`. -/
private theorem convexOn_lipschitzOnWith_ball {g : E → ℝ} {ρ M : ℝ}
    (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hconv : ConvexOn ℝ (Metric.ball (0 : E) (2 * ρ)) g)
    (hbd : ∀ y ∈ Metric.ball (0 : E) (2 * ρ), |g y| ≤ M) :
    LipschitzOnWith ⟨2 * M / ρ, by positivity⟩ g (Metric.ball (0 : E) ρ) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hhalf : ∀ u v : E, u ∈ Metric.ball (0 : E) ρ → v ∈ Metric.ball (0 : E) ρ →
      g v - g u ≤ (2 * M / ρ) * ‖v - u‖ := fun u v hu hv ↦ by
    by_cases huv : v = u
    · subst huv; simp
    have hpos : 0 < ‖v - u‖ := norm_pos_iff.2 (sub_ne_zero.2 huv)
    let d : ℝ := ‖v - u‖
    let w : E := v + (ρ / d) • (v - u)
    have hw_mem : w ∈ Metric.ball (0 : E) (2 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right] at hv ⊢
      have hn : ‖(ρ / d) • (v - u)‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hpos)]
        field_simp [hpos.ne']
      calc ‖w‖ ≤ ‖v‖ + ‖(ρ / d) • (v - u)‖ := norm_add_le _ _
        _ < ρ + ρ := by rw [hn]; linarith
        _ = 2 * ρ := by ring
    let θ : ℝ := d / (d + ρ)
    have hθ_pos : 0 < θ := div_pos hpos (by linarith)
    have hθ_lt : θ < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have hv_comb : v = (1 - θ) • u + θ • w := by
      dsimp only [w, θ]
      have hdρ : d + ρ ≠ 0 := by linarith
      have hd0 : d ≠ 0 := hpos.ne'
      have h1 : 1 - d / (d + ρ) = ρ / (d + ρ) := by field_simp [hdρ]; ring
      have h2 : (d / (d + ρ)) * (ρ / d) = ρ / (d + ρ) := by field_simp [hdρ, hd0]
      have hsum : d / (d + ρ) + ρ / (d + ρ) = 1 := by field_simp [hdρ]
      rw [h1, smul_add, smul_smul, h2, smul_sub]
      calc v = (1 : ℝ) • v := (one_smul ℝ v).symm
        _ = (d / (d + ρ) + ρ / (d + ρ)) • v := by rw [hsum]
        _ = (d / (d + ρ)) • v + (ρ / (d + ρ)) • v := add_smul _ _ _
        _ = (ρ / (d + ρ)) • u + ((d / (d + ρ)) • v +
              ((ρ / (d + ρ)) • v - (ρ / (d + ρ)) • u)) := by abel
    have hu_mem : u ∈ Metric.ball (0 : E) (2 * ρ) :=
      Metric.ball_subset_ball (by linarith) hu
    have hconv2 := hconv.2
    have hconv_v := hconv2 hu_mem hw_mem (a := 1 - θ) (b := θ) (by linarith) hθ_pos.le (by ring)
    rw [← hv_comb] at hconv_v
    simp only [smul_eq_mul] at hconv_v
    have hgu := abs_le.1 (hbd u hu_mem)
    have hgw := abs_le.1 (hbd w hw_mem)
    have hgw_sub : g w - g u ≤ 2 * M := by linarith
    have hθ_le : θ ≤ d / ρ := by
      dsimp only [θ]
      exact div_le_div_of_nonneg_left hpos.le hρ (by linarith)
    calc g v - g u
        ≤ θ * (g w - g u) := by linarith
      _ ≤ θ * (2 * M) := mul_le_mul_of_nonneg_left hgw_sub hθ_pos.le
      _ ≤ (d / ρ) * (2 * M) := mul_le_mul_of_nonneg_right hθ_le (by linarith)
      _ = (2 * M / ρ) * ‖v - u‖ := by dsimp only [d]; ring
  rw [Real.dist_eq, dist_eq_norm]
  change |g y₁ - g y₂| ≤ (2 * M / ρ) * ‖y₁ - y₂‖
  have h1 := hhalf y₂ y₁ hy₂ hy₁
  have h2 := hhalf y₁ y₂ hy₁ hy₂
  rw [norm_sub_rev] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a 1D convex function on `Icc (-t) t`, the derivative at `0` is squeezed between the left
and right secant slopes. -/
private theorem slope_bounds_of_convexOn_Icc {h : ℝ → ℝ} {t d : ℝ} (ht : 0 < t)
    (hconv : ConvexOn ℝ (Icc (-t) t) h) (hd : HasDerivAt h d 0) :
    (h 0 - h (-t)) / t ≤ d ∧ d ≤ (h t - h 0) / t := by
  have hconv2 := hconv.2
  have hright : d ≤ (h t - h 0) / t := by
    have hlim := hd.tendsto_slope_zero_right
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s⁻¹ • (h (0 + s) - h 0) ≤ (h t - h 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      have hst : s / t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1.le ht.le, (div_le_one ht).2 hs.2.le⟩
      have hs_eq : (1 - s / t) * 0 + (s / t) * t = s := by field_simp [ht.ne']; ring
      have hc := hconv2 (⟨by linarith, ht.le⟩ : (0 : ℝ) ∈ Icc (-t) t)
        (⟨by linarith, le_rfl⟩ : t ∈ Icc (-t) t)
        (a := 1 - s / t) (b := s / t) (by linarith [hst.2]) hst.1 (by ring)
      simp only [smul_eq_mul, hs_eq] at hc
      rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ hs.1]
      have hring : s * ((h t - h 0) / t) = (s / t) * h t - (s / t) * h 0 := by
        field_simp [ht.ne']
      linarith
    exact le_of_tendsto hlim hev
  have hleft : (h 0 - h (-t)) / t ≤ d := by
    have hlim := hd.tendsto_slope_zero_left
    have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ),
        (h 0 - h (-t)) / t ≤ s⁻¹ • (h (0 + s) - h 0) := by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 ht)] with s hs
      have hst : (-s) / t ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hs.2]) ht.le, (div_le_one ht).2 (by linarith [hs.1])⟩
      have hs_eq : (1 - (-s) / t) * 0 + ((-s) / t) * (-t) = s := by
        field_simp [ht.ne']; ring
      have hc := hconv2 (⟨by linarith, ht.le⟩ : (0 : ℝ) ∈ Icc (-t) t)
        (⟨le_rfl, by linarith⟩ : -t ∈ Icc (-t) t)
        (a := 1 - (-s) / t) (b := (-s) / t) (by linarith [hst.2]) hst.1 (by ring)
      simp only [smul_eq_mul, hs_eq] at hc
      rw [zero_add, smul_eq_mul]
      have hneg : 0 < -s := by linarith [hs.2]
      have hstep : (-s) * ((h 0 - h (-t)) / t) ≤ h 0 - h s := by
        have hring : (-s) * ((h 0 - h (-t)) / t) =
            ((-s) / t) * h 0 - ((-s) / t) * h (-t) := by
          field_simp [ht.ne']; ring
        linarith
      have hdiv : (h 0 - h (-t)) / t ≤ (h 0 - h s) / (-s) :=
        (le_div_iff₀ hneg).2 (by linarith)
      have hinv : s⁻¹ * (h s - h 0) = (h 0 - h s) / (-s) := by
        field_simp [hs.2.ne]; ring
      linarith
    exact ge_of_tendsto hlim hev
  exact ⟨hleft, hright⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- **Rockafellar's convex gradient convergence**: if convex functions `gk` converge pointwise to
`g` on `ball 0 b`, and both `g` and all `gk` are differentiable at `y ∈ ball 0 b`, then
`fderiv ℝ (gk k) y → fderiv ℝ g y`. -/
private theorem tendsto_fderiv_of_convexOn {g : E → ℝ} {gk : ℕ → E → ℝ} {b : ℝ}
    {y : E} (hy : y ∈ Metric.ball (0 : E) b)
    (_hg_conv : ConvexOn ℝ (Metric.ball (0 : E) b) g)
    (hgk_conv : ∀ k, ConvexOn ℝ (Metric.ball (0 : E) b) (gk k))
    (hlim : ∀ z ∈ Metric.ball (0 : E) b, Tendsto (fun k ↦ gk k z) atTop (𝓝 (g z)))
    (hg_diff : DifferentiableAt ℝ g y)
    (hgk_diff : ∀ k, DifferentiableAt ℝ (gk k) y) :
    Tendsto (fun k ↦ fderiv ℝ (gk k) y) atTop (𝓝 (fderiv ℝ g y)) := by
  let bE := stdOrthonormalBasis ℝ E
  have hdir : ∀ v : E,
      Tendsto (fun k ↦ fderiv ℝ (gk k) y v) atTop (𝓝 (fderiv ℝ g y v)) := by
    intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hline_g : HasDerivAt (fun s : ℝ ↦ g (y + s • v)) (fderiv ℝ g y v) 0 := by
      have hp : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hfg : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • v) := by
        simpa using hg_diff.hasFDerivAt
      exact hfg.comp_hasDerivAt (0 : ℝ) hp
    have hev_ball : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        y + t • v ∈ Metric.ball (0 : E) b ∧ y - t • v ∈ Metric.ball (0 : E) b := by
      have hc1 : ContinuousAt (fun t : ℝ ↦ y + t • v) 0 := by fun_prop
      have hc2 : ContinuousAt (fun t : ℝ ↦ y - t • v) 0 := by fun_prop
      have hm1 : {t : ℝ | y + t • v ∈ Metric.ball (0 : E) b} ∈ 𝓝 (0 : ℝ) :=
        hc1.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hy))
      have hm2 : {t : ℝ | y - t • v ∈ Metric.ball (0 : E) b} ∈ 𝓝 (0 : ℝ) :=
        hc2.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa using hy))
      exact nhdsWithin_le_nhds (Filter.inter_mem hm1 hm2)
    have hev_r : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (g (y + t • v) - g y) / t < fderiv ℝ g y v + ε / 2 := by
      have h1 := hline_g.tendsto_slope_zero_right.eventually
        (gt_mem_nhds (show fderiv ℝ g y v < fderiv ℝ g y v + ε / 2 by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
      simp only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] at ht
      exact ht
    have hev_l : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        fderiv ℝ g y v - ε / 2 < (g y - g (y - t • v)) / t := by
      have hneg0 : Tendsto (fun t : ℝ ↦ -t) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (hneg0.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t ht; exact neg_lt_zero.2 ht)
      have h1 := (hline_g.tendsto_slope_zero_left.comp hneg).eventually
        (lt_mem_nhds (show fderiv ℝ g y v - ε / 2 < fderiv ℝ g y v by linarith))
      filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
      simp only [Function.comp_apply, zero_add, zero_smul, add_zero, neg_smul, ← sub_eq_add_neg,
        smul_eq_mul] at ht
      have hrew : (-t)⁻¹ * (g (y - t • v) - g y) = (g y - g (y - t • v)) / t := by
        field_simp [htpos.ne']; ring
      rwa [hrew] at ht
    have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
    obtain ⟨t, htpos, ⟨ht_plus, ht_minus⟩, htr, htl⟩ :=
      (hev_pos.and (hev_ball.and (hev_r.and hev_l))).exists
    have hconv_k : ∀ k, ConvexOn ℝ (Icc (-t) t) (fun s ↦ gk k (y + s • v)) := fun k ↦ by
      refine ⟨convex_Icc (-t) t,
        fun s₁ hs₁ s₂ hs₂ c₁ c₂ hc₁ hc₂ hc₁₂ ↦ ?_⟩
      have hmem_seg : ∀ s ∈ Icc (-t) t, y + s • v ∈ Metric.ball (0 : E) b := fun s hs ↦ by
        let α : ℝ := (s + t) / (2 * t)
        have hα0 : 0 ≤ α := div_nonneg (by linarith [hs.1]) (by positivity)
        have hα1 : α ≤ 1 := (div_le_one (by positivity)).2 (by linarith [hs.2])
        have hpt : y + s • v = (1 - α) • (y - t • v) + α • (y + t • v) := by
          have h1 : (1 - α) + α = 1 := by ring
          have h2 : α * t - (1 - α) * t = s := by
            dsimp only [α]; field_simp [htpos.ne']; ring
          calc y + s • v
              = ((1 - α) + α) • y + (α * t - (1 - α) * t) • v := by rw [h1, one_smul, h2]
            _ = (1 - α) • (y - t • v) + α • (y + t • v) := by module
        rw [hpt]
        exact (convex_ball (0 : E) b) ht_minus ht_plus (by linarith) hα0 (by ring)
      have hcomb : y + (c₁ • s₁ + c₂ • s₂) • v =
          c₁ • (y + s₁ • v) + c₂ • (y + s₂ • v) := by
        simp only [smul_eq_mul, add_smul, mul_smul, smul_add]
        have : y = c₁ • y + c₂ • y := by rw [← add_smul, hc₁₂, one_smul]
        conv_lhs => rw [this]
        abel
      dsimp only
      rw [hcomb]
      exact (hgk_conv k).2 (hmem_seg s₁ hs₁) (hmem_seg s₂ hs₂) hc₁ hc₂ hc₁₂
    have hderiv_k : ∀ k,
        HasDerivAt (fun s : ℝ ↦ gk k (y + s • v)) (fderiv ℝ (gk k) y v) 0 := fun k ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ y + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
      have hfg : HasFDerivAt (gk k) (fderiv ℝ (gk k) y) (y + (0 : ℝ) • v) := by
        simpa using (hgk_diff k).hasFDerivAt
      exact hfg.comp_hasDerivAt (0 : ℝ) hp
    have hsq_k : ∀ k, (gk k y - gk k (y - t • v)) / t ≤ fderiv ℝ (gk k) y v ∧
        fderiv ℝ (gk k) y v ≤ (gk k (y + t • v) - gk k y) / t := fun k ↦ by
      have h1 := slope_bounds_of_convexOn_Icc htpos (hconv_k k) (hderiv_k k)
      simpa [neg_smul, sub_eq_add_neg] using h1
    have hlim_r : Tendsto (fun k ↦ (gk k (y + t • v) - gk k y) / t) atTop
        (𝓝 ((g (y + t • v) - g y) / t)) :=
      ((hlim _ ht_plus).sub (hlim _ hy)).div_const t
    have hlim_l : Tendsto (fun k ↦ (gk k y - gk k (y - t • v)) / t) atTop
        (𝓝 ((g y - g (y - t • v)) / t)) :=
      ((hlim _ hy).sub (hlim _ ht_minus)).div_const t
    have hev_k := (hlim_r.eventually (gt_mem_nhds
        (show (g (y + t • v) - g y) / t < fderiv ℝ g y v + ε by linarith))).and
      (hlim_l.eventually (lt_mem_nhds
        (show fderiv ℝ g y v - ε < (g y - g (y - t • v)) / t by linarith)))
    rw [Filter.eventually_atTop] at hev_k
    obtain ⟨N, hN⟩ := hev_k
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨hrk, hlk⟩ := hN k hk
    obtain ⟨hlb, hub⟩ := hsq_k k
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdecomp : ∀ T : E →L[ℝ] ℝ,
      T = ∑ i, (T (bE i)) • innerSL ℝ (bE i) := fun T ↦ by
    ext w
    rw [sum_apply]
    have hw : w = ∑ i, ⟪bE i, w⟫_ℝ • bE i := (bE.sum_repr' w).symm
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, innerSL_apply_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hdecomp (fderiv ℝ g y)]
  have hsum : Tendsto (fun k ↦ ∑ i, (fderiv ℝ (gk k) y (bE i)) • innerSL ℝ (bE i)) atTop
      (𝓝 (∑ i, (fderiv ℝ g y (bE i)) • innerSL ℝ (bE i))) :=
    tendsto_finsetSum _ fun i _ ↦ (hdir (bE i)).smul_const (innerSL ℝ (bE i))
  exact hsum.congr fun k ↦ (hdecomp (fderiv ℝ (gk k) y)).symm

/-- A simultaneous radial Lipschitz boundary chart around `x₀ ∈ frontier Ω` representing both
`Ω` and all approximating domains `ex.domain k` (`k ≥ startIdx`) with uniform Lipschitz constant,
monotone converging graphs, and a.e. converging boundary Jacobians. -/
public structure SimultaneousChart (Ω : Opens (WithLp 2 (ℝ × E))) {r R : ℝ}
    (ex : SmoothConvexExhaustion Ω r R) (x₀ : WithLp 2 (ℝ × E)) where
  /-- Fixed rigid chart coordinate map sending `x₀` to `0`. -/
  iso : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)
  /-- Vertically recentered rigid coordinate map for the `k`-th approximating domain. -/
  shiftedIso : ℕ → WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)
  /-- Globally Lipschitz boundary graph of `Ω` in `iso` coordinates. -/
  graph : E → ℝ
  /-- Globally Lipschitz boundary graph of `ex.domain k` in `iso` coordinates. -/
  approxGraph : ℕ → E → ℝ
  /-- Vertically recentered boundary graph of `ex.domain k` in `shiftedIso k` coordinates. -/
  shiftedGraph : ℕ → E → ℝ
  /-- Uniform Lipschitz constant shared by `graph`, `approxGraph k`, and `shiftedGraph k`. -/
  lipConst : ℝ≥0
  /-- Cylinder half-height `a`. -/
  height : ℝ
  /-- Cylinder tangential radius `b`. -/
  radius : ℝ
  /-- Threshold index above which all approximating domains satisfy the chart properties. -/
  startIdx : ℕ
  /-- Uniform upper bound `c_k → 0` on `approxGraph k - graph` over `ball 0 radius`. -/
  gapBound : ℕ → ℝ
  /-- The chart is centered at `x₀`. -/
  isoCenter : iso x₀ = 0
  /-- Positivity of the uniform Lipschitz constant. -/
  lipPos : 0 < lipConst
  /-- Positivity of the cylinder half-height. -/
  heightPos : 0 < height
  /-- Positivity of the cylinder radius. -/
  radiusPos : 0 < radius
  /-- The uniform graph gap tends to `0`. -/
  tendstoGap : Tendsto gapBound atTop (𝓝 0)
  /-- Centered Lipschitz chart for `Ω`. -/
  chart : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith lipConst iso graph height radius
  /-- Uncentered Lipschitz chart for `ex.domain k` in the fixed coordinates `iso`. -/
  approxChart : ∀ k ≥ startIdx,
    (ex.domain k : Set (WithLp 2 (ℝ × E))).IsLipschitzChart
      iso (approxGraph k) lipConst height radius
  /-- Centered Lipschitz chart for `ex.domain k` in the vertically shifted coordinates. -/
  shiftedChart : ∀ k ≥ startIdx,
    (ex.domain k : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith
      lipConst (shiftedIso k) (shiftedGraph k) (3 * height / 4) radius
  /-- Uniform bound `|graph y| < height / 4` on `ball 0 radius`. -/
  absGraphLt : ∀ y ∈ Metric.ball (0 : E) radius, |graph y| < height / 4
  /-- Uniform bound `|approxGraph k y| < height / 4` on `ball 0 radius` for `k ≥ startIdx`. -/
  absApproxGraphLt : ∀ k ≥ startIdx, ∀ y ∈ Metric.ball (0 : E) radius,
    |approxGraph k y| < height / 4
  /-- Lower monotonicity `graph y ≤ approxGraph k y` on `ball 0 radius`. -/
  graphLeApprox : ∀ k ≥ startIdx, ∀ y ∈ Metric.ball (0 : E) radius,
    graph y ≤ approxGraph k y
  /-- Upper gap bound `approxGraph k y ≤ graph y + gapBound k` on `ball 0 radius`. -/
  approxLeGraphAdd : ∀ k ≥ startIdx, ∀ y ∈ Metric.ball (0 : E) radius,
    approxGraph k y ≤ graph y + gapBound k
  /-- First coordinate of `shiftedIso k`. -/
  shiftedIsoFst : ∀ k x, (shiftedIso k x).fst = (iso x).fst - approxGraph k 0
  /-- Tangential coordinate of `shiftedIso k` agrees with `iso`. -/
  shiftedIsoSnd : ∀ k x, (shiftedIso k x).snd = (iso x).snd
  /-- Inverse coordinate relation for `shiftedIso k`. -/
  shiftedIsoSymmEq : ∀ k z, (shiftedIso k).symm z =
    iso.symm (WithLp.toLp 2 (z.fst + approxGraph k 0, z.snd))
  /-- Shifted graph formula. -/
  shiftedGraphEq : ∀ k y, shiftedGraph k y = approxGraph k y - approxGraph k 0
  /-- Boundary parametrization agreement between `shiftedIso k` and `iso`. -/
  shiftedBoundaryEq : ∀ k y,
    (shiftedIso k).symm (normalGraphEmbedding (shiftedGraph k) y) =
      iso.symm (normalGraphEmbedding (approxGraph k) y)
  /-- Almost-everywhere convergence of the chart boundary Jacobians on `ball 0 radius`. -/
  aeTendstoJacobian : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) radius),
    Tendsto (fun k ↦ chartBoundaryJacobian (shiftedIso k) (shiftedGraph k) y)
      atTop (𝓝 (chartBoundaryJacobian iso graph y))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For any open convex set `U` with `B(0, ρ) ⊆ U ⊆ B(0, R)` and Householder frame `e`
satisfying `e 0 = (d, 0)` with `ρ < d ≤ R`, the vertical infimum
`y ↦ sInf {t | e.symm (t, y) ∈ U}` is convex, bounded in `[-R, R]`, and cuts out `U` inside
`normalCylinder (ρ / 2) (3 * ρ / 4)`. -/
private theorem radial_slice_graph_props
    {U : Opens (WithLp 2 (ℝ × E))} {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)}
    {ρ R d : ℝ} (hU_conv : Convex ℝ (U : Set (WithLp 2 (ℝ × E))))
    (hρ : 0 < ρ) (hρd : ρ < d) (hdR : d ≤ R)
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) ρ ⊆ (U : Set (WithLp 2 (ℝ × E))))
    (hsub : (U : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    (he0 : e 0 = WithLp.toLp 2 (d, (0 : E))) :
    let g : E → ℝ := fun y ↦ sInf {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (U : Set _)}
    ConvexOn ℝ (Metric.ball (0 : E) (3 * ρ / 4)) g ∧
    (∀ y ∈ Metric.ball (0 : E) (3 * ρ / 4), |g y| ≤ R) ∧
    (∀ z ∈ normalCylinder (ρ / 2) (3 * ρ / 4),
      e.symm z ∈ (U : Set (WithLp 2 (ℝ × E))) ↔ g z.snd < z.fst) := by
  intro g
  let X := WithLp 2 (ℝ × E)
  let U' : Set X := e '' (U : Set X)
  have hU'_open : IsOpen U' := e.toHomeomorph.isOpenMap _ U.isOpen
  have hU'_conv : Convex ℝ U' := hU_conv.affine_image e.toAffineMap
  have hball' : Metric.ball (WithLp.toLp 2 (d, (0 : E))) ρ ⊆ U' := by
    intro z hz
    have h0 : e.symm z ∈ Metric.ball (0 : X) ρ := by
      rw [Metric.mem_ball] at hz ⊢
      have hdist : dist (e.symm z) 0 = dist z (e 0) := by
        simpa [e.apply_symm_apply] using (e.isometry.dist_eq (e.symm z) 0).symm
      rwa [hdist, he0]
    exact ⟨e.symm z, hball h0, e.apply_symm_apply z⟩
  have hsub' : U' ⊆ Metric.ball (WithLp.toLp 2 (d, (0 : E))) R := by
    rintro z ⟨x, hx, rfl⟩
    rw [Metric.mem_ball, ← he0, e.isometry.dist_eq]
    exact Metric.mem_ball.1 (hsub hx)
  have hmem_U' : ∀ z : X, e.symm z ∈ (U : Set X) ↔ z ∈ U' := fun z ↦
    ⟨fun h ↦ ⟨e.symm z, h, e.apply_symm_apply z⟩, fun ⟨x, hx, hxz⟩ ↦ by
      have : x = e.symm z := by rw [← hxz, e.symm_apply_apply]
      rwa [← this]⟩
  have htop : ∀ y ∈ Metric.ball (0 : E) (3 * ρ / 4),
      WithLp.toLp 2 (d, y) ∈ U' := fun y hy ↦ by
    refine hball' ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have hdiff : WithLp.toLp 2 (d, y) - WithLp.toLp 2 (d, (0 : E)) =
        WithLp.toLp 2 ((0 : ℝ), y) := by
      apply WithLp.ofLp_injective; apply Prod.ext <;> simp
    rw [hdiff, WithLp.norm_toLp_snd]
    rw [sub_zero] at hy
    linarith
  have hlow : ∀ y : E, ∀ t : ℝ, WithLp.toLp 2 (t, y) ∈ U' → -R ≤ t := fun y t ht ↦ by
    have h1 := Metric.mem_ball.1 (hsub' ht)
    rw [dist_eq_norm] at h1
    have hfst : |t - d| ≤ ‖WithLp.toLp 2 (t, y) - WithLp.toLp 2 (d, (0 : E))‖ := by
      have hsq : ‖WithLp.toLp 2 (t, y) - WithLp.toLp 2 (d, (0 : E))‖ ^ 2 =
          |t - d| ^ 2 + ‖y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 (t, y) - WithLp.toLp 2 (d, (0 : E))),
        abs_nonneg (t - d), norm_nonneg y]
    have := (abs_le.1 (hfst.trans h1.le)).1
    linarith
  have hbdd : ∀ y : E, BddBelow {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (U : Set X)} :=
    fun y ↦ ⟨-R, fun t ht ↦ hlow y t ((hmem_U' _).1 ht)⟩
  have hne : ∀ y ∈ Metric.ball (0 : E) (3 * ρ / 4),
      {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (U : Set X)}.Nonempty :=
    fun y hy ↦ ⟨d, (hmem_U' _).2 (htop y hy)⟩
  have hg_conv : ConvexOn ℝ (Metric.ball (0 : E) (3 * ρ / 4)) g := by
    refine ⟨convex_ball 0 (3 * ρ / 4), fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    simp only [smul_eq_mul] at hlt
    set δ₀ : ℝ := g (a • y₁ + b • y₂) - (a * g y₁ + b * g y₂)
    have hδ₀ : 0 < δ₀ := by linarith
    obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := exists_lt_of_csInf_lt (hne y₁ hy₁)
      (show g y₁ < g y₁ + δ₀ / 2 by linarith)
    obtain ⟨t₂, ht₂_mem, ht₂_lt⟩ := exists_lt_of_csInf_lt (hne y₂ hy₂)
      (show g y₂ < g y₂ + δ₀ / 2 by linarith)
    have hcomb_mem : WithLp.toLp 2 (a * t₁ + b * t₂, a • y₁ + b • y₂) ∈ U' := by
      have hpt : WithLp.toLp 2 (a * t₁ + b * t₂, a • y₁ + b • y₂) =
          a • WithLp.toLp 2 (t₁, y₁) + b • WithLp.toLp 2 (t₂, y₂) := by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp
      rw [hpt]
      exact hU'_conv ((hmem_U' _).1 ht₁_mem) ((hmem_U' _).1 ht₂_mem) ha hb hab
    have hle : g (a • y₁ + b • y₂) ≤ a * t₁ + b * t₂ :=
      csInf_le (hbdd _) ((hmem_U' _).2 hcomb_mem)
    have hsum_lt : a * t₁ + b * t₂ < a * g y₁ + b * g y₂ + δ₀ / 2 := by
      have ha1 : a * t₁ ≤ a * (g y₁ + δ₀ / 2) := mul_le_mul_of_nonneg_left ht₁_lt.le ha
      have hb1 : b * t₂ ≤ b * (g y₂ + δ₀ / 2) := mul_le_mul_of_nonneg_left ht₂_lt.le hb
      have hsum_strict : a * t₁ + b * t₂ <
          a * (g y₁ + δ₀ / 2) + b * (g y₂ + δ₀ / 2) := by
        by_cases ha0 : a = 0
        · have hb1' : b = 1 := by linarith
          subst ha0; subst hb1'; linarith
        · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          linarith [mul_lt_mul_of_pos_left ht₁_lt hapos]
      have hring : a * (g y₁ + δ₀ / 2) + b * (g y₂ + δ₀ / 2) =
          a * g y₁ + b * g y₂ + (a + b) * (δ₀ / 2) := by ring
      rw [hring, hab, one_mul] at hsum_strict
      exact hsum_strict
    linarith
  have hg_bd : ∀ y ∈ Metric.ball (0 : E) (3 * ρ / 4), |g y| ≤ R := fun y hy ↦ by
    have hge : -R ≤ g y := le_csInf (hne y hy) fun t ht ↦ hlow y t ((hmem_U' _).1 ht)
    have hle : g y ≤ d := csInf_le (hbdd y) ((hmem_U' _).2 (htop y hy))
    exact abs_le.2 ⟨hge, hle.trans hdR⟩
  refine ⟨hg_conv, hg_bd, fun z hz ↦ ?_⟩
  have hzm := mem_normalCylinder.1 hz
  have hy : z.snd ∈ Metric.ball (0 : E) (3 * ρ / 4) := by
    rw [Metric.mem_ball, dist_zero_right]; exact hzm.2.2
  rw [hmem_U']
  constructor
  · intro hzU'
    have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := by
      apply WithLp.ofLp_injective; rfl
    have hcont : ContinuousAt (fun t : ℝ ↦ WithLp.toLp 2 (t, z.snd)) z.fst := by fun_prop
    have hnhds : {t : ℝ | WithLp.toLp 2 (t, z.snd) ∈ U'} ∈ 𝓝 z.fst :=
      hcont.preimage_mem_nhds (hU'_open.mem_nhds (by rwa [hz_eq]))
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.1 hnhds
    have ht0 : WithLp.toLp 2 (z.fst - ε / 2, z.snd) ∈ U' := by
      refine hε_sub ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hle : g z.snd ≤ z.fst - ε / 2 := csInf_le (hbdd z.snd) ((hmem_U' _).2 ht0)
    linarith
  · intro hlt
    obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := exists_lt_of_csInf_lt (hne z.snd hy) hlt
    have ht_lt_d : z.fst < d := by linarith [hzm.2.1]
    have ht0_lt_d : t₀ < d := lt_trans ht₀_lt ht_lt_d
    let α : ℝ := (z.fst - t₀) / (d - t₀)
    have hα0 : 0 ≤ α := div_nonneg (by linarith) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hz_eq : z =
        (1 - α) • WithLp.toLp 2 (t₀, z.snd) + α • WithLp.toLp 2 (d, z.snd) := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · change z.fst = (1 - α) * t₀ + α * d
        dsimp only [α]; field_simp [(sub_pos.2 ht0_lt_d).ne']; ring
      · change z.snd = (1 - α) • z.snd + α • z.snd
        rw [← add_smul, sub_add_cancel, one_smul]
    rw [hz_eq]
    exact hU'_conv ((hmem_U' _).1 ht₀_mem) (htop z.snd hy) (by linarith) hα0 (by ring)

/-- **Existence of a simultaneous radial Lipschitz chart** around any frontier point `x₀` of a
bounded open convex domain `Ω` and its smooth convex exhaustion `ex`. -/
public theorem SmoothConvexExhaustion.exists_simultaneousChart
    {Ω : Opens (WithLp 2 (ℝ × E))} {r R : ℝ}
    (hconv : Convex ℝ (Ω : Set (WithLp 2 (ℝ × E))))
    (hr : 0 < r) (hR : r ≤ R)
    (hball : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω : Set (WithLp 2 (ℝ × E))))
    (hsub : (Ω : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R)
    (ex : SmoothConvexExhaustion Ω r R)
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ frontier (Ω : Set (WithLp 2 (ℝ × E)))) :
    Nonempty (SimultaneousChart Ω ex x₀) := by
  let X := WithLp 2 (ℝ × E)
  have hΩ0 : (Ω : Set X) ∈ 𝓝 (0 : X) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball
  have hx₀_ge : r ≤ ‖x₀‖ := by
    by_contra hlt; push Not at hlt
    have hmem : x₀ ∈ (Ω : Set X) :=
      hball (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
    exact (Ω.isOpen.frontier_eq ▸ hx₀).2 hmem
  have hx₀_le : ‖x₀‖ ≤ R := by
    have hcl : closure (Ω : Set X) ⊆ Metric.closedBall (0 : X) R :=
      closure_minimal (hsub.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl (frontier_subset_closure hx₀)
  set d : ℝ := ‖x₀‖
  have hd_pos : 0 < d := lt_of_lt_of_le hr hx₀_ge
  let u₀ : X := d⁻¹ • x₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd_pos), inv_mul_cancel₀ hd_pos.ne']
  let e₁ : X := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have he₁ : ‖e₁‖ = 1 := by rw [WithLp.prod_norm_eq_of_L2]; simp [e₁]
  let Rlin : X ≃ₗᵢ[ℝ] X := Submodule.reflection (ℝ ∙ (e₁ - (-u₀)))ᗮ
  have hR_e₁ : Rlin e₁ = -u₀ := Submodule.reflection_sub (by rw [he₁, norm_neg, hu₀])
  have hR_symm : Rlin.symm = Rlin := Submodule.reflection_symm
  have hR_negu₀ : Rlin (-u₀) = e₁ := by
    rw [← hR_e₁, ← hR_symm]; exact Rlin.symm_apply_apply e₁
  let e : X ≃ᵃⁱ[ℝ] X :=
    (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans Rlin.toAffineIsometryEquiv
  have he_x₀ : e x₀ = 0 := by simp [e, vadd_eq_add]
  have he_eq : ∀ x : X, e x = Rlin (x - x₀) := fun x ↦ by simp [e, sub_eq_add_neg]
  have he_0 : e 0 = WithLp.toLp 2 (d, (0 : E)) := by
    rw [he_eq, zero_sub]
    have hx₀_eq : -x₀ = d • (-u₀) := by
      dsimp only [u₀]; rw [smul_neg, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    rw [hx₀_eq, map_smul, hR_negu₀]
    apply WithLp.ofLp_injective; apply Prod.ext
    · change d * 1 = d; ring
    · change d • (0 : E) = 0; simp
  have he_symm_eq : ∀ z : X, e.symm z = Rlin z + x₀ := fun z ↦ by
    have h1 : Rlin.toAffineIsometryEquiv.symm z = Rlin z := by
      change Rlin.symm z = Rlin z; rw [hR_symm]
    simp [e, h1, sub_eq_add_neg, add_comm]
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr
  have hρd : ρ < d := by dsimp only [ρ]; linarith
  have hΩ_ball_ρ : Metric.ball (0 : X) ρ ⊆ (Ω : Set X) :=
    (Metric.ball_subset_ball (by dsimp only [ρ]; linarith)).trans hball
  -- Raw vertical infimum graphs on `ball 0 (3 * ρ / 4)`.
  let g0 : E → ℝ := fun y ↦ sInf {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (Ω : Set X)}
  let gk0 : ℕ → E → ℝ := fun k y ↦
    sInf {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (ex.domain k : Set X)}
  obtain ⟨hg0_conv, hg0_bd, hg0_iff⟩ :=
    radial_slice_graph_props hconv hρ hρd hx₀_le hΩ_ball_ρ hsub he_0
  have hgk0_props : ∀ k,
      ConvexOn ℝ (Metric.ball (0 : E) (3 * ρ / 4)) (gk0 k) ∧
      (∀ y ∈ Metric.ball (0 : E) (3 * ρ / 4), |gk0 k y| ≤ R) ∧
      (∀ z ∈ normalCylinder (ρ / 2) (3 * ρ / 4),
        e.symm z ∈ (ex.domain k : Set X) ↔ gk0 k z.snd < z.fst) := fun k ↦
    radial_slice_graph_props (ex.isSmoothConvex k).convex hρ hρd hx₀_le
      (ex.isSmoothConvex k).ball_subset (ex.isSmoothConvex k).subset_ball he_0
  -- Exact value `g0 0 = 0` via the Minkowski gauge.
  have hg0_zero : g0 0 = 0 := by
    have hp_x₀ : gauge (Ω : Set X) x₀ = 1 :=
      (gauge_eq_one_iff_mem_frontier hconv hΩ0).2 hx₀
    have hray : ∀ t : ℝ,
        e.symm (WithLp.toLp 2 (t, (0 : E))) = (1 - t / d) • x₀ := fun t ↦ by
      rw [he_symm_eq]
      have hte : WithLp.toLp 2 (t, (0 : E)) = t • e₁ := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change t = t * 1; ring
        · change (0 : E) = t • (0 : E); simp
      rw [hte, map_smul, hR_e₁, smul_neg]
      dsimp only [u₀]
      rw [smul_smul, sub_smul, one_smul, ← div_eq_mul_inv]
      abel
    have hset : {t : ℝ | e.symm (WithLp.toLp 2 (t, (0 : E))) ∈ (Ω : Set X)} =
        {t : ℝ | 0 < t ∧ (1 - t / d) • x₀ ∈ (Ω : Set X)} := by
      ext t
      simp only [Set.mem_ofPred_eq, hray]
      refine ⟨fun hm ↦ ⟨?_, hm⟩, fun h ↦ h.2⟩
      by_contra hle; push Not at hle
      have h1_le : 1 ≤ 1 - t / d := by
        have : t / d ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hd_pos.le
        linarith
      have hlt1 : gauge (Ω : Set X) ((1 - t / d) • x₀) < 1 := by
        rw [← Ω.isOpen.interior_eq] at hm
        exact (gauge_lt_one_iff_mem_interior hconv hΩ0).2 hm
      rw [gauge_smul_of_nonneg (by linarith), hp_x₀, smul_eq_mul, mul_one] at hlt1
      linarith
    have hpos_mem : ∀ t ∈ Ioo (0 : ℝ) d,
        e.symm (WithLp.toLp 2 (t, (0 : E))) ∈ (Ω : Set X) := fun t ht ↦ by
      rw [hray, ← Ω.isOpen.interior_eq, ← gauge_lt_one_iff_mem_interior hconv hΩ0]
      have hnn : 0 ≤ 1 - t / d := by
        have : t / d < 1 := (div_lt_one hd_pos).2 ht.2
        linarith
      rw [gauge_smul_of_nonneg hnn, hp_x₀, smul_eq_mul, mul_one]
      have : 0 < t / d := div_pos ht.1 hd_pos
      linarith
    apply le_antisymm
    · apply le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t := min (ε / 2) (d / 2)
      have ht_mem : t ∈ Ioo (0 : ℝ) d :=
        ⟨lt_min (half_pos hε) (half_pos hd_pos),
          lt_of_le_of_lt (min_le_right _ _) (half_lt_self hd_pos)⟩
      have hle : g0 0 ≤ t :=
        csInf_le ⟨0, fun s hs ↦ by rw [hset] at hs; exact hs.1.le⟩ (hpos_mem t ht_mem)
      linarith [min_le_left (ε / 2) (d / 2)]
    · refine le_csInf
        ⟨d / 2, hpos_mem (d / 2) ⟨half_pos hd_pos, half_lt_self hd_pos⟩⟩ fun s hs ↦ ?_
      rw [hset] at hs; exact hs.1.le
  -- Uniform Lipschitz constant on `ball 0 (3 * ρ / 8)` and McShane extensions.
  let ρ₁ : ℝ := 3 * ρ / 8
  have hρ₁ : 0 < ρ₁ := by positivity
  have h2ρ₁ : 2 * ρ₁ = 3 * ρ / 4 := by dsimp only [ρ₁]; ring
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  let L₀ : ℝ≥0 := ⟨2 * R / ρ₁, by positivity⟩
  have hL₀_pos : (0 : ℝ≥0) < L₀ := by
    change (0 : ℝ) < 2 * R / ρ₁; positivity
  have hg0_lip : LipschitzOnWith L₀ g0 (Metric.ball (0 : E) ρ₁) :=
    convexOn_lipschitzOnWith_ball hρ₁ hR_pos.le (h2ρ₁ ▸ hg0_conv) (h2ρ₁ ▸ hg0_bd)
  have hgk0_lip : ∀ k, LipschitzOnWith L₀ (gk0 k) (Metric.ball (0 : E) ρ₁) := fun k ↦
    convexOn_lipschitzOnWith_ball hρ₁ hR_pos.le (h2ρ₁ ▸ (hgk0_props k).1)
      (h2ρ₁ ▸ (hgk0_props k).2.1)
  obtain ⟨g, hg_lip, hg_eqOn⟩ := hg0_lip.extend_real
  choose gk hgk_lip hgk_eqOn using fun k ↦ (hgk0_lip k).extend_real
  -- Choose radii `a, b` with `|g y| < a / 8` and `2 * b ≤ ρ₁`.
  let a : ℝ := ρ / 2
  have ha : 0 < a := half_pos hρ
  let b : ℝ := min (ρ₁ / 2) (a / (8 * ((L₀ : ℝ) + 1)))
  have hb : 0 < b := lt_min (half_pos hρ₁) (div_pos ha (by positivity))
  have hb_le_ρ₁ : b ≤ ρ₁ := (min_le_left _ _).trans (by linarith)
  have h2b_le_ρ₁ : 2 * b ≤ ρ₁ := by
    have h1 : b ≤ ρ₁ / 2 := min_le_left _ _
    linarith
  have hb_le_3ρ4 : b ≤ 3 * ρ / 4 := hb_le_ρ₁.trans (by dsimp only [ρ₁]; linarith)
  -- Gap bound `g0 y ≤ gk0 k y ≤ g0 y + ck k` on `ball 0 b`.
  let ck : ℕ → ℝ := fun k ↦ (1 - ex.scale k) * (2 * R + 2 * (L₀ : ℝ) * b)
  have hck_tendsto : Tendsto ck atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 - ex.scale k) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub ex.tendstoScale
    rw [sub_self] at h1
    simpa [ck] using h1.mul_const (2 * R + 2 * (L₀ : ℝ) * b)
  have hgap : ∀ k, ∀ y ∈ Metric.ball (0 : E) b,
      g0 y ≤ gk0 k y ∧ gk0 k y ≤ g0 y + ck k := fun k y hy ↦ by
    have hy_ρ₁ : y ∈ Metric.ball (0 : E) ρ₁ := Metric.ball_subset_ball hb_le_ρ₁ hy
    have hy_3ρ4 : y ∈ Metric.ball (0 : E) (3 * ρ / 4) := Metric.ball_subset_ball hb_le_3ρ4 hy
    have hlow : g0 y ≤ gk0 k y := by
      have hne_k :
          {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (ex.domain k : Set X)}.Nonempty := by
        refine ⟨d, ?_⟩
        have hd_mem : e.symm (WithLp.toLp 2 (d, y)) ∈ Metric.ball (0 : X) ρ := by
          rw [Metric.mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply, he_0, dist_eq_norm]
          have hdiff : WithLp.toLp 2 (d, y) - WithLp.toLp 2 (d, (0 : E)) =
              WithLp.toLp 2 ((0 : ℝ), y) := by
            apply WithLp.ofLp_injective; apply Prod.ext <;> simp
          rw [hdiff, WithLp.norm_toLp_snd]
          have hy' : ‖y‖ < 3 * ρ / 4 := by
            simpa [Metric.mem_ball, dist_zero_right] using hy_3ρ4
          linarith
        exact (ex.isSmoothConvex k).ball_subset hd_mem
      have hbdd_Ω : BddBelow {t : ℝ | e.symm (WithLp.toLp 2 (t, y)) ∈ (Ω : Set X)} :=
        ⟨-R, fun t ht ↦ by
          have h1 := Metric.mem_ball.1 (hsub ht)
          rw [← e.isometry.dist_eq, e.apply_symm_apply, he_0, dist_eq_norm] at h1
          have hsq : ‖WithLp.toLp 2 (t, y) - WithLp.toLp 2 (d, (0 : E))‖ ^ 2 =
              |t - d| ^ 2 + ‖y‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
          have hfst : |t - d| ≤ ‖WithLp.toLp 2 (t, y) - WithLp.toLp 2 (d, (0 : E))‖ := by
            nlinarith [norm_nonneg (WithLp.toLp 2 (t, y) - WithLp.toLp 2 (d, (0 : E))),
              abs_nonneg (t - d), norm_nonneg y]
          linarith [(abs_le.1 (hfst.trans h1.le)).1]⟩
      exact csInf_le_csInf hbdd_Ω hne_k fun t ht ↦ ex.subsetDomain k ht
    refine ⟨hlow, ?_⟩
    set lam : ℝ := ex.scale k
    have hlam_ge : (1 / 2 : ℝ) ≤ lam := ex.halfLeScale k
    have hlam_pos : 0 < lam := by linarith
    have hlam_lt : lam < 1 := ex.scaleLtOne k
    let y' : E := lam⁻¹ • y
    have hy'_ρ₁ : y' ∈ Metric.ball (0 : E) ρ₁ := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlam_pos)]
      have hinv_le : lam⁻¹ ≤ 2 := by rw [inv_le_comm₀ hlam_pos (by norm_num)]; linarith
      calc lam⁻¹ * ‖y‖ ≤ 2 * ‖y‖ := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg y)
        _ < 2 * b := by linarith
        _ ≤ ρ₁ := h2b_le_ρ₁
    have hy'_3ρ4 : y' ∈ Metric.ball (0 : E) (3 * ρ / 4) :=
      Metric.ball_subset_ball (by dsimp only [ρ₁]; linarith) hy'_ρ₁
    have hgk_le_scale : gk0 k y ≤ lam * g0 y' + (1 - lam) * d := by
      apply le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hne_y' : {t : ℝ | e.symm (WithLp.toLp 2 (t, y')) ∈ (Ω : Set X)}.Nonempty := by
        refine ⟨d, hΩ_ball_ρ ?_⟩
        rw [Metric.mem_ball, ← e.isometry.dist_eq, e.apply_symm_apply, he_0, dist_eq_norm]
        have hdiff : WithLp.toLp 2 (d, y') - WithLp.toLp 2 (d, (0 : E)) =
            WithLp.toLp 2 ((0 : ℝ), y') := by
          apply WithLp.ofLp_injective; apply Prod.ext <;> simp
        rw [hdiff, WithLp.norm_toLp_snd]
        have hy'' : ‖y'‖ < 3 * ρ / 4 := by
          simpa [Metric.mem_ball, dist_zero_right] using hy'_3ρ4
        linarith
      obtain ⟨t, ht_mem, ht_lt⟩ := exists_lt_of_csInf_lt hne_y'
        (show g0 y' < g0 y' + ε / lam by linarith [div_pos hε hlam_pos])
      have hscale_mem : lam • e.symm (WithLp.toLp 2 (t, y')) ∈ (ex.domain k : Set X) :=
        ex.smulSubset k ⟨_, ht_mem, rfl⟩
      have hcoord : e (lam • e.symm (WithLp.toLp 2 (t, y'))) =
          WithLp.toLp 2 (lam * t + (1 - lam) * d, y) := by
        have hlin : ∀ z : X, e (lam • z) = lam • e z + (1 - lam) • e 0 := fun z ↦ by
          rw [he_eq, he_eq, he_eq, zero_sub, ← map_smul, ← map_smul, ← map_add]
          congr 1; module
        rw [hlin, e.apply_symm_apply, he_0]
        apply WithLp.ofLp_injective; apply Prod.ext
        · change lam * t + (1 - lam) * d = lam * t + (1 - lam) * d; rfl
        · change lam • y' + (1 - lam) • (0 : E) = y
          dsimp only [y']
          rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
      have hmem_t :
          e.symm (WithLp.toLp 2 (lam * t + (1 - lam) * d, y)) ∈ (ex.domain k : Set X) := by
        rwa [← hcoord, e.symm_apply_apply]
      have hbdd_k : BddBelow {s : ℝ | e.symm (WithLp.toLp 2 (s, y)) ∈ (ex.domain k : Set X)} :=
        ⟨-R, fun s hs ↦ by
          have h1 := Metric.mem_ball.1 ((ex.isSmoothConvex k).subset_ball hs)
          rw [← e.isometry.dist_eq, e.apply_symm_apply, he_0, dist_eq_norm] at h1
          have hsq : ‖WithLp.toLp 2 (s, y) - WithLp.toLp 2 (d, (0 : E))‖ ^ 2 =
              |s - d| ^ 2 + ‖y‖ ^ 2 := by
            rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs]
          have hfst : |s - d| ≤ ‖WithLp.toLp 2 (s, y) - WithLp.toLp 2 (d, (0 : E))‖ := by
            nlinarith [norm_nonneg (WithLp.toLp 2 (s, y) - WithLp.toLp 2 (d, (0 : E))),
              abs_nonneg (s - d), norm_nonneg y]
          linarith [(abs_le.1 (hfst.trans h1.le)).1]⟩
      have hcs : gk0 k y ≤ lam * t + (1 - lam) * d := csInf_le hbdd_k hmem_t
      have hmul : lam * t < lam * g0 y' + ε := by
        have := mul_lt_mul_of_pos_left ht_lt hlam_pos
        rw [mul_add, mul_div_cancel₀ _ hlam_pos.ne'] at this
        exact this
      linarith
    have hdiff_g : g0 y' - g0 y ≤ 2 * (1 - lam) * (L₀ : ℝ) * b := by
      have hlip := hg0_lip.dist_le_mul y' hy'_ρ₁ y hy_ρ₁
      rw [Real.dist_eq, dist_eq_norm] at hlip
      have hny : ‖y' - y‖ ≤ 2 * (1 - lam) * b := by
        have hsub_y : y' - y = (lam⁻¹ - 1) • y := by dsimp only [y']; rw [sub_smul, one_smul]
        rw [hsub_y, norm_smul, Real.norm_eq_abs]
        have hpos_sub : 0 ≤ lam⁻¹ - 1 := by
          rw [sub_nonneg, one_le_inv₀ hlam_pos]; exact hlam_lt.le
        rw [abs_of_nonneg hpos_sub]
        have h1 : lam⁻¹ - 1 = (1 - lam) / lam := by field_simp [hlam_pos.ne']
        have h2 : (1 - lam) / lam ≤ 2 * (1 - lam) := by
          rw [div_le_iff₀ hlam_pos]; nlinarith
        have hyb : ‖y‖ ≤ b := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
        calc (lam⁻¹ - 1) * ‖y‖
            = ((1 - lam) / lam) * ‖y‖ := by rw [h1]
          _ ≤ (2 * (1 - lam)) * b := mul_le_mul h2 hyb (norm_nonneg y) (by linarith)
          _ = 2 * (1 - lam) * b := by ring
      have hle_abs := (abs_le.1 hlip).2
      have hmul_le := mul_le_mul_of_nonneg_left hny L₀.coe_nonneg
      linarith
    have hg0_y'_ge : -R ≤ g0 y' := (abs_le.1 (hg0_bd y' hy'_3ρ4)).1
    have hstep1 : lam * g0 y' + (1 - lam) * d - g0 y' = (1 - lam) * (d - g0 y') := by ring
    have hstep2 : (1 - lam) * (d - g0 y') ≤ (1 - lam) * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    dsimp only [ck]
    linarith
  have hg_abs_lt : ∀ y ∈ Metric.ball (0 : E) b, |g y| < a / 4 := fun y hy ↦ by
    have h0 : g 0 = 0 := by rw [← hg_eqOn (Metric.mem_ball_self hρ₁), hg0_zero]
    have hlip := hg_lip.dist_le_mul y 0
    rw [h0, Real.dist_eq, sub_zero, dist_zero_right] at hlip
    have hyb : ‖y‖ < b := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hb_div : b ≤ a / (8 * ((L₀ : ℝ) + 1)) := min_le_right _ _
    have hprod : (L₀ : ℝ) * b < a / 8 := by
      have hLp : (0 : ℝ) < (L₀ : ℝ) + 1 := by positivity
      calc (L₀ : ℝ) * b
          ≤ (L₀ : ℝ) * (a / (8 * ((L₀ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hb_div L₀.coe_nonneg
        _ = (a / 8) * ((L₀ : ℝ) / ((L₀ : ℝ) + 1)) := by field_simp [hLp.ne']
        _ < (a / 8) * 1 := by gcongr; rw [div_lt_one hLp]; linarith
        _ = a / 8 := mul_one _
    calc |g y| ≤ (L₀ : ℝ) * ‖y‖ := hlip
      _ ≤ (L₀ : ℝ) * b := mul_le_mul_of_nonneg_left hyb.le L₀.coe_nonneg
      _ < a / 8 := hprod
      _ < a / 4 := by linarith
  -- Choose `K₀` so `ck k < a / 8` for all `k ≥ K₀`.
  have hev_ck : ∀ᶠ k in atTop, ck k < a / 8 :=
    hck_tendsto.eventually (gt_mem_nhds (by positivity))
  rw [Filter.eventually_atTop] at hev_ck
  obtain ⟨K₀, hK₀⟩ := hev_ck
  -- Define shifted charts `ek k` and shifted graphs `φk k`.
  let ek : ℕ → X ≃ᵃⁱ[ℝ] X := fun k ↦
    e.trans (AffineIsometryEquiv.constVAdd ℝ X (-WithLp.toLp 2 (gk k 0, (0 : E))))
  let φk : ℕ → E → ℝ := fun k y ↦ gk k y - gk k 0
  have hchart_Ω : (Ω : Set X).IsLipschitzChartWith L₀ e g a b := by
    rw [Set.isLipschitzChartWith_iff]
    refine ⟨ha, hb, by rw [← hg_eqOn (Metric.mem_ball_self hρ₁), hg0_zero], hg_lip,
      fun z hz ↦ ?_⟩
    have hzm := mem_normalCylinder.1 hz
    have hy : z.snd ∈ Metric.ball (0 : E) b := by
      rw [Metric.mem_ball, dist_zero_right]; exact hzm.2.2
    rw [← hg_eqOn (Metric.ball_subset_ball hb_le_ρ₁ hy)]
    exact hg0_iff z (normalCylinder_mono le_rfl hb_le_3ρ4 hz)
  have hchart_approx : ∀ k ≥ K₀, (ex.domain k : Set X).IsLipschitzChart e (gk k) L₀ a b :=
    fun k _ ↦ Set.isLipschitzChart_of_forall_mem_iff ha hb (hgk_lip k) fun z hz ↦ by
      have hzm := mem_normalCylinder.1 hz
      have hy : z.snd ∈ Metric.ball (0 : E) b := by
        rw [Metric.mem_ball, dist_zero_right]; exact hzm.2.2
      rw [← hgk_eqOn k (Metric.ball_subset_ball hb_le_ρ₁ hy)]
      exact (hgk0_props k).2.2 z (normalCylinder_mono le_rfl hb_le_3ρ4 hz)
  have habs_gk : ∀ k ≥ K₀, ∀ y ∈ Metric.ball (0 : E) b,
      |gk k y| < a / 4 := fun k hk y hy ↦ by
    have hy_ρ₁ : y ∈ Metric.ball (0 : E) ρ₁ := Metric.ball_subset_ball hb_le_ρ₁ hy
    rw [← hgk_eqOn k hy_ρ₁]
    have h0 : g y = g0 y := (hg_eqOn hy_ρ₁).symm
    obtain ⟨hl, hu⟩ := hgap k y hy
    have hga : |g0 y| < a / 8 := by
      rw [← h0]
      have h0z : g 0 = 0 := by rw [← hg_eqOn (Metric.mem_ball_self hρ₁), hg0_zero]
      have hlip := hg_lip.dist_le_mul y 0
      rw [h0z, Real.dist_eq, sub_zero, dist_zero_right] at hlip
      have hyb : ‖y‖ < b := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hb_div : b ≤ a / (8 * ((L₀ : ℝ) + 1)) := min_le_right _ _
      have hLp : (0 : ℝ) < (L₀ : ℝ) + 1 := by positivity
      calc |g y| ≤ (L₀ : ℝ) * ‖y‖ := hlip
        _ ≤ (L₀ : ℝ) * b := mul_le_mul_of_nonneg_left hyb.le L₀.coe_nonneg
        _ ≤ (L₀ : ℝ) * (a / (8 * ((L₀ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hb_div L₀.coe_nonneg
        _ = (a / 8) * ((L₀ : ℝ) / ((L₀ : ℝ) + 1)) := by field_simp [hLp.ne']
        _ < (a / 8) * 1 := by gcongr; rw [div_lt_one hLp]; linarith
        _ = a / 8 := mul_one _
    have hck_lt := hK₀ k hk
    rw [abs_lt] at hga ⊢
    exact ⟨by linarith, by linarith⟩
  have hchart_shifted : ∀ k ≥ K₀,
      (ex.domain k : Set X).IsLipschitzChartWith L₀ (ek k) (φk k) (3 * a / 4) b :=
    fun k hk ↦ by
      have hp0 : |gk k 0| < a / 4 := habs_gk k hk 0 (Metric.mem_ball_self hb)
      let p₀ : X := WithLp.toLp 2 (gk k 0, (0 : E))
      have hp0_fst : p₀.fst = gk k 0 := rfl
      have hp0_snd : p₀.snd = 0 := rfl
      have ht := (hchart_approx k hk).trans_constVAdd p₀ (h' := 3 * a / 4) (r' := b)
        (by positivity) hb (by rw [hp0_fst]; linarith) (by rw [hp0_snd, norm_zero, zero_add])
      have hfun : (fun y : E ↦ gk k (y + p₀.snd) - p₀.fst) = φk k := by
        funext y; rw [hp0_snd, hp0_fst, add_zero]
      rw [hfun] at ht
      exact ht.isLipschitzChartWith (by simp [φk])
  have hek_fst : ∀ k x, (ek k x).fst = (e x).fst - gk k 0 := fun k x ↦ by
    change (-gk k 0) + (e x).fst = (e x).fst - gk k 0; ring
  have hek_snd : ∀ k x, (ek k x).snd = (e x).snd := fun k x ↦ by
    change -(0 : E) + (e x).snd = (e x).snd; simp
  have hek_symm : ∀ k z, (ek k).symm z =
      e.symm (WithLp.toLp 2 (z.fst + gk k 0, z.snd)) := fun k z ↦ by
    apply e.injective
    rw [e.apply_symm_apply]
    have h1 : e ((ek k).symm z) = z + WithLp.toLp 2 (gk k 0, (0 : E)) := by
      have hz := congrArg (fun w : X ↦ w + WithLp.toLp 2 (gk k 0, (0 : E)))
        ((ek k).apply_symm_apply z)
      have hlhs : ek k ((ek k).symm z) =
          -WithLp.toLp 2 (gk k 0, (0 : E)) + e ((ek k).symm z) := by
        simp [ek]
      rw [hlhs] at hz
      simpa [add_assoc, neg_add_cancel_comm_assoc] using hz
    rw [h1]
    apply WithLp.ofLp_injective; apply Prod.ext
    · change z.fst + gk k 0 = z.fst + gk k 0; rfl
    · change z.snd + 0 = z.snd; simp
  have hbdry_eq : ∀ k y, (ek k).symm (normalGraphEmbedding (φk k) y) =
      e.symm (normalGraphEmbedding (gk k) y) := fun k y ↦ by
    rw [hek_symm]
    congr 1
    apply WithLp.ofLp_injective; apply Prod.ext
    · simp [normalGraphEmbedding_fst, φk]
    · simp [normalGraphEmbedding_snd]
  -- Almost-everywhere convergence of chart boundary Jacobians on `ball 0 b`.
  have hae_jac : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) b),
      Tendsto (fun k ↦ chartBoundaryJacobian (ek k) (φk k) y)
        atTop (𝓝 (chartBoundaryJacobian e g y)) := by
    have hdiff_g : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) b), DifferentiableAt ℝ g y :=
      ae_restrict_of_ae (hg_lip.ae_differentiableAt (μ := volume))
    have hdiff_gk : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : E) b),
        ∀ k, DifferentiableAt ℝ (gk k) y :=
      ae_all_iff.2 fun k ↦ ae_restrict_of_ae ((hgk_lip k).ae_differentiableAt (μ := volume))
    have hg_conv_b : ConvexOn ℝ (Metric.ball (0 : E) b) g := by
      refine ⟨convex_ball 0 b, fun y₁ hy₁ y₂ hy₂ α β hα hβ hαβ ↦ ?_⟩
      have h1 := Metric.ball_subset_ball hb_le_ρ₁ hy₁
      have h2 := Metric.ball_subset_ball hb_le_ρ₁ hy₂
      have h12 := Metric.ball_subset_ball hb_le_ρ₁ ((convex_ball 0 b) hy₁ hy₂ hα hβ hαβ)
      rw [← hg_eqOn h1, ← hg_eqOn h2, ← hg_eqOn h12]
      exact hg0_conv.2 (Metric.ball_subset_ball hb_le_3ρ4 hy₁)
        (Metric.ball_subset_ball hb_le_3ρ4 hy₂) hα hβ hαβ
    have hgk_conv_b : ∀ k, ConvexOn ℝ (Metric.ball (0 : E) b) (gk k) := fun k ↦ by
      refine ⟨convex_ball 0 b, fun y₁ hy₁ y₂ hy₂ α β hα hβ hαβ ↦ ?_⟩
      have h1 := Metric.ball_subset_ball hb_le_ρ₁ hy₁
      have h2 := Metric.ball_subset_ball hb_le_ρ₁ hy₂
      have h12 := Metric.ball_subset_ball hb_le_ρ₁ ((convex_ball 0 b) hy₁ hy₂ hα hβ hαβ)
      rw [← hgk_eqOn k h1, ← hgk_eqOn k h2, ← hgk_eqOn k h12]
      exact (hgk0_props k).1.2 (Metric.ball_subset_ball hb_le_3ρ4 hy₁)
        (Metric.ball_subset_ball hb_le_3ρ4 hy₂) hα hβ hαβ
    have hlim_pt : ∀ z ∈ Metric.ball (0 : E) b, Tendsto (fun k ↦ gk k z) atTop (𝓝 (g z)) :=
      fun z hz ↦ by
        have hz_ρ₁ := Metric.ball_subset_ball hb_le_ρ₁ hz
        have hrew : (fun k ↦ gk k z) = fun k ↦ gk0 k z :=
          funext fun k ↦ (hgk_eqOn k hz_ρ₁).symm
        rw [hrew, ← hg_eqOn hz_ρ₁]
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using tendsto_const_nhds.add hck_tendsto)
          (fun k ↦ (hgap k z hz).1) (fun k ↦ (hgap k z hz).2)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet, hdiff_g, hdiff_gk]
      with y hy hdy hdyk
    have hfd_lim := tendsto_fderiv_of_convexOn hy hg_conv_b hgk_conv_b hlim_pt hdy hdyk
    have hjac_g : chartBoundaryJacobian e g y = √(1 + ‖fderiv ℝ g y‖ ^ 2) :=
      chartBoundaryJacobian_eq_sqrt_of_differentiableAt e hdy
    have hjac_k : ∀ k,
        chartBoundaryJacobian (ek k) (φk k) y = √(1 + ‖fderiv ℝ (gk k) y‖ ^ 2) :=
      fun k ↦ by
        have hdφ : DifferentiableAt ℝ (φk k) y := (hdyk k).sub (differentiableAt_const _)
        rw [chartBoundaryJacobian_eq_sqrt_of_differentiableAt (ek k) hdφ]
        have hfd_eq : fderiv ℝ (φk k) y = fderiv ℝ (gk k) y := by
          have hsub_fd : HasFDerivAt (φk k) (fderiv ℝ (gk k) y - 0) y :=
            (hdyk k).hasFDerivAt.sub (hasFDerivAt_const (gk k 0) y)
          rw [sub_zero] at hsub_fd
          exact hsub_fd.fderiv
        rw [hfd_eq]
    simp_rw [hjac_k, hjac_g]
    exact (((hfd_lim.norm.pow 2).const_add 1).sqrt)
  refine ⟨⟨e, ek, g, gk, φk, L₀, a, b, K₀, ck, he_x₀, hL₀_pos, ha, hb, hck_tendsto,
    hchart_Ω, hchart_approx, hchart_shifted, hg_abs_lt, habs_gk, ?_, ?_,
    hek_fst, hek_snd, hek_symm, fun _ _ ↦ rfl, hbdry_eq, hae_jac⟩⟩
  · intro k _ y hy
    rw [← hg_eqOn (Metric.ball_subset_ball hb_le_ρ₁ hy),
      ← hgk_eqOn k (Metric.ball_subset_ball hb_le_ρ₁ hy)]
    exact (hgap k y hy).1
  · intro k _ y hy
    rw [← hg_eqOn (Metric.ball_subset_ball hb_le_ρ₁ hy),
      ← hgk_eqOn k (Metric.ball_subset_ball hb_le_ρ₁ hy)]
    exact (hgap k y hy).2

end SimultaneousCharts

end TauCeti
