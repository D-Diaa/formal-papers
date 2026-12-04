/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ray Exit Radius Geometry and Spherical Strict Convexity for Eccentric Shells

This module establishes the geometric and spherical convexity foundations for eccentric-shell
Sobolev energy rigidity. All results are proved under standard Lean axioms.

1. **Ray exit radius geometry**: For nested balls `B(c₁, r₁) ⊆ B(c₂, r₂)`, the positive distance
   `rayExitRadius (c₂ - c₁) r₂ θ` from `c₁` to `∂B(c₂, r₂)` along unit direction `θ` satisfies
   exact ball-membership characterizations and has one-sided derivative `1 + ⟪w, θ⟫_ℝ` along a
   differentiable center curve `c` with `c'(r) = w`.
2. **Spherical symmetrized strict convexity**: For `1 < p < ∞` and `‖w‖ ≤ 1`,
   `∫_{S^{n-1}} (1 + ⟪w, θ⟫_ℝ)^{-(p-1)} dσ(θ) ≥ σ(S^{n-1})`, with strict inequality when `w ≠ 0`.

## Main definitions

* `PaperLib.SobolevSymmetrization.rayExitRadius`: positive ray distance from `c₁` to
  `∂B(c₁ + Δc, r₂)`.

## Main results

* `PaperLib.SobolevSymmetrization.rayExitRadius_ge`,
  `PaperLib.SobolevSymmetrization.mem_ball_iff_lt_rayExitRadius`,
  `PaperLib.SobolevSymmetrization.notMem_closedBall_of_rayExitRadius_lt`,
  `PaperLib.SobolevSymmetrization.mem_ball_add_of_lt_rayExitRadius_add`,
  `PaperLib.SobolevSymmetrization.tendsto_rayExitRadius_sub_div`: geometric and differential API
  for the ray exit radius of nested Euclidean balls.
* `PaperLib.SobolevSymmetrization.toSphere_le_lintegral_one_add_inner_rpow` and
  `PaperLib.SobolevSymmetrization.toSphere_lt_lintegral_one_add_inner_rpow`: spherical symmetrized
  strict convexity for `1 < p < ∞`.

## References

* J. E. Brothers and W. P. Ziemer, *Minimal rearrangements of Sobolev functions*, J. Reine Angew.
  Math. **384** (1988), 153–179.
-/

public section

noncomputable section

namespace PaperLib.SobolevSymmetrization

open Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

/-! ### 1. Ray Exit Radius Geometry -/

section RayExitRadius

/-- The positive distance along a unit ray `θ` from the center `c₁` of an inner ball to the
boundary of an outer ball of radius `r₂` centered at `c₂ = c₁ + Δc`. -/
def rayExitRadius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δc : E) (r₂ : ℝ) (θ : E) : ℝ :=
  ⟪Δc, θ⟫_ℝ + Real.sqrt (r₂ ^ 2 - ‖Δc‖ ^ 2 + ⟪Δc, θ⟫_ℝ ^ 2)

/-- Definitional unfolding lemma for `rayExitRadius`. -/
theorem rayExitRadius_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δc : E) (r₂ : ℝ) (θ : E) :
    rayExitRadius Δc r₂ θ = ⟪Δc, θ⟫_ℝ + Real.sqrt (r₂ ^ 2 - ‖Δc‖ ^ 2 + ⟪Δc, θ⟫_ℝ ^ 2) := by
  rw [rayExitRadius]

/-- For concentric balls (`Δc = 0`) and `0 ≤ r₂`, the ray exit radius equals `r₂`. -/
@[simp]
theorem rayExitRadius_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r₂ : ℝ} (hr₂ : 0 ≤ r₂) (θ : E) :
    rayExitRadius (0 : E) r₂ θ = r₂ := by
  simp [rayExitRadius, Real.sqrt_sq hr₂]

private lemma radicand_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Δc θ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hsep : ‖Δc‖ ≤ r₂ - r₁) :
    0 < r₂ ^ 2 - ‖Δc‖ ^ 2 + ⟪Δc, θ⟫_ℝ ^ 2 := by
  have hlt : ‖Δc‖ < r₂ := lt_of_le_of_lt hsep (by linarith)
  have hsq : ‖Δc‖ ^ 2 < r₂ ^ 2 := by nlinarith [norm_nonneg Δc]
  nlinarith [sq_nonneg ⟪Δc, θ⟫_ℝ]

/-- When `B(c₁, r₁) ⊆ B(c₁ + Δc, r₂)`, every unit ray exits `B(c₁ + Δc, r₂)` at distance at least
`r₁`. -/
theorem rayExitRadius_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Δc θ : E} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ‖Δc‖ ≤ r₂ - r₁) (hθ : ‖θ‖ = 1) :
    r₁ ≤ rayExitRadius Δc r₂ θ := by
  rw [rayExitRadius_def]
  have hcs : |⟪Δc, θ⟫_ℝ| ≤ ‖Δc‖ := by
    simpa [hθ] using abs_real_inner_le_norm Δc θ
  have hlow : -‖Δc‖ ≤ ⟪Δc, θ⟫_ℝ := (abs_le.mp hcs).1
  have hsq : (r₁ - ⟪Δc, θ⟫_ℝ) ^ 2 ≤ r₂ ^ 2 - ‖Δc‖ ^ 2 + ⟪Δc, θ⟫_ℝ ^ 2 := by
    have hsum : r₁ + ‖Δc‖ ≤ r₂ := by linarith
    have hdiff : 0 ≤ r₂ - (r₁ + ‖Δc‖) := by linarith
    have hpos : 0 ≤ r₂ + r₁ + ‖Δc‖ := by linarith [norm_nonneg Δc]
    nlinarith
  linarith [Real.le_sqrt_of_sq_le hsq]

private lemma norm_smul_sub_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Δc θ : E} (hθ : ‖θ‖ = 1) (s : ℝ) :
    ‖s • θ - Δc‖ ^ 2 = (s - ⟪Δc, θ⟫_ℝ) ^ 2 + ‖Δc‖ ^ 2 - ⟪Δc, θ⟫_ℝ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, hθ, Real.norm_eq_abs, mul_one, sq_abs,
    real_inner_smul_left, real_inner_comm θ Δc]
  ring

/-- Along a unit ray from `c₁`, the point `c₁ + s • θ` (`s > 0`) lies in `B(c₂, r₂)` if and only
if `s` is strictly smaller than `rayExitRadius (c₂ - c₁) r₂ θ`. -/
theorem mem_ball_iff_lt_rayExitRadius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ θ : E} {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁) (hθ : ‖θ‖ = 1) (hs : 0 < s) :
    c₁ + s • θ ∈ Metric.ball c₂ r₂ ↔ s < rayExitRadius (c₂ - c₁) r₂ θ := by
  set Δc := c₂ - c₁
  set t := ⟪Δc, θ⟫_ℝ
  set D := r₂ ^ 2 - ‖Δc‖ ^ 2 + t ^ 2
  have hD : 0 < D := radicand_pos hr₁ hr₁₂ hsep
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hnorm_eq : dist (c₁ + s • θ) c₂ = ‖s • θ - Δc‖ := by
    rw [dist_eq_norm]
    congr 1
    dsimp [Δc]
    abel
  rw [Metric.mem_ball, hnorm_eq, rayExitRadius_def]
  have hsq_iff : ‖s • θ - Δc‖ < r₂ ↔ ‖s • θ - Δc‖ ^ 2 < r₂ ^ 2 := by
    constructor
    · intro h; nlinarith [norm_nonneg (s • θ - Δc)]
    · intro h; nlinarith [norm_nonneg (s • θ - Δc)]
  rw [hsq_iff, norm_smul_sub_sq hθ s]
  have ht_lt : t < Real.sqrt D := by
    have hlt : ‖Δc‖ < r₂ := lt_of_le_of_lt hsep (by linarith)
    have ht2 : t ^ 2 < D := by dsimp [D]; nlinarith [norm_nonneg Δc]
    exact Real.lt_sqrt_of_sq_lt ht2
  constructor
  · intro h
    have h1 : (s - t) ^ 2 < D := by dsimp [D]; linarith
    have h2 : s - t < Real.sqrt D := Real.lt_sqrt_of_sq_lt h1
    linarith
  · intro h
    have hlo : -Real.sqrt D < s - t := by linarith
    have hhi : s - t < Real.sqrt D := by linarith
    have hsq : (s - t) ^ 2 < Real.sqrt D ^ 2 := by nlinarith
    rw [Real.sq_sqrt hD.le] at hsq
    dsimp [D] at hsq
    linarith

/-- Points on a unit ray from `c₁` beyond `rayExitRadius (c₂ - c₁) r₂ θ` lie outside
`B̄(c₂, r₂)`. -/
theorem notMem_closedBall_of_rayExitRadius_lt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ θ : E} {r₁ r₂ s : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁) (hθ : ‖θ‖ = 1)
    (hs : rayExitRadius (c₂ - c₁) r₂ θ < s) :
    c₁ + s • θ ∉ Metric.closedBall c₂ r₂ := by
  set Δc := c₂ - c₁
  set t := ⟪Δc, θ⟫_ℝ
  set D := r₂ ^ 2 - ‖Δc‖ ^ 2 + t ^ 2
  have hD : 0 < D := radicand_pos hr₁ hr₁₂ hsep
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  rw [Metric.mem_closedBall, not_le]
  have hnorm_eq : dist (c₁ + s • θ) c₂ = ‖s • θ - Δc‖ := by
    rw [dist_eq_norm]; congr 1; dsimp [Δc]; abel
  rw [hnorm_eq]
  rw [rayExitRadius_def] at hs
  have h1 : Real.sqrt D < s - t := by linarith
  have h2 : D < (s - t) ^ 2 := by
    have := Real.sq_sqrt hD.le
    nlinarith [Real.sqrt_nonneg D]
  have h3 : r₂ ^ 2 < ‖s • θ - Δc‖ ^ 2 := by
    rw [norm_smul_sub_sq hθ s]
    dsimp [D] at h2
    linarith
  nlinarith [norm_nonneg (s • θ - Δc)]

/-- Points on a unit ray from `c₁` within `rayExitRadius (c₂ - c₁) r₂ θ + δ` lie inside the
inflated ball `B(c₂, r₂ + δ)`. -/
theorem mem_ball_add_of_lt_rayExitRadius_add
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c₁ c₂ θ : E} {r₁ r₂ s δ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hsep : ‖c₂ - c₁‖ ≤ r₂ - r₁) (hθ : ‖θ‖ = 1) (hs : 0 < s) (hδ : 0 < δ)
    (hsub : s < rayExitRadius (c₂ - c₁) r₂ θ + δ) :
    c₁ + s • θ ∈ Metric.ball c₂ (r₂ + δ) := by
  set R := rayExitRadius (c₂ - c₁) r₂ θ
  by_cases hsR : s < R
  · have hmem := (mem_ball_iff_lt_rayExitRadius hr₁ hr₁₂ hsep hθ hs).mpr hsR
    exact Metric.ball_subset_ball (by linarith) hmem
  · push Not at hsR
    have hD : 0 < r₂ ^ 2 - ‖c₂ - c₁‖ ^ 2 + ⟪c₂ - c₁, θ⟫_ℝ ^ 2 := radicand_pos hr₁ hr₁₂ hsep
    have hRdist : dist (c₁ + R • θ) c₂ = r₂ := by
      have hnorm_eq : dist (c₁ + R • θ) c₂ = ‖R • θ - (c₂ - c₁)‖ := by
        rw [dist_eq_norm]; congr 1; abel
      rw [hnorm_eq]
      have hsq : ‖R • θ - (c₂ - c₁)‖ ^ 2 = r₂ ^ 2 := by
        rw [norm_smul_sub_sq hθ R]
        have hRsub : R - ⟪c₂ - c₁, θ⟫_ℝ =
            Real.sqrt (r₂ ^ 2 - ‖c₂ - c₁‖ ^ 2 + ⟪c₂ - c₁, θ⟫_ℝ ^ 2) := by
          dsimp [R]; rw [rayExitRadius_def]; ring
        rw [hRsub, Real.sq_sqrt hD.le]
        ring
      have hr₂ : 0 ≤ r₂ := (hr₁.trans hr₁₂).le
      nlinarith [norm_nonneg (R • θ - (c₂ - c₁))]
    have hstep : dist (c₁ + s • θ) (c₁ + R • θ) = s - R := by
      rw [dist_eq_norm]
      have : c₁ + s • θ - (c₁ + R • θ) = (s - R) • θ := by
        rw [sub_smul]; abel
      rw [this, norm_smul, hθ, mul_one, Real.norm_of_nonneg (sub_nonneg.mpr hsR)]
    rw [Metric.mem_ball]
    calc dist (c₁ + s • θ) c₂
        ≤ dist (c₁ + s • θ) (c₁ + R • θ) + dist (c₁ + R • θ) c₂ := dist_triangle _ _ _
      _ = (s - R) + r₂ := by rw [hstep, hRdist]
      _ < r₂ + δ := by linarith

/-- Along a curve `c` differentiable at `r > 0` with derivative `w`, the incremental ray exit
radius `(rayExitRadius (c (r + h) - c r) (r + h) θ - r) / h` converges to `1 + ⟪w, θ⟫_ℝ` as
`h → 0⁺`. -/
theorem tendsto_rayExitRadius_sub_div
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ → E} {w θ : E} {r : ℝ} (hr : 0 < r) (hc : HasDerivAt c w r) :
    Tendsto (fun h ↦ (rayExitRadius (c (r + h) - c r) (r + h) θ - r) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (1 + ⟪w, θ⟫_ℝ)) := by
  let Δ : ℝ → E := fun h ↦ c (r + h) - c r
  have hshift : HasDerivAt (fun h : ℝ ↦ r + h) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add r
  have hΔ : HasDerivAt Δ w (0 : ℝ) := by
    have hc0 : HasDerivAt c w (r + 0) := by rwa [add_zero]
    have hcomp : HasDerivAt (fun h : ℝ ↦ c (r + h)) w (0 : ℝ) := by
      change HasDerivAt (c ∘ fun h : ℝ ↦ r + h) w (0 : ℝ)
      simpa using hc0.scomp (0 : ℝ) hshift
    exact hcomp.sub_const (c r)
  have hΔ0 : Δ 0 = 0 := by simp [Δ]
  have hlin : HasDerivAt (fun h ↦ ⟪Δ h, θ⟫_ℝ) ⟪w, θ⟫_ℝ (0 : ℝ) := by
    simpa [hΔ0] using hΔ.inner ℝ (hasDerivAt_const (0 : ℝ) θ)
  have hnorm2 : HasDerivAt (fun h ↦ ‖Δ h‖ ^ 2) 0 (0 : ℝ) := by
    have hinner := hΔ.inner ℝ hΔ
    have hfun : (fun h ↦ ‖Δ h‖ ^ 2) = fun h ↦ ⟪Δ h, Δ h⟫_ℝ := by
      funext h; exact (real_inner_self_eq_norm_sq (Δ h)).symm
    rw [hfun]
    simpa [hΔ0] using hinner
  have hlin2 : HasDerivAt (fun h ↦ ⟪Δ h, θ⟫_ℝ ^ 2) 0 (0 : ℝ) := by
    simpa [hΔ0] using hlin.fun_pow 2
  have hrad2 : HasDerivAt (fun h : ℝ ↦ (r + h) ^ 2) (2 * r) (0 : ℝ) := by
    simpa using hshift.fun_pow 2
  have hD : HasDerivAt (fun h ↦ (r + h) ^ 2 - ‖Δ h‖ ^ 2 + ⟪Δ h, θ⟫_ℝ ^ 2) (2 * r) (0 : ℝ) := by
    simpa using (hrad2.fun_sub hnorm2).fun_add hlin2
  have hD0 : (r + 0) ^ 2 - ‖Δ 0‖ ^ 2 + ⟪Δ 0, θ⟫_ℝ ^ 2 = r ^ 2 := by simp [hΔ0]
  have hsqrt : HasDerivAt (fun h ↦ Real.sqrt ((r + h) ^ 2 - ‖Δ h‖ ^ 2 + ⟪Δ h, θ⟫_ℝ ^ 2))
      1 (0 : ℝ) := by
    have hne : (r + 0) ^ 2 - ‖Δ 0‖ ^ 2 + ⟪Δ 0, θ⟫_ℝ ^ 2 ≠ 0 := by
      rw [hD0]; exact pow_ne_zero 2 hr.ne'
    have hs := hD.sqrt hne
    rw [hD0, Real.sqrt_sq hr.le] at hs
    have hdiv : 2 * r / (2 * r) = 1 := div_self (by positivity)
    exact hs.congr_deriv hdiv
  have hf : HasDerivAt (fun h ↦ rayExitRadius (Δ h) (r + h) θ) (1 + ⟪w, θ⟫_ℝ) (0 : ℝ) := by
    have hsum := hlin.fun_add hsqrt
    have heq : (fun h ↦ rayExitRadius (Δ h) (r + h) θ) =
        fun h ↦ ⟪Δ h, θ⟫_ℝ + Real.sqrt ((r + h) ^ 2 - ‖Δ h‖ ^ 2 + ⟪Δ h, θ⟫_ℝ ^ 2) := by
      funext h; exact rayExitRadius_def (Δ h) (r + h) θ
    rw [heq]
    exact hsum.congr_deriv (add_comm _ _)
  have hf0 : rayExitRadius (Δ 0) r θ = r := by
    simp [hΔ0, rayExitRadius_zero hr.le]
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf
  have hsub : Ioi (0 : ℝ) ⊆ ({(0 : ℝ)}ᶜ : Set ℝ) := fun x (hx : 0 < x) ↦ hx.ne'
  have hslope' : Tendsto (fun h : ℝ ↦ h⁻¹ • (rayExitRadius (Δ h) (r + h) θ - r))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 + ⟪w, θ⟫_ℝ)) := by
    have h := hslope.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    refine h.congr fun x ↦ ?_
    simp [hf0]
  refine hslope'.congr (fun h ↦ ?_)
  simp [Δ, smul_eq_mul, div_eq_inv_mul]

end RayExitRadius

/-! ### 2. Spherical Symmetrized Strict Convexity -/

section SphericalConvexity

private def negSphere {n : ℕ} :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  fun θ ↦ ⟨-θ.1, by simp⟩

private lemma measurable_negSphere {n : ℕ} :
    Measurable (negSphere (n := n)) :=
  (continuous_neg.comp continuous_subtype_val).subtype_mk _ |>.measurable

private def negSphereEquiv (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 where
  toFun := negSphere
  invFun := negSphere
  left_inv θ := by ext; simp [negSphere]
  right_inv θ := by ext; simp [negSphere]
  measurable_toFun := measurable_negSphere
  measurable_invFun := measurable_negSphere

private lemma measurePreserving_negSphere {n : ℕ} :
    MeasurePreserving (negSphere (n := n))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let μ : Measure E := volume
  refine ⟨measurable_negSphere, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_negSphere hs,
    μ.toSphere_apply' (measurable_negSphere hs), μ.toSphere_apply' hs]
  congr 1
  have hpre : Ioo (0 : ℝ) 1 • (Subtype.val '' (negSphere ⁻¹' s)) =
      Neg.neg ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨θ, hθ, rfl⟩, rfl⟩
      refine ⟨r, hr, -θ.1, ⟨negSphere θ, hθ, rfl⟩, ?_⟩
      simp [smul_neg]
    · rintro ⟨r, hr, y, ⟨θ, hθ, rfl⟩, hxy⟩
      refine ⟨r, hr, -θ.1, ⟨negSphere θ, ?_, rfl⟩, ?_⟩
      · simpa [negSphere] using hθ
      · have h1 : -x = r • θ.1 := hxy.symm
        have h2 : x = -(r • θ.1) := by rw [← neg_neg x, h1]
        simpa [smul_neg] using h2.symm
  rw [hpre]
  exact ((LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving).measure_preimage_emb
    (MeasurableEquiv.neg E).measurableEmbedding _

private lemma symm_rpow_strictMonoOn {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (fun t : ℝ ↦ (1 + t) ^ (-q) + (1 - t) ^ (-q)) (Ico 0 1) := by
  let ψ : ℝ → ℝ := fun t ↦ (1 + t) ^ (-q) + (1 - t) ^ (-q)
  have hcont : ContinuousOn ψ (Ico 0 1) := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    refine ((continuousAt_id.const_add 1).rpow_const (Or.inl h1.ne')).add
      ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl h2.ne'))
        |>.continuousWithinAt
  have hderiv : ∀ t ∈ interior (Ico (0 : ℝ) 1), 0 < deriv ψ t := by
    intro t ht
    rw [interior_Ico] at ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (-q)) ((-q) * (1 + t) ^ (-q - 1)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have h := ha.rpow_const (p := -q) (Or.inl h1.ne')
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (-q)) (q * (1 - t) ^ (-q - 1)) t := by
      have hb : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h := hb.rpow_const (p := -q) (Or.inl h2.ne')
      exact h.congr_deriv (by ring)
    have hdψ : HasDerivAt ψ ((-q) * (1 + t) ^ (-q - 1) + q * (1 - t) ^ (-q - 1)) t :=
      hd1.fun_add hd2
    rw [hdψ.deriv]
    have hlt : 1 - t < 1 + t := by linarith [ht.1]
    have hexp : 0 < q + 1 := by linarith
    have hpow : (1 - t) ^ (q + 1) < (1 + t) ^ (q + 1) := Real.rpow_lt_rpow h2.le hlt hexp
    have hneg1 : (1 + t) ^ (-q - 1) = ((1 + t) ^ (q + 1))⁻¹ := by
      rw [show (-q - 1 : ℝ) = -(q + 1) by ring, Real.rpow_neg h1.le]
    have hneg2 : (1 - t) ^ (-q - 1) = ((1 - t) ^ (q + 1))⁻¹ := by
      rw [show (-q - 1 : ℝ) = -(q + 1) by ring, Real.rpow_neg h2.le]
    rw [hneg1, hneg2]
    have hinv : ((1 + t) ^ (q + 1))⁻¹ < ((1 - t) ^ (q + 1))⁻¹ :=
      inv_strictAnti₀ (Real.rpow_pos_of_pos h2 _) hpow
    nlinarith
  exact strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont hderiv

private lemma ennreal_inv_rpow_ofReal_eq {a q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    (ENNReal.ofReal a)⁻¹ ^ q = ENNReal.ofReal (a ^ (-q)) := by
  rw [← ENNReal.ofReal_inv_of_pos ha, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr ha.le) hq.le,
    Real.inv_rpow ha.le, Real.rpow_neg ha.le]

private lemma two_le_ennreal_symm_rpow {q t : ℝ} (hq : 0 < q) (ht : |t| ≤ 1) :
    (2 : ℝ≥0∞) ≤ (ENNReal.ofReal (1 + t))⁻¹ ^ q + (ENNReal.ofReal (1 - t))⁻¹ ^ q := by
  have ht' := abs_le.mp ht
  by_cases h1 : t = 1
  · subst h1
    simp [ENNReal.top_rpow_of_pos hq]
  · by_cases hm1 : t = -1
    · subst hm1
      simp [ENNReal.top_rpow_of_pos hq]
    · have hpos1 : 0 < 1 + t :=
        lt_of_le_of_ne (by linarith [ht'.1]) (by intro h; apply hm1; linarith)
      have hpos2 : 0 < 1 - t :=
        lt_of_le_of_ne (by linarith [ht'.2]) (by intro h; apply h1; linarith)
      rw [ennreal_inv_rpow_ofReal_eq hpos1 hq, ennreal_inv_rpow_ofReal_eq hpos2 hq,
        ← ENNReal.ofReal_add (Real.rpow_nonneg hpos1.le _) (Real.rpow_nonneg hpos2.le _),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      apply ENNReal.ofReal_le_ofReal
      have hmono := (symm_rpow_strictMonoOn hq).monotoneOn
      have h0mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
      have habsmem : |t| ∈ Ico (0 : ℝ) 1 := by
        refine ⟨abs_nonneg t, lt_of_le_of_ne ht ?_⟩
        intro habs
        rcases eq_or_eq_neg_of_abs_eq habs with rfl | rfl
        · exact h1 rfl
        · exact hm1 rfl
      have hge := hmono h0mem habsmem (abs_nonneg t)
      dsimp only at hge
      have hsymm : (1 + |t|) ^ (-q) + (1 - |t|) ^ (-q) = (1 + t) ^ (-q) + (1 - t) ^ (-q) := by
        rcases le_total 0 t with ht0 | ht0
        · rw [abs_of_nonneg ht0]
        · rw [abs_of_nonpos ht0, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
      rw [hsymm] at hge
      norm_num at hge
      exact hge

/-- For `1 < p < ∞` and `‖w‖ ≤ 1`, the spherical integral of `(1 + ⟪w, θ⟫_ℝ)^{-(p-1)}`
is at least the measure of the unit sphere. -/
theorem toSphere_le_lintegral_one_add_inner_rpow {n : ℕ}
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ ≤
      ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (ENNReal.ofReal (1 + ⟪w, θ.1⟫_ℝ))⁻¹ ^ (p.toReal - 1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure E).toSphere
  let q := p.toReal - 1
  have hq : 0 < q := by
    have : (1 : ℝ) < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hp_top hp1
    linarith
  let f : Metric.sphere (0 : E) 1 → ℝ≥0∞ :=
    fun θ ↦ (ENNReal.ofReal (1 + ⟪w, θ.1⟫_ℝ))⁻¹ ^ q
  have hf_meas : Measurable f := by
    have h1 : Continuous fun θ : Metric.sphere (0 : E) 1 ↦ 1 + ⟪w, θ.1⟫_ℝ :=
      continuous_const.add (continuous_const.inner continuous_subtype_val)
    exact ((ENNReal.continuous_rpow_const.comp continuous_inv).comp
      (ENNReal.continuous_ofReal.comp h1)).measurable
  have hneg_eq : ∫⁻ θ, f (negSphere θ) ∂μS = ∫⁻ θ, f θ ∂μS :=
    measurePreserving_negSphere.lintegral_comp_emb (negSphereEquiv n).measurableEmbedding f
  have h2 : 2 * μS Set.univ ≤ 2 * ∫⁻ θ, f θ ∂μS := by
    calc 2 * μS Set.univ
        = ∫⁻ _ : Metric.sphere (0 : E) 1, (2 : ℝ≥0∞) ∂μS := by simp
      _ ≤ ∫⁻ θ, (f θ + f (negSphere θ)) ∂μS := by
            refine lintegral_mono fun θ ↦ ?_
            have hcs : |⟪w, θ.1⟫_ℝ| ≤ 1 := by
              calc |⟪w, θ.1⟫_ℝ| ≤ ‖w‖ * ‖θ.1‖ := abs_real_inner_le_norm w θ.1
                _ = ‖w‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, mul_one]
                _ ≤ 1 := hw
            have hneg_inner : 1 + ⟪w, (negSphere θ).1⟫_ℝ = 1 - ⟪w, θ.1⟫_ℝ := by
              simp [negSphere, inner_neg_right, sub_eq_add_neg]
            simpa [f, hneg_inner] using two_le_ennreal_symm_rpow hq hcs
      _ = ∫⁻ θ, f θ ∂μS + ∫⁻ θ, f (negSphere θ) ∂μS :=
            lintegral_add_left hf_meas _
      _ = 2 * ∫⁻ θ, f θ ∂μS := by rw [hneg_eq, two_mul]
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact (ENNReal.mul_le_mul_iff_right h2ne0 h2netop).mp h2

/-- When `w ≠ 0` (`‖w‖ ≤ 1`) and `1 < p < ∞`, the spherical integral of
`(1 + ⟪w, θ⟫_ℝ)^{-(p-1)}` is strictly greater than the measure of the unit sphere. -/
theorem toSphere_lt_lintegral_one_add_inner_rpow {n : ℕ}
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ ≤ 1) (hw0 : w ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ <
      ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (ENNReal.ofReal (1 + ⟪w, θ.1⟫_ℝ))⁻¹ ^ (p.toReal - 1)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let E := EuclideanSpace ℝ (Fin n)
  let μS := (volume : Measure E).toSphere
  let q := p.toReal - 1
  have hq : 0 < q := by
    have : (1 : ℝ) < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hp_top hp1
    linarith
  let f : Metric.sphere (0 : E) 1 → ℝ≥0∞ :=
    fun θ ↦ (ENNReal.ofReal (1 + ⟪w, θ.1⟫_ℝ))⁻¹ ^ q
  have hf_meas : Measurable f := by
    have h1 : Continuous fun θ : Metric.sphere (0 : E) 1 ↦ 1 + ⟪w, θ.1⟫_ℝ :=
      continuous_const.add (continuous_const.inner continuous_subtype_val)
    exact ((ENNReal.continuous_rpow_const.comp continuous_inv).comp
      (ENNReal.continuous_ofReal.comp h1)).measurable
  have hneg_eq : ∫⁻ θ, f (negSphere θ) ∂μS = ∫⁻ θ, f θ ∂μS :=
    measurePreserving_negSphere.lintegral_comp_emb (negSphereEquiv n).measurableEmbedding f
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let δ := ‖w‖ / 2
  have hδ_pos : 0 < δ := half_pos hw_pos
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  let c : ℝ := (1 + δ) ^ (-q) + (1 - δ) ^ (-q)
  have hc_gt2 : 2 < c := by
    have hst := symm_rpow_strictMonoOn hq
    have h := hst ⟨le_rfl, zero_lt_one⟩ ⟨hδ_pos.le, hδ_lt1⟩ hδ_pos
    dsimp only at h
    norm_num at h
    exact h
  let U : Set (Metric.sphere (0 : E) 1) := {θ | δ < ⟪w, θ.1⟫_ℝ}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_const.inner continuous_subtype_val)
  have hU_nonempty : U.Nonempty := by
    refine ⟨⟨‖w‖⁻¹ • w, ?_⟩, ?_⟩
    · simp [norm_smul, hw_pos.ne']
    · change δ < ⟪w, ‖w‖⁻¹ • w⟫_ℝ
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
        mul_div_cancel_left₀ _ hw_pos.ne']
      dsimp [δ]; linarith
  have hU_pos : 0 < μS U := hU_open.measure_pos μS hU_nonempty
  have hU_lt_top : μS U < ⊤ := measure_lt_top μS U
  have hUc_lt_top : μS Uᶜ < ⊤ := measure_lt_top μS Uᶜ
  have hpt_all : ∀ θ, (2 : ℝ≥0∞) ≤ f θ + f (negSphere θ) := fun θ ↦ by
    have hcs : |⟪w, θ.1⟫_ℝ| ≤ 1 := by
      calc |⟪w, θ.1⟫_ℝ| ≤ ‖w‖ * ‖θ.1‖ := abs_real_inner_le_norm w θ.1
        _ = ‖w‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, mul_one]
        _ ≤ 1 := hw
    have hneg_inner : 1 + ⟪w, (negSphere θ).1⟫_ℝ = 1 - ⟪w, θ.1⟫_ℝ := by
      simp [negSphere, inner_neg_right, sub_eq_add_neg]
    simpa [f, hneg_inner] using two_le_ennreal_symm_rpow hq hcs
  have hpt_U : ∀ θ ∈ U, ENNReal.ofReal c ≤ f θ + f (negSphere θ) := fun θ hθ ↦ by
    set t := ⟪w, θ.1⟫_ℝ
    have ht_gt : δ < t := hθ
    have ht_le : t ≤ 1 := by
      have hcs : |t| ≤ 1 := by
        calc |t| ≤ ‖w‖ * ‖θ.1‖ := abs_real_inner_le_norm w θ.1
          _ = ‖w‖ := by rw [mem_sphere_zero_iff_norm.mp θ.2, mul_one]
          _ ≤ 1 := hw
      exact (abs_le.mp hcs).2
    have hneg_inner : 1 + ⟪w, (negSphere θ).1⟫_ℝ = 1 - t := by
      simp [negSphere, inner_neg_right, sub_eq_add_neg, t]
    change ENNReal.ofReal c ≤ (ENNReal.ofReal (1 + t))⁻¹ ^ q +
        (ENNReal.ofReal (1 + ⟪w, (negSphere θ).1⟫_ℝ))⁻¹ ^ q
    rw [hneg_inner]
    by_cases ht1 : t = 1
    · rw [ht1]
      simp [ENNReal.top_rpow_of_pos hq]
    · have ht_lt1 : t < 1 := lt_of_le_of_ne ht_le ht1
      have hpos1 : 0 < 1 + t := by linarith
      have hpos2 : 0 < 1 - t := by linarith
      rw [ennreal_inv_rpow_ofReal_eq hpos1 hq, ennreal_inv_rpow_ofReal_eq hpos2 hq,
        ← ENNReal.ofReal_add (Real.rpow_nonneg hpos1.le _) (Real.rpow_nonneg hpos2.le _)]
      apply ENNReal.ofReal_le_ofReal
      exact (symm_rpow_strictMonoOn hq ⟨hδ_pos.le, hδ_lt1⟩
        ⟨(hδ_pos.trans ht_gt).le, ht_lt1⟩ ht_gt).le
  have h2c : (2 : ℝ≥0∞) < ENNReal.ofReal c := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hc_gt2
  have hstrict : 2 * μS Set.univ < 2 * ∫⁻ θ, f θ ∂μS := by
    have hsplit : 2 * ∫⁻ θ, f θ ∂μS =
        (∫⁻ θ in U, (f θ + f (negSphere θ)) ∂μS) +
        (∫⁻ θ in Uᶜ, (f θ + f (negSphere θ)) ∂μS) := by
      calc 2 * ∫⁻ θ, f θ ∂μS
          = (∫⁻ θ, f θ ∂μS) + ∫⁻ θ, f (negSphere θ) ∂μS := by rw [two_mul, hneg_eq]
        _ = ∫⁻ θ, (f θ + f (negSphere θ)) ∂μS := (lintegral_add_left hf_meas _).symm
        _ = (∫⁻ θ in U, (f θ + f (negSphere θ)) ∂μS) +
            (∫⁻ θ in Uᶜ, (f θ + f (negSphere θ)) ∂μS) :=
              (lintegral_add_compl _ hU_open.measurableSet).symm
    have hU_ge : ENNReal.ofReal c * μS U ≤ ∫⁻ θ in U, (f θ + f (negSphere θ)) ∂μS := by
      calc ENNReal.ofReal c * μS U
          = ∫⁻ _ in U, ENNReal.ofReal c ∂μS := by simp
        _ ≤ ∫⁻ θ in U, (f θ + f (negSphere θ)) ∂μS :=
              setLIntegral_mono' hU_open.measurableSet hpt_U
    have hUc_ge : 2 * μS Uᶜ ≤ ∫⁻ θ in Uᶜ, (f θ + f (negSphere θ)) ∂μS := by
      calc 2 * μS Uᶜ
          = ∫⁻ _ in Uᶜ, (2 : ℝ≥0∞) ∂μS := by simp
        _ ≤ ∫⁻ θ in Uᶜ, (f θ + f (negSphere θ)) ∂μS :=
              setLIntegral_mono' hU_open.measurableSet.compl (fun θ _ ↦ hpt_all θ)
    have hmul_lt : 2 * μS U < ENNReal.ofReal c * μS U :=
      ENNReal.mul_lt_mul_left hU_pos.ne' hU_lt_top.ne h2c
    have hfin : 2 * μS Uᶜ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hUc_lt_top.ne
    have huniv : μS Set.univ = μS U + μS Uᶜ := by
      rw [← measure_union disjoint_compl_right hU_open.measurableSet.compl, union_compl_self]
    rw [huniv, mul_add, hsplit]
    exact lt_of_lt_of_le (ENNReal.add_lt_add_right hfin hmul_lt) (add_le_add hU_ge hUc_ge)
  exact lt_of_not_ge fun hle ↦ hstrict.not_ge (mul_le_mul_right hle 2)

end SphericalConvexity

end PaperLib.SobolevSymmetrization
