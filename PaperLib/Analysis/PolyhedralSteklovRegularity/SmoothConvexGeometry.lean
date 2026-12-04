/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.PolyhedralSteklovRegularity.ChartReflection

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff

/-!
# Smooth Convex Domain Geometry and Smooth Boundary Graph Charts

This module develops the geometric and local boundary-chart infrastructure for smooth bounded
convex domains `Ω₀ = {x | ψ x < 0}` satisfying `B(0, r) ⊆ Ω₀ ⊆ B(0, R)`:

1. `IsSmoothConvexDomain`: geometry of the defining function `ψ`, subgradient inequality, uniform
   radial non-degeneracy `r * ‖∇ψ x‖ ≤ ⟪∇ψ x, x⟫`, and characterization of `closure Ω₀` and
   `frontier Ω₀`.
2. `smoothOutwardNormal`: unit outward normal `ν = ‖∇ψ‖⁻¹ • ∇ψ`, convexity nonnegativity of the
   second fundamental form `⟪Dν(v), v⟫ ≥ 0` on tangential directions and mean curvature
   `tr(Dν) ≥ 0` via Parseval's identity, plus a global smooth compactly supported extension.
3. `exists_smoothGraphChart` and `IsSmoothConvexDomain.isLipschitzDomainWith`: Householder
   reflection and inverse-function-theorem smooth local boundary graphs with exact outward normal
   and boundary Jacobian identities.
-/

open MeasureTheory Set Filter TopologicalSpace ContinuousLinearMap
open scoped ENNReal NNReal Topology Gradient ContDiff
open scoped InnerProductSpace

namespace TauCeti

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth bounded convex domain `Ω₀ = {x | ψ x < 0}` in `WithLp 2 (ℝ × E)` with inner ball
radius `r` and outer ball radius `R` centered at the origin. -/
public structure IsSmoothConvexDomain (Ω₀ : Opens (WithLp 2 (ℝ × E)))
    (ψ : WithLp 2 (ℝ × E) → ℝ) (r R : ℝ) : Prop where
  /-- Inner radius is positive. -/
  hr : 0 < r
  /-- Outer radius dominates inner radius. -/
  hR : r ≤ R
  /-- The defining function is `C^∞`. -/
  contDiff : ContDiff ℝ ∞ ψ
  /-- The defining function is globally convex. -/
  convexOn : ConvexOn ℝ Set.univ ψ
  /-- `Ω₀` is the strict sublevel set `{ψ < 0}`. -/
  mem_iff : ∀ x, x ∈ Ω₀ ↔ ψ x < 0
  /-- `Ω₀` contains the open ball of radius `r` around `0`. -/
  ball_subset : Metric.ball (0 : WithLp 2 (ℝ × E)) r ⊆ (Ω₀ : Set (WithLp 2 (ℝ × E)))
  /-- `Ω₀` is contained in the open ball of radius `R` around `0`. -/
  subset_ball : (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.ball (0 : WithLp 2 (ℝ × E)) R

/-- The outward unit normal vector field `ν(x) = ‖∇ψ(x)‖⁻¹ • ∇ψ(x)` of a smooth defining function
`ψ`. -/
@[expose] public noncomputable def smoothOutwardNormal (ψ : WithLp 2 (ℝ × E) → ℝ)
    (x : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  ‖gradient ψ x‖⁻¹ • gradient ψ x

public section

variable {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}

@[simp]
theorem smoothOutwardNormal_apply (ψ : WithLp 2 (ℝ × E) → ℝ) (x : WithLp 2 (ℝ × E)) :
    smoothOutwardNormal ψ x = ‖gradient ψ x‖⁻¹ • gradient ψ x := rfl

theorem norm_smoothOutwardNormal {x : WithLp 2 (ℝ × E)} (h : gradient ψ x ≠ 0) :
    ‖smoothOutwardNormal ψ x‖ = 1 := by
  rw [smoothOutwardNormal, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.zero_mem (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    (0 : WithLp 2 (ℝ × E)) ∈ Ω₀ :=
  h.ball_subset (Metric.mem_ball_self h.hr)

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.psi_zero_lt (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    ψ 0 < 0 :=
  (h.mem_iff 0).1 h.zero_mem

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.R_pos (h : IsSmoothConvexDomain Ω₀ ψ r R) : 0 < R :=
  lt_of_lt_of_le h.hr h.hR

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.convex (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    Convex ℝ (Ω₀ : Set (WithLp 2 (ℝ × E))) := by
  have heq : (Ω₀ : Set (WithLp 2 (ℝ × E))) = {x ∈ Set.univ | ψ x < 0} := by
    ext x; simp [h.mem_iff]
  rw [heq]
  exact h.convexOn.convex_lt 0

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.isBounded (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    Bornology.IsBounded (Ω₀ : Set (WithLp 2 (ℝ × E))) :=
  Metric.isBounded_ball.subset h.subset_ball

theorem IsSmoothConvexDomain.isCompact_closure (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    IsCompact (closure (Ω₀ : Set (WithLp 2 (ℝ × E)))) :=
  h.isBounded.isCompact_closure

theorem IsSmoothConvexDomain.subgradient (h : IsSmoothConvexDomain Ω₀ ψ r R)
    (x y : WithLp 2 (ℝ × E)) :
    ψ x + ⟪gradient ψ x, y - x⟫_ℝ ≤ ψ y := by
  have hdiff : DifferentiableAt ℝ ψ x := h.contDiff.differentiable (by simp) x
  have hfg : fderiv ℝ ψ x (y - x) = ⟪gradient ψ x, y - x⟫_ℝ :=
    (inner_gradient_left (f := ψ) (x := x) (y := y - x)).symm
  let g : ℝ → ℝ := fun t ↦ ψ (x + t • (y - x))
  have hg_deriv : HasDerivAt g (⟪gradient ψ x, y - x⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have h2 : HasFDerivAt ψ (fderiv ℝ ψ x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hdiff.hasFDerivAt
    have h3 : HasDerivAt g (fderiv ℝ ψ x (y - x)) 0 := h2.comp_hasDerivAt 0 h1
    rwa [hfg] at h3
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0)
      (𝓝 ⟪gradient ψ x, y - x⟫_ℝ) := by
    have ht := hg_deriv.tendsto_slope_zero_right
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp [smul_eq_mul, div_eq_inv_mul]
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, (g t - g 0) / t ≤ ψ y - ψ x := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
    have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hconv := h.convexOn.2 (Set.mem_univ x) (Set.mem_univ y)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at hconv
    have hgt : g t ≤ (1 - t) * ψ x + t * ψ y := by simpa [g, hcomb] using hconv
    have hg0 : g 0 = ψ x := by simp [g]
    rw [div_le_iff₀ ht0, hg0]
    linarith
  have hlim : ⟪gradient ψ x, y - x⟫_ℝ ≤ ψ y - ψ x :=
    le_of_tendsto htend hle
  linarith

theorem IsSmoothConvexDomain.gradient_ne_zero_of_gt (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : ψ 0 < ψ x) : gradient ψ x ≠ 0 := by
  intro h0
  have hsub := h.subgradient x 0
  rw [h0, inner_zero_left, add_zero] at hsub
  linarith

theorem IsSmoothConvexDomain.mul_norm_gradient_le_inner (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : 0 ≤ ψ x) :
    r * ‖gradient ψ x‖ ≤ ⟪gradient ψ x, x⟫_ℝ := by
  have hne : gradient ψ x ≠ 0 := h.gradient_ne_zero_of_gt (lt_of_lt_of_le h.psi_zero_lt hx)
  have hgn : 0 < ‖gradient ψ x‖ := norm_pos_iff.2 hne
  refine le_of_forall_lt fun c hc ↦ ?_
  by_cases hc0 : c ≤ 0
  · have hsub := h.subgradient x 0
    have : 0 < ⟪gradient ψ x, x⟫_ℝ := by
      have h0 : ψ x - ⟪gradient ψ x, x⟫_ℝ ≤ ψ 0 := by
        simpa [inner_neg_right, sub_eq_add_neg] using hsub
      linarith [h.psi_zero_lt]
    linarith
  · push Not at hc0
    let r' : ℝ := (c / ‖gradient ψ x‖ + r) / 2
    have hr'_eq : r' = (c / ‖gradient ψ x‖ + r) / 2 := rfl
    have hr'_pos : 0 < r' := by
      have : 0 < c / ‖gradient ψ x‖ := div_pos hc0 hgn
      linarith [h.hr]
    have hr'_lt : r' < r := by
      have : c / ‖gradient ψ x‖ < r := (div_lt_iff₀ hgn).2 (by linarith)
      linarith
    have hc_lt : c < r' * ‖gradient ψ x‖ := by
      have : c / ‖gradient ψ x‖ < r' := by
        have : c / ‖gradient ψ x‖ < r := (div_lt_iff₀ hgn).2 (by linarith)
        linarith
      exact (div_lt_iff₀ hgn).1 this
    let y : WithLp 2 (ℝ × E) := (r' / ‖gradient ψ x‖) • gradient ψ x
    have hy_ball : y ∈ Metric.ball (0 : WithLp 2 (ℝ × E)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hr'_pos.le hgn.le), div_mul_cancel₀ _ hgn.ne']
      exact hr'_lt
    have hy_psi : ψ y < 0 := (h.mem_iff y).1 (h.ball_subset hy_ball)
    have hsub := h.subgradient x y
    have hinner_y : ⟪gradient ψ x, y⟫_ℝ = r' * ‖gradient ψ x‖ := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hgn.ne']
    rw [inner_sub_right, hinner_y] at hsub
    linarith

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.closure_eq (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    closure (Ω₀ : Set (WithLp 2 (ℝ × E))) = {x | ψ x ≤ 0} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (fun x hx ↦ ((h.mem_iff x).1 hx).le) ?_
    exact isClosed_le h.contDiff.continuous continuous_const
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hx0 : x = 0
    · exact ⟨0, h.zero_mem, by simpa [hx0] using hε⟩
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      let t : ℝ := min (1 / 2) (ε / (2 * ‖x‖))
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨(1 - t) • x, (h.mem_iff _).2 ?_, ?_⟩
      · have hconv := h.convexOn.2 (Set.mem_univ x) (Set.mem_univ (0 : WithLp 2 (ℝ × E)))
          (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
        simp only [smul_zero, add_zero, smul_eq_mul] at hconv
        have h1 : (1 - t) * ψ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hx
        have h2 : t * ψ 0 < 0 := mul_neg_of_pos_of_neg ht0 h.psi_zero_lt
        linarith
      · rw [dist_eq_norm, show x - (1 - t) • x = t • x by module, norm_smul,
          Real.norm_eq_abs, abs_of_pos ht0]
        calc t * ‖x‖ ≤ (ε / (2 * ‖x‖)) * ‖x‖ := by
              gcongr; exact min_le_right _ _
          _ = ε / 2 := by field_simp [hxn.ne']
          _ < ε := by linarith

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.frontier_eq (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) = {x | ψ x = 0} := by
  rw [frontier, Ω₀.isOpen.interior_eq, h.closure_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred, SetLike.mem_coe, h.mem_iff, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun hx ↦ ⟨hx.le, hx.ge⟩⟩

theorem IsSmoothConvexDomain.gradient_ne_zero (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))) :
    gradient ψ x ≠ 0 := by
  rw [h.frontier_eq] at hx
  exact h.gradient_ne_zero_of_gt (by rw [hx]; exact h.psi_zero_lt)

theorem IsSmoothConvexDomain.inner_self_smoothOutwardNormal_ge (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))) :
    r ≤ ⟪x, smoothOutwardNormal ψ x⟫_ℝ := by
  have hx0 : ψ x = 0 := by rwa [h.frontier_eq] at hx
  have hne : gradient ψ x ≠ 0 := h.gradient_ne_zero hx
  have hgn : 0 < ‖gradient ψ x‖ := norm_pos_iff.2 hne
  have hle := h.mul_norm_gradient_le_inner hx0.ge
  rw [smoothOutwardNormal, real_inner_smul_right, real_inner_comm]
  exact (le_inv_mul_iff₀ hgn).2 (by linarith)

omit [FiniteDimensional ℝ E] in
theorem IsSmoothConvexDomain.norm_le_of_mem_closure (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : x ∈ closure (Ω₀ : Set (WithLp 2 (ℝ × E)))) :
    ‖x‖ ≤ R := by
  have hsub : closure (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ Metric.closedBall 0 R :=
    closure_minimal (h.subset_ball.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hx

theorem IsSmoothConvexDomain.contDiff_gradient (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    ContDiff ℝ ∞ (gradient ψ) := by
  have heq : gradient ψ = fun x ↦ (InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm
      (fderiv ℝ ψ x) := by
    funext x; rfl
  rw [heq]
  exact ((InnerProductSpace.toDual ℝ (WithLp 2 (ℝ × E))).symm.toContinuousLinearMap.contDiff).comp
    (h.contDiff.fderiv_right (m := ∞) (by simp))

theorem IsSmoothConvexDomain.contDiffAt_smoothOutwardNormal (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : gradient ψ x ≠ 0) :
    ContDiffAt ℝ ∞ (smoothOutwardNormal ψ) x := by
  have hG : ContDiffAt ℝ ∞ (gradient ψ) x := h.contDiff_gradient.contDiffAt
  have hnorm : ContDiffAt ℝ ∞ (fun y ↦ ‖gradient ψ y‖) x := hG.norm ℝ hx
  exact (hnorm.inv (norm_ne_zero_iff.2 hx)).smul hG

theorem IsSmoothConvexDomain.inner_fderiv_gradient_nonneg (h : IsSmoothConvexDomain Ω₀ ψ r R)
    (x v : WithLp 2 (ℝ × E)) :
    0 ≤ ⟪fderiv ℝ (gradient ψ) x v, v⟫_ℝ := by
  have hG_diff : DifferentiableAt ℝ (gradient ψ) x :=
    h.contDiff_gradient.differentiable (by simp) x
  let g : ℝ → ℝ := fun t ↦ ⟪gradient ψ (x + t • v), v⟫_ℝ
  have hg_deriv : HasDerivAt g (⟪fderiv ℝ (gradient ψ) x v, v⟫_ℝ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt (gradient ψ) (fderiv ℝ (gradient ψ) x) (x + (0 : ℝ) • v) := by
      simpa using hG_diff.hasFDerivAt
    have h3 : HasDerivAt (gradient ψ ∘ fun t : ℝ ↦ x + t • v) (fderiv ℝ (gradient ψ) x v) 0 :=
      h2.comp_hasDerivAt 0 h1
    have h4 : HasDerivAt ((fun w ↦ ⟪v, w⟫_ℝ) ∘ (gradient ψ ∘ fun t : ℝ ↦ x + t • v))
        ⟪v, fderiv ℝ (gradient ψ) x v⟫_ℝ 0 :=
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 h3
    simpa only [g, Function.comp_def, real_inner_comm v] using h4
  have htend : Tendsto (fun t : ℝ ↦ (g t - g 0) / t) (𝓝[>] 0)
      (𝓝 ⟪fderiv ℝ (gradient ψ) x v, v⟫_ℝ) := by
    have ht := hg_deriv.tendsto_slope_zero_right
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp [smul_eq_mul, div_eq_inv_mul]
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht0 : 0 < t)
  have h1 := h.subgradient x (x + t • v)
  have h2 := h.subgradient (x + t • v) x
  have hd1 : x + t • v - x = t • v := by abel
  have hd2 : x - (x + t • v) = -(t • v) := by abel
  rw [hd1, real_inner_smul_right] at h1
  rw [hd2, inner_neg_right, real_inner_smul_right] at h2
  have hsum : 0 ≤ t * (⟪gradient ψ (x + t • v), v⟫_ℝ - ⟪gradient ψ x, v⟫_ℝ) := by linarith
  have hdiff_nn : 0 ≤ ⟪gradient ψ (x + t • v), v⟫_ℝ - ⟪gradient ψ x, v⟫_ℝ :=
    nonneg_of_mul_nonneg_right hsum ht0
  exact div_nonneg (by simpa [g] using hdiff_nn) ht0.le

theorem IsSmoothConvexDomain.fderiv_smoothOutwardNormal_apply (h : IsSmoothConvexDomain Ω₀ ψ r R)
    {x : WithLp 2 (ℝ × E)} (hx : gradient ψ x ≠ 0) (v : WithLp 2 (ℝ × E)) :
    fderiv ℝ (smoothOutwardNormal ψ) x v =
      ‖gradient ψ x‖⁻¹ •
        (fderiv ℝ (gradient ψ) x v -
          ⟪fderiv ℝ (gradient ψ) x v, smoothOutwardNormal ψ x⟫_ℝ • smoothOutwardNormal ψ x) := by
  let G := gradient ψ
  let H := fderiv ℝ G x
  have hG : HasFDerivAt G H x := (h.contDiff_gradient.differentiable (by simp) x).hasFDerivAt
  have hgn : 0 < ‖G x‖ := norm_pos_iff.2 hx
  have hsq : HasFDerivAt (fun y ↦ ‖G y‖ ^ 2) (2 • (innerSL ℝ (G x)).comp H) x := hG.norm_sq
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * √(‖G x‖ ^ 2))) (‖G x‖ ^ 2) :=
    Real.hasDerivAt_sqrt (sq_pos_of_pos hgn).ne'
  have hnorm_eq : (fun y ↦ √(‖G y‖ ^ 2)) = (fun y ↦ ‖G y‖) := by
    funext y; exact Real.sqrt_sq (norm_nonneg _)
  have hnorm : HasFDerivAt (fun y ↦ ‖G y‖) (‖G x‖⁻¹ • (innerSL ℝ (G x)).comp H) x := by
    have hc : HasFDerivAt (fun y ↦ √(‖G y‖ ^ 2))
        ((1 / (2 * √(‖G x‖ ^ 2))) • (2 • (innerSL ℝ (G x)).comp H)) x :=
      hsqrt.comp_hasFDerivAt x hsq
    rw [hnorm_eq, Real.sqrt_sq hgn.le] at hc
    have hL_eq : (‖G x‖⁻¹ • (innerSL ℝ (G x)).comp H) =
        (1 / (2 * ‖G x‖)) • (2 • (innerSL ℝ (G x)).comp H) := by
      ext w
      simp only [smul_apply, comp_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_ofNat]
      field_simp [hgn.ne']
    rwa [← hL_eq] at hc
  have hinv : HasFDerivAt (fun y ↦ ‖G y‖⁻¹)
      ((-(‖G x‖ ^ 2)⁻¹) • (‖G x‖⁻¹ • (innerSL ℝ (G x)).comp H)) x :=
    (hasDerivAt_inv hgn.ne').comp_hasFDerivAt x hnorm
  have hν_raw := hinv.smul hG
  have hfun : ((fun y ↦ ‖G y‖⁻¹) • G) = smoothOutwardNormal ψ := funext fun _ ↦ rfl
  rw [hfun] at hν_raw
  rw [hν_raw.fderiv]
  simp only [add_apply, smulRight_apply, smul_apply, comp_apply, innerSL_apply_apply,
    smoothOutwardNormal_apply, G, H, real_inner_smul_right, smul_eq_mul]
  rw [real_inner_comm (fderiv ℝ (gradient ψ) x v) (gradient ψ x), smul_sub, smul_smul,
    smul_smul, sub_eq_add_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  field_simp [hgn.ne']

theorem IsSmoothConvexDomain.inner_fderiv_smoothOutwardNormal_nonneg
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {x : WithLp 2 (ℝ × E)} (hx : gradient ψ x ≠ 0)
    (v : WithLp 2 (ℝ × E)) (hv : ⟪v, smoothOutwardNormal ψ x⟫_ℝ = 0) :
    0 ≤ ⟪fderiv ℝ (smoothOutwardNormal ψ) x v, v⟫_ℝ := by
  rw [h.fderiv_smoothOutwardNormal_apply hx v, real_inner_smul_left, inner_sub_left,
    real_inner_smul_left, real_inner_comm v (smoothOutwardNormal ψ x), hv, mul_zero, sub_zero]
  exact mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (h.inner_fderiv_gradient_nonneg x v)

theorem IsSmoothConvexDomain.trace_fderiv_smoothOutwardNormal_nonneg
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {x : WithLp 2 (ℝ × E)} (hx : gradient ψ x ≠ 0) :
    0 ≤ LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ (smoothOutwardNormal ψ) x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) := by
  set b := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))
  set ν := smoothOutwardNormal ψ x
  set H := fderiv ℝ (gradient ψ) x
  let P : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun w ↦ w - ⟪w, ν⟫_ℝ • ν
  have hν_norm : ‖ν‖ = 1 := norm_smoothOutwardNormal hx
  have hP_symm : ∀ u w, ⟪u, P w⟫_ℝ = ⟪P u, w⟫_ℝ := fun u w ↦ by
    simp only [P, inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_comm ν w]
    ring
  have hP_ν : P ν = 0 := by
    simp only [P, real_inner_self_eq_norm_sq, hν_norm, one_pow, one_smul, sub_self]
  have htrace : LinearMap.trace ℝ (WithLp 2 (ℝ × E))
      (fderiv ℝ (smoothOutwardNormal ψ) x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ‖gradient ψ x‖⁻¹ * ∑ i, ⟪P (b i), H (P (b i))⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    simp only [Matrix.diag_apply]
    have hsum1 : ∑ i, LinearMap.toMatrix b.toBasis b.toBasis
        (fderiv ℝ (smoothOutwardNormal ψ) x : _ →ₗ[ℝ] _) i i =
        ‖gradient ψ x‖⁻¹ * ∑ i, ⟪P (b i), H (b i)⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply,
        ContinuousLinearMap.coe_coe, h.fderiv_smoothOutwardNormal_apply hx (b i),
        real_inner_smul_right]
      congr 1
      exact hP_symm (b i) (H (b i))
    rw [hsum1]
    congr 1
    have hsplit : ∀ i, ⟪P (b i), H (b i)⟫_ℝ =
        ⟪P (b i), H (P (b i))⟫_ℝ + ⟪b i, ν⟫_ℝ * ⟪P (b i), H ν⟫_ℝ := fun i ↦ by
      have hHbi : H (b i) = H (P (b i)) + ⟪b i, ν⟫_ℝ • H ν := by
        rw [← map_smul, ← map_add]; congr 1; simp [P]
      rw [hHbi, inner_add_right, real_inner_smul_right]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hvan : ∑ i, ⟪b i, ν⟫_ℝ * ⟪P (b i), H ν⟫_ℝ = 0 := by
      have heq : ∑ i, ⟪b i, ν⟫_ℝ * ⟪P (b i), H ν⟫_ℝ =
          ⟪∑ i, ⟪b i, ν⟫_ℝ • P (b i), H ν⟫_ℝ := by
        rw [sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [heq]
      have hPsum : ∑ i, ⟪b i, ν⟫_ℝ • P (b i) = P (∑ i, ⟪b i, ν⟫_ℝ • b i) := by
        simp only [P, smul_sub, Finset.sum_sub_distrib, sum_inner, real_inner_smul_left,
          Finset.sum_smul]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, mul_comm]
      rw [hPsum, b.sum_repr' ν, hP_ν, inner_zero_left]
    rw [hvan, add_zero]
  rw [htrace]
  refine mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  rw [real_inner_comm]
  exact h.inner_fderiv_gradient_nonneg x (P (b i))

/-- Global smooth compactly supported extension of `smoothOutwardNormal ψ` agreeing with
`smoothOutwardNormal ψ` on an open neighborhood of `frontier Ω₀`. -/
theorem IsSmoothConvexDomain.exists_smooth_unitNormal_ext (h : IsSmoothConvexDomain Ω₀ ψ r R) :
    ∃ g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∃ U : Set (WithLp 2 (ℝ × E)), IsOpen U ∧ frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ U ∧
        ∀ x ∈ U, g x = smoothOutwardNormal ψ x := by
  let ε : ℝ := -ψ 0 / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [h.psi_zero_lt]
  let bump₁ : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let bump₂ : ContDiffBump (0 : WithLp 2 (ℝ × E)) :=
    ⟨R + 1, R + 2, by linarith [h.R_pos], by linarith⟩
  let g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) :=
    fun x ↦ (bump₁ (ψ x) * bump₂ x) • smoothOutwardNormal ψ x
  have hgt_of_supp : ∀ x, x ∈ tsupport (fun y ↦ bump₁ (ψ y)) → ψ 0 < ψ x := by
    intro x hx
    have hψ_le : |ψ x| ≤ ε / 2 := by
      have hsub : tsupport (fun y ↦ bump₁ (ψ y)) ⊆ {y | |ψ y| ≤ ε / 2} := by
        refine closure_minimal (fun y hy ↦ ?_)
          (isClosed_le h.contDiff.continuous.abs continuous_const)
        have h1 : ψ y ∈ tsupport bump₁ := subset_tsupport bump₁ hy
        rw [bump₁.tsupport_eq] at h1
        simpa [bump₁, Metric.mem_closedBall, Real.dist_eq] using h1
      exact hsub hx
    have hε_eq : ε = -ψ 0 / 2 := rfl
    linarith [(abs_le.1 hψ_le).1, h.psi_zero_lt]
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (fun y ↦ bump₁ (ψ y))
    · have hne : gradient ψ x ≠ 0 := h.gradient_ne_zero_of_gt (hgt_of_supp x hx)
      exact ((bump₁.contDiff.comp h.contDiff).contDiffAt.mul bump₂.contDiff.contDiffAt).smul
        (h.contDiffAt_smoothOutwardNormal hne)
    · have h0 : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
        have hby : bump₁ (ψ y) = 0 := image_eq_zero_of_notMem_tsupport (f := fun z ↦ bump₁ (ψ z)) hy
        simp [g, hby]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hg_cpt : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 2)) ?_
    intro x hx
    have h2 : bump₂ x ≠ 0 := by
      intro hb2; apply hx; simp [g, hb2]
    have hmem : x ∈ tsupport bump₂ := subset_tsupport bump₂ h2
    rwa [bump₂.tsupport_eq] at hmem
  let U : Set (WithLp 2 (ℝ × E)) :=
    {x | |ψ x| < ε / 4} ∩ Metric.ball 0 (R + 1)
  have hU_open : IsOpen U :=
    (isOpen_lt h.contDiff.continuous.abs continuous_const).inter Metric.isOpen_ball
  have hU_sub : frontier (Ω₀ : Set (WithLp 2 (ℝ × E))) ⊆ U := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have hx0 : ψ x = 0 := by rwa [h.frontier_eq] at hx
      simp only [Set.mem_ofPred, hx0, abs_zero]
      positivity
    · rw [Metric.mem_ball, dist_zero_right]
      linarith [h.norm_le_of_mem_closure (frontier_subset_closure hx)]
  refine ⟨g, hg_cd, hg_cpt, U, hU_open, hU_sub, fun x hx ↦ ?_⟩
  have h1 : bump₁ (ψ x) = 1 :=
    bump₁.one_of_mem_closedBall
      (by simpa [bump₁, Metric.mem_closedBall, Real.dist_eq] using hx.1.le)
  have h2 : bump₂ x = 1 :=
    bump₂.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
  simp [g, h1, h2]

end

end Geometry

/-! ### Section 2: Smooth local boundary graphs via Householder reflection and IFT -/

section SmoothCharts

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Diagonal scaling linear equivalence `(s, y) ↦ (c * s, y)` on `WithLp 2 (ℝ × E)`. -/
private noncomputable def normalScaleEquiv (c : ℝ) (hc : c ≠ 0) :
    WithLp 2 (ℝ × E) ≃L[ℝ] WithLp 2 (ℝ × E) :=
  let eL : WithLp 2 (ℝ × E) ≃ₗ[ℝ] WithLp 2 (ℝ × E) :=
    { toFun := fun z ↦ WithLp.toLp 2 (c * z.fst, z.snd)
      invFun := fun z ↦ WithLp.toLp 2 (c⁻¹ * z.fst, z.snd)
      left_inv := fun z ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [inv_mul_cancel_left₀ hc]
      right_inv := fun z ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [mul_inv_cancel_left₀ hc]
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [mul_add]
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> simp [mul_left_comm] }
  eL.toContinuousLinearEquiv

/-- Every boundary point of a smooth convex domain admits a smooth rigid boundary graph chart
with `φ 0 = 0`, `Dφ(0) = 0`, exact outward normal formula, and exact boundary Jacobian formula. -/
public theorem IsSmoothConvexDomain.exists_smoothGraphChart
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0} (hL : 0 < L)
    {x₀ : WithLp 2 (ℝ × E)} (hx₀ : x₀ ∈ frontier (Ω₀ : Set (WithLp 2 (ℝ × E)))) :
    ∃ (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
      e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ fderiv ℝ φ 0 = 0 ∧
      2 * (L : ℝ) * b < a ∧
      (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b ∧
      ContDiffOn ℝ ∞ φ (Metric.ball 0 b) ∧
      (∀ y ∈ Metric.ball 0 b, |φ y| < a / 2) ∧
      (∀ y ∈ Metric.ball 0 b,
        e.linearIsometryEquiv (smoothOutwardNormal ψ (e.symm (normalGraphEmbedding φ y))) =
          (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), gradient φ y)) ∧
      (∀ y ∈ Metric.ball 0 b,
        chartBoundaryJacobian e φ y = √(1 + ‖gradient φ y‖ ^ 2)) := by
  let X := WithLp 2 (ℝ × E)
  have hne₀ : gradient ψ x₀ ≠ 0 := h.gradient_ne_zero hx₀
  have hgn₀ : 0 < ‖gradient ψ x₀‖ := norm_pos_iff.2 hne₀
  let ν₀ : X := smoothOutwardNormal ψ x₀
  have hν₀ : ‖ν₀‖ = 1 := norm_smoothOutwardNormal hne₀
  let e₁ : X := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  have he₁ : ‖e₁‖ = 1 := by rw [WithLp.prod_norm_eq_of_L2]; simp [e₁]
  let R_lin : X ≃ₗᵢ[ℝ] X := Submodule.reflection (ℝ ∙ (e₁ - (-ν₀)))ᗮ
  have hR_e₁ : R_lin e₁ = -ν₀ :=
    Submodule.reflection_sub (by rw [he₁, norm_neg, hν₀])
  have hR_symm : R_lin.symm = R_lin := Submodule.reflection_symm
  have hR_ν₀ : R_lin ν₀ = -e₁ := by
    have h1 : R_lin (-ν₀) = e₁ := by
      rw [← hR_e₁, ← hR_symm]; exact R_lin.symm_apply_apply e₁
    rw [map_neg] at h1
    exact neg_eq_iff_eq_neg.1 h1
  let e : X ≃ᵃⁱ[ℝ] X :=
    (AffineIsometryEquiv.vaddConst ℝ (-x₀)).trans R_lin.toAffineIsometryEquiv
  have he_x₀ : e x₀ = 0 := by
    simp [e, vadd_eq_add]
  have he_lin : e.linearIsometryEquiv = R_lin := by
    ext v
    have h0 := e.map_vadd (0 : X) v
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h0
    have h1 : e v - e 0 = e.linearIsometryEquiv v := by rw [h0]; abel
    have hev : ∀ w : X, e w = R_lin (w - x₀) := fun w ↦ by
      simp [e, sub_eq_add_neg]
    rw [← h1, hev v, hev 0, ← map_sub]
    congr 1; abel
  have he_symm_eq : ∀ z : X, e.symm z = R_lin z + x₀ := fun z ↦ by
    have h1 : R_lin.toAffineIsometryEquiv.symm z = R_lin z := by
      change R_lin.symm z = R_lin z; rw [hR_symm]
    simp [e, h1, sub_eq_add_neg, add_comm]
  have he_symm_fd : ∀ z : X, HasFDerivAt e.symm R_lin.toContinuousLinearMap z := fun z ↦ by
    have hfun : (e.symm : X → X) = fun w ↦ R_lin.toContinuousLinearMap w + x₀ :=
      funext he_symm_eq
    rw [hfun]
    exact R_lin.toContinuousLinearMap.hasFDerivAt.add_const x₀
  let F : X → ℝ := fun z ↦ ψ (e.symm z)
  have hF_cd : ContDiff ℝ ∞ F := h.contDiff.comp (by
    have hfun : (e.symm : X → X) = fun w ↦ R_lin.toContinuousLinearMap w + x₀ :=
      funext he_symm_eq
    rw [hfun]
    exact R_lin.toContinuousLinearMap.contDiff.add contDiff_const)
  have hF_fd : ∀ z v, fderiv ℝ F z v = ⟪R_lin (gradient ψ (e.symm z)), v⟫_ℝ := fun z v ↦ by
    have h1 := (h.contDiff.differentiable (by simp) (e.symm z)).hasFDerivAt
    have hcomp : HasFDerivAt F ((fderiv ℝ ψ (e.symm z)).comp R_lin.toContinuousLinearMap) z :=
      h1.comp z (he_symm_fd z)
    rw [hcomp.fderiv, comp_apply]
    have hfg : fderiv ℝ ψ (e.symm z) (R_lin v) = ⟪gradient ψ (e.symm z), R_lin v⟫_ℝ :=
      (inner_gradient_left (f := ψ) (x := e.symm z) (y := R_lin v)).symm
    change fderiv ℝ ψ (e.symm z) (R_lin v) = ⟪R_lin (gradient ψ (e.symm z)), v⟫_ℝ
    rw [hfg, ← R_lin.inner_map_map (gradient ψ (e.symm z)) (R_lin v),
      show R_lin (R_lin v) = v by rw [← hR_symm]; exact R_lin.symm_apply_apply v]
  have hF0 : F 0 = 0 := by
    have : ψ x₀ = 0 := by rwa [h.frontier_eq] at hx₀
    simpa [F, he_symm_eq] using this
  let c : ℝ := -‖gradient ψ x₀‖
  have hc_neg : c < 0 := neg_lt_zero.2 hgn₀
  have hF_fd0 : ∀ v : X, fderiv ℝ F 0 v = c * v.fst := fun v ↦ by
    rw [hF_fd 0 v]
    have he0 : e.symm 0 = x₀ := by simp [he_symm_eq]
    rw [he0, show gradient ψ x₀ = ‖gradient ψ x₀‖ • ν₀ by
        simp [ν₀, smul_smul, mul_inv_cancel₀ hgn₀.ne'],
      map_smul, hR_ν₀, smul_neg, inner_neg_left, real_inner_smul_left]
    have hinner : ⟪e₁, v⟫_ℝ = v.fst := by
      rw [WithLp.prod_inner_apply]; simp [e₁]
    rw [hinner]
    ring
  let G : X → X := fun z ↦ WithLp.toLp 2 (F z, z.snd)
  let embL : (ℝ × E) ≃L[ℝ] X := (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toContinuousLinearEquiv
  let fstL : X →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  let sndL : X →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × E)).toContinuousLinearEquiv.toContinuousLinearMap
  have hG_cd : ContDiff ℝ ∞ G :=
    embL.contDiff.comp (hF_cd.prodMk sndL.contDiff)
  have hG0 : G 0 = 0 := by
    apply WithLp.ofLp_injective; apply Prod.ext <;> simp [G, hF0]
  let LG : X ≃L[ℝ] X := normalScaleEquiv c hc_neg.ne
  have hG_fd0 : HasFDerivAt G (LG : X →L[ℝ] X) 0 := by
    have hpair : HasFDerivAt (fun z : X ↦ (F z, z.snd))
        ((fderiv ℝ F 0).prod sndL) 0 :=
      (hF_cd.differentiable (by simp) 0).hasFDerivAt.prodMk sndL.hasFDerivAt
    have hc1 : HasFDerivAt G (embL.toContinuousLinearMap.comp ((fderiv ℝ F 0).prod sndL)) 0 :=
      embL.hasFDerivAt.comp 0 hpair
    have hL_eq : (LG : X →L[ℝ] X) = embL.toContinuousLinearMap.comp ((fderiv ℝ F 0).prod sndL) := by
      ext v
      apply WithLp.ofLp_injective; apply Prod.ext
      · change c * v.fst = fderiv ℝ F 0 v
        exact (hF_fd0 v).symm
      · rfl
    rwa [← hL_eq] at hc1
  let hG_at : ContDiffAt ℝ ∞ G 0 := hG_cd.contDiffAt
  let H_loc := hG_at.toOpenPartialHomeomorph G hG_fd0 (by simp)
  let Ginv : X → X := hG_at.localInverse hG_fd0 (by simp)
  have hGinv_eq_H : Ginv = H_loc.symm := rfl
  have hGinv_cd : ContDiffAt ℝ ∞ Ginv 0 := by
    simpa [Ginv, hG0] using hG_at.to_localInverse hG_fd0 (by simp)
  have hGinv0 : Ginv 0 = 0 := by
    simpa [Ginv, hG0] using hG_at.localInverse_apply_image hG_fd0 (by simp)
  have hG_right : ∀ᶠ w in 𝓝 (0 : X), G (Ginv w) = w := by
    have h1 := (hG_at.hasStrictFDerivAt hG_fd0 (by simp)).eventually_right_inverse
    dsimp only [Ginv, ContDiffAt.localInverse]
    simpa [hG0] using h1
  let inrE : E →L[ℝ] X := embL.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ E)
  let φ₀ : E → ℝ := fun y ↦ (Ginv (inrE y)).fst
  have hφ₀_cd : ContDiffAt ℝ ∞ φ₀ 0 := by
    have hinr0 : inrE 0 = 0 := map_zero _
    exact (fstL.contDiff.contDiffAt.comp _ (by rwa [hinr0])).comp 0 inrE.contDiff.contDiffAt
  have hφ₀_0 : φ₀ 0 = 0 := by
    change (Ginv (inrE 0)).fst = 0
    rw [map_zero, hGinv0]; rfl
  have hGinv_eq : ∀ᶠ y in 𝓝 (0 : E),
      Ginv (inrE y) = normalGraphEmbedding φ₀ y ∧ F (normalGraphEmbedding φ₀ y) = 0 := by
    have hcont : Tendsto inrE (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using inrE.continuous.tendsto 0
    filter_upwards [hcont.eventually hG_right] with y hy
    have hfst : F (Ginv (inrE y)) = 0 := by
      have := congrArg (fun z : X ↦ z.fst) hy
      simpa [G, inrE, embL] using this
    have hsnd : (Ginv (inrE y)).snd = y := by
      have := congrArg (fun z : X ↦ z.snd) hy
      simpa [G, inrE, embL] using this
    have hge : Ginv (inrE y) = normalGraphEmbedding φ₀ y := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · simp [φ₀]
      · simp [hsnd]
    exact ⟨hge, hge ▸ hfst⟩
  have hφ₀_fd0 : fderiv ℝ φ₀ 0 = 0 := by
    have hconst : (fun y ↦ F (normalGraphEmbedding φ₀ y)) =ᶠ[𝓝 (0 : E)] 0 :=
      hGinv_eq.mono fun y hy ↦ hy.2
    have hcomp : HasFDerivAt (fun y ↦ F (normalGraphEmbedding φ₀ y))
        ((fderiv ℝ F 0).comp (fderiv ℝ φ₀ 0).normalGraphL) 0 := by
      have h1 : HasFDerivAt F (fderiv ℝ F 0) (normalGraphEmbedding φ₀ 0) := by
        have h0 : normalGraphEmbedding φ₀ 0 = 0 := by
          apply WithLp.ofLp_injective; apply Prod.ext
          · simp [hφ₀_0]
          · simp
        rw [h0]; exact (hF_cd.differentiable (by simp) 0).hasFDerivAt
      have h2 := (hφ₀_cd.differentiableAt (by simp)).hasFDerivAt.normalGraphEmbedding
      exact h1.comp 0 h2
    have hzero : HasFDerivAt (fun y ↦ F (normalGraphEmbedding φ₀ y)) 0 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : E)).congr_of_eventuallyEq hconst
    have heq := hcomp.unique hzero
    ext v
    have hv := congrArg (fun T : E →L[ℝ] ℝ ↦ T v) heq
    simp only [comp_apply, zero_apply, hF_fd0] at hv
    rw [ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_fst] at hv
    exact (mul_eq_zero.1 hv).resolve_left hc_neg.ne
  -- Choose radii `a₀, b₀` on which `∂_1 F < 0`, `φ₀` is `C^∞`, `|φ₀| < a₀/2`, and `F(φ₀ y, y) = 0`.
  have hF_neg_ev : ∀ᶠ z in 𝓝 (0 : X), fderiv ℝ F z e₁ < 0 := by
    have hc_cont : Continuous (fun z : X ↦ fderiv ℝ F z e₁) :=
      (hF_cd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hval0 : fderiv ℝ F 0 e₁ < 0 := by
      rw [hF_fd0 e₁]; simpa [e₁] using hc_neg
    exact (isOpen_gt' (0 : ℝ)).preimage hc_cont |>.mem_nhds hval0
  obtain ⟨r₁, hr₁, hr₁_neg⟩ := Metric.eventually_nhds_iff.1 hF_neg_ev
  let a : ℝ := r₁ / 2
  have ha : 0 < a := by positivity
  have hGinv_cd_ev : ∀ᶠ w in 𝓝 (0 : X), ContDiffAt ℝ ∞ Ginv w := by
    have h0_tgt : (0 : X) ∈ H_loc.target := by
      simpa [H_loc, hG0] using hG_at.image_mem_toOpenPartialHomeomorph_target hG_fd0 (by simp)
    have h_tgt_ev : ∀ᶠ w in 𝓝 (0 : X), w ∈ H_loc.target :=
      H_loc.open_target.mem_nhds h0_tgt
    have h_inv_nhds : {z : X | ∃ eL : X ≃L[ℝ] X, (eL : X →L[ℝ] X) = fderiv ℝ G z} ∈ 𝓝 (0 : X) := by
      have hLG := LG.nhds
      rw [← hG_fd0.fderiv] at hLG
      exact (hG_cd.continuous_fderiv (by simp)).continuousAt.preimage_mem_nhds hLG
    have h_inv_ev : ∀ᶠ w in 𝓝 (0 : X),
        ∃ eL : X ≃L[ℝ] X, (eL : X →L[ℝ] X) = fderiv ℝ G (H_loc.symm w) := by
      have ht : Tendsto H_loc.symm (𝓝 (0 : X)) (𝓝 (0 : X)) := by
        simpa only [← hGinv_eq_H, hGinv0] using hGinv_cd.continuousAt.tendsto
      exact ht.eventually h_inv_nhds
    filter_upwards [h_tgt_ev, h_inv_ev] with w hw ⟨eL, heL⟩
    rw [hGinv_eq_H]
    exact H_loc.contDiffAt_symm hw
      (heL ▸ (hG_cd.differentiable (by simp) (H_loc.symm w)).hasFDerivAt) hG_cd.contDiffAt
  have hφ₀_cd_ev : ∀ᶠ y in 𝓝 (0 : E), ContDiffAt ℝ ∞ φ₀ y := by
    have ht : Tendsto inrE (𝓝 (0 : E)) (𝓝 (0 : X)) := by
      simpa only [map_zero] using inrE.continuous.tendsto 0
    filter_upwards [ht.eventually hGinv_cd_ev] with y hy
    exact (fstL.contDiff.contDiffAt.comp _ hy).comp y inrE.contDiff.contDiffAt
  have hφ₀_small_ev : ∀ᶠ y in 𝓝 (0 : E), |φ₀ y| < a / 2 := by
    have hcont : ContinuousAt (fun y ↦ |φ₀ y|) 0 := hφ₀_cd.continuousAt.abs
    exact hcont.eventually (gt_mem_nhds (by simpa [hφ₀_0] using half_pos ha))
  have hall_ev : ∀ᶠ y in 𝓝 (0 : E),
      ContDiffAt ℝ ∞ φ₀ y ∧ |φ₀ y| < a / 2 ∧ F (normalGraphEmbedding φ₀ y) = 0 :=
    (hφ₀_cd_ev.and hφ₀_small_ev).and (hGinv_eq.mono fun _ hy ↦ hy.2) |>.mono
      fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩
  obtain ⟨r₂, hr₂, hr₂_prop⟩ := Metric.eventually_nhds_iff.1 hall_ev
  let b₀ : ℝ := min (min r₂ (r₁ / 2)) (a / (4 * ((L : ℝ) + 1)))
  have hb₀ : 0 < b₀ := by
    refine lt_min (lt_min hr₂ (by positivity)) ?_
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    positivity
  have hcyl_neg : ∀ z ∈ normalCylinder a b₀, fderiv ℝ F z e₁ < 0 := by
    intro z hz
    refine hr₁_neg ?_
    rw [dist_zero_right]
    have hnorm : ‖z‖ ≤ |z.fst| + ‖z.snd‖ := by
      have hsq : ‖z‖ ^ 2 = |z.fst| ^ 2 + ‖z.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      nlinarith [norm_nonneg z, abs_nonneg z.fst, norm_nonneg z.snd]
    have hzm := mem_normalCylinder.1 hz
    have hz1 : |z.fst| < a := abs_lt.2 ⟨hzm.1, hzm.2.1⟩
    have hz2 : ‖z.snd‖ < b₀ := hzm.2.2
    have ha_eq : a = r₁ / 2 := rfl
    have hb0_le : b₀ ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hgraph₀ : ∀ z ∈ normalCylinder a b₀, (e.symm z ∈ (Ω₀ : Set X) ↔ φ₀ z.snd < z.fst) := by
    intro z hz
    have hzm := mem_normalCylinder.1 hz
    have hz1 : |z.fst| < a := abs_lt.2 ⟨hzm.1, hzm.2.1⟩
    have hz2 : z.snd ∈ Metric.ball (0 : E) b₀ := by
      rw [Metric.mem_ball, dist_zero_right]; exact hzm.2.2
    have hz2_r2 : dist z.snd 0 < r₂ :=
      lt_of_lt_of_le (Metric.mem_ball.1 hz2) ((min_le_left _ _).trans (min_le_left _ _))
    obtain ⟨-, hφ_sm, hF_φ⟩ := hr₂_prop hz2_r2
    let γ : ℝ → ℝ := fun t ↦ F (WithLp.toLp 2 (t, z.snd))
    have hγ_deriv : ∀ t ∈ Ioo (-a) a,
        HasDerivAt γ (fderiv ℝ F (WithLp.toLp 2 (t, z.snd)) e₁) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 (s, z.snd)) e₁ t := by
        have hlin : (fun s : ℝ ↦ WithLp.toLp 2 (s, z.snd)) =
            fun s ↦ WithLp.toLp 2 ((0 : ℝ), z.snd) + s • e₁ := by
          funext s; apply WithLp.ofLp_injective; apply Prod.ext
          · change s = 0 + s * 1; ring
          · change z.snd = z.snd + s • (0 : E); simp
        rw [hlin]
        simpa using ((hasDerivAt_id t).smul_const e₁).const_add (WithLp.toLp 2 ((0 : ℝ), z.snd))
      exact (hF_cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1
    have hγ_anti : StrictAntiOn γ (Ioo (-a) a) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo (-a) a)
        (fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
      rw [interior_Ioo] at ht
      rw [(hγ_deriv t ht).deriv]
      exact hcyl_neg (WithLp.toLp 2 (t, z.snd))
        (mem_normalCylinder.2 ⟨ht.1, ht.2, by simpa [Metric.mem_ball] using hz2⟩)
    have ht_mem : z.fst ∈ Ioo (-a) a := abs_lt.1 hz1
    have hφ_mem : φ₀ z.snd ∈ Ioo (-a) a := abs_lt.1 (by linarith [hφ_sm])
    change e.symm z ∈ Ω₀ ↔ φ₀ z.snd < z.fst
    rw [h.mem_iff]
    have hFz : ψ (e.symm z) = γ z.fst := by
      simp only [γ, F]; congr 1
    have hFφ0 : γ (φ₀ z.snd) = 0 := by
      have hpt : WithLp.toLp 2 (φ₀ z.snd, z.snd) = normalGraphEmbedding φ₀ z.snd := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · simp
        · simp
      simpa only [γ, hpt] using hF_φ
    rw [hFz, ← hFφ0]
    exact ⟨fun hlt ↦ by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · linarith [heq ▸ hlt]
      · linarith [hγ_anti ht_mem hφ_mem hgt],
      fun hlt ↦ hγ_anti hφ_mem ht_mem hlt⟩
  obtain ⟨φ, b, hb, hb_le, hφ_eq, hchart⟩ :=
    exists_isLipschitzChartWith_of_contDiffAt ha hb₀ hφ₀_0 (hφ₀_cd.of_le (by simp))
      (by simpa [hφ₀_fd0] using hL) hgraph₀
  have hb_r2 : ∀ y ∈ Metric.ball (0 : E) b, dist y 0 < r₂ := fun y hy ↦
    lt_of_lt_of_le (Metric.mem_ball.1 hy)
      (hb_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hφ_eq_nhds : ∀ y ∈ Metric.ball (0 : E) b, φ =ᶠ[𝓝 y] φ₀ := fun y hy ↦
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦ (hφ_eq hz).symm
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball 0 b) := fun y hy ↦
    ((hr₂_prop (hb_r2 y hy)).1.congr_of_eventuallyEq (hφ_eq_nhds y hy)).contDiffWithinAt
  have hφ0 : φ 0 = 0 := by rw [← hφ_eq (Metric.mem_ball_self hb), hφ₀_0]
  have hφ_fd0 : fderiv ℝ φ 0 = 0 := by
    rw [(hφ_eq_nhds 0 (Metric.mem_ball_self hb)).fderiv_eq, hφ₀_fd0]
  have h2Lb : 2 * (L : ℝ) * b < a := by
    have h1 : b ≤ a / (4 * ((L : ℝ) + 1)) := hb_le.trans (min_le_right _ _)
    have hLp : (0 : ℝ) < (L : ℝ) + 1 := by positivity
    have h2 : 2 * (L : ℝ) * b ≤ 2 * (L : ℝ) * (a / (4 * ((L : ℝ) + 1))) := by gcongr
    have h3 : 2 * (L : ℝ) * (a / (4 * ((L : ℝ) + 1))) < a := by
      have : 2 * (L : ℝ) < 4 * ((L : ℝ) + 1) := by linarith [L.coe_nonneg]
      calc 2 * (L : ℝ) * (a / (4 * ((L : ℝ) + 1)))
          = a * (2 * (L : ℝ) / (4 * ((L : ℝ) + 1))) := by ring
        _ < a * 1 := by gcongr; rw [div_lt_one (by positivity)]; exact this
        _ = a := mul_one a
    linarith
  have hφ_sm : ∀ y ∈ Metric.ball (0 : E) b, |φ y| < a / 2 := fun y hy ↦ by
    rw [← hφ_eq hy]; exact (hr₂_prop (hb_r2 y hy)).2.1
  have hφ_normal : ∀ y ∈ Metric.ball (0 : E) b,
      e.linearIsometryEquiv (smoothOutwardNormal ψ (e.symm (normalGraphEmbedding φ y))) =
        (√(1 + ‖gradient φ y‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), gradient φ y) := by
    intro y hy
    have hF_const : (fun z ↦ F (normalGraphEmbedding φ z)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      have hpt : normalGraphEmbedding φ z = normalGraphEmbedding φ₀ z := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · simp [hφ_eq hz]
        · simp
      simpa only [Pi.zero_apply, hpt] using (hr₂_prop (hb_r2 z hz)).2.2
    have hφ_diff : DifferentiableAt ℝ φ y :=
      (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp)
    have hcomp : HasFDerivAt (fun z ↦ F (normalGraphEmbedding φ z))
        ((fderiv ℝ F (normalGraphEmbedding φ y)).comp (fderiv ℝ φ y).normalGraphL) y :=
      (hF_cd.differentiable (by simp) _).hasFDerivAt.comp y hφ_diff.hasFDerivAt.normalGraphEmbedding
    have hzero : HasFDerivAt (fun z ↦ F (normalGraphEmbedding φ z)) 0 y :=
      (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hF_const
    have hderiv0 := hcomp.unique hzero
    set g := R_lin (gradient ψ (e.symm (normalGraphEmbedding φ y)))
    have hg_fst_neg : g.fst < 0 := by
      have hcyl_mem : normalGraphEmbedding φ y ∈ normalCylinder a b₀ := by
        rw [mem_normalCylinder, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
        have hsm := abs_lt.1 (lt_trans (hφ_sm y hy) (half_lt_self ha))
        have hyb0 : ‖y‖ < b₀ := by
          simpa [Metric.mem_ball, dist_zero_right] using Metric.ball_subset_ball hb_le hy
        exact ⟨hsm.1, hsm.2, hyb0⟩
      have hneg := hcyl_neg (normalGraphEmbedding φ y) hcyl_mem
      have hge1 : ⟪g, e₁⟫_ℝ = g.fst := by rw [WithLp.prod_inner_apply]; simp [e₁]
      rwa [hF_fd, show R_lin (gradient ψ (e.symm (normalGraphEmbedding φ y))) = g from rfl,
        hge1] at hneg
    have hg_snd : g.snd = (-g.fst) • gradient φ y := by
      apply ext_inner_right ℝ
      intro v
      have hv := congrArg (fun T : E →L[ℝ] ℝ ↦ T v) hderiv0
      simp only [comp_apply, zero_apply, hF_fd] at hv
      have hng : (fderiv ℝ φ y).normalGraphL v = WithLp.toLp 2 (⟪gradient φ y, v⟫_ℝ, v) := by
        apply WithLp.ofLp_injective; apply Prod.ext
        · change ((fderiv ℝ φ y).normalGraphL v).fst = ⟪gradient φ y, v⟫_ℝ
          rw [ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_fst]
          exact (inner_gradient_left (f := φ) (x := y) (y := v)).symm
        · change ((fderiv ℝ φ y).normalGraphL v).snd = v
          rw [ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_snd]
      rw [hng, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial] at hv
      have hv' : ⟪gradient φ y, v⟫_ℝ * g.fst + ⟪g.snd, v⟫_ℝ = 0 := hv
      rw [real_inner_smul_left]
      linarith
    set α : ℝ := -g.fst
    have hg_eq : g = α • WithLp.toLp 2 ((-1 : ℝ), gradient φ y) := by
      apply WithLp.ofLp_injective; apply Prod.ext
      · simp [α]
      · simpa [α] using hg_snd
    have hα : 0 < α := neg_pos.2 hg_fst_neg
    have hnorm_g : ‖gradient ψ (e.symm (normalGraphEmbedding φ y))‖ =
        α * √(1 + ‖gradient φ y‖ ^ 2) := by
      rw [← R_lin.norm_map,
        show R_lin (gradient ψ (e.symm (normalGraphEmbedding φ y))) = g from rfl,
        hg_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα, WithLp.prod_norm_eq_of_L2]
      simp
    rw [he_lin, smoothOutwardNormal_apply, map_smul, hnorm_g,
      show R_lin (gradient ψ (e.symm (normalGraphEmbedding φ y))) = g from rfl, hg_eq, smul_smul]
    congr 1
    field_simp [hα.ne']
  refine ⟨e, φ, a, b, he_x₀, ha, hb, hφ0, hφ_fd0, h2Lb, hchart, hφ_cd, hφ_sm, hφ_normal, ?_⟩
  intro y hy
  rw [chartBoundaryJacobian_eq_sqrt_of_differentiableAt e
    ((hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)).differentiableAt (by simp))]
  have hgn : ‖fderiv ℝ φ y‖ = ‖gradient φ y‖ := by
    change ‖fderiv ℝ φ y‖ = ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y)‖
    rw [LinearIsometryEquiv.norm_map]
  rw [hgn]

/-- Every smooth convex domain is a Lipschitz domain with any positive constant `L > 0`. -/
public theorem IsSmoothConvexDomain.isLipschitzDomainWith
    {Ω₀ : Opens (WithLp 2 (ℝ × E))} {ψ : WithLp 2 (ℝ × E) → ℝ} {r R : ℝ}
    (h : IsSmoothConvexDomain Ω₀ ψ r R) {L : ℝ≥0} (hL : 0 < L) :
    (Ω₀ : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L := by
  refine isLipschitzDomainWith_of_contDiffAt_fderiv_eq_zero Ω₀.isOpen hL fun x hx ↦ ?_
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hfd0, -, hchart, hφ_cd, -, -, -⟩ :=
    h.exists_smoothGraphChart hL hx
  exact ⟨e, φ, a, b, hex, ha, hb, hφ0,
    (hφ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hb))).of_le (by simp),
    hfd0, fun z hz ↦ by
      simpa [e.apply_symm_apply] using
        hchart.toIsLipschitzChart.mem_iff (x := e.symm z) (by simpa [e.apply_symm_apply] using hz)⟩

end SmoothCharts

end TauCeti
