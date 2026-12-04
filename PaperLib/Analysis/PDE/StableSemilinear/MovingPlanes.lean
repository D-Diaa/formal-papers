/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorCone
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.PDE.MaximumPrinciple.AleksandrovBakelmanPucci.Basic

/-!
# Moving-Planes Boundary $L^\infty$ Estimate on Bounded Smooth Convex Domains

This module develops the canonical bounded smooth convex domain predicate
`TauCeti.PDE.IsSmoothConvexDomain`, the uniform reflection-inclusion lemma for hyperplane caps
near every boundary point, a small-measure maximum principle via the Aleksandrov–Bakelman–Pucci
estimate, and the moving-planes boundary $L^\infty \le C \|u\|_{L^1(\Omega)}$ estimate for positive
$C^2(\Omega) \cap C(\overline{\Omega})$ solutions of $-\Delta u = f(u)$ with $u = 0$ on
$\partial \Omega$ and $f \ge 0$ locally Lipschitz (de Figueiredo–Lions–Nussbaum 1982;
Gidas–Ni–Nirenberg 1979; Cabré 2010, Proposition 3.2).

## Main declarations

* `TauCeti.PDE.IsSmoothConvexDomain`: bounded nonempty open convex domain in
  `EuclideanSpace ℝ (Fin n)` cut out by a smooth nondegenerate defining function.
* `TauCeti.PDE.isSmoothConvexDomain_ball`: Euclidean balls are bounded smooth convex domains.
* `TauCeti.PDE.IsSmoothConvexDomain.forall_mem_frontier_exists_hasExteriorConeAt`: every frontier
  point of a bounded smooth convex domain satisfies `TauCeti.PDE.HasExteriorConeAt`.
* `TauCeti.PDE.inwardNormal`: the inward unit normal vector field `-(‖∇ Φ z‖⁻¹ • ∇ Φ z)`.
* `TauCeti.PDE.cap`, `TauCeti.PDE.reflectPlane`, `TauCeti.PDE.infInner`: hyperplane caps,
  affine hyperplane reflections, and minimal supporting projections.
* `TauCeti.PDE.exists_reflection_subset_of_isSmoothConvexDomain`: uniform reflection-inclusion
  depth `ε₀ > 0` across all unit directions on a bounded smooth convex domain.
* `TauCeti.PDE.nonneg_of_laplacian_eq_mul_of_measure_lt`: small-measure maximum principle via the
  Aleksandrov–Bakelman–Pucci estimate.
* `TauCeti.PDE.boundaryStrip`: the open `ρ`-neighborhood of `frontier Ω` inside `Ω`.
* `TauCeti.PDE.exists_boundary_linfty_le_l1_of_isSmoothConvexDomain`: uniform boundary $L^\infty$
  bound by a domain-dependent multiple of $\|u\|_{L^1(\Omega)}$ on `boundaryStrip Ω ρ`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian NNReal

/-! ### Bounded smooth convex domains and supporting normals -/

section SmoothConvexDomain

variable {n : ℕ}

/-- A bounded nonempty open convex domain `Ω ⊆ ℝⁿ` cut out by a smooth defining function
`Φ : ℝⁿ → ℝ` with `Ω = {x | Φ x < 0}`, `frontier Ω = {x | Φ x = 0}`, and `fderiv ℝ Φ x ≠ 0`
along `frontier Ω`. -/
def IsSmoothConvexDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
    ∃ Φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ Φ ∧
      Ω = {x | Φ x < 0} ∧ frontier Ω = {x | Φ x = 0} ∧
      ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0

/-- Unfolding equation for `TauCeti.PDE.IsSmoothConvexDomain`. -/
theorem isSmoothConvexDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsSmoothConvexDomain Ω = (IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      ∃ Φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ Φ ∧
        Ω = {x | Φ x < 0} ∧ frontier Ω = {x | Φ x = 0} ∧
        ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0) := by rw [IsSmoothConvexDomain]

/-- Characterization of `TauCeti.PDE.IsSmoothConvexDomain`. -/
@[simp, grind =]
theorem isSmoothConvexDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} :
    IsSmoothConvexDomain Ω ↔ IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω ∧
      ∃ Φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ⊤ Φ ∧
        Ω = {x | Φ x < 0} ∧ frontier Ω = {x | Φ x = 0} ∧
        ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0 := Iff.rfl

/-- A bounded smooth convex domain is open. -/
theorem IsSmoothConvexDomain.isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : IsOpen Ω := hΩ.1

/-- A bounded smooth convex domain is nonempty. -/
theorem IsSmoothConvexDomain.nonempty {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : Ω.Nonempty := hΩ.2.1

/-- A bounded smooth convex domain is bounded. -/
theorem IsSmoothConvexDomain.isBounded {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : Bornology.IsBounded Ω := hΩ.2.2.1

/-- A bounded smooth convex domain is convex. -/
theorem IsSmoothConvexDomain.convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : Convex ℝ Ω := hΩ.2.2.2.1

/-- The closure of a bounded smooth convex domain is compact. -/
theorem IsSmoothConvexDomain.isCompact_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure

/-- The frontier of a bounded smooth convex domain is compact. -/
theorem IsSmoothConvexDomain.isCompact_frontier {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : IsCompact (frontier Ω) :=
  hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- A bounded smooth convex domain is preconnected. -/
theorem IsSmoothConvexDomain.isPreconnected {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) : IsPreconnected Ω := hΩ.convex.isPreconnected

private lemma ne_univ_of_isBounded [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩb : Bornology.IsBounded Ω) : Ω ≠ Set.univ := by
  intro h
  obtain ⟨R, hR⟩ := (h ▸ hΩb).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  have hv : (max R 0 + 1) • EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R := hR (Set.mem_univ _)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
    PiLp.norm_single, norm_one, mul_one] at hv
  linarith [le_max_left R 0]

/-- Every nonempty bounded open subset of `ℝⁿ` (`n ≥ 1`) has nonempty frontier. -/
theorem IsSmoothConvexDomain.nonempty_frontier [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω) :
    (frontier Ω).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty, hΩ.isOpen.frontier_eq, Set.sdiff_eq_empty,
    closure_subset_iff_isClosed] at h
  rcases isClopen_iff.mp ⟨h, hΩ.isOpen⟩ with h0 | h1
  · exact hΩ.nonempty.ne_empty h0
  · exact ne_univ_of_isBounded hΩ.isBounded h1

/-- The empty set is not a bounded smooth convex domain (non-tautology witness). -/
theorem not_isSmoothConvexDomain_empty :
    ¬ IsSmoothConvexDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun h ↦ h.nonempty.ne_empty rfl

/-- Any open Euclidean ball `ball x₀ R` (`R > 0`) is a bounded smooth convex domain
(non-vacuity witness). -/
theorem isSmoothConvexDomain_ball (x₀ : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) : IsSmoothConvexDomain (Metric.ball x₀ R) := by
  refine ⟨Metric.isOpen_ball, ⟨x₀, Metric.mem_ball_self hR⟩, Metric.isBounded_ball,
    convex_ball x₀ R, fun x ↦ ‖x - x₀‖ ^ 2 - R ^ 2, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  · ext x
    simp only [Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq, sub_neg]
    exact ⟨fun hx ↦ (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hx,
      fun hx ↦ (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hx⟩
  · ext x
    rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm, Set.mem_ofPred_eq, sub_eq_zero]
    exact ⟨fun hx ↦ by rw [hx], fun hx ↦ (sq_eq_sq₀ (norm_nonneg _) hR.le).mp hx⟩
  · intro x hx h0
    rw [frontier_ball x₀ hR.ne', Metric.mem_sphere, dist_eq_norm] at hx
    have hfd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 - R ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
      convert (TauCeti.hasFDerivAt_norm_sq_sub x₀ x).sub_const (R ^ 2) using 1
      ext v; simp [two_smul]
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (x - x₀))
      (hfd.fderiv.symm.trans h0)
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul, hx,
      zero_apply] at hval
    nlinarith

/-- Inward unit normal vector field induced by a smooth defining function `Φ` of `Ω`. -/
def inwardNormal (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -(‖∇ Φ z‖⁻¹ • ∇ Φ z)

/-- Unfolding equation for `TauCeti.PDE.inwardNormal`. -/
theorem inwardNormal_def (Φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    inwardNormal Φ = fun z ↦ -(‖∇ Φ z‖⁻¹ • ∇ Φ z) := by
  ext z; rw [inwardNormal]

/-- Pointwise evaluation of `TauCeti.PDE.inwardNormal`. -/
@[simp, grind =]
theorem inwardNormal_apply (Φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    inwardNormal Φ z = -(‖∇ Φ z‖⁻¹ • ∇ Φ z) := by rw [inwardNormal]

private lemma mem_closure_iff_nonpos_of_defining {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦc : Continuous Φ)
    (hΦlt : Ω = {x | Φ x < 0}) (hΦeq : frontier Ω = {x | Φ x = 0})
    (x : EuclideanSpace ℝ (Fin n)) : x ∈ closure Ω ↔ Φ x ≤ 0 := by
  constructor
  · intro hx
    exact closure_minimal (fun y hy ↦ (by simpa [hΦlt] using hy : Φ y < 0).le)
      (isClosed_le hΦc continuous_const) hx
  · intro hx
    rcases lt_or_eq_of_le hx with hlt | heq
    · exact subset_closure (by rw [hΦlt]; exact hlt)
    · exact frontier_subset_closure (by rw [hΦeq]; exact heq)

private lemma hasDerivAt_comp_line {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦcd : ContDiff ℝ ⊤ Φ) (z v : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Φ (z + t • v)) (fderiv ℝ Φ (z + t₀ • v) v) t₀ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ z + t • v) v t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const v).const_add z
  exact ((hΦcd.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq t₀ h1 rfl

private lemma eventually_lt_zero_of_fderiv_neg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦcd : ContDiff ℝ ⊤ Φ) (hΦeq : frontier Ω = {x | Φ x = 0})
    {z v : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) (hv : fderiv ℝ Φ z v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ (z + t • v) < 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ Φ (z + t • v)) (fderiv ℝ Φ z v) 0 := by
    simpa using hasDerivAt_comp_line hΦcd z v 0
  have htend := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
    (nhdsWithin_mono 0 fun y (hy : y ∈ Set.Ioi 0) ↦ hy.ne')
  have hz0 : Φ z = 0 := by simpa [hΦeq] using hz
  filter_upwards [htend.eventually (Iio_mem_nhds hv), self_mem_nhdsWithin] with t ht_sl ht_pos
  rw [slope_def_field, zero_smul, add_zero, sub_zero, hz0, sub_zero,
    div_lt_iff₀ ht_pos, zero_mul] at ht_sl
  exact ht_sl

/-- Along `frontier Ω`, the inward normal induced by a defining function `Φ` is continuous. -/
theorem inwardNormal_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦcd : ContDiff ℝ ⊤ Φ)
    (hΦne : ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0) :
    ContinuousOn (inwardNormal Φ) (frontier Ω) := by
  have hgrad_c : Continuous (∇ Φ) := hΦcd.continuous_gradient (by simp)
  have hinv : ContinuousOn (fun z ↦ ‖∇ Φ z‖⁻¹) (frontier Ω) :=
    ContinuousOn.inv₀ hgrad_c.continuousOn.norm fun z hz ↦
      norm_ne_zero_iff.mpr (mt TauCeti.gradient_eq_zero_iff.mp (hΦne z hz))
  exact ((hinv.smul hgrad_c.continuousOn).neg).congr (fun z _ ↦ (inwardNormal_apply Φ z).symm)

/-- Along `frontier Ω`, `inwardNormal Φ z` has unit Euclidean norm. -/
theorem inwardNormal_norm_eq_one {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦne : ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) :
    ‖inwardNormal Φ z‖ = 1 := by
  have hne : ∇ Φ z ≠ 0 := mt TauCeti.gradient_eq_zero_iff.mp (hΦne z hz)
  rw [inwardNormal_apply, norm_neg, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- On a bounded smooth convex domain, every `x ∈ closure Ω` lies in the supporting half-space
`0 ≤ ⟪x - z, inwardNormal Φ z⟫_ℝ` at any `z ∈ frontier Ω`. -/
theorem inwardNormal_inner_nonneg_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦcd : ContDiff ℝ ⊤ Φ) (hΦlt : Ω = {x | Φ x < 0})
    (hΦeq : frontier Ω = {x | Φ x = 0})
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    0 ≤ ⟪x - z, inwardNormal Φ z⟫_ℝ := by
  have hz0 : Φ z = 0 := by simpa [hΦeq] using hz
  have hnonpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, Φ (z + t • (x - z)) ≤ 0 := fun t ht ↦ by
    have hmem : z + t • (x - z) ∈ closure Ω := by
      rw [show z + t • (x - z) = (1 - t) • z + t • x by module]
      exact hΩ.convex.closure.segment_subset (frontier_subset_closure hz) hx
        ⟨1 - t, t, sub_nonneg.mpr ht.2.le, ht.1.le, by ring, rfl⟩
    exact (mem_closure_iff_nonpos_of_defining hΦcd.continuous hΦlt hΦeq _).mp hmem
  have hline : HasDerivAt (fun t : ℝ ↦ Φ (z + t • (x - z))) (fderiv ℝ Φ z (x - z)) 0 := by
    simpa using hasDerivAt_comp_line hΦcd z (x - z) 0
  have hle0 : fderiv ℝ Φ z (x - z) ≤ 0 := by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
      (nhdsWithin_mono 0 fun y (hy : y ∈ Set.Ioi 0) ↦ hy.ne')) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, zero_smul, add_zero, sub_zero, hz0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (hnonpos t ht) ht.1.le
  rw [inwardNormal_apply, inner_neg_right, inner_smul_right, real_inner_comm,
    inner_gradient_left]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _)) hle0)

/-- Every interior point `x ∈ Ω` satisfies the strict supporting inequality
`0 < ⟪x - z, inwardNormal Φ z⟫_ℝ` at any `z ∈ frontier Ω`. -/
theorem inwardNormal_inner_pos_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦcd : ContDiff ℝ ⊤ Φ) (hΦlt : Ω = {x | Φ x < 0})
    (hΦeq : frontier Ω = {x | Φ x = 0}) (hΦne : ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    0 < ⟪x - z, inwardNormal Φ z⟫_ℝ := by
  have hge := inwardNormal_inner_nonneg_of_mem_closure hΩ hΦcd hΦlt hΦeq hz (subset_closure hx)
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
    let ν := inwardNormal Φ z
    have hν : ‖ν‖ = 1 := inwardNormal_norm_eq_one hΦne hz
    let y : EuclideanSpace ℝ (Fin n) := x - (r / 2) • ν
    have hy : y ∈ Ω := hrΩ (by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = -((r / 2) • ν) by simp [y],
        norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr).le, hν, mul_one]
      linarith)
    have hneg := inwardNormal_inner_nonneg_of_mem_closure hΩ hΦcd hΦlt hΦeq hz (subset_closure hy)
    rw [show y - z = (x - z) - (r / 2) • ν by simp [y]; abel, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
      ← heq] at hneg
    linarith
  · exact hlt

/-- **Uniqueness of the inward unit supporting normal.** At `z ∈ frontier Ω`, any unit vector `e`
satisfying `∀ x ∈ Ω, 0 ≤ ⟪x - z, e⟫_ℝ` equals `inwardNormal Φ z`. -/
theorem eq_inwardNormal_of_forall_mem_inner_nonneg {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) {Φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΦcd : ContDiff ℝ ⊤ Φ) (hΦlt : Ω = {x | Φ x < 0})
    (hΦeq : frontier Ω = {x | Φ x = 0}) (hΦne : ∀ x ∈ frontier Ω, fderiv ℝ Φ x ≠ 0)
    {z e : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω) (he : ‖e‖ = 1)
    (hsupp : ∀ x ∈ Ω, 0 ≤ ⟪x - z, e⟫_ℝ) :
    e = inwardNormal Φ z := by
  let ν := inwardNormal Φ z
  have hν : ‖ν‖ = 1 := inwardNormal_norm_eq_one hΦne hz
  let c : ℝ := ⟪e, ν⟫_ℝ
  let w : EuclideanSpace ℝ (Fin n) := e - c • ν
  have hwν : ⟪w, ν⟫_ℝ = 0 := by simp [w, c, inner_sub_left, inner_smul_left, hν]
  have hew : ‖w‖ ^ 2 = 1 - c ^ 2 := by
    rw [show w = e - c • ν from rfl, norm_sub_sq_real, he, norm_smul, Real.norm_eq_abs, hν,
      mul_one, sq_abs, show ⟪e, c • ν⟫_ℝ = c ^ 2 by rw [inner_smul_right]; ring]
    ring
  rcases eq_or_ne w 0 with hw0 | hwne
  · have hcw : e = c • ν := sub_eq_zero.mp hw0
    have hc_sq : c ^ 2 = 1 := by
      have : ‖w‖ ^ 2 = 0 := by rw [hw0, norm_zero, zero_pow two_ne_zero]
      linarith
    rcases sq_eq_one_iff.mp hc_sq with hc | hc
    · rw [hcw, hc, one_smul]
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
      have h1 := inwardNormal_inner_pos_of_mem hΩ hΦcd hΦlt hΦeq hΦne hz hx₀
      have h2 := hsupp x₀ hx₀
      rw [hcw, hc, neg_one_smul, inner_neg_right] at h2
      linarith
  · exfalso
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hwne)
    let ε : ℝ := ‖w‖ ^ 2 / 2
    have hε : 0 < ε := half_pos hw_pos
    let v : EuclideanSpace ℝ (Fin n) := -w + ε • ν
    have hgrad_ne : 0 < ‖∇ Φ z‖ := norm_pos_iff.mpr (mt TauCeti.gradient_eq_zero_iff.mp (hΦne z hz))
    have hderiv_neg : fderiv ℝ Φ z v < 0 := by
      rw [← inner_gradient_left]
      have hgrad_eq : ∇ Φ z = -(‖∇ Φ z‖ • ν) := by
        dsimp [ν]
        rw [inwardNormal_apply, smul_neg, neg_neg, smul_smul, mul_inv_cancel₀ hgrad_ne.ne',
          one_smul]
      have hνw : ⟪ν, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwν
      rw [hgrad_eq, inner_neg_left, inner_smul_left, RCLike.conj_to_real, inner_add_right,
        inner_neg_right, inner_smul_right, hνw, neg_zero, zero_add,
        real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
      nlinarith
    have hev := eventually_lt_zero_of_fderiv_neg hΦcd hΦeq hz hderiv_neg
    obtain ⟨t, ht_lt, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
    have hsup := hsupp (z + t • v) (by rw [hΦlt]; exact ht_lt)
    rw [add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real] at hsup
    have hwe : ⟪w, e⟫_ℝ = ‖w‖ ^ 2 := by
      rw [show e = c • ν + w by simp [w], inner_add_right, inner_smul_right, hwν, mul_zero,
        zero_add, real_inner_self_eq_norm_sq]
    have hνe : ⟪ν, e⟫_ℝ ≤ 1 := by simpa [hν, he] using real_inner_le_norm ν e
    have hε_bd : ε * ⟪ν, e⟫_ℝ ≤ ε := mul_le_of_le_one_right hε.le hνe
    have hve : ⟪v, e⟫_ℝ < 0 := by
      rw [show v = -w + ε • ν from rfl, inner_add_left, inner_neg_left, inner_smul_left,
        RCLike.conj_to_real, hwe]
      dsimp [ε] at hε_bd ⊢
      linarith
    linarith [mul_neg_of_pos_of_neg ht_pos hve]

/-- Every frontier point of a bounded smooth convex domain satisfies the local exterior cone
condition `TauCeti.PDE.HasExteriorConeAt`. -/
theorem IsSmoothConvexDomain.forall_mem_frontier_exists_hasExteriorConeAt
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω) :
    ∀ ξ ∈ frontier Ω, ∃ ν κ ρ, HasExteriorConeAt Ω ξ ν κ ρ := by
  rcases hΩ with ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
  have hΩ' : IsSmoothConvexDomain Ω := ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
  intro ξ hξ
  refine ⟨-inwardNormal Φ ξ, 0, 1, ?_⟩
  rw [hasExteriorConeAt_iff]
  refine ⟨?_, zero_lt_one, zero_lt_one, fun x hx ↦ ?_⟩
  · rw [norm_neg, inwardNormal_norm_eq_one hΦne hξ]
  · rw [inner_neg_right, zero_mul, neg_nonpos]
    exact inwardNormal_inner_nonneg_of_mem_closure hΩ' hΦcd hΦlt hΦeq hξ hx.1

end SmoothConvexDomain

/-! ### Uniform reflection-inclusion on bounded smooth convex domains -/

section ReflectionInclusion

variable {n : ℕ}

/-- Minimum projection of `closure Ω` in direction `e`:
`sInf ((fun x ↦ ⟪x, e⟫_ℝ) '' closure Ω)`. -/
def infInner (Ω : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun x ↦ ⟪x, e⟫_ℝ) '' closure Ω)

/-- Unfolding equation for `TauCeti.PDE.infInner`. -/
theorem infInner_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) :
    infInner Ω e = sInf ((fun x ↦ ⟪x, e⟫_ℝ) '' closure Ω) := by rw [infInner]

/-- Open hyperplane cap `{x ∈ Ω | ⟪x, e⟫_ℝ < lam}`. -/
def cap (Ω : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | ⟪x, e⟫_ℝ < lam}

/-- Unfolding equation for `TauCeti.PDE.cap`. -/
theorem cap_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    cap Ω e lam = {x ∈ Ω | ⟪x, e⟫_ℝ < lam} := by ext x; rw [cap]

/-- Membership characterization for `TauCeti.PDE.cap`. -/
@[simp, grind =]
theorem mem_cap_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {e : EuclideanSpace ℝ (Fin n)}
    {lam : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cap Ω e lam ↔ x ∈ Ω ∧ ⟪x, e⟫_ℝ < lam := by rw [cap_def]; rfl

/-- Affine hyperplane reflection `x ↦ x + (2 * (lam - ⟪x, e⟫_ℝ)) • e`. -/
def reflectPlane (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + (2 * (lam - ⟪x, e⟫_ℝ)) • e

/-- Unfolding equation for `TauCeti.PDE.reflectPlane`. -/
theorem reflectPlane_def (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    reflectPlane e lam = fun x ↦ x + (2 * (lam - ⟪x, e⟫_ℝ)) • e := by
  ext x; rw [reflectPlane]

/-- Pointwise evaluation of `TauCeti.PDE.reflectPlane`. -/
@[simp, grind =]
theorem reflectPlane_apply (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    reflectPlane e lam x = x + (2 * (lam - ⟪x, e⟫_ℝ)) • e := by rw [reflectPlane]

private lemma isOpen_cap {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : IsOpen (cap Ω e lam) := by
  rw [cap_def]
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) :=
    Continuous.inner continuous_id continuous_const
  exact hΩ.inter (isOpen_lt hc continuous_const)

private lemma convex_cap {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : Convex ℝ (cap Ω e lam) := by
  rw [cap_def]
  change Convex ℝ (Ω ∩ {x : EuclideanSpace ℝ (Fin n) | ⟪x, e⟫_ℝ < lam})
  refine hΩ.inter fun x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hy
  · have hax : a * ⟪x, e⟫_ℝ < a * lam := mul_lt_mul_of_pos_left hx ha_pos
    have hby : b * ⟪y, e⟫_ℝ ≤ b * lam := mul_le_mul_of_nonneg_left hy.le hb
    have hsum : a * lam + b * lam = lam := by rw [← add_mul, hab, one_mul]
    linarith

private lemma inner_reflectPlane {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪reflectPlane e lam x, e⟫_ℝ = 2 * lam - ⟪x, e⟫_ℝ := by
  rw [reflectPlane_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one]
  ring

private lemma reflectPlane_eq_self_of_inner_eq (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ⟪x, e⟫_ℝ = lam) :
    reflectPlane e lam x = x := by
  rw [reflectPlane_apply, hx, sub_self, mul_zero, zero_smul, add_zero]

private lemma reflectLinear_norm_map {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ = ‖x‖ := by
  have hsq : ‖x - (2 * ⟪x, e⟫_ℝ) • e‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def reflectPlaneAffineIsometry {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
          invFun := fun x ↦ x - (2 * ⟪x, e⟫_ℝ) • e
          map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul]
            congr 2; ring
          left_inv := fun x ↦ by
            dsimp only
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              he, one_pow, mul_one,
              show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
              neg_smul, sub_neg_eq_add, sub_add_cancel]
          right_inv := fun x ↦ by
            dsimp only
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
              he, one_pow, mul_one,
              show 2 * (⟪x, e⟫_ℝ - 2 * ⟪x, e⟫_ℝ) = -(2 * ⟪x, e⟫_ℝ) by ring,
              neg_smul, sub_neg_eq_add, sub_add_cancel] }
      norm_map' := reflectLinear_norm_map he }
  L.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ ((2 * lam) • e))

private lemma reflectPlaneAffineIsometry_coe {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (lam : ℝ) : (reflectPlaneAffineIsometry he lam : _ → _) = reflectPlane e lam := by
  ext1 x
  simp only [reflectPlaneAffineIsometry, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_vaddConst, LinearIsometryEquiv.coe_toAffineIsometryEquiv, vadd_eq_add,
    reflectPlane_apply]
  change (x - (2 * ⟪x, e⟫_ℝ) • e) + (2 * lam) • e = x + (2 * (lam - ⟪x, e⟫_ℝ)) • e
  rw [mul_sub, sub_smul]
  abel

private lemma contDiff_reflectPlane (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    ContDiff ℝ 2 (reflectPlane e lam) := by
  rw [reflectPlane_def]
  have hinner : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) := by
    have hEq : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫_ℝ) = ⇑(innerSL ℝ e) := by
      ext x; exact (real_inner_comm x e).symm
    rw [hEq]
    exact (innerSL ℝ e).contDiff.of_le le_top
  have hid : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ x) :=
    contDiff_id.of_le le_top
  have hcoeff : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * (lam - ⟪x, e⟫_ℝ)) :=
    (contDiff_const (c := (2 : ℝ))).mul ((contDiff_const (c := lam)).sub hinner)
  exact hid.add (hcoeff.smul contDiff_const)

private lemma continuous_reflectPlane (e : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    Continuous (reflectPlane e lam) :=
  (contDiff_reflectPlane e lam).continuous

private lemma exists_mem_closure_inner_eq_infInner {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) (e : EuclideanSpace ℝ (Fin n)) :
    ∃ p ∈ closure Ω, ⟪p, e⟫_ℝ = infInner Ω e ∧ ∀ z ∈ closure Ω, infInner Ω e ≤ ⟪z, e⟫_ℝ := by
  have hc : Continuous fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪z, e⟫_ℝ :=
    Continuous.inner continuous_id continuous_const
  obtain ⟨p, hpcl, hpmin⟩ := hΩ.isCompact_closure.exists_isMinOn hΩ.nonempty.closure hc.continuousOn
  have hinf : infInner Ω e = ⟪p, e⟫_ℝ := by
    rw [infInner_def]
    refine le_antisymm (csInf_le (hΩ.isCompact_closure.image hc).bddBelow ⟨p, hpcl, rfl⟩)
      (le_csInf ⟨⟪p, e⟫_ℝ, p, hpcl, rfl⟩ ?_)
    rintro _ ⟨z, hzcl, rfl⟩; exact hpmin hzcl
  exact ⟨p, hpcl, hinf.symm, fun z hzcl ↦ hinf ▸ hpmin hzcl⟩

/-- **Uniform reflection-inclusion lemma on bounded smooth convex domains.**
For any `IsSmoothConvexDomain Ω`, there exists `ε₀ > 0` such that for every unit vector `e` and
every `lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀)`, the reflection `reflectPlane e lam`
maps `cap Ω e lam` into `Ω`. -/
theorem exists_reflection_subset_of_isSmoothConvexDomain
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω) :
    ∃ ε₀ > 0, ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ∀ x ∈ cap Ω e lam, reflectPlane e lam x ∈ Ω := by
  rcases hΩ with ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
  have hΩ' : IsSmoothConvexDomain Ω := ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
  by_contra hbad
  push Not at hbad
  have hchoice : ∀ k : ℕ, ∃ e : EuclideanSpace ℝ (Fin n), ∃ lam : ℝ, ∃ x : EuclideanSpace ℝ (Fin n),
      ‖e‖ = 1 ∧ lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 1 / ((k : ℝ) + 1)) ∧
        x ∈ cap Ω e lam ∧ reflectPlane e lam x ∉ Ω := fun k ↦ by
    obtain ⟨e, he, lam, hlam, x, hx, hnout⟩ := hbad (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨e, lam, x, he, hlam, hx, hnout⟩
  choose e lam x he hlam hx hnout using hchoice
  choose p hpcl hp_eq hp_min using fun k : ℕ ↦ exists_mem_closure_inner_eq_infInner hΩ' (e k)
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    Metric.sphere 0 1 ×ˢ closure Ω ×ˢ closure Ω
  have hKc : IsCompact K :=
    (isCompact_sphere 0 1).prod (hΩ'.isCompact_closure.prod hΩ'.isCompact_closure)
  have hmemK : ∀ k : ℕ, (e k, x k, p k) ∈ K := fun k ↦
    ⟨by simpa [Metric.mem_sphere, dist_zero_right] using he k,
      subset_closure (mem_cap_iff.mp (hx k)).1, hpcl k⟩
  obtain ⟨⟨e₀, x₀, p₀⟩, hmem₀, φ, hφ, htend⟩ := hKc.tendsto_subseq hmemK
  have he₀ : ‖e₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hmem₀.1
  have htend_e : Tendsto (e ∘ φ) atTop (𝓝 e₀) := (continuous_fst.tendsto _).comp htend
  have htend_x : Tendsto (x ∘ φ) atTop (𝓝 x₀) :=
    (continuous_fst.comp continuous_snd).tendsto _ |>.comp htend
  have htend_p : Tendsto (p ∘ φ) atTop (𝓝 p₀) :=
    (continuous_snd.comp continuous_snd).tendsto _ |>.comp htend
  let t : ℕ → ℝ := fun k ↦ 2 * (lam k - ⟪x k, e k⟫_ℝ)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by linarith [(mem_cap_iff.mp (hx k)).2]
  have ht_bound : ∀ k, t k ≤ 2 / ((k : ℝ) + 1) := fun k ↦ by
    have h1 := hp_min k (x k) (subset_closure (mem_cap_iff.mp (hx k)).1)
    have h2 := (hlam k).2
    dsimp [t]
    calc 2 * (lam k - ⟪x k, e k⟫_ℝ) ≤ 2 * (1 / ((k : ℝ) + 1)) := by linarith
      _ = 2 / ((k : ℝ) + 1) := mul_one_div _ _
  have ht_zero : Tendsto (t ∘ φ) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos (φ k)).le) (fun k ↦ ht_bound (φ k))
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop |>.atTop_add tendsto_const_nhds))
  have htend_y : Tendsto (fun k ↦ reflectPlane (e (φ k)) (lam (φ k)) (x (φ k))) atTop (𝓝 x₀) := by
    have heq : (fun k ↦ reflectPlane (e (φ k)) (lam (φ k)) (x (φ k))) =
        fun k ↦ x (φ k) + t (φ k) • e (φ k) := by ext k; simp [reflectPlane_apply, t]
    rw [heq]; simpa using htend_x.add (ht_zero.smul htend_e)
  have hx₀_not : x₀ ∉ Ω := fun hmem ↦
    let ⟨k, hk⟩ := (htend_y.eventually (hΩo.mem_nhds hmem)).exists; hnout (φ k) hk
  have hx₀_fr : x₀ ∈ frontier Ω := by rw [hΩo.frontier_eq]; exact ⟨hmem₀.2.1, hx₀_not⟩
  have hinner_diff_zero : Tendsto (fun k ↦ ⟪x (φ k) - p (φ k), e (φ k)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ ?_) (fun k ↦ ?_)
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop |>.atTop_add tendsto_const_nhds) :
        Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0))
    · rw [inner_sub_left, sub_nonneg, hp_eq (φ k)]
      exact hp_min (φ k) (x (φ k)) (subset_closure (mem_cap_iff.mp (hx (φ k))).1)
    · rw [inner_sub_left, hp_eq (φ k)]
      linarith [(mem_cap_iff.mp (hx (φ k))).2, (hlam (φ k)).2]
  have hx₀p₀ : ⟪x₀ - p₀, e₀⟫_ℝ = 0 :=
    tendsto_nhds_unique ((htend_x.sub htend_p).inner htend_e) hinner_diff_zero
  have hsupp : ∀ z ∈ Ω, 0 ≤ ⟪z - x₀, e₀⟫_ℝ := fun z hz ↦ by
    have hlim : 0 ≤ ⟪z - p₀, e₀⟫_ℝ :=
      ge_of_tendsto ((tendsto_const_nhds.sub htend_p).inner htend_e)
        (Eventually.of_forall fun k ↦ by
          dsimp only [Function.comp_apply]
          rw [inner_sub_left, sub_nonneg, hp_eq (φ k)]
          exact hp_min (φ k) z (subset_closure hz))
    have hid : ⟪z - x₀, e₀⟫_ℝ = ⟪z - p₀, e₀⟫_ℝ - ⟪x₀ - p₀, e₀⟫_ℝ := by
      rw [← inner_sub_left]; congr 1; abel
    linarith
  have he₀_eq : e₀ = inwardNormal Φ x₀ :=
    eq_inwardNormal_of_forall_mem_inner_nonneg hΩ' hΦcd hΦlt hΦeq hΦne hx₀_fr he₀ hsupp
  have hmvt : ∀ k, ∃ s ∈ Set.Ioo (0 : ℝ) (t k),
      0 < fderiv ℝ Φ (x k + s • e k) (e k) := fun k ↦ by
    let g : ℝ → ℝ := fun s ↦ Φ (x k + s • e k)
    have hg_deriv : ∀ s, HasDerivAt g (fderiv ℝ Φ (x k + s • e k) (e k)) s :=
      fun s ↦ hasDerivAt_comp_line hΦcd (x k) (e k) s
    obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ fderiv ℝ Φ (x k + s • e k) (e k)) (ht_pos k)
      (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hg_deriv s)
    refine ⟨s, hs, ?_⟩
    rw [hslope]
    have hFx : Φ (x k) < 0 := by
      have hmem : x k ∈ Ω := (mem_cap_iff.mp (hx k)).1
      rwa [hΦlt] at hmem
    have hFy : 0 ≤ Φ (x k + t k • e k) := by
      by_contra hlt; apply hnout k; rw [hΦlt]
      simpa [reflectPlane_apply, t] using not_le.mp hlt
    dsimp [g]; rw [zero_smul, add_zero, sub_zero]
    exact div_pos (sub_pos.mpr (hFx.trans_le hFy)) (ht_pos k)
  choose s hs_mem hs_pos using hmvt
  have hs_zero : Tendsto (s ∘ φ) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (hs_mem (φ k)).1.le) (fun k ↦ (hs_mem (φ k)).2.le) ht_zero
  have htend_deriv : Tendsto (fun k ↦ ⟪∇ Φ (x (φ k) + s (φ k) • e (φ k)), e (φ k)⟫_ℝ)
      atTop (𝓝 ⟪∇ Φ x₀, e₀⟫_ℝ) :=
    (((hΦcd.continuous_gradient (by simp)).tendsto x₀).comp
      (by simpa using htend_x.add (hs_zero.smul htend_e))).inner htend_e
  have hnonneg : 0 ≤ ⟪∇ Φ x₀, e₀⟫_ℝ :=
    ge_of_tendsto htend_deriv (Eventually.of_forall fun k ↦ by
      rw [inner_gradient_left]; exact (hs_pos (φ k)).le)
  have hgrad_ne : 0 < ‖∇ Φ x₀‖ :=
    norm_pos_iff.mpr (mt TauCeti.gradient_eq_zero_iff.mp (hΦne x₀ hx₀_fr))
  have hneg : ⟪∇ Φ x₀, e₀⟫_ℝ = -‖∇ Φ x₀‖ := by
    rw [he₀_eq, inwardNormal_apply, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hgrad_ne.ne']
  linarith

end ReflectionInclusion

/-! ### Small-measure maximum principle via ABP -/

section SmallMeasureABP

private lemma laplacian_eq_sum_one_mul_fderiv_fderiv {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
      fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = Δ v y := by
  have h1 (i : Fin n) : ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
      fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    simp [Matrix.one_apply]
  simp_rw [h1]
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (EuclideanSpace.basisFun (Fin n) ℝ)) y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply]
  simp [EuclideanSpace.basisFun_apply]

private lemma matrix_one_posDef (n : ℕ) : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef :=
  ⟨Matrix.isHermitian_one, fun x hx ↦ Finsupp.sum_pos (fun i hi ↦ by
    have hxi : x i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hsum : (x.sum fun j xj ↦ star (x i) * (1 : Matrix (Fin n) (Fin n) ℝ) i j * xj) =
        x i * x i := by
      rw [Finsupp.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (fun _ ↦ by simp)]
      simp
    rw [hsum]
    exact mul_self_pos.mpr hxi) hx⟩

/-- **Small-measure maximum principle via ABP.** For `n ≥ 1`, `L ≥ 0`, and `D_diam > 0`, there
exists `δ_meas > 0` such that any `w ∈ C²(U) ∩ C(closure U)` on a bounded open set `U ⊆ ℝⁿ` with
`diam U ≤ D_diam`, `volume U < ENNReal.ofReal δ_meas`, `0 ≤ w` on `frontier U`, and
`-Δ w ≥ -L * |w|` on `U` satisfies `0 ≤ w` on `U`. -/
theorem nonneg_of_laplacian_eq_mul_of_measure_lt {n : ℕ} [NeZero n] {L D_diam : ℝ}
    (hL : 0 ≤ L) (hD : 0 < D_diam) :
    ∃ δ_meas > 0, ∀ {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U → Bornology.IsBounded U →
      Metric.diam U ≤ D_diam → volume U < ENNReal.ofReal δ_meas →
      ∀ {w : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn w (closure U) → ContDiffOn ℝ 2 w U →
        (∀ x ∈ frontier U, 0 ≤ w x) → (∀ x ∈ U, -L * |w x| ≤ -Δ w x) →
        ∀ x ∈ U, 0 ≤ w x := by
  let ω_n : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hω_n : 0 < ω_n :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let c : ℝ := (n : ℝ) * ω_n ^ ((n : ℝ)⁻¹)
  have hc_pos : 0 < c := by positivity
  let r : ℝ := c / (2 * (D_diam * L + 1))
  have hr_pos : 0 < r := div_pos hc_pos (by positivity)
  let δ_meas : ℝ := r ^ n
  have hδ_pos : 0 < δ_meas := pow_pos hr_pos n
  refine ⟨δ_meas, hδ_pos, fun {U} hUo hUb hUdiam hUvol {w} hw_cont hw_cd hw_fr hw_pde x hxU ↦ ?_⟩
  by_contra hneg
  push Not at hneg
  let U' : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ U | w z < 0}
  have hU'_sub : U' ⊆ U := fun _ hz ↦ hz.1
  have hU'_open : IsOpen U' :=
    (hw_cont.mono subset_closure).isOpen_inter_preimage hUo isOpen_Iio
  have hU'_bdd : Bornology.IsBounded U' := hUb.subset hU'_sub
  have hU'_comp : IsCompact (closure U') := hU'_bdd.isCompact_closure
  have hxU' : x ∈ U' := ⟨hxU, hneg⟩
  let v : EuclideanSpace ℝ (Fin n) → ℝ := -w
  have hv_cont : ContinuousOn v (closure U') := (hw_cont.mono (closure_mono hU'_sub)).neg
  obtain ⟨x₀, hx₀cl, hx₀max⟩ :=
    hU'_comp.exists_isMaxOn ⟨x, subset_closure hxU'⟩ hv_cont
  let M : ℝ := v x₀
  have hM_pos : 0 < M := by
    have hvx : 0 < v x := neg_pos.mpr hneg
    exact hvx.trans_le (hx₀max (subset_closure hxU'))
  have hv_fr : ∀ z ∈ frontier U', v z ≤ 0 := fun z hz ↦ by
    have hzcl : z ∈ closure U := closure_mono hU'_sub hz.1
    have hznot : z ∉ U' := by rw [hU'_open.frontier_eq] at hz; exact hz.2
    by_cases hzU : z ∈ U
    · have hwz : 0 ≤ w z := by
        by_contra hlt
        exact hznot ⟨hzU, not_le.mp hlt⟩
      simpa [v] using hwz
    · have hzfr : z ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨hzcl, hzU⟩
      simpa [v] using hw_fr z hzfr
  have hx₀U' : x₀ ∈ U' := by
    by_contra hx₀not
    have hx₀fr : x₀ ∈ frontier U' := by rw [hU'_open.frontier_eq]; exact ⟨hx₀cl, hx₀not⟩
    linarith [hv_fr x₀ hx₀fr]
  have hU'_vol_lt : volume U' < ENNReal.ofReal δ_meas := (measure_mono hU'_sub).trans_lt hUvol
  have hΓ_fin : volume (upperContactSet v U') ≠ ⊤ :=
    ((measure_mono upperContactSet_subset).trans hU'_vol_lt.le).trans_lt ENNReal.ofReal_lt_top
      |>.ne
  have : IsFiniteMeasure (volume.restrict (upperContactSet v U')) :=
    isFiniteMeasure_restrict.mpr hΓ_fin
  let a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ 1
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ -(L * M)
  have hF_negPart (y : EuclideanSpace ℝ (Fin n)) : (F y)⁻ = L * M := by
    rw [negPart_def, neg_neg, max_eq_left (mul_nonneg hL hM_pos.le)]
  have hmemLp : MemLp (fun y ↦ (F y)⁻ / (a y).det ^ (Fintype.card (Fin n) : ℝ)⁻¹)
      (Fintype.card (Fin n)) (volume.restrict (upperContactSet v U')) := by
    simp only [a, Matrix.det_one, Real.one_rpow, div_one, hF_negPart]
    exact memLp_const (L * M)
  have habp := le_add_mul_eLpNorm_negPart_div_det_rpow (ι := Fin n) (x := x₀) (m := 0)
    hU'_bdd hU'_open (hw_cont.mono (closure_mono hU'_sub)).neg (hw_cd.mono hU'_sub).neg
    (fun _ _ ↦ matrix_one_posDef n) (fun y hy ↦ by
      have hyU' : y ∈ U' := upperContactSet_subset hy
      have hyU : y ∈ U := hU'_sub hyU'
      rw [laplacian_eq_sum_one_mul_fderiv_fderiv v y]
      have hΔv : Δ v y = -Δ w y := by
        rw [show v = -w from rfl, congrFun laplacian_neg y, Pi.neg_apply]
      have hvy_abs : |w y| ≤ M := by
        rw [abs_of_neg hyU'.2]
        exact hx₀max (subset_closure hyU')
      have h1 : -L * |w y| ≤ -Δ w y := hw_pde y hyU
      have h2 : L * |w y| ≤ L * M := mul_le_mul_of_nonneg_left hvy_abs hL
      have h3 : F y = -(L * M) := rfl
      rw [hΔv, h3]
      linarith)
    hmemLp hv_fr hx₀U'
  simp only [zero_add, Fintype.card_fin, Matrix.det_one, Real.one_rpow, div_one,
    hF_negPart] at habp
  have hnorm_le :
      (eLpNorm (fun _ : EuclideanSpace ℝ (Fin n) ↦ L * M) n
        (volume.restrict (upperContactSet v U'))).toReal ≤ L * M * r := by
    have hconst := eLpNorm_const' (L * M) (p := (n : ℝ≥0∞))
      (μ := volume.restrict (upperContactSet v U'))
      (by exact_mod_cast (NeZero.pos n).ne') (ENNReal.natCast_ne_top n)
    rw [hconst]
    simp only [Measure.restrict_apply_univ, Real.eNorm_eq_ofReal (mul_nonneg hL hM_pos.le)]
    have hvol_le : volume (upperContactSet v U') ≤ ENNReal.ofReal δ_meas :=
      (measure_mono upperContactSet_subset).trans hU'_vol_lt.le
    have hvol_real : (volume (upperContactSet v U')).toReal ^ (1 / (n : ℝ)) ≤ r := by
      have h1 : (volume (upperContactSet v U')).toReal ≤ δ_meas :=
        (ENNReal.toReal_le_of_le_ofReal hδ_pos.le hvol_le)
      rw [one_div]
      calc (volume (upperContactSet v U')).toReal ^ (n : ℝ)⁻¹
          ≤ δ_meas ^ (n : ℝ)⁻¹ :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg h1 (by positivity)
        _ = (r ^ n) ^ (n : ℝ)⁻¹ := rfl
        _ = r := Real.pow_rpow_inv_natCast hr_pos.le (NeZero.ne n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hL hM_pos.le),
      ← ENNReal.toReal_rpow]
    simp only [ENNReal.toReal_natCast]
    exact mul_le_mul_of_nonneg_left hvol_real (mul_nonneg hL hM_pos.le)
  have hdiam_le : Metric.diam U' ≤ D_diam := (Metric.diam_mono hU'_sub hUb).trans hUdiam
  have hbound : M ≤ D_diam / c * (L * M * r) := by
    refine habp.trans ?_
    change Metric.diam U' / c * _ ≤ _
    exact mul_le_mul (div_le_div_of_nonneg_right hdiam_le hc_pos.le) hnorm_le
      ENNReal.toReal_nonneg (div_nonneg hD.le hc_pos.le)
  have hfactor : D_diam / c * (L * r) = (D_diam * L) / (2 * (D_diam * L + 1)) := by
    simp only [r]
    field_simp [hc_pos.ne']
  have hlt1 : (D_diam * L) / (2 * (D_diam * L + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith [mul_nonneg hD.le hL]
  have hM_lt : M < M := by
    calc M ≤ D_diam / c * (L * M * r) := hbound
      _ = (D_diam / c * (L * r)) * M := by ring
      _ = ((D_diam * L) / (2 * (D_diam * L + 1))) * M := by rw [hfactor]
      _ < 1 * M := mul_lt_mul_of_pos_right hlt1 hM_pos
      _ = M := one_mul M
  exact lt_irrefl M hM_lt

end SmallMeasureABP

/-! ### Moving-planes boundary $L^\infty$ estimate -/

section MovingPlanesEstimate

/-- The open boundary strip `{x ∈ Ω | Metric.infDist x (frontier Ω) < ρ}` of thickness `ρ`
around `frontier Ω`. -/
def boundaryStrip {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (ρ : ℝ) : Set E :=
  {x ∈ Ω | Metric.infDist x (frontier Ω) < ρ}

/-- Unfolding equation for `TauCeti.PDE.boundaryStrip`. -/
theorem boundaryStrip_def {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (ρ : ℝ) :
    boundaryStrip Ω ρ = {x ∈ Ω | Metric.infDist x (frontier Ω) < ρ} := by
  ext x; rw [boundaryStrip]

/-- Membership characterization for `TauCeti.PDE.boundaryStrip`. -/
@[simp, grind =]
theorem mem_boundaryStrip_iff {E : Type*} [PseudoMetricSpace E] {Ω : Set E} {ρ : ℝ} {x : E} :
    x ∈ boundaryStrip Ω ρ ↔ x ∈ Ω ∧ Metric.infDist x (frontier Ω) < ρ := by
  rw [boundaryStrip_def]; rfl

private lemma cap_subset {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {e : EuclideanSpace ℝ (Fin n)} {lam : ℝ} : cap Ω e lam ⊆ Ω := fun _ hx ↦ (mem_cap_iff.mp hx).1

private lemma infInner_lt_inner_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConvexDomain Ω) {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : infInner Ω e < ⟪x, e⟫_ℝ := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ.isOpen x hx
  let y : EuclideanSpace ℝ (Fin n) := x - (r / 2) • e
  have hy : y ∈ Ω := hrΩ (by
    rw [Metric.mem_ball, dist_eq_norm, show y - x = -((r / 2) • e) by simp [y],
      norm_neg, norm_smul, Real.norm_of_nonneg (half_pos hr).le, he, mul_one]
    linarith)
  obtain ⟨_, _, _, hmin⟩ := exists_mem_closure_inner_eq_infInner hΩ e
  have hy_le : infInner Ω e ≤ ⟪y, e⟫_ℝ := hmin y (subset_closure hy)
  rw [show y = x - (r / 2) • e from rfl, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, he, one_pow, mul_one] at hy_le
  linarith

private lemma moving_planes_cap_pos {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hrefl : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ∀ x ∈ cap Ω e lam, reflectPlane e lam x ∈ Ω)
    {f : ℝ → ℝ} (hf : LocallyLipschitz f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hu_pde : ∀ x ∈ Ω, -Δ u x = f (u x)) (hu_fr : ∀ x ∈ frontier Ω, u x = 0) :
    ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 3 * ε₀ / 4) →
        ∀ x ∈ cap Ω e lam, u x < u (reflectPlane e lam x) := by
  have hu_nonneg : ∀ x ∈ closure Ω, 0 ≤ u x := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact (hu_pos x hxΩ).le
    · rw [hu_fr x (by rw [hΩ.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩)]
  obtain ⟨x_max, _, hx_max⟩ := hΩ.isCompact_closure.exists_isMaxOn hΩ.nonempty.closure hu_cont
  let M_u : ℝ := u x_max
  have hu_mem_Icc : ∀ x ∈ closure Ω, u x ∈ Set.Icc 0 M_u :=
    fun x hx ↦ ⟨hu_nonneg x hx, hx_max hx⟩
  obtain ⟨L, hL⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hf.locallyLipschitzOn
  let w : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun e lam z ↦ u (reflectPlane e lam z) - u z
  have hw_refl_cl : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ∀ z ∈ closure (cap Ω e lam), reflectPlane e lam z ∈ closure Ω := fun e he lam hlam z hz ↦
    (image_closure_subset_closure_image (continuous_reflectPlane e lam)).trans
      (closure_mono fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hrefl he hlam y hy) ⟨z, hz, rfl⟩
  have hw_cont : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ContinuousOn (w e lam) (closure (cap Ω e lam)) := fun e he lam hlam ↦
    (hu_cont.comp (continuous_reflectPlane e lam).continuousOn
      (hw_refl_cl he hlam)).sub (hu_cont.mono (closure_mono cap_subset))
  have hw_cd : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ContDiffOn ℝ 2 (w e lam) (cap Ω e lam) := fun e he lam hlam ↦
    (hu_cd.comp (contDiff_reflectPlane e lam).contDiffOn fun z hz ↦ hrefl he hlam z hz).sub
      (hu_cd.mono cap_subset)
  have hw_fr : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ∀ z ∈ frontier (cap Ω e lam), 0 ≤ w e lam z := fun e he lam hlam z hz ↦ by
    have hzcl : z ∈ closure (cap Ω e lam) := hz.1
    have hznot : z ∉ cap Ω e lam := by
      rw [(isOpen_cap hΩ.isOpen e lam).frontier_eq] at hz; exact hz.2
    by_cases hzΩ : z ∈ Ω
    · have hge : lam ≤ ⟪z, e⟫_ℝ := by
        by_contra hlt; exact hznot (mem_cap_iff.mpr ⟨hzΩ, not_le.mp hlt⟩)
      have hle : ⟪z, e⟫_ℝ ≤ lam := closure_minimal (fun y hy ↦ (mem_cap_iff.mp hy).2.le)
        (isClosed_le (Continuous.inner continuous_id continuous_const) continuous_const) hzcl
      dsimp [w]; rw [reflectPlane_eq_self_of_inner_eq e lam (le_antisymm hle hge), sub_self]
    · have hzfr : z ∈ frontier Ω := by
        rw [hΩ.isOpen.frontier_eq]; exact ⟨closure_mono cap_subset hzcl, hzΩ⟩
      dsimp [w]; rw [hu_fr z hzfr, sub_zero]
      exact hu_nonneg _ (hw_refl_cl he hlam z hzcl)
  have hw_pde : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) →
        ∀ z ∈ cap Ω e lam, |Δ (w e lam) z| ≤ (L : ℝ) * |w e lam z| := fun e he lam hlam z hz ↦ by
    have h1 : ContDiffAt ℝ 2 (u ∘ reflectPlane e lam) z :=
      (hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (hrefl he hlam z hz))).comp z
        (contDiff_reflectPlane e lam).contDiffAt
    have h2 : ContDiffAt ℝ 2 u z := hu_cd.contDiffAt (hΩ.isOpen.mem_nhds (cap_subset hz))
    have hsub : Δ (w e lam) z = Δ (u ∘ reflectPlane e lam) z - Δ u z := h1.laplacian_sub h2
    have hiso : Δ (u ∘ reflectPlane e lam) z = Δ u (reflectPlane e lam z) := by
      rw [← reflectPlaneAffineIsometry_coe he lam]
      exact congrFun (TauCeti.laplacian_comp_affineIsometryEquiv_right
        (reflectPlaneAffineIsometry he lam) u) z
    rw [hsub, hiso]
    have hdiff_eq : |Δ u (reflectPlane e lam z) - Δ u z| =
        |f (u (reflectPlane e lam z)) - f (u z)| := by
      rw [← abs_neg, neg_sub]
      congr 1
      have hA := hu_pde _ (hrefl he hlam z hz)
      have hB := hu_pde z (cap_subset hz)
      linarith
    rw [hdiff_eq]
    simpa [Real.dist_eq, w] using hL.dist_le_mul (u (reflectPlane e lam z))
      (hu_mem_Icc _ (subset_closure (hrefl he hlam z hz)))
      (u z) (hu_mem_Icc _ (subset_closure (cap_subset hz)))
  -- Strong minimum principle: nonnegativity on `cap Ω e lam` implies strict positivity
  -- whenever `lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 3 * ε₀ / 4)`.
  have hw_strict : ∀ ⦃e : EuclideanSpace ℝ (Fin n)⦄, ‖e‖ = 1 →
      ∀ ⦃lam : ℝ⦄, lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 3 * ε₀ / 4) →
        (∀ z ∈ cap Ω e lam, 0 ≤ w e lam z) →
        ∀ z ∈ cap Ω e lam, 0 < w e lam z := by
    intro e he lam hlam hnonneg z₀ hz₀
    rcases (hnonneg z₀ hz₀).eq_or_lt with hz₀_eq | hz₀_pos
    · exfalso
      have hlam_full : lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) :=
        ⟨hlam.1, hlam.2.trans (by linarith)⟩
      have hconst := TauCeti.eqOn_const_of_laplacian_add_fderiv_le_mul_of_isMinOn
        (u := w e lam) (b := 0) (c := fun _ ↦ (L : ℝ)) (U := cap Ω e lam) (a := z₀)
        (isOpen_cap hΩ.isOpen e lam) hz₀ (convex_cap hΩ.convex e lam).isPreconnected
        (fun z hz ↦ (hw_cd he hlam_full z hz).contDiffAt
          ((isOpen_cap hΩ.isOpen e lam).mem_nhds hz))
        (fun _ _ ↦ NNReal.coe_nonneg L)
        (fun _ _ ↦ isBoundedUnder_const)
        (fun _ _ ↦ by simpa using isBoundedUnder_const (a := (0 : ℝ)))
        (fun z hz ↦ by
          simp only [Pi.zero_apply, map_zero, add_zero]
          have h1 := (le_abs_self (Δ (w e lam) z)).trans (hw_pde he hlam_full z hz)
          rwa [abs_of_nonneg (hnonneg z hz)] at h1)
        (hz₀_eq.symm.le) (fun z hz ↦ hz₀_eq.symm ▸ hnonneg z hz)
      have hconst_cl : EqOn (w e lam) (Function.const _ (w e lam z₀))
          (closure (cap Ω e lam)) :=
        hconst.of_subset_closure (hw_cont he hlam_full) continuousOn_const subset_closure Subset.rfl
      obtain ⟨p, hpcl, hp_eq, hp_min⟩ := exists_mem_closure_inner_eq_infInner hΩ e
      have hp_fr : p ∈ frontier Ω := by
        rw [hΩ.isOpen.frontier_eq]
        exact ⟨hpcl, fun hpΩ ↦ (infInner_lt_inner_of_mem hΩ he hpΩ).ne hp_eq.symm⟩
      rcases hΩ with ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
      have hΩ' : IsSmoothConvexDomain Ω :=
        ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
      have he_eq : e = inwardNormal Φ p :=
        eq_inwardNormal_of_forall_mem_inner_nonneg hΩ' hΦcd hΦlt hΦeq hΦne hp_fr he
          fun z hz ↦ by rw [inner_sub_left, sub_nonneg, hp_eq]; exact hp_min z (subset_closure hz)
      have hgrad_ne : 0 < ‖∇ Φ p‖ :=
        norm_pos_iff.mpr (mt TauCeti.gradient_eq_zero_iff.mp (hΦne p hp_fr))
      have hderiv_neg : fderiv ℝ Φ p e < 0 := by
        rw [← inner_gradient_left, he_eq, inwardNormal_apply, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp [hgrad_ne.ne']
        linarith
      have hev := eventually_lt_zero_of_fderiv_neg hΦcd hΦeq hp_fr hderiv_neg
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨s₁, hs₁, hs₁_mem⟩ := hev
      have hp_cap_cl : p ∈ closure (cap Ω e lam) := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let s := min (s₁ / 2) (min (η / 2) ((lam - infInner Ω e) / 2))
        have hs_pos : 0 < s := lt_min (half_pos hs₁)
          (lt_min (half_pos hη) (half_pos (sub_pos.mpr hlam.1)))
        have hs_s₁ : dist s 0 < s₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hs₁)
        have hs_inner : ⟪p + s • e, e⟫_ℝ < lam := by
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, he, one_pow, mul_one, hp_eq]
          have : s ≤ (lam - infInner Ω e) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith [hlam.1]
        refine ⟨p + s • e, mem_cap_iff.mpr ⟨by rw [hΦlt]; exact hs₁_mem hs_s₁ hs_pos, hs_inner⟩,
          ?_⟩
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hs_pos.le, he, mul_one]
        exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hη)
      let s := min (s₁ / 2) (min ((lam - infInner Ω e) / 2) (ε₀ / 4))
      have hs_pos : 0 < s := lt_min (half_pos hs₁)
        (lt_min (half_pos (sub_pos.mpr hlam.1)) (by positivity))
      have hs_s₁ : dist s 0 < s₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hs₁)
      let μ := lam + s / 2
      have hμ_mem : μ ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) := by
        have hs_ε : s ≤ ε₀ / 4 := (min_le_right _ _).trans (min_le_right _ _)
        exact ⟨by dsimp [μ]; linarith [hlam.1], by dsimp [μ]; linarith [hlam.2]⟩
      have hq_cap : p + s • e ∈ cap Ω e μ := by
        refine mem_cap_iff.mpr ⟨by rw [hΦlt]; exact hs₁_mem hs_s₁ hs_pos, ?_⟩
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
          real_inner_self_eq_norm_sq, he, one_pow, mul_one, hp_eq]
        have hs_lam : s ≤ (lam - infInner Ω e) / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [μ]; linarith [hlam.1]
      have hrefl_p_mem : reflectPlane e lam p ∈ Ω := by
        have hEq : reflectPlane e μ (p + s • e) = reflectPlane e lam p := by
          rw [reflectPlane_apply, reflectPlane_apply, inner_add_left, inner_smul_left,
            RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow, mul_one, hp_eq]
          simp only [μ]
          rw [show (2 * (lam + s / 2 - (infInner Ω e + s))) • e =
              (-s + 2 * (lam - infInner Ω e)) • e by congr 1; ring,
            add_smul, neg_smul, add_assoc]
          abel
        exact hEq ▸ hrefl he hμ_mem (p + s • e) hq_cap
      have hw_p : w e lam p = 0 := by simpa [← hz₀_eq] using hconst_cl hp_cap_cl
      dsimp [w] at hw_p
      rw [hu_fr p hp_fr, sub_zero] at hw_p
      exact (hu_pos _ hrefl_p_mem).ne' hw_p
    · exact hz₀_pos
  -- Continuity method in `lam` for a fixed unit vector `e`.
  let D_diam := Metric.diam Ω + 1
  have hD_pos : 0 < D_diam := by linarith [Metric.diam_nonneg (s := Ω)]
  obtain ⟨δ_meas, hδ_pos, hABP⟩ := nonneg_of_laplacian_eq_mul_of_measure_lt (n := n)
    (L := (L : ℝ)) (D_diam := D_diam) (NNReal.coe_nonneg L) hD_pos
  intro e he lam hlam z hz
  have hvol_Ω_lt : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top
  -- Step 1: start moving planes near `infInner Ω e`.
  have hcap_iInter : (⋂ k : ℕ, cap Ω e (infInner Ω e + 1 / ((k : ℝ) + 1))) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (sub_pos.mpr (infInner_lt_inner_of_mem hΩ he (cap_subset (hy 0))))
    linarith [(mem_cap_iff.mp (hy k)).2]
  have hcap_tend : Tendsto (fun k : ℕ ↦ volume (cap Ω e (infInner Ω e + 1 / ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop
      (fun k : ℕ ↦ (isOpen_cap hΩ.isOpen e
        (infInner Ω e + 1 / ((k : ℝ) + 1))).measurableSet.nullMeasurableSet)
      (fun i j hij y hy ↦ mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, by
        have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        linarith [(mem_cap_iff.mp hy).2]⟩)
      ⟨0, ((measure_mono cap_subset).trans_lt hvol_Ω_lt).ne⟩
    rwa [hcap_iInter, measure_empty] at ht
  obtain ⟨k₀, hk₀⟩ := (hcap_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hδ_pos))).exists
  let η : ℝ := min (1 / ((k₀ : ℝ) + 1)) (3 * ε₀ / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_start : ∀ μ ∈ Set.Ioc (infInner Ω e) (infInner Ω e + η),
      ∀ y ∈ cap Ω e μ, 0 ≤ w e μ y := fun μ hμ y hy ↦ by
    have hη_le1 : η ≤ 1 / ((k₀ : ℝ) + 1) := min_le_left _ _
    have hη_le2 : η ≤ 3 * ε₀ / 4 := min_le_right _ _
    have hμ_full : μ ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) :=
      ⟨hμ.1, by linarith [hμ.2]⟩
    have hμ_le : μ ≤ infInner Ω e + 1 / ((k₀ : ℝ) + 1) := by linarith [hμ.2]
    have hsub : cap Ω e μ ⊆ cap Ω e (infInner Ω e + 1 / ((k₀ : ℝ) + 1)) :=
      fun z hz ↦ mem_cap_iff.mpr ⟨(mem_cap_iff.mp hz).1, (mem_cap_iff.mp hz).2.trans_le hμ_le⟩
    exact hABP (isOpen_cap hΩ.isOpen e μ) (hΩ.isBounded.subset cap_subset)
      ((Metric.diam_mono cap_subset hΩ.isBounded).trans (by linarith))
      ((measure_mono hsub).trans_lt hk₀)
      (hw_cont he hμ_full) (hw_cd he hμ_full) (hw_fr he hμ_full)
      (fun z hz ↦ by linarith [(abs_le.mp (hw_pde he hμ_full z hz)).2])
      y hy
  -- Step 2: extremal plane `λ̄` and push-past contradiction.
  let S : Set ℝ := {μ ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 3 * ε₀ / 4) |
    ∀ ν ∈ Set.Ioc (infInner Ω e) μ, ∀ y ∈ cap Ω e ν, 0 ≤ w e ν y}
  have hS_eta : infInner Ω e + η ∈ S :=
    ⟨⟨by linarith, by gcongr; exact min_le_right _ _⟩, fun ν hν ↦ hη_start ν hν⟩
  have hS_ne : S.Nonempty := ⟨infInner Ω e + η, hS_eta⟩
  have hS_bdd : BddAbove S := ⟨infInner Ω e + 3 * ε₀ / 4, fun _ hμ ↦ hμ.1.2⟩
  let lam_bar : ℝ := sSup S
  have hlam_bar_mem : lam_bar ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 3 * ε₀ / 4) :=
    ⟨(by linarith : infInner Ω e < infInner Ω e + η).trans_le (le_csSup hS_bdd hS_eta),
      csSup_le hS_ne fun _ hμ ↦ hμ.1.2⟩
  have hlam_bar_full : lam_bar ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) :=
    ⟨hlam_bar_mem.1, hlam_bar_mem.2.trans (by linarith)⟩
  have hw_bar_nonneg : ∀ y ∈ cap Ω e lam_bar, 0 ≤ w e lam_bar y := by
    intro y hy
    obtain ⟨μ, hμS, hμ_gt⟩ :=
      exists_lt_of_lt_csSup hS_ne (max_lt hlam_bar_mem.1 (mem_cap_iff.mp hy).2)
    have hμ_inf : infInner Ω e < μ := (le_max_left _ _).trans_lt hμ_gt
    have hμ_y : ⟪y, e⟫_ℝ < μ := (le_max_right _ _).trans_lt hμ_gt
    by_cases hμ_eq : μ = lam_bar
    · exact hμS.2 lam_bar ⟨hlam_bar_mem.1, hμ_eq.symm.le⟩ y hy
    · have hμ_lt_bar : μ < lam_bar := lt_of_le_of_ne (le_csSup hS_bdd hμS) hμ_eq
      have hμ_ge : ∀ ν ∈ Set.Ioo μ lam_bar, 0 ≤ w e ν y := fun ν hν ↦ by
        obtain ⟨μ', hμ'S, hμ'_gt⟩ := exists_lt_of_lt_csSup hS_ne hν.2
        exact hμ'S.2 ν ⟨hμ_inf.trans hν.1, hμ'_gt.le⟩ y
          (mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, hμ_y.trans hν.1⟩)
      have hseq : ∀ k : ℕ, ∃ ν ∈ Set.Ioo μ lam_bar, lam_bar - 1 / ((k : ℝ) + 1) < ν := fun k ↦
        ⟨max (μ + (lam_bar - μ) / 2) (lam_bar - 1 / ((k : ℝ) + 2)),
          ⟨lt_of_lt_of_le (by linarith [hμ_lt_bar]) (le_max_left _ _),
            max_lt (by linarith [hμ_lt_bar])
              (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity])⟩,
          lt_of_lt_of_le (by
            have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
              one_div_lt_one_div_of_lt (by positivity) (by linarith)
            linarith) (le_max_right _ _)⟩
      choose ν hν_mem hν_gt using hseq
      have hsub_tend : Tendsto (fun k : ℕ ↦ lam_bar - 1 / ((k : ℝ) + 1)) atTop (𝓝 lam_bar) := by
        simpa using (tendsto_const_nhds (x := lam_bar)).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hν_tend : Tendsto ν atTop (𝓝 lam_bar) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
          (fun k ↦ (hν_gt k).le) (fun k ↦ (hν_mem k).2.le)
      have hrefl_tend : Tendsto (fun k ↦ reflectPlane e (ν k) y) atTop
          (𝓝 (reflectPlane e lam_bar y)) := by
        simp_rw [reflectPlane_apply]
        exact tendsto_const_nhds.add
          ((tendsto_const_nhds.mul (hν_tend.sub tendsto_const_nhds)).smul tendsto_const_nhds)
      have hw_tend : Tendsto (fun k ↦ w e (ν k) y) atTop (𝓝 (w e lam_bar y)) := by
        have hu_cont_at : ContinuousWithinAt u (closure Ω) (reflectPlane e lam_bar y) :=
          hu_cont _ (hw_refl_cl he hlam_bar_full y (subset_closure hy))
        exact (hu_cont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
          _ hrefl_tend (Eventually.of_forall fun k ↦ subset_closure (hrefl he
            ⟨hμ_inf.trans (hν_mem k).1, (hν_mem k).2.le.trans hlam_bar_full.2⟩ y
            (mem_cap_iff.mpr ⟨(mem_cap_iff.mp hy).1, hμ_y.trans (hν_mem k).1⟩))))).sub
          tendsto_const_nhds
      exact ge_of_tendsto hw_tend (Eventually.of_forall fun k ↦ hμ_ge (ν k) (hν_mem k))
  have hw_bar_pos : ∀ y ∈ cap Ω e lam_bar, 0 < w e lam_bar y :=
    hw_strict he hlam_bar_mem hw_bar_nonneg
  by_cases hlam_lt : lam_bar < infInner Ω e + 3 * ε₀ / 4
  · exfalso
    have hcomp_ne : (cap Ω e lam_bar)ᶜ.Nonempty :=
      let ⟨y, hy⟩ := Set.nonempty_compl.mpr (ne_univ_of_isBounded hΩ.isBounded)
      ⟨y, fun hmem ↦ hy (cap_subset hmem)⟩
    let Km : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
      fun m ↦ {y ∈ closure Ω | 1 / ((m : ℝ) + 1) ≤ Metric.infDist y (cap Ω e lam_bar)ᶜ}
    have hKm_sub : ∀ m, Km m ⊆ cap Ω e lam_bar := fun m y hy ↦ by
      have hpos : 0 < Metric.infDist y (cap Ω e lam_bar)ᶜ := lt_of_lt_of_le (by positivity) hy.2
      by_contra hnot
      linarith [Metric.infDist_zero_of_mem (Set.mem_compl hnot : y ∈ (cap Ω e lam_bar)ᶜ)]
    have hKm_comp : ∀ m, IsCompact (Km m) := fun m ↦
      hΩ.isCompact_closure.of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const
          (Metric.continuous_infDist_pt (cap Ω e lam_bar)ᶜ))) (fun _ hy ↦ hy.1)
    have hdiff_iInter : (⋂ m : ℕ, (cap Ω e lam_bar \ Km m)) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      rw [Set.mem_iInter] at hy
      have hy_cap : y ∈ cap Ω e lam_bar := (hy 0).1
      have hpos : 0 < Metric.infDist y (cap Ω e lam_bar)ᶜ :=
        ((isOpen_cap hΩ.isOpen e lam_bar).isClosed_compl.notMem_iff_infDist_pos hcomp_ne).mp
          (by simpa using hy_cap)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      exact (hy m).2 ⟨subset_closure (cap_subset hy_cap), hm.le⟩
    have hdiff_tend : Tendsto (fun m : ℕ ↦ volume (cap Ω e lam_bar \ Km m)) atTop (𝓝 0) := by
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun m : ℕ ↦ ((isOpen_cap hΩ.isOpen e lam_bar).sdiff
          (hKm_comp m).isClosed).measurableSet.nullMeasurableSet)
        (fun i j hij ↦ Set.sdiff_subset_sdiff_right fun y hy ↦ ⟨hy.1,
          (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hij 1)).trans hy.2⟩)
        ⟨0, ((measure_mono Set.sdiff_subset).trans (measure_mono cap_subset) |>.trans_lt
          hvol_Ω_lt).ne⟩
      rwa [hdiff_iInter, measure_empty] at ht
    obtain ⟨m₀, hm₀⟩ :=
      (hdiff_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).exists
    let K := Km m₀
    have hK_sub : K ⊆ cap Ω e lam_bar := hKm_sub m₀
    have hK_comp : IsCompact K := hKm_comp m₀
    have hK_pos : ∃ δ₁ > 0, ∀ μ ∈ Set.Icc lam_bar (min (infInner Ω e + 3 * ε₀ / 4) (lam_bar + δ₁)),
        ∀ y ∈ K, 0 < w e μ y := by
      by_cases hKne : K.Nonempty
      · obtain ⟨y₀, hy₀K, hy₀min⟩ := hK_comp.exists_isMinOn hKne
          ((hw_cont he hlam_bar_full).mono (hK_sub.trans subset_closure))
        have hm_pos : 0 < w e lam_bar y₀ := hw_bar_pos y₀ (hK_sub hy₀K)
        have huc := hΩ.isCompact_closure.uniformContinuousOn_of_continuous hu_cont
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δu, hδu_pos, hδu⟩ := huc (w e lam_bar y₀ / 2) (half_pos hm_pos)
        refine ⟨δu / 3, by positivity, fun μ hμ y hy ↦ ?_⟩
        have hμ_full : μ ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) :=
          ⟨hlam_bar_mem.1.trans_le hμ.1, hμ.2.trans ((min_le_left _ _).trans (by linarith))⟩
        have hy_cap : y ∈ cap Ω e μ := mem_cap_iff.mpr
          ⟨(mem_cap_iff.mp (hK_sub hy)).1, (mem_cap_iff.mp (hK_sub hy)).2.trans_le hμ.1⟩
        have hdist : dist (reflectPlane e μ y) (reflectPlane e lam_bar y) < δu := by
          rw [dist_eq_norm, reflectPlane_apply, reflectPlane_apply,
            show (y + (2 * (μ - ⟪y, e⟫_ℝ)) • e) - (y + (2 * (lam_bar - ⟪y, e⟫_ℝ)) • e) =
              (2 * (μ - lam_bar)) • e by module,
            norm_smul, Real.norm_of_nonneg (by linarith [hμ.1]), he, mul_one]
          linarith [hμ.2.trans (min_le_right _ _)]
        have hclose := hδu (reflectPlane e μ y) (subset_closure (hrefl he hμ_full y hy_cap))
          (reflectPlane e lam_bar y) (subset_closure (hrefl he hlam_bar_full y (hK_sub hy))) hdist
        rw [Real.dist_eq, abs_lt] at hclose
        have hy_ge : w e lam_bar y₀ ≤ w e lam_bar y := hy₀min hy
        dsimp [w] at hy_ge ⊢
        linarith [hclose.1]
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        exact ⟨1, one_pos, fun _ _ y hy ↦ by simp [hKne] at hy⟩
    obtain ⟨δ₁, hδ₁_pos, hK_pos⟩ := hK_pos
    let H : Set (EuclideanSpace ℝ (Fin n)) := {y | ⟪y, e⟫_ℝ = lam_bar}
    have hH_vol : volume H = 0 := by
      let A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)) :=
        { carrier := H
          smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
            simp only [H, Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, inner_add_left,
              inner_smul_left, RCLike.conj_to_real, inner_sub_left] at hp₁ hp₂ hp₃ ⊢
            rw [hp₁, hp₂, sub_self, mul_zero, zero_add, hp₃] }
      have hAne : A ≠ ⊤ := fun htop ↦ by
        have hmem : (lam_bar + 1) • e ∈ (A : Set (EuclideanSpace ℝ (Fin n))) :=
          htop ▸ Set.mem_univ _
        change ⟪(lam_bar + 1) • e, e⟫_ℝ = lam_bar at hmem
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, he, one_pow,
          mul_one] at hmem
        linarith
      exact MeasureTheory.Measure.addHaar_affineSubspace volume A hAne
    have hstrip_iInter :
        (⋂ k : ℕ, (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar)) ⊆ H := by
      intro y hy
      rw [Set.mem_iInter] at hy
      have hy_ge : lam_bar ≤ ⟪y, e⟫_ℝ := by
        by_contra hlt
        exact (hy 0).2 (mem_cap_iff.mpr ⟨(mem_cap_iff.mp (hy 0).1).1, not_le.mp hlt⟩)
      have hy_le : ⟪y, e⟫_ℝ ≤ lam_bar := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        linarith [(mem_cap_iff.mp (hy k).1).2, hk]
      exact le_antisymm hy_le hy_ge
    have hstrip_tend :
        Tendsto (fun k : ℕ ↦ volume (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar))
          atTop (𝓝 0) := by
      have h0 : volume (⋂ k : ℕ, (cap Ω e (lam_bar + 1 / ((k : ℝ) + 1)) \ cap Ω e lam_bar)) = 0 :=
        measure_mono_null hstrip_iInter hH_vol
      have ht := MeasureTheory.tendsto_measure_iInter_atTop
        (fun k : ℕ ↦ ((isOpen_cap hΩ.isOpen e (lam_bar + 1 / ((k : ℝ) + 1))).measurableSet.diff
          (isOpen_cap hΩ.isOpen e lam_bar).measurableSet).nullMeasurableSet)
        (fun i j hij ↦ Set.sdiff_subset_sdiff_left fun y hy ↦ mem_cap_iff.mpr
          ⟨(mem_cap_iff.mp hy).1, (mem_cap_iff.mp hy).2.trans_le (by
            have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hij 1)
            linarith)⟩)
        ⟨0, ((measure_mono Set.sdiff_subset).trans (measure_mono cap_subset) |>.trans_lt
          hvol_Ω_lt).ne⟩
      rwa [h0] at ht
    obtain ⟨k₁, hk₁⟩ :=
      (hstrip_tend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ_pos)))).exists
    let δ := min δ₁ (min (1 / ((k₁ : ℝ) + 1)) (infInner Ω e + 3 * ε₀ / 4 - lam_bar))
    have hδ_step : 0 < δ := lt_min hδ₁_pos (lt_min (by positivity) (sub_pos.mpr hlam_lt))
    have hstep : lam_bar + δ ∈ S := by
      have hδ_top : δ ≤ infInner Ω e + 3 * ε₀ / 4 - lam_bar :=
        (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨⟨by linarith [hlam_bar_mem.1], by linarith⟩, fun ν hν y hy ↦ ?_⟩
      by_cases hν_le : ν ≤ lam_bar
      · by_cases hν_eq : ν = lam_bar
        · exact hν_eq ▸ hw_bar_nonneg y (hν_eq ▸ hy)
        · obtain ⟨μ', hμ'S, hμ'_gt⟩ := exists_lt_of_lt_csSup hS_ne (lt_of_le_of_ne hν_le hν_eq)
          exact hμ'S.2 ν ⟨hν.1, hμ'_gt.le⟩ y hy
      · have hν_gt : lam_bar < ν := not_le.mp hν_le
        have hν_full : ν ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) :=
          ⟨hν.1, hν.2.trans (by linarith)⟩
        have hν_k₁ : ν ≤ lam_bar + 1 / ((k₁ : ℝ) + 1) := by
          have : δ ≤ 1 / ((k₁ : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hν.2]
        have hν_K : ∀ z ∈ K, 0 < w e ν z := hK_pos ν
          ⟨hν_gt.le, le_min (hν.2.trans (by linarith))
            (hν.2.trans (by gcongr; exact min_le_left _ _))⟩
        by_cases hyK : y ∈ K
        · exact (hν_K y hyK).le
        · let U := cap Ω e ν \ K
          have hUo : IsOpen U := (isOpen_cap hΩ.isOpen e ν).sdiff hK_comp.isClosed
          have hUvol : volume U < ENNReal.ofReal δ_meas := by
            have hsub : U ⊆ (cap Ω e lam_bar \ K) ∪
                (cap Ω e (lam_bar + 1 / ((k₁ : ℝ) + 1)) \ cap Ω e lam_bar) := fun z hz ↦ by
              by_cases hzc : z ∈ cap Ω e lam_bar
              · exact Or.inl ⟨hzc, hz.2⟩
              · exact Or.inr ⟨mem_cap_iff.mpr ⟨(mem_cap_iff.mp hz.1).1,
                  (mem_cap_iff.mp hz.1).2.trans_le hν_k₁⟩, hzc⟩
            calc volume U
                ≤ volume (cap Ω e lam_bar \ K) +
                    volume (cap Ω e (lam_bar + 1 / ((k₁ : ℝ) + 1)) \ cap Ω e lam_bar) :=
                  (measure_mono hsub).trans (measure_union_le _ _)
              _ < ENNReal.ofReal (δ_meas / 2) + ENNReal.ofReal (δ_meas / 2) :=
                  ENNReal.add_lt_add hm₀ hk₁
              _ = ENNReal.ofReal δ_meas := by
                  rw [← ENNReal.ofReal_add (half_pos hδ_pos).le (half_pos hδ_pos).le, add_halves]
          have hU_fr : ∀ z ∈ frontier U, 0 ≤ w e ν z := fun z hz ↦ by
            have hzcl : z ∈ closure (cap Ω e ν) := closure_mono Set.sdiff_subset hz.1
            have hznot : z ∉ U := by rw [hUo.frontier_eq] at hz; exact hz.2
            by_cases hzcap : z ∈ cap Ω e ν
            · exact (hν_K z (by_contra fun hnot ↦ hznot ⟨hzcap, hnot⟩)).le
            · exact hw_fr he hν_full z (by
                rw [(isOpen_cap hΩ.isOpen e ν).frontier_eq]; exact ⟨hzcl, hzcap⟩)
          exact hABP hUo (hΩ.isBounded.subset (Set.sdiff_subset.trans cap_subset))
            ((Metric.diam_mono (Set.sdiff_subset.trans cap_subset) hΩ.isBounded).trans
              (by linarith))
            hUvol ((hw_cont he hν_full).mono (closure_mono Set.sdiff_subset))
            ((hw_cd he hν_full).mono Set.sdiff_subset) hU_fr
            (fun z hz ↦ by linarith [(abs_le.mp (hw_pde he hν_full z hz.1)).2])
            y ⟨hy, hyK⟩
    exact absurd (le_csSup hS_bdd hstep) (by linarith)
  · have hlam_eq : lam_bar = infInner Ω e + 3 * ε₀ / 4 :=
      le_antisymm hlam_bar_mem.2 (not_lt.mp hlam_lt)
    by_cases hlam_eq' : lam = lam_bar
    · subst hlam_eq'; exact sub_pos.mp (hw_bar_pos z hz)
    · have hlam_lt_bar : lam < lam_bar := lt_of_le_of_ne (hlam_eq ▸ hlam.2) hlam_eq'
      obtain ⟨μ, hμS, hμ_gt⟩ := exists_lt_of_lt_csSup hS_ne hlam_lt_bar
      exact sub_pos.mp (hw_strict he hlam (hμS.2 lam ⟨hlam.1, hμ_gt.le⟩) z hz)

/-- **Moving-planes boundary `L^∞` estimate.** For `n ≥ 1` and a bounded smooth convex domain
`Ω ⊆ ℝⁿ`, there exist `ρ > 0` and `γ > 0` depending only on `Ω` such that every `C²(Ω) ∩
C(closure Ω)` positive solution `u` of `-Δ u = f(u)` with `u = 0` on `frontier Ω` (for any
locally Lipschitz `f : ℝ → ℝ` with `f ≥ 0`) satisfies `u x ≤ γ⁻¹ * ∫ y in Ω, |u y|` for every
`x ∈ boundaryStrip Ω ρ`. -/
theorem exists_boundary_linfty_le_l1_of_isSmoothConvexDomain {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsSmoothConvexDomain Ω) :
    ∃ ρ > 0, ∃ γ > 0, ∀ ⦃f : ℝ → ℝ⦄, LocallyLipschitz f → (∀ t, 0 ≤ f t) →
      ∀ ⦃u : EuclideanSpace ℝ (Fin n) → ℝ⦄,
        ContDiffOn ℝ 2 u Ω → ContinuousOn u (closure Ω) →
        (∀ x ∈ Ω, 0 < u x) → (∀ x ∈ Ω, -Δ u x = f (u x)) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ boundaryStrip Ω ρ, u x ≤ γ⁻¹ * ∫ y in Ω, |u y| := by
  obtain ⟨ε₀, hε₀, hrefl⟩ := exists_reflection_subset_of_isSmoothConvexDomain hΩ
  let ρ : ℝ := ε₀ / 4
  have hρ : 0 < ρ := by positivity
  let δ : ℝ := min (1 / 2 : ℝ) (ε₀ / (4 * (Metric.diam Ω + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε₀ (by linarith [Metric.diam_nonneg (s := Ω)]))
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let K₀ : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | 0 < ‖z‖ ∧ ‖z‖ < ε₀ / 2 ∧ ‖‖z‖⁻¹ • z - e₀‖ ≤ δ}
  let K₀_open : Set (EuclideanSpace ℝ (Fin n)) :=
    {z | 0 < ‖z‖ ∧ ‖z‖ < ε₀ / 2 ∧ ‖‖z‖⁻¹ • z - e₀‖ < δ}
  have hK₀_open_isOpen : IsOpen K₀_open := by
    have h1 : IsOpen {z : EuclideanSpace ℝ (Fin n) | 0 < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < ε₀ / 2} :=
      isOpen_lt continuous_norm continuous_const
    have hdir_cont : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖‖z‖⁻¹ • z - e₀‖)
        {z | 0 < ‖z‖} :=
      ((ContinuousOn.inv₀ continuous_norm.continuousOn fun _ hz ↦ ne_of_gt hz).smul
        continuousOn_id |>.sub continuousOn_const).norm
    have h3 : IsOpen {z : EuclideanSpace ℝ (Fin n) | 0 < ‖z‖ ∧ ‖‖z‖⁻¹ • z - e₀‖ < δ} :=
      hdir_cont.isOpen_inter_preimage h1 isOpen_Iio
    have hKeq : K₀_open = ({z : EuclideanSpace ℝ (Fin n) | 0 < ‖z‖} ∩
        {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < ε₀ / 2}) ∩
        {z : EuclideanSpace ℝ (Fin n) | 0 < ‖z‖ ∧ ‖‖z‖⁻¹ • z - e₀‖ < δ} := by
      ext z; simp only [K₀_open, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [hKeq]; exact (h1.inter h2).inter h3
  have hz₀_mem : (ε₀ / 4) • e₀ ∈ K₀_open := by
    have hnorm_z₀ : ‖(ε₀ / 4) • e₀‖ = ε₀ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    refine ⟨by rw [hnorm_z₀]; positivity, by rw [hnorm_z₀]; linarith, ?_⟩
    rw [hnorm_z₀, smul_smul, inv_mul_cancel₀ (by positivity), one_smul, sub_self, norm_zero]
    exact hδ
  have hK₀_meas : MeasurableSet K₀ := by
    have h1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | 0 < ‖z‖} :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have h2 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖z‖ < ε₀ / 2} :=
      (isOpen_lt continuous_norm continuous_const).measurableSet
    have h3 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖‖z‖⁻¹ • z - e₀‖ ≤ δ} :=
      (((continuous_norm.measurable.inv.smul measurable_id).sub measurable_const).norm)
        measurableSet_Iic
    have hKeq : K₀ = {z : EuclideanSpace ℝ (Fin n) | 0 < ‖z‖} ∩
        ({z : EuclideanSpace ℝ (Fin n) | ‖z‖ < ε₀ / 2} ∩
        {z : EuclideanSpace ℝ (Fin n) | ‖‖z‖⁻¹ • z - e₀‖ ≤ δ}) := by
      ext z; simp only [K₀, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hKeq]; exact h1.inter (h2.inter h3)
  have hK₀_pos : 0 < volume K₀ :=
    (hK₀_open_isOpen.measure_pos volume ⟨_, hz₀_mem⟩).trans_le
      (measure_mono fun _ hz ↦ ⟨hz.1, hz.2.1, hz.2.2.le⟩)
  have hK₀_lt_top : volume K₀ < ⊤ :=
    (measure_mono (fun z hz ↦ by
      simpa [Metric.mem_ball, dist_zero_right] using hz.2.1 : K₀ ⊆ Metric.ball 0 (ε₀ / 2))).trans_lt
      measure_ball_lt_top
  let γ : ℝ := (volume K₀).toReal
  have hγ_pos : 0 < γ := ENNReal.toReal_pos hK₀_pos.ne' hK₀_lt_top.ne
  refine ⟨ρ, hρ, γ, hγ_pos, fun {f} hf _ {u} hu_cd hu_cont hu_pos hu_pde hu_fr x hx_strip ↦ ?_⟩
  rcases mem_boundaryStrip_iff.mp hx_strip with ⟨hxΩ, hx_dist⟩
  obtain ⟨p, hp_fr, hp_dist⟩ :=
    hΩ.isCompact_frontier.exists_infDist_eq_dist hΩ.nonempty_frontier x
  have hx_p_lt : ‖x - p‖ < ρ := by rw [← dist_eq_norm, ← hp_dist]; exact hx_dist
  rcases hΩ with ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
  have hΩ' : IsSmoothConvexDomain Ω := ⟨hΩo, hΩne, hΩb, hΩc, Φ, hΦcd, hΦlt, hΦeq, hΦne⟩
  let νp : EuclideanSpace ℝ (Fin n) := inwardNormal Φ p
  have hνp : ‖νp‖ = 1 := inwardNormal_norm_eq_one hΦne hp_fr
  let Kx : Set (EuclideanSpace ℝ (Fin n)) :=
    {y | 0 < ‖y - x‖ ∧ ‖y - x‖ < ε₀ / 2 ∧ ‖‖y - x‖⁻¹ • (y - x) - νp‖ ≤ δ}
  have hKx_sub_and_le : Kx ⊆ Ω ∧ ∀ y ∈ Kx, u x ≤ u y := by
    have hstep := moving_planes_cap_pos hΩ' hε₀ hrefl hf hu_cd hu_cont hu_pos hu_pde hu_fr
    suffices h : ∀ y ∈ Kx, y ∈ Ω ∧ u x < u y from
      ⟨fun y hy ↦ (h y hy).1, fun y hy ↦ (h y hy).2.le⟩
    intro y hy
    let s : ℝ := ‖y - x‖
    have hs_pos : 0 < s := hy.1
    have hs_lt : s < ε₀ / 2 := hy.2.1
    let e : EuclideanSpace ℝ (Fin n) := s⁻¹ • (y - x)
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_cancel₀ hs_pos.ne']
    have he_close : ‖e - νp‖ ≤ δ := hy.2.2
    let lam : ℝ := ⟪x, e⟫_ℝ + s / 2
    obtain ⟨q, hq_cl, hq_eq, _⟩ := exists_mem_closure_inner_eq_infInner hΩ' e
    have hpq_νp : ⟪p - q, νp⟫_ℝ ≤ 0 := by
      rw [← neg_nonneg, ← inner_neg_left, neg_sub]
      exact inwardNormal_inner_nonneg_of_mem_closure hΩ' hΦcd hΦlt hΦeq hp_fr hq_cl
    have hpq_e : ⟪p - q, e⟫_ℝ < ε₀ / 4 := by
      have hid : ⟪p - q, e⟫_ℝ = ⟪p - q, νp⟫_ℝ + ⟪p - q, e - νp⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hbd1 : ⟪p - q, e - νp⟫_ℝ ≤ ‖p - q‖ * ‖e - νp‖ := real_inner_le_norm _ _
      have hbd2 : ‖p - q‖ ≤ Metric.diam Ω := by
        rw [← dist_eq_norm, ← Metric.diam_closure]
        exact Metric.dist_le_diam_of_mem hΩb.closure (frontier_subset_closure hp_fr) hq_cl
      have hbd3 : Metric.diam Ω * δ < ε₀ / 4 := by
        calc Metric.diam Ω * δ ≤ Metric.diam Ω * (ε₀ / (4 * (Metric.diam Ω + 1))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) Metric.diam_nonneg
          _ < (Metric.diam Ω + 1) * (ε₀ / (4 * (Metric.diam Ω + 1))) :=
              mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε₀ (by positivity))
          _ = ε₀ / 4 := by field_simp
      linarith [mul_le_mul hbd2 he_close (norm_nonneg _) Metric.diam_nonneg]
    have hxp_e : ⟪x - p, e⟫_ℝ < ε₀ / 4 := by
      calc ⟪x - p, e⟫_ℝ ≤ ‖x - p‖ * ‖e‖ := real_inner_le_norm _ _
        _ = ‖x - p‖ := by rw [he, mul_one]
        _ < ρ := hx_p_lt
        _ = ε₀ / 4 := rfl
    have hlam_mem : lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + 3 * ε₀ / 4) := by
      refine ⟨?_, ?_⟩
      · have hle := (infInner_lt_inner_of_mem hΩ' he hxΩ).le
        dsimp [lam]; linarith
      · have hdiff : lam - infInner Ω e = ⟪x - p, e⟫_ℝ + ⟪p - q, e⟫_ℝ + s / 2 := by
          dsimp [lam]; rw [← hq_eq, inner_sub_left, inner_sub_left]; ring
        linarith
    have hlam_full : lam ∈ Set.Ioc (infInner Ω e) (infInner Ω e + ε₀) :=
      ⟨hlam_mem.1, hlam_mem.2.trans (by linarith)⟩
    have hx_cap : x ∈ cap Ω e lam := mem_cap_iff.mpr ⟨hxΩ, by dsimp [lam]; linarith⟩
    have hy_refl : reflectPlane e lam x = y := by
      rw [reflectPlane_apply, show lam - ⟪x, e⟫_ℝ = s / 2 by simp [lam],
        show 2 * (s / 2) = s by ring, show s • e = y - x by
          simp only [e, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]]
      abel
    exact ⟨hy_refl ▸ hrefl he hlam_full x hx_cap, hy_refl ▸ hstep he hlam_mem x hx_cap⟩
  -- Orthogonal invariance of `volume`: `K_x` is the isometric image of `K₀`.
  let T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ℝ ∙ (e₀ - νp))ᗮ.reflection
  have hT_e₀ : T e₀ = νp := Submodule.reflection_sub (he₀.trans hνp.symm)
  let A : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    T.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
  have hA_apply (z : EuclideanSpace ℝ (Fin n)) : A z = T z + x := rfl
  have hA_image : A '' K₀ = Kx := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hnorm : ‖A z - x‖ = ‖z‖ := by rw [hA_apply, add_sub_cancel_right, T.norm_map]
      refine ⟨hnorm ▸ hz.1, hnorm ▸ hz.2.1, ?_⟩
      rw [hnorm, hA_apply, add_sub_cancel_right, ← hT_e₀, ← map_smul, ← map_sub, T.norm_map]
      exact hz.2.2
    · intro hy
      refine ⟨T.symm (y - x), ?_, ?_⟩
      · have hnorm : ‖T.symm (y - x)‖ = ‖y - x‖ := T.symm.norm_map _
        refine ⟨hnorm ▸ hy.1, hnorm ▸ hy.2.1, ?_⟩
        rw [hnorm, ← show T.symm νp = e₀ from T.symm_apply_eq.mpr hT_e₀.symm,
          ← map_smul, ← map_sub, T.symm.norm_map]
        exact hy.2.2
      · rw [hA_apply, T.apply_symm_apply, sub_add_cancel]
  let A_me : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    A.toHomeomorph.toMeasurableEquiv
  have hA_mp : MeasurePreserving A_me volume volume :=
    (measurePreserving_add_right volume x).comp T.measurePreserving
  have hA_pre : A_me.symm ⁻¹' K₀ = Kx := by
    rw [← hA_image]; exact (A.toEquiv.image_eq_preimage_symm K₀).symm
  have hKx_vol : volume Kx = volume K₀ := by
    rw [← hA_pre]; exact hA_mp.symm.measure_preimage_equiv K₀
  have hKx_meas : MeasurableSet Kx :=
    hA_image ▸ A.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hK₀_meas
  have hu_int : IntegrableOn (fun y ↦ |u y|) Ω volume :=
    (hu_cont.abs.integrableOn_compact hΩ'.isCompact_closure).mono_set subset_closure
  have hint_mono : γ * u x ≤ ∫ y in Ω, |u y| := by
    have hconst_int : ∫ _ in Kx, u x = γ * u x := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hKx_vol]
    have hle_int : ∫ _ in Kx, u x ≤ ∫ y in Kx, |u y| := by
      refine setIntegral_mono_on (integrableOn_const (hs := by rw [hKx_vol]; exact hK₀_lt_top.ne))
        (hu_int.mono_set hKx_sub_and_le.1) hKx_meas fun y hy ↦ ?_
      rw [abs_of_pos (hu_pos y (hKx_sub_and_le.1 hy))]
      exact hKx_sub_and_le.2 y hy
    have hset_mono : ∫ y in Kx, |u y| ≤ ∫ y in Ω, |u y| :=
      setIntegral_mono_set hu_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall hKx_sub_and_le.1)
    linarith
  exact (le_inv_mul_iff₀ hγ_pos).mpr (by linarith)

end MovingPlanesEstimate

end TauCeti.PDE

end
