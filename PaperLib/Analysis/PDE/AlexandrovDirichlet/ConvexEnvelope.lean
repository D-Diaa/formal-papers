/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.MongeAmpere.Basic

import Mathlib.Analysis.Convex.Approximation
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.Analysis.Convex.MongeAmpere.Section

/-!
# Strict Supporting Hyperplanes, Dirichlet Convex Envelopes, and Boundary Conical Potentials

Let `E` be a real inner product space and `Ω ⊆ E` a bounded open convex domain. This module
develops three geometric-convex building blocks for the Alexandrov Dirichlet problem for the
unweighted and weighted Monge–Ampère equations:

1. **Strict supporting hyperplanes and affine boundary barriers**: `HasStrictSupportingHyperplanes`
   requires every boundary point `x ∈ frontier Ω` to admit a strictly supporting hyperplane for
   `closure Ω`, and `exists_affine_boundary_barriers` constructs lower and upper affine boundary
   barriers touching a continuous boundary datum `φ` within `ε` at `x₀ ∈ frontier Ω`.
2. **The homogeneous Dirichlet convex envelope**: `boundaryConvexEnvelope Ω φ` is the pointwise
   supremum of affine functions bounded above by `φ` on `frontier Ω` (equivalently of convex
   functions in `C(closure Ω)` bounded above by `φ` on `frontier Ω`). Under strict supporting
   hyperplanes, it is convex and continuous on `closure Ω`, agrees with `φ` on `frontier Ω`, and
   has zero Aleksandrov Monge–Ampère measure on `Ω`.
3. **The zero-boundary conical function**: `boundaryCone Ω x₀` is `gauge (Ω - x₀) (· - x₀) - 1`,
   which equals `-1` at `x₀ ∈ Ω`, vanishes on `frontier Ω`, is globally convex and continuous, has
   positive Lebesgue subdifferential measure at `x₀`, and has Monge–Ampère measure concentrated
   at `x₀`.

## Main declarations

* `TauCeti.HasStrictSupportingHyperplanes`: strict supporting hyperplanes at every frontier point.
* `TauCeti.exists_affine_boundary_barriers`: lower and upper affine barriers on `frontier Ω`.
* `TauCeti.boundaryConvexEnvelope`: Dirichlet convex envelope of boundary data `φ`.
* `TauCeti.boundaryConvexEnvelope_eq_sSup_convexOn`: characterization as the supremum of convex
  functions in `C(closure Ω)` bounded above by `φ` on `frontier Ω`.
* `TauCeti.convexOn_boundaryConvexEnvelope`, `TauCeti.le_boundaryConvexEnvelope`,
  `TauCeti.boundaryConvexEnvelope_eqOn_frontier`, `TauCeti.continuousOn_boundaryConvexEnvelope`:
  convexity, maximality, boundary attainment, and continuity up to the boundary.
* `TauCeti.mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero`: zero Monge–Ampère mass of the
  Dirichlet convex envelope.
* `TauCeti.boundaryCone`: zero-boundary conical convex potential with vertex `(x₀, -1)`.
* `TauCeti.convexOn_boundaryCone`, `TauCeti.continuous_boundaryCone`,
  `TauCeti.boundaryCone_eq_zero_of_mem_frontier`, `TauCeti.boundaryCone_nonpos_of_mem_closure`:
  convexity, continuity, boundary vanishing, and nonpositivity of the conical potential.
* `TauCeti.closedBall_subset_subdifferential_boundaryCone_self`,
  `TauCeti.volume_subdifferential_ite_boundaryCone_self_pos`,
  `TauCeti.mongeAmpereMeasure_ite_boundaryCone`: positive vertex subdifferential measure and Dirac
  Monge–Ampère measure of `boundaryCone`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Measure Set Filter Metric Module Bornology
open scoped Topology ENNReal InnerProductSpace Pointwise

/-! ### 1. Strict supporting hyperplanes and affine boundary barriers -/

section StrictSupporting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A set `Ω ⊆ E` has **strict supporting hyperplanes** if at every frontier point `x ∈ frontier Ω`
there exists a vector `q : E` such that `⟪q, y - x⟫_ℝ < 0` for every `y ∈ closure Ω` with
`y ≠ x`. For open convex sets with `C¹` boundary this is strict convexity via the outer normal; for
general open convex sets it requires every frontier point to be an exposed point of `closure Ω`. -/
def HasStrictSupportingHyperplanes (Ω : Set E) : Prop :=
  ∀ x ∈ frontier Ω, ∃ q : E, ∀ y ∈ closure Ω, y ≠ x → ⟪q, y - x⟫_ℝ < 0

lemma hasStrictSupportingHyperplanes_def (Ω : Set E) :
    HasStrictSupportingHyperplanes Ω =
      ∀ x ∈ frontier Ω, ∃ q : E, ∀ y ∈ closure Ω, y ≠ x → ⟪q, y - x⟫_ℝ < 0 := by
  rw [HasStrictSupportingHyperplanes]

@[simp, grind =]
lemma hasStrictSupportingHyperplanes_iff {Ω : Set E} :
    HasStrictSupportingHyperplanes Ω ↔
      ∀ x ∈ frontier Ω, ∃ q : E, ∀ y ∈ closure Ω, y ≠ x → ⟪q, y - x⟫_ℝ < 0 := by
  rw [HasStrictSupportingHyperplanes]

/-- Every open Euclidean ball satisfies `HasStrictSupportingHyperplanes`, with outward direction
`q = x - c` at `x ∈ frontier (ball c r)`. -/
theorem hasStrictSupportingHyperplanes_ball (c : E) (r : ℝ) :
    HasStrictSupportingHyperplanes (ball c r) := by
  rw [hasStrictSupportingHyperplanes_iff]
  intro x hx
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.mpr hr] at hx
  · rw [frontier_ball c hr.ne'] at hx
    have hnormx : ‖x - c‖ = r := mem_sphere_iff_norm.mp hx
    refine ⟨x - c, fun y hy hyx ↦ ?_⟩
    rw [closure_ball c hr.ne'] at hy
    have hnormy : ‖y - c‖ ≤ r := mem_closedBall_iff_norm.mp hy
    have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
    have hpos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_ne_zero hne
    have hid : 2 * ⟪x - c, y - x⟫_ℝ = ‖y - c‖ ^ 2 - ‖x - c‖ ^ 2 - ‖y - x‖ ^ 2 := by
      have hsub : y - c = (x - c) + (y - x) := by abel
      rw [hsub, norm_add_sq_real]
      ring
    have hsq : ‖y - c‖ ^ 2 ≤ ‖x - c‖ ^ 2 := by
      rw [hnormx]; nlinarith [norm_nonneg (y - c)]
    linarith

/-- Lower affine boundary barrier at a frontier point of a bounded domain with strict supporting
hyperplanes. -/
private lemma exists_lower_affine_boundary_barrier [FiniteDimensional ℝ E]
    {Ω : Set E} (hb : IsBounded Ω) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : E) (c : ℝ), (∀ y ∈ frontier Ω, ⟪p, y⟫_ℝ + c ≤ φ y) ∧
      φ x₀ - ε ≤ ⟪p, x₀⟫_ℝ + c ∧ ⟪p, x₀⟫_ℝ + c ≤ φ x₀ := by
  have hK : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨q, hq⟩ := hasStrictSupportingHyperplanes_iff.mp hstrict x₀ hx₀
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousOn_iff.mp hφ x₀ hx₀ ε hε
  let F : Set E := frontier Ω \ ball x₀ δ
  have hFc : IsCompact F := hK.diff isOpen_ball
  rcases F.eq_empty_or_nonempty with hFe | hFne
  · refine ⟨0, φ x₀ - ε, fun y hy ↦ ?_, by simp, by simp; linarith⟩
    have hyb : y ∈ ball x₀ δ := by
      by_contra hnb
      exact Set.notMem_empty y (hFe ▸ ⟨hy, hnb⟩)
    have hd := Real.dist_eq (φ y) (φ x₀) ▸ hosc y hy hyb
    simp only [inner_zero_left, zero_add]
    linarith [(abs_lt.mp hd).1]
  · obtain ⟨y₁, _, hy₁min⟩ := hFc.exists_isMinOn hFne (hφ.mono sdiff_subset)
    obtain ⟨y₂, hy₂F, hy₂max⟩ := hFc.exists_isMaxOn hFne
      (show Continuous (fun y : E ↦ ⟪q, y - x₀⟫_ℝ) by fun_prop).continuousOn
    have hy₂ne : y₂ ≠ x₀ := fun h ↦ hy₂F.2 (h ▸ mem_ball_self hδ)
    have hpos : 0 < -⟪q, y₂ - x₀⟫_ℝ := neg_pos.mpr (hq y₂ (frontier_subset_closure hy₂F.1) hy₂ne)
    let K : ℝ := max 0 ((φ x₀ - ε - φ y₁) / (-⟪q, y₂ - x₀⟫_ℝ))
    have hK0 : 0 ≤ K := le_max_left _ _
    refine ⟨K • q, φ x₀ - ε - ⟪K • q, x₀⟫_ℝ, fun y hy ↦ ?_, by linarith, by linarith⟩
    have hval : ⟪K • q, y⟫_ℝ + (φ x₀ - ε - ⟪K • q, x₀⟫_ℝ) = φ x₀ - ε + K * ⟪q, y - x₀⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_left, inner_sub_right]; ring
    rw [hval]
    by_cases hyb : y ∈ ball x₀ δ
    · have hd := Real.dist_eq (φ y) (φ x₀) ▸ hosc y hy hyb
      have hqy : ⟪q, y - x₀⟫_ℝ ≤ 0 := by
        rcases eq_or_ne y x₀ with rfl | hne
        · simp
        · exact (hq y (frontier_subset_closure hy) hne).le
      nlinarith [(abs_lt.mp hd).1, mul_nonpos_of_nonneg_of_nonpos hK0 hqy]
    · have hyF : y ∈ F := ⟨hy, hyb⟩
      have hφy : φ y₁ ≤ φ y := isMinOn_iff.mp hy₁min y hyF
      have hqy : ⟪q, y - x₀⟫_ℝ ≤ ⟪q, y₂ - x₀⟫_ℝ := isMaxOn_iff.mp hy₂max y hyF
      have hmul : φ x₀ - ε - φ y₁ ≤ K * (-⟪q, y₂ - x₀⟫_ℝ) :=
        (div_le_iff₀ hpos).mp (le_max_right _ _)
      have hKqy : K * ⟪q, y - x₀⟫_ℝ ≤ K * ⟪q, y₂ - x₀⟫_ℝ := mul_le_mul_of_nonneg_left hqy hK0
      linarith

/-- **Affine boundary barriers on strictly convex domains.** Let `Ω ⊆ E` be a bounded domain
satisfying `HasStrictSupportingHyperplanes Ω`, and let `φ : E → ℝ` be continuous on `frontier Ω`.
For every `x₀ ∈ frontier Ω` and `ε > 0`, there exist slopes `p_lo p_hi : E` and intercepts
`c_lo c_hi : ℝ` such that `⟪p_lo, y⟫_ℝ + c_lo ≤ φ y ≤ ⟪p_hi, y⟫_ℝ + c_hi` for all
`y ∈ frontier Ω` and `φ x₀ - ε ≤ ⟪p_lo, x₀⟫_ℝ + c_lo ≤ ⟪p_hi, x₀⟫_ℝ + c_hi ≤ φ x₀ + ε`. -/
theorem exists_affine_boundary_barriers [FiniteDimensional ℝ E]
    {Ω : Set E} (hb : IsBounded Ω) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p_lo p_hi : E) (c_lo c_hi : ℝ),
      (∀ y ∈ frontier Ω, ⟪p_lo, y⟫_ℝ + c_lo ≤ φ y ∧ φ y ≤ ⟪p_hi, y⟫_ℝ + c_hi) ∧
      φ x₀ - ε ≤ ⟪p_lo, x₀⟫_ℝ + c_lo ∧
      ⟪p_lo, x₀⟫_ℝ + c_lo ≤ ⟪p_hi, x₀⟫_ℝ + c_hi ∧
      ⟪p_hi, x₀⟫_ℝ + c_hi ≤ φ x₀ + ε := by
  obtain ⟨p_lo, c_lo, hlo_fr, hlo_ge, hlo_le⟩ :=
    exists_lower_affine_boundary_barrier hb hstrict hφ hx₀ hε
  obtain ⟨p_neg, c_neg, hhi_fr, hhi_ge, hhi_le⟩ :=
    exists_lower_affine_boundary_barrier hb hstrict hφ.neg hx₀ hε
  refine ⟨p_lo, -p_neg, c_lo, -c_neg, fun y hy ↦ ⟨hlo_fr y hy, ?_⟩, hlo_ge, ?_, ?_⟩
  · have h := hhi_fr y hy; simp only [Pi.neg_apply, inner_neg_left] at h ⊢; linarith
  · simp only [Pi.neg_apply, inner_neg_left] at hhi_le ⊢; linarith
  · simp only [Pi.neg_apply, inner_neg_left] at hhi_ge ⊢; linarith

end StrictSupporting

/-! ### 2. The homogeneous Dirichlet convex envelope -/

section BoundaryConvexEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **homogeneous Dirichlet convex envelope** of boundary data `φ : E → ℝ` on `Ω ⊆ E`:
the pointwise supremum of all affine functions `x ↦ ⟪p, x⟫_ℝ + c` lying below `φ` on
`frontier Ω`. -/
def boundaryConvexEnvelope (Ω : Set E) (φ : E → ℝ) (x : E) : ℝ :=
  sSup {v : ℝ | ∃ (p : E) (c : ℝ), (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z) ∧ v = ⟪p, x⟫_ℝ + c}

lemma boundaryConvexEnvelope_def (Ω : Set E) (φ : E → ℝ) :
    boundaryConvexEnvelope Ω φ = fun x ↦
      sSup {v : ℝ | ∃ (p : E) (c : ℝ),
        (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z) ∧ v = ⟪p, x⟫_ℝ + c} := by
  ext x
  rw [boundaryConvexEnvelope]

@[simp, grind =]
lemma boundaryConvexEnvelope_apply (Ω : Set E) (φ : E → ℝ) (x : E) :
    boundaryConvexEnvelope Ω φ x =
      sSup {v : ℝ | ∃ (p : E) (c : ℝ),
        (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z) ∧ v = ⟪p, x⟫_ℝ + c} := by
  rw [boundaryConvexEnvelope]

section FiniteDimensionalEnvelope

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- A convex function continuous on the closure of a bounded open convex set is bounded above on
the closure by any constant bounding it on the frontier. -/
private lemma le_const_of_convexOn_closure_of_le_frontier
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) {w : E → ℝ}
    (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω))
    {M : ℝ} (hfr : ∀ z ∈ frontier Ω, w z ≤ M) {x : E} (hx : x ∈ closure Ω) :
    w x ≤ M := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  by_cases hxΩ : x ∈ Ω
  · exact le_of_mongeAmpereMeasure_le_of_le_frontier (addHaar : Measure E) hΩo hb
      (convexOn_const M hΩc) (hwc.subset subset_closure hΩc) continuousOn_const hwcont
      (by rw [mongeAmpereMeasure_ite_const (addHaar : Measure E) M]
          exact Measure.zero_le _)
      hfr hxΩ
  · exact hfr x (hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩)

/-- A continuous convex function on `closure Ω` bounded above by an affine function on `frontier Ω`
is bounded above by that same affine function throughout `closure Ω`. -/
private lemma le_affine_of_convexOn_closure_of_le_frontier
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) {w : E → ℝ}
    (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω))
    {p : E} {c : ℝ} (hfr : ∀ z ∈ frontier Ω, w z ≤ ⟪p, z⟫_ℝ + c)
    {x : E} (hx : x ∈ closure Ω) : w x ≤ ⟪p, x⟫_ℝ + c := by
  have hlin : ConcaveOn ℝ (closure Ω) (fun z : E ↦ ⟪p, z⟫_ℝ) :=
    (innerSL ℝ p).toLinearMap.concaveOn hΩc.closure
  have hconv : ConvexOn ℝ (closure Ω) (fun z : E ↦ w z - ⟪p, z⟫_ℝ) := hwc.sub hlin
  have hcont : ContinuousOn (fun z : E ↦ w z - ⟪p, z⟫_ℝ) (closure Ω) :=
    hwcont.sub ((innerSL ℝ p).continuous.continuousOn)
  have h := le_const_of_convexOn_closure_of_le_frontier hΩo hΩc hb hconv hcont
    (M := c) (fun z hz ↦ by linarith [hfr z hz]) hx
  linarith

/-- The admissible affine value set for `boundaryConvexEnvelope Ω φ` at `x ∈ closure Ω` is nonempty
and bounded above when `Ω` is bounded, open, convex, nonempty and `φ` is continuous on
`frontier Ω`. -/
private lemma boundaryConvexEnvelope_set_nonempty_bddAbove
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) {x : E} (hx : x ∈ closure Ω) :
    {v : ℝ | ∃ (p : E) (c : ℝ),
        (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z) ∧ v = ⟪p, x⟫_ℝ + c}.Nonempty ∧
    BddAbove {v : ℝ | ∃ (p : E) (c : ℝ),
        (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z) ∧ v = ⟪p, x⟫_ℝ + c} := by
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hne, fun h ↦ NormedSpace.unbounded_univ ℝ E (h ▸ hb)⟩
  obtain ⟨zmin, hzmin, hmin⟩ := hKfr.exists_isMinOn hfrne hφ
  obtain ⟨zmax, hzmax, hmax⟩ := hKfr.exists_isMaxOn hfrne hφ
  refine ⟨⟨φ zmin, 0, φ zmin, fun z hz ↦ ?_, by simp⟩, ⟨φ zmax, ?_⟩⟩
  · simp only [inner_zero_left, zero_add]
    exact isMinOn_iff.mp hmin z hz
  · rintro _ ⟨p, c, hpc, rfl⟩
    have haff_conv : ConvexOn ℝ (closure Ω) (fun z : E ↦ ⟪p, z⟫_ℝ + c) :=
      ((innerSL ℝ p).toLinearMap.convexOn hΩc.closure).add_const c
    have haff_cont : ContinuousOn (fun z : E ↦ ⟪p, z⟫_ℝ + c) (closure Ω) :=
      ((innerSL ℝ p).continuous.add continuous_const).continuousOn
    exact le_const_of_convexOn_closure_of_le_frontier hΩo hΩc hb haff_conv haff_cont
      (fun z hz ↦ (hpc z hz).trans (isMaxOn_iff.mp hmax z hz)) hx

/-- Every affine function bounded above by `φ` on `frontier Ω` lies below `boundaryConvexEnvelope`
on `closure Ω`. -/
theorem affine_le_boundaryConvexEnvelope
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {p : E} {c : ℝ} (hpc : ∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z)
    {x : E} (hx : x ∈ closure Ω) :
    ⟪p, x⟫_ℝ + c ≤ boundaryConvexEnvelope Ω φ x := by
  rw [boundaryConvexEnvelope_apply]
  exact le_csSup (boundaryConvexEnvelope_set_nonempty_bddAbove hΩo hΩc hb hne hφ hx).2
    ⟨p, c, hpc, rfl⟩

/-- Any affine function bounded below by `φ` on `frontier Ω` lies above `boundaryConvexEnvelope`
on `closure Ω`. -/
theorem boundaryConvexEnvelope_le_affine
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {p : E} {c : ℝ} (hpc : ∀ z ∈ frontier Ω, φ z ≤ ⟪p, z⟫_ℝ + c)
    {x : E} (hx : x ∈ closure Ω) :
    boundaryConvexEnvelope Ω φ x ≤ ⟪p, x⟫_ℝ + c := by
  rw [boundaryConvexEnvelope_apply]
  refine csSup_le (boundaryConvexEnvelope_set_nonempty_bddAbove hΩo hΩc hb hne hφ hx).1 ?_
  rintro _ ⟨q, d, hqd, rfl⟩
  have hconv : ConvexOn ℝ (closure Ω) (fun z : E ↦ ⟪q, z⟫_ℝ + d) :=
    ((innerSL ℝ q).toLinearMap.convexOn hΩc.closure).add_const d
  have hcont : ContinuousOn (fun z : E ↦ ⟪q, z⟫_ℝ + d) (closure Ω) :=
    ((innerSL ℝ q).continuous.add continuous_const).continuousOn
  exact le_affine_of_convexOn_closure_of_le_frontier hΩo hΩc hb hconv hcont
    (fun z hz ↦ (hqd z hz).trans (hpc z hz)) hx

/-- The homogeneous Dirichlet convex envelope `boundaryConvexEnvelope Ω φ` is convex on
`closure Ω`. -/
theorem convexOn_boundaryConvexEnvelope
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ConvexOn ℝ (closure Ω) (boundaryConvexEnvelope Ω φ) := by
  refine ⟨hΩc.closure, fun x hx y hy a b ha hb' hab ↦ ?_⟩
  have hxy : a • x + b • y ∈ closure Ω := hΩc.closure hx hy ha hb' hab
  rw [boundaryConvexEnvelope_apply]
  refine csSup_le (boundaryConvexEnvelope_set_nonempty_bddAbove hΩo hΩc hb hne hφ hxy).1 ?_
  rintro _ ⟨p, c, hpc, rfl⟩
  have hxle := affine_le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hpc hx
  have hyle := affine_le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hpc hy
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Every convex function continuous on `closure Ω` and bounded above by `φ` on `frontier Ω` lies
below `boundaryConvexEnvelope Ω φ` on `closure Ω`. -/
theorem le_boundaryConvexEnvelope
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω))
    {w : E → ℝ} (hwc : ConvexOn ℝ (closure Ω) w) (hwcont : ContinuousOn w (closure Ω))
    (hwfr : ∀ z ∈ frontier Ω, w z ≤ φ z) {x : E} (hx : x ∈ closure Ω) :
    w x ≤ boundaryConvexEnvelope Ω φ x := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨l, c, hlc_le, hlc_eq⟩ :=
    ConvexOn.exists_affine_le_of_lt (𝕜 := ℝ) (s := closure Ω) (φ := w) hx
      (show w x - ε < w x by linarith) isClosed_closure hwcont.lowerSemicontinuousOn hwc
  let p : E := (InnerProductSpace.toDual ℝ E).symm l
  have hp : ∀ z : E, ⟪p, z⟫_ℝ = l z := fun z ↦ InnerProductSpace.toDual_symm_apply
  have hpc : ∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + c ≤ φ z := fun z hz ↦ by
    have h1 := hlc_le ⟨z, frontier_subset_closure hz⟩
    simp only [Pi.add_apply, Set.domRestrict_apply, Function.comp_apply, RCLike.re_to_real,
      Function.const_apply] at h1
    rw [hp z]
    exact h1.trans (hwfr z hz)
  have hle := affine_le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hpc hx
  simp only [RCLike.re_to_real] at hlc_eq
  rw [hp x] at hle
  linarith

/-- Under strict supporting hyperplanes, `boundaryConvexEnvelope Ω φ` agrees with `φ` on
`frontier Ω`. -/
theorem boundaryConvexEnvelope_eqOn_frontier
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    EqOn (boundaryConvexEnvelope Ω φ) φ (frontier Ω) := by
  intro x hx
  refine le_antisymm ?_ ?_
  · rw [boundaryConvexEnvelope_apply]
    refine csSup_le (boundaryConvexEnvelope_set_nonempty_bddAbove hΩo hΩc hb hne hφ
      (frontier_subset_closure hx)).1 ?_
    rintro _ ⟨p, c, hpc, rfl⟩
    exact hpc x hx
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p_lo, _, c_lo, _, hfr, hge, _, _⟩ :=
      exists_affine_boundary_barriers hb hstrict hφ hx hε
    have hle := affine_le_boundaryConvexEnvelope hΩo hΩc hb hne hφ
      (fun y hy ↦ (hfr y hy).1) (frontier_subset_closure hx)
    linarith

/-- Under strict supporting hyperplanes, `boundaryConvexEnvelope Ω φ` is continuous on
`closure Ω`. -/
theorem continuousOn_boundaryConvexEnvelope
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    ContinuousOn (boundaryConvexEnvelope Ω φ) (closure Ω) := by
  have hconv := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hcont_int : ContinuousOn (boundaryConvexEnvelope Ω φ) Ω :=
    (hconv.subset subset_closure hΩc).continuousOn hΩo
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact (hcont_int.continuousAt (hΩo.mem_nhds hxΩ)).continuousWithinAt
  · have hxfr : x ∈ frontier Ω := hΩo.frontier_eq.symm ▸ ⟨hx, hxΩ⟩
    have hhx : boundaryConvexEnvelope Ω φ x = φ x :=
      boundaryConvexEnvelope_eqOn_frontier hΩo hΩc hb hne hstrict hφ hxfr
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨p_lo, p_hi, c_lo, c_hi, hfr, hlo_ge, _, hhi_le⟩ :=
      exists_affine_boundary_barriers hb hstrict hφ hxfr (half_pos hε)
    have hcont_lo : Continuous (fun y : E ↦ ⟪p_lo, y⟫_ℝ + c_lo) := by fun_prop
    have hcont_hi : Continuous (fun y : E ↦ ⟪p_hi, y⟫_ℝ + c_hi) := by fun_prop
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp (hcont_lo.continuousAt (x := x))
      (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp (hcont_hi.continuousAt (x := x))
      (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hdist ↦ ?_⟩
    have hlo_y := affine_le_boundaryConvexEnvelope hΩo hΩc hb hne hφ
      (fun z hz ↦ (hfr z hz).1) hy
    have hhi_y := boundaryConvexEnvelope_le_affine hΩo hΩc hb hne hφ
      (fun z hz ↦ (hfr z hz).2) hy
    have hd₁ := hball₁ (hdist.trans_le (min_le_left _ _))
    have hd₂ := hball₂ (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hd₁ hd₂ ⊢
    rw [hhx]
    rw [abs_lt] at hd₁ hd₂ ⊢
    constructor <;> linarith

/-- **Variational characterization of `boundaryConvexEnvelope`.** Under strict supporting
hyperplanes, `boundaryConvexEnvelope Ω φ x` equals the supremum of `w x` over all convex
functions `w` continuous on `closure Ω` with `w ≤ φ` on `frontier Ω`. -/
theorem boundaryConvexEnvelope_eq_sSup_convexOn
    {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω) (hne : Ω.Nonempty)
    (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) {x : E} (hx : x ∈ closure Ω) :
    boundaryConvexEnvelope Ω φ x =
      sSup {v : ℝ | ∃ w : E → ℝ, ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧
        (∀ z ∈ frontier Ω, w z ≤ φ z) ∧ v = w x} := by
  have hconv := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hcont := continuousOn_boundaryConvexEnvelope hΩo hΩc hb hne hstrict hφ
  have hfr := boundaryConvexEnvelope_eqOn_frontier hΩo hΩc hb hne hstrict hφ
  have hmem : boundaryConvexEnvelope Ω φ x ∈
      {v : ℝ | ∃ w : E → ℝ, ConvexOn ℝ (closure Ω) w ∧ ContinuousOn w (closure Ω) ∧
        (∀ z ∈ frontier Ω, w z ≤ φ z) ∧ v = w x} :=
    ⟨boundaryConvexEnvelope Ω φ, hconv, hcont, fun z hz ↦ (hfr hz).le, rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ w : E → ℝ, ConvexOn ℝ (closure Ω) w ∧
      ContinuousOn w (closure Ω) ∧ (∀ z ∈ frontier Ω, w z ≤ φ z) ∧ v = w x} := by
    refine ⟨boundaryConvexEnvelope Ω φ x, ?_⟩
    rintro _ ⟨w, hwc, hwcont, hwfr, rfl⟩
    exact le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hwc hwcont hwfr hx
  refine le_antisymm (le_csSup hbdd hmem) (csSup_le ⟨_, hmem⟩ ?_)
  rintro _ ⟨w, hwc, hwcont, hwfr, rfl⟩
  exact le_boundaryConvexEnvelope hΩo hΩc hb hne hφ hwc hwcont hwfr hx

/-- **Zero Monge–Ampère measure of the Dirichlet convex envelope.** Let `Ω ⊆ E` be a bounded open
convex nonempty set with strict supporting hyperplanes, and let `φ` be continuous on `frontier Ω`.
Then the Aleksandrov Monge–Ampère measure of `boundaryConvexEnvelope Ω φ` (extended by `⊤` off
`Ω`) vanishes identically on `E`. -/
theorem mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hb : IsBounded Ω)
    (hne : Ω.Nonempty) (hstrict : HasStrictSupportingHyperplanes Ω)
    {φ : E → ℝ} (hφ : ContinuousOn φ (frontier Ω)) :
    mongeAmpereMeasure (volume : Measure E)
      (fun x ↦ if x ∈ Ω then (boundaryConvexEnvelope Ω φ x : EReal) else ⊤) = 0 := by
  classical
  set h := boundaryConvexEnvelope Ω φ
  set f : E → EReal := fun x ↦ if x ∈ Ω then (h x : EReal) else ⊤
  have hhconv : ConvexOn ℝ (closure Ω) h := convexOn_boundaryConvexEnvelope hΩo hΩc hb hne hφ
  have hhcont : ContinuousOn h (closure Ω) :=
    continuousOn_boundaryConvexEnvelope hΩo hΩc hb hne hstrict hφ
  have hhfr : EqOn h φ (frontier Ω) :=
    boundaryConvexEnvelope_eqOn_frontier hΩo hΩc hb hne hstrict hφ
  suffices hΩzero : mongeAmpereMeasure (volume : Measure E) f Ω = 0 by
    ext s _
    have hcompl : mongeAmpereMeasure (volume : Measure E) f Ωᶜ = 0 := by
      simpa [f, setOf_ite_ne_top, hΩo.interior_eq] using
        mongeAmpereMeasure_compl_interior (μ := (volume : Measure E)) (f := f)
    have hle : mongeAmpereMeasure (volume : Measure E) f s ≤
        mongeAmpereMeasure (volume : Measure E) f Ω +
          mongeAmpereMeasure (volume : Measure E) f Ωᶜ :=
      (measure_mono (by rw [union_compl_self]; exact subset_univ s)).trans (measure_union_le _ _)
    rw [hΩzero, hcompl, add_zero] at hle
    exact le_antisymm hle (by simp)
  by_contra hne0
  rw [mongeAmpereMeasure_ite_apply volume hΩo (hhconv.subset subset_closure hΩc)
    AbsolutelyContinuous.rfl hΩo.measurableSet, inter_self] at hne0
  let hBar : E → EReal := fun x ↦ if x ∈ closure Ω then (h x : EReal) else ⊤
  let Z : Set E := {p | ∃ x₁ x₂, x₁ ≠ x₂ ∧
    p ∈ subdifferential (innerₗ E) hBar x₁ ∧ p ∈ subdifferential (innerₗ E) hBar x₂}
  have hnot_sub : ¬ (⋃ x ∈ Ω, {p : E | ∀ x' ∈ Ω, h x + ⟪x' - x, p⟫_ℝ ≤ h x'}) ⊆ Z := fun hsub ↦
    hne0 (measure_mono_null hsub
      (measure_setOf_exists_ne_mem_subdifferential_eq_zero volume hBar))
  obtain ⟨p, hpU, hpZ⟩ := not_subset.mp hnot_sub
  obtain ⟨x₀, hx₀, hp⟩ := mem_iUnion₂.mp hpU
  have hp_cl : ∀ y ∈ closure Ω, h x₀ + ⟪y - x₀, p⟫_ℝ ≤ h y := fun y hy ↦
    le_on_closure hp (by fun_prop) hhcont hy
  have hp_hBar : p ∈ subdifferential (innerₗ E) hBar x₀ :=
    (mem_subdifferential_ite_iff (innerₗ E) (subset_closure hx₀)).mpr fun y hy ↦ by
      simpa only [innerₗ_apply_apply] using hp_cl y hy
  have hstrict_fr : ∀ y ∈ frontier Ω, 0 < h y - (h x₀ + ⟪y - x₀, p⟫_ℝ) := fun y hy ↦ by
    refine (sub_nonneg.mpr (hp_cl y (frontier_subset_closure hy))).lt_of_ne' fun heq0 ↦ hpZ ?_
    refine ⟨x₀, y, fun hxy ↦ (hΩo.frontier_eq ▸ hy).2 (hxy ▸ hx₀), hp_hBar,
      (mem_subdifferential_ite_iff (innerₗ E) (frontier_subset_closure hy)).mpr fun z hz ↦ ?_⟩
    simp only [innerₗ_apply_apply]
    have hlin : ⟪z - x₀, p⟫_ℝ = ⟪y - x₀, p⟫_ℝ + ⟪z - y, p⟫_ℝ := by
      rw [← inner_add_left]; congr 1; abel
    linarith [hp_cl z hz]
  have hKfr : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hfrne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hne, fun h' ↦ NormedSpace.unbounded_univ ℝ E (h' ▸ hb)⟩
  have hgap_cont : ContinuousOn (fun y : E ↦ h y - (h x₀ + ⟪y - x₀, p⟫_ℝ)) (frontier Ω) :=
    (hhcont.mono frontier_subset_closure).sub (by fun_prop)
  obtain ⟨y₀, hy₀, hmin⟩ := hKfr.exists_isMinOn hfrne hgap_cont
  set ε : ℝ := (h y₀ - (h x₀ + ⟪y₀ - x₀, p⟫_ℝ)) / 2
  have hε : 0 < ε := half_pos (hstrict_fr y₀ hy₀)
  let ℓ : E → ℝ := fun y ↦ h x₀ + ⟪y - x₀, p⟫_ℝ + ε
  let w : E → ℝ := fun y ↦ max (h y) (ℓ y)
  have hℓ_conv : ConvexOn ℝ (closure Ω) ℓ :=
    (((innerSL ℝ p).toLinearMap.convexOn hΩc.closure).add_const (h x₀ - ⟪p, x₀⟫_ℝ + ε)).congr
      fun y _ ↦ by
        simp only [ℓ, Pi.add_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_sub_left]
        rw [real_inner_comm p y, real_inner_comm p x₀]
        ring
  have hw_fr : ∀ y ∈ frontier Ω, w y ≤ φ y := fun y hy ↦ by
    have hℓ_le : ℓ y ≤ h y := by
      have hm := isMinOn_iff.mp hmin y hy
      have hpos := hstrict_fr y₀ hy₀
      dsimp only [ℓ, ε]
      linarith
    calc w y = h y := max_eq_left hℓ_le
      _ ≤ φ y := (hhfr hy).le
  have hle : w x₀ ≤ h x₀ :=
    le_boundaryConvexEnvelope hΩo hΩc hb hne hφ (hhconv.sup hℓ_conv)
      (hhcont.sup (by fun_prop)) hw_fr (subset_closure hx₀)
  have hwx₀ : h x₀ + ε ≤ w x₀ := by
    have : ℓ x₀ = h x₀ + ε := by simp [ℓ]
    rw [← this]
    exact le_max_right (h x₀) (ℓ x₀)
  linarith

end FiniteDimensionalEnvelope

end BoundaryConvexEnvelope

/-! ### 3. Zero-boundary conical potential `boundaryCone` -/

section BoundaryCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **zero-boundary conical function** associated with `Ω ⊆ E` and vertex `x₀ ∈ Ω`:
`boundaryCone Ω x₀ x = gauge {v | x₀ + v ∈ Ω} (x - x₀) - 1`. For a bounded open convex domain `Ω`
and `x₀ ∈ Ω`, it is globally convex and continuous, equals `-1` at `x₀`, vanishes on `frontier Ω`,
and has Monge–Ampère measure concentrated at `x₀`. -/
def boundaryCone (Ω : Set E) (x₀ x : E) : ℝ :=
  gauge {v : E | x₀ + v ∈ Ω} (x - x₀) - 1

lemma boundaryCone_def (Ω : Set E) (x₀ : E) :
    boundaryCone Ω x₀ = fun x ↦ gauge {v : E | x₀ + v ∈ Ω} (x - x₀) - 1 := by
  ext x
  rw [boundaryCone]

@[simp, grind =]
lemma boundaryCone_apply (Ω : Set E) (x₀ x : E) :
    boundaryCone Ω x₀ x = gauge {v : E | x₀ + v ∈ Ω} (x - x₀) - 1 := by
  rw [boundaryCone]

@[grind =]
lemma boundaryCone_self (Ω : Set E) (x₀ : E) :
    boundaryCone Ω x₀ x₀ = -1 := by
  simp [boundaryCone_apply]

/-- Helper: the shifted set `{v | x₀ + v ∈ Ω}` is convex when `Ω` is convex. -/
private lemma convex_shiftedDomain {Ω : Set E} (hΩc : Convex ℝ Ω) (x₀ : E) :
    Convex ℝ {v : E | x₀ + v ∈ Ω} := by
  have heq : {v : E | x₀ + v ∈ Ω} = (-x₀) +ᵥ Ω := by
    ext v
    simp only [mem_ofPred_eq, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
  rw [heq]
  exact hΩc.vadd (-x₀)

omit [InnerProductSpace ℝ E] in
/-- Helper: the shifted set `{v | x₀ + v ∈ Ω}` is an open neighborhood of `0` when `Ω` is open and
`x₀ ∈ Ω`. -/
private lemma shiftedDomain_mem_nhds_zero {Ω : Set E} (hΩo : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    {v : E | x₀ + v ∈ Ω} ∈ 𝓝 (0 : E) := by
  have hopen : IsOpen {v : E | x₀ + v ∈ Ω} := hΩo.preimage (continuous_const.add continuous_id)
  exact hopen.mem_nhds (by simpa using hx₀)

/-- `boundaryCone Ω x₀` is globally convex on `E` for any open convex `Ω` and `x₀ ∈ Ω`. -/
theorem convexOn_boundaryCone {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ConvexOn ℝ univ (boundaryCone Ω x₀) := by
  have hs_conv := convex_shiftedDomain hΩc x₀
  have hs_abs : Absorbent ℝ {v : E | x₀ + v ∈ Ω} :=
    absorbent_nhds_zero (shiftedDomain_mem_nhds_zero hΩo hx₀)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [boundaryCone_apply, smul_eq_mul]
  have hsub : a • x + b • y - x₀ = a • (x - x₀) + b • (y - x₀) := by
    calc a • x + b • y - x₀ = a • x + b • y - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (x - x₀) + b • (y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hsub]
  have hadd := gauge_add_le hs_conv hs_abs (a • (x - x₀)) (b • (y - x₀))
  rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul] at hadd
  linarith

/-- `boundaryCone Ω x₀` is globally continuous on `E` for any open convex `Ω` and `x₀ ∈ Ω`. -/
theorem continuous_boundaryCone {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    Continuous (boundaryCone Ω x₀) := by
  rw [boundaryCone_def]
  exact ((continuous_gauge (convex_shiftedDomain hΩc x₀)
    (shiftedDomain_mem_nhds_zero hΩo hx₀)).comp (continuous_id.sub continuous_const)).sub
    continuous_const

/-- `boundaryCone Ω x₀` vanishes on `frontier Ω` for any open convex `Ω` and `x₀ ∈ Ω`. -/
theorem boundaryCone_eq_zero_of_mem_frontier {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {z : E} (hz : z ∈ frontier Ω) :
    boundaryCone Ω x₀ z = 0 := by
  rw [boundaryCone_apply, sub_eq_zero]
  rw [gauge_eq_one_iff_mem_frontier (convex_shiftedDomain hΩc x₀)
    (shiftedDomain_mem_nhds_zero hΩo hx₀)]
  have hpre : {v : E | x₀ + v ∈ Ω} = (Homeomorph.addLeft x₀) ⁻¹' Ω := rfl
  rw [hpre, ← (Homeomorph.addLeft x₀).preimage_frontier]
  simpa using hz

/-- `boundaryCone Ω x₀` is nonpositive on `closure Ω` for any open convex `Ω` and `x₀ ∈ Ω`. -/
theorem boundaryCone_nonpos_of_mem_closure {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {x : E} (hx : x ∈ closure Ω) :
    boundaryCone Ω x₀ x ≤ 0 := by
  rw [boundaryCone_apply, sub_nonpos]
  rw [gauge_le_one_iff_mem_closure (convex_shiftedDomain hΩc x₀)
    (shiftedDomain_mem_nhds_zero hΩo hx₀)]
  have hpre : {v : E | x₀ + v ∈ Ω} = (Homeomorph.addLeft x₀) ⁻¹' Ω := rfl
  rw [hpre, ← (Homeomorph.addLeft x₀).preimage_closure]
  simpa using hx

/-- `boundaryCone Ω x₀` is strictly negative on `Ω` for any open convex `Ω` and `x₀ ∈ Ω`. -/
theorem boundaryCone_neg_of_mem {Ω : Set E} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) {x : E} (hx : x ∈ Ω) :
    boundaryCone Ω x₀ x < 0 := by
  rw [boundaryCone_apply, sub_neg]
  rw [gauge_lt_one_iff_mem_interior (convex_shiftedDomain hΩc x₀)
    (shiftedDomain_mem_nhds_zero hΩo hx₀)]
  have hpre : {v : E | x₀ + v ∈ Ω} = (Homeomorph.addLeft x₀) ⁻¹' Ω := rfl
  rw [hpre, ← (Homeomorph.addLeft x₀).preimage_interior, hΩo.interior_eq]
  simpa using hx

/-- Positive radial homogeneity of `boundaryCone Ω x₀ + 1` along rays starting from `x₀`. -/
lemma boundaryCone_add_smul_sub (Ω : Set E) (x₀ x : E) {t : ℝ} (ht : 0 ≤ t) :
    boundaryCone Ω x₀ (x₀ + t • (x - x₀)) = t * (boundaryCone Ω x₀ x + 1) - 1 := by
  simp only [boundaryCone_apply, add_sub_cancel_left, gauge_smul_of_nonneg ht, smul_eq_mul,
    sub_add_cancel]

/-- **Ball containment in the vertex subdifferential of `boundaryCone`.** If `Ω ⊆ closedBall x₀ R`
with `R > 0`, then the closed ball `closedBall 0 R⁻¹` lies inside the subdifferential of
`ite Ω (boundaryCone Ω x₀)` at `x₀`. -/
theorem closedBall_subset_subdifferential_boundaryCone_self
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {R : ℝ} (hR : 0 < R) (hΩR : Ω ⊆ closedBall x₀ R) :
    closedBall (0 : E) R⁻¹ ⊆
      subdifferential (innerₗ E)
        (fun x ↦ if x ∈ Ω then (boundaryCone Ω x₀ x : EReal) else ⊤) x₀ := by
  intro p hp
  rw [mem_closedBall_zero_iff] at hp
  rw [mem_subdifferential_ite_iff (innerₗ E) hx₀]
  intro y hy
  simp only [boundaryCone_self, innerₗ_apply_apply, boundaryCone_apply]
  have hs_sub : {v : E | x₀ + v ∈ Ω} ⊆ closedBall (0 : E) R := fun v hv ↦ by
    have hmem := hΩR hv
    simpa [mem_closedBall_iff_norm] using hmem
  have hs_abs : Absorbent ℝ {v : E | x₀ + v ∈ Ω} :=
    absorbent_nhds_zero (shiftedDomain_mem_nhds_zero hΩo hx₀)
  have hgauge : ‖y - x₀‖ / R ≤ gauge {v : E | x₀ + v ∈ Ω} (y - x₀) :=
    le_gauge_of_subset_closedBall hs_abs hR.le hs_sub
  have hcs : ⟪y - x₀, p⟫_ℝ ≤ ‖y - x₀‖ / R := by
    calc ⟪y - x₀, p⟫_ℝ ≤ ‖y - x₀‖ * ‖p‖ := real_inner_le_norm (y - x₀) p
      _ ≤ ‖y - x₀‖ * R⁻¹ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ = ‖y - x₀‖ / R := (div_eq_mul_inv _ _).symm
  linarith

section BoundaryConeMeasure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Positive vertex subdifferential measure of `boundaryCone`.** For any bounded open domain `Ω`
and `x₀ ∈ Ω`, the vertex subdifferential `∂(ite Ω (boundaryCone Ω x₀))(x₀)` has strictly positive
Lebesgue measure. -/
theorem volume_subdifferential_ite_boundaryCone_self_pos
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hb : IsBounded Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    0 < (volume : Measure E)
      (subdifferential (innerₗ E)
        (fun x ↦ if x ∈ Ω then (boundaryCone Ω x₀ x : EReal) else ⊤) x₀) := by
  obtain ⟨R, hRpos, hΩR⟩ := hb.exists_pos_norm_le
  have hsub_ball : Ω ⊆ closedBall x₀ (R + ‖x₀‖) := fun y hy ↦ by
    rw [mem_closedBall_iff_norm]
    have hyR : ‖y‖ ≤ R := hΩR y hy
    linarith [norm_sub_le y x₀]
  have hR' : 0 < R + ‖x₀‖ := by positivity
  have hball := closedBall_subset_subdifferential_boundaryCone_self hΩo hx₀ hR' hsub_ball
  exact (measure_closedBall_pos volume (0 : E) (inv_pos.mpr hR')).trans_le (measure_mono hball)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Every subgradient of `ite Ω (boundaryCone Ω x₀)` at a point `x ∈ Ω` is also a subgradient at
the vertex `x₀`, because `boundaryCone Ω x₀` is affine along the ray from `x₀` through `x`. -/
private lemma subdifferential_ite_boundaryCone_subset_self
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω)
    {x₀ x : E} (hx₀ : x₀ ∈ Ω) (hx : x ∈ Ω) :
    subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω x₀ y : EReal) else ⊤) x ⊆
      subdifferential (innerₗ E)
        (fun y ↦ if y ∈ Ω then (boundaryCone Ω x₀ y : EReal) else ⊤) x₀ := by
  intro p hp
  rw [mem_subdifferential_ite_iff (innerₗ E) hx] at hp
  rw [mem_subdifferential_ite_iff (innerₗ E) hx₀]
  have h1 := hp x₀ hx₀
  simp only [boundaryCone_self, innerₗ_apply_apply] at h1
  have hmem : (fun t : ℝ ↦ x₀ + (1 + t) • (x - x₀)) ⁻¹' Ω ∈ 𝓝 (0 : ℝ) :=
    (hΩo.preimage (by fun_prop)).mem_nhds (by simpa using hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  have hxtΩ : x₀ + (1 + δ / 2) • (x - x₀) ∈ Ω := hball <| by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
  have h3 := hp (x₀ + (1 + δ / 2) • (x - x₀)) hxtΩ
  simp only [innerₗ_apply_apply] at h3
  rw [boundaryCone_add_smul_sub Ω x₀ x (by linarith)] at h3
  have hdiff : x₀ + (1 + δ / 2) • (x - x₀) - x = (δ / 2) • (x - x₀) := by
    rw [add_smul, one_smul]; abel
  rw [hdiff, real_inner_smul_left] at h3
  have hinner_eq : ⟪x - x₀, p⟫_ℝ = boundaryCone Ω x₀ x + 1 := by
    have hneg : ⟪x₀ - x, p⟫_ℝ = -⟪x - x₀, p⟫_ℝ := by rw [← inner_neg_left, neg_sub]
    rw [hneg] at h1
    have hle2 : ⟪x - x₀, p⟫_ℝ ≤ boundaryCone Ω x₀ x + 1 :=
      le_of_mul_le_mul_left (by linarith) (half_pos hδ)
    linarith
  intro y hy
  have hpy := hp y hy
  simp only [boundaryCone_self, innerₗ_apply_apply] at hpy ⊢
  have hsplit : ⟪y - x₀, p⟫_ℝ = ⟪x - x₀, p⟫_ℝ + ⟪y - x, p⟫_ℝ := by
    rw [← inner_add_left]; congr 1; abel
  linarith

/-- **Monge–Ampère measure of the zero-boundary conical function.** Let `Ω ⊆ E` be an open convex
set, `x₀ ∈ Ω`, and `μ` a measure absolutely continuous with respect to `volume`. Then the
Aleksandrov Monge–Ampère measure of `ite Ω (boundaryCone Ω x₀)` with respect to `μ` is a single
Dirac mass at `x₀` of weight `μ (∂(ite Ω (boundaryCone Ω x₀))(x₀))`. -/
theorem mongeAmpereMeasure_ite_boundaryCone
    {μ : Measure E} (hμ : μ ≪ volume)
    {Ω : Set E} [DecidablePred (· ∈ Ω)] (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    mongeAmpereMeasure μ
      (fun x ↦ if x ∈ Ω then (boundaryCone Ω x₀ x : EReal) else ⊤) =
      μ (subdifferential (innerₗ E)
        (fun x ↦ if x ∈ Ω then (boundaryCone Ω x₀ x : EReal) else ⊤) x₀) • Measure.dirac x₀ := by
  set f : E → EReal := fun x ↦ if x ∈ Ω then (boundaryCone Ω x₀ x : EReal) else ⊤
  have hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2} :=
    convexOn_iff_convex_epigraph_ite.mp
      ((convexOn_boundaryCone hΩo hΩc hx₀).subset (subset_univ Ω) hΩc)
  have hD : interior {x : E | f x ≠ ⊤} = Ω := by
    rw [setOf_ite_ne_top, hΩo.interior_eq]
  -- Every subgradient at `x ∈ Ω \ {x₀}` lies in the overlap set `Z` (hence is `μ`-null).
  let Z : Set E := {p | ∃ x₁ x₂, x₁ ≠ x₂ ∧
    p ∈ subdifferential (innerₗ E) f x₁ ∧ p ∈ subdifferential (innerₗ E) f x₂}
  have hZ0 : μ Z = 0 := hμ (measure_setOf_exists_ne_mem_subdifferential_eq_zero volume f)
  have hsub_off : subgradientImage (innerₗ E) f (Ω \ {x₀}) ⊆ Z := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := (mem_subgradientImage_iff (innerₗ E)).mp hp
    have hpx₀ := subdifferential_ite_boundaryCone_subset_self hΩo hx₀ hx.1 hpx
    exact ⟨x, x₀, hx.2, hpx, hpx₀⟩
  have hnull_off : μ (subgradientImage (innerₗ E) f (Ω \ {x₀})) = 0 :=
    measure_mono_null hsub_off hZ0
  ext s hs
  rw [mongeAmpereMeasure_apply μ hf_conv ite_ne_bot hμ hs, hD, _root_.smul_apply,
    dirac_apply' _ hs, smul_eq_mul]
  by_cases hx₀s : x₀ ∈ s
  · rw [indicator_of_mem hx₀s, Pi.one_apply, mul_one]
    have hlo : subdifferential (innerₗ E) f x₀ ⊆ subgradientImage (innerₗ E) f (s ∩ Ω) := by
      intro p hp
      exact (mem_subgradientImage_iff (innerₗ E)).mpr ⟨x₀, ⟨hx₀s, hx₀⟩, hp⟩
    have hhi : subgradientImage (innerₗ E) f (s ∩ Ω) ⊆
        subdifferential (innerₗ E) f x₀ ∪ subgradientImage (innerₗ E) f (Ω \ {x₀}) := by
      intro p hp
      obtain ⟨x, ⟨_, hxΩ⟩, hpx⟩ := (mem_subgradientImage_iff (innerₗ E)).mp hp
      rcases eq_or_ne x x₀ with rfl | hne
      · exact Or.inl hpx
      · exact Or.inr ((mem_subgradientImage_iff (innerₗ E)).mpr ⟨x, ⟨hxΩ, hne⟩, hpx⟩)
    refine le_antisymm ?_ (measure_mono hlo)
    calc μ (subgradientImage (innerₗ E) f (s ∩ Ω))
        ≤ μ (subdifferential (innerₗ E) f x₀ ∪ subgradientImage (innerₗ E) f (Ω \ {x₀})) :=
          measure_mono hhi
      _ ≤ μ (subdifferential (innerₗ E) f x₀) + μ (subgradientImage (innerₗ E) f (Ω \ {x₀})) :=
          measure_union_le _ _
      _ = μ (subdifferential (innerₗ E) f x₀) := by rw [hnull_off, add_zero]
  · rw [indicator_of_notMem hx₀s, mul_zero]
    refine measure_mono_null ?_ hnull_off
    exact subgradientImage_mono (innerₗ E) fun x hx ↦ ⟨hx.2, fun h ↦ hx₀s (h ▸ hx.1)⟩

end BoundaryConeMeasure

end BoundaryCone

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: the open unit disk in `ℝ²` satisfies `HasStrictSupportingHyperplanes`,
its Dirichlet convex envelope for a constant boundary datum is constant with zero Monge–Ampère
measure, and its centered conical potential has strictly positive vertex subdifferential measure. -/
theorem witness_unitBall_fin2_strictSupporting_envelope_cone
    [DecidablePred (· ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)] :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    HasStrictSupportingHyperplanes Ω ∧
    boundaryConvexEnvelope Ω (fun _ ↦ (1 : ℝ)) 0 = 1 ∧
    mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ if x ∈ Ω then (boundaryConvexEnvelope Ω (fun _ ↦ (1 : ℝ)) x : EReal) else ⊤) = 0 ∧
    boundaryCone Ω 0 0 = -1 ∧
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun x ↦ if x ∈ Ω then (boundaryCone Ω 0 x : EReal) else ⊤) 0) := by
  dsimp only
  have hstrict : HasStrictSupportingHyperplanes (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    hasStrictSupportingHyperplanes_ball 0 1
  have hne : (ball (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty := ⟨0, mem_ball_self zero_lt_one⟩
  have h0cl : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    subset_closure (mem_ball_self zero_lt_one)
  have henv : boundaryConvexEnvelope (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) (fun _ ↦ (1 : ℝ)) 0 =
      1 := by
    refine le_antisymm ?_ ?_
    · simpa using boundaryConvexEnvelope_le_affine isOpen_ball (convex_ball 0 1) isBounded_ball hne
        (φ := fun _ ↦ (1 : ℝ)) continuousOn_const (p := 0) (c := 1) (fun _ _ ↦ by simp) h0cl
    · simpa using affine_le_boundaryConvexEnvelope isOpen_ball (convex_ball 0 1) isBounded_ball hne
        (φ := fun _ ↦ (1 : ℝ)) continuousOn_const (p := 0) (c := 1) (fun _ _ ↦ by simp) h0cl
  have hMA0 := mongeAmpereMeasure_ite_boundaryConvexEnvelope_eq_zero isOpen_ball (convex_ball 0 1)
    isBounded_ball hne hstrict (φ := fun _ ↦ (1 : ℝ)) continuousOn_const
  exact ⟨hstrict, henv, hMA0, boundaryCone_self _ _,
    volume_subdifferential_ite_boundaryCone_self_pos isOpen_ball isBounded_ball
      (mem_ball_self zero_lt_one)⟩

/-- Negative witness: the open unit square `(0, 1)² ⊆ ℝ²` fails `HasStrictSupportingHyperplanes`
at the midpoint `(1/2, 0)` of its bottom edge, because any linear functional nonpositive on the
segment `[0, 1] × {0}` cannot be strictly negative at both `(0, 0)` and `(1, 0)`. -/
theorem witness_not_hasStrictSupportingHyperplanes_unitSquare_fin2 :
    ¬ HasStrictSupportingHyperplanes
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1} := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}
  intro hstrict
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hcl_of : ∀ (x : EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1) → x ∈ closure S := fun x hx ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 4) (ε / 4)
    have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
    let y : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i ↦ (1 - δ) * x i + δ * (1 / 2))
    refine ⟨y, fun i ↦ ?_, ?_⟩
    · have hxi := hx i
      have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
      change (1 - δ) * x i + δ * (1 / 2) ∈ Ioo (0 : ℝ) 1
      constructor <;> nlinarith [hxi.1, hxi.2]
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hterm : ∀ i : Fin 2, ‖(x - y) i‖ ^ 2 ≤ (δ / 2) ^ 2 := fun i ↦ by
        have hxi := hx i
        change ‖x i - ((1 - δ) * x i + δ * (1 / 2))‖ ^ 2 ≤ (δ / 2) ^ 2
        rw [Real.norm_eq_abs, sq_abs,
          show x i - ((1 - δ) * x i + δ * (1 / 2)) = δ * (x i - 1 / 2) by ring, mul_pow]
        have habs : (x i - 1 / 2) ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [hxi.1, hxi.2]
        nlinarith [sq_nonneg δ]
      have hsum : ∑ i : Fin 2, ‖(x - y) i‖ ^ 2 ≤ δ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ hterm i).trans (by simp; nlinarith [sq_nonneg δ])
      have hsqrt : Real.sqrt (∑ i : Fin 2, ‖(x - y) i‖ ^ 2) ≤ δ :=
        (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hδpos.le)
      linarith [min_le_right (1 / 4 : ℝ) (ε / 4)]
  have hSopen : IsOpen S := by
    rw [show S = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Ioo (0 : ℝ) 1 by
      ext x; simp [S]]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
  have hx₀fr : x₀ ∈ frontier S :=
    hSopen.frontier_eq.symm ▸ ⟨hcl_of x₀ fun i ↦ by fin_cases i <;> norm_num [x₀], fun h ↦ by
      have h1 := (h 1).1; simp [x₀] at h1⟩
  obtain ⟨q, hq⟩ := hasStrictSupportingHyperplanes_iff.mp hstrict x₀ hx₀fr
  have hqa : ⟪q, a - x₀⟫_ℝ < 0 := hq a (hcl_of a fun i ↦ by fin_cases i <;> norm_num [a]) fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [a, x₀] at h0
  have hqb : ⟪q, b - x₀⟫_ℝ < 0 := hq b (hcl_of b fun i ↦ by fin_cases i <;> norm_num [b]) fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [b, x₀] at h0
  have hsum_zero : (a - x₀) + (b - x₀) = 0 := by ext i; fin_cases i <;> norm_num [a, b, x₀]
  have hinner_sum : ⟪q, a - x₀⟫_ℝ + ⟪q, b - x₀⟫_ℝ = 0 := by
    rw [← inner_add_right, hsum_zero, inner_zero_right]
  linarith

end Witnesses

end TauCeti
