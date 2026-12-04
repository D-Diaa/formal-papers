/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticPDE.C11BoundaryCalculus
public import PaperLib.Analysis.PDE.AlexandrovDirichlet.ExtremalSlope
public import TauCeti.Analysis.Convex.FenchelMoreau

import PaperLib.Analysis.Convex.SmoothGauge
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Interior and Boundary Subgradient Images and Extremal-Slope Determination

Let `Ω` be an open convex domain in a finite-dimensional real inner product space `E`. This module
introduces the interior subgradient image `interiorSubgradImage Ω u`, boundary subgradient image
`boundarySubgradImage Ω u`, boundary slope image `boundarySlopeImage Ω u ν gτ`, and boundary
Legendre maximizer set `boundaryLegendreMaximizers Ω ψ p`, bridges the Legendre–Fenchel conjugate
`fenchelConjugate (innerₗ E) (lscConvexExt Ω u)` with Fenchel–Moreau involution and the five-way
subgradient reciprocity equivalence, proves that `boundarySlopeImage` is Lebesgue null on bounded
`C^{1,1}` domains with `C^{1,1}` boundary data, and proves that the Cauchy pair `(φ, q_u)` on a
bounded strictly convex `C¹` / `C^{1,1}` domain determines `interiorSubgradImage Ω u` outside
`boundarySlopeImage` and hence up to Lebesgue measure zero.

## Main declarations

* `TauCeti.interiorSubgradImage`, `TauCeti.boundarySubgradImage`,
  `TauCeti.boundarySlopeImage`, `TauCeti.boundaryLegendreMaximizers`,
  `TauCeti.boundaryLegendreMaximizers_nonempty`, `TauCeti.isCompact_boundaryLegendreMaximizers`,
  `TauCeti.interiorSubgradImage_eq_biUnion_relSubdiff`,
  `TauCeti.boundarySlopeImage_subset_boundarySubgradImage`,
  `TauCeti.boundarySubgradImage_eq_biUnion_ray`,
  `TauCeti.biUnion_closure_relSubdiff_eq_union`.
* `TauCeti.fenchelConjugate_lscConvexExt_eq_iSup`,
  `TauCeti.convex_epigraph_fenchelConjugate_lscConvexExt`,
  `TauCeti.lowerSemicontinuous_fenchelConjugate_lscConvexExt`,
  `TauCeti.fenchelConjugate_lscConvexExt_ne_bot`,
  `TauCeti.exists_fenchelConjugate_lscConvexExt_ne_top`,
  `TauCeti.fenchelConjugate_fenchelConjugate_lscConvexExt`,
  `TauCeti.legendreTransform_subdifferential_tfae`.
* `TauCeti.volume_boundarySlopeImage_eq_zero`.
* `TauCeti.notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer`,
  `TauCeti.interiorSubgradImage_sdiff_boundarySlopeImage_eq`,
  `TauCeti.volume_symmDiff_interiorSubgradImage_eq_zero`.
* `TauCeti.exists_unitBall_quadratic_interiorSubgradImage_witness`,
  `TauCeti.exists_unitBall_different_slope_symmDiff_volume_pos`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal Gradient NNReal RealInnerProductSpace symmDiff

namespace TauCeti

/-! ### 1. Interior, Boundary, and Extremal-Slope Subgradient Images -/

section SubdiffImages

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The interior subdifferential image `D_u = ∂u(Ω)` of `u : E → ℝ` over `Ω : Set E`, defined via
`subgradientImage (innerₗ E)` of `u` extended by `⊤` outside `Ω`. -/
def interiorSubgradImage (Ω : Set E) (u : E → ℝ) : Set E := by
  classical
  exact subgradientImage (innerₗ E) (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) Ω

/-- Unfolding equality for `TauCeti.interiorSubgradImage`. -/
theorem interiorSubgradImage_def (Ω : Set E) (u : E → ℝ) :
    interiorSubgradImage Ω u = by
      classical
      exact subgradientImage (innerₗ E) (fun z ↦ if z ∈ Ω then (u z : EReal) else ⊤) Ω := (rfl)

@[simp, grind =]
theorem mem_interiorSubgradImage_iff {Ω : Set E} {u : E → ℝ} {p : E} :
    p ∈ interiorSubgradImage Ω u ↔ ∃ x ∈ Ω, ∀ y ∈ Ω, u x + ⟪p, y - x⟫_ℝ ≤ u y := by
  classical
  rw [interiorSubgradImage_def, mem_subgradientImage_iff]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ mem_subdifferential_innerₗ_ite_iff hx

/-- Decomposition `D_u = ⋃ x ∈ Ω, relSubdiff Ω u x` (`eq:equal-interior`). -/
theorem interiorSubgradImage_eq_biUnion_relSubdiff (Ω : Set E) (u : E → ℝ) :
    interiorSubgradImage Ω u = ⋃ x ∈ Ω, relSubdiff Ω u x := by
  classical
  ext p
  simp only [interiorSubgradImage_def, mem_subgradientImage_iff, mem_iUnion, exists_prop]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦
    (congrArg (p ∈ ·) (relSubdiff_eq_subdifferential_of_mem hx)).symm.to_iff

/-- The boundary subdifferential image `B_u = ⋃ x ∈ frontier Ω, relSubdiff Ω u x`
(`eq:bdry-subdiff-image`). -/
def boundarySubgradImage (Ω : Set E) (u : E → ℝ) : Set E :=
  ⋃ x ∈ frontier Ω, relSubdiff Ω u x

/-- Unfolding equality for `TauCeti.boundarySubgradImage`. -/
theorem boundarySubgradImage_def (Ω : Set E) (u : E → ℝ) :
    boundarySubgradImage Ω u = ⋃ x ∈ frontier Ω, relSubdiff Ω u x := (rfl)

@[simp, grind =]
theorem mem_boundarySubgradImage_iff {Ω : Set E} {u : E → ℝ} {p : E} :
    p ∈ boundarySubgradImage Ω u ↔ ∃ x ∈ frontier Ω, p ∈ relSubdiff Ω u x := by
  simp only [boundarySubgradImage_def, mem_iUnion, exists_prop]

/-- Decomposition of the full relative subdifferential image over `closure Ω`: for open `Ω`,
`⋃ x ∈ closure Ω, relSubdiff Ω u x = interiorSubgradImage Ω u ∪ boundarySubgradImage Ω u`. -/
theorem biUnion_closure_relSubdiff_eq_union {Ω : Set E} (hΩ : IsOpen Ω) (u : E → ℝ) :
    (⋃ x ∈ closure Ω, relSubdiff Ω u x) = interiorSubgradImage Ω u ∪ boundarySubgradImage Ω u := by
  have hcl : closure Ω = Ω ∪ frontier Ω := by
    ext x
    by_cases hx : x ∈ Ω
    · exact ⟨fun _ ↦ Or.inl hx, fun _ ↦ subset_closure hx⟩
    · simp [frontier, hΩ.interior_eq, hx]
  rw [hcl, Set.biUnion_union, interiorSubgradImage_eq_biUnion_relSubdiff, boundarySubgradImage_def]

/-- The boundary slope image `S_u = {gτ x + (q_u x).toReal • ν x | x ∈ frontier Ω ∧ q_u x < ⊤}`
(`eq:S`). -/
def boundarySlopeImage (Ω : Set E) (u : E → ℝ) (ν gτ : E → E) : Set E :=
  {p : E | ∃ x ∈ frontier Ω, extremalBoundarySlope Ω u ν gτ x < ⊤ ∧
    p = gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x}

/-- Unfolding equality for `TauCeti.boundarySlopeImage`. -/
theorem boundarySlopeImage_def (Ω : Set E) (u : E → ℝ) (ν gτ : E → E) :
    boundarySlopeImage Ω u ν gτ =
      {p : E | ∃ x ∈ frontier Ω, extremalBoundarySlope Ω u ν gτ x < ⊤ ∧
        p = gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x} := (rfl)

@[simp, grind =]
theorem mem_boundarySlopeImage_iff {Ω : Set E} {u : E → ℝ} {ν gτ : E → E} {p : E} :
    p ∈ boundarySlopeImage Ω u ν gτ ↔
      ∃ x ∈ frontier Ω, extremalBoundarySlope Ω u ν gτ x < ⊤ ∧
        p = gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x := Iff.rfl

/-- Inclusion `S_u ⊆ B_u` (`eq:S`): when `u` is continuous on `closure Ω` and on `frontier Ω` `ν`
is a supporting outward unit normal orthogonal to `gτ` with an inward ray entering `Ω`, every
point of `boundarySlopeImage Ω u ν gτ` belongs to `boundarySubgradImage Ω u`. -/
theorem boundarySlopeImage_subset_boundarySubgradImage {Ω : Set E} {u : E → ℝ} {ν gτ : E → E}
    (hu : ContinuousOn u (closure Ω))
    (hν_norm : ∀ x ∈ frontier Ω, ‖ν x‖ = 1)
    (hgτ_orth : ∀ x ∈ frontier Ω, ⟪gτ x, ν x⟫_ℝ = 0)
    (hsupp : ∀ x ∈ frontier Ω, ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∀ x ∈ frontier Ω, ∃ r > (0 : ℝ), x - r • ν x ∈ Ω) :
    boundarySlopeImage Ω u ν gτ ⊆ boundarySubgradImage Ω u := by
  rintro p ⟨x, hxf, hq_lt, rfl⟩
  exact mem_boundarySubgradImage_iff.2 ⟨x, hxf,
    add_toReal_extremalBoundarySlope_smul_mem_relSubdiff hu (hν_norm x hxf) (hgτ_orth x hxf)
      (hsupp x hxf) (hinward x hxf) hq_lt⟩

/-- Normal-ray decomposition of `boundarySubgradImage`:
`B_u = ⋃ x ∈ {x ∈ frontier Ω | q_u x < ⊤}, {gτ x + ((q_u x).toReal + s) • ν x | 0 ≤ s}`. -/
theorem boundarySubgradImage_eq_biUnion_ray {Ω : Set E} {u : E → ℝ} {ν gτ : E → E}
    (hu : ContinuousOn u (closure Ω))
    (hν_norm : ∀ x ∈ frontier Ω, ‖ν x‖ = 1)
    (hgτ_orth : ∀ x ∈ frontier Ω, ⟪gτ x, ν x⟫_ℝ = 0)
    (hsupp : ∀ x ∈ frontier Ω, ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∀ x ∈ frontier Ω, ∃ r > (0 : ℝ), x - r • ν x ∈ Ω)
    (htan : ∀ x ∈ frontier Ω, ∀ p ∈ relSubdiff Ω u x, ∀ τ : E,
      ⟪τ, ν x⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪gτ x, τ⟫_ℝ) :
    boundarySubgradImage Ω u =
      ⋃ x ∈ {x ∈ frontier Ω | extremalBoundarySlope Ω u ν gτ x < ⊤},
        {p : E | ∃ s : ℝ, 0 ≤ s ∧
          p = gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x + s • ν x} := by
  ext p
  simp only [mem_boundarySubgradImage_iff, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨x, hxf, hp⟩
    rw [relSubdiff_eq_normal_ray hu (hν_norm x hxf) (hgτ_orth x hxf) (hsupp x hxf)
      (hinward x hxf) (htan x hxf)] at hp
    rcases hp with ⟨a, ha, rfl⟩
    have hq_lt : extremalBoundarySlope Ω u ν gτ x < ⊤ := ha.trans_lt (EReal.coe_lt_top a)
    have hq_bot := extremalBoundarySlope_ne_bot hu (hν_norm x hxf) (hgτ_orth x hxf) (hinward x hxf)
    have hle : (extremalBoundarySlope Ω u ν gτ x).toReal ≤ a :=
      EReal.coe_le_coe_iff.1 (EReal.coe_toReal hq_lt.ne hq_bot ▸ ha)
    refine ⟨x, ⟨hxf, hq_lt⟩, a - (extremalBoundarySlope Ω u ν gτ x).toReal, sub_nonneg.2 hle, ?_⟩
    rw [sub_smul]; abel
  · rintro ⟨x, ⟨hxf, hq_lt⟩, s, hs, rfl⟩
    refine ⟨x, hxf, ?_⟩
    rw [relSubdiff_eq_normal_ray hu (hν_norm x hxf) (hgτ_orth x hxf) (hsupp x hxf)
      (hinward x hxf) (htan x hxf)]
    have hq_bot := extremalBoundarySlope_ne_bot hu (hν_norm x hxf) (hgτ_orth x hxf) (hinward x hxf)
    refine ⟨(extremalBoundarySlope Ω u ν gτ x).toReal + s, ?_, by rw [add_smul, add_assoc]⟩
    conv_lhs => rw [← EReal.coe_toReal hq_lt.ne hq_bot]
    exact EReal.coe_le_coe_iff.2 (by linarith)

/-- The set of boundary Legendre maximizers
`𝒳_ψ(p) = {x ∈ frontier Ω | ∀ y ∈ frontier Ω, ⟪p, y⟫_ℝ - ψ y ≤ ⟪p, x⟫_ℝ - ψ x}`. -/
def boundaryLegendreMaximizers (Ω : Set E) (ψ : E → ℝ) (p : E) : Set E :=
  {x ∈ frontier Ω | ∀ y ∈ frontier Ω, ⟪p, y⟫_ℝ - ψ y ≤ ⟪p, x⟫_ℝ - ψ x}

/-- Unfolding equality for `TauCeti.boundaryLegendreMaximizers`. -/
theorem boundaryLegendreMaximizers_def (Ω : Set E) (ψ : E → ℝ) (p : E) :
    boundaryLegendreMaximizers Ω ψ p =
      {x ∈ frontier Ω | ∀ y ∈ frontier Ω, ⟪p, y⟫_ℝ - ψ y ≤ ⟪p, x⟫_ℝ - ψ x} := (rfl)

@[simp, grind =]
theorem mem_boundaryLegendreMaximizers_iff {Ω : Set E} {ψ : E → ℝ} {p x : E} :
    x ∈ boundaryLegendreMaximizers Ω ψ p ↔
      x ∈ frontier Ω ∧ ∀ y ∈ frontier Ω, ⟪p, y⟫_ℝ - ψ y ≤ ⟪p, x⟫_ℝ - ψ x := Iff.rfl

/-- Every boundary Legendre maximizer lies in `frontier Ω`. -/
theorem boundaryLegendreMaximizers_subset_frontier (Ω : Set E) (ψ : E → ℝ) (p : E) :
    boundaryLegendreMaximizers Ω ψ p ⊆ frontier Ω := fun _ hx ↦ hx.1

/-- For compact nonempty `frontier Ω` and `ψ` continuous on `frontier Ω`, the boundary Legendre
maximizer set `boundaryLegendreMaximizers Ω ψ p` is nonempty. -/
theorem boundaryLegendreMaximizers_nonempty {Ω : Set E}
    (hcpt : IsCompact (frontier Ω)) (hne : (frontier Ω).Nonempty)
    {ψ : E → ℝ} (hψ : ContinuousOn ψ (frontier Ω)) (p : E) :
    (boundaryLegendreMaximizers Ω ψ p).Nonempty := by
  have hcont : ContinuousOn (fun y : E ↦ ⟪p, y⟫_ℝ - ψ y) (frontier Ω) :=
    (continuous_const.inner continuous_id).continuousOn.sub hψ
  obtain ⟨x, hxf, hmax⟩ := hcpt.exists_isMaxOn hne hcont
  exact ⟨x, hxf, fun y hy ↦ isMaxOn_iff.mp hmax y hy⟩

/-- For compact `frontier Ω` and `ψ` continuous on `frontier Ω`, `boundaryLegendreMaximizers Ω ψ p`
is compact. -/
theorem isCompact_boundaryLegendreMaximizers {Ω : Set E}
    (hcpt : IsCompact (frontier Ω)) {ψ : E → ℝ} (hψ : ContinuousOn ψ (frontier Ω)) (p : E) :
    IsCompact (boundaryLegendreMaximizers Ω ψ p) := by
  have hcont : ContinuousOn (fun y : E ↦ ⟪p, y⟫_ℝ - ψ y) (frontier Ω) :=
    (continuous_const.inner continuous_id).continuousOn.sub hψ
  have heq : boundaryLegendreMaximizers Ω ψ p =
      frontier Ω ∩ ⋂ y ∈ frontier Ω, {x ∈ frontier Ω | ⟪p, y⟫_ℝ - ψ y ≤ ⟪p, x⟫_ℝ - ψ x} := by
    ext x
    simp only [mem_boundaryLegendreMaximizers_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨hxf, h⟩ ↦ ⟨hxf, fun y hy ↦ ⟨hxf, h y hy⟩⟩,
      fun ⟨hxf, h⟩ ↦ ⟨hxf, fun y hy ↦ (h y hy).2⟩⟩
  refine hcpt.of_isClosed_subset ?_ (boundaryLegendreMaximizers_subset_frontier Ω ψ p)
  rw [heq]
  exact isClosed_frontier.inter
    (isClosed_biInter fun _ _ ↦ hcont.preimage_isClosed_of_isClosed isClosed_frontier isClosed_Ici)

end InnerProduct

section FiniteDimensionalHull

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Decomposition and convex-hull bound for the full relative subdifferential image**
(`eq:whole-subdiff`): for open convex `Ω ⊆ E` and convex `u` continuous on `closure Ω`,
`⋃ x ∈ closure Ω, relSubdiff Ω u x` is contained in the union of the closed convex hull of
`(∇ u) '' {x ∈ Ω | DifferentiableAt ℝ u x}` and the outward boundary normal rays. -/
theorem biUnion_closure_relSubdiff_subset_closure_convexHull_union_rays
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} (hu_conv : ConvexOn ℝ Ω u)
    (hu_cont : ContinuousOn u (closure Ω)) {ν gτ : E → E}
    (hν_norm : ∀ x ∈ frontier Ω, ‖ν x‖ = 1)
    (hgτ_orth : ∀ x ∈ frontier Ω, ⟪gτ x, ν x⟫_ℝ = 0)
    (hsupp : ∀ x ∈ frontier Ω, ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0)
    (hinward : ∀ x ∈ frontier Ω, ∃ r > (0 : ℝ), x - r • ν x ∈ Ω)
    (htan : ∀ x ∈ frontier Ω, ∀ p ∈ relSubdiff Ω u x, ∀ τ : E,
      ⟪τ, ν x⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪gτ x, τ⟫_ℝ) :
    (⋃ x ∈ closure Ω, relSubdiff Ω u x) ⊆
      closure (convexHull ℝ ((∇ u) '' {x ∈ Ω | DifferentiableAt ℝ u x})) ∪
        ⋃ x ∈ {x ∈ frontier Ω | extremalBoundarySlope Ω u ν gτ x < ⊤},
          {p : E | ∃ s : ℝ, 0 ≤ s ∧
            p = gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x + s • ν x} := by
  classical
  rw [biUnion_closure_relSubdiff_eq_union hΩ u,
    boundarySubgradImage_eq_biUnion_ray hu_cont hν_norm hgτ_orth hsupp hinward htan,
    interiorSubgradImage_def]
  exact Set.union_subset_union_left _
    (subgradientImage_ite_subset_closure_convexHull_gradient hΩ hu_conv)

end FiniteDimensionalHull

end SubdiffImages

/-! ### 2. Legendre Transform Bridge and Five-Way Subgradient Equivalence -/

section LegendreTransform

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Properness, convexity, and lower semicontinuity of the Legendre transform**
(`prop:legendre-transform`(i)): for any `v : E → EReal` with convex real epigraph, never `⊥`, and
finite at least at one point, `fenchelConjugate (innerₗ E) v` has convex real epigraph, is lower
semicontinuous, never takes `⊥`, and is finite at least at one point (provided `v` is also lower
semicontinuous). -/
theorem proper_convex_lsc_fenchelConjugate_innerₗ {v : E → EReal}
    (hv_conv : Convex ℝ {q : E × ℝ | v q.1 ≤ (q.2 : EReal)})
    (hv_lsc : LowerSemicontinuous v) (hv_bot : ∀ x, v x ≠ ⊥) (hv_dom : ∃ x₀, v x₀ ≠ ⊤) :
    Convex ℝ {q : E × ℝ | fenchelConjugate (innerₗ E) v q.1 ≤ (q.2 : EReal)} ∧
      LowerSemicontinuous (fenchelConjugate (innerₗ E) v) ∧
      (∀ p, fenchelConjugate (innerₗ E) v p ≠ ⊥) ∧
      (∃ p₀, fenchelConjugate (innerₗ E) v p₀ ≠ ⊤) := by
  obtain ⟨x₀, hx₀⟩ := hv_dom
  refine ⟨convex_epigraph_fenchelConjugate (innerₗ E) v,
    lowerSemicontinuous_fenchelConjugate_innerₗ v,
    fun p ↦ fenchelConjugate_ne_bot (innerₗ E) hx₀ p, ?_⟩
  have hlt : (((v x₀).toReal - 1 : ℝ) : EReal) < v x₀ := by
    conv_rhs => rw [← EReal.coe_toReal hx₀ (hv_bot x₀)]
    exact EReal.coe_lt_coe_iff.2 (sub_one_lt _)
  obtain ⟨ℓ, c, hle, _⟩ := exists_affine_le_of_lt hv_conv hv_lsc hv_bot hlt
  let p₀ : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  refine ⟨p₀, ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) ?_⟩
  refine fenchelConjugate_le (innerₗ E) fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
  exact hle x

/-- **Five-way Legendre–Fenchel subgradient reciprocity equivalence**
(`prop:legendre-transform`(iii)): for a proper convex lower-semicontinuous function `v : E → EReal`
on a complete real inner product space `E`, and for any `x, p : E`, the following five conditions
are equivalent:
1. `p ∈ subdifferential (innerₗ E) v x`,
2. `x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) v) p`,
3. `(∀ z, (⟪p, z⟫_ℝ : EReal) - v z ≤ (⟪p, x⟫_ℝ : EReal) - v x) ∧
     fenchelConjugate (innerₗ E) v p = (⟪p, x⟫_ℝ : EReal) - v x`,
4. `(∀ q, (⟪q, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v q ≤
       (⟪p, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v p) ∧
     fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) v) x =
       (⟪p, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v p`,
5. `v x + fenchelConjugate (innerₗ E) v p = (⟪p, x⟫_ℝ : EReal)`. -/
theorem legendreTransform_subdifferential_tfae {v : E → EReal}
    (hv_conv : Convex ℝ {q : E × ℝ | v q.1 ≤ (q.2 : EReal)})
    (hv_lsc : LowerSemicontinuous v) (hv_bot : ∀ z, v z ≠ ⊥) (hv_dom : ∃ z₀, v z₀ ≠ ⊤)
    (x p : E) :
    List.TFAE
      [p ∈ subdifferential (innerₗ E) v x,
       x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) v) p,
       (∀ z : E, (⟪p, z⟫_ℝ : EReal) - v z ≤ (⟪p, x⟫_ℝ : EReal) - v x) ∧
         fenchelConjugate (innerₗ E) v p = (⟪p, x⟫_ℝ : EReal) - v x,
       (∀ q : E, (⟪q, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v q ≤
           (⟪p, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v p) ∧
         fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) v) x =
           (⟪p, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v p,
       v x + fenchelConjugate (innerₗ E) v p = (⟪p, x⟫_ℝ : EReal)] := by
  obtain ⟨z₀, hz₀⟩ := hv_dom
  have hbot_vstar : ∀ q, fenchelConjugate (innerₗ E) v q ≠ ⊥ :=
    fun q ↦ fenchelConjugate_ne_bot (innerₗ E) hz₀ q
  obtain ⟨_, _, _, q₀, hq₀_top⟩ :=
    proper_convex_lsc_fenchelConjugate_innerₗ hv_conv hv_lsc hv_bot ⟨z₀, hz₀⟩
  have hbiconj : fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) v) = v :=
    fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hv_conv hv_lsc hv_bot
  have h12 : x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) v) p ↔
      p ∈ subdifferential (innerₗ E) v x := by
    have hiff := mem_subdifferential_fenchelConjugate_iff (innerₗ E) (f := v) (x := x) (y := p)
      (by rw [flip_innerₗ, hbiconj])
    rwa [flip_innerₗ] at hiff
  have h15 : p ∈ subdifferential (innerₗ E) v x ↔
      v x + fenchelConjugate (innerₗ E) v p = (⟪p, x⟫_ℝ : EReal) := by
    rw [mem_subdifferential_iff_add_fenchelConjugate_eq, innerₗ_apply_apply, real_inner_comm]
  have h13 : p ∈ subdifferential (innerₗ E) v x ↔
      (∀ z : E, (⟪p, z⟫_ℝ : EReal) - v z ≤ (⟪p, x⟫_ℝ : EReal) - v x) ∧
        fenchelConjugate (innerₗ E) v p = (⟪p, x⟫_ℝ : EReal) - v x := by
    constructor
    · intro hp
      have heq := fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hp
      rw [innerₗ_apply_apply, real_inner_comm] at heq
      refine ⟨fun z ↦ ?_, heq⟩
      have hsub := sub_le_fenchelConjugate (innerₗ E) v z p
      rwa [innerₗ_apply_apply, real_inner_comm, heq] at hsub
    · rintro ⟨hmax, _⟩
      have htop : v x ≠ ⊤ := fun hx_top ↦ by
        have hz := hmax z₀
        rw [hx_top, EReal.sub_top, le_bot_iff, sub_eq_add_neg, EReal.add_eq_bot_iff,
          EReal.neg_eq_bot_iff] at hz
        exact hz.elim (EReal.coe_ne_bot _) hz₀
      let r : ℝ := (v x).toReal
      have hr : v x = (r : EReal) := (EReal.coe_toReal htop (hv_bot x)).symm
      rw [mem_subdifferential_iff_forall_sub_le (innerₗ E) hr]
      intro z
      have hz := hmax z
      rw [hr, ← EReal.coe_sub] at hz
      simpa [innerₗ_apply_apply, real_inner_comm] using hz
  have h24 : x ∈ subdifferential (innerₗ E) (fenchelConjugate (innerₗ E) v) p ↔
      (∀ q : E, (⟪q, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v q ≤
          (⟪p, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v p) ∧
        fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) v) x =
          (⟪p, x⟫_ℝ : EReal) - fenchelConjugate (innerₗ E) v p := by
    constructor
    · intro hx
      have heq := fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hx
      rw [innerₗ_apply_apply] at heq
      refine ⟨fun q ↦ ?_, heq⟩
      have hsub := sub_le_fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) v) q x
      rwa [innerₗ_apply_apply, heq] at hsub
    · rintro ⟨hmax, _⟩
      have htop : fenchelConjugate (innerₗ E) v p ≠ ⊤ := fun hp_top ↦ by
        have hq := hmax q₀
        rw [hp_top, EReal.sub_top, le_bot_iff, sub_eq_add_neg, EReal.add_eq_bot_iff,
          EReal.neg_eq_bot_iff] at hq
        exact hq.elim (EReal.coe_ne_bot _) hq₀_top
      let s : ℝ := (fenchelConjugate (innerₗ E) v p).toReal
      have hs : fenchelConjugate (innerₗ E) v p = (s : EReal) :=
        (EReal.coe_toReal htop (hbot_vstar p)).symm
      rw [mem_subdifferential_iff_forall_sub_le (innerₗ E) hs]
      intro q
      have hq := hmax q
      rw [hs, ← EReal.coe_sub] at hq
      simpa [innerₗ_apply_apply] using hq
  tfae_have 1 ↔ 2 := h12.symm
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 4 := h24
  tfae_have 1 ↔ 5 := h15
  tfae_finish

end Hilbert

section LscConvexExtBridge

section InnerProductConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Supremum formula over `Ω` for the Legendre–Fenchel conjugate of `lscConvexExt Ω u`
(`def:Legendre-transform`): for an open set `Ω ⊆ E` and any `u : E → ℝ`,
`fenchelConjugate (innerₗ E) (lscConvexExt Ω u) p = ⨆ x ∈ Ω, ((⟪p, x⟫_ℝ - u x : ℝ) : EReal)`. -/
theorem fenchelConjugate_lscConvexExt_eq_iSup {Ω : Set E} (hΩ : IsOpen Ω) (u : E → ℝ) (p : E) :
    fenchelConjugate (innerₗ E) (lscConvexExt Ω u) p =
      ⨆ x ∈ Ω, ((⟪p, x⟫_ℝ - u x : ℝ) : EReal) := by
  set S : EReal := ⨆ x ∈ Ω, ((⟪p, x⟫_ℝ - u x : ℝ) : EReal)
  refine le_antisymm (fenchelConjugate_le (innerₗ E) fun x ↦ ?_) (iSup₂_le fun x hxΩ ↦ ?_)
  · by_cases hxΩ : x ∈ Ω
    · rw [lscConvexExt_eq_of_mem hxΩ, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub]
      exact le_iSup₂_of_le x hxΩ le_rfl
    · by_cases hxf : x ∈ frontier Ω
      · rw [lscConvexExt_eq_liminf_of_isOpen hΩ hxf, innerₗ_apply_apply, real_inner_comm,
          EReal.coe_sub_le_comm]
        have hne_bot : NeBot (𝓝[Ω] x) :=
          mem_closure_iff_nhdsWithin_neBot.1 (frontier_subset_closure hxf)
        have hS_bound : ∀ y ∈ Ω, (⟪p, y⟫_ℝ : EReal) - S ≤ (u y : EReal) := fun y hy ↦ by
          rw [EReal.coe_sub_le_comm, ← EReal.coe_sub]
          exact le_iSup₂_of_le y hy le_rfl
        generalize hS_eq : S = s at hS_bound
        induction s with
        | bot =>
          obtain ⟨y, hyΩ⟩ := Filter.Eventually.exists (self_mem_nhdsWithin (s := Ω) (a := x))
          have hy := hS_bound y hyΩ
          rw [EReal.coe_sub_bot, top_le_iff] at hy
          exact absurd hy (EReal.coe_ne_top _)
        | top =>
          rw [EReal.sub_top]
          exact bot_le
        | coe r =>
          rw [← EReal.coe_sub]
          have hc : Continuous fun y : E ↦ ((⟪p, y⟫_ℝ - r : ℝ) : EReal) :=
            continuous_coe_real_ereal.comp ((continuous_const.inner continuous_id).sub
              continuous_const)
          have htend : Tendsto (fun y : E ↦ ((⟪p, y⟫_ℝ - r : ℝ) : EReal)) (𝓝[Ω] x)
              (𝓝 ((⟪p, x⟫_ℝ - r : ℝ) : EReal)) :=
            hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          rw [← htend.liminf_eq]
          refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [self_mem_nhdsWithin] with y hyΩ
          simpa only [← EReal.coe_sub] using hS_bound y hyΩ
      · have hxc : x ∉ closure Ω := fun hc ↦ hxf ⟨hc, by rwa [hΩ.interior_eq]⟩
        rw [lscConvexExt_eq_top_of_notMem_closure hxc, EReal.sub_top]
        exact bot_le
  · have hsub := sub_le_fenchelConjugate (innerₗ E) (lscConvexExt Ω u) x p
    rwa [lscConvexExt_eq_of_mem hxΩ, innerₗ_apply_apply, real_inner_comm, ← EReal.coe_sub] at hsub

/-- Convexity of the real epigraph of `fenchelConjugate (innerₗ E) (lscConvexExt Ω u)`. -/
theorem convex_epigraph_fenchelConjugate_lscConvexExt (Ω : Set E) (u : E → ℝ) :
    Convex ℝ {q : E × ℝ |
      fenchelConjugate (innerₗ E) (lscConvexExt Ω u) q.1 ≤ (q.2 : EReal)} :=
  convex_epigraph_fenchelConjugate (innerₗ E) (lscConvexExt Ω u)

/-- Lower semicontinuity of `fenchelConjugate (innerₗ E) (lscConvexExt Ω u)`. -/
theorem lowerSemicontinuous_fenchelConjugate_lscConvexExt (Ω : Set E) (u : E → ℝ) :
    LowerSemicontinuous (fenchelConjugate (innerₗ E) (lscConvexExt Ω u)) :=
  lowerSemicontinuous_fenchelConjugate_innerₗ (lscConvexExt Ω u)

/-- When `Ω` is nonempty, `fenchelConjugate (innerₗ E) (lscConvexExt Ω u)` never takes `⊥`. -/
theorem fenchelConjugate_lscConvexExt_ne_bot {Ω : Set E} (hΩ_ne : Ω.Nonempty) (u : E → ℝ) (p : E) :
    fenchelConjugate (innerₗ E) (lscConvexExt Ω u) p ≠ ⊥ := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  exact fenchelConjugate_ne_bot (innerₗ E) (lscConvexExt_eq_of_mem hx₀ ▸ EReal.coe_ne_top _) p

end InnerProductConjugate

section FiniteDimensionalInvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- When `Ω` is open, nonempty, and convex and `u` is convex on `Ω`, there exists `p₀` at which
`fenchelConjugate (innerₗ E) (lscConvexExt Ω u) p₀ ≠ ⊤`. -/
theorem exists_fenchelConjugate_lscConvexExt_ne_top {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    ∃ p₀ : E, fenchelConjugate (innerₗ E) (lscConvexExt Ω u) p₀ ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  exact (proper_convex_lsc_fenchelConjugate_innerₗ (convex_epigraph_lscConvexExt hΩ hu)
    (lowerSemicontinuous_lscConvexExt hΩ hu) (lscConvexExt_ne_bot hΩ hu)
    ⟨x₀, lscConvexExt_eq_of_mem hx₀ ▸ EReal.coe_ne_top _⟩).2.2.2

/-- **Fenchel–Moreau involution for `lscConvexExt Ω u`** (`prop:legendre-transform`(ii)): for an
open convex set `Ω ⊆ E` and a convex function `u` on `Ω`,
`fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (lscConvexExt Ω u)) = lscConvexExt Ω u`.
-/
theorem fenchelConjugate_fenchelConjugate_lscConvexExt {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) (lscConvexExt Ω u)) =
      lscConvexExt Ω u :=
  fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (convex_epigraph_lscConvexExt hΩ hu)
    (lowerSemicontinuous_lscConvexExt hΩ hu) (lscConvexExt_ne_bot hΩ hu)

end FiniteDimensionalInvolution

end LscConvexExtBridge

end LegendreTransform

/-! ### 3. Lebesgue Nullity of the Boundary Slope Image -/

section BoundarySlopeNull

private def sliceEmbedLI (n : ℕ) :
    EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x' := WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 = 0 then 0 else x' ⟨i.1 - 1, by omega⟩
  map_add' _ _ := by ext i; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext i; dsimp; split_ifs <;> simp
  norm_map' x' := by
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ if hi : i.1 = 0 then 0 else x' ⟨i.1 - 1, by omega⟩
    change ‖y‖ = ‖x'‖
    have hsq : ‖y‖ ^ 2 = ‖x'‖ ^ 2 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [EuclideanSpace.norm_sq_eq]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        simp [y]
    nlinarith [norm_nonneg y, norm_nonneg x']

private def sliceProj (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun j : Fin (n - 1) ↦ y ⟨j.1 + 1, by omega⟩

private lemma sliceEmbedLI_flat {n : ℕ} (hn : 0 < n) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ⟨0, hn⟩ = 0) : sliceEmbedLI n (sliceProj n y) = y := by
  ext ⟨k, hk⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa [sliceEmbedLI] using hy.symm
  · simp [sliceEmbedLI, sliceProj, hk0.ne', Nat.sub_add_cancel hk0]

private lemma exists_lipschitz_boundary_slice_chart {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC1Domain hn Ω)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ frontier Ω) :
    ∃ (Up : Set (EuclideanSpace ℝ (Fin n))) (Vp : Set (EuclideanSpace ℝ (Fin (n - 1))))
      (Xp : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n)) (Kp : ℝ≥0),
      IsOpen Up ∧ p ∈ Up ∧ IsOpen Vp ∧ MapsTo Xp Vp (Up ∩ frontier Ω) ∧
      (Up ∩ frontier Ω ⊆ Xp '' Vp) ∧ LipschitzOnWith Kp Xp Vp := by
  obtain ⟨_, _, _, hcharts⟩ := (PDE.isC1Domain_iff hn Ω).mp hΩ
  obtain ⟨U, Vfl, Φ, Ψ, hU, hVfl, hpU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ := hcharts p hp
  have hfr : ∀ z ∈ U, z ∈ frontier Ω ↔ Φ z ⟨0, hn⟩ = 0 := by
    have hcl : ∀ z ∈ U, z ∈ closure Ω ↔ 0 ≤ Φ z ⟨0, hn⟩ := fun z hzU ↦ by
      constructor
      · intro hzcl; by_contra! hlt
        let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun w ↦ Φ w ⟨0, hn⟩) ⁻¹' Iio 0
        have hW : IsOpen W :=
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
            hΦcd.continuousOn).isOpen_inter_preimage hU isOpen_Iio
        obtain ⟨w, hwW, hwΩ⟩ := _root_.mem_closure_iff.mp hzcl W hW ⟨hzU, hlt⟩
        linarith [(hchart w hwW.1).mp hwΩ, show Φ w ⟨0, hn⟩ < 0 from hwW.2]
      · intro hge; rw [_root_.mem_closure_iff]; intro W hW hzW
        have hΨ_c := hΨcd.continuousOn.continuousAt (hVfl.mem_nhds (hΦUV hzU))
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
          (hVfl.mem_nhds (hΦUV hzU))
          (hΨ_c.preimage_mem_nhds ((hW.inter hU).mem_nhds (by rw [hL hzU]; exact ⟨hzW, hzU⟩)))
        let y₁ : EuclideanSpace ℝ (Fin n) := Φ z + (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1
        obtain ⟨hy₁V, hΨy₁W, hΨy₁U⟩ := hball (by
          rw [mem_ball, dist_eq_norm, show y₁ - Φ z = (ε / 2) • EuclideanSpace.single ⟨0, hn⟩ 1 by
            simp [y₁], norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε / 2),
            PiLp.norm_single, norm_one, mul_one]; linarith)
        refine ⟨Ψ y₁, hΨy₁W, (hchart (Ψ y₁) hΨy₁U).mpr ?_⟩
        rw [hR hy₁V]
        have hy₁0 : y₁ ⟨0, hn⟩ = Φ z ⟨0, hn⟩ + ε / 2 := by simp [y₁]
        linarith
    intro z hzU
    rw [frontier, Set.mem_sdiff, hΩ.isOpen.interior_eq, hcl z hzU, hchart z hzU, not_lt]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hVfl (Φ p) (hΦUV hpU)
  let r' := r / 2
  have hr' : 0 < r' := half_pos hr_pos
  have hcball : closedBall (Φ p) r' ⊆ Vfl :=
    (closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hBV : ball (Φ p) r' ⊆ Vfl := ball_subset_closedBall.trans hcball
  obtain ⟨MΨ, hMΨ⟩ := (isCompact_closedBall (Φ p) r').exists_bound_of_continuousOn
    ((hΨcd.continuousOn_fderiv_of_isOpen hVfl le_rfl).mono hcball)
  have hΨ_lip : LipschitzOnWith (max MΨ 0).toNNReal Ψ (ball (Φ p) r') :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦ (hΨcd.contDiffAt (hVfl.mem_nhds (hBV hy))).differentiableAt one_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right _ _), coe_nnNorm]
        exact (hMΨ y (ball_subset_closedBall hy)).trans (le_max_left _ _))
      (convex_ball (Φ p) r')
  let Up := U ∩ Φ ⁻¹' ball (Φ p) r'
  let Vp := (sliceEmbedLI n) ⁻¹' ball (Φ p) r'
  let Xp : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin n) :=
    fun y' ↦ Ψ (sliceEmbedLI n y')
  refine ⟨Up, Vp, Xp, (max MΨ 0).toNNReal,
    isOpen_iff_mem_nhds.mpr fun _ ⟨hxU, hxB⟩ ↦ Filter.inter_mem (hU.mem_nhds hxU)
      ((hΦcd.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds
        (isOpen_ball.mem_nhds hxB)),
    ⟨hpU, by simp [hr']⟩, isOpen_ball.preimage (sliceEmbedLI n).continuous,
    fun y' hy' ↦ ?_, fun x ⟨⟨hxU, hxB⟩, hxf⟩ ↦ ?_,
    LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
      simpa [Xp, (sliceEmbedLI n).dist_map a b] using hΨ_lip.dist_le_mul _ ha _ hb⟩
  · have hyV : sliceEmbedLI n y' ∈ Vfl := hBV hy'
    have hΨU : Ψ (sliceEmbedLI n y') ∈ U := hΨVU hyV
    have hΦX : Φ (Ψ (sliceEmbedLI n y')) = sliceEmbedLI n y' := hR hyV
    exact ⟨⟨hΨU, by rw [mem_preimage]; dsimp only [Xp]; rw [hΦX]; exact hy'⟩,
      (hfr _ hΨU).mpr (by rw [hΦX]; simp [sliceEmbedLI])⟩
  · have hproj := sliceEmbedLI_flat hn ((hfr x hxU).mp hxf)
    exact ⟨sliceProj n (Φ x), by simpa [Vp, hproj] using hxB, by simp [Xp, hproj, hL hxU]⟩

/-- **Lebesgue nullity of the boundary slope image** (`lem:S-null`): for a bounded strictly convex
`C^{1,1}` domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`0 < n`), boundary data `φ` satisfying
`HasC11BoundaryData Ω φ`, and any function `u` continuous on `closure Ω`, the boundary slope
image `boundarySlopeImage Ω u (c1OutwardNormal hn Ω) (tangentialGrad hn Ω φ)` has `n`-dimensional
Lebesgue measure zero. -/
theorem volume_boundarySlopeImage_eq_zero {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC11Domain hn Ω)
    (hsc : PDE.IsStrictlyConvexDomain Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC11BoundaryData Ω φ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure Ω)) :
    volume (boundarySlopeImage Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ)) = 0 := by
  set ν := PDE.c1OutwardNormal hn Ω
  set gτ := PDE.tangentialGrad hn Ω φ
  have hC1 := hΩ.isC1Domain
  have hconv : Convex ℝ Ω := ((PDE.isStrictlyConvexDomain_iff Ω).mp hsc).2.1
  have hstrict : ∀ x ∈ frontier Ω, ∀ z ∈ Ω, ⟪ν x, z - x⟫_ℝ < 0 := fun x hx z hz ↦
    (PDE.isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg hC1 hconv).mp hsc x hx z
      (subset_closure hz) fun hzx ↦ hx.2 (hC1.isOpen.interior_eq.symm ▸ hzx ▸ hz)
  have hq_meas : Measurable (fun x : frontier Ω ↦ extremalBoundarySlope Ω u ν gτ x.1) :=
    measurable_extremalBoundarySlope hC1.nonempty hu (PDE.continuousOn_c1OutwardNormal hC1)
      (PDE.continuousOn_tangentialGrad hC1 hφ.hasC1BoundaryData) hstrict
  obtain ⟨Kν, hKν⟩ := PDE.exists_lipschitzOnWith_c1OutwardNormal hΩ
  obtain ⟨Kg, hKg⟩ := PDE.exists_lipschitzOnWith_tangentialGrad hΩ hφ
  choose! Up Vp Xp Kp hUp_open hp_Up hVp_open hXp_maps hXp_surj hXp_lip
    using fun p (hp : p ∈ frontier Ω) ↦ exists_lipschitz_boundary_slice_chart hC1 hp
  obtain ⟨F, hF_sub, hF_fin, hF_cover⟩ := hC1.isCompact_frontier.elim_finite_subcover_image
    (fun p hp ↦ hUp_open p hp) fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hp_Up x hx⟩
  let Θ (p : EuclideanSpace ℝ (Fin n))
      (za : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) : EuclideanSpace ℝ (Fin n) :=
    gτ (Xp p za.1) + za.2 • ν (Xp p za.1)
  let Vjk (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n - 1))) :=
    {z ∈ Vp p | extremalBoundarySlope Ω u ν gτ (Xp p z) < ⊤ ∧
      |(extremalBoundarySlope Ω u ν gτ (Xp p z)).toReal| ≤ (k : ℝ)}
  let Gjk (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) : Set (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :=
    {za | za.1 ∈ Vjk p k ∧ za.2 = (extremalBoundarySlope Ω u ν gτ (Xp p za.1)).toReal}
  have hsub : boundarySlopeImage Ω u ν gτ ⊆ ⋃ k : ℕ, ⋃ p ∈ F, Θ p '' Gjk p k := by
    rintro w ⟨x, hxf, hq_lt, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_ge |(extremalBoundarySlope Ω u ν gτ x).toReal|
    obtain ⟨p, hpF, hxUp⟩ := mem_iUnion₂.mp (hF_cover hxf)
    obtain ⟨z, hzVp, rfl⟩ := hXp_surj p (hF_sub hpF) ⟨hxUp, hxf⟩
    exact mem_iUnion.mpr ⟨k, mem_iUnion₂.mpr ⟨p, hpF,
      (z, (extremalBoundarySlope Ω u ν gτ (Xp p z)).toReal), ⟨⟨hzVp, hq_lt, hk⟩, rfl⟩, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null_iff.mpr fun k ↦
    (measure_biUnion_null_iff hF_fin.countable).mpr fun p hpF ↦ ?_)
  have hp := hF_sub hpF
  have hXp_cont : ContinuousOn (Xp p) (Vp p) := (hXp_lip p hp).continuousOn
  let Xsub : Vp p → frontier Ω := fun z ↦ ⟨Xp p z.1, (hXp_maps p hp z.2).2⟩
  have hXsub_cont : Continuous Xsub :=
    Continuous.subtype_mk (hXp_cont.comp_continuous continuous_subtype_val fun z ↦ z.2) _
  have hqX_meas : Measurable (fun z : Vp p ↦ extremalBoundarySlope Ω u ν gτ (Xp p z.1)) :=
    hq_meas.comp hXsub_cont.measurable
  have hG_meas : MeasurableSet (Gjk p k) := by
    let emb : (Vp p × ℝ) → EuclideanSpace ℝ (Fin (n - 1)) × ℝ := fun za ↦ (za.1.1, za.2)
    have hemb : MeasurableEmbedding emb :=
      (MeasurableEmbedding.subtype_coe (hVp_open p hp).measurableSet).prodMap
        MeasurableEmbedding.id
    have hq_fst : Measurable fun za : Vp p × ℝ ↦
        (extremalBoundarySlope Ω u ν gτ (Xp p za.1.1)).toReal :=
      (hqX_meas.comp measurable_fst).ereal_toReal
    have hS_sub : MeasurableSet
        {za : Vp p × ℝ | (extremalBoundarySlope Ω u ν gτ (Xp p za.1.1) < ⊤ ∧
          |(extremalBoundarySlope Ω u ν gτ (Xp p za.1.1)).toReal| ≤ (k : ℝ)) ∧
          za.2 = (extremalBoundarySlope Ω u ν gτ (Xp p za.1.1)).toReal} :=
      (((hqX_meas.comp measurable_fst) measurableSet_Iio).inter
        (hq_fst.norm measurableSet_Iic)).inter (measurableSet_eq_fun measurable_snd hq_fst)
    have hEq : emb '' {za : Vp p × ℝ |
        (extremalBoundarySlope Ω u ν gτ (Xp p za.1.1) < ⊤ ∧
          |(extremalBoundarySlope Ω u ν gτ (Xp p za.1.1)).toReal| ≤ (k : ℝ)) ∧
          za.2 = (extremalBoundarySlope Ω u ν gτ (Xp p za.1.1)).toReal} = Gjk p k := by
      ext ⟨z, a⟩
      simp only [emb, Gjk, Vjk, mem_image, Prod.ext_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨⟨⟨z', hz'⟩, a'⟩, ⟨h1, h2⟩, rfl, rfl⟩
        exact ⟨⟨hz', h1⟩, h2⟩
      · rintro ⟨⟨hz, h1⟩, h2⟩
        exact ⟨(⟨z, hz⟩, a), ⟨h1, h2⟩, rfl, rfl⟩
    exact hEq ▸ hemb.measurableSet_image.mpr hS_sub
  have hG_null : ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod
      (volume : Measure ℝ)) (Gjk p k) = 0 := by
    rw [Measure.prod_apply hG_meas]
    have hsec : ∀ z : EuclideanSpace ℝ (Fin (n - 1)),
        (volume : Measure ℝ) (Prod.mk z ⁻¹' Gjk p k) = 0 := fun z ↦
      measure_mono_null (fun a ha ↦ mem_singleton_iff.mpr (by simpa [Gjk] using ha.2))
        Real.volume_singleton
    simp [hsec]
  let L : ℝ := ((Kg : ℝ) + (k : ℝ) * (Kν : ℝ)) * (Kp p : ℝ) + 1
  have hΘ_lip : LipschitzOnWith L.toNNReal (Θ p) (Gjk p k) := by
    refine LipschitzOnWith.of_dist_le_mul fun za₁ h₁ za₂ h₂ ↦ ?_
    rcases za₁ with ⟨z₁, a₁⟩; rcases za₂ with ⟨z₂, a₂⟩
    rw [Real.coe_toNNReal L (by positivity), dist_eq_norm]
    have hz₁f : Xp p z₁ ∈ frontier Ω := (hXp_maps p hp h₁.1.1).2
    have hz₂f : Xp p z₂ ∈ frontier Ω := (hXp_maps p hp h₂.1.1).2
    have ha₁_eq : a₁ = (extremalBoundarySlope Ω u ν gτ (Xp p z₁)).toReal := h₁.2
    have ha₁_bd : |a₁| ≤ (k : ℝ) := ha₁_eq ▸ h₁.1.2.2
    have hdX : dist (Xp p z₁) (Xp p z₂) ≤ (Kp p : ℝ) * dist (z₁, a₁) (z₂, a₂) :=
      ((hXp_lip p hp).dist_le_mul z₁ h₁.1.1 z₂ h₂.1.1).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Kp p).coe_nonneg)
    have hda : |a₁ - a₂| ≤ dist (z₁, a₁) (z₂, a₂) := by
      rw [← Real.dist_eq]; exact le_max_right _ _
    have hdg : ‖gτ (Xp p z₁) - gτ (Xp p z₂)‖ ≤ (Kg : ℝ) * dist (Xp p z₁) (Xp p z₂) := by
      rw [← dist_eq_norm]; exact hKg.dist_le_mul _ hz₁f _ hz₂f
    have hdν : ‖ν (Xp p z₁) - ν (Xp p z₂)‖ ≤ (Kν : ℝ) * dist (Xp p z₁) (Xp p z₂) := by
      rw [← dist_eq_norm]; exact hKν.dist_le_mul _ hz₁f _ hz₂f
    have hsplit : Θ p (z₁, a₁) - Θ p (z₂, a₂) =
        (gτ (Xp p z₁) - gτ (Xp p z₂)) +
          (a₁ • (ν (Xp p z₁) - ν (Xp p z₂)) + (a₁ - a₂) • ν (Xp p z₂)) := by
      dsimp only [Θ]; rw [smul_sub, sub_smul]; abel
    have ht1 : ‖a₁ • (ν (Xp p z₁) - ν (Xp p z₂))‖ ≤
        (k : ℝ) * ((Kν : ℝ) * dist (Xp p z₁) (Xp p z₂)) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ha₁_bd hdν (norm_nonneg _) (Nat.cast_nonneg k)
    have ht2 : ‖(a₁ - a₂) • ν (Xp p z₂)‖ ≤ dist (z₁, a₁) (z₂, a₂) := by
      rw [norm_smul, Real.norm_eq_abs, PDE.norm_c1OutwardNormal hC1 hz₂f, mul_one]; exact hda
    calc ‖Θ p (z₁, a₁) - Θ p (z₂, a₂)‖
        ≤ ‖gτ (Xp p z₁) - gτ (Xp p z₂)‖ +
            (‖a₁ • (ν (Xp p z₁) - ν (Xp p z₂))‖ + ‖(a₁ - a₂) • ν (Xp p z₂)‖) := by
            rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ (Kg : ℝ) * dist (Xp p z₁) (Xp p z₂) +
            ((k : ℝ) * ((Kν : ℝ) * dist (Xp p z₁) (Xp p z₂)) + dist (z₁, a₁) (z₂, a₂)) := by
            gcongr
      _ = ((Kg : ℝ) + (k : ℝ) * (Kν : ℝ)) * dist (Xp p z₁) (Xp p z₂) +
            dist (z₁, a₁) (z₂, a₂) := by ring
      _ ≤ ((Kg : ℝ) + (k : ℝ) * (Kν : ℝ)) * ((Kp p : ℝ) * dist (z₁, a₁) (z₂, a₂)) +
            dist (z₁, a₁) (z₂, a₂) := by gcongr
      _ = L * dist (z₁, a₁) (z₂, a₂) := by dsimp only [L]; ring
  refine hΘ_lip.addHaar_image_eq_zero
    ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).prod (volume : Measure ℝ)) volume ?_
    hG_null
  rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
    Module.finrank_self]
  omega

end BoundarySlopeNull

/-! ### 4. Boundary Characterization of `D_u` and Equality up to Lebesgue Measure Zero -/

section BoundaryCharacterization

/-- For a `C¹` domain `Ω` and `C¹` boundary datum `φ`, any relative subgradient
`p ∈ relSubdiff Ω u x` at `x ∈ frontier Ω` of `u ∈ C(closure Ω)` agreeing with `φ` on
`frontier Ω` has the same tangential projection as `PDE.tangentialGrad hn Ω φ x`. -/
theorem tangential_subdiff_eq_of_hasC1BoundaryData {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC1Domain hn Ω)
    {φ u : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC1BoundaryData Ω φ)
    (hu : ContinuousOn u (closure Ω)) (huφ : EqOn u φ (frontier Ω))
    {x p τ : EuclideanSpace ℝ (Fin n)} (hxf : x ∈ frontier Ω) (hp : p ∈ relSubdiff Ω u x)
    (hτ : ⟪τ, PDE.c1OutwardNormal hn Ω x⟫_ℝ = 0) :
    ⟪p, τ⟫_ℝ = ⟪PDE.tangentialGrad hn Ω φ x, τ⟫_ℝ := by
  obtain ⟨U, φExt, hU, hfU, hcd, heq⟩ := (PDE.hasC1BoundaryData_iff Ω φ).mp hφ
  obtain ⟨γ, hγ0, hγd, hγf⟩ := PDE.exists_c1_boundary_curve hΩ hxf hτ
  have hφd : HasFDerivAt φExt (fderiv ℝ φExt x) (γ 0) := by
    rw [hγ0]
    exact ((hcd.contDiffAt (hU.mem_nhds (hfU hxf))).differentiableAt one_ne_zero).hasFDerivAt
  have hd_φ : HasDerivAt (φExt ∘ γ) ⟪∇ φExt x, τ⟫_ℝ 0 :=
    (HasFDerivAt.comp_hasDerivAt 0 hφd hγd).congr_deriv (by rw [← inner_gradient_left])
  have hev : (u ∘ γ) =ᶠ[𝓝 (0 : ℝ)] (φExt ∘ γ) := hγf.mono fun t ht ↦
    (huφ ht).trans (heq ht).symm
  have hd_u : HasDerivAt (u ∘ γ) ⟪PDE.tangentialGrad hn Ω φ x, τ⟫_ℝ 0 := by
    refine (hd_φ.congr_of_eventuallyEq hev).congr_deriv ?_
    have hτ' : ⟪PDE.c1OutwardNormal hn Ω x, τ⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [PDE.tangentialGrad_eq_of_extension hΩ hU hcd (heq.mono inter_subset_left) hxf (hfU hxf),
      inner_sub_left, real_inner_smul_left, hτ', mul_zero, sub_zero]
  exact inner_eq_of_mem_relSubdiff_of_curve hu (frontier_subset_closure hxf) hp hγ0
    (hγf.mono fun _ ht ↦ frontier_subset_closure ht) hγd hd_u

private lemma eq_tangentialGrad_add_normal_of_mem_boundaryLegendreMaximizers {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC1Domain hn Ω)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC1BoundaryData Ω φ)
    {p x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boundaryLegendreMaximizers Ω φ p) :
    p = PDE.tangentialGrad hn Ω φ x +
      ⟪p, PDE.c1OutwardNormal hn Ω x⟫_ℝ • PDE.c1OutwardNormal hn Ω x := by
  set ν := PDE.c1OutwardNormal hn Ω x
  set gτ := PDE.tangentialGrad hn Ω φ x
  have hxf : x ∈ frontier Ω := hx.1
  have hν_norm : ‖ν‖ = 1 := PDE.norm_c1OutwardNormal hΩ hxf
  obtain ⟨U, φExt, hU, hfU, hcd, heq⟩ := (PDE.hasC1BoundaryData_iff Ω φ).mp hφ
  have htan : ∀ τ : EuclideanSpace ℝ (Fin n), ⟪τ, ν⟫_ℝ = 0 → ⟪p, τ⟫_ℝ = ⟪gτ, τ⟫_ℝ := fun τ hτ ↦ by
    obtain ⟨γ, hγ0, hγd, hγf⟩ := PDE.exists_c1_boundary_curve hΩ hxf hτ
    have hmax : IsLocalMax (fun t : ℝ ↦ ⟪p, γ t⟫_ℝ - φExt (γ t)) 0 := by
      filter_upwards [hγf] with t ht
      simpa only [hγ0, heq ht, heq hxf] using hx.2 (γ t) ht
    have hφd : HasFDerivAt φExt (fderiv ℝ φExt x) (γ 0) := by
      rw [hγ0]
      exact ((hcd.contDiffAt (hU.mem_nhds (hfU hxf))).differentiableAt one_ne_zero).hasFDerivAt
    have hp_d : HasDerivAt (fun t : ℝ ↦ ⟪p, γ t⟫_ℝ) ⟪p, τ⟫_ℝ 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (innerSL ℝ p).hasFDerivAt hγd
    have hd : HasDerivAt (fun t : ℝ ↦ ⟪p, γ t⟫_ℝ - φExt (γ t)) (⟪p, τ⟫_ℝ - ⟪∇ φExt x, τ⟫_ℝ) 0 :=
      hp_d.sub ((HasFDerivAt.comp_hasDerivAt 0 hφd hγd).congr_deriv (by rw [← inner_gradient_left]))
    have h0 := hmax.hasDerivAt_eq_zero hd
    have hτ' : ⟪ν, τ⟫_ℝ = 0 := by rwa [real_inner_comm]
    rw [show gτ = ∇ φExt x - ⟪∇ φExt x, ν⟫_ℝ • ν from
      PDE.tangentialGrad_eq_of_extension hΩ hU hcd (heq.mono inter_subset_left) hxf (hfU hxf),
      inner_sub_left, real_inner_smul_left, hτ', mul_zero, sub_zero]
    linarith
  set w := p - gτ - ⟪p, ν⟫_ℝ • ν
  have hgτ_ν : ⟪gτ, ν⟫_ℝ = 0 := PDE.inner_tangentialGrad_c1OutwardNormal hn Ω φ x
  have hw_orth : ⟪w, ν⟫_ℝ = 0 := by
    dsimp only [w]
    rw [inner_sub_left, inner_sub_left, hgτ_ν, sub_zero, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, sub_self]
  have hw_self : ⟪w, w⟫_ℝ = 0 := by
    have hνw : ⟪ν, w⟫_ℝ = 0 := by rwa [real_inner_comm]
    calc ⟪w, w⟫_ℝ = ⟪p, w⟫_ℝ - ⟪gτ, w⟫_ℝ - ⟪p, ν⟫_ℝ * ⟪ν, w⟫_ℝ := by
          conv_lhs => rw [show w = p - gτ - ⟪p, ν⟫_ℝ • ν from rfl]
          rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
      _ = 0 := by rw [htan w hw_orth, hνw, mul_zero, sub_self, sub_zero]
  calc p = gτ + ⟪p, ν⟫_ℝ • ν + w := by dsimp only [w]; abel
    _ = gτ + ⟪p, ν⟫_ℝ • ν := by rw [inner_self_eq_zero.1 hw_self, add_zero]

private lemma c1Domain_inward_step {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : PDE.IsC1Domain hn Ω) {x : EuclideanSpace ℝ (Fin n)} (hxf : x ∈ frontier Ω) :
    ∃ r > (0 : ℝ), x - r • PDE.c1OutwardNormal hn Ω x ∈ Ω := by
  obtain ⟨ε, hε, hspec⟩ :=
    (PDE.isBoundaryOutwardNormal_iff.mp (PDE.isBoundaryOutwardNormal_c1OutwardNormal hΩ)).2 x hxf
  exact ⟨ε / 2, half_pos hε, (hspec (ε / 2) ⟨half_pos hε, half_lt_self hε⟩).1⟩

/-- **Boundary characterization of the interior subdifferential image** (`prop:D-characterization`,
`eq:D-characterization`): let `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`0 < n`) be a bounded strictly convex
`C¹` domain, let `φ` satisfy `HasC1BoundaryData Ω φ`, and let `u` be continuous on `closure Ω`
with `EqOn u φ (frontier Ω)`. Then for every
`p ∉ boundarySlopeImage Ω u (c1OutwardNormal hn Ω) (tangentialGrad hn Ω φ)`,
`p ∉ interiorSubgradImage Ω u` if and only if there exists `x ∈ boundaryLegendreMaximizers Ω φ p`
such that `extremalBoundarySlope Ω u ν gτ x < ⊤` and
`(extremalBoundarySlope Ω u ν gτ x).toReal < ⟪p, ν x⟫_ℝ` (equivalently
`extremalBoundarySlope Ω u ν gτ x < (⟪p, ν x⟫_ℝ : EReal)`). -/
theorem notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC1Domain hn Ω)
    (hsc : PDE.IsStrictlyConvexDomain Ω)
    {φ u : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC1BoundaryData Ω φ)
    (hu : ContinuousOn u (closure Ω)) (huφ : EqOn u φ (frontier Ω))
    {p : EuclideanSpace ℝ (Fin n)}
    (hpS : p ∉ boundarySlopeImage Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ)) :
    p ∉ interiorSubgradImage Ω u ↔
      ∃ x ∈ boundaryLegendreMaximizers Ω φ p,
        extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ) x < ⊤ ∧
        (extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω)
          (PDE.tangentialGrad hn Ω φ) x).toReal < ⟪p, PDE.c1OutwardNormal hn Ω x⟫_ℝ := by
  set ν := PDE.c1OutwardNormal hn Ω
  set gτ := PDE.tangentialGrad hn Ω φ
  have hconv : Convex ℝ Ω := ((PDE.isStrictlyConvexDomain_iff Ω).mp hsc).2.1
  have hstrict : ∀ x ∈ frontier Ω, ∀ z ∈ Ω, ⟪ν x, z - x⟫_ℝ < 0 := fun x hx z hz ↦
    (PDE.isStrictlyConvexDomain_iff_inner_c1OutwardNormal_neg hΩ hconv).mp hsc x hx z
      (subset_closure hz) fun hzx ↦ hx.2 (hΩ.isOpen.interior_eq.symm ▸ hzx ▸ hz)
  constructor
  · intro hpD
    obtain ⟨x₀, hx₀Ω⟩ := hΩ.nonempty
    have hcont_obj : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪p, z⟫_ℝ - u z)
        (closure Ω) := (continuous_const.inner continuous_id).continuousOn.sub hu
    obtain ⟨x, hxc, hmax⟩ :=
      hΩ.isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure hx₀Ω⟩ hcont_obj
    have hmax_le : ∀ z ∈ closure Ω, ⟪p, z⟫_ℝ - u z ≤ ⟪p, x⟫_ℝ - u x :=
      fun z hz ↦ isMaxOn_iff.mp hmax z hz
    have hx_notΩ : x ∉ Ω := fun hxΩ ↦ hpD <| mem_interiorSubgradImage_iff.mpr
      ⟨x, hxΩ, fun y hyΩ ↦ by
        have h := hmax_le y (subset_closure hyΩ); rw [inner_sub_right]; linarith⟩
    have hxf : x ∈ frontier Ω := ⟨hxc, by rwa [hΩ.isOpen.interior_eq]⟩
    have hxX : x ∈ boundaryLegendreMaximizers Ω φ p := ⟨hxf, fun y hyf ↦ by
      simpa only [huφ hyf, huφ hxf] using hmax_le y (frontier_subset_closure hyf)⟩
    have hp_rel : p ∈ relSubdiff Ω u x :=
      (mem_relSubdiff_iff_forall_mem_closure hu hxc).mpr fun z hz ↦ by
        have h := hmax_le z hz; rw [inner_sub_right]; linarith
    have hν_norm : ‖ν x‖ = 1 := PDE.norm_c1OutwardNormal hΩ hxf
    have hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0 := PDE.inner_tangentialGrad_c1OutwardNormal hn Ω φ x
    have hsupp : ∀ z ∈ closure Ω, ⟪ν x, z - x⟫_ℝ ≤ 0 :=
      PDE.inner_c1OutwardNormal_nonpos_of_convex hΩ hconv hxf
    have hinward := c1Domain_inward_step hΩ hxf
    rw [relSubdiff_eq_normal_ray hu hν_norm hgτ_orth hsupp hinward
      (fun q hq τ hτ ↦ tangential_subdiff_eq_of_hasC1BoundaryData hΩ hφ hu huφ hxf hq hτ)] at hp_rel
    rcases hp_rel with ⟨a, ha_le, hp_eq⟩
    have ha_eq : a = ⟪p, ν x⟫_ℝ := by
      rw [hp_eq, inner_add_left, real_inner_smul_left, hgτ_orth, real_inner_self_eq_norm_sq,
        hν_norm, one_pow, mul_one, zero_add]
    subst ha_eq
    have hq_lt : extremalBoundarySlope Ω u ν gτ x < ⊤ := ha_le.trans_lt (EReal.coe_lt_top _)
    have hq_bot := extremalBoundarySlope_ne_bot hu hν_norm hgτ_orth hinward
    have hle : (extremalBoundarySlope Ω u ν gτ x).toReal ≤ ⟪p, ν x⟫_ℝ :=
      EReal.coe_le_coe_iff.mp (EReal.coe_toReal hq_lt.ne hq_bot ▸ ha_le)
    refine ⟨x, hxX, hq_lt, lt_of_le_of_ne hle fun heq ↦ hpS ?_⟩
    exact ⟨x, hxf, hq_lt, by rwa [heq]⟩
  · rintro ⟨x, hxX, hq_lt, hq_strict⟩ hpD
    obtain ⟨z, hzΩ, hz_sub⟩ := mem_interiorSubgradImage_iff.mp hpD
    have hxf : x ∈ frontier Ω := hxX.1
    have hxc : x ∈ closure Ω := frontier_subset_closure hxf
    have hp_eq := eq_tangentialGrad_add_normal_of_mem_boundaryLegendreMaximizers hΩ hφ hxX
    have hν_norm : ‖ν x‖ = 1 := PDE.norm_c1OutwardNormal hΩ hxf
    have hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0 := PDE.inner_tangentialGrad_c1OutwardNormal hn Ω φ x
    have hsupp : ∀ w ∈ closure Ω, ⟪ν x, w - x⟫_ℝ ≤ 0 :=
      PDE.inner_c1OutwardNormal_nonpos_of_convex hΩ hconv hxf
    have hinward := c1Domain_inward_step hΩ hxf
    have hp₀_mem := add_toReal_extremalBoundarySlope_smul_mem_relSubdiff hu hν_norm hgτ_orth
      hsupp hinward hq_lt
    have hp₀_sub := (mem_relSubdiff_iff_forall_mem_of_continuousOn hu hxc).mp hp₀_mem z hzΩ
    have hz_cl : u z + ⟪p, x - z⟫_ℝ ≤ u x :=
      le_on_closure (fun y hy ↦ hz_sub y hy)
        (continuousOn_const.add
          ((continuous_const.inner (continuous_id.sub continuous_const)).continuousOn)) hu hxc
    have pdiff : ⟪gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x - p, z - x⟫_ℝ =
        ((extremalBoundarySlope Ω u ν gτ x).toReal - ⟪p, ν x⟫_ℝ) * ⟪ν x, z - x⟫_ℝ := by
      conv_lhs => rw [hp_eq]
      rw [show gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x -
          (gτ x + ⟪p, ν x⟫_ℝ • ν x) =
        ((extremalBoundarySlope Ω u ν gτ x).toReal - ⟪p, ν x⟫_ℝ) • ν x by rw [sub_smul]; abel,
        real_inner_smul_left]
    have hpos : 0 < ((extremalBoundarySlope Ω u ν gτ x).toReal - ⟪p, ν x⟫_ℝ) * ⟪ν x, z - x⟫_ℝ :=
      mul_pos_of_neg_of_neg (sub_neg.mpr hq_strict) (hstrict x hxf z hzΩ)
    have hxz : ⟪p, x - z⟫_ℝ = -⟪p, z - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hdiff : ⟪gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x - p, z - x⟫_ℝ =
        ⟪gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x, z - x⟫_ℝ - ⟪p, z - x⟫_ℝ :=
      inner_sub_left _ _ _
    linarith

/-- `EReal` reformulation of `notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer`. -/
theorem notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer_ereal {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC1Domain hn Ω)
    (hsc : PDE.IsStrictlyConvexDomain Ω)
    {φ u : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC1BoundaryData Ω φ)
    (hu : ContinuousOn u (closure Ω)) (huφ : EqOn u φ (frontier Ω))
    {p : EuclideanSpace ℝ (Fin n)}
    (hpS : p ∉ boundarySlopeImage Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ)) :
    p ∉ interiorSubgradImage Ω u ↔
      ∃ x ∈ boundaryLegendreMaximizers Ω φ p,
        extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ) x <
          (⟪p, PDE.c1OutwardNormal hn Ω x⟫_ℝ : EReal) := by
  rw [notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer hΩ hsc hφ hu huφ hpS]
  refine exists_congr fun x ↦ and_congr_right fun hxX ↦ ?_
  have hxf : x ∈ frontier Ω := hxX.1
  have hq_bot := extremalBoundarySlope_ne_bot hu (PDE.norm_c1OutwardNormal hΩ hxf)
    (PDE.inner_tangentialGrad_c1OutwardNormal hn Ω φ x) (c1Domain_inward_step hΩ hxf)
  constructor
  · rintro ⟨hq_lt, hlt⟩
    rw [← EReal.coe_toReal hq_lt.ne hq_bot]
    exact EReal.coe_lt_coe_iff.mpr hlt
  · intro hlt
    have hq_lt : extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω)
        (PDE.tangentialGrad hn Ω φ) x < ⊤ := hlt.trans (EReal.coe_lt_top _)
    refine ⟨hq_lt, EReal.coe_lt_coe_iff.mp ?_⟩
    rwa [EReal.coe_toReal hq_lt.ne hq_bot]

/-- Explicit boundary formula for `D_u \ S_u` in terms of `(φ, q_u)` (`prop:D-characterization`
proof): under the hypotheses of `notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer`,
`D_u \ S_u = {p | ∀ x ∈ 𝒳_φ(p), q_u x = ⊤ ∨ ⟪p, ν x⟫_ℝ < (q_u x).toReal}`. -/
theorem interiorSubgradImage_sdiff_boundarySlopeImage_eq {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC1Domain hn Ω)
    (hsc : PDE.IsStrictlyConvexDomain Ω)
    {φ u : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC1BoundaryData Ω φ)
    (hu : ContinuousOn u (closure Ω)) (huφ : EqOn u φ (frontier Ω)) :
    interiorSubgradImage Ω u \
        boundarySlopeImage Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ) =
      {p : EuclideanSpace ℝ (Fin n) | ∀ x ∈ boundaryLegendreMaximizers Ω φ p,
        extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ) x = ⊤ ∨
          ⟪p, PDE.c1OutwardNormal hn Ω x⟫_ℝ <
            (extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω)
              (PDE.tangentialGrad hn Ω φ) x).toReal} := by
  set ν := PDE.c1OutwardNormal hn Ω
  set gτ := PDE.tangentialGrad hn Ω φ
  have hconv : Convex ℝ Ω := ((PDE.isStrictlyConvexDomain_iff Ω).mp hsc).2.1
  ext p
  simp only [Set.mem_sdiff, mem_ofPred_eq]
  by_cases hpS : p ∈ boundarySlopeImage Ω u ν gτ
  · simp only [hpS, not_true_eq_false, and_false, false_iff, not_forall]
    rcases hpS with ⟨x, hxf, hq_lt, rfl⟩
    set p₀ := gτ x + (extremalBoundarySlope Ω u ν gτ x).toReal • ν x
    have hν_norm : ‖ν x‖ = 1 := PDE.norm_c1OutwardNormal hΩ hxf
    have hgτ_orth : ⟪gτ x, ν x⟫_ℝ = 0 := PDE.inner_tangentialGrad_c1OutwardNormal hn Ω φ x
    have hp₀_mem := add_toReal_extremalBoundarySlope_smul_mem_relSubdiff hu hν_norm hgτ_orth
      (PDE.inner_c1OutwardNormal_nonpos_of_convex hΩ hconv hxf) (c1Domain_inward_step hΩ hxf) hq_lt
    have hsub := (mem_relSubdiff_iff_forall_mem_closure hu (frontier_subset_closure hxf)).mp hp₀_mem
    have hxX : x ∈ boundaryLegendreMaximizers Ω φ p₀ := ⟨hxf, fun y hyf ↦ by
      have hy := hsub y (frontier_subset_closure hyf)
      rw [huφ hxf, huφ hyf, inner_sub_right] at hy; linarith⟩
    have hin : ⟪p₀, ν x⟫_ℝ = (extremalBoundarySlope Ω u ν gτ x).toReal := by
      simp only [p₀, inner_add_left, real_inner_smul_left, hgτ_orth, real_inner_self_eq_norm_sq,
        hν_norm, one_pow, mul_one, zero_add]
    exact ⟨x, hxX, fun h ↦ h.elim hq_lt.ne fun hlt ↦ (lt_irrefl _ (hin ▸ hlt))⟩
  · simp only [hpS, not_false_eq_true, and_true]
    have hiff := not_iff_not.mpr
      (notMem_interiorSubgradImage_iff_exists_boundaryLegendreMaximizer hΩ hsc hφ hu huφ hpS)
    rw [not_not] at hiff
    rw [hiff]
    constructor
    · intro h x hxX
      by_cases htop : extremalBoundarySlope Ω u ν gτ x = ⊤
      · exact Or.inl htop
      · have hq_lt : extremalBoundarySlope Ω u ν gτ x < ⊤ := lt_top_iff_ne_top.mpr htop
        have hle : ⟪p, ν x⟫_ℝ ≤ (extremalBoundarySlope Ω u ν gτ x).toReal :=
          not_lt.mp fun hgt ↦ h ⟨x, hxX, hq_lt, hgt⟩
        refine Or.inr (lt_of_le_of_ne hle fun heq ↦ hpS ⟨x, hxX.1, hq_lt, ?_⟩)
        have hp_eq := eq_tangentialGrad_add_normal_of_mem_boundaryLegendreMaximizers hΩ hφ hxX
        rwa [heq] at hp_eq
    · rintro h ⟨x, hxX, hq_lt, hgt⟩
      exact (h x hxX).elim hq_lt.ne fun hlt ↦ lt_asymm hgt hlt

/-- **Equality of interior subdifferential images up to Lebesgue measure zero** (`cor:D-equality`):
on a bounded strictly convex `C^{1,1}` domain `Ω ⊆ EuclideanSpace ℝ (Fin n)` (`0 < n`) with
`HasC11BoundaryData Ω φ`, if `u₁, u₂` are continuous on `closure Ω`, satisfy
`EqOn u₁ φ (frontier Ω)` and `EqOn u₂ φ (frontier Ω)`, and have equal `extremalBoundarySlope` on
`frontier Ω`, then `volume (symmDiff (interiorSubgradImage Ω u₁) (interiorSubgradImage Ω u₂)) = 0`.
-/
theorem volume_symmDiff_interiorSubgradImage_eq_zero {n : ℕ} {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : PDE.IsC11Domain hn Ω)
    (hsc : PDE.IsStrictlyConvexDomain Ω)
    {φ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : PDE.HasC11BoundaryData Ω φ)
    (hu₁ : ContinuousOn u₁ (closure Ω)) (hu₂ : ContinuousOn u₂ (closure Ω))
    (hu₁φ : EqOn u₁ φ (frontier Ω)) (hu₂φ : EqOn u₂ φ (frontier Ω))
    (hq : EqOn
      (extremalBoundarySlope Ω u₁ (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ))
      (extremalBoundarySlope Ω u₂ (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω φ))
      (frontier Ω)) :
    volume (interiorSubgradImage Ω u₁ ∆ interiorSubgradImage Ω u₂) = 0 := by
  set ν := PDE.c1OutwardNormal hn Ω
  set gτ := PDE.tangentialGrad hn Ω φ
  have hS_eq : boundarySlopeImage Ω u₁ ν gτ = boundarySlopeImage Ω u₂ ν gτ := by
    ext p
    simp only [mem_boundarySlopeImage_iff]
    exact exists_congr fun x ↦ and_congr_right fun hxf ↦ by rw [hq hxf]
  have hD_sdiff : interiorSubgradImage Ω u₁ \ boundarySlopeImage Ω u₁ ν gτ =
      interiorSubgradImage Ω u₂ \ boundarySlopeImage Ω u₁ ν gτ := by
    rw [hS_eq, interiorSubgradImage_sdiff_boundarySlopeImage_eq hΩ.isC1Domain hsc
        hφ.hasC1BoundaryData hu₂ hu₂φ,
      ← hS_eq, interiorSubgradImage_sdiff_boundarySlopeImage_eq hΩ.isC1Domain hsc
        hφ.hasC1BoundaryData hu₁ hu₁φ]
    ext p
    exact forall₂_congr fun x hxX ↦ by rw [hq hxX.1]
  have hsub : interiorSubgradImage Ω u₁ ∆ interiorSubgradImage Ω u₂ ⊆
      boundarySlopeImage Ω u₁ ν gτ := fun p hp ↦ by
    by_contra hpS
    rcases hp with ⟨hp1, hp2⟩ | ⟨hp2, hp1⟩
    · have hmem : p ∈ interiorSubgradImage Ω u₁ \ boundarySlopeImage Ω u₁ ν gτ := ⟨hp1, hpS⟩
      rw [hD_sdiff] at hmem; exact hp2 hmem.1
    · have hmem : p ∈ interiorSubgradImage Ω u₂ \ boundarySlopeImage Ω u₁ ν gτ := ⟨hp2, hpS⟩
      rw [← hD_sdiff] at hmem; exact hp1 hmem.1
  exact measure_mono_null hsub (volume_boundarySlopeImage_eq_zero hΩ hsc hφ hu₁)

end BoundaryCharacterization

/-! ### 5. Positive and Negative Witnesses -/

section Witnesses

private lemma quadratic_ball_subdiff_props {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    let u : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ (c / 2) * (‖y‖ ^ 2 - 1)
    ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧ EqOn u 0 (frontier Ω) ∧
      interiorSubgradImage Ω u = ball 0 c ∧
      (∀ x ∈ frontier Ω,
        extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω 0) x =
          (c : EReal)) := by
  intro Ω u
  have hu_cont : ContinuousOn u (closure Ω) :=
    (continuous_const.mul ((continuous_norm.pow 2).sub continuous_const)).continuousOn
  have hu_conv : ConvexOn ℝ Ω u := by
    refine ⟨convex_ball 0 1, fun y _ z _ a b ha hb hab ↦ ?_⟩
    dsimp only [u, smul_eq_mul]
    have hnorm : ‖a • y + b • z‖ ≤ a * ‖y‖ + b * ‖z‖ := (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb])
    have hid : a * ‖y‖ ^ 2 + b * ‖z‖ ^ 2 - (a * ‖y‖ + b * ‖z‖) ^ 2 = a * b * (‖y‖ - ‖z‖) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    have hdiff : (a * (‖y‖ ^ 2 - 1) + b * (‖z‖ ^ 2 - 1)) - (‖a • y + b • z‖ ^ 2 - 1) ≥ 0 := by
      have hb' : b = 1 - a := by linarith
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2,
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖y‖ - ‖z‖))]
    nlinarith
  have hu_bdry : EqOn u 0 (frontier Ω) := fun x hxf ↦ by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_sphere_zero_iff_norm] at hxf
    simp [u, hxf]
  have hD : interiorSubgradImage Ω u = ball 0 c := by
    ext p
    rw [mem_interiorSubgradImage_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨x, hxΩ, hsub⟩
      rw [mem_ball_zero_iff] at hxΩ
      have h1x_pos : 0 < 1 - ‖x‖ := sub_pos.mpr hxΩ
      have heq_p : p = c • x := by
        by_contra hne
        let v := p - c • x
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        let t : ℝ := min ((1 - ‖x‖) / (2 * ‖v‖)) (‖v‖ ^ 2 / (c * ‖v‖ ^ 2))
        have ht1 : 0 < (1 - ‖x‖) / (2 * ‖v‖) := div_pos h1x_pos (mul_pos two_pos hv_pos)
        have ht2 : 0 < ‖v‖ ^ 2 / (c * ‖v‖ ^ 2) := by positivity
        have ht_pos : 0 < t := lt_min ht1 ht2
        have hxtΩ : x + t • v ∈ Ω := by
          rw [mem_ball_zero_iff]
          have htv : t * ‖v‖ ≤ (1 - ‖x‖) / 2 := by
            have hle := mul_le_mul_of_nonneg_right (min_le_left ((1 - ‖x‖) / (2 * ‖v‖))
              (‖v‖ ^ 2 / (c * ‖v‖ ^ 2))) hv_pos.le
            calc t * ‖v‖ ≤ ((1 - ‖x‖) / (2 * ‖v‖)) * ‖v‖ := hle
              _ = (1 - ‖x‖) / 2 := by field_simp [hv_pos.ne']
          calc ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
            _ = ‖x‖ + t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
            _ < 1 := by linarith
        have hle_sub := hsub (x + t • v) hxtΩ
        dsimp only [u] at hle_sub
        rw [add_sub_cancel_left, real_inner_smul_right, norm_add_sq_real, norm_smul,
          Real.norm_of_nonneg ht_pos.le, real_inner_smul_right] at hle_sub
        have hcalc : (c / 2) * (‖x‖ ^ 2 + 2 * (t * ⟪x, v⟫_ℝ) + (t * ‖v‖) ^ 2 - 1) -
            ((c / 2) * (‖x‖ ^ 2 - 1) + t * ⟪p, v⟫_ℝ) =
            t * ((c * t / 2 - 1) * ‖v‖ ^ 2) := by
          have hpv : ⟪p, v⟫_ℝ - c * ⟪x, v⟫_ℝ = ‖v‖ ^ 2 := by
            rw [← real_inner_smul_left, ← inner_sub_left, ← real_inner_self_eq_norm_sq]
          linear_combination -t * hpv
        have ht_le : t ≤ 1 / c := by
          calc t ≤ ‖v‖ ^ 2 / (c * ‖v‖ ^ 2) := min_le_right _ _
            _ = 1 / c := by field_simp [hv_pos.ne']
        have hct : c * t ≤ 1 := by
          have := mul_le_mul_of_nonneg_left ht_le hc.le
          rwa [mul_one_div_cancel hc.ne'] at this
        have hneg : t * ((c * t / 2 - 1) * ‖v‖ ^ 2) < 0 :=
          mul_neg_of_pos_of_neg ht_pos
            (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hv_pos))
        linarith
      rw [heq_p, norm_smul, Real.norm_of_nonneg hc.le]
      nlinarith [norm_nonneg x]
    · intro hp_lt
      refine ⟨c⁻¹ • p, ?_, fun y _ ↦ ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
        exact (inv_mul_lt_iff₀ hc).mpr (by simpa using hp_lt)
      · dsimp only [u]
        have hsq : 0 ≤ ‖y - c⁻¹ • p‖ ^ 2 := sq_nonneg _
        rw [norm_sub_sq_real] at hsq
        have hmul := mul_nonneg (half_pos hc).le hsq
        have hexp : (c / 2) * (‖y‖ ^ 2 - 2 * ⟪y, c⁻¹ • p⟫_ℝ + ‖c⁻¹ • p‖ ^ 2) =
            (c / 2) * (‖y‖ ^ 2 - 1) - ((c / 2) * (‖c⁻¹ • p‖ ^ 2 - 1) + ⟪p, y - c⁻¹ • p⟫_ℝ) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), real_inner_smul_right,
            inner_sub_right, real_inner_smul_right, real_inner_comm y p, real_inner_self_eq_norm_sq]
          field_simp [hc.ne']; ring
        linarith
  refine ⟨hu_conv, hu_cont, hu_bdry, hD, fun x hxf ↦ ?_⟩
  have hx_norm : ‖x‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_sphere_zero_iff_norm] at hxf
  have hν_eq : PDE.c1OutwardNormal hn Ω x = x := by
    simpa using PDE.c1OutwardNormal_ball hn 0 zero_lt_one hxf
  have hgτ_eq : PDE.tangentialGrad hn Ω 0 x = 0 := by
    have h0_cd : ContDiffOn ℝ 1 (0 : EuclideanSpace ℝ (Fin n) → ℝ) univ := by
      simpa using (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffOn
    rw [PDE.tangentialGrad_eq_of_extension (PDE.isC1Domain_ball hn 0 zero_lt_one) isOpen_univ
      h0_cd (fun _ _ ↦ rfl) hxf (mem_univ x)]
    have hg0 : ∇ (0 : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by simp [gradient]
    simp [hg0]
  have hxc : x ∈ closure Ω := frontier_subset_closure hxf
  have hmem_c : PDE.tangentialGrad hn Ω 0 x + c • PDE.c1OutwardNormal hn Ω x ∈
      relSubdiff Ω u x := by
    rw [mem_relSubdiff_iff_forall_mem_of_continuousOn hu_cont hxc, hgτ_eq, hν_eq, zero_add]
    intro z _
    dsimp only [u]
    have hsq : 0 ≤ (c / 2) * ‖z - x‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, real_inner_comm, hx_norm] at hsq
    rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm]
    linarith
  have htend : Tendsto (fun r : ℝ ↦ (u x - u (x - r • PDE.c1OutwardNormal hn Ω x)) / r)
      (𝓝[>] 0) (𝓝 c) := by
    have h0 : Tendsto (fun r : ℝ ↦ c - (c / 2) * r) (𝓝 (0 : ℝ)) (𝓝 (c - (c / 2) * 0)) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, sub_zero] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [hν_eq, show x - r • x = (1 - r) • x by simp [sub_smul]]
    dsimp only [u]
    rw [norm_smul, hx_norm, mul_one, Real.norm_eq_abs, sq_abs]; field_simp [hr.ne']; ring
  have hge : (c : EReal) ≤
      extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω 0) x := by
    refine le_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp htend) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    refine secant_le_extremalBoundarySlope hu_cont hxc
      (PDE.norm_c1OutwardNormal (PDE.isC1Domain_ball hn 0 zero_lt_one) hxf)
      (PDE.inner_tangentialGrad_c1OutwardNormal hn Ω 0 x) hr.1 (subset_closure ?_)
    rw [hν_eq, mem_ball_zero_iff, show x - r • x = (1 - r) • x by simp [sub_smul],
      norm_smul, hx_norm, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hr.2])]
    linarith [hr.1]
  exact le_antisymm (extremalBoundarySlope_le_of_mem hmem_c) hge

/-- **Positive witness**: on the open unit ball `ball (0 : EuclideanSpace ℝ (Fin n)) 1` (`0 < n`),
`u y = (1 / 2) * (‖y‖ ^ 2 - 1)` is convex, continuous on `closure Ω`, vanishes on `frontier Ω`, has
`interiorSubgradImage Ω u = ball 0 1`, constant extremal boundary slope `1` on `frontier Ω`, and
`volume (boundarySlopeImage Ω u ν gτ) = 0`. -/
theorem exists_unitBall_quadratic_interiorSubgradImage_witness {n : ℕ} (hn : 0 < n) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧ EqOn u 0 (frontier Ω) ∧
      interiorSubgradImage Ω u = ball 0 1 ∧
      (∀ x ∈ frontier Ω,
        extremalBoundarySlope Ω u (PDE.c1OutwardNormal hn Ω) (PDE.tangentialGrad hn Ω 0) x = 1) ∧
      volume (boundarySlopeImage Ω u (PDE.c1OutwardNormal hn Ω)
        (PDE.tangentialGrad hn Ω 0)) = 0 := by
  intro Ω
  obtain ⟨hconv, hcont, hbdry, hD, hq⟩ := quadratic_ball_subdiff_props hn zero_lt_one
  refine ⟨fun y ↦ (1 / 2 : ℝ) * (‖y‖ ^ 2 - 1), hconv, hcont, hbdry, hD, by simpa using hq, ?_⟩
  have hφ : PDE.HasC11BoundaryData Ω 0 := by
    simpa using PDE.hasC11BoundaryData_continuousLinearMap Ω 0
  exact volume_boundarySlopeImage_eq_zero (PDE.isC11Domain_ball hn 0 zero_lt_one)
    (PDE.isStrictlyConvexDomain_ball hn 0 zero_lt_one) hφ hcont

/-- **Negative witness (sharpness of equal extremal boundary slope in `cor:D-equality`)**: on
`ball (0 : EuclideanSpace ℝ (Fin n)) 1` (`0 < n`), `u₁ y = (1 / 2) * (‖y‖ ^ 2 - 1)` and
`u₂ y = ‖y‖ ^ 2 - 1` are both convex, continuous on `closure Ω`, and equal to `0` on `frontier Ω`,
yet have distinct extremal boundary slopes (`1` vs `2`) and
`0 < volume (interiorSubgradImage Ω u₁ ∆ interiorSubgradImage Ω u₂)`. -/
theorem exists_unitBall_different_slope_symmDiff_volume_pos {n : ℕ} (hn : 0 < n) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Ω u₁ ∧ ConvexOn ℝ Ω u₂ ∧
      ContinuousOn u₁ (closure Ω) ∧ ContinuousOn u₂ (closure Ω) ∧
      EqOn u₁ 0 (frontier Ω) ∧ EqOn u₂ 0 (frontier Ω) ∧
      0 < volume (interiorSubgradImage Ω u₁ ∆ interiorSubgradImage Ω u₂) := by
  intro Ω
  obtain ⟨hconv1, hcont1, hbdry1, hD1, _⟩ := quadratic_ball_subdiff_props hn zero_lt_one
  obtain ⟨hconv2, hcont2, hbdry2, hD2, _⟩ := quadratic_ball_subdiff_props hn two_pos
  refine ⟨fun y ↦ (1 / 2 : ℝ) * (‖y‖ ^ 2 - 1), fun y ↦ (2 / 2 : ℝ) * (‖y‖ ^ 2 - 1),
    hconv1, hconv2, hcont1, hcont2, hbdry1, hbdry2, ?_⟩
  rw [hD1, hD2]
  let z : EuclideanSpace ℝ (Fin n) := (3 / 2 : ℝ) • EuclideanSpace.single ⟨0, hn⟩ 1
  have hz_norm : ‖z‖ = 3 / 2 := by
    simp [z, norm_smul, PiLp.norm_single]
  have hsub : ball z (1 / 4) ⊆ (ball 0 1 ∆ ball 0 2 : Set (EuclideanSpace ℝ (Fin n))) := by
    intro w hw
    rw [mem_ball, dist_eq_norm] at hw
    have hw_hi : ‖w‖ < 2 := by
      have h1 : ‖w‖ ≤ ‖z‖ + ‖w - z‖ := by
        calc ‖w‖ = ‖z + (w - z)‖ := by congr 1; abel
          _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
      rw [hz_norm] at h1; linarith
    have hw_lo : 1 ≤ ‖w‖ := by
      have h1 : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
        calc ‖z‖ = ‖w + (z - w)‖ := by congr 1; abel
          _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
          _ = ‖w‖ + ‖w - z‖ := by rw [norm_sub_rev]
      rw [hz_norm] at h1; linarith
    exact Or.inr ⟨mem_ball_zero_iff.mpr hw_hi, fun hw1 ↦ by
      linarith [mem_ball_zero_iff.mp hw1]⟩
  exact (measure_ball_pos volume z (by norm_num)).trans_le (measure_mono hsub)

end Witnesses

end TauCeti

end
