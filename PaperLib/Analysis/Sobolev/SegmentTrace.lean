module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.SimplexMesh
import PaperLib.NumericalAnalysis.FiniteElement.SimplicialSobolevEstimate.Basic

/-!
# Sobolev $H^1$ Trace on Line Segments in $\mathbb{R}^2$

Constructs the bounded linear $W^{1,2}(\Omega) \to L^2([p, q], \mathcal{H}^1)$ Sobolev trace
operator along a non-degenerate straight line segment `[p, q]` adjacent to an open interior
triangle inside an open set `Ω ⊆ EuclideanSpace ℝ (Fin 2)`, obtained by restricting to the
interior triangle and applying the polyhedral facet trace.

## Main definitions

- `PaperLib.Analysis.Sobolev.openTriangle`: open triangle spanned by `p`, `q`, and an interior
  apex `apex`.
- `PaperLib.Analysis.Sobolev.openTriangleOpens`: `openTriangle p q apex` packaged as
  `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`.
- `PaperLib.Analysis.Sobolev.segmentTraceCLM`: bounded linear Sobolev trace operator
  `TauCeti.W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (μHE[1].restrict (segment ℝ p q))`.

## Main results

- `PaperLib.Analysis.Sobolev.openTriangle_eq_interior_closedInterior`: equivalence with
  `interior T.closedInterior` when `T.points = ![apex, p, q]`.
- `PaperLib.Analysis.Sobolev.segmentTraceCLM_ae_eq_of_continuousOn`: on functions with a
  continuous representative up to the closure of the triangle, the trace agrees $\mathcal{H}^1$-a.e.
  with pointwise restriction.
- `PaperLib.Analysis.Sobolev.segmentTraceCLM_eq_of_restrict`: compatibility with
  `TauCeti.W1p.restrictL`.
- `PaperLib.Analysis.Sobolev.segmentTraceCLM_eq_zero_of_mem_w1p0Submodule`: the trace vanishes
  on `TauCeti.w1p0Submodule volume Ω 2` when the open segment is disjoint from `Ω`.
- `PaperLib.Analysis.Sobolev.segmentTraceCLM_eq_zero_of_ae_eq_zero_near`: the trace vanishes
  for functions vanishing a.e. in a neighborhood of the open segment inside the triangle.
- `PaperLib.Analysis.Sobolev.segmentTraceCLM_ae_eq_of_same_side_subset`,
  `PaperLib.Analysis.Sobolev.segmentTraceCLM_eq_of_same_side`: independence of the interior
  triangle apex on the same side of the supporting line (and restriction to subsegments).
- `PaperLib.Analysis.Sobolev.segmentTraceCLM_eq_of_two_sided`: trace continuity across an
  interior open line segment lying inside `Ω`.

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, ISBN 978-0-8218-4974-3, Section 5.5 (Theorem 1).
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2011, ISBN 978-0-387-70913-0, Chapter 9.
- R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Pure and Applied Mathematics 140,
  Academic Press, 2003, ISBN 978-0-12-044143-3, Chapter 5.
-/

public section

noncomputable section

namespace PaperLib.Analysis.Sobolev

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal ContDiff InnerProductSpace RealInnerProductSpace Topology

local notation "Vec2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Open Triangles and Simplicial Identification -/

private lemma affineIndependent_of_not_collinear {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) :
    AffineIndependent ℝ ![apex, p, q] := by
  rw [affineIndependent_iff_not_collinear_set]
  intro hcol
  apply hnc
  have hset : ({p, q, apex} : Set Vec2) = {apex, p, q} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rwa [hset]

private noncomputable def triangleOfVertices {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) : Affine.Triangle ℝ Vec2 :=
  ⟨![apex, p, q], affineIndependent_of_not_collinear hnc⟩

private lemma ne_of_not_collinear {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) : p ≠ q := by
  intro hpq
  subst hpq
  apply hnc
  have hset : ({p, p, apex} : Set Vec2) = {p, apex} := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  exact collinear_pair ℝ p apex

private lemma not_collinear_of_inner_lt {p q apex n : Vec2} {c : ℝ}
    (hpq : p ≠ q) (hpn : ⟪p, n⟫_ℝ = c) (hqn : ⟪q, n⟫_ℝ = c) (ha : ⟪apex, n⟫_ℝ < c) :
    ¬ Collinear ℝ ({p, q, apex} : Set Vec2) := by
  intro hcol
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd ({p, q, apex} : Set Vec2)).mp hcol
  obtain ⟨r₁, hr₁⟩ := hv p (by simp)
  obtain ⟨r₂, hr₂⟩ := hv q (by simp)
  obtain ⟨r₃, hr₃⟩ := hv apex (by simp)
  have hne : r₁ ≠ r₂ := by
    intro h
    apply hpq
    rw [hr₁, hr₂, h]
  have hqp : q - p = (r₂ - r₁) • v := by
    rw [hr₁, hr₂, vadd_eq_add, vadd_eq_add]
    module
  have hvn : ⟪v, n⟫_ℝ = 0 := by
    have h0 : ⟪q - p, n⟫_ℝ = 0 := by rw [inner_sub_left, hqn, hpn, sub_self]
    rw [hqp, real_inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne.symm)
  have hap : apex - p = (r₃ - r₁) • v := by
    rw [hr₁, hr₃, vadd_eq_add, vadd_eq_add]
    module
  have h0 : ⟪apex - p, n⟫_ℝ = 0 := by rw [hap, real_inner_smul_left, hvn, mul_zero]
  rw [inner_sub_left, hpn] at h0
  linarith

/-- Open triangle spanned by base vertices `p`, `q` and apex `apex` in `EuclideanSpace ℝ (Fin 2)`.
-/
def openTriangle (p q apex : Vec2) : Set Vec2 :=
  { x | ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧ x = (1 - u - v) • p + u • q + v • apex }

/-- Definitional unfolding of `openTriangle`. -/
theorem openTriangle_def (p q apex : Vec2) :
    openTriangle p q apex =
      { x | ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧ x = (1 - u - v) • p + u • q + v • apex } := by
  rfl

/-- Membership characterization for `openTriangle`. -/
@[grind =]
theorem mem_openTriangle_iff {p q apex x : Vec2} :
    x ∈ openTriangle p q apex ↔
      ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v < 1 ∧ x = (1 - u - v) • p + u • q + v • apex := by
  exact Iff.rfl

private lemma mem_interior_closedInterior_iff_barycentricCoord_pos
    (T : Affine.Triangle ℝ Vec2) (x : Vec2) :
    x ∈ interior T.closedInterior ↔ ∀ i : Fin 3, 0 < FiniteElement.barycentricCoord T i x := by
  rw [FiniteElement.interior_closedInterior_eq_openPolyhedron T, TauCeti.mem_openPolyhedron_iff]
  refine forall_congr' fun i => ?_
  have hpos : 0 < ‖FiniteElement.affineGrad (FiniteElement.barycentricCoord T i)‖ :=
    norm_pos_iff.mpr (FiniteElement.affineGrad_barycentricCoord_ne_zero T i)
  rw [FiniteElement.barycentricCoord_apply_eq_norm_mul_sub T i x,
    mul_pos_iff_of_pos_left hpos, sub_pos]

/-- Identification of `openTriangle p q apex` with `interior T.closedInterior` when
`T.points = ![apex, p, q]`. -/
theorem openTriangle_eq_interior_closedInterior {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q]) :
    openTriangle p q apex = interior T.closedInterior := by
  have hT0 : T.points 0 = apex := by rw [hT]; rfl
  have hT1 : T.points 1 = p := by rw [hT]; rfl
  have hT2 : T.points 2 = q := by rw [hT]; rfl
  ext x
  rw [mem_openTriangle_iff, mem_interior_closedInterior_iff_barycentricCoord_pos]
  constructor
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    let w : Fin 3 → ℝ := ![v, 1 - u - v, u]
    have hw_sum : ∑ i : Fin 3, w i = 1 := by
      rw [Fin.sum_univ_three]
      change v + (1 - u - v) + u = 1
      ring
    have hcomb : Finset.univ.affineCombination ℝ T.points w =
        (1 - u - v) • p + u • q + v • apex := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum, Fin.sum_univ_three,
        hT0, hT1, hT2]
      change v • apex + (1 - u - v) • p + u • q = (1 - u - v) • p + u • q + v • apex
      abel
    have hcoord : ∀ i : Fin 3, FiniteElement.barycentricCoord T i
        ((1 - u - v) • p + u • q + v • apex) = w i := fun i => by
      rw [← hcomb, FiniteElement.barycentricCoord_def]
      exact (FiniteElement.simplexAffineBasis T).coord_apply_combination_of_mem
        (Finset.mem_univ i) hw_sum
    intro i
    rw [hcoord i]
    fin_cases i
    · exact hv
    · change 0 < 1 - u - v; linarith
    · exact hu
  · intro hpos
    have hsum : ∑ i : Fin 3, FiniteElement.barycentricCoord T i x = 1 :=
      FiniteElement.sum_barycentricCoord T x
    rw [Fin.sum_univ_three] at hsum
    have hx_comb := (FiniteElement.simplexAffineBasis T).affineCombination_coord_eq_self x
    have hsum' := (FiniteElement.simplexAffineBasis T).sum_coord_apply_eq_one x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum', Fin.sum_univ_three] at hx_comb
    simp only [FiniteElement.simplexAffineBasis_apply, hT0, hT1, hT2] at hx_comb
    simp only [FiniteElement.barycentricCoord_def] at hsum hpos
    refine ⟨(FiniteElement.simplexAffineBasis T).coord 2 x,
      (FiniteElement.simplexAffineBasis T).coord 0 x, hpos 2, hpos 0, ?_, ?_⟩
    · linarith [hpos 1]
    · have h1 : 1 - (FiniteElement.simplexAffineBasis T).coord 2 x -
          (FiniteElement.simplexAffineBasis T).coord 0 x =
          (FiniteElement.simplexAffineBasis T).coord 1 x := by linarith
      rw [h1]
      conv_lhs => rw [← hx_comb]
      abel

/-- Identification of `closure (openTriangle p q apex)` with `T.closedInterior` when
`T.points = ![apex, p, q]`. -/
theorem closure_openTriangle_eq_closedInterior {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q]) :
    closure (openTriangle p q apex) = T.closedInterior := by
  rw [openTriangle_eq_interior_closedInterior T hT, FiniteElement.closure_interior_closedInterior T]

/-- An open triangle spanned by non-collinear vertices in `EuclideanSpace ℝ (Fin 2)` is open. -/
theorem isOpen_openTriangle {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) :
    IsOpen (openTriangle p q apex) := by
  rw [openTriangle_eq_interior_closedInterior (triangleOfVertices hnc) rfl]
  exact isOpen_interior

/-- `openTriangle p q apex` packaged as `TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))`. -/
def openTriangleOpens {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) : Opens Vec2 :=
  ⟨openTriangle p q apex, isOpen_openTriangle hnc⟩

/-- Coercion of `openTriangleOpens` to `Set (EuclideanSpace ℝ (Fin 2))`. -/
@[simp, grind =]
theorem coe_openTriangleOpens {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) :
    (openTriangleOpens hnc : Set Vec2) = openTriangle p q apex := by
  rfl

/-- Membership in `openTriangleOpens`. -/
@[simp, grind =]
theorem mem_openTriangleOpens_iff {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2)) {x : Vec2} :
    x ∈ openTriangleOpens hnc ↔ x ∈ openTriangle p q apex := by
  exact Iff.rfl

/-! ### 2. Bounded Linear Segment Trace Operator -/

private lemma coe_simplexOpens_eq_openTriangle {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q]) :
    (FiniteElement.simplexOpens T : Set Vec2) = openTriangle p q apex := by
  rw [FiniteElement.coe_simplexOpens T, openTriangle_eq_interior_closedInterior T hT]

private lemma simplexOpens_le_of_subset {Ω : Opens Vec2} {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q])
    (hsub : openTriangle p q apex ⊆ (Ω : Set Vec2)) :
    FiniteElement.simplexOpens T ≤ Ω := by
  change (FiniteElement.simplexOpens T : Set Vec2) ⊆ (Ω : Set Vec2)
  rw [coe_simplexOpens_eq_openTriangle T hT]
  exact hsub

private lemma polyhedronFacet_zero_eq_segment {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q]) :
    TauCeti.polyhedronFacet (FiniteElement.simplexOutwardNormal T)
        (FiniteElement.simplexFacetThreshold T) 0 =
      segment ℝ p q := by
  rw [← FiniteElement.simplexFace_eq_polyhedronFacet T 0,
    ← NumericalAnalysis.DiscontinuousGalerkin.triangleEdge_eq_simplexFace T 0,
    NumericalAnalysis.DiscontinuousGalerkin.triangleEdge_eq_segment T 0, hT]
  rfl

private lemma measure_segment_eq_polyhedronFacet {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q]) :
    (μHE[1] : Measure Vec2).restrict (segment ℝ p q) =
      (μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (FiniteElement.simplexOutwardNormal T)
          (FiniteElement.simplexFacetThreshold T) 0) := by
  rw [finrank_euclideanSpace_fin, polyhedronFacet_zero_eq_segment T hT]

private def facetToSegmentLp {p q apex : Vec2}
    (T : Affine.Triangle ℝ Vec2) (hT : T.points = ![apex, p, q]) :
    Lp ℝ 2 ((μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (FiniteElement.simplexOutwardNormal T)
          (FiniteElement.simplexFacetThreshold T) 0)) →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p q)) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
    rw [one_smul, measure_segment_eq_polyhedronFacet T hT])

/-- Bounded linear Sobolev trace operator `W^{1,2}(Ω) →L[ℝ] L^2([p, q], μHE[1])` along the
segment `segment ℝ p q` adjacent to an open interior triangle `openTriangle p q apex ⊆ Ω`. -/
def segmentTraceCLM {Ω : Opens Vec2} {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hsub : openTriangle p q apex ⊆ (Ω : Set Vec2)) :
    TauCeti.W1p volume Ω 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p q)) :=
  let T := triangleOfVertices hnc
  (facetToSegmentLp T rfl).comp <|
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (FiniteElement.isBounded_openPolyhedron_simplex T) 0).comp <|
      TauCeti.W1p.restrictL (simplexOpens_le_of_subset T rfl hsub)

/-- Classical boundary consistency of `segmentTraceCLM`: if `u ∈ W^{1,2}(Ω)` agrees `volume`-a.e.
on `openTriangle p q apex` with a function `g` continuous on `closure (openTriangle p q apex)`,
then `segmentTraceCLM hnc hsub u` agrees `μHE[1]`-a.e. on `segment ℝ p q` with `g`. -/
theorem segmentTraceCLM_ae_eq_of_continuousOn {Ω : Opens Vec2} {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hsub : openTriangle p q apex ⊆ (Ω : Set Vec2))
    {u : TauCeti.W1p volume Ω 2} {g : Vec2 → ℝ}
    (hg : ContinuousOn g (closure (openTriangle p q apex)))
    (hu : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle p q apex)] g) :
    (segmentTraceCLM hnc hsub u : Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (segment ℝ p q)]
      g := by
  let T := triangleOfVertices hnc
  have hle : FiniteElement.simplexOpens T ≤ Ω := simplexOpens_le_of_subset T rfl hsub
  have hop : TauCeti.openPolyhedron (FiniteElement.simplexOutwardNormal T)
      (FiniteElement.simplexFacetThreshold T) = openTriangle p q apex := by
    rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T,
      ← openTriangle_eq_interior_closedInterior T rfl]
  have hg' : ContinuousOn g (closure (TauCeti.openPolyhedron
      (FiniteElement.simplexOutwardNormal T) (FiniteElement.simplexFacetThreshold T))) := by
    rwa [hop]
  have hu' : (TauCeti.W1p.value (TauCeti.W1p.restrictL hle u) : Vec2 → ℝ) =ᵐ[volume.restrict
      (TauCeti.openPolyhedron (FiniteElement.simplexOutwardNormal T)
        (FiniteElement.simplexFacetThreshold T))] g := by
    have hval := TauCeti.W1p.value_restrictL_ae hle u
    have hu_op : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict
        (TauCeti.openPolyhedron (FiniteElement.simplexOutwardNormal T)
          (FiniteElement.simplexFacetThreshold T))] g := hop ▸ hu
    exact hval.trans hu_op
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top
    (FiniteElement.isBounded_openPolyhedron_simplex T) 0 hg' hu'
  have hle_meas : (μHE[1] : Measure Vec2).restrict (segment ℝ p q) ≤
      (1 : ℝ≥0∞) • (μHE[Module.finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet (FiniteElement.simplexOutwardNormal T)
          (FiniteElement.simplexFacetThreshold T) 0) := by
    rw [one_smul, measure_segment_eq_polyhedronFacet T rfl]
  have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hle_meas
    (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
      (FiniteElement.isBounded_openPolyhedron_simplex T) 0 (TauCeti.W1p.restrictL hle u))
  change ((facetToSegmentLp T rfl) (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
    (FiniteElement.isBounded_openPolyhedron_simplex T) 0
    (TauCeti.W1p.restrictL hle u)) : Vec2 → ℝ) =ᵐ[
    (μHE[1] : Measure Vec2).restrict (segment ℝ p q)] g
  exact hcoe.trans (htr.filter_mono (ae_mono (le_of_eq (measure_segment_eq_polyhedronFacet T rfl))))

/-- Compatibility of `segmentTraceCLM` with `TauCeti.W1p.restrictL`. -/
@[simp]
theorem segmentTraceCLM_eq_of_restrict {Ω Ω' : Opens Vec2} {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hΩ' : Ω' ≤ Ω)
    (hsub' : openTriangle p q apex ⊆ (Ω' : Set Vec2))
    (u : TauCeti.W1p volume Ω 2) :
    segmentTraceCLM hnc hsub' (TauCeti.W1p.restrictL hΩ' u) =
      segmentTraceCLM hnc (hsub'.trans (SetLike.coe_subset_coe.mpr hΩ')) u := by
  let T := triangleOfVertices hnc
  have hle' : FiniteElement.simplexOpens T ≤ Ω' := simplexOpens_le_of_subset T rfl hsub'
  have hle : FiniteElement.simplexOpens T ≤ Ω :=
    simplexOpens_le_of_subset T rfl (hsub'.trans (SetLike.coe_subset_coe.mpr hΩ'))
  change (facetToSegmentLp T rfl)
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (FiniteElement.isBounded_openPolyhedron_simplex T) 0
        (TauCeti.W1p.restrictL hle' (TauCeti.W1p.restrictL hΩ' u))) =
    (facetToSegmentLp T rfl)
      (TauCeti.W1p.polyhedronFacetTrace (p := 2) ENNReal.ofNat_ne_top
        (FiniteElement.isBounded_openPolyhedron_simplex T) 0
        (TauCeti.W1p.restrictL hle u))
  rw [TauCeti.W1p.restrictL_restrictL]

private lemma euclideanHausdorff1_singleton (p : Vec2) :
    (μHE[1] : Measure Vec2) {p} = 0 := by
  have := Measure.nullSingletonClass_hausdorff Vec2 (show (0 : ℝ) < (1 : ℕ) by norm_num)
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]

private lemma isCompact_segment2D (p q : Vec2) : IsCompact (segment ℝ p q) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma measurableSet_segment2D (p q : Vec2) : MeasurableSet (segment ℝ p q) :=
  (isCompact_segment2D p q).isClosed.measurableSet

private lemma ae_mem_openSegment_restrict_segment (p q : Vec2) :
    ∀ᵐ x ∂(μHE[1] : Measure Vec2).restrict (segment ℝ p q), x ∈ openSegment ℝ p q := by
  have hnull : (μHE[1] : Measure Vec2) (segment ℝ p q \ openSegment ℝ p q) = 0 := by
    have hsub_pair : segment ℝ p q \ openSegment ℝ p q ⊆ ({p, q} : Set Vec2) := by
      intro x ⟨hx_seg, hx_open⟩
      rw [← insert_endpoints_openSegment ℝ p q] at hx_seg
      rcases hx_seg with rfl | rfl | hx_in
      · simp
      · simp
      · exact absurd hx_in hx_open
    refine measure_mono_null hsub_pair ?_
    rw [show ({p, q} : Set Vec2) = {p} ∪ {q} by ext x; simp [or_comm]]
    exact measure_union_null (euclideanHausdorff1_singleton p) (euclideanHausdorff1_singleton q)
  rw [ae_restrict_iff' (measurableSet_segment2D p q), ae_iff]
  have hset : { a | ¬ (a ∈ segment ℝ p q → a ∈ openSegment ℝ p q) } =
      segment ℝ p q \ openSegment ℝ p q := by
    ext x
    simp
  rw [hset]
  exact hnull

/-- Vanishing of the trace on `W^{1,2}_0(Ω)` when `openSegment ℝ p q` is disjoint from `Ω`. -/
theorem segmentTraceCLM_eq_zero_of_mem_w1p0Submodule {Ω : Opens Vec2} {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hsub : openTriangle p q apex ⊆ (Ω : Set Vec2))
    (hdisj : Disjoint (openSegment ℝ p q) (Ω : Set Vec2))
    {u : TauCeti.W1p volume Ω 2} (hu : u ∈ TauCeti.w1p0Submodule volume Ω 2) :
    segmentTraceCLM hnc hsub u = 0 := by
  let S : Set (TauCeti.W1p volume Ω 2) := { w | segmentTraceCLM hnc hsub w = 0 }
  have hS_closed : IsClosed S := isClosed_eq (segmentTraceCLM hnc hsub).continuous continuous_const
  refine TauCeti.w1p0Submodule_subset_of_isClosed hS_closed (fun φ => ?_) hu
  change segmentTraceCLM hnc hsub (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) = 0
  have hval : (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Ω 2 φ) : Vec2 → ℝ) =ᵐ[
      volume.restrict (openTriangle p q apex)] (φ : Vec2 → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hsub (TauCeti.W1p.value_ofTestFunctionₗ_ae φ)
  have htr := segmentTraceCLM_ae_eq_of_continuousOn hnc hsub φ.continuous.continuousOn hval
  apply Lp.ext
  refine htr.trans ?_
  filter_upwards [ae_mem_openSegment_restrict_segment p q,
    (Lp.coeFn_zero ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p q))).symm] with
    x hx_open hx0
  rw [← hx0]
  exact image_eq_zero_of_notMem_tsupport fun hxs =>
    Set.disjoint_left.mp hdisj hx_open (φ.tsupport_subset hxs)

/-! ### 3. Apex Independence, Two-Sided Continuity, and Local Vanishing -/

private lemma subtriangle_subset_openTriangle {p q apex p' q' apex' : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hp' : p' ∈ (triangleOfVertices hnc).closedInterior)
    (hq' : q' ∈ (triangleOfVertices hnc).closedInterior)
    (ha' : apex' ∈ openTriangle p q apex) :
    openTriangle p' q' apex' ⊆ openTriangle p q apex := by
  let T := triangleOfVertices hnc
  rw [openTriangle_eq_interior_closedInterior T rfl,
    FiniteElement.interior_closedInterior_eq_openPolyhedron T] at ha' ⊢
  rw [FiniteElement.closedInterior_eq_closedPolyhedron T] at hp' hq'
  intro x hx
  rcases mem_openTriangle_iff.mp hx with ⟨u, v, hu, hv, huv, rfl⟩
  rw [TauCeti.mem_openPolyhedron_iff] at ha' ⊢
  rw [TauCeti.mem_closedPolyhedron_iff] at hp' hq'
  intro i
  have h1 : 0 < 1 - u - v := by linarith
  have hsum_coeff : 1 - u - v + u + v = 1 := by ring
  calc ⟪(1 - u - v) • p' + u • q' + v • apex', FiniteElement.simplexOutwardNormal T i⟫_ℝ
      = (1 - u - v) * ⟪p', FiniteElement.simplexOutwardNormal T i⟫_ℝ +
          u * ⟪q', FiniteElement.simplexOutwardNormal T i⟫_ℝ +
          v * ⟪apex', FiniteElement.simplexOutwardNormal T i⟫_ℝ := by
        simp only [inner_add_left, real_inner_smul_left]
    _ < (1 - u - v) * FiniteElement.simplexFacetThreshold T i +
          u * FiniteElement.simplexFacetThreshold T i +
          v * FiniteElement.simplexFacetThreshold T i := by
        have h_p := mul_le_mul_of_nonneg_left (hp' i) h1.le
        have h_q := mul_le_mul_of_nonneg_left (hq' i) hu.le
        have h_a := mul_lt_mul_of_pos_left (ha' i) hv
        linarith
    _ = FiniteElement.simplexFacetThreshold T i := by rw [← add_mul, ← add_mul, hsum_coeff, one_mul]

private theorem segmentTraceCLM_ae_eq_of_subset_openPolyhedron
    {Ω : Opens Vec2} {ι : Type*} [Finite ι] {ν : ι → Vec2} {c : ι → ℝ}
    (hbdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c))
    (hP_sub : TauCeti.openPolyhedron ν c ⊆ (Ω : Set Vec2))
    {p q apex₁ p' q' apex₂ : Vec2}
    (hnc₁ : ¬ Collinear ℝ ({p, q, apex₁} : Set Vec2))
    (hsub₁ : openTriangle p q apex₁ ⊆ (Ω : Set Vec2))
    (h₁_in_P : openTriangle p q apex₁ ⊆ TauCeti.openPolyhedron ν c)
    (hnc₂ : ¬ Collinear ℝ ({p', q', apex₂} : Set Vec2))
    (hsub₂ : openTriangle p' q' apex₂ ⊆ (Ω : Set Vec2))
    (h₂_in_P : openTriangle p' q' apex₂ ⊆ TauCeti.openPolyhedron ν c)
    (hseg : segment ℝ p' q' ⊆ segment ℝ p q)
    (u : TauCeti.W1p volume Ω 2) :
    (segmentTraceCLM hnc₁ hsub₁ u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₂ hsub₂ u : Vec2 → ℝ) := by
  let P : Opens Vec2 := TauCeti.openPolyhedronOpens ν c
  have hP_le : P ≤ Ω := hP_sub
  have h1P : openTriangle p q apex₁ ⊆ (P : Set Vec2) := h₁_in_P
  have h2P : openTriangle p' q' apex₂ ⊆ (P : Set Vec2) := h₂_in_P
  have hle_meas : (μHE[1] : Measure Vec2).restrict (segment ℝ p' q') ≤
      (1 : ℝ≥0∞) • (μHE[1] : Measure Vec2).restrict (segment ℝ p q) := by
    rw [one_smul]
    exact Measure.restrict_mono hseg le_rfl
  let S₁ : TauCeti.W1p volume P 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p' q')) :=
    (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hle_meas).comp
      (segmentTraceCLM hnc₁ h1P)
  let S₂ : TauCeti.W1p volume P 2 →L[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p' q')) :=
    segmentTraceCLM hnc₂ h2P
  have hS_eq : S₁ = S₂ := by
    have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
      (F := Vec2) (p := 2) ENNReal.ofNat_ne_top hbdd
    refine ContinuousLinearMap.ext fun w => ?_
    refine DenseRange.induction_on hd w (isClosed_eq S₁.continuous S₂.continuous) fun φ => ?_
    apply Lp.ext
    let wφ := TauCeti.W1p.restrictL (le_top : P ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hval := TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae
      (mu := volume) (U := P) (p := 2) le_top φ
    have h1 : (S₁ wφ : Vec2 → ℝ) =ᵐ[
        (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')] (φ : Vec2 → ℝ) := by
      have htr₁ := segmentTraceCLM_ae_eq_of_continuousOn hnc₁ h1P φ.continuous.continuousOn
        (ae_restrict_of_ae_restrict_of_subset h1P hval)
      have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hle_meas
        (segmentTraceCLM hnc₁ h1P wφ)
      exact hcoe.trans (ae_restrict_of_ae_restrict_of_subset hseg htr₁)
    have h2 : (S₂ wφ : Vec2 → ℝ) =ᵐ[
        (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')] (φ : Vec2 → ℝ) :=
      segmentTraceCLM_ae_eq_of_continuousOn hnc₂ h2P φ.continuous.continuousOn
        (ae_restrict_of_ae_restrict_of_subset h2P hval)
    exact h1.trans h2.symm
  have hS1_u : (S₁ (TauCeti.W1p.restrictL hP_le u) : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₁ hsub₁ u : Vec2 → ℝ) := by
    have hcoe := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top hle_meas
      (segmentTraceCLM hnc₁ h1P (TauCeti.W1p.restrictL hP_le u))
    have hres := congrArg (fun f : Lp ℝ 2 _ => (f : Vec2 → ℝ))
      (segmentTraceCLM_eq_of_restrict hnc₁ hP_le h1P u)
    exact hcoe.trans (Filter.EventuallyEq.of_eq hres)
  have hS2_u : S₂ (TauCeti.W1p.restrictL hP_le u) = segmentTraceCLM hnc₂ hsub₂ u :=
    segmentTraceCLM_eq_of_restrict hnc₂ hP_le h2P u
  have heq_u : S₁ (TauCeti.W1p.restrictL hP_le u) = segmentTraceCLM hnc₂ hsub₂ u := by
    rw [hS_eq, hS2_u]
  rw [← heq_u]
  exact hS1_u.symm

private lemma inner_eq_on_segment {p q n : Vec2} {c : ℝ}
    (hpn : ⟪p, n⟫_ℝ = c) (hqn : ⟪q, n⟫_ℝ = c) {x : Vec2} (hx : x ∈ segment ℝ p q) :
    ⟪x, n⟫_ℝ = c := by
  rcases hx with ⟨a, b, -, -, hab, rfl⟩
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hpn, hqn, ← add_mul, hab,
    one_mul]

private lemma midpoint_mem_openSegment {p q p' q' : Vec2}
    (hp' : p' ∈ segment ℝ p q) (hq' : q' ∈ segment ℝ p q) (hpq' : p' ≠ q') :
    (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • q' ∈ openSegment ℝ p q := by
  rw [segment_eq_image] at hp' hq'
  rcases hp' with ⟨t₁, ht₁, rfl⟩
  rcases hq' with ⟨t₂, ht₂, rfl⟩
  have hne : t₁ ≠ t₂ := fun h => hpq' (by rw [h])
  have hlt1 : 0 < (t₁ + t₂) / 2 := by
    rcases eq_or_lt_of_le ht₁.1 with h1 | h1
    · have h2 : 0 < t₂ := lt_of_le_of_ne ht₂.1 (fun h => hne (by linarith))
      linarith
    · linarith [ht₂.1]
  have hlt2 : (t₁ + t₂) / 2 < 1 := by
    rcases eq_or_lt_of_le ht₁.2 with h1 | h1
    · have h2 : t₂ < 1 := lt_of_le_of_ne ht₂.2 (fun h => hne (by linarith))
      linarith
    · linarith [ht₂.2]
  refine ⟨1 - (t₁ + t₂) / 2, (t₁ + t₂) / 2, by linarith, hlt1, by ring, ?_⟩
  module

private lemma convex_comb_mem_openTriangle {p q apex m : Vec2}
    (hm : m ∈ openSegment ℝ p q) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (1 - δ) • m + δ • apex ∈ openTriangle p q apex := by
  rcases hm with ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨(1 - δ) * b, δ, mul_pos (sub_pos.mpr hδ1) hb, hδ0, ?_, ?_⟩
  · have : (1 - δ) * b + δ = 1 - (1 - δ) * a := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    rw [this]
    linarith [mul_pos (sub_pos.mpr hδ1) ha]
  · have ha' : 1 - (1 - δ) * b - δ = (1 - δ) * a := by
      have ha'' : a = 1 - b := by linarith
      rw [ha'']; ring
    rw [ha']
    module

/-- Same-side apex and subsegment invariance: if `segment ℝ p' q' ⊆ segment ℝ p q` (`p' ≠ q'`)
and `apex₁, apex₂` lie on the same open half-plane bounded by the line through `p` and `q`, then
the traces from `openTriangle p q apex₁` and `openTriangle p' q' apex₂` agree `μHE[1]`-a.e. on
`segment ℝ p' q'`. -/
theorem segmentTraceCLM_ae_eq_of_same_side_subset {Ω : Opens Vec2}
    {p q apex₁ p' q' apex₂ : Vec2}
    (hnc₁ : ¬ Collinear ℝ ({p, q, apex₁} : Set Vec2))
    (hsub₁ : openTriangle p q apex₁ ⊆ (Ω : Set Vec2))
    (hnc₂ : ¬ Collinear ℝ ({p', q', apex₂} : Set Vec2))
    (hsub₂ : openTriangle p' q' apex₂ ⊆ (Ω : Set Vec2))
    (hseg : segment ℝ p' q' ⊆ segment ℝ p q) (hpq' : p' ≠ q')
    {n : Vec2} {c : ℝ}
    (hpn : ⟪p, n⟫_ℝ = c) (hqn : ⟪q, n⟫_ℝ = c)
    (ha₁ : ⟪apex₁, n⟫_ℝ < c) (ha₂ : ⟪apex₂, n⟫_ℝ < c)
    (u : TauCeti.W1p volume Ω 2) :
    (segmentTraceCLM hnc₁ hsub₁ u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₂ hsub₂ u : Vec2 → ℝ) := by
  let T₁ := triangleOfVertices hnc₁
  let T₂ := triangleOfVertices hnc₂
  have hT2_0 : T₂.points 0 = apex₂ := rfl
  have hT2_1 : T₂.points 1 = p' := rfl
  have hT2_2 : T₂.points 2 = q' := rfl
  have hp'_seg : p' ∈ segment ℝ p q := hseg (left_mem_segment ℝ p' q')
  have hq'_seg : q' ∈ segment ℝ p q := hseg (right_mem_segment ℝ p' q')
  have hp'_in : p' ∈ T₁.closedInterior := by
    rw [← polyhedronFacet_zero_eq_segment T₁ rfl,
      ← FiniteElement.simplexFace_eq_polyhedronFacet T₁ 0] at hp'_seg
    exact hp'_seg.1
  have hq'_in : q' ∈ T₁.closedInterior := by
    rw [← polyhedronFacet_zero_eq_segment T₁ rfl,
      ← FiniteElement.simplexFace_eq_polyhedronFacet T₁ 0] at hq'_seg
    exact hq'_seg.1
  let m : Vec2 := (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • q'
  have hm_open : m ∈ openSegment ℝ p q := midpoint_mem_openSegment hp'_seg hq'_seg hpq'
  let γ : ℝ → Vec2 := fun δ => (1 - δ) • m + δ • apex₁
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hm_comb : m = Finset.univ.affineCombination ℝ T₂.points ![0, (1 / 2 : ℝ), (1 / 2 : ℝ)] := by
    have hw : ∑ i : Fin 3, (![(0 : ℝ), 1 / 2, 1 / 2] i) = 1 := by
      rw [Fin.sum_univ_three]; norm_num
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three,
      hT2_0, hT2_1, hT2_2]
    change m = (0 : ℝ) • apex₂ + (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • q'
    simp [m]
  have hm_b1 : FiniteElement.barycentricCoord T₂ 1 m = 1 / 2 := by
    rw [hm_comb, FiniteElement.barycentricCoord_def]
    exact (FiniteElement.simplexAffineBasis T₂).coord_apply_combination_of_mem
      (Finset.mem_univ 1) (by rw [Fin.sum_univ_three]; norm_num)
  have hm_b2 : FiniteElement.barycentricCoord T₂ 2 m = 1 / 2 := by
    rw [hm_comb, FiniteElement.barycentricCoord_def]
    exact (FiniteElement.simplexAffineBasis T₂).coord_apply_combination_of_mem
      (Finset.mem_univ 2) (by rw [Fin.sum_univ_three]; norm_num)
  have h1_nhds : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < FiniteElement.barycentricCoord T₂ 1 (γ δ) := by
    have hc := (FiniteElement.barycentricCoord T₂ 1).continuous_of_finiteDimensional.comp hγ_cont
    have h0 : (FiniteElement.barycentricCoord T₂ 1 ∘ γ) 0 = 1 / 2 := by
      simp [γ, hm_b1]
    exact (hc.tendsto 0).eventually (lt_mem_nhds (by rw [h0]; norm_num))
  have h2_nhds : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < FiniteElement.barycentricCoord T₂ 2 (γ δ) := by
    have hc := (FiniteElement.barycentricCoord T₂ 2).continuous_of_finiteDimensional.comp hγ_cont
    have h0 : (FiniteElement.barycentricCoord T₂ 2 ∘ γ) 0 = 1 / 2 := by
      simp [γ, hm_b2]
    exact (hc.tendsto 0).eventually (lt_mem_nhds (by rw [h0]; norm_num))
  have hlt1 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 := Iio_mem_nhds one_pos
  have hIoo : ∀ᶠ δ in 𝓝 (0 : ℝ),
      δ < 1 ∧ 0 < FiniteElement.barycentricCoord T₂ 1 (γ δ) ∧
        0 < FiniteElement.barycentricCoord T₂ 2 (γ δ) :=
    hlt1.and (h1_nhds.and h2_nhds)
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hIoo
  let δ := min (1 / 2 : ℝ) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ_ball : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have ⟨hδ1, hb1, hb2⟩ := hr hδ_ball
  let apex₃ := γ δ
  have ha₃_T1 : apex₃ ∈ openTriangle p q apex₁ := convex_comb_mem_openTriangle hm_open hδ_pos hδ1
  have hp'n : ⟪p', n⟫_ℝ = c := inner_eq_on_segment hpn hqn hp'_seg
  have hq'n : ⟪q', n⟫_ℝ = c := inner_eq_on_segment hpn hqn hq'_seg
  have hmn : ⟪m, n⟫_ℝ = c := by
    simp only [m, inner_add_left, real_inner_smul_left, hp'n, hq'n]
    ring
  have ha₃_n : ⟪apex₃, n⟫_ℝ < c := by
    simp only [apex₃, γ, inner_add_left, real_inner_smul_left, hmn]
    nlinarith
  have hb0 : 0 < FiniteElement.barycentricCoord T₂ 0 apex₃ := by
    have hx_comb := (FiniteElement.simplexAffineBasis T₂).affineCombination_coord_eq_self apex₃
    have hsum := FiniteElement.sum_barycentricCoord T₂ apex₃
    have hsum' := (FiniteElement.simplexAffineBasis T₂).sum_coord_apply_eq_one apex₃
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum', Fin.sum_univ_three] at hx_comb
    simp only [FiniteElement.simplexAffineBasis_apply, hT2_0, hT2_1, hT2_2] at hx_comb
    rw [Fin.sum_univ_three] at hsum
    have hinner := congrArg (fun z => ⟪z, n⟫_ℝ) hx_comb
    simp only [inner_add_left, real_inner_smul_left, hp'n, hq'n] at hinner
    simp only [FiniteElement.barycentricCoord_def] at hsum ⊢
    have hc_diff : (FiniteElement.simplexAffineBasis T₂).coord 0 apex₃ * (c - ⟪apex₂, n⟫_ℝ) =
        c - ⟪apex₃, n⟫_ℝ := by
      have h12 : (FiniteElement.simplexAffineBasis T₂).coord 1 apex₃ +
          (FiniteElement.simplexAffineBasis T₂).coord 2 apex₃ =
          1 - (FiniteElement.simplexAffineBasis T₂).coord 0 apex₃ := by linarith
      have hlin : (FiniteElement.simplexAffineBasis T₂).coord 0 apex₃ * ⟪apex₂, n⟫_ℝ +
          ((FiniteElement.simplexAffineBasis T₂).coord 1 apex₃ +
            (FiniteElement.simplexAffineBasis T₂).coord 2 apex₃) * c = ⟪apex₃, n⟫_ℝ := by
        linarith [hinner]
      rw [h12] at hlin
      linarith
    exact pos_of_mul_pos_left (hc_diff ▸ sub_pos.mpr ha₃_n) (sub_nonneg.mpr ha₂.le)
  have ha₃_T2 : apex₃ ∈ openTriangle p' q' apex₂ := by
    rw [openTriangle_eq_interior_closedInterior T₂ rfl,
      mem_interior_closedInterior_iff_barycentricCoord_pos]
    intro i
    fin_cases i <;> assumption
  have hnc₃ : ¬ Collinear ℝ ({p', q', apex₃} : Set Vec2) :=
    not_collinear_of_inner_lt hpq' hp'n hq'n ha₃_n
  have h3_in_1 : openTriangle p' q' apex₃ ⊆ openTriangle p q apex₁ :=
    subtriangle_subset_openTriangle hnc₁ hp'_in hq'_in ha₃_T1
  have h3_in_2 : openTriangle p' q' apex₃ ⊆ openTriangle p' q' apex₂ :=
    subtriangle_subset_openTriangle hnc₂
      (T₂.point_mem_closedInterior 1) (T₂.point_mem_closedInterior 2) ha₃_T2
  have hsub₃ : openTriangle p' q' apex₃ ⊆ (Ω : Set Vec2) := h3_in_1.trans hsub₁
  have h13 : (segmentTraceCLM hnc₁ hsub₁ u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₃ hsub₃ u : Vec2 → ℝ) := by
    refine segmentTraceCLM_ae_eq_of_subset_openPolyhedron
      (FiniteElement.isBounded_openPolyhedron_simplex T₁) ?_ hnc₁ hsub₁ ?_ hnc₃ hsub₃ ?_ hseg u
    · rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T₁,
        ← openTriangle_eq_interior_closedInterior T₁ rfl]
      exact hsub₁
    · rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T₁,
        ← openTriangle_eq_interior_closedInterior T₁ rfl]
    · rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T₁,
        ← openTriangle_eq_interior_closedInterior T₁ rfl]
      exact h3_in_1
  have h23 : (segmentTraceCLM hnc₂ hsub₂ u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₃ hsub₃ u : Vec2 → ℝ) := by
    refine segmentTraceCLM_ae_eq_of_subset_openPolyhedron
      (FiniteElement.isBounded_openPolyhedron_simplex T₂) ?_ hnc₂ hsub₂ ?_ hnc₃ hsub₃ ?_
      subset_rfl u
    · rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T₂,
        ← openTriangle_eq_interior_closedInterior T₂ rfl]
      exact hsub₂
    · rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T₂,
        ← openTriangle_eq_interior_closedInterior T₂ rfl]
    · rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T₂,
        ← openTriangle_eq_interior_closedInterior T₂ rfl]
      exact h3_in_2
  exact h13.trans h23.symm

/-- Same-side apex independence in `L^2([p, q], μHE[1])`. -/
theorem segmentTraceCLM_eq_of_same_side {Ω : Opens Vec2} {p q apex₁ apex₂ : Vec2}
    (hnc₁ : ¬ Collinear ℝ ({p, q, apex₁} : Set Vec2))
    (hsub₁ : openTriangle p q apex₁ ⊆ (Ω : Set Vec2))
    (hnc₂ : ¬ Collinear ℝ ({p, q, apex₂} : Set Vec2))
    (hsub₂ : openTriangle p q apex₂ ⊆ (Ω : Set Vec2))
    {n : Vec2} {c : ℝ}
    (hpn : ⟪p, n⟫_ℝ = c) (hqn : ⟪q, n⟫_ℝ = c)
    (ha₁ : ⟪apex₁, n⟫_ℝ < c) (ha₂ : ⟪apex₂, n⟫_ℝ < c)
    (u : TauCeti.W1p volume Ω 2) :
    segmentTraceCLM hnc₁ hsub₁ u = segmentTraceCLM hnc₂ hsub₂ u :=
  Lp.ext (segmentTraceCLM_ae_eq_of_same_side_subset hnc₁ hsub₁ hnc₂ hsub₂ subset_rfl
    (ne_of_not_collinear hnc₁) hpn hqn ha₁ ha₂ u)

private lemma exists_subtriangle_subset_inter {p q apex p' q' : Vec2} {U : Set Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hU : IsOpen U) (hseg : segment ℝ p' q' ⊆ segment ℝ p q) (hpq' : p' ≠ q')
    (hsegU : segment ℝ p' q' ⊆ U) :
    ∃ apex' : Vec2,
      (¬ Collinear ℝ ({p', q', apex'} : Set Vec2)) ∧
      openTriangle p' q' apex' ⊆ openTriangle p q apex ∩ U ∧
      ∀ {n : Vec2} {c : ℝ}, ⟪p, n⟫_ℝ = c → ⟪q, n⟫_ℝ = c → ⟪apex, n⟫_ℝ < c → ⟪apex', n⟫_ℝ < c := by
  let T := triangleOfVertices hnc
  have hp'_seg : p' ∈ segment ℝ p q := hseg (left_mem_segment ℝ p' q')
  have hq'_seg : q' ∈ segment ℝ p q := hseg (right_mem_segment ℝ p' q')
  have hp'_in : p' ∈ T.closedInterior := by
    rw [← polyhedronFacet_zero_eq_segment T rfl,
      ← FiniteElement.simplexFace_eq_polyhedronFacet T 0] at hp'_seg
    exact hp'_seg.1
  have hq'_in : q' ∈ T.closedInterior := by
    rw [← polyhedronFacet_zero_eq_segment T rfl,
      ← FiniteElement.simplexFace_eq_polyhedronFacet T 0] at hq'_seg
    exact hq'_seg.1
  let m : Vec2 := (1 / 2 : ℝ) • p' + (1 / 2 : ℝ) • q'
  have hm_open : m ∈ openSegment ℝ p q := midpoint_mem_openSegment hp'_seg hq'_seg hpq'
  obtain ⟨r, hr_pos, hthick⟩ := (isCompact_segment2D p' q').exists_thickening_subset_open hU hsegU
  let δ : ℝ := min (1 / 2 : ℝ) (r / (2 * (dist apex m + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
  have hδ_lt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_dist : δ * dist apex m < r := by
    calc δ * dist apex m
        ≤ (r / (2 * (dist apex m + 1))) * dist apex m :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ < (r / (2 * (dist apex m + 1))) * (2 * (dist apex m + 1)) := by
          refine mul_lt_mul_of_pos_left ?_ (div_pos hr_pos (by positivity))
          linarith [dist_nonneg (x := apex) (y := m)]
      _ = r := div_mul_cancel₀ _ (by positivity)
  let apex' := (1 - δ) • m + δ • apex
  have ha'_T : apex' ∈ openTriangle p q apex := convex_comb_mem_openTriangle hm_open hδ_pos hδ_lt
  have hinner_lt : ∀ {n : Vec2} {c : ℝ},
      ⟪p, n⟫_ℝ = c → ⟪q, n⟫_ℝ = c → ⟪apex, n⟫_ℝ < c → ⟪apex', n⟫_ℝ < c := by
    intro n c hpn hqn ha
    have hp'n : ⟪p', n⟫_ℝ = c := inner_eq_on_segment hpn hqn hp'_seg
    have hq'n : ⟪q', n⟫_ℝ = c := inner_eq_on_segment hpn hqn hq'_seg
    have hmn : ⟪m, n⟫_ℝ = c := by
      simp only [m, inner_add_left, real_inner_smul_left, hp'n, hq'n]; ring
    simp only [apex', inner_add_left, real_inner_smul_left, hmn]
    nlinarith
  have hn0 := FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T (i := 0) (j := 1) (by decide)
  have hn1 := FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T (i := 0) (j := 2) (by decide)
  have hT1 : T.points 1 = p := rfl
  have hT2 : T.points 2 = q := rfl
  have hpn0 : ⟪p, FiniteElement.simplexOutwardNormal T 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T 0 := hT1 ▸ hn0
  have hqn0 : ⟪q, FiniteElement.simplexOutwardNormal T 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T 0 := hT2 ▸ hn1
  have halt : ⟪apex, FiniteElement.simplexOutwardNormal T 0⟫_ℝ <
      FiniteElement.simplexFacetThreshold T 0 := by
    have hT0 : T.points 0 = apex := rfl
    rw [FiniteElement.simplexFacetThreshold_def T 0, hT0]
    linarith [FiniteElement.simplexAltitude_pos T 0]
  have hnc' : ¬ Collinear ℝ ({p', q', apex'} : Set Vec2) :=
    not_collinear_of_inner_lt hpq' (inner_eq_on_segment hpn0 hqn0 hp'_seg)
      (inner_eq_on_segment hpn0 hqn0 hq'_seg) (hinner_lt hpn0 hqn0 halt)
  refine ⟨apex', hnc', fun x hx => ⟨subtriangle_subset_openTriangle hnc hp'_in hq'_in ha'_T hx,
    hthick ?_⟩, hinner_lt⟩
  rcases mem_openTriangle_iff.mp hx with ⟨a, b, ha, hb, hab, rfl⟩
  let t := a + b / 2
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  let y := (1 - t) • p' + t • q'
  have hy_seg : y ∈ segment ℝ p' q' := segment_eq_image ℝ p' q' ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hdiff : ((1 - a - b) • p' + a • q' + b • apex') - y = (b * δ) • (apex - m) := by
    simp only [apex', y, m, t]
    module
  rw [Metric.mem_thickening_iff]
  refine ⟨y, hy_seg, ?_⟩
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (mul_nonneg hb.le hδ_pos.le),
    ← dist_eq_norm]
  calc b * δ * dist apex m ≤ 1 * δ * dist apex m := by
        gcongr
        linarith
    _ = δ * dist apex m := by rw [one_mul]
    _ < r := hδ_dist

private lemma subsegment_param_spec {p q : Vec2} (hpq : p ≠ q) (k : ℕ) :
    let ε : ℝ := 1 / ((k : ℝ) + 3)
    let p' := (1 - ε) • p + ε • q
    let q' := ε • p + (1 - ε) • q
    p' ≠ q' ∧ segment ℝ p' q' ⊆ openSegment ℝ p q ∧ segment ℝ p' q' ⊆ segment ℝ p q := by
  intro ε p' q'
  have hε0 : 0 < ε := by positivity
  have hε_half : ε < 1 / 2 := by
    dsimp [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hpq' : p' ≠ q' := by
    intro heq
    have hsub : q' - p' = (1 - 2 * ε) • (q - p) := by
      simp only [p', q']; module
    rw [heq, sub_self] at hsub
    have h12 : (1 - 2 * ε : ℝ) ≠ 0 := by linarith
    exact hpq (sub_eq_zero.mp ((smul_eq_zero.mp hsub.symm).resolve_left h12)).symm
  have hsub_open : segment ℝ p' q' ⊆ openSegment ℝ p q := by
    intro x hx
    rw [segment_eq_image] at hx
    rcases hx with ⟨t, ⟨ht0, ht1⟩, rfl⟩
    let s := (1 - t) * ε + t * (1 - ε)
    have hs0 : 0 < s := by nlinarith
    have hs1 : s < 1 := by nlinarith
    refine ⟨1 - s, s, sub_pos.mpr hs1, hs0, by ring, ?_⟩
    simp only [p', q', s]
    module
  exact ⟨hpq', hsub_open, hsub_open.trans (openSegment_subset_segment ℝ p q)⟩

private lemma ae_eq_segment_of_forall_subsegment {p q : Vec2} {f g : Vec2 → ℝ}
    (hf : ∀ k : ℕ,
      let ε : ℝ := 1 / ((k : ℝ) + 3)
      f =ᵐ[(μHE[1] : Measure Vec2).restrict (segment ℝ ((1 - ε) • p + ε • q)
        (ε • p + (1 - ε) • q))] g) :
    f =ᵐ[(μHE[1] : Measure Vec2).restrict (segment ℝ p q)] g := by
  let S : ℕ → Set Vec2 := fun k =>
    let ε : ℝ := 1 / ((k : ℝ) + 3)
    segment ℝ ((1 - ε) • p + ε • q) (ε • p + (1 - ε) • q)
  have hopen_sub : openSegment ℝ p q ⊆ ⋃ k : ℕ, S k := by
    intro x hx
    rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min ha hb)
    have hk' : 1 / ((k : ℝ) + 3) < min a b := by
      have h1 : 1 / ((k : ℝ) + 3) < 1 / ((k : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact h1.trans hk
    have hεa : 1 / ((k : ℝ) + 3) < a := hk'.trans_le (min_le_left _ _)
    have hεb : 1 / ((k : ℝ) + 3) < b := hk'.trans_le (min_le_right _ _)
    have hden : (0 : ℝ) < 1 - 2 * (1 / ((k : ℝ) + 3)) := by linarith
    let ε : ℝ := 1 / ((k : ℝ) + 3)
    let t : ℝ := (b - ε) / (1 - 2 * ε)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    refine mem_iUnion.mpr ⟨k, ?_⟩
    dsimp [S]
    rw [segment_eq_image]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    have ha_eq : a = 1 - b := by linarith
    have hden' : 1 - 2 * ε ≠ 0 := hden.ne'
    have ht_eq : (1 - t) * ε + t * (1 - ε) = b := by
      dsimp [t]
      rw [show (1 - (b - ε) / (1 - 2 * ε)) * ε + (b - ε) / (1 - 2 * ε) * (1 - ε) =
        ε + (b - ε) / (1 - 2 * ε) * (1 - 2 * ε) by ring, div_mul_cancel₀ _ hden']
      ring
    have hs_eq : (1 - t) * (1 - ε) + t * ε = a := by linarith
    calc (1 - t) • ((1 - ε) • p + ε • q) + t • (ε • p + (1 - ε) • q)
        = ((1 - t) * (1 - ε) + t * ε) • p + ((1 - t) * ε + t * (1 - ε)) • q := by module
      _ = a • p + b • q := by rw [hs_eq, ht_eq]
  have hae_union : ∀ᵐ x ∂(μHE[1] : Measure Vec2), x ∈ ⋃ k : ℕ, S k → f x = g x := by
    have h_each : ∀ k : ℕ, ∀ᵐ x ∂(μHE[1] : Measure Vec2), x ∈ S k → f x = g x := fun k =>
      (ae_restrict_iff' (measurableSet_segment2D _ _)).1 (hf k)
    filter_upwards [ae_all_iff.2 h_each] with x hx hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    exact hx k hk
  rw [EventuallyEq, ae_restrict_iff' (measurableSet_segment2D p q)]
  have hae_open := (ae_restrict_iff' (measurableSet_segment2D p q)).1
    (ae_mem_openSegment_restrict_segment p q)
  filter_upwards [hae_open, hae_union] with x hx_open hx_union hx_seg
  exact hx_union (hopen_sub (hx_open hx_seg))

/-- Local vanishing near the open segment: if `u ∈ W^{1,2}(Ω)` agrees `volume`-a.e. with `0` on
`openTriangle p q apex ∩ U` for an open set `U ⊇ openSegment ℝ p q`, then the segment trace
vanishes. -/
theorem segmentTraceCLM_eq_zero_of_ae_eq_zero_near {Ω : Opens Vec2} {p q apex : Vec2}
    (hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2))
    (hsub : openTriangle p q apex ⊆ (Ω : Set Vec2))
    {U : Set Vec2} (hU : IsOpen U) (hsegU : openSegment ℝ p q ⊆ U)
    {u : TauCeti.W1p volume Ω 2}
    (hu : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle p q apex ∩ U)] 0) :
    segmentTraceCLM hnc hsub u = 0 := by
  let T := triangleOfVertices hnc
  have hn0 := FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T (i := 0) (j := 1) (by decide)
  have hn1 := FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T (i := 0) (j := 2) (by decide)
  have hT1 : T.points 1 = p := rfl
  have hT2 : T.points 2 = q := rfl
  have hpn0 : ⟪p, FiniteElement.simplexOutwardNormal T 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T 0 := hT1 ▸ hn0
  have hqn0 : ⟪q, FiniteElement.simplexOutwardNormal T 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T 0 := hT2 ▸ hn1
  have halt : ⟪apex, FiniteElement.simplexOutwardNormal T 0⟫_ℝ <
      FiniteElement.simplexFacetThreshold T 0 := by
    have hT0 : T.points 0 = apex := rfl
    rw [FiniteElement.simplexFacetThreshold_def T 0, hT0]
    linarith [FiniteElement.simplexAltitude_pos T 0]
  apply Lp.ext
  refine (ae_eq_segment_of_forall_subsegment fun k => ?_).trans
    (Lp.coeFn_zero ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p q))).symm
  dsimp only
  set ε : ℝ := 1 / ((k : ℝ) + 3)
  set p' := (1 - ε) • p + ε • q
  set q' := ε • p + (1 - ε) • q
  obtain ⟨hpq', hsub_open, hsub_seg⟩ := subsegment_param_spec (ne_of_not_collinear hnc) k
  obtain ⟨apex', hnc', htri_sub, hinner'⟩ := exists_subtriangle_subset_inter hnc hU hsub_seg hpq'
    (hsub_open.trans hsegU)
  have hsub'_Ω : openTriangle p' q' apex' ⊆ (Ω : Set Vec2) :=
    htri_sub.trans (inter_subset_left.trans hsub)
  let Ω' := openTriangleOpens hnc'
  have hΩ' : Ω' ≤ Ω := hsub'_Ω
  have hu_tri : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict (Ω' : Set Vec2)] 0 :=
    ae_restrict_of_ae_restrict_of_subset htri_sub hu
  have h0 : (TauCeti.W1p.value (0 : TauCeti.W1p volume Ω' 2) : Vec2 → ℝ) =ᵐ[
      volume.restrict (Ω' : Set Vec2)] 0 := by
    rw [TauCeti.W1p.value_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω' : Set Vec2))
  have hres0 : TauCeti.W1p.restrictL hΩ' u = 0 :=
    TauCeti.W1p.restrictL_eq_of_value_ae_eq hΩ' (hu_tri.trans h0.symm)
  have htr0 : segmentTraceCLM hnc' hsub'_Ω u = 0 := by
    rw [← segmentTraceCLM_eq_of_restrict hnc' hΩ' subset_rfl u, hres0, map_zero]
  have hsame := segmentTraceCLM_ae_eq_of_same_side_subset hnc hsub hnc' hsub'_Ω hsub_seg hpq'
    hpn0 hqn0 halt (hinner' hpn0 hqn0 halt) u
  have htr0_ae : (segmentTraceCLM hnc' hsub'_Ω u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')] 0 := by
    rw [htr0]
    exact Lp.coeFn_zero ℝ 2 ((μHE[1] : Measure Vec2).restrict (segment ℝ p' q'))
  exact hsame.trans htr0_ae

private noncomputable def boxNormal (e₁ e₂ : Vec2) : Fin 4 → Vec2
  | 0 => -e₁
  | 1 => e₁
  | 2 => -e₂
  | 3 => e₂

private noncomputable def boxThreshold (p' e₁ e₂ : Vec2) (L ρ : ℝ) : Fin 4 → ℝ
  | 0 => ρ - ⟪p', e₁⟫_ℝ
  | 1 => L + ρ + ⟪p', e₁⟫_ℝ
  | 2 => ρ - ⟪p', e₂⟫_ℝ
  | 3 => ρ + ⟪p', e₂⟫_ℝ

private lemma perpVec2_spec (e₁ : Vec2) (he₁ : ‖e₁‖ = 1) :
    let e₂ : Vec2 := WithLp.toLp 2 ![-(e₁ 1), e₁ 0]
    ⟪e₁, e₂⟫_ℝ = 0 ∧ ∀ z : Vec2, ‖z‖ ^ 2 = ⟪z, e₁⟫_ℝ ^ 2 + ⟪z, e₂⟫_ℝ ^ 2 := by
  intro e₂
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) he₁
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have he₂_0 : e₂ 0 = -(e₁ 1) := rfl
  have he₂_1 : e₂ 1 = e₁ 0 := rfl
  have he_orth : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change e₂ 0 * e₁ 0 + e₂ 1 * e₁ 1 = 0
    rw [he₂_0, he₂_1]
    ring
  refine ⟨he_orth, fun z => ?_⟩
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  change z 0 ^ 2 + z 1 ^ 2 =
    (e₁ 0 * z 0 + e₁ 1 * z 1) ^ 2 + (e₂ 0 * z 0 + e₂ 1 * z 1) ^ 2
  rw [he₂_0, he₂_1]
  calc z 0 ^ 2 + z 1 ^ 2
      = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * (z 0 ^ 2 + z 1 ^ 2) := by rw [he₁_sq, one_mul]
    _ = (e₁ 0 * z 0 + e₁ 1 * z 1) ^ 2 + ((-(e₁ 1)) * z 0 + e₁ 0 * z 1) ^ 2 := by ring

private lemma mem_segmentBox_bounds {p' e₁ e₂ x : Vec2} {L ρ : ℝ}
    (hx : x ∈ TauCeti.openPolyhedron (boxNormal e₁ e₂) (boxThreshold p' e₁ e₂ L ρ)) :
    -ρ < ⟪x - p', e₁⟫_ℝ ∧ ⟪x - p', e₁⟫_ℝ < L + ρ ∧
      -ρ < ⟪x - p', e₂⟫_ℝ ∧ ⟪x - p', e₂⟫_ℝ < ρ := by
  rw [TauCeti.mem_openPolyhedron_iff] at hx
  have h0 : ⟪x, -e₁⟫_ℝ < ρ - ⟪p', e₁⟫_ℝ := hx 0
  have h1 : ⟪x, e₁⟫_ℝ < L + ρ + ⟪p', e₁⟫_ℝ := hx 1
  have h2 : ⟪x, -e₂⟫_ℝ < ρ - ⟪p', e₂⟫_ℝ := hx 2
  have h3 : ⟪x, e₂⟫_ℝ < ρ + ⟪p', e₂⟫_ℝ := hx 3
  rw [inner_neg_right] at h0 h2
  rw [inner_sub_left, inner_sub_left]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma isBounded_segmentBox {p' e₁ e₂ : Vec2} {L ρ : ℝ}
    (hnorm : ∀ z : Vec2, ‖z‖ ^ 2 = ⟪z, e₁⟫_ℝ ^ 2 + ⟪z, e₂⟫_ℝ ^ 2) (hL : 0 < L) :
    Bornology.IsBounded (TauCeti.openPolyhedron (boxNormal e₁ e₂) (boxThreshold p' e₁ e₂ L ρ)) := by
  refine isBounded_iff_forall_norm_le.mpr
    ⟨‖p'‖ + Real.sqrt ((L + ρ) ^ 2 + ρ ^ 2), fun x hx => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := mem_segmentBox_bounds hx
  have he1_sq : ⟪x - p', e₁⟫_ℝ ^ 2 ≤ (L + ρ) ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have he2_sq : ⟪x - p', e₂⟫_ℝ ^ 2 ≤ ρ ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have hxp : ‖x - p'‖ ≤ Real.sqrt ((L + ρ) ^ 2 + ρ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (x - p')), hnorm (x - p')]
    exact Real.sqrt_le_sqrt (add_le_add he1_sq he2_sq)
  calc ‖x‖ = ‖(x - p') + p'‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - p'‖ + ‖p'‖ := norm_add_le _ _
    _ ≤ ‖p'‖ + Real.sqrt ((L + ρ) ^ 2 + ρ ^ 2) := by linarith

private lemma segmentBox_subset_thickening {p' q' : Vec2}
    (hpq' : p' ≠ q') {r : ℝ} (hr_pos : 0 < r) :
    let L := dist p' q'
    let e₁ := L⁻¹ • (q' - p')
    let e₂ := WithLp.toLp 2 ![-(e₁ 1), e₁ 0]
    TauCeti.openPolyhedron (boxNormal e₁ e₂) (boxThreshold p' e₁ e₂ L (r / 2)) ⊆
      Metric.thickening r (segment ℝ p' q') := by
  intro L e₁ e₂ x hx
  have hL : 0 < L := dist_pos.mpr hpq'
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hL.ne']
  obtain ⟨he_orth, hnorm_onb⟩ := perpVec2_spec e₁ he₁_norm
  let ρ : ℝ := r / 2
  have hρ : 0 < ρ := half_pos hr_pos
  obtain ⟨h0, h1, h2, h3⟩ := mem_segmentBox_bounds hx
  let s := ⟪x - p', e₁⟫_ℝ
  let t := max (0 : ℝ) (min 1 (s / L))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  let y := (1 - t) • p' + t • q'
  have hy_seg : y ∈ segment ℝ p' q' := segment_eq_image ℝ p' q' ▸ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hqp' : q' - p' = L • e₁ := by
    simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hyp' : y - p' = (t * L) • e₁ := by
    rw [show y - p' = t • (q' - p') by dsimp [y]; module, hqp', smul_smul]
  have he1_diff : ⟪x - y, e₁⟫_ℝ = s - t * L := by
    rw [show x - y = (x - p') - (y - p') by abel, inner_sub_left, hyp', real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one]
  have he1_lt : ⟪x - y, e₁⟫_ℝ ^ 2 < ρ ^ 2 := by
    have habs : |s - t * L| < ρ := by
      rcases le_or_gt s 0 with hs_le | hs_gt
      · have ht_eq : t = 0 := max_eq_left (min_le_of_right_le
          (div_nonpos_of_nonpos_of_nonneg hs_le hL.le))
        rw [ht_eq, zero_mul, sub_zero, abs_of_nonpos hs_le]
        dsimp [ρ, s]
        linarith
      · rcases le_or_gt s L with hs_leL | hs_gtL
        · have ht_eq : t = s / L := by
            rw [show t = max 0 (min 1 (s / L)) from rfl,
              min_eq_right ((div_le_one hL).mpr hs_leL),
              max_eq_right (div_nonneg hs_gt.le hL.le)]
          rw [ht_eq, div_mul_cancel₀ _ hL.ne', sub_self, abs_zero]
          exact hρ
        · have ht_eq : t = 1 := by
            rw [show t = max 0 (min 1 (s / L)) from rfl,
              min_eq_left ((one_le_div hL).mpr hs_gtL.le), max_eq_right zero_le_one]
          rw [ht_eq, one_mul, abs_of_pos (by linarith)]
          dsimp [ρ, s]
          linarith
    rw [he1_diff, ← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg (s - t * L), hρ]) habs
  have he2_diff : ⟪x - y, e₂⟫_ℝ = ⟪x - p', e₂⟫_ℝ := by
    rw [show x - y = (x - p') - (y - p') by abel, inner_sub_left, hyp', real_inner_smul_left,
      he_orth, mul_zero, sub_zero]
  have he2_lt : ⟪x - y, e₂⟫_ℝ ^ 2 < ρ ^ 2 := by
    rw [he2_diff]
    exact sq_lt_sq' (by dsimp [ρ]; linarith) (by dsimp [ρ]; linarith)
  rw [Metric.mem_thickening_iff]
  refine ⟨y, hy_seg, ?_⟩
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y)), ← Real.sqrt_sq hr_pos.le,
    Real.sqrt_lt_sqrt_iff (sq_nonneg _), hnorm_onb (x - y)]
  have hsum_lt : ⟪x - y, e₁⟫_ℝ ^ 2 + ⟪x - y, e₂⟫_ℝ ^ 2 < ρ ^ 2 + ρ ^ 2 := add_lt_add he1_lt he2_lt
  have hr2 : ρ ^ 2 + ρ ^ 2 < r ^ 2 := by
    dsimp [ρ]
    nlinarith
  exact hsum_lt.trans hr2

private lemma segment_subset_segmentBox {p' q' : Vec2} (hpq' : p' ≠ q') {ρ : ℝ} (hρ : 0 < ρ) :
    let L := dist p' q'
    let e₁ := L⁻¹ • (q' - p')
    let e₂ := WithLp.toLp 2 ![-(e₁ 1), e₁ 0]
    segment ℝ p' q' ⊆ TauCeti.openPolyhedron (boxNormal e₁ e₂) (boxThreshold p' e₁ e₂ L ρ) := by
  intro L e₁ e₂ y hy
  have hL : 0 < L := dist_pos.mpr hpq'
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hL.ne']
  obtain ⟨he_orth, -⟩ := perpVec2_spec e₁ he₁_norm
  rw [segment_eq_image] at hy
  rcases hy with ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hqp' : q' - p' = L • e₁ := by
    simp only [e₁, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have hyp' : ((1 - t) • p' + t • q') - p' = (t * L) • e₁ := by
    rw [show ((1 - t) • p' + t • q') - p' = t • (q' - p') by module, hqp', smul_smul]
  have he1_y : ⟪((1 - t) • p' + t • q') - p', e₁⟫_ℝ = t * L := by
    rw [hyp', real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one]
  have he2_y : ⟪((1 - t) • p' + t • q') - p', e₂⟫_ℝ = 0 := by
    rw [hyp', real_inner_smul_left, he_orth, mul_zero]
  rw [inner_sub_left] at he1_y he2_y
  rw [TauCeti.mem_openPolyhedron_iff]
  intro i
  fin_cases i
  · change ⟪(1 - t) • p' + t • q', -e₁⟫_ℝ < ρ - ⟪p', e₁⟫_ℝ
    rw [inner_neg_right]
    have : 0 ≤ t * L := mul_nonneg ht0 hL.le
    linarith
  · change ⟪(1 - t) • p' + t • q', e₁⟫_ℝ < L + ρ + ⟪p', e₁⟫_ℝ
    have : t * L ≤ L := mul_le_of_le_one_left hL.le ht1
    linarith
  · change ⟪(1 - t) • p' + t • q', -e₂⟫_ℝ < ρ - ⟪p', e₂⟫_ℝ
    rw [inner_neg_right]
    linarith
  · change ⟪(1 - t) • p' + t • q', e₂⟫_ℝ < ρ + ⟪p', e₂⟫_ℝ
    linarith

/-- Two-sided trace continuity across an interior open segment: if `openSegment ℝ p q ⊆ Ω`, the
segment trace is independent of which side of the line `apex₁` and `apex₂` lie on. -/
theorem segmentTraceCLM_eq_of_two_sided {Ω : Opens Vec2} {p q apex₁ apex₂ : Vec2}
    (hnc₁ : ¬ Collinear ℝ ({p, q, apex₁} : Set Vec2))
    (hsub₁ : openTriangle p q apex₁ ⊆ (Ω : Set Vec2))
    (hnc₂ : ¬ Collinear ℝ ({p, q, apex₂} : Set Vec2))
    (hsub₂ : openTriangle p q apex₂ ⊆ (Ω : Set Vec2))
    (hseg : openSegment ℝ p q ⊆ (Ω : Set Vec2))
    (u : TauCeti.W1p volume Ω 2) :
    segmentTraceCLM hnc₁ hsub₁ u = segmentTraceCLM hnc₂ hsub₂ u := by
  let T₁ := triangleOfVertices hnc₁
  let T₂ := triangleOfVertices hnc₂
  have hT₁1 : T₁.points 1 = p := rfl
  have hT₁2 : T₁.points 2 = q := rfl
  have hn₁0 : ⟪p, FiniteElement.simplexOutwardNormal T₁ 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T₁ 0 :=
    hT₁1 ▸ FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T₁ (i := 0) (j := 1) (by decide)
  have hn₁1 : ⟪q, FiniteElement.simplexOutwardNormal T₁ 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T₁ 0 :=
    hT₁2 ▸ FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T₁ (i := 0) (j := 2) (by decide)
  have ha₁_lt : ⟪apex₁, FiniteElement.simplexOutwardNormal T₁ 0⟫_ℝ <
      FiniteElement.simplexFacetThreshold T₁ 0 := by
    have hT0 : T₁.points 0 = apex₁ := rfl
    rw [FiniteElement.simplexFacetThreshold_def T₁ 0, hT0]
    linarith [FiniteElement.simplexAltitude_pos T₁ 0]
  have hT₂1 : T₂.points 1 = p := rfl
  have hT₂2 : T₂.points 2 = q := rfl
  have hn₂0 : ⟪p, FiniteElement.simplexOutwardNormal T₂ 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T₂ 0 :=
    hT₂1 ▸ FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T₂ (i := 0) (j := 1) (by decide)
  have hn₂1 : ⟪q, FiniteElement.simplexOutwardNormal T₂ 0⟫_ℝ =
      FiniteElement.simplexFacetThreshold T₂ 0 :=
    hT₂2 ▸ FiniteElement.inner_vertex_simplexOutwardNormal_of_ne T₂ (i := 0) (j := 2) (by decide)
  have ha₂_lt : ⟪apex₂, FiniteElement.simplexOutwardNormal T₂ 0⟫_ℝ <
      FiniteElement.simplexFacetThreshold T₂ 0 := by
    have hT0 : T₂.points 0 = apex₂ := rfl
    rw [FiniteElement.simplexFacetThreshold_def T₂ 0, hT0]
    linarith [FiniteElement.simplexAltitude_pos T₂ 0]
  apply Lp.ext
  refine ae_eq_segment_of_forall_subsegment fun k => ?_
  dsimp only
  set ε : ℝ := 1 / ((k : ℝ) + 3)
  set p' := (1 - ε) • p + ε • q
  set q' := ε • p + (1 - ε) • q
  obtain ⟨hpq', hsub_open, hsub_seg⟩ := subsegment_param_spec (ne_of_not_collinear hnc₁) k
  obtain ⟨r, hr_pos, hthick⟩ :=
    (isCompact_segment2D p' q').exists_thickening_subset_open Ω.isOpen (hsub_open.trans hseg)
  let L : ℝ := dist p' q'
  have hL : 0 < L := dist_pos.mpr hpq'
  let e₁ : Vec2 := L⁻¹ • (q' - p')
  let e₂ : Vec2 := WithLp.toLp 2 ![-(e₁ 1), e₁ 0]
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le, ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hL.ne']
  obtain ⟨-, hnorm_onb⟩ := perpVec2_spec e₁ he₁_norm
  let ν := boxNormal e₁ e₂
  let c := boxThreshold p' e₁ e₂ L (r / 2)
  have hP_bdd : Bornology.IsBounded (TauCeti.openPolyhedron ν c) :=
    isBounded_segmentBox hnorm_onb hL
  have hP_sub : TauCeti.openPolyhedron ν c ⊆ (Ω : Set Vec2) :=
    (segmentBox_subset_thickening hpq' hr_pos).trans hthick
  have hseg_in_P : segment ℝ p' q' ⊆ TauCeti.openPolyhedron ν c :=
    segment_subset_segmentBox hpq' (half_pos hr_pos)
  obtain ⟨apex₁', hnc₁', htri₁', hinner₁'⟩ := exists_subtriangle_subset_inter hnc₁
    (TauCeti.isOpen_openPolyhedron ν c) hsub_seg hpq' hseg_in_P
  obtain ⟨apex₂', hnc₂', htri₂', hinner₂'⟩ := exists_subtriangle_subset_inter hnc₂
    (TauCeti.isOpen_openPolyhedron ν c) hsub_seg hpq' hseg_in_P
  have h1_eq : (segmentTraceCLM hnc₁ hsub₁ u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₁' (htri₁'.trans (inter_subset_left.trans hsub₁)) u : Vec2 → ℝ) :=
    segmentTraceCLM_ae_eq_of_same_side_subset hnc₁ hsub₁ hnc₁' _ hsub_seg hpq' hn₁0 hn₁1 ha₁_lt
      (hinner₁' hn₁0 hn₁1 ha₁_lt) u
  have h2_eq : (segmentTraceCLM hnc₂ hsub₂ u : Vec2 → ℝ) =ᵐ[
      (μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₂' (htri₂'.trans (inter_subset_left.trans hsub₂)) u : Vec2 → ℝ) :=
    segmentTraceCLM_ae_eq_of_same_side_subset hnc₂ hsub₂ hnc₂' _ hsub_seg hpq' hn₂0 hn₂1 ha₂_lt
      (hinner₂' hn₂0 hn₂1 ha₂_lt) u
  have h12_eq : (segmentTraceCLM hnc₁' (htri₁'.trans (inter_subset_left.trans hsub₁)) u :
        Vec2 → ℝ) =ᵐ[(μHE[1] : Measure Vec2).restrict (segment ℝ p' q')]
      (segmentTraceCLM hnc₂' (htri₂'.trans (inter_subset_left.trans hsub₂)) u : Vec2 → ℝ) :=
    segmentTraceCLM_ae_eq_of_subset_openPolyhedron hP_bdd hP_sub hnc₁' _
      (htri₁'.trans inter_subset_right) hnc₂' _ (htri₂'.trans inter_subset_right) subset_rfl u
  exact h1_eq.trans (h12_eq.trans h2_eq.symm)

/-! ### 4. Sanity Checks -/

example :
    let p : Vec2 := WithLp.toLp 2 ![0, 0]
    let q : Vec2 := WithLp.toLp 2 ![1, 0]
    let apex : Vec2 := WithLp.toLp 2 ![0, 1]
    ∃ hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2),
      ∃ u : TauCeti.W1p volume (openTriangleOpens hnc) 2,
        segmentTraceCLM hnc subset_rfl u ≠ 0 := by
  let p : Vec2 := WithLp.toLp 2 ![0, 0]
  let q : Vec2 := WithLp.toLp 2 ![1, 0]
  let apex : Vec2 := WithLp.toLp 2 ![0, 1]
  have hpq : p ≠ q := by
    intro h
    have := congrArg (fun z : Vec2 => z 0) h
    norm_num [p, q] at this
  let n : Vec2 := WithLp.toLp 2 ![0, -1]
  have hpn : ⟪p, n⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [p, n]
  have hqn : ⟪q, n⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q, n]
  have han : ⟪apex, n⟫_ℝ < 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [apex, n]
  have hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2) :=
    not_collinear_of_inner_lt hpq hpn hqn han
  refine ⟨hnc, ?_⟩
  let T := triangleOfVertices hnc
  have hbdd := FiniteElement.isBounded_openPolyhedron_simplex T
  have hcl : closure (openTriangle p q apex) =
      closure (TauCeti.openPolyhedron (FiniteElement.simplexOutwardNormal T)
        (FiniteElement.simplexFacetThreshold T)) := by
    rw [← FiniteElement.interior_closedInterior_eq_openPolyhedron T,
      ← openTriangle_eq_interior_closedInterior T rfl]
  obtain ⟨χ, hχ, -, hχ1, hχc, -⟩ :=
    hbdd.isCompact_closure.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  let φ : 𝓓((⊤ : Opens Vec2), ℝ) := ⟨χ, hχ, hχc, subset_univ _⟩
  let u : TauCeti.W1p volume (openTriangleOpens hnc) 2 :=
    TauCeti.W1p.restrictL (le_top : openTriangleOpens hnc ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  refine ⟨u, fun h0 => ?_⟩
  have hval : (TauCeti.W1p.value u : Vec2 → ℝ) =ᵐ[volume.restrict (openTriangle p q apex)]
      (φ : Vec2 → ℝ) :=
    TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : openTriangleOpens hnc ≤ ⊤) φ
  have htr := segmentTraceCLM_ae_eq_of_continuousOn hnc subset_rfl φ.continuous.continuousOn hval
  have hae0 := Lp.eq_zero_iff_ae_eq_zero.1 h0
  have hae_false : ∀ᵐ x ∂(μHE[1] : Measure Vec2).restrict (segment ℝ p q), False := by
    filter_upwards [htr, hae0, ae_restrict_mem (measurableSet_segment2D p q)] with
      x hx_tr hx0 hx_seg
    have hx_cl : x ∈ closure (TauCeti.openPolyhedron (FiniteElement.simplexOutwardNormal T)
        (FiniteElement.simplexFacetThreshold T)) := by
      rw [← hcl, closure_openTriangle_eq_closedInterior T rfl,
        FiniteElement.closedInterior_eq_closedPolyhedron T]
      rw [← polyhedronFacet_zero_eq_segment T rfl,
        ← FiniteElement.simplexFace_eq_polyhedronFacet T 0] at hx_seg
      rw [← FiniteElement.closedInterior_eq_closedPolyhedron T]
      exact hx_seg.1
    have h1 : (φ : Vec2 → ℝ) x = 1 := (hχ1 x hx_cl).self_of_nhds
    exact one_ne_zero (h1.symm.trans (hx_tr.symm.trans hx0))
  rw [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hae_false
  have hmeas_pos : 0 < (μHE[1] : Measure Vec2).real (segment ℝ p q) := by
    rw [NumericalAnalysis.DiscontinuousGalerkin.measureReal_segment_euclideanHausdorff1 p q]
    exact dist_pos.mpr hpq
  have hne0 : (μHE[1] : Measure Vec2) (segment ℝ p q) ≠ 0 := by
    intro hz
    rw [Measure.real_def, hz, ENNReal.toReal_zero] at hmeas_pos
    exact lt_irrefl 0 hmeas_pos
  exact hne0 hae_false

example :
    let p : Vec2 := WithLp.toLp 2 ![0, 0]
    let q : Vec2 := WithLp.toLp 2 ![1, 0]
    let apex : Vec2 := WithLp.toLp 2 ![0, 1]
    ∃ hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2),
      ∃ u : TauCeti.W1p volume (openTriangleOpens hnc) 2,
        u ∈ TauCeti.w1p0Submodule volume (openTriangleOpens hnc) 2 ∧
          TauCeti.W1p.value u ≠ 0 ∧ segmentTraceCLM hnc subset_rfl u = 0 := by
  let p : Vec2 := WithLp.toLp 2 ![0, 0]
  let q : Vec2 := WithLp.toLp 2 ![1, 0]
  let apex : Vec2 := WithLp.toLp 2 ![0, 1]
  have hpq : p ≠ q := by
    intro h
    have := congrArg (fun z : Vec2 => z 0) h
    norm_num [p, q] at this
  let n : Vec2 := WithLp.toLp 2 ![0, -1]
  have hpn : ⟪p, n⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [p, n]
  have hqn : ⟪q, n⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [q, n]
  have han : ⟪apex, n⟫_ℝ < 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; norm_num [apex, n]
  have hnc : ¬ Collinear ℝ ({p, q, apex} : Set Vec2) :=
    not_collinear_of_inner_lt hpq hpn hqn han
  have hne : (openTriangleOpens hnc : Set Vec2).Nonempty := by
    refine ⟨(1 - (1 / 4 : ℝ) - (1 / 4 : ℝ)) • p + (1 / 4 : ℝ) • q + (1 / 4 : ℝ) • apex, ?_⟩
    rw [coe_openTriangleOpens, mem_openTriangle_iff]
    refine ⟨(1 / 4 : ℝ), (1 / 4 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
    rfl
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume)
    (Omega := openTriangleOpens hnc) (p := 2) hne
  have hdisj : Disjoint (openSegment ℝ p q) (openTriangleOpens hnc : Set Vec2) := by
    refine Set.disjoint_left.mpr fun x hx_seg hx_tri => ?_
    rw [coe_openTriangleOpens, mem_openTriangle_iff] at hx_tri
    rcases hx_seg with ⟨a, b, -, -, -, rfl⟩
    rcases hx_tri with ⟨u, v, -, hv, -, hx_eq⟩
    have hcoord := congrArg (fun z : Vec2 => z 1) hx_eq
    norm_num [p, q, apex] at hcoord
    linarith
  exact ⟨hnc, w.1, w.2, hw,
    segmentTraceCLM_eq_zero_of_mem_w1p0Submodule hnc subset_rfl hdisj w.2⟩

end PaperLib.Analysis.Sobolev

end
