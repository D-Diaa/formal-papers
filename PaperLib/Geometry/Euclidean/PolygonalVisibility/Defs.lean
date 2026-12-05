module

public import PaperLib.Geometry.Euclidean.VisibilityReflection
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Separation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Polygonal Visibility, Visibility Graphs, Chord Extensions, and the Beer Index

Core visibility primitives, graph-theoretic visibility structure, maximal chord extensions, and the
convexity-measuring Beer index for subsets of real vector spaces and the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`:

* **Direct visibility and visibility polygons**: `visibleIn` and `visPolygon`, star-convexity
  (`starConvex_visPolygon`), convexity collapse (`visPolygon_eq_self_of_convex`), equivalence with
  `EuclideanGeometry.closedVisibilityCone` and `visibilityCone`, monotonicity, openness for open
  sets, closedness/compactness and Borel measurability for closed/compact sets, and
  closedness/openness of the jointly visible pair locus `{(p, q) | visibleIn S p q}`.
* **Visibility graphs**: `visibilityGraph S M` on any vertex/guard set `M : Set E`, monotonicity in
  `S`, completeness on subsets of convex domains, and clique criterion under convex-hull inclusion.
* **Maximal chord extensions**: `chordExtension S a b`
  (`{q | a ∈ segment ℝ b q ∧ segment ℝ b q ⊆ S}`), ray representation, convexity for `a ≠ b`,
  closedness/compactness inheritance, and attainment of a maximal endpoint segment
  `chordExtension S a b = segment ℝ a q₀` on compact domains.
* **Beer index**: `beerIndex S` measuring the normalized probability that two uniform points of
  `S ⊆ ℝ²` see each other inside `S`, `beerIndex_eq_integral_visPolygon`, bounds
  `0 ≤ beerIndex S ≤ 1`, equality `beerIndex S = 1` on convex sets of positive finite measure,
  strictly positive lower and strictly sub-unit upper criteria on closed sets with interior
  non-visibility pairs, and concrete evaluations on `Polygon.unitSquarePolygon.enclosedRegion`
  (`= 1`) and the non-convex reflex `Polygon.dartPolygon.enclosedRegion` (`0 < beerIndex < 1`).

## Main definitions

* `PaperLib.EuclideanGeometry.visibleIn`, `PaperLib.EuclideanGeometry.visPolygon`,
  `PaperLib.EuclideanGeometry.visibilityGraph`, `PaperLib.EuclideanGeometry.chordExtension`,
  `PaperLib.EuclideanGeometry.beerIndex`.

## Main results

* `PaperLib.EuclideanGeometry.starConvex_visPolygon`,
  `PaperLib.EuclideanGeometry.visPolygon_eq_self_of_convex`,
  `PaperLib.EuclideanGeometry.isOpen_visPolygon`, `PaperLib.EuclideanGeometry.isClosed_visPolygon`,
  `PaperLib.EuclideanGeometry.isCompact_visPolygon`.
* `PaperLib.EuclideanGeometry.visibilityGraph_adj`,
  `PaperLib.EuclideanGeometry.visibilityGraph_eq_top_of_convex`,
  `PaperLib.EuclideanGeometry.isClique_visibilityGraph_of_convexHull_subset`.
* `PaperLib.EuclideanGeometry.convex_chordExtension`,
  `PaperLib.EuclideanGeometry.isClosed_chordExtension`,
  `PaperLib.EuclideanGeometry.isCompact_chordExtension`,
  `PaperLib.EuclideanGeometry.exists_endpoint_chordExtension`.
* `PaperLib.EuclideanGeometry.beerIndex_eq_integral_visPolygon`,
  `PaperLib.EuclideanGeometry.beerIndex_nonneg`, `PaperLib.EuclideanGeometry.beerIndex_le_one`,
  `PaperLib.EuclideanGeometry.beerIndex_eq_one_of_convex`,
  `PaperLib.EuclideanGeometry.beerIndex_pos_of_isClosed_nonempty_interior`,
  `PaperLib.EuclideanGeometry.beerIndex_lt_one_of_isClosed_not_convex_interior`,
  `PaperLib.EuclideanGeometry.beerIndex_unitSquarePolygon`,
  `PaperLib.EuclideanGeometry.dartPolygon_enclosedRegion_eq`,
  `PaperLib.EuclideanGeometry.beerIndex_dartPolygon_pos`,
  `PaperLib.EuclideanGeometry.beerIndex_dartPolygon_lt_one`.

## References

* Gerald Beer, *The index of convexity and the visibility function*, Pacific Journal of
  Mathematics 44 (1973), 59–67, doi:10.2140/pjm.1973.44.59.
* Joseph O'Rourke, *Computational Geometry in C*, Cambridge University Press, 1998,
  doi:10.1017/cbo9780511804120.
* Mark de Berg, Otfried Cheong, Marc van Kreveld, and Mark Overmars, *Computational Geometry:
  Algorithms and Applications*, Springer, 2008, doi:10.1007/978-3-540-77974-2.
-/

public section

open MeasureTheory Set EuclideanGeometry
open scoped EuclideanGeometry

namespace PaperLib.EuclideanGeometry

/-! ### Section 1: Direct Visibility and Visibility Polygons -/

section Visibility

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- Two points `p, q : E` are mutually **visible in `S`** if `p ∈ S`, `q ∈ S`, and the closed
line segment `segment ℝ p q` lies inside `S`. -/
@[expose] def visibleIn (S : Set E) (p q : E) : Prop :=
  p ∈ S ∧ q ∈ S ∧ segment ℝ p q ⊆ S

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.visibleIn`. -/
theorem visibleIn_def (S : Set E) (p q : E) :
    visibleIn S p q = (p ∈ S ∧ q ∈ S ∧ segment ℝ p q ⊆ S) :=
  rfl

/-- Characterization of `PaperLib.EuclideanGeometry.visibleIn`. -/
@[grind =]
theorem visibleIn_iff {S : Set E} {p q : E} :
    visibleIn S p q ↔ p ∈ S ∧ q ∈ S ∧ segment ℝ p q ⊆ S :=
  Iff.rfl

/-- Segment-containment characterization of `PaperLib.EuclideanGeometry.visibleIn`. -/
theorem visibleIn_iff_segment_subset {S : Set E} {p q : E} :
    visibleIn S p q ↔ segment ℝ p q ⊆ S :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨h (left_mem_segment ℝ p q), h (right_mem_segment ℝ p q), h⟩⟩

theorem visibleIn.mem_left {S : Set E} {p q : E} (h : visibleIn S p q) : p ∈ S := h.1

theorem visibleIn.mem_right {S : Set E} {p q : E} (h : visibleIn S p q) : q ∈ S := h.2.1

theorem visibleIn.segment_subset {S : Set E} {p q : E} (h : visibleIn S p q) :
    segment ℝ p q ⊆ S := h.2.2

/-- Symmetry of mutual visibility. -/
theorem visibleIn.symm {S : Set E} {p q : E} (h : visibleIn S p q) : visibleIn S q p :=
  ⟨h.2.1, h.1, by rw [segment_symm]; exact h.2.2⟩

/-- Commutativity equivalence for `PaperLib.EuclideanGeometry.visibleIn`. -/
theorem visibleIn_comm {S : Set E} {p q : E} : visibleIn S p q ↔ visibleIn S q p :=
  ⟨visibleIn.symm, visibleIn.symm⟩

/-- Reflexivity characterization: a point sees itself in `S` iff it belongs to `S`. -/
@[grind =]
theorem visibleIn_self_iff {S : Set E} {p : E} : visibleIn S p p ↔ p ∈ S := by
  simp [visibleIn_iff]

/-- Monotonicity of visibility with respect to domain inclusion. -/
theorem visibleIn.mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) {p q : E} (h : visibleIn S₁ p q) :
    visibleIn S₂ p q :=
  ⟨hS h.1, hS h.2.1, h.2.2.trans hS⟩

/-- In a convex set `S`, every pair of points in `S` is mutually visible. -/
theorem visibleIn_of_convex {S : Set E} (hS : Convex ℝ S) {p q : E} (hp : p ∈ S) (hq : q ∈ S) :
    visibleIn S p q :=
  ⟨hp, hq, hS.segment_subset hp hq⟩

/-- Affine maps preserve mutual visibility into the image domain. -/
theorem visibleIn.map_affineMap (f : E →ᵃ[ℝ] E') {S : Set E} {p q : E} (h : visibleIn S p q) :
    visibleIn (f '' S) (f p) (f q) := by
  refine ⟨mem_image_of_mem f h.1, mem_image_of_mem f h.2.1, ?_⟩
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  refine ⟨a • p + b • q, h.2.2 ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
  exact Convex.combo_affine_apply hab

/-- The **visibility polygon** of `S` from `p`: all points `q ∈ S` whose closed segment `[p, q]`
lies in `S`. -/
@[expose] def visPolygon (S : Set E) (p : E) : Set E :=
  {q ∈ S | segment ℝ p q ⊆ S}

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.visPolygon`. -/
theorem visPolygon_def (S : Set E) (p : E) :
    visPolygon S p = {q ∈ S | segment ℝ p q ⊆ S} :=
  rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.visPolygon`. -/
@[simp, grind =]
theorem mem_visPolygon_iff {S : Set E} {p q : E} :
    q ∈ visPolygon S p ↔ q ∈ S ∧ segment ℝ p q ⊆ S :=
  Iff.rfl

/-- Equivalence between visibility polygon membership and
`PaperLib.EuclideanGeometry.visibleIn`. -/
theorem mem_visPolygon_iff_visibleIn {S : Set E} {p q : E} :
    q ∈ visPolygon S p ↔ visibleIn S p q :=
  ⟨fun h ↦ ⟨h.2 (left_mem_segment ℝ p q), h.1, h.2⟩, fun h ↦ ⟨h.2.1, h.2.2⟩⟩

/-- Every visibility polygon of `S` is contained in `S`. -/
theorem visPolygon_subset (S : Set E) (p : E) : visPolygon S p ⊆ S :=
  fun _ h ↦ h.1

/-- Outside `S`, the visibility polygon is empty. -/
theorem visPolygon_eq_empty_of_notMem {S : Set E} {p : E} (hp : p ∉ S) :
    visPolygon S p = ∅ := by
  ext q
  simp only [mem_visPolygon_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ hseg
  exact hp (hseg (left_mem_segment ℝ p q))

/-- Viewpoint membership in `visPolygon S p` holds iff `p ∈ S`. -/
theorem mem_visPolygon_self_iff {S : Set E} {p : E} : p ∈ visPolygon S p ↔ p ∈ S := by
  simp [mem_visPolygon_iff]

@[simp]
theorem visPolygon_empty (p : E) : visPolygon (∅ : Set E) p = ∅ := by
  ext q; simp

@[simp]
theorem visPolygon_univ (p : E) : visPolygon (Set.univ : Set E) p = Set.univ := by
  ext q; simp

/-- Monotonicity of `visPolygon` with respect to domain inclusion. -/
theorem visPolygon_mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (p : E) :
    visPolygon S₁ p ⊆ visPolygon S₂ p :=
  fun _ h ↦ ⟨hS h.1, h.2.trans hS⟩

private lemma segment_eq_add_smul_Icc (p q : E) :
    segment ℝ p q = (fun τ : ℝ ↦ p + τ • (q - p)) '' Icc (0 : ℝ) 1 := by
  rw [segment_eq_image_lineMap]
  refine congrArg (· '' Icc (0 : ℝ) 1) (funext fun τ ↦ ?_)
  rw [AffineMap.lineMap_apply_module', add_comm]

/-- Coincidence with `EuclideanGeometry.closedVisibilityCone` on all sets `S` and points `p`. -/
theorem visPolygon_eq_closedVisibilityCone (S : Set E) (p : E) :
    visPolygon S p = closedVisibilityCone S p := by
  ext q
  simp only [mem_visPolygon_iff, mem_closedVisibilityCone_iff, segment_eq_add_smul_Icc,
    image_subset_iff]
  rfl

/-- When `p ∈ S`, `visPolygon S p` coincides with `EuclideanGeometry.visibilityCone S p`. -/
theorem visPolygon_eq_visibilityCone_of_mem {S : Set E} {p : E} (hp : p ∈ S) :
    visPolygon S p = visibilityCone S p := by
  rw [visPolygon_eq_closedVisibilityCone, closedVisibilityCone_eq_visibilityCone_of_mem hp]

/-- Bridge between `visibleIn` and `closedVisibilityCone`. -/
theorem visibleIn_iff_mem_closedVisibilityCone {S : Set E} {p q : E} :
    visibleIn S p q ↔ q ∈ closedVisibilityCone S p := by
  rw [← visPolygon_eq_closedVisibilityCone, mem_visPolygon_iff_visibleIn]

/-- Bridge between `visibleIn` and `visibilityCone` when `p ∈ S`. -/
theorem visibleIn_iff_mem_visibilityCone {S : Set E} {p q : E} (hp : p ∈ S) :
    visibleIn S p q ↔ q ∈ visibilityCone S p := by
  rw [← visPolygon_eq_visibilityCone_of_mem hp, mem_visPolygon_iff_visibleIn]

/-- Every visibility polygon `visPolygon S p` is star-convex at `p`. -/
theorem starConvex_visPolygon (S : Set E) (p : E) : StarConvex ℝ p (visPolygon S p) := by
  by_cases hp : p ∈ S
  · rw [visPolygon_eq_visibilityCone_of_mem hp]
    exact starConvex_visibilityCone_of_mem hp
  · rw [visPolygon_eq_empty_of_notMem hp]
    exact starConvex_empty p

/-- If `S` is star-convex at `p`, then `visPolygon S p = S`. -/
theorem visPolygon_eq_self_of_starConvex {S : Set E} {p : E} (hS : StarConvex ℝ p S) :
    visPolygon S p = S := by
  rw [visPolygon_eq_closedVisibilityCone]
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · simp
  · have hp : p ∈ S := by
      simpa using hS hq (zero_le_one' ℝ) (le_refl (0 : ℝ)) (add_zero (1 : ℝ))
    rw [closedVisibilityCone_eq_visibilityCone_of_mem hp]
    exact visibilityCone_eq_self_of_starConvex hS

/-- If `S` is convex and `p ∈ S`, then `visPolygon S p = S`. -/
theorem visPolygon_eq_self_of_convex {S : Set E} {p : E} (hS : Convex ℝ S) (hp : p ∈ S) :
    visPolygon S p = S :=
  visPolygon_eq_self_of_starConvex (hS.starConvex hp)

end Visibility

section VisibilityTopology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- If `S` is open, then `visPolygon S p` is open for every `p : E`. -/
theorem isOpen_visPolygon {S : Set E} (hS : IsOpen S) (p : E) : IsOpen (visPolygon S p) := by
  by_cases hp : p ∈ S
  · rw [visPolygon_eq_visibilityCone_of_mem hp]
    exact isOpen_visibilityCone_of_mem hS hp
  · rw [visPolygon_eq_empty_of_notMem hp]
    exact isOpen_empty

/-- If `S` is closed, then `visPolygon S p` is closed for every `p : E`. -/
theorem isClosed_visPolygon {S : Set E} (hS : IsClosed S) (p : E) : IsClosed (visPolygon S p) := by
  have heq : visPolygon S p = S ∩ ⋂ τ ∈ Icc (0 : ℝ) 1,
      (fun q : E ↦ (1 - τ) • p + τ • q) ⁻¹' S := by
    ext q
    rw [mem_visPolygon_iff, segment_eq_image_lineMap, image_subset_iff]
    simp only [AffineMap.lineMap_apply_module, mem_inter_iff, mem_iInter, mem_preimage,
      subset_def]
  rw [heq]
  refine hS.inter (isClosed_biInter fun τ _ ↦ hS.preimage ?_)
  exact continuous_const.add (continuous_const.smul continuous_id)

/-- If `S` is compact in a Hausdorff space, then `visPolygon S p` is compact. -/
theorem isCompact_visPolygon [T2Space E] {S : Set E} (hS : IsCompact S) (p : E) :
    IsCompact (visPolygon S p) :=
  hS.of_isClosed_subset (isClosed_visPolygon hS.isClosed p) (visPolygon_subset S p)

/-- If `S` is closed, then the jointly visible pair locus `{pq : E × E | visibleIn S pq.1 pq.2}`
is closed in `E × E`. -/
theorem isClosed_setOf_visibleIn {S : Set E} (hS : IsClosed S) :
    IsClosed {pq : E × E | visibleIn S pq.1 pq.2} := by
  have heq : {pq : E × E | visibleIn S pq.1 pq.2} =
      ⋂ τ ∈ Icc (0 : ℝ) 1, (fun pq : E × E ↦ (1 - τ) • pq.1 + τ • pq.2) ⁻¹' S := by
    ext ⟨p, q⟩
    rw [mem_ofPred_eq, visibleIn_iff_segment_subset, segment_eq_image_lineMap, image_subset_iff]
    simp only [AffineMap.lineMap_apply_module, mem_iInter, mem_preimage, subset_def]
  rw [heq]
  exact isClosed_biInter fun τ _ ↦ hS.preimage
    ((continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd))

/-- If `S` is open, then the jointly visible pair locus `{pq : E × E | visibleIn S pq.1 pq.2}`
is open in `E × E`. -/
theorem isOpen_setOf_visibleIn {S : Set E} (hS : IsOpen S) :
    IsOpen {pq : E × E | visibleIn S pq.1 pq.2} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨p, q⟩ hpq
  let f : (E × E) × ℝ → E := fun r ↦ (1 - r.2) • r.1.1 + r.2 • r.1.2
  have hf : Continuous f :=
    ((continuous_const.sub continuous_snd).smul (continuous_fst.comp continuous_fst)).add
      (continuous_snd.smul (continuous_snd.comp continuous_fst))
  have hsub : ({(p, q)} : Set (E × E)) ×ˢ Icc (0 : ℝ) 1 ⊆ f ⁻¹' S := by
    rintro ⟨x, τ⟩ ⟨hx, hτ⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact hpq.2.2 ⟨1 - τ, τ, sub_nonneg.mpr hτ.2, hτ.1, sub_add_cancel _ _, rfl⟩
  obtain ⟨U, V, hU_open, _, hxU, hIccV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hS.preimage hf) hsub
  refine Filter.mem_of_superset (hU_open.mem_nhds (hxU (mem_singleton (p, q)))) ?_
  intro x hxU
  rw [mem_ofPred_eq, visibleIn_iff_segment_subset, segment_eq_image_lineMap]
  rintro _ ⟨τ, hτ, rfl⟩
  rw [AffineMap.lineMap_apply_module]
  exact hUV (mk_mem_prod hxU (hIccV hτ))

/-- If `S` is open in an `OpensMeasurableSpace`, `visPolygon S p` is Borel measurable. -/
theorem measurableSet_visPolygon_of_isOpen [MeasurableSpace E] [OpensMeasurableSpace E]
    {S : Set E} (hS : IsOpen S) (p : E) : MeasurableSet (visPolygon S p) :=
  (isOpen_visPolygon hS p).measurableSet

/-- If `S` is closed in an `OpensMeasurableSpace`, `visPolygon S p` is Borel measurable. -/
theorem measurableSet_visPolygon_of_isClosed [MeasurableSpace E] [OpensMeasurableSpace E]
    {S : Set E} (hS : IsClosed S) (p : E) : MeasurableSet (visPolygon S p) :=
  (isClosed_visPolygon hS p).measurableSet

/-- If `S` is closed in a second-countable `OpensMeasurableSpace`, `{pq | visibleIn S pq.1 pq.2}`
is Borel measurable on `E × E`. -/
theorem measurableSet_setOf_visibleIn_of_isClosed [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {S : Set E} (hS : IsClosed S) :
    MeasurableSet {pq : E × E | visibleIn S pq.1 pq.2} :=
  (isClosed_setOf_visibleIn hS).measurableSet

/-- If `S` is open in a second-countable `OpensMeasurableSpace`, `{pq | visibleIn S pq.1 pq.2}`
is Borel measurable on `E × E`. -/
theorem measurableSet_setOf_visibleIn_of_isOpen [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E] {S : Set E} (hS : IsOpen S) :
    MeasurableSet {pq : E × E | visibleIn S pq.1 pq.2} :=
  (isOpen_setOf_visibleIn hS).measurableSet

end VisibilityTopology

/-! ### Section 2: Visibility Graphs -/

section VisibilityGraph

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **visibility graph** of `S : Set E` on a point/vertex set `M : Set E`: two distinct points
`p, q : ↥M` are adjacent iff the closed line segment `[p.1, q.1]` lies in `S`. -/
@[expose] def visibilityGraph (S : Set E) (M : Set E) : SimpleGraph ↥M where
  Adj p q := p ≠ q ∧ segment ℝ p.1 q.1 ⊆ S
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [segment_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `PaperLib.EuclideanGeometry.visibilityGraph`. -/
theorem visibilityGraph_def (S M : Set E) (p q : ↥M) :
    (visibilityGraph S M).Adj p q = (p ≠ q ∧ segment ℝ p.1 q.1 ⊆ S) :=
  rfl

/-- Adjacency characterization for `PaperLib.EuclideanGeometry.visibilityGraph`. -/
@[simp, grind =]
theorem visibilityGraph_adj {S M : Set E} {p q : ↥M} :
    (visibilityGraph S M).Adj p q ↔ p ≠ q ∧ segment ℝ p.1 q.1 ⊆ S :=
  Iff.rfl

/-- Adjacency characterization in terms of `visibleIn`. -/
theorem visibilityGraph_adj_iff_visibleIn {S M : Set E} {p q : ↥M} :
    (visibilityGraph S M).Adj p q ↔ p ≠ q ∧ visibleIn S p.1 q.1 := by
  simp only [visibilityGraph_adj, visibleIn_iff_segment_subset]

/-- Monotonicity of `visibilityGraph` with respect to domain inclusion. -/
theorem visibilityGraph_mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (M : Set E) :
    visibilityGraph S₁ M ≤ visibilityGraph S₂ M :=
  fun _ _ ⟨hne, hseg⟩ ↦ ⟨hne, hseg.trans hS⟩

/-- If `S` is convex and `M ⊆ S`, then `visibilityGraph S M` is the complete graph `⊤`. -/
theorem visibilityGraph_eq_top_of_convex {S M : Set E} (hS : Convex ℝ S) (hMS : M ⊆ S) :
    visibilityGraph S M = ⊤ := by
  ext p q
  simp only [visibilityGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, hS.segment_subset (hMS p.2) (hMS q.2)⟩⟩

/-- Any subset `K : Set ↥M` whose convex hull lies inside `S` forms a clique in
`visibilityGraph S M`. -/
theorem isClique_visibilityGraph_of_convexHull_subset {S M : Set E} {K : Set ↥M}
    (hK : convexHull ℝ ((Subtype.val : ↥M → E) '' K) ⊆ S) :
    (visibilityGraph S M).IsClique K := by
  intro p hp q hq hpq
  refine ⟨hpq, ?_⟩
  exact (segment_subset_convexHull (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)).trans hK

end VisibilityGraph

/-! ### Section 3: Maximal Chord Extensions -/

section ChordExtension

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **maximal chord extension** in `S` from `b` past `a`: all points `q : E` such that `a`
lies on `[b, q]` and `[b, q] ⊆ S`. -/
@[expose] def chordExtension (S : Set E) (a b : E) : Set E :=
  {q | a ∈ segment ℝ b q ∧ segment ℝ b q ⊆ S}

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.chordExtension`. -/
theorem chordExtension_def (S : Set E) (a b : E) :
    chordExtension S a b = {q | a ∈ segment ℝ b q ∧ segment ℝ b q ⊆ S} :=
  rfl

/-- Membership characterization of `PaperLib.EuclideanGeometry.chordExtension`. -/
@[simp, grind =]
theorem mem_chordExtension_iff {S : Set E} {a b q : E} :
    q ∈ chordExtension S a b ↔ a ∈ segment ℝ b q ∧ segment ℝ b q ⊆ S :=
  Iff.rfl

/-- Every point of `chordExtension S a b` lies in `S`. -/
theorem chordExtension_subset (S : Set E) (a b : E) : chordExtension S a b ⊆ S :=
  fun _ h ↦ h.2 (right_mem_segment ℝ b _)

/-- Every point of `chordExtension S a b` lies in `visPolygon S b`. -/
theorem chordExtension_subset_visPolygon (S : Set E) (a b : E) :
    chordExtension S a b ⊆ visPolygon S b :=
  fun q h ↦ ⟨h.2 (right_mem_segment ℝ b q), h.2⟩

/-- When `a = b`, `chordExtension S a a` coincides with `visPolygon S a`. -/
@[simp]
theorem chordExtension_self (S : Set E) (a : E) :
    chordExtension S a a = visPolygon S a := by
  ext q
  simp only [mem_chordExtension_iff, left_mem_segment, true_and, mem_visPolygon_iff]
  exact ⟨fun h ↦ ⟨h (right_mem_segment ℝ a q), h⟩, fun h ↦ h.2⟩

/-- The point `a` lies in `chordExtension S a b` iff `visibleIn S b a`. -/
theorem mem_chordExtension_self_iff {S : Set E} {a b : E} :
    a ∈ chordExtension S a b ↔ visibleIn S b a := by
  simp only [mem_chordExtension_iff, right_mem_segment, true_and, visibleIn_iff_segment_subset]

/-- Monotonicity of `chordExtension` with respect to domain inclusion. -/
theorem chordExtension_mono {S₁ S₂ : Set E} (hS : S₁ ⊆ S₂) (a b : E) :
    chordExtension S₁ a b ⊆ chordExtension S₂ a b :=
  fun _ h ↦ ⟨h.1, h.2.trans hS⟩

/-- When `a ≠ b`, every point `q ∈ chordExtension S a b` lies on the ray `{b + t • (a - b) | t ≥ 1}`
emanating from `b` through and past `a`. -/
theorem mem_chordExtension_ray {S : Set E} {a b q : E} (hab : a ≠ b)
    (hq : q ∈ chordExtension S a b) :
    ∃ t : ℝ, 1 ≤ t ∧ q = b + t • (a - b) := by
  obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hq.1
  have ht_ne : t ≠ 0 := by
    intro h0
    subst h0
    have hs1 : s = 1 := by linarith
    subst hs1
    simp only [one_smul, zero_smul, add_zero] at hcomb
    exact hab hcomb.symm
  have ht_pos : 0 < t := ht.lt_of_ne' ht_ne
  refine ⟨t⁻¹, (one_le_inv₀ ht_pos).mpr (by linarith), ?_⟩
  have h1 : t • (q - b) = a - b := by
    have hs' : s = 1 - t := by linarith
    rw [← hcomb, hs']
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have h2 : q - b = t⁻¹ • (a - b) := by
    rw [← h1, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
  exact eq_add_of_sub_eq' h2

private lemma ray_point_mem_segment {b a : E} {t r : ℝ} (ht0 : 0 ≤ t) (htr : t ≤ r) :
    b + t • (a - b) ∈ segment ℝ b (b + r • (a - b)) := by
  rcases eq_or_lt_of_le htr with rfl | hlt
  · exact right_mem_segment ℝ b _
  · have hr_pos : 0 < r := ht0.trans_lt hlt
    refine ⟨1 - t / r, t / r, sub_nonneg.mpr ((div_le_one hr_pos).mpr htr),
      div_nonneg ht0 hr_pos.le, sub_add_cancel _ _, ?_⟩
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hr_pos.ne']
    simp only [sub_smul, one_smul, smul_sub]
    abel

/-- When `a ≠ b`, `chordExtension S a b` is convex. -/
theorem convex_chordExtension (S : Set E) {a b : E} (hab : a ≠ b) :
    Convex ℝ (chordExtension S a b) := by
  intro q₁ hq₁ q₂ hq₂ u v hu hv huv
  obtain ⟨r₁, hr₁, rfl⟩ := mem_chordExtension_ray hab hq₁
  obtain ⟨r₂, hr₂, rfl⟩ := mem_chordExtension_ray hab hq₂
  set r : ℝ := u * r₁ + v * r₂
  have hr_ge : 1 ≤ r := by nlinarith
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge
  have hcomb : u • (b + r₁ • (a - b)) + v • (b + r₂ • (a - b)) = b + r • (a - b) := by
    rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul, huv, one_smul,
      ← add_smul]
  rw [hcomb]
  refine ⟨⟨1 - r⁻¹, r⁻¹, sub_nonneg.mpr (inv_le_one_of_one_le₀ hr_ge), inv_nonneg.mpr hr_pos.le,
      sub_add_cancel _ _, ?_⟩, ?_⟩
  · rw [smul_add, smul_smul, inv_mul_cancel₀ hr_pos.ne']
    simp only [sub_smul, one_smul, smul_sub]
    abel
  · rcases le_total r₁ r₂ with h12 | h21
    · have hle : r ≤ r₂ := by nlinarith
      have hmem : b + r • (a - b) ∈ segment ℝ b (b + r₂ • (a - b)) :=
        ray_point_mem_segment (by linarith) hle
      exact ((convex_segment b (b + r₂ • (a - b))).segment_subset
        (left_mem_segment ℝ b _) hmem).trans hq₂.2
    · have hle : r ≤ r₁ := by nlinarith
      have hmem : b + r • (a - b) ∈ segment ℝ b (b + r₁ • (a - b)) :=
        ray_point_mem_segment (by linarith) hle
      exact ((convex_segment b (b + r₁ • (a - b))).segment_subset
        (left_mem_segment ℝ b _) hmem).trans hq₁.2

end ChordExtension

section ChordExtensionTopology

/-- When `S` is closed in a `T1Space` topological vector space, `chordExtension S a b` is closed. -/
theorem isClosed_chordExtension {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T1Space E]
    {S : Set E} (hS : IsClosed S) (a b : E) : IsClosed (chordExtension S a b) := by
  have heq : chordExtension S a b =
      {q : E | a ∈ segment ℝ b q} ∩ visPolygon S b := by
    ext q
    simp only [mem_chordExtension_iff, mem_inter_iff, mem_ofPred_eq, mem_visPolygon_iff]
    exact ⟨fun h ↦ ⟨h.1, h.2 (right_mem_segment ℝ b q), h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
  rw [heq]
  have hray : IsClosed {q : E | a ∈ segment ℝ b q} := by
    let F : E × ↥(Icc (0 : ℝ) 1) → E := fun p ↦ (1 - (p.2 : ℝ)) • b + (p.2 : ℝ) • p.1
    have hF : Continuous F :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        continuous_const).add ((continuous_subtype_val.comp continuous_snd).smul continuous_fst)
    have hZ : IsClosed (F ⁻¹' {a}) := isClosed_singleton.preimage hF
    have : CompactSpace ↥(Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc
    have himg : Prod.fst '' (F ⁻¹' {a}) = {q : E | a ∈ segment ℝ b q} := by
      ext q
      simp only [mem_image, mem_preimage, mem_singleton_iff, Prod.exists, Subtype.exists, mem_Icc,
        mem_ofPred_eq]
      constructor
      · rintro ⟨q', t, ht, hFq, rfl⟩
        exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, hFq⟩
      · rintro ⟨s, t, hs, ht, hst, hcomb⟩
        have hs' : s = 1 - t := by linarith
        exact ⟨q, t, ⟨ht, by linarith⟩, by dsimp [F]; rw [← hs', hcomb], rfl⟩
    rw [← himg]
    exact isClosedMap_fst_of_compactSpace (F ⁻¹' {a}) hZ
  exact hray.inter (isClosed_visPolygon hS b)

/-- When `S` is compact in a Hausdorff topological vector space, `chordExtension S a b` is
compact. -/
theorem isCompact_chordExtension {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] [T2Space E]
    {S : Set E} (hS : IsCompact S) (a b : E) : IsCompact (chordExtension S a b) :=
  hS.of_isClosed_subset (isClosed_chordExtension hS.isClosed a b) (chordExtension_subset S a b)

/-- In a real normed space, if `S` is compact, `a ≠ b`, and `visibleIn S b a`, then the chord
extension `chordExtension S a b` is a compact closed segment `segment ℝ a q₀` from `a` to a maximal
extension endpoint `q₀ ∈ chordExtension S a b`. -/
theorem exists_endpoint_chordExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) {a b : E} (hab : a ≠ b) (hvis : visibleIn S b a) :
    ∃ q₀ ∈ chordExtension S a b, chordExtension S a b = segment ℝ a q₀ := by
  have ha_mem : a ∈ chordExtension S a b := mem_chordExtension_self_iff.mpr hvis
  have hcpt : IsCompact (chordExtension S a b) := isCompact_chordExtension hS a b
  obtain ⟨q₀, hq₀_mem, hq₀_max⟩ :=
    hcpt.exists_isMaxOn ⟨a, ha_mem⟩ (continuous_const.dist continuous_id).continuousOn
  refine ⟨q₀, hq₀_mem, Subset.antisymm ?_
    ((convex_chordExtension S hab).segment_subset ha_mem hq₀_mem)⟩
  obtain ⟨t₀, ht₀, hq₀_eq⟩ := mem_chordExtension_ray hab hq₀_mem
  intro q hq
  obtain ⟨t, ht, rfl⟩ := mem_chordExtension_ray hab hq
  have hdist : dist b (b + t • (a - b)) ≤ dist b q₀ := hq₀_max hq
  have hnorm_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have ht_le : t ≤ t₀ := by
    have hd1 : dist b (b + t • (a - b)) = t * ‖a - b‖ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
    have hd0 : dist b q₀ = t₀ * ‖a - b‖ := by
      rw [hq₀_eq, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by linarith)]
    rw [hd1, hd0] at hdist
    exact (mul_le_mul_iff_left₀ hnorm_pos).mp hdist
  rcases eq_or_lt_of_le ht₀ with rfl | ht₀_gt
  · have ht1 : t = 1 := by linarith
    subst ht1
    simpa using left_mem_segment ℝ a q₀
  · set u : ℝ := (t - 1) / (t₀ - 1)
    have hden : 0 < t₀ - 1 := sub_pos.mpr ht₀_gt
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht) hden.le
    have hu1 : u ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right ht_le 1)
    refine ⟨1 - u, u, sub_nonneg.mpr hu1, hu0, sub_add_cancel _ _, ?_⟩
    rw [hq₀_eq]
    have hline : (1 - u) • a + u • b = b + (1 - u) • (a - b) := by
      have hu_b : u • b = b - (1 - u) • b := by
        rw [sub_smul, one_smul]
        abel
      rw [hu_b, smul_sub]
      abel
    have hcoef : (1 - u) • a + u • (b + t₀ • (a - b)) = b + (1 + u * (t₀ - 1)) • (a - b) := by
      rw [smul_add, smul_smul, ← add_assoc, hline, add_assoc, ← add_smul]
      congr 2
      ring
    rw [hcoef, show 1 + u * (t₀ - 1) = t by dsimp [u]; field_simp [hden.ne']; ring]

end ChordExtensionTopology

/-! ### Section 4: The Beer Index -/

section BeerIndex

private noncomputable def visPairIndicator (S : Set (EuclideanSpace ℝ (Fin 2)))
    (pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ({r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | segment ℝ r.1 r.2 ⊆ S}).indicator
    (fun _ ↦ (1 : ℝ)) pq

private lemma visPairIndicator_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) (pq) :
    0 ≤ visPairIndicator S pq := by
  dsimp [visPairIndicator]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma visPairIndicator_le_one (S : Set (EuclideanSpace ℝ (Fin 2))) (pq) :
    visPairIndicator S pq ≤ 1 := by
  dsimp [visPairIndicator]
  by_cases h : segment ℝ pq.1 pq.2 ⊆ S
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]; exact zero_le_one

private lemma visPairIndicator_eq_one {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (h : segment ℝ p q ⊆ S) :
    visPairIndicator S (p, q) = 1 :=
  Set.indicator_of_mem h _

private lemma visPairIndicator_eq_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p q : EuclideanSpace ℝ (Fin 2)} (h : ¬ segment ℝ p q ⊆ S) :
    visPairIndicator S (p, q) = 0 :=
  Set.indicator_of_notMem h _

/-- The **Beer index** (normalized expected visibility fraction) of a planar set
`S : Set (EuclideanSpace ℝ (Fin 2))`, defined as `(volume.real S)⁻¹ ^ 2` times the double
Lebesgue integral over `(p, q) ∈ S × S` of the visibility indicator of `segment ℝ p q ⊆ S`. -/
@[expose] noncomputable def beerIndex (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  (MeasureTheory.volume.real S)⁻¹ ^ 2 *
    ∫ p in S, ∫ q in S,
      ({r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        segment ℝ r.1 r.2 ⊆ S}).indicator (fun _ ↦ (1 : ℝ)) (p, q)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.beerIndex`. -/
theorem beerIndex_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    beerIndex S =
      (MeasureTheory.volume.real S)⁻¹ ^ 2 *
        ∫ p in S, ∫ q in S,
          ({r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
            segment ℝ r.1 r.2 ⊆ S}).indicator (fun _ ↦ (1 : ℝ)) (p, q) :=
  rfl

/-- `PaperLib.EuclideanGeometry.beerIndex` expressed via conditional
`if segment ℝ p q ⊆ S then 1 else 0`. -/
theorem beerIndex_eq_ite (S : Set (EuclideanSpace ℝ (Fin 2)))
    [∀ p q, Decidable (segment ℝ p q ⊆ S)] :
    beerIndex S =
      (MeasureTheory.volume.real S)⁻¹ ^ 2 *
        ∫ p in S, ∫ q in S, if segment ℝ p q ⊆ S then (1 : ℝ) else 0 := by
  have heq : ∀ p q : EuclideanSpace ℝ (Fin 2),
      ({r : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
          segment ℝ r.1 r.2 ⊆ S}).indicator (fun _ ↦ (1 : ℝ)) (p, q) =
        if segment ℝ p q ⊆ S then (1 : ℝ) else 0 := by
    intro p q
    by_cases h : segment ℝ p q ⊆ S
    · rw [Set.indicator_of_mem h, ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    · rw [Set.indicator_of_notMem h, ite_eq_right_iff.mpr (fun hy ↦ (h hy).elim)]
  simp_rw [beerIndex_def, heq]

/-- `PaperLib.EuclideanGeometry.beerIndex` is always nonnegative. -/
theorem beerIndex_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ beerIndex S := by
  rw [beerIndex_def]
  refine mul_nonneg (sq_nonneg _)
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun p ↦ ?_))
  exact setIntegral_nonneg_of_ae
    (Filter.Eventually.of_forall fun q ↦ visPairIndicator_nonneg S (p, q))

/-- If `volume.real S = 0`, then `beerIndex S = 0`. -/
theorem beerIndex_eq_zero_of_measureReal_eq_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : volume.real S = 0) : beerIndex S = 0 := by
  simp [beerIndex_def, hS]

/-- Expression of `beerIndex S` via the area of visibility polygons `visPolygon S p` when `S`
and `visPolygon S p` (`p ∈ S`) are null-measurable. -/
theorem beerIndex_eq_integral_visPolygon {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : NullMeasurableSet S volume)
    (hvis : ∀ p ∈ S, NullMeasurableSet (visPolygon S p) volume) :
    beerIndex S = (volume.real S)⁻¹ ^ 2 * ∫ p in S, volume.real (visPolygon S p) := by
  rw [beerIndex_def]
  congr 1
  refine setIntegral_congr_ae₀ hS (Filter.Eventually.of_forall fun p hp ↦ ?_)
  have hind : ∀ᵐ q ∂(volume.restrict S),
      visPairIndicator S (p, q) = (visPolygon S p).indicator (fun _ ↦ (1 : ℝ)) q := by
    filter_upwards [ae_restrict_mem₀ hS] with q hq
    by_cases hseg : segment ℝ p q ⊆ S
    · have hmem : q ∈ visPolygon S p := ⟨hq, hseg⟩
      rw [visPairIndicator_eq_one hseg, Set.indicator_of_mem hmem]
    · have hnot : q ∉ visPolygon S p := fun h ↦ hseg h.2
      rw [visPairIndicator_eq_zero hseg, Set.indicator_of_notMem hnot]
  change (∫ q in S, visPairIndicator S (p, q)) = volume.real (visPolygon S p)
  rw [integral_congr_ae hind,
    integral_indicator₀ ((hvis p hp).mono Measure.restrict_le_self),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply₀' hS,
    inter_eq_self_of_subset_left (visPolygon_subset S p), ← measureReal_def]

/-- Expression of `beerIndex S` via visibility polygons for any closed set `S ⊆ ℝ²`. -/
theorem beerIndex_eq_integral_visPolygon_of_isClosed {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsClosed S) :
    beerIndex S = (volume.real S)⁻¹ ^ 2 * ∫ p in S, volume.real (visPolygon S p) :=
  beerIndex_eq_integral_visPolygon hS.nullMeasurableSet
    fun p _ ↦ (measurableSet_visPolygon_of_isClosed hS p).nullMeasurableSet

/-- Expression of `beerIndex S` via visibility polygons for any open set `S ⊆ ℝ²`. -/
theorem beerIndex_eq_integral_visPolygon_of_isOpen {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsOpen S) :
    beerIndex S = (volume.real S)⁻¹ ^ 2 * ∫ p in S, volume.real (visPolygon S p) :=
  beerIndex_eq_integral_visPolygon hS.nullMeasurableSet
    fun p _ ↦ (measurableSet_visPolygon_of_isOpen hS p).nullMeasurableSet

private lemma setIntegral_indicator_le_measureReal {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} (hfin : μ S ≠ ⊤) (f : α → ℝ) (hf1 : ∀ q, f q ≤ 1) :
    ∫ q in S, f q ∂μ ≤ μ.real S := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hfin⟩
  by_cases hint : IntegrableOn f S μ
  · calc
      ∫ q in S, f q ∂μ ≤ ∫ _ in S, (1 : ℝ) ∂μ :=
        integral_mono hint (integrableOn_const hfin) (fun q ↦ hf1 q)
      _ = μ.real S := by simp [measureReal_def]
  · rw [integral_undef hint]
    exact measureReal_nonneg

/-- Upper bound `beerIndex S ≤ 1` for every measurable set `S ⊆ ℝ²` with positive finite measure. -/
theorem beerIndex_le_one {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hpos : 0 < volume.real S) (hfin : volume S ≠ ⊤) :
    beerIndex S ≤ 1 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hfin⟩
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ ∫ q in S, visPairIndicator S (p, q)
  have hg_le : ∀ p, g p ≤ volume.real S := fun p ↦
    setIntegral_indicator_le_measureReal hfin _ (fun q ↦ visPairIndicator_le_one S (p, q))
  have hout : ∫ p in S, g p ≤ (volume.real S) ^ 2 := by
    by_cases hint : IntegrableOn g S volume
    · calc
        ∫ p in S, g p ≤ ∫ _ in S, volume.real S :=
          integral_mono hint (integrableOn_const hfin) hg_le
        _ = (volume.real S) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, sq]
    · rw [integral_undef hint]
      exact sq_nonneg _
  change (volume.real S)⁻¹ ^ 2 * ∫ p in S, g p ≤ 1
  calc
    (volume.real S)⁻¹ ^ 2 * ∫ p in S, g p
        ≤ (volume.real S)⁻¹ ^ 2 * (volume.real S) ^ 2 :=
          mul_le_mul_of_nonneg_left hout (sq_nonneg _)
    _ = 1 := by field_simp [hpos.ne']

/-- Every measurable convex set `S ⊆ ℝ²` of positive finite Lebesgue measure has
`beerIndex S = 1`. -/
theorem beerIndex_eq_one_of_convex {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_meas : MeasurableSet S) (hS : Convex ℝ S) (hpos : 0 < volume.real S)
    (hfin : volume S ≠ ⊤) :
    beerIndex S = 1 := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa [lt_top_iff_ne_top] using hfin⟩
  have hinner : ∀ p ∈ S, (∫ q in S, visPairIndicator S (p, q)) = volume.real S := by
    intro p hp
    have hae : ∀ᵐ q ∂(volume.restrict S), visPairIndicator S (p, q) = (1 : ℝ) := by
      filter_upwards [ae_restrict_mem hS_meas] with q hq
      exact visPairIndicator_eq_one (hS.segment_subset hp hq)
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one]
  have houter : (∫ p in S, ∫ q in S, visPairIndicator S (p, q)) = (volume.real S) ^ 2 := by
    have hae : ∀ᵐ p ∂(volume.restrict S),
        (∫ q in S, visPairIndicator S (p, q)) = volume.real S := by
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      exact hinner p hp
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, sq]
  change (volume.real S)⁻¹ ^ 2 * (∫ p in S, ∫ q in S, visPairIndicator S (p, q)) = 1
  rw [houter]
  field_simp [hpos.ne']

private lemma integrableOn_visPairIndicator_prod {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsClosed S) (hfin : volume S ≠ ⊤) :
    IntegrableOn (visPairIndicator S) (S ×ˢ S) volume := by
  have hmeas_V : MeasurableSet {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      segment ℝ pq.1 pq.2 ⊆ S} := by
    have heq :
        {pq : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) | segment ℝ pq.1 pq.2 ⊆ S} =
          {pq | visibleIn S pq.1 pq.2} := by
      ext ⟨p, q⟩; exact visibleIn_iff_segment_subset.symm
    rw [heq]
    exact measurableSet_setOf_visibleIn_of_isClosed hS
  have hfin_prod : volume (S ×ˢ S) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) (lt_top_iff_ne_top.mpr hfin)
  have : IsFiniteMeasure (volume.restrict (S ×ˢ S)) := ⟨by simpa using hfin_prod⟩
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_const.indicator hmeas_V).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun pq ↦ ?_)
  rw [Real.norm_of_nonneg (visPairIndicator_nonneg S pq)]
  exact visPairIndicator_le_one S pq

/-- Any closed planar set `S ⊆ ℝ²` of finite measure with nonempty interior has strictly positive
Beer index. -/
theorem beerIndex_pos_of_isClosed_nonempty_interior {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsClosed S) (hfin : volume S ≠ ⊤) (hne : (interior S).Nonempty) :
    0 < beerIndex S := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hB_sub : Metric.ball x₀ r ⊆ S := hball.trans interior_subset
  have hB_pos : 0 < volume (Metric.ball x₀ r) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)
  have hB_ne_top : volume (Metric.ball x₀ r) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hB_sub) (lt_top_iff_ne_top.mpr hfin)).ne
  have hB_real_pos : 0 < volume.real (Metric.ball x₀ r) :=
    ENNReal.toReal_pos hB_pos.ne' hB_ne_top
  have hS_pos : 0 < volume.real S :=
    lt_of_lt_of_le hB_real_pos (measureReal_mono hB_sub hfin)
  have hint := integrableOn_visPairIndicator_prod hS hfin
  have hprod : ∫ p in S, ∫ q in S, visPairIndicator S (p, q) =
      ∫ pq in S ×ˢ S, visPairIndicator S pq := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  have hsub_prod : Metric.ball x₀ r ×ˢ Metric.ball x₀ r ⊆ S ×ˢ S :=
    Set.prod_mono hB_sub hB_sub
  have hle_prod :
      (volume.real (Metric.ball x₀ r)) ^ 2 ≤ ∫ pq in S ×ˢ S, visPairIndicator S pq := by
    have hball_int :
        (volume.real (Metric.ball x₀ r)) ^ 2 =
          ∫ pq in Metric.ball x₀ r ×ˢ Metric.ball x₀ r, visPairIndicator S pq := by
      have hae : ∀ᵐ pq ∂(volume.restrict (Metric.ball x₀ r ×ˢ Metric.ball x₀ r)),
          visPairIndicator S pq = (1 : ℝ) := by
        filter_upwards
          [ae_restrict_mem (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
          with pq hpq
        exact visPairIndicator_eq_one (((convex_ball x₀ r).segment_subset hpq.1 hpq.2).trans hB_sub)
      simp_rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, sq]
    rw [hball_int]
    exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun pq ↦ visPairIndicator_nonneg S pq)
      hsub_prod.eventuallySubset
  change 0 < (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, visPairIndicator S (p, q)
  rw [hprod]
  exact mul_pos (sq_pos_of_pos (inv_pos.mpr hS_pos)) (lt_of_lt_of_le (sq_pos_of_pos hB_real_pos)
    hle_prod)

/-- If `S ⊆ ℝ²` is closed of finite positive measure and admits two interior points whose connecting
segment exits `S`, then `beerIndex S < 1`. -/
theorem beerIndex_lt_one_of_isClosed_not_convex_interior {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : IsClosed S) (hpos : 0 < volume.real S) (hfin : volume S ≠ ⊤)
    (hnc : ∃ p₀ ∈ interior S, ∃ q₀ ∈ interior S, ¬ segment ℝ p₀ q₀ ⊆ S) :
    beerIndex S < 1 := by
  obtain ⟨p₀, hp₀, q₀, hq₀, hnseg⟩ := hnc
  rw [not_subset] at hnseg
  obtain ⟨m, hm_seg, hm_not⟩ := hnseg
  obtain ⟨a, b, ha, hb, hab, hm_eq⟩ := hm_seg
  let F : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun pq ↦ a • pq.1 + b • pq.2
  have hF : Continuous F := by fun_prop
  have hopen_pre : IsOpen (F ⁻¹' Sᶜ) := hS.isOpen_compl.preimage hF
  have hpq_mem : (p₀, q₀) ∈ (interior S ×ˢ interior S) ∩ (F ⁻¹' Sᶜ) :=
    ⟨⟨hp₀, hq₀⟩, by simpa [F, hm_eq] using hm_not⟩
  have hopen_prod : IsOpen ((interior S ×ˢ interior S) ∩ (F ⁻¹' Sᶜ)) :=
    (isOpen_interior.prod isOpen_interior).inter hopen_pre
  obtain ⟨U, V, hU_open, hV_open, hp₀U, hq₀V, hUV⟩ :=
    isOpen_prod_iff.mp hopen_prod p₀ q₀ hpq_mem
  have hU_sub : U ⊆ S := fun p hp ↦ interior_subset (hUV (mk_mem_prod hp hq₀V)).1.1
  have hV_sub : V ⊆ S := fun q hq ↦ interior_subset (hUV (mk_mem_prod hp₀U hq)).1.2
  have hU_pos : 0 < volume U := hU_open.measure_pos volume ⟨p₀, hp₀U⟩
  have hV_pos : 0 < volume V := hV_open.measure_pos volume ⟨q₀, hq₀V⟩
  have hU_ne_top : volume U ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hU_sub) (lt_top_iff_ne_top.mpr hfin)).ne
  have hV_ne_top : volume V ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hV_sub) (lt_top_iff_ne_top.mpr hfin)).ne
  have hUV_sub : U ×ˢ V ⊆ S ×ˢ S := Set.prod_mono hU_sub hV_sub
  have hint := integrableOn_visPairIndicator_prod hS hfin
  have hprod : ∫ p in S, ∫ q in S, visPairIndicator S (p, q) =
      ∫ pq in S ×ˢ S, visPairIndicator S pq := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [Measure.volume_eq_prod] at hint)]
  have hUV_meas : MeasurableSet (U ×ˢ V) := hU_open.measurableSet.prod hV_open.measurableSet
  have hsplit : ∫ pq in S ×ˢ S, visPairIndicator S pq =
      (∫ pq in (S ×ˢ S) \ (U ×ˢ V), visPairIndicator S pq) +
        ∫ pq in U ×ˢ V, visPairIndicator S pq := by
    have hdiff := setIntegral_sdiff hUV_meas hint hUV_sub
    linarith
  have hzero_UV : ∫ pq in U ×ˢ V, visPairIndicator S pq = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun pq hpq ↦ ?_
    exact visPairIndicator_eq_zero fun hseg ↦ (hUV hpq).2 (hseg ⟨a, b, ha, hb, hab, rfl⟩)
  have hfin_diff : volume ((S ×ˢ S) \ (U ×ˢ V)) ≠ ⊤ := by
    have hlt : volume (S ×ˢ S) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hfin) (lt_top_iff_ne_top.mpr hfin)
    exact (lt_of_le_of_lt (measure_mono sdiff_subset) hlt).ne
  have hle_diff :
      ∫ pq in (S ×ˢ S) \ (U ×ˢ V), visPairIndicator S pq ≤
        volume.real ((S ×ˢ S) \ (U ×ˢ V)) :=
    setIntegral_indicator_le_measureReal (S := (S ×ˢ S) \ (U ×ˢ V)) hfin_diff _
      (fun pq ↦ visPairIndicator_le_one S pq)
  have hmeas_diff : volume.real ((S ×ˢ S) \ (U ×ˢ V)) =
      (volume.real S) ^ 2 - volume.real U * volume.real V := by
    have hlt : volume (S ×ˢ S) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hfin hfin
    rw [measureReal_sdiff hUV_sub hUV_meas hlt]
    simp_rw [measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, sq]
  have hUV_real_pos : 0 < volume.real U * volume.real V :=
    mul_pos (ENNReal.toReal_pos hU_pos.ne' hU_ne_top) (ENNReal.toReal_pos hV_pos.ne' hV_ne_top)
  change (volume.real S)⁻¹ ^ 2 * ∫ p in S, ∫ q in S, visPairIndicator S (p, q) < 1
  rw [hprod, hsplit, hzero_UV, add_zero]
  have hlt_sq : ∫ pq in (S ×ˢ S) \ (U ×ˢ V), visPairIndicator S pq < (volume.real S) ^ 2 := by
    linarith
  calc
    (volume.real S)⁻¹ ^ 2 * ∫ pq in (S ×ˢ S) \ (U ×ˢ V), visPairIndicator S pq
        < (volume.real S)⁻¹ ^ 2 * (volume.real S) ^ 2 :=
          mul_lt_mul_of_pos_left hlt_sq (sq_pos_of_pos (inv_pos.mpr hpos))
    _ = 1 := by field_simp [hpos.ne']

/-! ### Section 5: Convex and Non-Convex Planar Witnesses -/

section Witnesses

private lemma convex_enclosedRegion_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex stdPlaneOrientation) :
    Convex ℝ poly.enclosedRegion := by
  rw [h.enclosedRegion_eq_hull, Polygon.hull_def]
  exact convex_convexHull ℝ _

/-- The Beer index of the convex unit square `Polygon.unitSquarePolygon.enclosedRegion` is `1`. -/
theorem beerIndex_unitSquarePolygon :
    beerIndex Polygon.unitSquarePolygon.enclosedRegion = 1 := by
  refine beerIndex_eq_one_of_convex
    Polygon.unitSquarePolygon.isClosed_enclosedRegion.measurableSet
    (convex_enclosedRegion_of_isStrictlyPosConvex Polygon.isStrictlyPosConvex_unitSquarePolygon)
    ?_ ?_
  · rw [Polygon.measureReal_enclosedRegion_unitSquarePolygon]
    exact zero_lt_one
  · rw [Polygon.isStrictlyPosConvex_unitSquarePolygon.enclosedRegion_eq_hull]
    exact Polygon.unitSquarePolygon.isCompact_hull.measure_lt_top.ne

private def dartShape : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (p 0 + 3 * p 1 ≤ 2 ∨ 3 * p 0 + p 1 ≤ 2)}

private lemma mem_dartShape_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ dartShape ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (p 0 + 3 * p 1 ≤ 2 ∨ 3 * p 0 + p 1 ≤ 2) :=
  Iff.rfl

private lemma isClosed_dartShape : IsClosed dartShape := by
  have heq : dartShape =
      {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 0} ∩ {p | 0 ≤ p 1} ∩
        ({p | p 0 + 3 * p 1 ≤ 2} ∪ {p | 3 * p 0 + p 1 ≤ 2}) := by
    ext p; simp [mem_dartShape_iff]; tauto
  rw [heq]
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact ((isClosed_le continuous_const hc0).inter (isClosed_le continuous_const hc1)).inter
    ((isClosed_le (hc0.add (continuous_const.mul hc1)) continuous_const).union
      (isClosed_le ((continuous_const.mul hc0).add hc1) continuous_const))

private lemma isBounded_dartShape : Bornology.IsBounded dartShape := by
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := 4)).subset
    fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : 0 ≤ p 0 := hp.1
  have h1 : 0 ≤ p 1 := hp.2.1
  have h2 : p 0 ≤ 2 ∧ p 1 ≤ 2 := by
    rcases hp.2.2 with h | h <;> constructor <;> linarith
  have hsq : ‖p‖ ^ 2 ≤ 4 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  exact le_of_sq_le_sq hsq (by norm_num)

private lemma dartPolygon_boundary_subset_dartShape :
    Polygon.dartPolygon.boundary ℝ ⊆ dartShape := by
  intro p hp
  obtain ⟨i, t, ht, rfl⟩ := Polygon.mem_boundary_iff.mp hp
  have h0 : 0 ≤ t := ht.1
  have h1 : t ≤ 1 := ht.2
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Polygon.edgePath,
      finRotate_apply, Fin.reduceAdd, AffineMap.lineMap_apply_module, Polygon.dartPolygon_zero,
      Polygon.dartPolygon_one, Polygon.dartPolygon_two, Polygon.dartPolygon_three,
      mem_dartShape_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
  · exact ⟨by nlinarith, by nlinarith, Or.inl (by linarith)⟩
  · exact ⟨by nlinarith, by nlinarith, Or.inl (by linarith)⟩
  · exact ⟨by nlinarith, by nlinarith, Or.inr (by linarith)⟩
  · exact ⟨by nlinarith, by nlinarith, Or.inr (by linarith)⟩

private lemma dartShape_interior_subset :
    {p : EuclideanSpace ℝ (Fin 2) |
        0 < p 0 ∧ 0 < p 1 ∧ (p 0 + 3 * p 1 < 2 ∨ 3 * p 0 + p 1 < 2)} ⊆
      interior dartShape := by
  refine interior_maximal (fun p hp ↦ ⟨hp.1.le, hp.2.1.le, hp.2.2.elim (Or.inl ∘ le_of_lt)
    (Or.inr ∘ le_of_lt)⟩) ?_
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hop : IsOpen ({p : EuclideanSpace ℝ (Fin 2) | 0 < p 0} ∩ {p | 0 < p 1} ∩
      ({p | p 0 + 3 * p 1 < 2} ∪ {p | 3 * p 0 + p 1 < 2})) :=
    ((isOpen_lt continuous_const hc0).inter (isOpen_lt continuous_const hc1)).inter
      ((isOpen_lt (hc0.add (continuous_const.mul hc1)) continuous_const).union
        (isOpen_lt ((continuous_const.mul hc0).add hc1) continuous_const))
  convert hop using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_union]
  tauto

private lemma frontier_dartShape_subset_boundary :
    frontier dartShape ⊆ Polygon.dartPolygon.boundary ℝ := by
  intro p hp
  have hpD : p ∈ dartShape := isClosed_dartShape.closure_eq ▸ hp.1
  have hp_not : p ∉ {q : EuclideanSpace ℝ (Fin 2) |
      0 < q 0 ∧ 0 < q 1 ∧ (q 0 + 3 * q 1 < 2 ∨ 3 * q 0 + q 1 < 2)} :=
    fun h ↦ hp.2 (dartShape_interior_subset h)
  have h0 : 0 ≤ p 0 := hpD.1
  have h1 : 0 ≤ p 1 := hpD.2.1
  have hp0_le2 : p 0 ≤ 2 := by rcases hpD.2.2 with h | h <;> linarith
  have hp1_le2 : p 1 ≤ 2 := by rcases hpD.2.2 with h | h <;> linarith
  rcases eq_or_lt_of_le h0 with h0_eq | h0_pos
  · rw [Polygon.mem_boundary_iff]
    refine ⟨3, 1 - p 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i
    · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module, ← h0_eq]
    · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module]
  · rcases eq_or_lt_of_le h1 with h1_eq | h1_pos
    · rw [Polygon.mem_boundary_iff]
      refine ⟨0, p 0 / 2, ⟨by linarith, by linarith⟩, ?_⟩
      ext i; fin_cases i
      · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module]
      · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module, ← h1_eq]
    · have hge2 : 2 ≤ p 0 + 3 * p 1 ∧ 2 ≤ 3 * p 0 + p 1 := by
        by_contra hlt
        simp only [not_and, not_le] at hlt
        exact hp_not ⟨h0_pos, h1_pos, by_cases (fun h : p 0 + 3 * p 1 < 2 ↦ Or.inl h)
          (fun h ↦ Or.inr (hlt (le_of_not_gt h)))⟩
      rcases hpD.2.2 with h13 | h31
      · have : p 0 + 3 * p 1 = 2 := le_antisymm h13 hge2.1
        have : 2⁻¹ ≤ p 0 := by linarith
        rw [Polygon.mem_boundary_iff]
        refine ⟨1, (2 - p 0) / (3 / 2), ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i
        · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module]; ring
        · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module]; linarith
      · have : 3 * p 0 + p 1 = 2 := le_antisymm h31 hge2.2
        have : 2⁻¹ ≤ p 1 := by linarith
        rw [Polygon.mem_boundary_iff]
        refine ⟨2, (p 1 - 2⁻¹) / (3 / 2), ⟨by linarith, by linarith⟩, ?_⟩
        ext i; fin_cases i
        · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module]; linarith
        · simp [Polygon.edgePath, finRotate_apply, AffineMap.lineMap_apply_module]; ring

/-- Explicit coordinate description of `Polygon.dartPolygon.enclosedRegion` as the union of two
closed triangles in the first quadrant:
`{p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (p 0 + 3 * p 1 ≤ 2 ∨ 3 * p 0 + p 1 ≤ 2)}`. -/
theorem dartPolygon_enclosedRegion_eq :
    Polygon.dartPolygon.enclosedRegion =
      {p : EuclideanSpace ℝ (Fin 2) |
        0 ≤ p 0 ∧ 0 ≤ p 1 ∧ (p 0 + 3 * p 1 ≤ 2 ∨ 3 * p 0 + p 1 ≤ 2)} := by
  change Polygon.dartPolygon.enclosedRegion = dartShape
  rw [Polygon.enclosedRegion_eq_preimage_filledHull]
  refine Subset.antisymm ?_ ?_
  · intro p hp
    by_contra hpD
    let A₁ : Set ℂ := planeToComplexL2 '' {q | q 0 < 0}
    let A₂ : Set ℂ := planeToComplexL2 '' {q | q 1 < 0}
    let A₃ : Set ℂ := planeToComplexL2 '' {q | 2 < q 0 + 3 * q 1 ∧ 2 < 3 * q 0 + q 1}
    have hU_eq : (planeToComplexL2 '' dartShape)ᶜ = A₁ ∪ A₂ ∪ A₃ := by
      ext z
      let q := planeToComplexL2.symm z
      have hzq : planeToComplexL2 q = z := planeToComplexL2.apply_symm_apply z
      simp only [mem_compl_iff, mem_image, planeToComplexL2.injective.eq_iff, exists_eq_right,
        ← hzq, mem_dartShape_iff, A₁, A₂, A₃, mem_union, mem_ofPred_eq]
      constructor
      · intro h
        by_cases h0 : q 0 < 0
        · exact Or.inl (Or.inl h0)
        · by_cases h1 : q 1 < 0
          · exact Or.inl (Or.inr h1)
          · refine Or.inr ?_
            have h0' : 0 ≤ q 0 := le_of_not_gt h0
            have h1' : 0 ≤ q 1 := le_of_not_gt h1
            by_contra hle
            exact h ⟨h0', h1', by_cases (fun ha : q 0 + 3 * q 1 ≤ 2 ↦ Or.inl ha)
              (fun ha ↦ Or.inr (not_lt.mp (fun hb ↦ hle ⟨lt_of_not_ge ha, hb⟩)))⟩
      · rintro ((h0 | h1) | ⟨ha, hb⟩) ⟨h0', h1', hor⟩
        · linarith
        · linarith
        · rcases hor with h | h <;> linarith
    have hA1_conv : Convex ℝ A₁ :=
      (convex_halfSpace_lt (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0).linear_image planeToComplexL2.toLinearMap
    have hA2_conv : Convex ℝ A₂ :=
      (convex_halfSpace_lt (f := fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
        ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩ 0).linear_image planeToComplexL2.toLinearMap
    have hA3_conv : Convex ℝ A₃ := by
      have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin 2) |
          2 < q 0 + 3 * q 1 ∧ 2 < 3 * q 0 + q 1} := fun x hx y hy a b ha hb hab ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        have hpos_comb : ∀ {u₁ u₂ : ℝ}, 2 < u₁ → 2 < u₂ → 2 < a * u₁ + b * u₂ := by
          intro u₁ u₂ hu₁ hu₂
          rcases ha.eq_or_lt with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            rw [hb1]; linarith
          · have h1 := mul_lt_mul_of_pos_left hu₁ ha_pos
            have h2 := mul_le_mul_of_nonneg_left hu₂.le hb
            linarith
        exact ⟨by have h := hpos_comb hx.1 hy.1; linarith,
          by have h := hpos_comb hx.2 hy.2; linarith⟩
      exact hconv.linear_image planeToComplexL2.toLinearMap
    have h12 : (A₁ ∩ A₂).Nonempty :=
      ⟨planeToComplexL2 !₂[-1, -1], ⟨!₂[-1, -1], by simp, rfl⟩, ⟨!₂[-1, -1], by simp, rfl⟩⟩
    have h23 : (A₂ ∩ A₃).Nonempty :=
      ⟨planeToComplexL2 !₂[3, -4⁻¹],
        ⟨!₂[3, -4⁻¹], by simp, rfl⟩,
        ⟨!₂[3, -4⁻¹], by simp only [mem_ofPred_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one]; norm_num, rfl⟩⟩
    have hpre_U : IsPreconnected (planeToComplexL2 '' dartShape)ᶜ := by
      rw [hU_eq]
      exact (hA1_conv.isPreconnected.union' h12 hA2_conv.isPreconnected).union'
        (h23.mono (inter_subset_inter subset_union_right Subset.rfl)) hA3_conv.isPreconnected
    have hdisj : Disjoint (planeToComplexL2 '' dartShape)ᶜ
        ((Polygon.dartPolygon.map planeToComplexL2).boundary ℝ) := by
      rw [← Polygon.image_planeToComplexL2_boundary, disjoint_left]
      rintro z hz ⟨w, hw, rfl⟩
      exact hz (mem_image_of_mem _ (dartPolygon_boundary_subset_dartShape hw))
    have hunb : ¬ Bornology.IsBounded (planeToComplexL2 '' dartShape)ᶜ := by
      intro hbdd
      obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
      let n : ℕ := Nat.ceil (max R 0) + 2
      have hn : planeToComplexL2 !₂[(n : ℝ), (n : ℝ)] ∈ (planeToComplexL2 '' dartShape)ᶜ := by
        rw [hU_eq]
        refine Or.inr ⟨!₂[(n : ℝ), (n : ℝ)], ?_, rfl⟩
        simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        constructor <;> linarith
      have hle := mem_closedBall_zero_iff.mp (hR hn)
      rw [planeToComplexL2.norm_map] at hle
      have hcoord : (n : ℝ) ≤ ‖(!₂[(n : ℝ), (n : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ := by
        simpa [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] using
          PiLp.norm_apply_le (!₂[(n : ℝ), (n : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0
      have hR_le : R ≤ Nat.ceil (max R 0) :=
        (le_max_left R 0).trans (Nat.le_ceil (max R 0))
      have hn_gt : R < n := by
        dsimp [n]; push_cast; linarith
      linarith
    have hfilled_eq : TauCeti.filledHull ((Polygon.dartPolygon.map planeToComplexL2).boundary ℝ) ⊆
        planeToComplexL2 '' dartShape := by
      intro z hz
      by_contra hzc
      exact hunb ((TauCeti.mem_filledHull_iff.mp hz).subset
        (hpre_U.subset_connectedComponentIn hzc hdisj.subset_compl_right))
    exact hpD (by simpa [planeToComplexL2.injective.mem_set_image] using hfilled_eq hp)
  · intro p hp
    have hsub : planeToComplexL2 '' dartShape ⊆
        TauCeti.filledHull ((Polygon.dartPolygon.map planeToComplexL2).boundary ℝ) := by
      refine TauCeti.subset_filledHull_of_frontier_subset
        (planeToComplexL2.lipschitzWith.isBounded_image isBounded_dartShape) ?_
      change frontier (planeToComplexL2.toHomeomorph '' dartShape) ⊆ _
      rw [← planeToComplexL2.toHomeomorph.image_frontier,
        ← Polygon.image_planeToComplexL2_boundary]
      exact image_mono frontier_dartShape_subset_boundary
    exact hsub (mem_image_of_mem _ hp)

/-- `Polygon.dartPolygon.enclosedRegion` has strictly positive Beer index. -/
theorem beerIndex_dartPolygon_pos :
    0 < beerIndex Polygon.dartPolygon.enclosedRegion := by
  refine beerIndex_pos_of_isClosed_nonempty_interior
    Polygon.dartPolygon.isClosed_enclosedRegion ?_ ?_
  · rw [dartPolygon_enclosedRegion_eq]
    exact isBounded_dartShape.measure_lt_top.ne
  · rw [Polygon.isSimple_dartPolygon.interior_enclosedRegion]
    have hjc := Polygon.isSimple_dartPolygon.map_planeToComplexL2.isJordanCurve_boundary
    obtain ⟨z, hz⟩ := hjc.nonempty_filledHull_sdiff
    exact ⟨planeToComplexL2.symm z, by simpa [Polygon.openEnclosedRegion_def,
      Polygon.interiorRegion_def] using hz⟩

/-- The non-convex reflex dart `Polygon.dartPolygon.enclosedRegion` has Beer index strictly less
than `1`. -/
theorem beerIndex_dartPolygon_lt_one :
    beerIndex Polygon.dartPolygon.enclosedRegion < 1 := by
  refine beerIndex_lt_one_of_isClosed_not_convex_interior
    Polygon.dartPolygon.isClosed_enclosedRegion ?_ ?_ ?_
  · rw [Polygon.measureReal_enclosedRegion_dartPolygon]
    exact zero_lt_one
  · rw [dartPolygon_enclosedRegion_eq]
    exact isBounded_dartShape.measure_lt_top.ne
  · let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 1 / 8]
    let q₀ : EuclideanSpace ℝ (Fin 2) := !₂[1 / 8, 3 / 2]
    have hp₀ : p₀ ∈ interior Polygon.dartPolygon.enclosedRegion := by
      rw [dartPolygon_enclosedRegion_eq]
      exact dartShape_interior_subset ⟨by simp [p₀], by simp [p₀], Or.inl (by simp [p₀]; norm_num)⟩
    have hq₀ : q₀ ∈ interior Polygon.dartPolygon.enclosedRegion := by
      rw [dartPolygon_enclosedRegion_eq]
      exact dartShape_interior_subset ⟨by simp [q₀], by simp [q₀], Or.inr (by simp [q₀]; norm_num)⟩
    refine ⟨p₀, hp₀, q₀, hq₀, fun hseg ↦ ?_⟩
    have hmid : midpoint ℝ p₀ q₀ ∈ Polygon.dartPolygon.enclosedRegion :=
      hseg (midpoint_mem_segment p₀ q₀)
    rw [dartPolygon_enclosedRegion_eq] at hmid
    rcases hmid.2.2 with h | h <;>
    · simp only [midpoint_eq_smul_add, invOf_eq_inv, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        p₀, q₀, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith

end Witnesses

end BeerIndex

end PaperLib.EuclideanGeometry
